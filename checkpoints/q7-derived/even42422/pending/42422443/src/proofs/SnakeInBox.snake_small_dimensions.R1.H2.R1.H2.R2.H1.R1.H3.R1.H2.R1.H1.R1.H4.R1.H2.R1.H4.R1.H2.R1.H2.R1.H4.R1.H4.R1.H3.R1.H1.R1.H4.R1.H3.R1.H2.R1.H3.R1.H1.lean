import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s22483 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3244397) (lf 548869) (lf 548869)) (node (lf 828759099802173604) (lf 129754385449040) (lf 828759099802173604) (lf 828759099802173604)) (lf 6107619411) (lf 62129856897071)) (node (node (lf 5435940877) (lf 963877533915988008) (lf 5435940877) (lf 5435940877)) (node (lf 101716973625493) (lf 140748494503948) (lf 101716973625493) (lf 101716973625493)) (lf 6376087579) (lf 8121131093)) (node (node (lf 50029859659795) (lf 1144024269602144328) (lf 50029859659795) (lf 50029859659795)) (node (lf 8523341871) (lf 990869989521752078) (lf 8523341871) (lf 8523341871)) (lf 17248821469) (lf 2089087)) (node (node (lf 123705863954589) (lf 98417028366348) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535120453701) (lf 990888681219424304) (lf 44535120453701) (lf 44535120453701)) (lf 62129454227497) (lf 3178789))) (node (node (node (lf 1597587) (lf 3408249) (lf 1597587) (lf 1597587)) (node (lf 61026184060967) (lf 78070694395916) (lf 61026184060967) (lf 61026184060967)) (lf 14295916693) (lf 9372026984762365821102)) (node (node (lf 1812111379) (lf 126456924258348) (lf 1812111379) (lf 1812111379)) (node (lf 1564839) (lf 1071964470836232204) (lf 1564839) (lf 1564839)) (lf 68725718605909) (lf 2089207)) (node (node (lf 51129237069845) (lf 1117019164512288870) (lf 51129237069845) (lf 51129237069845)) (node (lf 1441187618644951072) (lf 999880487445594132) (lf 1441187618644951072) (lf 1441187618644951072)) (lf 130307766132963) (lf 141304359002353)) (node (node (lf 1351717) (lf 122057803939852) (lf 1351717) (lf 1351717)) (node (lf 876611) (lf 990900775847329862) (lf 876611) (lf 876611)) (lf 132506789388457) (lf 3522871))) (node (node (node (lf 107763146588293) (lf 3473791) (lf 107763146588293) (lf 107763146588293)) (node (lf 131404458745999) (lf 720660604922314764) (lf 131404458745999) (lf 131404458745999)) (lf 52232641372183) (lf 13577312604388730732592)) (node (node (lf 83418980840614172431630340) (lf 900827139937992756) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416622761) (lf 1044956066809085964) (lf 12416622761) (lf 12416622761)) (lf 9298154428528259072156) (lf 8523849851)) (node (node (lf 990879889489084564) (lf 8855247889082935050268) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 581699) (lf 140747823775770) (lf 581699) (lf 581699)) (lf 9003074085041039229092) (lf 9482770506746634698944)) (node (node (lf 1026913085091496068) (lf 1112519960179884058) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5436448781) (lf 1062977062656868432) (lf 5436448781) (lf 5436448781)) (lf 16040960235) (lf 3260743))) (node (node (node (lf 106507) (lf 107212853051420) (lf 106507) (lf 106507)) (node (lf 1080969475564880040) (lf 87966299193356) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 15101239497) (lf 1007733)) (node (node (lf 14429642899) (lf 1035935129564659776) (lf 14429642899) (lf 14429642899)) (node (lf 12953542813) (lf 720654011073822734) (lf 12953542813) (lf 12953542813)) (lf 140202699579551) (lf 141304224768237)) (node (node (lf 122606218076303) (lf 8412616113201252728878) (lf 122606218076303) (lf 122606218076303)) (node (lf 8412670172896167502018) (lf 792723699739787300) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 131407143297191) (lf 3293453)) (node (node (lf 8486285992611741450374) (lf 135801497845808) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7449731143) (lf 110016824881924623630630988) (lf 3490139)))) (node (node (node (node (lf 286731) (lf 3211631) (lf 286731) (lf 286731)) (node (lf 1044936280432255142) (lf 17181335632) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 14295916691) (lf 110620845065368920025317422)) (node (node (lf 3288604687) (lf 1080971124227833896) (lf 3288604687) (lf 3288604687)) (node (lf 9002839869819446395028) (lf 990888681219162124) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 14967087323) (lf 16980582645)) (node (node (lf 102815008792731) (lf 1135024766928781398) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114341567) (lf 1071934784022380558) (lf 17114341567) (lf 17114341567)) (lf 6913040483) (lf 141304358985967)) (node (node (lf 864779649745649816) (lf 98418102239244) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 5436416071) (lf 1071953475720052784) (lf 5436416071) (lf 5436416071)) (lf 66528037642281) (lf 3326245))) (node (node (node (lf 106501) (lf 3506553) (lf 106501) (lf 106501)) (node (lf 11879702695) (lf 1062927584632881164) (lf 11879702695) (lf 11879702695)) (lf 14832804037) (lf 62129856946281)) (node (node (lf 10403094675) (lf 138551552344108) (lf 10403094675) (lf 10403094675)) (node (lf 2023575) (lf 999907975236206604) (lf 2023575) (lf 2023575)) (lf 68725987057693) (lf 1693419988264583272)) (node (node (lf 51129505521677) (lf 1135039060579942512) (lf 51129505521677) (lf 51129505521677)) (node (lf 141300197744817) (lf 140747421122580) (lf 141300197744817) (lf 141300197744817)) (lf 125909316706469) (lf 141304358904033)) (node (node (lf 55528357437477) (lf 129754385448972) (lf 55528357437477) (lf 55528357437477)) (node (lf 1794253) (lf 1071965570347958342) (lf 1794253) (lf 1794253)) (lf 132506789159081) (lf 3473729))) (node (node (node (lf 4764852231) (lf 107212584615960) (lf 4764852231) (lf 4764852231)) (node (lf 3288719401) (lf 891797393312530444) (lf 3288719401) (lf 3288719401)) (lf 14967038151) (lf 141303419363561)) (node (node (lf 117110136316053) (lf 1080971125033140276) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953526425) (lf 1044957166320730124) (lf 12953526425) (lf 12953526425)) (lf 69825498701915) (lf 17114833147)) (node (node (lf 86441664369572614550765582) (lf 8855301938875533361192) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1630403) (lf 792721500716531744) (lf 1630403) (lf 1630403)) (lf 9003074085041038983332) (lf 3195139)) (node (node (lf 1368103) (lf 135800424103968) (lf 1368103) (lf 1368103)) (node (lf 7315628109) (lf 140753326932048) (lf 7315628109) (lf 7315628109)) (lf 16040943843) (lf 3195211))) (node (node (node (lf 81000834017453136196747268) (lf 1116999920441557020) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 131954281685160) (lf 1062937480237678604) (lf 131954281685160) (lf 131954281685160)) (lf 16711753881) (lf 2007267)) (node (node (lf 7895918115861830975622) (lf 1144021520621748288) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16980123829) (lf 738668409583337486) (lf 16980123829) (lf 16980123829)) (lf 9371954918371161129118) (lf 16980599021)) (node (node (lf 8191210140627843104918) (lf 8855446067257749012544) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670172895966150788) (lf 999889283538616356) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9076870068535266164902) (lf 3260687)) (node (node (lf 57727649128485) (lf 1112519961656279088) (lf 57727649128485) (lf 57727649128485)) (lf 7449731087) (lf 139104396091627) (lf 3162463)))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 1106053) (lf 1106053)) (node (lf 15704998062) (lf 1112519965414375528) (lf 15704998062) (lf 15704998062)) (lf 51132995624981) (lf 140203907735787)) (node (node (lf 401421) (lf 107214061027372) (lf 401421) (lf 401421)) (node (lf 1515699) (lf 1071953475719790604) (lf 1515699) (lf 1515699)) (lf 14967070931) (lf 16980549813)) (node (node (lf 981886983952629915) (lf 1080987068958376032) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819226783) (lf 6493947549655459119124) (lf 12819226783) (lf 12819226783)) (lf 1876069) (lf 141304358756543)) (node (node (lf 1008911880453062808) (lf 135802839924748) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 7047028805) (lf 891820483728162884) (lf 7047028805) (lf 7047028805)) (lf 108807751488355205487591464) (lf 3359023))) (node (node (node (lf 1409392645) (lf 3375485) (lf 1409392645) (lf 1409392645)) (node (lf 97318524477583) (lf 738671705165299724) (lf 97318524477583) (lf 97318524477583)) (lf 14295802005) (lf 62129856913457)) (node (node (lf 14161240211) (lf 900827139535339566) (lf 14161240211) (lf 14161240211)) (node (lf 3825639449) (lf 140750776483852) (lf 3825639449) (lf 3825639449)) (lf 105181121517887267174711324) (lf 141303956283625)) (node (node (lf 121506840682651) (lf 1144052856904466556) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953460897) (lf 882790194729222170) (lf 12953460897) (lf 12953460897)) (lf 134705812644037) (lf 141304224751841)) (node (node (lf 88255274378863047984037892) (lf 806241099852414990) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1925327) (lf 1044956066809086032) (lf 1925327) (lf 1925327)) (lf 9150666052579047833768) (lf 3195205))) (node (node (node (lf 13355901063) (lf 954870333587488792) (lf 13355901063) (lf 13355901063)) (node (lf 4362477613) (lf 1044919782924828684) (lf 4362477613) (lf 4362477613)) (lf 15101255893) (lf 132507057856689)) (node (node (lf 7822230220957885309074) (lf 878307492936286266) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1531963) (lf 1062977062656868364) (lf 1531963) (lf 1531963)) (lf 69825498701855) (lf 17114816747)) (node (node (lf 122606352326811) (lf 9150593959243499175976) (lf 122606352326811) (lf 122606352326811)) (node (lf 55531042054213) (lf 990879885126402080) (lf 55531042054213) (lf 55531042054213)) (lf 61029808365639) (lf 3547567)) (node (node (lf 6912598055) (lf 98417297195044) (lf 6912598055) (lf 6912598055)) (lf 15906480325) (lf 2056427) (lf 3342667))) (node (node (node (lf 113811198828687) (lf 1135014319085289502) (lf 113811198828687) (lf 113811198828687)) (node (lf 1466531) (lf 882795691481792524) (lf 1466531) (lf 1466531)) (lf 1117010369560772760) (lf 2056419)) (node (node (lf 88520954929301) (lf 1008916280780783688) (lf 88520954929301) (lf 88520954929301)) (node (lf 138551351525532) (lf 7305703364793423233038) (lf 138551351525532) (lf 138551351525532)) (lf 53332690051105) (lf 17249050869)) (node (node (lf 1318945) (lf 8855464086054305038408) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 140748494864420) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 66527500755045) (lf 3227925)) (node (node (lf 89464347826477860678582308) (lf 1112516664463523908) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 16040845519) (lf 1080994218402152652) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3506547) (lf 1204359) (lf 1204359)) (node (lf 59926672416805) (lf 738668406630367244) (lf 59926672416805) (lf 59926672416805)) (lf 64327135043605) (lf 140203773452463)) (node (node (lf 663585) (lf 116561319460908) (lf 663585) (lf 663585)) (node (lf 2023609) (lf 990899676335603724) (lf 2023609) (lf 2023609)) (lf 9224371956933029675162) (lf 991351)) (node (node (lf 18143888236565) (lf 1117018065000661092) (lf 18143888236565) (lf 18143888236565)) (node (lf 1441187619047669808) (lf 792714903646765076) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 57731139018789) (lf 9445881521099734106302)) (node (node (lf 11208532131) (lf 12013142028) (lf 11208532131) (lf 11208532131)) (node (lf 15638012103) (lf 1044942872669454404) (lf 15638012103) (lf 15638012103)) (lf 128108608659657) (lf 3391797))) (node (node (node (lf 4630814725) (lf 3359103) (lf 4630814725) (lf 4630814725)) (node (lf 11745419407) (lf 81369229328396) (lf 11745419407) (lf 11745419407)) (lf 134704470204565) (lf 62129722499121)) (node (node (lf 46732801155093) (lf 1116999921649516590) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120705081) (lf 129749620490252) (lf 8120705081) (lf 8120705081)) (lf 9298167940976811344076) (lf 17249018041)) (node (node (lf 10805813397) (lf 7822176177757792567324) (lf 10805813397) (lf 10805813397)) (node (lf 141300197695649) (lf 999883785980477466) (lf 141300197695649) (lf 141300197695649)) (lf 134706081079461) (lf 141303419248833)) (node (node (lf 125906229469349) (lf 135799216144398) (lf 125906229469349) (lf 125906229469349)) (node (lf 1053962173398220994) (lf 1044957166320730192) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 7315742819) (lf 3342661))) (node (node (node (lf 335897) (lf 1116999920173121560) (lf 335897) (lf 335897)) (node (lf 7583834161) (lf 738678302235164684) (lf 7583834161) (lf 7583834161)) (lf 15101255881) (lf 1085498367919587504)) (node (node (lf 2080579607) (lf 900827140743299136) (lf 2080579607) (lf 2080579607)) (node (lf 2056379) (lf 140753326931980) (lf 2056379) (lf 2056379)) (lf 105784551419033653416149022) (lf 68727732019293)) (node (node (lf 122606352326799) (lf 1035937872303685676) (lf 122606352326799) (lf 122606352326799)) (node (lf 97926681115943859833552900) (lf 1071944679627030560) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 131407277777095) (lf 3326217)) (node (node (lf 11745419427) (lf 1112496871911751728) (lf 11745419427) (lf 11745419427)) (lf 6376005711) (lf 62129722662957) (lf 3260753))) (node (node (node (lf 113261375897743) (lf 878300894658461736) (lf 113261375897743) (lf 113261375897743)) (node (lf 11363716797751741530132) (lf 999889283538255884) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 6376104027) (lf 9224480056518695862450)) (node (node (lf 12416393365) (lf 1080973869248479243) (lf 12416393365) (lf 12416393365)) (node (lf 4362592287) (lf 882783597659455502) (lf 4362592287) (lf 4362592287)) (lf 123710025212065) (lf 16980549869)) (node (node (lf 6509830169) (lf 98415820259340) (lf 6509830169) (lf 6509830169)) (node (lf 8486430125394151096454) (lf 8560172052492199690288) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 66527500755017) (lf 3244315)) (node (node (lf 101716705222821) (lf 135804450734160) (lf 101716705222821) (lf 101716705222821)) (lf 6510223433) (lf 1957999) (lf 3408231))))) (node (node (node (node (node (lf 286727) (lf 3309933) (lf 286727) (lf 286727)) (node (lf 8560118009301034123428) (lf 135805524607056) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5839151123) (lf 69826572574767)) (node (node (lf 270351) (lf 1008913530189774888) (lf 270351) (lf 270351)) (node (lf 134702591025317) (lf 882802288551657484) (lf 134702591025317) (lf 134702591025317)) (lf 6107586587) (lf 8121131061)) (node (node (lf 85232590831888008332066826) (lf 1080980471888609364) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575611) (lf 999877188910710798) (lf 12953575611) (lf 12953575611)) (lf 15101304993) (lf 69827243663455)) (node (node (lf 106113677910169) (lf 135800423710732) (lf 106113677910169) (lf 106113677910169)) (node (lf 57729259987013) (lf 999895880608383024) (lf 57729259987013) (lf 57729259987013)) (lf 66527500738601) (lf 3195173))) (node (node (node (lf 1597603) (lf 3424633) (lf 1597603) (lf 1597603)) (node (lf 61027123601455) (lf 990869989521211404) (lf 61027123601455) (lf 61027123601455)) (lf 121510330785989) (lf 9372026984762097385646)) (node (node (lf 5570207763) (lf 131948911886347) (lf 5570207763) (lf 5570207763)) (node (lf 1564823) (lf 140750642249740) (lf 1564823) (lf 1564823)) (lf 68725718605853) (lf 2023655)) (node (node (lf 51129237069837) (lf 1135033563021803622) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953575601) (lf 1044916484390387732) (lf 12953575601) (lf 12953575601)) (lf 128108474425541) (lf 141304359002337)) (node (node (lf 29139809902627) (lf 135804584968204) (lf 29139809902627) (lf 29139809902627)) (node (lf 99740291233317385855844362) (lf 999907975236288582) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (lf 136904835899561) (lf 3350935))) (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (node (lf 8781505959783715618958) (lf 738675003700232204) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 14967038163) (lf 132507192107241)) (node (node (lf 83418980840616371454885892) (lf 954870335466537012) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12416622745) (lf 1062970465587003404) (lf 12416622745) (lf 12416622745)) (lf 9298167940976408625308) (lf 8389615707)) (node (node (lf 1302559) (lf 1008893184392396830) (lf 1302559) (lf 1302559)) (node (lf 680003) (lf 8191345245313766752282) (lf 680003) (lf 680003)) (lf 8707908163813707907236) (lf 9482770504547611443392)) (node (node (lf 8412526037914533249156) (lf 87966299349024) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6241755205) (lf 1071984262045827152) (lf 6241755205) (lf 6241755205)) (lf 15906726115) (lf 3293511))) (node (node (node (lf 122891) (lf 878300893853155356) (lf 122891) (lf 122891)) (node (lf 131953275027624) (lf 990879885126008844) (lf 131953275027624) (lf 131953275027624)) (lf 15101239449) (lf 111830139851395718072385586)) (node (node (lf 10671546503) (lf 1080971125838446656) (lf 10671546503) (lf 10671546503)) (node (lf 16980123835) (lf 8560009904213916385294) (lf 16980123835) (lf 16980123835)) (lf 9371954918371161194702) (lf 141304224768221)) (node (node (lf 122606218043535) (lf 8265042170506912530496) (lf 122606218043535) (lf 122606218043535)) (node (lf 7822338331541218279556) (lf 8707655926492527198244) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 9076870068535266394310) (lf 3326221)) (node (node (lf 1384489) (lf 1044933531652653104) (lf 1384489) (lf 1384489)) (lf 5302181903) (lf 110016382146554406048989228) (lf 3178845)))) (node (node (node (node (lf 548883) (lf 3285391) (lf 548883) (lf 548883)) (node (lf 1044936280432255140) (lf 17181892688) (lf 1044936280432255140) (lf 1044936280432255140)) (lf 14430134419) (lf 110621361578709332567638062)) (node (node (lf 5436088335) (lf 1116999921246863400) (lf 5436088335) (lf 5436088335)) (node (lf 516153) (lf 999895880608120844) (lf 516153) (lf 516153)) (lf 14832853203) (lf 16712114405)) (node (node (lf 102814874558611) (lf 1035951072684589152) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325103) (lf 140747018469390) (lf 12819325103) (lf 12819325103)) (lf 15504023779) (lf 141304358985951)) (node (node (lf 1008894837821505688) (lf 96765009592332) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 7047028807) (lf 140749300170800) (lf 7047028807) (lf 7047028807)) (lf 108807751488355205487820872) (lf 3326247))) (node (node (node (lf 172037) (lf 3539321) (lf 172037) (lf 172037)) (node (lf 12819243183) (lf 1071934784021839884) (lf 12819243183) (lf 12819243183)) (lf 16443482325) (lf 62129856946257)) (node (node (lf 14161191059) (lf 139651063988268) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361316282518) (lf 1044943972181000204) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 68725718556701) (lf 1693419988264583224)) (node (node (lf 51129237020685) (lf 1144046259834699888) (lf 51129237020685) (lf 51129237020685)) (node (lf 141300197744801) (lf 720660608143589402) (lf 141300197744801) (lf 141300197744801)) (lf 134706081112293) (lf 141304358904001)) (node (node (lf 29139809902597) (lf 135805524606988) (lf 29139809902597) (lf 29139809902597)) (node (lf 1925325) (lf 140750776565830) (lf 1925325) (lf 1925325)) (lf 136904835670185) (lf 3522881))) (node (node (node (lf 10134610055) (lf 878300893584719896) (lf 10134610055) (lf 10134610055)) (node (lf 4362477615) (lf 84667764260876) (lf 4362477615) (lf 4362477615)) (lf 14967038103) (lf 132507192074417)) (node (node (lf 117108525670533) (lf 1116999922052169780) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416524441) (lf 1062971565098647564) (lf 12416524441) (lf 12416524441)) (lf 53332690034719) (lf 16980599019)) (node (node (lf 88521357615255) (lf 8412616109902717845544) (lf 88521357615255) (lf 88521357615255)) (node (lf 1728707) (lf 8560081971703559094304) (lf 1728707) (lf 1728707)) (lf 1892455) (lf 3227907)) (node (node (lf 3154452519) (lf 1112519960582537248) (lf 3154452519) (lf 3154452519)) (node (lf 6241755149) (lf 140753461166160) (lf 6241755149) (lf 6241755149)) (lf 16846282987) (lf 3244363))) (node (node (node (lf 1171471) (lf 1144021518205829148) (lf 1171471) (lf 1171471)) (node (lf 434227) (lf 1071944679626637324) (lf 434227) (lf 434227)) (lf 1117015867253227720) (lf 2007251)) (node (node (lf 1253401) (lf 954873085252239432) (lf 1253401) (lf 1253401)) (node (lf 16980025501) (lf 8560027918612425900046) (lf 16980025501) (lf 16980025501)) (lf 9371954918370892693662) (lf 16980599005)) (node (node (lf 8191210140627843104910) (lf 8855473088855513284672) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1630279) (lf 1044925280483409956) (lf 1630279) (lf 1630279)) (lf 9076870067985174806694) (lf 3326223)) (node (node (lf 7046766629) (lf 107764152664132) (lf 7046766629) (lf 7046766629)) (lf 14966972615) (lf 139104127639781) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 15704998050) (lf 666610811518697484) (lf 15704998050) (lf 15704998050)) (lf 46734814781461) (lf 132507192058031)) (node (node (lf 663565) (lf 107214463729708) (lf 663565) (lf 663565)) (node (lf 1564857) (lf 140749299908620) (lf 1564857) (lf 1564857)) (lf 16846151899) (lf 16443547861)) (node (node (lf 981886983818403986) (lf 1135030264486920288) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 17114325167) (lf 693635711844433940) (lf 17114325167) (lf 17114325167)) (lf 59930430971973) (lf 140204578824415)) (node (node (lf 1335331) (lf 108863664209932) (lf 1335331) (lf 1335331)) (node (lf 7047094345) (lf 8560181070686570725444) (lf 7047094345) (lf 7047094345)) (lf 108807751488355205353373736) (lf 3408175))) (node (node (node (lf 2483134469) (lf 3391869) (lf 2483134469) (lf 2483134469)) (node (lf 105015240155279) (lf 792714901499052044) (lf 105015240155279) (lf 105015240155279)) (lf 16443416725) (lf 62129856716849)) (node (node (lf 7748434236364146507923) (lf 1008901980485607470) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639541) (lf 120952453726220) (lf 8120639541) (lf 8120639541)) (lf 139103053766813) (lf 17249018101)) (node (node (lf 10537361557) (lf 8855139800492854706200) (lf 10537361557) (lf 10537361557)) (node (lf 17248559281) (lf 891797393983979546) (lf 17248559281) (lf 17248559281)) (lf 134705812644005) (lf 141304224686305)) (node (node (lf 88255274414891845003001860) (lf 78070694699022) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1794243) (lf 1062970465587003472) (lf 1794243) (lf 1794243)) (lf 9150666052578913616040) (lf 3227973))) (node (node (node (lf 13356032135) (lf 1008913529116033048) (lf 13356032135) (lf 13356032135)) (node (lf 7583703085) (lf 1062934181702746124) (lf 7583703085) (lf 7583703085)) (lf 14430150857) (lf 141303419347121)) (node (node (lf 7822230218758660702340) (lf 1080971125435793466) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564859) (lf 1071984262045827084) (lf 1564859) (lf 1564859)) (lf 52232909938719) (lf 17114816699)) (node (node (lf 88521357582479) (lf 9298167911833444024360) (lf 88521357582479) (lf 88521357582479)) (node (lf 97926681115943860034904130) (lf 999887084515360800) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 61029808136231) (lf 3383707)) (node (node (lf 88859811084653856798556166) (lf 135800692539428) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 15906611405) (lf 1941613) (lf 3178833))) (node (node (node (lf 95668115988614) (lf 1144001175226662923) (lf 95668115988614) (lf 95668115988614)) (node (lf 1466515) (lf 891802890870751244) (lf 1466515) (lf 1466515)) (lf 1117015867253129368) (lf 2056371)) (node (node (lf 10805780631) (lf 1026930672914726923) (lf 10805780631) (lf 10805780631)) (node (lf 138551351476380) (lf 792711605111881742) (lf 138551351476380) (lf 138551351476380)) (lf 53332555735073) (lf 141304224653533)) (node (node (lf 4362346527) (lf 9371972920119112007752) (lf 4362346527) (lf 4362346527)) (node (lf 98531217821735768159698950) (lf 8781695104366632828964) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 57731273498665) (lf 3277077)) (node (node (lf 97318121824421) (lf 108863664291910) (lf 97318121824421) (lf 97318121824421)) (lf 14966972559) (lf 1135039063399416012) (lf 3539297)))) (node (node (node (node (lf 1335431) (lf 3539315) (lf 1335431) (lf 1335431)) (node (lf 59926672416781) (lf 792711602964119564) (lf 59926672416781) (lf 59926672416781)) (lf 12544308438262509879316) (lf 9372026984762366017742)) (node (node (lf 663601) (lf 117660831105068) (lf 663601) (lf 663601)) (node (lf 1564851) (lf 999906875724562444) (lf 1564851) (lf 1564851)) (lf 1810525) (lf 1040503)) (node (node (lf 18143888236557) (lf 1135032463510175844) (lf 18143888236557) (lf 18143888236557)) (node (lf 1441187619047669792) (lf 882786896194338836) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 64328745918533) (lf 9445881521099733975230)) (node (node (lf 1351843) (lf 7986610188) (lf 1351843) (lf 1351843)) (node (lf 15638012101) (lf 1062957271447371844) (lf 15638012101) (lf 15638012101)) (lf 132506789404841) (lf 3424565))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (node (lf 12819226767) (lf 1044916484389896204) (lf 12819226767) (lf 12819226767)) (lf 9003002017000365523092) (lf 62129454063665)) (node (node (lf 46732801187861) (lf 1135014320159031342) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639529) (lf 130849266335756) (lf 8120639529) (lf 8120639529)) (lf 8265136760400524181660) (lf 16712016057)) (node (node (lf 121506840682645) (lf 8264898035527627112476) (lf 121506840682645) (lf 121506840682645)) (node (lf 141300197630113) (lf 1044919782925271066) (lf 141300197630113) (lf 141300197630113)) (lf 130307497435301) (lf 9482770506747171700960)) (node (node (lf 125906229436549) (lf 98416626106394) (lf 125906229436549) (lf 125906229436549)) (node (lf 5436448837) (lf 1062971565098647632) (lf 5436448837) (lf 5436448837)) (lf 8255283307) (lf 3162439))) (node (node (node (lf 598041) (lf 1135014318682636312) (lf 598041) (lf 598041)) (node (lf 106114751783081) (lf 792721498568917004) (lf 106114751783081) (lf 106114751783081)) (lf 16711868617) (lf 1153054011731837104)) (node (node (lf 10671562903) (lf 1008911876090257472) (lf 10671562903) (lf 10671562903)) (node (lf 12819325083) (lf 140753461166092) (lf 12819325083) (lf 12819325083)) (lf 105785658228184424664121374) (lf 68727329366109)) (node (node (lf 122608365609119) (lf 1117002666804314156) (lf 122608365609119) (lf 122608365609119)) (node (lf 125908377215173) (lf 140748226428960) (lf 125908377215173) (lf 125908377215173)) (lf 131407277777063) (lf 3178765)) (node (node (lf 15503515811) (lf 96762392371248) (lf 15503515811) (lf 15503515811)) (lf 7449747535) (lf 68727060930637) (lf 3293521))) (node (node (node (lf 927837191354310790) (lf 878304193193394216) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12416622757) (lf 1044925280483049484) (lf 12416622757) (lf 12416622757)) (lf 6241869851) (lf 2007157)) (node (node (lf 12416458905) (lf 1080973874818842696) (lf 12416458905) (lf 12416458905)) (node (lf 8523358271) (lf 8560172033800502018062) (lf 8523358271) (lf 8523358271)) (lf 17248821471) (lf 16980549853)) (node (node (lf 6510092321) (lf 135799215603724) (lf 6510092321) (lf 6510092321)) (node (lf 8486466154191170060422) (lf 8707746005082144538672) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 66527500754985) (lf 3277083)) (node (node (lf 128104984289445) (lf 135804584968272) (lf 128104984289445) (lf 128104984289445)) (lf 7583965257) (lf 62129856929895) (lf 3309929))))) (node (node (node (node (node (lf 548871) (lf 3342701) (lf 548871) (lf 548871)) (node (lf 1044931881915957412) (lf 130853897093200) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 102157552558725185994768402) (lf 69826438291503)) (node (node (lf 401423) (lf 1026927928699289640) (lf 401423) (lf 401423)) (node (lf 12148056213) (lf 891809487940616204) (lf 12148056213) (lf 12148056213)) (lf 8255135771) (lf 8389566517)) (node (node (lf 85232590957989897477251082) (lf 1008923970718318659) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953575599) (lf 1044913185855504398) (lf 12953575599) (lf 12953575599)) (lf 141302345474209) (lf 69826438225983)) (node (node (lf 123705863954585) (lf 98417296834572) (lf 123705863954585) (lf 123705863954585)) (node (lf 4899528773) (lf 1044931877553176624) (lf 4899528773) (lf 4899528773)) (lf 57731139051561) (lf 3227941))) (node (node (node (lf 873787397950718084) (lf 3449251) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11142112670088899641358) (lf 999877188910170124) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 121510330785941) (lf 9372022478413690945710)) (node (node (lf 1812127763) (lf 131954482479148) (lf 1812127763) (lf 1812127763)) (node (lf 1368215) (lf 108857020432396) (lf 1368215) (lf 1368215)) (lf 68725987057749) (lf 2023639)) (node (node (lf 18143888187405) (lf 1144040762276560998) (lf 18143888187405) (lf 18143888187405)) (node (lf 17248559295) (lf 1062930883168305172) (lf 17248559295) (lf 17248559295)) (lf 130307497681093) (lf 141304358969585)) (node (node (lf 29140078338083) (lf 127555362160652) (lf 29140078338083) (lf 29140078338083)) (node (lf 1695949) (lf 1044943972181082182) (lf 1695949) (lf 1695949)) (lf 128108474212521) (lf 3375425))) (node (node (node (lf 122887) (lf 107212584452107) (lf 122887) (lf 122887)) (node (lf 1450033) (lf 792718200033984524) (lf 1450033) (lf 1450033)) (lf 14430134471) (lf 141303419363565)) (node (node (lf 83418980840616371656237060) (lf 1026927929504596020) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16711622837) (lf 1071977664975962124) (lf 16711622837) (lf 16711622837)) (lf 1826911) (lf 8523833435)) (node (node (lf 52229017165851) (lf 8412616104405159706654) (lf 52229017165851) (lf 52229017165851)) (node (lf 811075) (lf 7231862355198526914592) (lf 811075) (lf 811075)) (lf 9003056068993060733092) (lf 9482761497348356702400)) (node (node (lf 1026919682161262724) (lf 98417028759584) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7315497029) (lf 140753058463824) (lf 7315497029) (lf 7315497029)) (lf 16846266603) (lf 3342663))) (node (node (node (lf 221195) (lf 1035935127148740636) (lf 221195) (lf 221195)) (node (lf 131954281685166) (lf 999887084514967564) (lf 131954281685166) (lf 131954281685166)) (lf 16711852185) (lf 2023669)) (node (node (lf 14429708439) (lf 1116999922857476160) (lf 14429708439) (lf 14429708439)) (node (lf 16980074677) (lf 6493992582353198022670) (lf 16980074677) (lf 16980074677)) (lf 8265145767599913156766) (lf 17249050875)) (node (node (lf 122608365592719) (lf 8412616123096857378880) (lf 122608365592719) (lf 122608365592719)) (node (lf 8412634141899923931268) (lf 882795692287361060) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9076870068535266394278) (lf 3162383)) (node (node (lf 7046766631) (lf 1062947930162167856) (lf 7046766631) (lf 7046766631)) (lf 7449862223) (lf 110016824881924623630434348) (lf 3195229)))) (node (node (node (node (lf 548899) (lf 3309935) (lf 548899) (lf 548899)) (node (lf 12483674274) (lf 1112519964743286878) (lf 12483674274) (lf 12483674274)) (lf 8043744303020015894674) (lf 110621361578709332299202606)) (node (node (lf 5436219407) (lf 1135014319756378152) (lf 5436219407) (lf 5436219407)) (node (lf 516135) (lf 1044931877552914444) (lf 516135) (lf 516135)) (lf 16846135515) (lf 16712114357)) (node (node (lf 837756402579759250) (lf 1080987063388209163) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819325087) (lf 8781650056275731136526) (lf 12819325087) (lf 12819325087)) (lf 15504007331) (lf 141304358887647)) (node (node (lf 1008911880453079196) (lf 135801497583628) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 57729796874309) (lf 8781695110963702595632) (lf 57729796874309) (lf 57729796874309)) (lf 108807456308923179341512744) (lf 3408169))) (node (node (node (lf 303109) (lf 3187075) (lf 303109) (lf 303109)) (node (lf 11879702671) (lf 140747017928716) (lf 11879702671) (lf 11879702671)) (lf 14832803989) (lf 62129856946225)) (node (node (lf 10403111059) (lf 878300895061114926) (lf 10403111059) (lf 10403111059)) (node (lf 4362543157) (lf 1062958370958917644) (lf 4362543157) (lf 4362543157)) (lf 105180088500219139439820828) (lf 13872496543863466164280)) (node (node (lf 88521223397525) (lf 1135043458626453624) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953526449) (lf 738675006653104154) (lf 12953526449) (lf 12953526449)) (lf 130307766132933) (lf 141304358772929)) (node (node (lf 55528894308389) (lf 130853897093132) (lf 55528894308389) (lf 55528894308389)) (node (lf 1695939) (lf 8781650087062056714310) (lf 1695939) (lf 1695939)) (lf 9150666052579048063176) (lf 3547567))) (node (node (node (lf 11208351879) (lf 878307490654584856) (lf 11208351879) (lf 11208351879)) (node (lf 7583703087) (lf 990876586591076364) (lf 7583703087) (lf 7583703087)) (lf 14430036119) (lf 141303419363505)) (node (node (lf 6641530511650192507012) (lf 1135014320561684532) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16711622825) (lf 1071978764487606284) (lf 16711622825) (lf 16711622825)) (lf 69825498701911) (lf 16980599003)) (node (node (lf 88521357615247) (lf 8265096200508301541416) (lf 88521357615247) (lf 88521357615247)) (node (lf 1859779) (lf 882793493264105504) (lf 1859779) (lf 1859779)) (lf 61029942616163) (lf 3318163)) (node (node (lf 6912548903) (lf 806241101328810020) (lf 6912548903) (lf 6912548903)) (lf 7315496973) (lf 1958123) (lf 3260747))) (node (node (node (lf 81605370723245044522893318) (lf 878294296917508126) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1482931) (lf 140748226035724) (lf 1482931) (lf 1482931)) (lf 1008923978503880856) (lf 2007219)) (node (node (lf 1677910037) (lf 1008916274136809483) (lf 1677910037) (lf 1677910037)) (node (lf 105565599989916) (lf 8707601871202370748430) (lf 105565599989916) (lf 105565599989916)) (lf 1843297) (lf 141304224719085)) (node (node (lf 8191210140627843072142) (lf 9150593976835685220424) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 56630687899719) (lf 1062939679261327396) (lf 56630687899719) (lf 56630687899719)) (lf 1908841) (lf 3178773)) (node (node (lf 3825606697) (lf 135802840023108) (lf 3825606697) (lf 3825606697)) (lf 16040714439) (lf 9298240007368016167116) (lf 3342687)))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 1335429) (lf 1335429)) (node (lf 128655344124066) (lf 693632409685573644) (lf 128655344124066) (lf 128655344124066)) (lf 51132995510293) (lf 140203907735759)) (node (node (lf 5436219405) (lf 107215269134380) (lf 5436219405) (lf 5436219405)) (node (lf 1515687) (lf 891820483057057804) (lf 1515687) (lf 1515687)) (lf 14967070875) (lf 16443547829)) (node (node (lf 981886983952621714) (lf 1035953271707844708) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 17114325151) (lf 720657309608706068) (lf 17114325151) (lf 17114325151)) (lf 59930430971941) (lf 140203773386943)) (node (node (lf 2617548835) (lf 135802974158860) (lf 2617548835) (lf 2617548835)) (node (lf 13490512069) (lf 990899676335702084) (lf 13490512069) (lf 13490512069)) (lf 132506789404901) (lf 3457327))) (node (node (node (lf 4630618117) (lf 3416479) (lf 4630618117) (lf 4630618117)) (node (lf 131404458762415) (lf 882786895388639244) (lf 131404458762415) (lf 131404458762415)) (lf 134705007206597) (lf 62129722695761)) (node (node (lf 1220629) (lf 1080959575597277230) (lf 1220629) (lf 1220629)) (node (lf 4362543145) (lf 122052099571724) (lf 4362543145) (lf 4362543145)) (lf 139103322218701) (lf 17249018089)) (node (node (lf 121506572230805) (lf 7084306412609045069848) (lf 121506572230805) (lf 121506572230805)) (node (lf 17248559265) (lf 8191246166121964421146) (lf 17248559265) (lf 17248559265)) (lf 128108474179749) (lf 141304224686273)) (node (node (lf 88255274414894044227608580) (lf 98415820800014) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1925315) (lf 1071977664975962192) (lf 1925315) (lf 1925315)) (lf 1925227) (lf 3260741))) (node (node (node (lf 891803995751956615) (lf 1035935126880305176) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 4362477609) (lf 1071941381091704844) (lf 4362477609) (lf 4362477609)) (lf 16711868629) (lf 141303419314353)) (node (node (lf 7822230220957683957892) (lf 1116999922454822970) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819325083) (lf 140753058463756) (lf 12819325083) (lf 12819325083)) (lf 69825364451359) (lf 16846250171)) (node (node (lf 122606352326807) (lf 900815587817930796) (lf 122606352326807) (lf 122606352326807)) (node (lf 97926090784102505085681668) (lf 1044923081460154400) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 108203214782563847118798886) (lf 3178761)) (node (node (lf 11745435815) (lf 1062947929356861476) (lf 11745435815) (lf 11745435815)) (lf 1695823) (lf 68727060930667) (lf 3211601))) (node (node (node (lf 113260302033030) (lf 107213658357800) (lf 113260302033030) (lf 113260302033030)) (node (lf 1482805) (lf 90165322481676) (lf 1482805) (lf 1482805)) (lf 1117015867118911640) (lf 1859795)) (node (node (lf 101715631349909) (lf 1026930679290298440) (lf 101715631349909) (lf 101715631349909)) (node (lf 4362592315) (lf 8560081961807954444302) (lf 4362592315) (lf 4362592315)) (lf 1585320401457250336) (lf 17249050861)) (node (node (lf 4362346525) (lf 9150666034429723279432) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489772093634) (lf 7305793455477668479024) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 66528037642343) (lf 3162395)) (node (node (lf 128104447402149) (lf 135802974240838) (lf 128104447402149) (lf 128104447402149)) (lf 16040714383) (lf 1135037413930598604) (lf 3391845)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 59926403915789) (lf 882783596853706764) (lf 59926403915789) (lf 59926403915789)) (lf 14832804051) (lf 9372026984762366017710)) (node (node (lf 5436219425) (lf 123158389325868) (lf 5436219425) (lf 5436219425)) (node (lf 1466535) (lf 1044942872669356044) (lf 1466535) (lf 1466535)) (lf 68725987057755) (lf 974951)) (node (node (lf 51129505521691) (lf 1144039662764933220) (lf 51129505521691) (lf 51129505521691)) (node (lf 1441187619047604256) (lf 891794095449096212) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 59930162274341) (lf 9445881518900173848766)) (node (node (lf 1368227) (lf 16576544780) (lf 1368227) (lf 1368227)) (node (lf 127556839325892) (lf 1071964470836330564) (lf 127556839325892) (lf 127556839325892)) (lf 128108608430249) (lf 3473717))) (node (node (node (lf 13221666949) (lf 3408255) (lf 13221666949) (lf 13221666949)) (node (lf 16040452239) (lf 1062930883167813644) (lf 16040452239) (lf 16040452239)) (lf 1761367) (lf 13577312605488510992432)) (node (node (lf 83417800140907063963435012) (lf 878304193998700596) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8120639513) (lf 17180524556) (lf 8120639513) (lf 8120639513)) (lf 9298167940976811344028) (lf 9445854497302812360888)) (node (node (lf 14832378013) (lf 8486258964412544385052) (lf 14832378013) (lf 14832378013)) (node (lf 1597507) (lf 1062934181703188506) (lf 1597507) (lf 1597507)) (lf 134705543946405) (lf 9482770506747171700928)) (node (node (lf 810740302977712260) (lf 135800021450778) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 6241787981) (lf 1071978764487606352) (lf 6241787981) (lf 6241787981)) (lf 7449960547) (lf 3211591))) (node (node (node (lf 598057) (lf 711654507528044572) (lf 598057) (lf 598057)) (node (lf 132503030849705) (lf 882793492458504204) (lf 132503030849705) (lf 132503030849705)) (lf 14430052505) (lf 1153054011731804336)) (node (node (lf 14429659287) (lf 1008913531800387648) (lf 14429659287) (lf 14429659287)) (node (lf 16845856923) (lf 666610815545278478) (lf 16845856923) (lf 16845856923)) (lf 140202833862815) (lf 1711436586065756268)) (node (node (lf 87421577519247) (lf 1144024264971190316) (lf 87421577519247) (lf 87421577519247)) (node (lf 125908377247941) (lf 8191345248612301635616) (lf 125908377247941) (lf 125908377247941)) (lf 128108608413863) (lf 3244301)) (node (node (lf 11745419399) (lf 98418102501424) (lf 11745419399) (lf 11745419399)) (lf 5436465167) (lf 68727060930605) (lf 3277139))) (node (node (node (lf 122893) (lf 878307491728326696) (lf 122893) (lf 122893)) (node (lf 12416622741) (lf 1062939679260966924) (lf 12416622741) (lf 12416622741)) (lf 6376087635) (lf 8389599349)) (node (node (lf 828750302635278484) (lf 1117002671837872200) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 4228341791) (lf 8707745986390446866446) (lf 4228341791) (lf 4228341791)) (lf 15101321377) (lf 16980484317)) (node (node (lf 88521357631641) (lf 98416625664012) (lf 88521357631641) (lf 88521357631641)) (node (lf 8486466157489704943750) (lf 8781532981377116962864) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 57731273269289) (lf 3326235)) (node (node (lf 128105521160357) (lf 127555362160720) (lf 128105521160357) (lf 128105521160357)) (lf 7584096337) (lf 69826572574823) (lf 3178861))))) (node (node (node (node (node (lf 155659) (lf 3162479) (lf 155659) (lf 155659)) (node (lf 1044936279962468516) (lf 135805658841168) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 14430150867) (lf 110621361578709332567834702)) (node (node (lf 663567) (lf 1035935127954047016) (lf 663567) (lf 663567)) (node (lf 16443154581) (lf 96762392346636) (lf 16443154581) (lf 16443154581)) (lf 104576584825608357357961242) (lf 7852564533)) (node (node (lf 85232590957988797898440714) (lf 1026938375871692886) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953575583) (lf 1062927584633421838) (lf 12953575583) (lf 12953575583)) (lf 17248821409) (lf 14093884496544902529086)) (node (node (lf 106113677893785) (lf 96760446189580) (lf 106113677893785) (lf 106113677893785)) (node (lf 57729796874311) (lf 1062946276331094064) (lf 57729796874311) (lf 57729796874311)) (lf 66528037642313) (lf 3309861))) (node (node (node (lf 1089541) (lf 3473785) (lf 1089541) (lf 1089541)) (node (lf 91277957943850287122137102) (lf 1044913185854963724) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 117112149942421) (lf 1974385)) (node (node (lf 10134659219) (lf 136352529055788) (lf 10134659219) (lf 10134659219)) (node (lf 2023591) (lf 990900775847247884) (lf 2023591) (lf 2023591)) (lf 53332555767837) (lf 2039929)) (node (node (lf 51129505521685) (lf 1117024662070427760) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115691323553) (lf 1071938082557263892) (lf 106115691323553) (lf 106115691323553)) (lf 130307497681061) (lf 141304358969537)) (node (node (lf 29140078370853) (lf 135805256138764) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679555) (lf 1062958370958999622) (lf 1679555) (lf 1679555)) (lf 136905372803241) (lf 3440961))) (node (node (node (lf 581639) (lf 878294296514854936) (lf 581639) (lf 581639)) (node (lf 26941189365801) (lf 882790193923571724) (lf 26941189365801) (lf 26941189365801)) (lf 14430134423) (lf 132507192107185)) (node (node (lf 117108525670547) (lf 1035935128759353396) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526441) (lf 140752253059084) (lf 12953526441) (lf 12953526441)) (lf 53332690034775) (lf 8523833403)) (node (node (lf 52228882915343) (lf 1080956277062205480) (lf 52228882915343) (lf 52228882915343)) (node (lf 1614019) (lf 738678305187987488) (lf 1614019) (lf 1614019)) (lf 9003074083391570215076) (lf 3162371)) (node (node (lf 1026919682362613892) (lf 87968916832288) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5167947789) (lf 1071986461069115472) (lf 5167947789) (lf 5167947789)) (lf 1941739) (lf 3162443))) (node (node (node (lf 3020136461) (lf 1080971123422527516) (lf 3020136461) (lf 3020136461)) (node (lf 1080969475564880040) (lf 1044923081459761164) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 15101141145) (lf 2056437)) (node (node (lf 14429642887) (lf 1135014321366990912) (lf 14429642887) (lf 14429642887)) (node (lf 16980074653) (lf 7231862345302922264590) (lf 16980074653) (lf 16980074653)) (lf 9371954918371161194654) (lf 139105067180253)) (node (node (lf 8191075032088930599054) (lf 8855337980866691924032) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8412670170696942895236) (lf 891802891542118436) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9076843046387410583718) (lf 3211535)) (node (node (lf 3288670245) (lf 1071955129416925232) (lf 3288670245) (lf 3288670245)) (lf 6375989263) (lf 110016824868412175078228012) (lf 3277149)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441009) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15704899746) (lf 1071984266676387944) (lf 15704899746) (lf 15704899746)) (lf 1744981) (lf 110621361574202983892762670)) (node (node (lf 270349) (lf 1144021519011135528) (lf 270349) (lf 270349)) (node (lf 93696104730989123072213014) (lf 1062946276330831884) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 14832853147) (lf 16980549861)) (node (node (lf 981871590655615122) (lf 1080987063388209219) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 17114325179) (lf 8707908115977032499214) (lf 17114325179) (lf 17114325179)) (lf 8634112179769926238370) (lf 141304358887615)) (node (node (lf 1008911880453079192) (lf 107764152565772) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 5436416069) (lf 8781713125362212110384) (lf 5436416069) (lf 5436416069)) (lf 108807751456828358694338600) (lf 3457321))) (node (node (node (lf 565253) (lf 3219847) (lf 565253) (lf 565253)) (node (lf 16040468655) (lf 720657306387382284) (lf 16040468655) (lf 16040468655)) (lf 16443416773) (lf 62129856913489)) (node (node (lf 14161207443) (lf 878307492130979886) (lf 14161207443) (lf 14161207443)) (node (lf 3825639465) (lf 1071965570347876364) (lf 3825639465) (lf 3825639465)) (lf 105181121531399715726917660) (lf 1693419988264484920)) (node (node (lf 10805813403) (lf 1144050657881211000) (lf 10805813403) (lf 10805813403)) (node (lf 12953526433) (lf 792718202181648410) (lf 12953526433) (lf 12953526433)) (lf 130307766132901) (lf 141304224751857)) (node (node (lf 55528894341157) (lf 135805658841100) (lf 55528894341157) (lf 55528894341157)) (node (lf 1794255) (lf 999920069864292432) (lf 1794255) (lf 1794255)) (lf 9150666052579048063144) (lf 3178821))) (node (node (node (lf 13355835527) (lf 900827138058944536) (lf 13355835527) (lf 13355835527)) (node (lf 3288703017) (lf 999883785980035084) (lf 3288703017) (lf 3288703017)) (lf 9076798001593970114710) (lf 141303419347177)) (node (node (lf 7822122132367603810436) (lf 1144021519816441908) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9150449853405299277976) (lf 140752387293196) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 53332690001951) (lf 16980598971)) (node (node (lf 105014166282395) (lf 9298113868637915480104) (lf 105014166282395) (lf 105014166282395)) (node (lf 1613893) (lf 891800692518862880) (lf 1613893) (lf 1613893)) (lf 61029942616135) (lf 3326211)) (node (node (lf 6912532515) (lf 891802890870874148) (lf 6912532515) (lf 6912532515)) (lf 14832738501) (lf 1925347) (lf 3293515))) (node (node (node (lf 113811198697607) (lf 1008893184392585246) (lf 113811198697607) (lf 113811198697607)) (node (lf 1532083) (lf 792723697592205324) (lf 1532083) (lf 1532083)) (lf 1117015867253227672) (lf 2023603)) (node (node (lf 2214797333) (lf 1008916274136809539) (lf 2214797333) (lf 2214797333)) (node (lf 138551351525556) (lf 7231916388498450808846) (lf 138551351525556) (lf 138551351525556)) (lf 53332690051153) (lf 141304224719069)) (node (node (lf 8191210140077751713934) (lf 8486529204579442917448) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 98530627489893313900199942) (lf 1071946878650286116) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 62129454243941) (lf 3195157)) (node (node (lf 7046832169) (lf 1044942877702815812) (lf 7046832169) (lf 7046832169)) (lf 13893165199) (lf 1135039063399416036) (lf 3490145)))) (node (node (node (node (lf 1597573) (lf 3391859) (lf 1597573) (lf 1597573)) (node (lf 26941055082509) (lf 720654007852449804) (lf 26941055082509) (lf 26941055082509)) (lf 64327672045589) (lf 140203907735727)) (node (node (lf 401441) (lf 109964249595948) (lf 401441) (lf 401441)) (node (lf 1515671) (lf 107757508788236) (lf 1515671) (lf 1515671)) (lf 14698569883) (lf 16443416757)) (node (node (lf 1286173) (lf 1080989267981631588) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 738671708118220820) (lf 1581121) (lf 1581121)) (lf 64328477483045) (lf 9445881521099734106334)) (node (node (lf 6644080675) (lf 5369126924) (lf 6644080675) (lf 6644080675)) (node (lf 128106595147973) (lf 999906875724660804) (lf 128106595147973) (lf 128106595147973)) (lf 136904835916005) (lf 3375413))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (node (lf 131403519221903) (lf 891794094777597964) (lf 131403519221903) (lf 131403519221903)) (lf 121510330671253) (lf 62129722695729)) (node (node (lf 29139004497941) (lf 1080971124630487086) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362543129) (lf 127550328799244) (lf 4362543129) (lf 4362543129)) (lf 139103053652125) (lf 141303956185273)) (node (node (lf 14832345243) (lf 8264852999531353325596) (lf 14832345243) (lf 14832345243)) (node (lf 106115288670369) (lf 990876586591518746) (lf 106115288670369) (lf 106115288670369)) (lf 134706081079493) (lf 141303956250817)) (node (node (lf 125906229436579) (lf 78073312182286) (lf 125906229436579) (lf 125906229436579)) (node (lf 1925339) (lf 140752253059152) (lf 1925339) (lf 1925339)) (lf 7449976939) (lf 3293509))) (node (node (node (lf 335879) (lf 1080971123154092056) (lf 335879) (lf 335879)) (node (lf 7583703081) (lf 140747823333388) (lf 7583703081) (lf 7583703081)) (lf 14430150809) (lf 1153054011731837160)) (node (node (lf 7822230220957885309060) (lf 1144021520219095098) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1532059) (lf 1071986461069115404) (lf 1532059) (lf 1532059)) (lf 69825364418591) (lf 2072701)) (node (node (lf 105014166282383) (lf 900825483422728236) (lf 105014166282383) (lf 105014166282383)) (node (lf 97926681079912863791333380) (lf 1062937480238071840) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 128108608643271) (lf 3227913)) (node (node (lf 15503532199) (lf 882803945067020336) (lf 15503532199) (lf 15503532199)) (lf 5436465223) (lf 68727060930661) (lf 3244369))) (node (node (node (lf 113261375774854) (lf 878297596123529256) (lf 113261375774854) (lf 113261375774854)) (node (lf 11363716797751741530148) (lf 990882084149297164) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 1794139) (lf 1859763)) (node (node (lf 10805780629) (lf 1035937878545055816) (lf 10805780629) (lf 10805780629)) (node (lf 4362592303) (lf 8707655914397899292686) (lf 4362592303) (lf 4362592303)) (lf 15101321437) (lf 17249050845)) (node (node (lf 4362346521) (lf 9372026963314640552008) (lf 4362346521) (lf 4362346521)) (node (lf 7896134315035445444742) (lf 882802289357127728) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 62129454243881) (lf 3195163)) (node (node (lf 128104984289447) (lf 1112516664597741638) (lf 128104984289447) (lf 128104984289447)) (lf 1071978770998018190) (lf 1135039063399366860) (lf 3359079)))) (node (node (node (node (lf 1335443) (lf 3375481) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 891790796242665484) (lf 1433647) (lf 1433647)) (lf 14295916741) (lf 8855513644349823500462)) (node (node (lf 1204243) (lf 125357412614188) (lf 1204243) (lf 1204243)) (node (lf 1466519) (lf 1062957271447273484) (lf 1466519) (lf 1466519)) (lf 53332555816989) (lf 2040055)) (node (node (lf 15944730714125) (lf 1080990367493259366) (lf 15944730714125) (lf 15944730714125)) (node (lf 11806208975238511067168) (lf 990873288056635412) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 107598678058756990325784612) (lf 9408965512754617893054)) (node (node (lf 1859747) (lf 135804450734092) (lf 1859747) (lf 1859747)) (node (lf 630851) (lf 140750642348100) (lf 630851) (lf 630851)) (lf 132506789388489) (lf 3359031))) (node (node (node (lf 13221798021) (lf 3441023) (lf 13221798021) (lf 13221798021)) (node (lf 131403384938639) (lf 1071938082556772364) (lf 131403384938639) (lf 131403384938639)) (lf 52232641470535) (lf 13577312605488242360368)) (node (node (lf 83418980732527781374738436) (lf 878307492533633076) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953526453) (lf 999920069864292364) (lf 12953526453) (lf 12953526453)) (lf 9298167940976811278492) (lf 2056315)) (node (node (lf 14832345237) (lf 9297915703657241051164) (lf 14832345237) (lf 14832345237)) (node (lf 565315) (lf 1071941381092147226) (lf 565315) (lf 565315)) (lf 9003074085041039229124) (lf 9482770506747171569856)) (node (node (lf 1026919682362613922) (lf 1071955127940530202) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 7315529805) (lf 140752387293264) (lf 7315529805) (lf 7315529805)) (lf 8255299691) (lf 3227975))) (node (node (node (lf 9740205152083657146372) (lf 878294296783290396) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 105564995961000) (lf 891800691847462924) (lf 105564995961000) (lf 105564995961000)) (lf 16711868569) (lf 1153054011597586608)) (node (node (lf 10671546515) (lf 1026927930309902400) (lf 10671546515) (lf 10671546515)) (node (lf 12953542837) (lf 693632413309550606) (lf 12953542837) (lf 12953542837)) (lf 140202699579599) (lf 1711436586065756252)) (node (node (lf 105014032031887) (lf 8265042160611307880494) (lf 105014032031887) (lf 105014032031887)) (node (lf 125908377182341) (lf 7231916400593078714404) (lf 125908377182341) (lf 125908377182341)) (lf 131407143526599) (lf 3260685)) (node (node (lf 15503581351) (lf 96765009854512) (lf 15503581351) (lf 15503581351)) (lf 6375989319) (lf 68726792429613) (lf 3490133))) (node (node (node (lf 3288457229) (lf 900827139132686376) (lf 3288457229) (lf 3288457229)) (node (lf 16443187381) (lf 1071946878649925644) (lf 16443187381) (lf 16443187381)) (lf 8255168603) (lf 8121131109)) (node (node (lf 1269787) (lf 1135017070347386952) (lf 1269787) (lf 1269787)) (node (lf 8523341883) (lf 891790796914212878) (lf 8523341883) (lf 8523341883)) (lf 141302345490593) (lf 9445872513900345131228)) (node (node (lf 106113677910173) (lf 135800021008396) (lf 106113677910173) (lf 106113677910173)) (node (lf 1646665) (lf 891809488611885104) (lf 1646665) (lf 1646665)) (lf 66528037642341) (lf 3522847)) (node (node (lf 128105521225897) (lf 135805256138832) (lf 128105521225897) (lf 128105521225897)) (lf 101553901350691461298487368) (lf 62129856897103) (lf 3195245))))))
set_option maxRecDepth 524288 in
private def p22483 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1eb43d047f187e632ba3d6c3d717591e8e1f68c3a8eff1eb43bf41d38f46074a3a7c7a30e9d1e263d187888efb1e8c3be476b8f461daa3e3c82f0f8d003e417800e8f0720bc3c144878fe2121a3efc7f10fbd1fa641a88168fc320d441947dd906a1fd23c8c83b0f21101640584048e9720743a547bf903a1efa3a4c82d0e911d1e41687468f9f20b440347cd905a1fa2331c81b0cc51f2e40c8662890f1f8424344058fba10121d1c7cd07451f263e583a28f8f1f241d1478b8f9e0e8a3a4c7c70745074e3c581d2801f1d24007474f8e9e003a3a5c74b001d1d1e3a3800e98470cfc1c88513005e0f1465e4c218d463082608c6a3184530163508c0489d70d1c2754bf38d4630425f7c6a317e5082e351820a97ab0e445f7437d86920df21bac34906e91c7e350871e8e331a8438c440d869610321b1c34706c51c76350871c816709cc05945678d46159a5e8c6a317a915ae351856a8ac71a8c2b146878d0e2f422b2c6a30ac90dee1a4837a86ef0d241bb450f869a143a1b0c34706c10da61a3836886cf0d1c1b34365868e0d92227c6a5089d31561a38cca847f0fd411f466f8cde315261ac34718693356116814d00f20ec40f04cd3809e0fbc668c22d00ed3096030811f014230940344ccf855603d414080cc999b07ec0e04ccb807e0f3c21a853d06d133262818c6a990712346414cc782960aaa635c3cf18d533161d283af0975330e0a68bfd031a00640568327066e01cc406c23105551fae3f5880c9983148c2988678997f0f3c1a3842906d130de1f9848909f230da627c3f5189d182e2db860a997b0d5c65dc7b30bc51d663d1875899731734117820e838f07f415541bf838e00540df423f809a08fc03b4cb782ba0aaa641c48b0cf11e8664183df07c22ef2147c28f0f5a1e8265ac6b508e91dde417877698fb173c63e4cb38b6616c4285856a99631ac43a24caf892a058465747e78fce202c3da4caf992a043a62ec14d18b932b615580fb0d7611d2655c23b055532a638782410c412f6611e8bd8994f013403b4ca58b9a083a651c5d10cf132860cd8212993f024455a4c9d81222aca64dc6b90e7d205e40b86629933006c0e04c97822a325600c8074990f08f42e68c86992708f403c4c918a22178a3f2c4ad0fca1f5262cc16118b11dbe417876e991f03ac0c74771903a1dc23bac775105a1eba646c5d11917173c33c4c29891230a2644c5cb0b9219e2643c215003601ea642c32b05561adc3a24c83975a2ea41f28ba2975b0f6c1ec8bac99032a9403f8afe98ff12540884c7d833e0852624c4ff189131ee38a84e898f30d3433c4c778b9a0ee263ac275036931ce14080d298e30cac0c74c6f881e12c2636c19b03791d8e3d1876298d710a425d4c69803601da633c23d00ed1f9641787e498cb1ad43a14c63891213a2630c23d18bf17340f04c5d81522ff262dc5cd042931660548495021d315e0ce820e98ab0a7433b856498a700bc28c81eb0ff71fec1ab4c51827a0642627c23700ed1dee405877a989b10b409f84bc989719343104c498e1a13a2623c6e50de219e2622c6b908e5310e0cd81c0988303dc21880ce86570cac19c82aa987f09cc1388024987b2f6c2f24c3b8ab20e5c1bc4c398e8a185c39f4c3782b2139261ac03d079e10dc1b14c3387a6171c1dc4c3182a6055c1554c2f879a00c40348bdb0bc5200e3f5880289d700fc1b344e789d60ebc273461587620edc27246118c2a18441dc4c0f8d420c3c607471b8d421c6a616c2cd041130ae28184be985313e425f47d18fa20e8a613c7b10fa91d5e40e87568fff20bc3ff4839907620e23d8c82f0f613096081883797ba1d6a412c7630f461ee23d5c7ab0f5a20da3cdc8250f35308e2cd8c2183ae159a60fc0f7019d09e60b58278983b107433c46bd8d320acc35e4c1b8626187a60cc5a10389305e3488288982b024c4d2427984d609e238bc6a10d921c5a409c08714451e3e409878e98270afc0e148238f4e205641288228ea31e3c40988268d7b1ab413b816b8f3220820b3c167054605aa346c7510f550b1634f868d058a1af23a9c753102a198a608c50b0acd1e6641a8798981f1b4c38d479f8ea61e7c14747f790761fda408c813102130364cc8c0b80fa26d2144c26d05112fd65fa8c0980fa301e0438085150d19a6334807d010e29d2602c6c90e31300e2e381e09803140c07b813b032107860cd820e833306640f04bff8f6a1dce405877297fb123c0874a19942e023c04c8a20942f285c0498ae08cd328640498ae88a931a8c0ed850d0ac9150e2a186690a912f7e1d1806917be1f1a150c2930542081a5fdc0a9021d2fe6349853e97ef11241bb47fb8f6e16343a6c74d0ff52fd65fa809b0126286a5facaf3012228823d9c8010f2b20743d9437986920de22b4c8130f29082e0eb8568840b081414a820a97e7077c285856497e308bc30f4bef867e0f14289802f06ad2fb61e285130bc52fae40587e697d30cfc1e2851d00720d5a5f3c68f0cf12f963db87878fd61e1a5f1c2cb04051eee41687ba97c318b42f14bdf905a1d6a3b2c82d0ec92f76416877497b7200c3f587608f0b20743c247ef8fe21fba5ecc3f500f52f5e350861917ab077c2b54bd3889e037423a4bd1855a09ac0d78276979f07fc0fb82aa979b0ab418c45558a121552354c6990d51) (ReplayFast.packedGroup 6 0x320c377842b097937ce042809b160937c62158c8287c701241f1806c9bdf0e441c58b9092ef13344bb4ded80fe2be26b6c6831ad9203e40a880e9bd71a8c350861a9bd301441bc4de7807603326f2c013002203a26f1c5b707b61d22625c70d18953786091847b020537063d88536898711e41ec87c6897b12f41d484c296d737045b54ddf8596081a61ec3cd187a01a26eec22d1bb70cc41324dd982622ff26ebc25d041d33ee23d8cfa9bab171c1094dd38a0e374619a81909b9f1d6c0344dcd86aa1f9c2564dcb87760d526e4c27d0199371e1d583a905ae044c6e2c01f0425370e023836e9b83024c53d4dbf81520b5c08945f78cfe1aa22f7c5ef075617da366c1df0ac907660128c3f03b20aaa365c6cb0d9a0ee26a9c03d072a354a6dec3010e0d36ee2b885549b7309046dbc15700f136d61a383cf077134c60278d309b671b04383431b85f60c6a308c6110e3136c615c869910460c6a6d7c6b50a0e11ba6d6c5c10be5333601f819b0a6a33326c4c03f1b1135c61a08d709b5713bc1ff4da98a9e36926d3c0a10e9e1f126d2c58d1b471d343e14da1862a1c7a6c6c5011b19367e36b84b88f3b1e3c3ce4d9d82b2063a612c64b1849330e0988cc29b0312246c04d9b8262123c25d4cdf883a10ac68144398872337a6ccc0fb01e60aaa5fdc12d02a22fea6cbc3f302b201d26cac6f30a0a12fc1db85ec9b270cec0c84d918b8a170c21a84230cf1363e19d8268900b1d243e947898f1220126b8c4830b6e35c26c6c6f30971362e29d81be9b1314ec65f4d878a760da46c2cd0b0be1360e3df87d69b030fcc2724d7f88f61f1a686c0a11a1934460ac8d109a7b173469e4d7d997a1e2a6b0c2191ac135ee218839b06c5034e21880d29ac316dc6bb8d6097cb2f940d8416382c601d26bcc3ab0036083a6bbc8030f1535d624983b89ae700e428e83589ae31efc3e44d6f889a0dda6b3c4311acd34261e184150a6e1f9c6844d6d85661ab23e6c7cd0fc535ae1cc8bac9a570d241cc86aa98bb028462e430f8da60c3c38c4537806e34aa292c5250a6e19e26b4c4291acf0e541b14d658a6a070a6b1c7bf0ef1358628e8be09abf13dc25c4d5d8ec601a25f0c5b717c1356e1f28748901b01d440680769a8335040344cab847232aa6acc16302ca0aaa406c311101934262788d089aaf087c03b4135826a02a40894cb786c60d94291842e98e708b410a4c5d828a1f7e24081028f97140425c40f981f231ca242c04b009a0aaa241c3e118b9057e0af8cb68837120c242841b0fbe1f2a6aac03d1aa70f4421883629aa3014c1554d4f888610326a6c19f0a1d352e107821303aa0c2c1214bad87da2eb21bdc55d06f53526618818c9a8f08a41074d45885a03426a1c505097d350641283569a0717142e1867898eb0f4c6814351881e0d4463a80d09a7f1d8c3e84d3d847a085269dc51106ad34e61a383d10771340e2f885f50de6197206bc3e11a05034606b801301a134de2e3820e9a6703ec0c845eb87a614e42938d3286b70f44292853706b6320c26085eb077130966128237047e055c0a98c31179e0cdc1334d35847a300a671c14d19c534ce64184bf09761b9c60e4cf98286047c67c4c41807a3102672c5c719c934ae1e18d2a9a630fbc03b4d2f882a02fa633c3f518cd34b637686789a5710541aa4d298d6a141c3a24d27807e14ec1b44d2587360d92691c7450e863486364871e9a3f0c3c369871e9a3b142c2b24d1b80ea012c1554d1988620da2689c6510a89069601583851a260d540d287b50ee6030a68bc19f042534563bd83a29a270cfc02383850e9e1ee41aa4d1187e613a2687c22d1805343624087d10efa040a685c5c50b8610be20f842f0cf1342623c84ac9a0f08ac1554d038a320e0c6814d058a320e441ab4d0386ae153c3d787bb06e134063dd875499cb0f44328852d0be1202e324880b0e1a339267fc1fd059d33f607b8cb58a0e32d267dc0a10242040a071c2ab01bf037c071802499f302840814cf78ab20dd267ac7af08f61d22679c3f5192533c6224837499df064c168821299db083c108819305a21d2c3bc810699d7064c168821499d30e141aa4ce787320de2672c3b70c351fe628384728fd31fa43fc4ce3825a2fea670c47b0209337e213867899bb04ac018806899b700f41b44bcd825a2f3266cc015041d14f6294853d0cf1335e24a880a8b2f10541ac45418d16165c2858540999f1a343314ccb8076333a65ec7eb0c1132a65ee847b1952040a657cbdd08f6041c654c00b0e91321e23d8c7b8142041a62ec54f06e1314e1b88c498c1230ee3f587c2985f0f3c01e843706d120661cb8c3481eb120440c40f181e203d41554c25846e0fd403c4bf787de013c03d4bd3803608525e6c0a9019d2eb62ac83789077013c3d1483587de013c03a483383f609a2417c2d107ea321a3fdc33f0ff520b61c88c52903b0184617481b8d4a2f4a40cc03118491af634186bc902f0fd4654480b87e23122403c3f118f51aae1f58bf68aab1a742aa4355867e0d521acc33f06b10d4e19f835286af0cfc1ab46998d321aaa357c6990d5d1ab634c86ac8e0f1a6c383437386820dca083c065020d0416032810486e30d041b8410380ca040a13bc26b04ed01b6031806c86df0d041b747f585ea2f32034c06100d11eb60968c5c8f43)) (q (ReplayFast.packedGroup 6 0x34ba64bc3f302c2325a77ec39117093bee1c28b7e9df30e145524d61867e3582062c27501893bde0cd87849a2b378c3e941c783ea071a3c2c2d70419046603284811a2a0462004c785001206c277ac6b50e7d3bce2808df09de3298404b8a869d77019475d4eef85ae0bc2776c30d02d13bae11e8d309dd30e3c773c391070a2e92772cab707062a92771c391156d3b866f884bb0df6320a6f8c4bf1be212f209ac48f02693b7e1198079060e099276ec1bf05d209a276dc26d04e207120b1c04b02c53b6604789c49daf0a1409c8ed586620bca769c04d10193b4635186a5009e0df2767c14d02213b36119815700e51dd629b877519f53b2e19b81ff04d1209629b882519b93b262e385f09d8f1374270846e9d8b1a8c1be4ec387a617b41db84b89d370e9474d4ec187b618bc1ff4ebf87c2370a75ec3d91d7712043a44e218ca2388275cc0471d2d3ade23d847916710516240814502093ad62e3822d04213ace2e38c95845a38b23f0c27304de044a3c9c7e10f252ff6098814d192a2ff2615c13d0dfa0f4c2478c2a9d63071417285f4825b171c0964eaf803e0432756c03b050a383a755c3a9076e17d2754c3f302b201e2753c54f18913a9600b802303793a8e1f9807a9d43199c33885449a3730c468d4e9f8d4a03941554e9d84c60994163820698530f4c37e813d185139861c183569c9b1a3c2a24cb7850a06fa5f2c03917c932be1cd8cb699530194657471780ca32a236ec7170db920de08f88369bc70efc6f14d9587a6365206bc03901ad202e1f8880a9a0b13fc72647a98a0a1ea235ec02d1a0910161a184048b2f00dc2cb426b84d61af2702c2b31cc130e61e38c389b7314147024d7b807a35ea6b9c3c51ae5353e1fa8db8892312446a74d67807a359a66ec3cb19b9335e0a88cd6990f04846434cbb878a32ec1ab4d4d8b8e3282161c5cf1a99032616180c89d370ec42f94e998eea0d5a729c3d31ca53a5e1c184829b8b123c09884be8e3b18b430444d98b8e17ca0a5c47909b104b616b8dc5021902a605482d5066204b409982d7076e1c7410982ed0422052c00d801504fa076274ac6950a7d3a4e11782648d570d243554e91845e38b260dcc1b0c353a3e0a78327031938ce01d8e329d1b14d42754e8b891a1492744c3d707120dc26afc4891abd04de24781370981309e61383fe9a13049c68442d5825e0b540a7810c9d0b05447424e8785a608ac1064e85892a3a0e097810e9d03171c73fc2d3042139f62a787fa9cf70e045f44e79889230da63cc04f1ad520c63a988310dbd31760278d2a980b0d2c63c4119823231720b2c165180939de2e682109ceb013c70d4e738b9a192c5f84e71868211e41ef87489cdf0e2c6b84d19807a34625fdc49517f539b62968afa9cd7123c0988cc89a4f0f446934d69879e35a25f2cbe506ad39a6224846c9ab711e46ad4c5f8716120a311c5b70c52178a30ec6230762187238ec0a9021910ee22584e486bb0d7429f83d308751b7638e8c0f06120bc2360c22f18bd0c6e36086dd0635399e15d86ac9ccb17e43834e6381ca05ba72ec6831cb92c46588812314651eae33e85890d591b763d586dc9cc31a0c13b4e158d06385272fc6030d8e36f272ec8231c29396e3d288390e0d396632a88329b6319f46d84dad8c8e36b2144c2c10d2a06e41444e578142030a72ac6530dea17ca729c6fd0be539461e680689c9f1e543e44e4d8e22056c27447dd8fba1ab2725c6fb0cf136fe1558cab05a6083206cc14d025e0b5c08640a5814a03640814133826636fa724c27b03fa06f2723c735032133c61f58cf09c27112470942db85b60832261c3bd0985391602484829bcf0a140548de69c872e6c0498a9e900b20141ff4c9980223262720c01b0a920de271fc3e106e131261f08c4906e138f628585629a03340402f4e3b803e044a71cc0eb09da063a71bc115003e0832628c33118a138d6056814b021d38ce14281bc98b304cc62c4e3182720cd417945398b8e38a2293c5390a4e19e2717c22d00f20ec41084e2d85ae08426e5c02f071e372a715c3c7006a0d5257dc39b08522bea3f4c5090a2616ec3f485549c53066c16b821286e3011c1b84e278dae1782712c075031e012c026832a9c4736640c74e218a5e17ba70fc14d106938760ac88349c370d241ca86aa9c331bd42f74d8d87a6363270bc48918653856159869886f7014c1bd47f98d6a1fe26a8c0511aa1384e24483eb09c5384640d846a9c1f066c0e24cf7809e0fbc1bb4b0f87da33da3eec7dd10412bf61e7836895f70f3c1b04aed827e0342575c6810d312b9e57d8ae715d6144c5764afb95f6146428e8b0e95f72bf428a8afa9c1b14f401f83689ba301f456f4cb181262c1a61cc3c507762ae241bc0a10062041c41b80688ddf1bbc6584af7827a0bc23d4c6f7187115a62b487a88193032457b4c399c0a37441db83350e7e30e4350842b1bee083a705c0931709382670389b5010a2772703c09b010e26c24f7c393071e27ba6e8cdd108ca38126f7c3931bdd381609e8e038dee12f26e8c13d1ba1380654b808d143937fe2908c829bfb1a9434f846e9bf728540508a129bf303840124df784e2067c641482d867e20b257bc697051101fe03f8a8f1452023455c407f80fe2e1c0408af680ff025403f8b0694f729ec28e8ad09beb) (q (ReplayFast.packedGroup 6 0x3e2609c3df1d752f660478b54905f024401340cd81ee00ec09c82851e0e392406681f51e39201e3168637178511fe2df847f0e911f9e2258de4865f36fc13d832f01f61aec67f477987b620ba3aac32f03211c0e2a58e888cc7024c01345af8a9618222a9c13d097913a6364871f1b420c4c5fb44b38ba2083a220c14d18250a3e21e846a848f1aec23941038ef21dc402d80be804f009c0818ef118722ae41238a8715760a3c525814d106a3be2147c62d1dc63be402783ef18ba2ad46ab8c70848f040c0138ee318f23be20f6c3e51d75071e27c8489100d06661e2833f16c22e245bf8be91e321eba06cc3c5067e2e0c5b08b8907ca1f9a013c1031de230e455c8a8701b2009c10f8199038e091c55d85b70c5a3c2c53a81ed1826292a123c19900222f620e3cef1020603640088d9715690666013821f02b2053455a8a4b096607b455d4027802201cc0088199156a009c19f8143029a292c03284811a6201dc55283d507ea2aec6b08f1914ea1ebc01d83551472103c3ba81c7156506661f9815900f503660818a87157230e4778845b157613a40cc821f03da292c123801901b1091e0818ef115722a1c22d8abb0b6e18b47858a75187213a40cc821f03da292c0a68075076238a20f6c3e50c5a16dc017899713360cfc03284811d7631c43e487c71afa1d543d78aa50f7e20242a785530aa20d541ab80471d7e182c55b840f0a3610f421f84410e0a1c0c55e86631b5e0a3c07581ed00bd0666778810318722ae4543845b157613a4017819900f201cc1d78019048e3a0c525424787ca16dc19f8ebb0f5e0d5420781c7156614dc51c8139183d071e281813d198906660818a8715723bc4017845b157630e427483e51a622a941238ab70b6e18b47858a75133a266419f815702a605340e38a4b00ca120475d8d2f0f5e1ef41aa83571d7e0dc42078511087a152c2d7804d033116be0ab8c311b321aec6d7865b0b5d13a6316802f02e201ac55a83f302b213f470e8d971d522a9400c821f09d22acc7428a4b014a28e407b8f2a98e30f9402785b7067e01942408ebb1afa1ebc2a58bd519ce2ada609ce2905ae04bc1db811090e70b5c76744e987c230dc244843d09d23afc38087c30fd6182a22dc23d18ce006c6524241848213f40ac83f5186e1224225845b09d2071c30b86190b5d20be2db8608895f3ca4257480b828620ba3f4c62b1e191f9e03284810f9b16dc79b470d8f5e2fa2377c5370fce136a15fc0750032033415f818889b711ec20a81210959133e2838c70896f1a9435084e6896700446334419847a3aa2081c38f01362a3c7788103151210641ea83db07ae0f645488a851516013c7984419931226341dd84190c4e18d43158a8d15262a4428386b507ea12cc54584ef08f2353c11f8d991a360a5c19c8c85031e06443a186d70286045c38084af0f9a136a259c6b50a0e0564386880b09ce1d0c2ad8f2e883300bc1dd84191b561f543d88be90a6e0d5c5378a330a223ab220cc989131a073e54583f302b213f45498d9702c63aa4026832b031e03ec6554103951e26244c68503039e040c31386350c562a345498a9107ea353c11f8d1b1b320a5c19c8c8503221bbc25b86e30966301463b41cf87ae0f645428e791515040e54783bb067e304c5458103152216dc0e78a85009e0fbc6988bfd043e291403284811d7635f43d7854b17aa339c54641cf951e040c54885b718262a2c28183bb067e073c1ff84190f5e1eec75d8dc3148a133426784c7029a04c42478ecf0e92347c43944199526372c209c40f1b71073e1dd833f0faa1f4c3d88ebb1b9629142078131198a2ff2081c1031dd62a12081c3f50bf22a3c6098a8b0a0600bc4c58989130e26341dd833f008e2ff46a7823f148a366468d806509020a5c549832b1802063c0c88a330286045c05081030ef21dec3ca87bf0e960e8c6e583571d12073c20984190fd1304e281802f131226341dd83f302b230dc244843d0892112c2748a851b861ef43d88be917aa0d5c5378a8d0a22365c7548011003601341898d990556071c609818e9e73153c2c64f379c9e2fa279ac0f71e6704e414280d091f323e447685070cb53cc6224815909fa139c1be861900f53cbe225832a99cf0fbc6734f2d887a30da795c139031536ae1ec8daa95db03dc5764dd9829a3762794c6d70e7d3c9e37b87448fe704e4197827d0322118406847b3878a0d5c3d985e68eff08f410742fd819a2c520a4c5b71ab5029629b87b517d61dcc3d78bdd082a0f1409080a108f61dd464380bf095a029417e814909ea1dfc3f94f2585a2041a78cc5b707c21d22697c5b707c21f1a5ffc53717fe34ba778cf191de13c862108f2095db10b45764f238ac20df2790c0ab09213c7e35a85ae9e3b029c6df4f0f80ca3c3a78dc14302093c6604d809914b53c5e1d880769a7707f413d8e49037e009c69d4f1580ca3af2789c19b04f60712788c753103d32f61fa86a10d4608f42e68624848f153c289862d0b6e0f141ab8cbb0ff61edc1238cbc9e1f11ec6f14d159a2a0ffa686c0651a192f9628e8be49e1b14747804f0b8072147410c8cba9e13036c1554f07833638ca782c025014e32aa781c7010c1538560b58e149e0316dc65d44e189c21cfa576c28515d93bfe18983050e7d3b461f78ed09a5f047401780ef0142) (ReplayFast.packedGroup 6 0x140c62847818d3e1a843a1435983221bdc1ac46b782a204bc16b8c7e89a720cc0c8400380fa000a1acc6b70979027e6a886aa8007024c1ac85d3006a0f1c1a78781013e2b9c1ab87b71006000c313864d160a2ba4584821d0b6e2fb2001c33f078e00d41ac8093013e174c1a78ae70f020d5c3d787b700062c143a6880300c20cec57481eb04ca08bc49b400386b2024c3c08035078e174c1a7809f15ce0d5c3dc87590ec60cec5828035078e2ba4580821d03d614140348be5022e000c2698190813f0d640498781067600d41e38061067e1eb428983570f6e1ebc3da880317ba1dcc36089330c4e2c242db85e10dae3b5c56e89411602356c20a812b1606250c13a80c3013e02847428ade92870bcc177812f05a2321c56f4941867636e409e8af7081e3b5416b827515be047c72b493392661b041ac80930f0200d41e387ad0a260d5c3db874d10061ebc19d8061067e09a40f18937961216dc3148d5b0bc2164c58186d70d4e13fc3a2493381260cec134826503f207cc5808505136a26e41158c51027a0aac419c0db031920be2db862918451eb6049835916091e061c88b048d6f11943a2460f8676193474944a380c21edc3d787b910061d243b185e7094601a211ac65507da15643078de9046a2f3a34ec33b1d251a6e1378c5a8cc716dc31585e28c1f195435b45518d6a348a1acc07d06b114ce22483eb09c90d662a88385071e0dfc3318655067600d41e38b01136a26e457f85070d6a1a6c2998ae9043a1a74400879506b2165c2078add01ee11d2299c6550676141c35a87450e861b240fd85b30b62142c299855d0cf211143fc8261062636622a8c07d0caa0cec30785510cc6195419d8035078e018419f80930cd22c045f488250f5e1ee456e876300d2048c6e88bfb16060994117814916111c3e35a85b28d6f0fb42ac8bad0b6237a402986b7055608d611a870f0c391a7632a8aff0d6a1d1436b869b0bce16dc26a8b088d37144428e85b303f62ba2331c33b0caa141435a8f268c1f087413481fb0cd1154632a833b106513561f685591ce5134e075805e883700d41e387b90ec601a43d78061067e16dc78c84a30f650dbe25c835188563072197c69b0d3a181a192c325057f1c443a14241842a31f4651419981920bca09ac14d031904463158f0081b3047c0f68dce819b2d5c28e8b4681730b5c09a40a5827e380a013c0270cc620bc5c389dd13c202946b080b9043a2d84630844117122cbc066819b07de013c67383990aba0ddc226832e819b16dc1e38035067e2e1477e851306ae1ebc70e81ed170502e66b080a50cc620bc5c38027078e00d4030833f01722c6407b80d918f231745c48b830b6e03345b081110eb61e043d7806917d235cc02e811706a104466ad81ed17021eb459740cd80c20afc066806881b3013c5c2851302223bf470e8835029a319c06c8b2e82230f1c01a82bf1dfa350205ccd61014a0fbc331882f170e009c1e3803500c20cfc05c80cd00d233746be40cd98ba2e0c63c8b8907ca2e1c2db804f19ce152c3b0875b0fd6356c0f6874917022cbc281814d17ee087c30784c909aa250a05cc3ef170a3bf428983c7006a0d5c3dc8daf1ab90296331882f13c227745c3802716fe3584088821d16c231840cd8b8903322e14066882f0cc635840138b87022208745b08b7f18c22e2477d85b708822cbc0b883c7006a0cfc03580b9170214dc0528c130f5d02e6331882f16fe35840138b87022208745b08c611712011c77d83e10b6e110459783c7067e02e43d787bb18260dbc7968b828173198c4178b87004e04446b0813d0a0608745b08b7f18c22e240cc8b851df6066c03389e113ba0f1c01a83571c5634ec2ec840f198a12f46dc865b017203cc6df8cab194d02e60c8893305d202e44a041999aae05fe3d787bb1d7104466b08663105e2e1c01383c7006a01840bf8b610a3a044458c8efb17d21ee43b18069022e09045c481990b6e1ecc36b84a318722e02120c11701ee27844ee83f518ce353c11f80190022372468d41119df60f1c01a8be9104a1ee45c087630a060444034417f9ac2198c4178b7f13b6277c5c38027078e00d4030833f1df605fc5c485b707c2090458c82bf00d21d6c3ae87bb0e921e541b8847706ae38ac2a88ce30a362cbc23d841a857f03dc08b8aed1702048c6f38b2e84830f1c01a8061067e20945c08503022201a43ad87bb0e92370c21e8241186e2e0a120cc13165e131c269814d026224da088c8251702045c6d7811f074a0ebc59784bf029a0444171818c82ff20bc3318d61004e2e1c5bf82bf170a3bec4f089dd07ea353c11f8d1b1b320a5c35d81fd04822c6414082cf18ce0064665817f1925090611f83f513ba27846a78d1b0d7636641e38035104a36bc5c080690a061d6c3ae87bb0f2a0d5c7158511081e11d4237843d1b860f7c5c182411d510afe4f089dd078e00d41c18d570f5e1ee45ee87bb0ec601a408b8eb917120fd46a7823f1a36366414b8daf163200ec14082bf199603440a1814d013e10b45978de1170136be4128d7d823e2e045fe8b2e819b033458c4d618cc620bc013808f169133fe2898cfe9aaf0f1c01a85131cc133fe1e380350c520e0c73e47418a0e1d02652c32b1a45321635a85070e8531c628084749873140c21684bc983f120441b40f98076)))) (q (q (ReplayFast.packedGroup 6 0x34042414cb1811e2a5a651c2bb03e132663a685908f131e242f14c8b87e6385a08ac14d00ea0ebc08a4bf1879a0efc54b4bed8ca63b223f6c77d0fd92f961c38f389787224c0d6889e903b145440e416387e6058a3f4c0390fd125f64bf897d05552c361168d3695ef0d341d383b50be639342f84ae18a3239f2508ca6508f2298a1c6cee507020e3455544f389e613bc5324a0f94c228e455a8d09156528361dd83c3156528261ed83d91599072e0a681ca939f1fac30345698ca615a24e1c6530a99207610e85b70c522072375c6eb1c9509a608a810f05c209a2094c129163d25ce115876292871224299476383f207cc15542db84560b6a26dc12f1ddd077629b87b517d61dcc20a87750142136c0a18e39017d019e03e806717d9044e058811283b307640ee82aa80cf1ecc4b9806700fa024c4ab876280cf1ecc4b989c300fa19441e38067012626e44da8a1912ae0cc4580826904ca14dc20a822b0f5e1ed45e78bdd17d6273c290852b0512250c36b86e9096219e423d8479015e37447428b02939f194470c8b0a938f19440fd852f1dba38824e1c07d12e6024c56e49c1891e04f416b8af702261bac37d801f0162322c10949bf873225ba4b9c07d1432024c07b89710a0e2c2a4b8c139066206424b7c4fd1cd125961ed8b0c92c3067410a47b380fa1eca4aec2e501a9256e370867892b31bf41e985f492af1944418c5c71ca51fee41183208f67010c65847878b8e03441728213003e0054067476395ba209458046658d461a7c2d8454d866609a228dc26d04e206f220dc3331cb10c8e115832304bd10062e68bf085fb3a1c5e78262836b0b5c716820d076e38ea066c22f18b502de0258bce8087024c0018035078e03342898bd50f6e1ee43c387630eb2023c03e8ae1080215340348b59189e00640088043016e1b045a340b7822e07ac0da805f04ea02dc07582fc88032f543d787bb000608745a386c119a62d6475c8b4e819b024c066800317b1033604780cc832f04cc1db8e2c819b024c28d80030ba600d41e389c3138e19940f181fb168e033410e8be917ca1edc0c981970f0e06d46698b4f080232e45ac4401806a0f1c3d787bb00c20cfc2db841b1e323afc3d986c308021a1441846658cca1b043fd494b8caa3c7a3fdc0930006146c3fd8b590b6e00d4116894b0a2232ec3138262929719944a5851a8ccb146c0498003138a27243328b59046e0fd43258c4f047e099c03c804b060e0cb415546658a36024c3fd866512ab08b413147fb800608743fd8b46929708b40f08c991e2d1fee11681e103360ec4106807704be00443c8c2df03791c3e32a870e8d3719542b4c33304c9146e001811180fa2862001c0031b5e34c40888ee9000636bc6988111044e195435a85070d360cec3a187450d923aa46918d1f1b423b3403c801b065f0ec410a4227871e0e145d541cb825e0622088c00319ea044400180350a3636bc69881cb1ac2078c0f981f9065e024c5e18a05140e2ea46188bd5008e01cc3dc804b0eb2017c07584ce8397146c1a780031b5e34c41ce811100d605c412285d30a86270419789610676259417b81cb1296082c4b781d1044e1e443d2831c83970bdc0e582b5044e15a418f451b9b5e0444197847f86761954132432f81262f2a088c111000636bc6988035065e15342db8171048a0d3c23f839d067632f4132895712aa082c31382f7063a256465d87a70c0a146c40a895d0e4a256c15c86ac822336bc08881fb197904466d7832f0cca000c6988ea90f420444251c33b04c911f61378271042904462db8003006a0f1c19f8dbf08fa14745f481110f5e128c5058bbf03da2edc6be8b408ccb16dc01a86270caa32ec28e8dbe8a9b16dc2898629197511fe2db803508fe32ec2898093178911fe3158ca288fb024c504432f800600d41e3821d065e36bc6e58d5d08fa144c1ab87af00060f1c030833f1d520784665819b19aa0ec42da81f303f23a1c106807704de012c68d89bf140e3af4506447d941e28440f08ccb03360ec40f981f91d0e346a197c32f000636bc698821d1b960d3c1ce8ea90ba600d41e3819b03c2332c743820d06620ec42e781e303e607e41378d1f04ca346c31386650a7e11f428987fb12c218144b9447d812627fa197c0031b5e34c475487a1043a372c1a7839d0b6e174c01a83c700c20cfc2a18b6b0a2618a41ab8d3b12e21edc3d7865710061fac3a68d5b08fe1d2419d8ae7065e11f412f81e30ff633fc2c9854d139e19f44184dcb8662099412f865503f636fe0498b709b5f08b400143378b6a3502119cea9046613f40ac84b71b2e01341f983369b3b07ec6654d7d8a06330a6b0cccb00050cde6cc8d1b066e36726aec09316dd35266658503066204f40fb81ff1a91355e1168ea89a8308b40f04cbd8662097a34dcc4f003608dc65e869b184934ee0498b6899eb313c00d8cb899970cc4653c22d04bd2dce0a88532938314742898b72937f26fc4e082aa95ff01f457f4ca38c522f12649c07d161531fe0ad84e498fb0b941094c5d83f63c1a001c07d0005307667a85368007000c0498b0a97f702847924bed81262c12576c1f30452097a574c13b18712b9e2db86290bc1277e050874693b71a8430e40a982660ecc054494195be047c56e49378a06154a499c2291b3120ce1178dda8f5b) (q (ReplayFast.packedGroup 6 0x10a4294821f1906098c12f86570e721cd425c441b956e26644ce8967152e05fc55c848315790c8e0b081e5016e106c55e42258eee321a0f2c95502c202dc1b581e51dce010c687832283cb25540b080b7048a01ac4ae808f093601841f08b4d16aa153c1c581370f7a1f0c3ff87eb0e9a36245ab85b7079a18a46ae8c490c0e0c0436289670a222b9c2c5858d0cfa079436f87930449259e01f8cbe92bb25540b080b712ba023c1e685b700c22d545a8854f071618a46ae8c4908f6087c77b8b2a92bb058405b808f1a1e2d5a21dc6550d6a140421d495592aa02dc0b083850086271c1914957807e0f3c1b24955811e2552062c40f0189255605b8161199a2d320b0c0b702c2024c4aa809914ce05fc6878a6892ab026405b809314da07ec32a89548907194c24144e5816212420b0c099012602dc52e8981145e260c1c484e514ce153c31781370f7a1f0c3df87ff0eee1fac3eb861114d216dc1df87791d82087c276816114c610a43fdc3cf18aa00fc57e85110a5217843c2cc831b3d058627983f300f2050c0b08cfb1481184601f898313020f446c3865314d913966668a5c85fb14d457d42c98a6a0e6c2d940b7859202dc1a782fd014a2724047899c85fb026404980b70776011c06b8a67130628bc4c0838100720f841a084e514d216dc3158be90f5e1e5411687bb0fae3afc1ff843d09da283c520806501423af46f1874714ca11dc0c983f302c6138c106820f1d0e0bf436983b50756195430844e58776011c06b8a670ca217e453686b51c321bd44e1833305120bbc3a2873d09f6347a241c5010de60f4c7618cdf0bd910ee1998f26816f02dc164c2c9168e023c53a42c98126026452c40b7821602dc1c480990126120c04c809307120e6c1648a690c5610ec536448394ce153c31781eb1a0204dc53487c307a21d342c6851117da29b221dc6550ada091435a833312ea259c192c2b90ff61aba164c9831302255a07ec4290a02194c3798d8d1d8603762458e8a816f00b4023810b068202dc58a8a6100c2037410e80fd16ae2c347598b5503262cac6d3813681bb298403089c9138a2c541a080dd16a20f2c66e875b0f7604dc5aa839b12ae2d5c2db8f191ab611dc23d8b5b16a62cac19986550d6a13ec1f9816108761d0c3a2832509ca1b243788bcf08862ffa09bc04718bd03760308b15005a011c1a083cf085203745aa838b1a02120c5ab87bd0dfa04dc595815f8142003c0c98b0c81bb10a41e789c9138a17e41cd8afb06c614c4291801301ba2d6a07ec21d19ca2d5a05bc02d0216023c51c80ef19fe2adc07e80b7156504661b083670756336205bcabd133226744ab8ab9079216dc1cd83330caa1ad40af841f016e148c2178c470e8a1cf427d86d10f0a2ad205bc6b50caa26644ce836b0bf216cc2d681f703fe15ac2868119156a0fcc27d83251ab202dc03a411987c20d0408c415f8d6a19541998999133a255c55c83c90b6e0e6c1f0834102be148c164836307561e1455a84fb12ba1d14235840b188d1e161e485b707c20d0464a42c986660f242db8999133a0f841a08013002a257455a81198232292c116878482bf26644ce836106ce16cc1d2801103ee07fc03a8d5902be2ad408c8a4a81fb0e6c4cc899d0bf20f3c2148afb06c614c42918013157a037664185010caa1ad425c847508d61b8c06e867901fa124414982c91a452ffe33c85230b652f662e38d38941f0b5c716820d076231a24aec4fb0922311c3a2495787a214b43288d85104b0f441cd87f18a5a0d822c7cc830819069604c8a5c823b27b4052410b82162d340498a5c8217023c04c8a96814b32c401c80a5021606941c280470b1e2ae45308a0d1566035c55b8651045a3ad45868eb305a2007c00d8015149604743f887af17ba33840a281431d462ad23f8c3570fe2144417385ee8fe30d5c1aa8511081e25742f7458f808e0f1c06b858f011e2d54212c651045a3ad4586801b084a01da2c7c08f16ad109613282e31d3506960858cb1014a0692134c3850a32153c0f58da51d7106960238039064609a44e28a61078e035c0d28b5484d30e1401c836b011e255c1ce8ab70a32153c0f58eb919fe1f0c075874d0b1e10b43538c711579069632883d3070a2c342e38ec9003e067c2f985110a561b9c1ab8df70cf21ebc212840d0f7610f475f410b996202945ec83850646042c58a8a6116a201841e38415025620940d28eb301422caa085c047070a023c51c8999141a2acc5078bff01ae0fcc5258ab7092a05843288edf0fe2058c64b810b179e09a25ecccb1014a011c1918c4d14c20f1c06b895717b1313601c808f147203bc2e38cff1ca6194455b432396ae05960478ab8814b32c469d8cb106460f141a0838500862fa43d780a5156608b40cb8a4b00ca11ec78c40a5870a2fa43d787bb1d7e10f402183c50b6e0d042fc842d0172292c03281ed1e322ad423b83f309ee36042718c4d014a05926b0cda506e1357602383e11cdd0c8e6588323070a010c530417f82fe2f52191c3231a770e140218a7486470c8c51c832d870a010a191c039070a011c077804317d226643dc875900be078c69d822d194e0c8c03b832d090934ee02183c50b6e0f841a083b107e62ad464ac119192a292a658ccb1169934062a78629071607ac28a8da51c7d33fe1c5804703d6) (ReplayFast.packedGroup 6 0x32645be862b16ed326631c862d1739325e1df8d148d5710f43fc437b88921aac299815b06f517ee2fd8370992b0f0c4ad437b86f635443c5cd99048d0d4e3c588050e92200c3d785e1094a0d4a63fc22f1ced31c633f857f0d5914ae327852a8b9f075412144b3807e066c0f084b30756173c34bc53d1c1a19e434b81c498d30e44021495b82420772376c5c7042114ae4ad8d030dda14ac2f7495b8be217cc295852112b5317e0328d5c98b719d433884988ccf199c3388546901f203c356463f8c7e2e2e2fc8bd09083180c31fc7070c7e20444204b738b0a06b45b549bf88920fac07b84fd1e420e6469589bf19e211cc21985570d7619e46a8849318fd0b1616284748fdb13f424a8b72829733ec3f6814a95272a4c5c54c5987520d1c6ba8cae93cf0eac4f34c55828633ea549c0931525303e312801b181e316a407c80f0c7d166e2cd820a936307544d8432184da0b04155431d86263482145c32105160c7213cc68304f235b2626c319104635b2625cc990f8530e60f381ef16d529662838a5892eb0f4c4ba4483807e120a062c17101892bde1a38af698270d046094663877e198a403c639100d1bbe1e186ee985f0ef46d54c0189863b6221bc03f086d0b6e1e082da97ff194c70c41c782b6071a5f8c04f19cd2fb62e68e908f570aec3d545978786165a4e2c4c3138928063c88a00979b0194676435b868e0d6a5afc3d11b0d2d461f08d70968f00b467f4b458e12186a53dc03d01ee10c45e64a7187ea08fc6a78d1a94b30ce469947798c561de238ec5b707ca1c72517c3411e3128461f88c4a8e830cec3a04a0d8eee33ea4f3c5cb195d18463d180110c21273e2db8d7717c1077601b81dc9393391461d89c38c52153c2db83e10c1126a64d48e4293630c4474f4981930229ea4d4c21d04362d7a4c1ce431506086453849818a26146453e49758de6350a174cc0102761e0c1748c3892bb142c1bc49579c3600446b4495581ee25ba4a5c1db0a1a159a3f8c19b1e091fa62c48d6c8fc301dc188807481c3102c07080b28f9b09c4137820c8f7f1e442e984c304e719cc336826f04da0cc4139813d0dfe0bba3cec03f03f610da3c8c0930f211e4e02783ef06f11e4623b89a88f0704ec07b8d448e6b026c4c446df87321b7a387c6fd0aa51b7e2ac85b08d8b279c27989b0864704c4191427384de09b4139461187a214b41cb836484e70cc4176411584de09cc08a458b807e0712279c27104de34f2261c09901262602066c27104de0332241c27104da14ec0e2447784e209bc6ea443784e209b46b2442787a20e5c3f8441b846e0fd42e086470c3d103624a8c968647123c3f042db87960f1c5ca4261871e010a0b0c39702c1065e01f8d6882c314d44ab414581320294669808f154904fe3ce8276816f0f145f840a5814a051409f8093018a02dc5aa816116ae08b42b48b5a82c327244e280611a020f346ae8b4704c20c8c5a8413f828a029406280b714c226044c18a67071204dc3df87d702c229a41df8d011d8229641918a63027e13cc6ae8c5900ca29020b0ca67026e1f0c3a68a610c5e0f443088d1914b214440f58be4828b058404981610052018405280c5016e0d044e289c9045a33946668b57168e0f3410e8145032e2d44595826102463c646e7426188f211ec5a98c591655058605280c5016e0f841a08a611302260c1c4822d19ca29a431583bf028a065c531813f148201947878d2f0fa61ef41ff8ebf09da29b421e843107361ad423540b987a235ea052c0c5014a02e40498a6714ba153c317817f077620b45348d0f14b102e605280c50172024c534822d0ad229b209fca63142211ec62c8a40817302941c480c5016e0d0405c822d18ba065c0498a5d14c629645208be91e1e1eba05cc0a50712031405b813f02c202e462e8261008608745a24261845a0efc31585b707c22974520806514b22fa428e80f90f6e1e5423b848110061f5c53285e107fe0fcc36b84ed00ee35e425f41618c5616dc0498a5d005e1fa465d8a590a2207ec65b40a5818a29845a6838500862d5c68780c5139202945a340f987c20d043e640d38a5637fa062c09902c202dc07c80c5011e034a0d9c9cf0f85034e1e88ce51a3214ec288803d156e29d45868137005a07ac00f81930f7a33fc3c180eb036609d406940c59a1e031207cc08f02c202dc54b8ab9045a03e453a8d01156e1a6c55e4145807a04fc61a8437185e0f3c2cf85230a621694641826109820ba437580ab01a903e601e8347045a26644ce819b03c2333410683ab076e174455b8d1905a214f409b8427015610343de8363004a1ddc026804b1e4203e422e82ab156a033c16d8117028a292a191c285027e30d421b8c2f079e034429484671dc107960fd85350e1d058604c834f016e0584687808f157205fc78381fb156d0586047899d014a29d2093c3c7141904762a5894a81df0ef426187d51b55031608e8b64816f02dc0b081e514c228e4077804700560c8c55b854f071604dc3de87c50ede1ec43ac805f03c6106c55981270a6e2a5c01f80c5157216dc3148c49043e066c106879104bd031669380c51b15106e0b081e506462adc1c58a3914c203bc0158047026e1f143ac805f03c602dc20d84831a1e2ae2241cab70716153c4cc899d0bf2174c2db817f0c522a5c62483cf18aa))) (q (ReplayFast.packedGroup 6 0x282c1a48bab00aa0ed41d383310dd207742f983830ca22f124ddc09101362af24dac331031d01ee655807a935b292c51c8121156526961e78429072a0d824d0c137146d264e5cf80931545263e0488b80931320bc5f9861a930b021c0498099144e365c533497d8d3e11aa39ac22d0e692106015841507860e446e646eb87c2314a165c2cb0dd50c1e0928b4b15110c06180824d10810c16183830500f119de12d867692f305d4145497787b6325a17bc24b05ee0c7a4bac2f70631208e15c831f104631c24a0c429097924de6a8837c890b13bc5a0407b890a01ea417c61b03be18823dfc94b0ace0d3401247558c9e1b842f642858dea0a1471846eb83aa0a6a08ac0f708620452249c429126d034e4ba864f01a636520f4c1e915c10a9e68d8d990ea906ce2a781b3026d049603e87bf0126049408f8493016a045c4a082a7105e140c37e85530dd63b540648c50854f140c4de89bb167a20bc198800318a206342698b3101f6332461883af054d20be0488b2e8dd7140c4de89bb0dd62cf40018b31079e00fc214841d0a522bf2375c3d30dfa17ae2f58eab097d10766f88ee1083a1baa3f8c3850f651f9635286a306e91efe0958093023e2cda3cec1f718611e4619a86f51a511be66608afa8a1f0f3c245848d19820d8421a850e86f7140c244837a8a1f0ebc1db8c830aae143c00d83788bdf320c2118c891b69060637a864f0bdd05a61498297030204240b44279856609e2374c6e90df230122aac19d047234da0e8c1d10c0a155239acdd9029a0064039412d825e04b21a9c33f077a0d4a33bc2c703aa0802339c94d162a0264543466d8a6a0e6c27545d1841e08440cf82d9085d167e2e882d9194116562a48bef1a6d162e2e383d11a9a066c29d803f1d61146e3f0816889e7014c2b0837889870ef43f283fe892729040498b2a886f011c06b430d878e035a14fc635184e2f520c2c03b0fe105b618680db09ba061468f823f02d9038e18880e285370c4478442918d0a09da139c49309c5039e0738df884e30f741ed8a2a837f0e14033405580aa06fa10bc5b707d21f4202ac21700aa30044cc42178b9603344da41bf88ee280202ac0550b9627ac0018998822b0e6c65a40558b96045402a80931815045606685ca80ab266402a899319a626d202ac9b500aa0e2401f898500220f5c1a08791077e130c0218673053a0a6c148829f189e04546cb89ad0e3e25f44d08d010c5616dc0328481134a1f1c40287bd073625dc6e14055868e033461f836b053a0a7c02a40cd845a1f32021c043037e11dc06689cd042e13cc4eb4217808609cc0df89e304e209b429a858a819b06fc021847713ca033410e8988837f11dc10b81bf019a280410c8984842f06fc066821b042e11dc4ea41bf88ee02440df804304e209b421b85a1038a00fc28d4437837e010c21b851b931e13ce0138e08837f010c14e8291041206fa139c4770ada010c2798658837f19dc336827104da06f40df803f0a7d010e23b804314020334139851b0126261228dc0cd00862804139826f04e20874106822d010e25e2139c9d1043a2662021c27104da09cc32a86510f3a07ec50081bd037e00442cf85950f7e09c4137899913d6010c1c282130e6a27ca139c4770cee19b4138826f04da09cc29f8cdf037d09ce138826f0a3503362e580cd181a09c45868a00819b172c60689dd138a172c06686550ba609ca331c3f309f2056463140cd8ba6172c4ee80cd0c4e195c331882f13de16dc4fe8043184626924fec093131d20be41789ea938b05144e2466393fa30540668c0d13fa32444ee8093132604dc68087bd130a1ffc50285110cc532463378ce693fb3034066866f13fa26641e68c9113e6339e1ca8792992327742db8627026e34043de89d10ffe3244502451b807e146a606c9b51819146e28d8cdf84ba0832417c9dd0b96194c4fe882f1401281601f8eda93bb0334502809313591cd61d883788d8b1e9c40a86ae819b033432684f38e6a27742798e06819b1cd436280cd13b926d6043809312f11b1636287910ba6033432f46c58bf2192c39a89dd010e1b1239ac09b010a13cc4da45cb8b96262404989dc8b97172c04a87348b9702444cc44078f4600441cb8b0f0756172c1b18365080e330266cc3ab0ba232ba65fc347069a0ed42a285470c9e2e4a65bcd130a8d2e4e1a383a70be6151a5aec111196d01361f9804c96ab37bc5c94b4b824229125a1c36d16e9060e0c18074962b023c4a6495393da02544c8494f970224fe0498a889277009c5fa4939970e12ae0498a8e894f129c25584a9094a24e2253c94f12a6129c49f44ab895624ea204c07517e902ce07080b3081211aa153c2a71da504a60948b1482372d7455f811b16852b8e1e88368809b013403a46038c0636f24a6c94d0122024c5a4494d94b6026c530409d8b12399a044c027129a0274044808d16a90276582809d15c52bd627884ef169125365a58af501162e12255c94d0956254a286c50d0a920e642b54cbb80a60fb47914a5f94d6029452f4cb79432020e043808314c132c65e785b297331a7c350873a97273ba45c983891731160e2888cb10b0615fc4444cb19116249c2c08918993304445338099156d1d46651867d0ea21aa2118c04d046201ca577caef1c0202546f64aef95062ddc0408aee96fb) (q (ReplayFast.packedGroup 6 0x741d6820903aa01dc5fa411b823605e60b28bf4823700d40458165003a0eb403b811b037a05e40e886170cb208144a68d4d1b2e347a0e8c347069207420bcc347069205e40e8cb55120105e61d6801d00ea01dc02186a10e520b2c0bc41bd8116278a0bcc1bd02ee05e446e41bd909a05ec429411b875a007403b81d5058e0822045c165068e168404581bd006a193c395811b123a2fd40138e430bbe22aa08dc16517ea06f401a864f01161bec163804302ca00741d6807700ea009c4d880350e720ecc1d6872b09c6193c1d3833505be0b8416b889b113a218425f84cd0952046a0dec08b0df60c0c2d085a70ada0d341a48c1102ca248c496891b006a193c324872b126217dc40f87f703a222ec0ea8243004e0b7c454408b8b42169c2d4856d069a0d246088165076a008c01a864f0c9206f428f889f1142229c44a867f05721ab4415868d011607f4109408b868e00741d6807711222bbc03f851d011507f644b8165003a0eb418585cf004e01d427d84e103fa0db444d451f876a0d1c0118983004e352a284c38f16fd138601a834b0692138227dc3470692009c4ec44e181ca113c27d84e083fb0d1c1a4809b1721022e12582f716c2022c57241bd83fa068401a864f0b42169c2d4856d069a0d24608804302ca0d1c00e83ad17ea009c03b80751c8626c4284891511ea227c46f81bd120d14262c088a1114e22a444a85090cfa0ae43ee851e8b030d1c1a485df11ce248c47f8909037b09445a1416582ca06f41da80231bad15364f188f684b70ed41d3834d068e096a0b2c349069a06f40b2856d18420ed41d3834713c62d5447d88f70aea15bc47e88f504b71a2c2f9853e82cb096c2bb81bd076a0e9c12d85ed004629b452086b10bb2096c0b282630b5905962a681bd0bb20ed41d3825b0bda0d242d580350e8a141c5ae8581013205922c0ca5f01262d5a2a6c0550d6217641da83a704b617b400e8c4f0a9a0dfc2c0454d875a0ed430d8deb069a0d2c2d680350e121532358c1bd0bb207dc1a6801d069215ac62780351a522d722ecc25b076a0e9c2f685850aef15dc4548a67114915de50285dd0bb2246a12dc577006a0ed41d3834d068e096c2f985430a7e2b840d086b30c432324135892684b700d400e83ad04b515de01a801d075a15dc310825b8afa26a41da83a70be6096a310c3b5074e17cc2c2cad101262f022bbc5770069160e4ba88b08aef174c1a383490aee096c1ce8b5511fe177444b425b837a096c1a381fb0b4615f4333873d0e8a2d7418984fb046e1c7a2bbc01d075a01dc2bb8b5d0afb0cec6944577875a007403b84a3193115363588678837b00d40de86550a99098e35a8034837b06f4122c34706922d544e641bd806a09141da83a7069a0d1c00e8349037a06842bb85d30ca6098c2f685451d4215cc33d8b55073a23ec47e8e67104e2044320863d0bf2158c47b86010bfa22c4480898506261c7a2bbc347037a06842a181a9868e0d245aa839d11ea06a444b41bd876a0e9c01180170aee15f40e081bd0be62b822bec577006a194c2be8ae11d4916063d98a29010e2ae22bec7550aef00d41a6834706922dac13382630c9a194c2b185430afa2452131c03504ce0ed41d3834704c615dc2f985428aef245c2bb89148ae70d341a389d084c70d341a4856703be098a133c3b5069a0eb41a485730b0a16044e28583123e159c2b181df0c421c9c13349c5869a0d1c1a4864d0ac627123aac023002e07022a6c54d0069120e2418b4a8a1b17143aa41db83b614324a1c4f7128513ce1f684f296e70f0c60e40d9806203625afc3c31b99270619189c0969700fc5af46658cca32ca595c62f17c905160b88144962b0d0469747f381ee1fca1aec69306b92bf61918cc2918b01642338858910b016402e884e835f23144428879035e21d243fc34d069223dc608887e95ef240c05d88c895c30d341a38e9495470d341a3868b0a8d29b61a38e4294cf175c44f49a980ee2d7216fc347076a008c00b898319420b7c60c81bc930726a44c14a4184b6083a505c88d11fe246c5b988cc940b245c2ef892894030ed401182df042527f612788948c270d341a4861317a123165e181a7035223124eccb7507122dda45bc8af04b222da4a9c95313b127be5aa88d893d70ed4011820e93cb0d341a488e1184221f24e2c39d11ed15fe490857f12291ba637489c5124d278e1a38349073927764608291855a0a422bec57d073a23d24ebc57b0afa23f24eac093150527463458544939b0e7443f49c58af622224c9c07d152d20361a3834916a90b8e17186fb876a008c10946e98aea15dc44546e783ae15aa01ac0350dce024c04c8a6c8dcf00d455e808f16b500d61a38993006a26ec549801d075a1b9c0438cd114591b9e0498034844f021c51641dd8d76203201ac9bb152600741d68349157a089c01a856d19a2019a01ac035165203dc1a489bb1526089c55e80031792282c02a8347003a0eb41ce884f00fa0164585887f00ea1f8403b81530ec6097457b403593762a4c55e80031792077402a86e90dce0f1c01a834917560ed41d983a70a0612e4207822706aa1ebc3dd85f31b5a19445e5813717891ba650583b3074e0d3460286fb0a060dba0eecabd03ba04bc1d98021021e053464941dd976e2d0455e812b13762a4c0018bc9078e) (ReplayFast.packedGroup 6 0x2d541278896817700d402b80bb02ca04041a683470692193c322839d0ac623dc0b4816b970a2dfc2a78b8882d30d240498a8d150a0d241a6856311ee153c5484101868e0d245aa864f006902ee0b280bb004e05e205dc165068e02264ea8b7680af015c01a807f017602243a286b513c622141224089806a02240b281008177015c01a808902ca02ec080c5070ce502ee01a83b3074e0d1c1a487450d6a11a42328b55048623c43e588ff11d612945c040579402015a044c07f0112222412988748113093c12b88a480af01fc02b81ad0ada0224080808b017621e412b88c8817700d413c826b03421bec17081af197e080c34980bb15ee094c44c41019116095c493405780ae00d419a826280af06b42b6807f0112015c445888d10f20acc0e886ad10561a3401a805504b61cf43a2887d189a0a2c4ba87f505f205d40bb887710f621b442f884702da13740b4829a80af022402e805711fa00d408088c50e8904fe145817510d10406044805702ca01640c1885880af01640808057035a15b40b2808900ba07240e88e6710561a3415d807f030600d41a683490e7a119c2d888d917ae160a080c13f1096069c4244057835a15b40b2808902d601740e481d11cce209c4088829006a0aec09f81a1069a0d1c19e83490e8a1cec18481cd1096215c422884f10a6068c0d5859907fa21545bb8641101e2dfc02b85d30baa176c5f485f90bfe18042a38667004e1ebc349871f15e61d943dd87470e92214426283e31d7e100c08086c30942121a0e6c165030700741d68bf5030619ca0e4c165035a01742b683471252233447f87e9104e204402c885b08ce244c1fe8b7703aa190209fc16b035a15b4044807f027e2234466892d00ba23fc2cc8923039a328c3c687991c0904fe0b581ad011201fc12681ad0ada022403f813f04d6222a09fc08903a208fc0b581ad00fe01740e482af0ada23f42cc8921039a04fc0f841c98ada35b43a8882700b201740e481cd10220a3448f859911f50a362b6834d0692190431e83fd0bf215ac332885508ce242a131c1650ce509362b6887911922334465805d0f56230441385990f1e231c0e68ca2847f174c0b28347047e2fd40138a82847f05941a381d501262dda0eac5d31275070e3158a9082d7059403f8023002e070c1da83a70bda05aa0d6c07f035a0752101c85f04ae219a0eac165011201fc10181d50413382c5464203869a0d242b38563047e05e20eac6e9110e247c2c48920835b0d1c1a489e3048a2d5412b88fa82d715dc0d78b62811301fc752808880430ed400b801d075a00841a4882f0f7e186a045c08b11120954471408b84ae096443e4089876a0e9c04485ed04c615ca044c07f02ca0d1c1a48aa304c60e745aa8245141623ec47a88c104ae06b42eb8b6280ff27ac14682c70406068415b807f0112075404581650aee09340b582911192249c135856d04110a461da83ad06921774148856d0c6e18d43148989171105ae2bb81a1069a0d245eb816b052217743104291912609ac453416b8ba60d341a3856d17f205ac2ee88a10aea229a0b5c8c9124e240c1598e0502d62baa146c20303420adc03f8089006a27ac045834d069215dc126873d17ae0a342ee88e31192249c70a8290851b224c45088a5114e15d4135420393d619dc01a89eb03aa059414682cd0d6a080a146c2c1051a0adc177428d811600d439e8745056e059400e83ad05e60a3420442c193d607540b28200856f01fc04583b5069a15dc0dc869517250a3626e816880ff0e9c04583b50be6059403f802714d9096e34f86a10e7906f60de8927037a247c2b88916837b15fc2b78575123102260458929056e02220b9c0971699022612d808b125227ac0ea8165076a0d1c1d683490112186c0de8172811305941a3808b12520d24044817391fe0fec5bf838516ed02261a4834d13d62f5c491816500aa022c1d683b504b637ac2fc8929074e02242d285ab0bda246c496803502e6239c396891307fa15dc5c34173857231c440f87f71b760a34411817702e6216c165887081130d241a689eb17ae248c0b2808b075a0ed412d8deb125200d41a380550bf20d341a587090cf219ec359892d0aea1aa45bc8b85104e0ff440889130c7a141c2e98088837b0d341a481bc84b7022c49489eb02ca0ed41d3834d068e0d245e8892304b617f449883130b9e0b042f682df004e2df45bd42df925205941a386330c5a009c5cd42c1875a00740b289eb069a0d245e88923011624a412d85fd12620c4c2e780750d420d1c02a82cb10b6016c47f85a50739096e4f5834d06922f44491808b1252059412d824d125a15d41608b8d0b4a23fc1fd8b888583022c15b892884b7022c494825b056f094c454425b81160ed41d385ed02ca15dc5c7424d8b46096a121c24312220fe447d424387f60ff447841fd869a0d2437341bd8b3a159a08dc8b704960934471408b837a046c47f834901160d1c5aa40e586960d24072844e83a31a1433e88ca8237022c1a48347073a022c0b2811b0532074208dc0430116046c0fe81e302ca00741d6880d10fe236416085f90c0a196445885d303aa0adc1658be300ea090c1858d4c856f213c6168177056e23f433e831a8583046c0fe81650116203446c82fb1b6620f43cc820503a2068416089dc83fb059404582c703a3))))) (q (q (q (ReplayFast.packedGroup 6 0x3ec079807a847f1b5c11f412d829a04b2121c6f7047f0cd469442039e221a620fec44f0ff107c628182a68183103c06041e9845e17345e641d98caa363a0eac5cd045e28420e8c33112b507363798b9901a5072609b8da31655070e335842b1c2107061478dc2837b171c4ac41b989120fcc0bc41b18c72070a0d7c2d71c6d06b6194871118c906ae0328d7e835333d45ae41a785b2084206fc1830931005e00b80de81c7005c07140e7802e039a0c2c0170309068e00b8c768307005c365417b802e30ca0bcc0170771009600b802482ef33bc64341758c9a10020b9c479098505b67798df50dc60d4425d416987021bba006c00d07421e240d84165882a12b201cc03903d104fe4a68b5d012633d452f411b8b8e3952080c0171915039635189da81771b84696409d825e21ca045c619063902061c2850880ff10fc202405d802e0c4c0ec4059806204940344057879a188a01ac08115e1008e16b812f1d5e0852010c6a512f900761c2838f174d005e01a801d002e1ccc398802100461a4404e807f00ae016415c805d05f6022c18c409d8a960d341a3856d0dd206f40dc854481171e9c40a8057013a016203fc057003a005c39980e480bb008c02b80590572005c00e87230e6624ac12c805d00fe20ac346831f02ea0bac435407f80b2008400b801d0e461ccc49585750175017600e802300ae005c39182e50201008e02c802100ae005c00e87230e66008c49588cf0aea09646b6882b0d1a1fd446b82e712f221aa011c01d002e1ccc02b80e500ae0bec02e802300ae0bec02c82b9002e0074399807f11a6022c72e831e811705d4173886680ff016402b82fb057200842ba8c4c8047015c02c82b90042005c00e87230e66232445e857500fe008c33086ad10561a3418f817505ce218a03fc2b9107e210c40a868d0d5a0c7c34081771186118c425405d80ae0bec02c80210a96005c00e87310e661b1c03f88c900ba05a203fc2b9069a0d1c3fa8c4d0f4e15b40de879b0d1e15140d08e0480bb0ae441f8843102a1a343fa831f119205dc2ba884b0d5a118c0b240598042015c00b801d0e461cc43998927125e09642fe82fb00b2232c02e88d50d8e396c3fa405d80ae005c00e873100b21c8c49780210e66249c2fe8259075a0ed42a5861b0d9e09bc46582ad05f60ed41d3834d068e0d2c45383190f4e1e943cd88390d0e1c1c48c86610d1e09dc33c81a113d239542a34059802e00743918731125e008439989270bfa015c12c805905ca235202cc2fb0d8e1c1c421868d05d604fa010c057002e007439187310e660d341a48059124e24bc490825905f600842b6808b0d7e1b3c02e88d507f623f42ce888b056a01fc18c408b802e0074398805912421a8c1a6834b0116232c13686910cf1022e00b801d0e62016449086a300ae1ccc49382590e4624bc1a6834b011623541378c4681170bec1a683490fea1b1c03fc7a51072397c3838b8b1171016602b8017003a1c8c399834d069201fc48f892b00420bec2b6811b119235b440f8821105620e43cc868d00b2022c137829d11a615ac3638e648117007400b873311921a8c02b834d069619e434789170d0e229202cc057002e0074391873312560bec02c86bf0d9e1c1c46985f90fea07f4045411b803a005c3998723004215b402b892b05f61a8c15c8059069a0d2c1a4826d0d2219e435f86af103e20ac41c868d0e0e0c642fc8bd1023501fe03f86a3003a0d341a58055188d02ee02b809d85721aba03fc07f00ae0ae400b801d0e46249412c82fb013a231c05d86c5063d02ee0ba82eb10c9027615c8c4c80ff005c00e87230e6615b42c380210a99015e00e80170e661c8c02c88e311d21cc4472805700fe0d2c1a68c4680ff09b413788bf11a20acc341807f107e205404e86ad0ada15d44f2407f8d8e0bfc1a683490c061c1c05d88ae80af016400b801d0e4623a439988e3076a0eb43518deb11c217f428389cb0132281a011c16d1191005e03f801d069a0d240b9817903c6008c3478689006a193432a8016804705e40b9807f006a00740f1834d068e0d2432686530caa1cbc29f80178ac6005c1338056802f19540f18023002e07040d48b6a82f305cc03f8179006a19541224179876a008c0b98dd700fd05ce02c801d069a0d2c02a80350f02311a0b6c8cf02d30d341a486030e0e22b42fc85fd17a2231a0b2c6811185040617d82f511ad03961288259114902ee2fc85fd17a2238203fc035003a0d341a586f50b96311c1a3893b12a500861a683490042158a02ec34d06921afc367830111aa22e417f863e80b30b8c00e4057923215ec48a401d806a02ec02b807f068e0d2400e856d048a0e745aa82550492236445887370c26275c47b401d82ca2fd41d6801d00ea059403f80570176040402c805d068e091401386490d6a05a443e872b111e03940b68d97013605ca0b6c09b172d039626284cd01ca22020b4c88d02f605a40bd888d111619f415c86ad10521fbc04d84f482d313140728881099a223c3928d1f111621ec17a8db080bb220c39c887d04a221d202cc0bb00ae0164395825513f9016605d825502d205b477a80bb04aa05a402e846700b2213202ec1690176095402e88d882db0d1c1a4839d13dd05a605d8165012e0cd44a641018176015c03f8347069200d43278245073a) (q (ReplayFast.packedGroup 6 0x8742078e8d16c102561ef847913c201543dd8a2f1ce22e242da809481c30cd4283829b163204ac23c83cd00c22e141578b891aba20745bf80e116c10abe19a850713c201545388a5901f61ae43a282eb059e3184102429b81ee04e40c8421987fa2e020fac5570b59077e1bf8c2e812b011c40b83f5047a187c2a5855b06e20dcc6cc82b28013077c004809512760bd20efc0091276024454b41c388520f3c280829b00421be20c3c1391881002604d800882db141409e833506b10026004809115710026004818702da18dc4038c611be505b616f816d01220ff455e416d830e0b7c0b68bf5052203861ca803f009e33dc0cd844101c105b61fd800905be061c0b6808b193a2fd423c81c304362a9463084411576317c52541c388f202445528c611146357455d41878012061c31b816c830f002410282ad0432251a0b6c091156d022e1e683c91565002600482df17ea172c4dd82cd1a62141c2048bf110761ad40ef823b1949002616f8009022a26ea004c39b05be002401f85350cda0d9420f83a517ea172c4dd82cd0d6a141c0fe82c90b5a07d46188d1b00f20c1477f808b190900261cd82df07f62fd42e589bb059a1ad42838009079e10a457d81c306c632d4291801101f6320c0b68a710f9605f40c38073063a3212004c9bb0d6a0b1c1cd8009083e07f404884050b5a0abc2d941fd852e03ec0fe40098a0e1ad416685cb17ea086465a846b01f6206c53886750f420afc048802b08f20f2453a8aa51576079c1a080090a2216b437385b280132f844e78009100110162918999157a267420240e7803e039a10cc219043629d2201c9a517de1e4a1fdc3fb0806024c5454405866a1012205c39919f910261cc80f3089a1fe2202cc471a51100e04d83fa88030e6c35a87a3161e15641f680110d4a11142d689e7168a33021fec6f70925068e3d481a287f7327c5c141bb812606ea1bac09b06e90d26049834887c3024c1f043f99aaa1fcc10343e394ca024c5a943e1813229aa1e0c1df06f90dd60498a908693021c51542db87320d241944113825e044a147c44506e903a604980e8824f0b6c093828f152d0ee61138b0b00fa2af2074c08712f502be0578d9901d105961e1816484470f9411141b387c206ca14fc3bb053d0db6032836c81cf004c073429b891a0a6a1dac64f0f210ece32a857c85f70fbc17d4255878209521d6c03f0d2d0e9e23e85d086f70e641bd429f87220a7a1d0c62b12ed0db619f8b72863f00cc63a4313872e143a10bc063042d0bfe3e684b28583005c0b7427b85fe2bfc552408d827e2d3a01ac4fd1a2100ce0468d35011a0c7c01986c1006903a622380e881cf102c07341bb86262a92073c0e7089d06de13d81b703760b021adc7e50651043e0a6810e869b13bc56743299aa235bc155431f86520c7a070c0e100490d2e21980d086931a947624347809e0c043c942f981260be219ec4210a4d0a3e1e0828e844f024c11343298d820232193c3910a6d0c06229837c85f7013c3c9845906f906a60ad871509cd023617d808d00662a941938033011a0bec5528aff05f60234019830113ea27cc61281a88603023401982fb154a0c04193c09116fd0c06046803305f62a94019830115fd0bee1948bf505f6023419389990c860fb42e08559183637ac184432998f20c9a17dc32718f22fd463c80550c860fb42e08559183637ac308856d011a06a417d806706fe2eb47658d50864f0c7c1f68647045e10042b08e9c863f3bac5fa43038286323a046c09306063bac0468bf486370944509408d96ba021c04643099ad60144184408d811a28b218cc08714390c266a88bcf0d761b7a046c33b01190c0e049803306060c24189c09b15090c2632380991bba04fa181c03305ff024c0438a1e84b7146c03a408d8c8e3a4a01ac03519022dfa01ac035143e02345424035812a00d2019c25b05be0dac17f80330603106c4a58b0c85ff096c5ae42fb93262be217cc09b15190bd604d8a828577105401b8b5e84b70aec12d42cd85ea026c16642f5933a02444f042e38dfa124a166c0931319096e5fa803306d6096a160c01705550afe4c78ab2806700cc0d482cc80670b3402a82c1057e024c32185c100661e4451642bf8b820b34321805500660b042b68a2119ca0afa170c099027d0b7e4a680970ce50b660a68cf28597026c16542cd85762fd2165c09314650b1e0488a3885830b04162c06b16b90b06321883318110afe0df8af880670fd46f58c24806300cc0188b168577170415bcc6700361dfa15ac50307a61e0c09d80f7056a10b41368dfd073a33141ad8cda856b140c574878301ee10b437982c485670dfc35542af83ae0802086c01902190ab661c8b8503d62d82148c0f7052107961cd81e484c7140413142a78662066c1168e8719962bb410781f90762346a14ec41f06c50a6e37187ca84e710bc3898272852310c4799428f87760ef454c428d9b821ef2111c2230e0a183213cc52506c109be2888ae284d718bc31d8a9084cf141c6c942638dee250212dc647045e32e463f826512960c9c19d84010c3a0fc4369871a84b308b42e38bcc84af03cc0aa87e684ab0efc1de8ac284a712340bc425181ee25c2127c13d0839093627f865306520afa124c33b0a0e1542072c64b046e0394612424586821d243dd85fa80f7) (ReplayFast.packedGroup 6 0xb7c02782471b2e174c13cc6590011091e70f84ab009e365c1f7804f1da2126c02a83950f2633dc22282371a72316c3668076846f0f442e28d0b04f108c604f8bf482eb189c00440f18ca61d0205acd3f19b9008e0a68022815304e4078405382ea014a04fc371016a027c66980a8844b0ef47608ad483970f444128bef06c1014e0e58052815b02b401241e3872a0a7204fc09f16b905463518cf0813f078c0a8862b0b6e02a42fc8055072a014c0498087144e28941c984ef145a141c476822480a70e541f58e1b089213f467887e50022014c68e856506ca19c41d4853309c6056c38c809f1b323112112c4ef11de03ba0f1c0a900aa024c19885f90396021c5168655049208ac1324151812605441e880870b8e395451641cb872e0fac70d844909fa1f94029824702b61e2c1944151810e28a2054c0a900aa05440a2813f044a18ac2db809303960d041ed83bd04660fec0f18ac9149e04dc0d587bc83c70e241a083bd09de03bc1ee806514a1072e02a80a902a2051409f82250c5616dc04983db0bf22aac1c989950662174c1de823303962aa452482af09de30bc03288050faa1f5c00080050eee1d5c1168ca704ca078c32b805f0a0e03ac14d818f18aa28da112c231071202a4052834100aa054431585b7012617e411983fb046e019407789a3044908de4bf8224846302a40498055028a04fc4ca85f9044b08b41cd8331194e09940ff81f70b36168461882c3023238bc21786d5074d072e198814d039608c46cc8ecd00320b520a8c23702a2024c13f80a504660e2405283db077a0cc4116858b1d66377475a8ca70aaa15a431382d107f20d341ff83dd0faa29441128a3a84ff0e2405283bd15a20f742778233159508de0498aad05c2024c6ee865315610546049823702a1008e1168022846f0294198838906820f6c1de839b0466339456589ab09de11e41168ca7141e099452986270b42019440281190b6a0e9a0a8c09319ca2ab2054c23701260b84054827b008e0e241a080870c5616dc1ed83bd12f6289c1ee854f026e06cc68084ed09de1bac3de87010cd2289410f81ab142a0544273844305fd02a60548ccd0cd102a6043897b06620f6c13d804707120d0431585b70ba617e41de849b034200b40548a1304fe28546fd806508f606ac07788050fa21ef451284ed0efa1d3c6e18cfb190e064c21e814305a21854109427f825e1adc16b8dc707ee0bc41768183182e09fc52c86fe81530cc407b8187027202a44b8801f014e062427e816f9d0e05ba18dcc8d074d08de049823704f6021c514897b144e089c32984830cd207ac0e4851117fd08de0438ce5145102d61b880b506360f841b880b5046e0c6c69882e08637015467a809319a60de455783fb14aa01941c4834108f213bc1ec83bd066208b41328627185e20143ea85b50eee084410782d1003e321c18d43fb845a283a1f6c39519ed0de61198acc8637061c51f4309845a2c3417bc01b00e509ce0088cae816b021c05a424787d613f470d84490a66004430a8c5883bf0cc427e82be835303ec123417587e206a41ca87e481e303c413940b586e22d741a4809300aa0c2451284ef016a289c0b881df0736287c1c482270676141c35a896312da0ae4357882b0d1a0bdc117895e816b024c0198a290c6a0e4c18482eb144a11e461787db0fa61f5c3a687bb0eae05d450f8341008e370c21e86c10cd207ac28a85930d4e02d4016805f142603ac218846f0a0e089a05ac0930b9a08bc05a802b17da28546fd8121179905d60498033145218d41c98a25185e1f6c3a683ed072a1b0433481eb0a2a16342a5822f0b9a05d460783788613024c07484fd0352287c184831b0126285423d8047068202d40158dfb024207a2184ccd7044d09ce21c80ce83530e5427983ed09fa112467881a90abe3664139896e83bf0fb41ca87e50c9615642038c1b0611052e2778835028633ec0a5877b087a1f640ef8cf6870f0fbc027844d0892096a1b8c05501260e1c1b88318804706bc1db802286e3026452e8371013229741de84ef19a62a541a0838907ba2a741fd87d3045a10041c08a9e88033c3c52381b5825e06d21fdc3bd09de0f6c1ff86271bb90f7609b8d831d810e1e0498aa119ea0c621c0c6511bb90dce283829a86e308cc54d43598bea1bd417a434b8c9200220b9c4ef02e503861ec80e0864b1ccc72342f58cbe00cc32e4039870600e2175c3dd07b22892164c3bf07ae0e046138e7a858f144c2db8352857f0544159c12f03190a1e143834a855f11ec23c8b3484330ebc67140e187ba259204acac114a21dd451d4009801224e416f80e107f602541ec80091526141c0b68219151213bc49d8a83072a08fc5198bf5106a33dc0a1814d087a052c522423f872a04e46b3803d01ee0a442188c41074a0d9c23a80190a820de2070c09507f6002410c8a85071224ec5fa8a8315260cd4283829b146605b45498507130e262c0b88a8909de04d40708a8d07361ad44b1832512d903862778635121a038209ac117026a0c1a10cc09301290386277847906820f6431a838712d203bc261828b0b7616e420b8411199d025616f8009150e2a4c1fd893b17ea2ddc10c83350a0e0a6c58c8029079a018402a8479025603841cd8c851a5208fc157809516fe100427442af879a1d6c3f18e510962))) (q (ReplayFast.packedGroup 6 0x289c08784370a3207ac35e882d04f61edc3da87950a961d345f587d70b2630bc76086a7144a28b4276824d07d611243f68653067624dc50a874501f6296423d86d708de045c637411d810e28641da822681df171c68f8210817300d402a8261017205840b48099027e03bc4d782a681df04fc01a826100aa068c11980ef19aa25fc15340ef8c5616dc1ed8261071e0eec19f806508f606ac07783a106a60b1c3de8aa915920d342888e8903f604720d1c13f006a098402a899f054d05a6130808714320d2413d817f144e07ec0ec8a2c82c3334c05c803504c20e3c02a8271010e03a450c8349102618ac0b08a2509de30bc14f87d5144e1ec429b8c5d1425058631585b70fda2854032847b06da0b1c50989bf144d02e601a826100aa02e40b08099027e068c5628aaf06f213bc1fd8a5502d22b6c1988373147d068e130838f067e16dc31581a314ee08cc53c80ef185e01943ea8a430f620534116853700f2086451841a38c5616dc130838f07760cfc28e8be90f6e1ebc3ca88030fae178436b83db07fe08b475481a3185e0d3455483b30391068e55f81ed004629320b0c261067e204c334808714320d2413d8e7b0c560b243d784ef1e1e289435b8a148173334c01a8261071e0eec19f8669010e28641a488130a3a2fa42db862b0f6e1ebc4018f0f0662178450a86d709b500d605c89d50172091c01a816107ea0f3c16f81a31525058601a8247017206c40b082df059a024c1ba81bb048a3624547424587120d041ed8055077e18ac2db8257151610a42818e6b0ff609145224161836200d412380b900aa05840498255151d05860b08ed10a76349c6c8831e836300d412380b903620b7c04982e3151d06c61e78055077e0b7c166809306ea29bc0d883db0b6e095454283891a022a3412b8a8b08522bec73585030a22148c2988a451906304c25c87fd1c4d095e3318c371d521c0421e821f0c1630ec6e1425581260dd416f85d31c3a09e416f8e1d15160fbc5fe8a45106a050c698821f059a01541cb881906261e4c165854b01421de440487770fbe045c6644035817200d449f424781722fd20b6c64d02d907c609e84891991057e09e8cc88173024c05c8cf5017200d418c8cf516ba204c2148db9044d02e601a80550172091c049815e836704f40f841a588a233da0afca99034a2a844c88255153a06cc54f850315fa291c0328cd3152a0ad41a08047026e28d43de802b02bd06ce54e862f13220efc2db81b31536140c57e8a4700ca12046ae8cd3152906ce70e8663152a1c040d9425593223522123c0b901260c62120c4f71c2505460a8837a839f0cc44e041738caa321205cc035017205cc02a81cf04820b8c17041c9959229e40f581c884830b8402a81cf048208b421483311b72195c132424583da1ff2120c055039e01541e7822d0a0610a457d839b0a4614c401083631906004400a8cc909723344118c2e7065d073e04981cf154e2b140788ac1046209046878a7684832a9c560899f03d6072428883d11d6a2c342e38015033e17d41b486cf085d08c609b87c30fd60294023838904aa2b0c1ee85b71a02270c0d98a77043e3aa455f84c916a2019466a8a4c839f024c0e78aa7158a02944cf8231074a2b1c32a833b0766321412486c904e63b32118cac5014a2b1c32a833b07663214124831d1b6d073e0498aa7158a08cc052417399a602e20a5cd1f05dd03861ca8402817300d402a80b901c2052c04381730126070e5148c2916b905ce04980871456287c5ae84f90c5616dc1c4897b077e05cc3348ccd144e04dc2a787bd18921ffc10f87fb08460bfa0b9ca1f16ba13e44bd83cf1a02289c214839b02e60d8c115822904ae32b20b9c429079e357c57d839b0a620d8c00980150922090436786f881c300d405c809301c103f6621897303c103860438957144502e601a80550172024c0a583cf01c203f41df808712f628ac5128a1f0712011c5ae84291cd62854032848116a22c5451387bd07362bec1138dc306c6148c29881c3087a004c2c740fd8296021c4bd8a2901fa089a05cc03500aa052c5ae8395134a35a40088429079e02e20a5c093102502e609e85030171043e513862f145503c6562862f158102e6010841d198a2572059cd1f0dba1bd4178409f8dea03c202ec0fb099d00d604f814b046200d40dd82df05b210640498a4500ca00cc1c48341151605d407785b5056d00d604f89d50462052c04f83bd00aa0b7c16681bb01260dd41a08389006a2914032847b017224e42db862b0742357458a824709da2a343de8a8b15260e6c75f8ea902c6365c0ac804d0d6a0454267843d0166004407d805d09cd02e604982cd05be01540e78a4508f601941c483d7077a13bc1ee8a8d104a02e420782ed02e612b412287e2806b0dd404981bb059a0b7c02a814d021e24e42db862b048e2a2c1f984951d52103402684fd006a0c2c6cc8e25061d091e1c48341077a13bc07783dd151a0e6c47c410f821e091c545410f87a205341c483bd09de0f74546839b0a5a0d94009801100ea0ebc097810e848f0fcc24a8bd88297052c04f89d48297027c1188eeb05be091c73a82af02ea0b5470f809305962a2c504814b14890bb624d830716210b5608a8a92855f0e5c3c985571da201541e884270a5a10bc2868a92853b0cd462382f0848f) (q (ReplayFast.packedGroup 6 0x8c5e5426980462e0a132c023169109860118b3a84b7008c5ad425780462cc212ac023162509360118ade8493008c59e424780462cfa122c0231659090e0118b388467008c59b422780462d02112c023166508660118b2e841f008c5dc41fb80462f120f9c02313fd076e0118ba883b3008c5d141d580462c720e6c02316cd07260118ba4838f008c55241c380462e820e0c02316fd06ee01189f48363008c5d541a380462d920ccc02316d106260118b608303008c5b8416d80462c5a0b4c02314e9058e0118b6e82c3008c4e9415780462a5a09fc023150d04ee0118ab6826b008c4ce411d80462b72087c023161104060118b0281e3008c58240e980462c02072c023136503560118a2081a7008c58340c980462bca04dc52f030102663298d8e812b0b4c63f40938662136a043c3a5051d008e04d8022809b35346018c431c1e15541858320806b04f437e8ed518a20324387402f998e063a011c0231526008c0498035127601341e9898d0132296c02a86f30a0a021c53785eb0126008c0438a6f012a2a2c026809914b600d449d83d30a0a1bcc6e28a45090200bc1c783bb022e04ec16585c709b23534327831f05a2144474c8c7a810f013404980990046296c282803512761bcc06a803315220f4c0438a1b131a0eec02a80e5097a12fc06983af05f210dc41681bb0a960d1a072c0230126013404c813d14b503560118093006a24ec019804d0132296c02a862704d62a4c17c8505027a073204ac0870126013401180351436040449d405f8656326a026c02305be01340118a92809b008c01a809517ea024c544804d151613bc23c8507066a0ed414d82f9059604d4420404d8126008c1668bf5006a0e3c02a83f302b213fc0b18e25009a0cac07b8d9900be125468240c18076300c707828103090256011893b0069017e5448a45192a28ca011c095004600d402f809919a604fc1a78ddd045a343c2e3820f0036067c03b83af0a061bf41e985f5097210ac65b40b987a6030202fc095004600d402a80b90132334c09f805f012603541dd8aad15a2039467a8ad681cb26ac21b82a714f9035604980e5045a2b6432a824901aa055c071c3b100f10356116833b0caa09246428ecd1a3e2f4a02fc0d519a604fc1dd826101c603a41ec805f01e2140c67a833f15a626bc19b8bd515fa1ebc75d8a5481e3098428180f115fa26540bf89a681e316dc130802f071e0eec078817f14a2304c3d78ad508260d52078c3bb067e29245558f150f5e2f5202fc34f073a0984017838f07760cfc4c0854306ae1ebc3dc87950eb21f5c0788cf504c200bc1c78ad3155e29fc02381eb15b6017c09e80eb1ba503c63dd88f307b216dc3158de31d760ffc26584c7128a370c0a68a4881d309845648aa902fe33d456640e39b3a03943d08261005e0e3c1dd833f01c6140c0748a3f135e2abc53f8afd008e2fa452a87af0f7201940508ebb0e9e16d40c9822d041d03a639a85b704c20e3c07480f1045a1a6c52b40f18b6e00bc1c783bb18261ebc1aa8be9081e36e454040e987760cfc5248a731e2a1c32071c2611346352206accd305d204fa00bc3ef002d02e604c809500aa08cc0874095812602e4011803500aa021c5ae809514520f4c51680c18ca61bcc26c4095945a02540b68a2a812b289417580c1144e0a7c516833b17aa1edc40184ed0f5e144c4bd83bb067e16dc0bf81ed012a2b9c13d8a150dae123c0988e351d1e371425e819114b21d8c1d28d9908ae35441e0825e8183030451582270c96090a060c503012a07ec0ec82268173024c05c8023010e070a05ccb5d017200d40118055069203043608261010e289c5ea87af0f761edc3a685130c6a0fc407484f90ba60e3c1dd834f0cd2150c0f5882d0b26152c11785cd0d4e0b0c312871306a2035450f839d07ae070206ac1c7128611247638cbb1b3103061a483f1010e03043608668818309841c78be90f5e1eec26a8e730e06287a05ccb5d006a0984011805509f2021c07480950172287c0bf8a2703f604f41988c51197a06341888932817313e4130808705d2284c074862b0b6e00bc1dd837b144e144c5ea87b70f6a200c3b9813d066231442f082bf01d61b5c6fd82f30aa609d406040958c5616dc1c783bb0cd214745f487b7100604f41988c510bc21b5c0cc84bc802f013c41a838704b60ddc1be81db002d008e049802319ea2d740118035010e204c04a82eb144a13bc043803314520a7c513864b0d3a28b204ac08703aa28b2011c03500aa02e407180930132008c04a83e11bba194c56d40958132024c078811d021e08cc017838f0776334c1168ddd1d6a2c342e383090ca6007c00d8015028605341a68077044a0e943ea87d30f621eec1aa83570a6e103c28885f505ca0b9c06a89a10129047604c8381021f334c09f40f194c60e0456080f119a6343c553826914ed008e56b8ac314d2008c13f8cd31559008e087802314a5043e1168ea9159613bc4d5838f0dde28f407b83310272097c0c481ff0f39038e05c803500aa024c04388131452043c1138093010e0d2450c811d0c5e03a41c783bb0ca60cec2838d8f04ca07cc0fc80e31426074429b8a150f5e1e543dd87d7026e30bc13d87ed1449038e01d80f7031e066c071411d938e289a087c09310260d240438a1901d20e3c1dd8669023a) (ReplayFast.packedGroup 6 0x74404182e3005e051c0a582af07d202b41b685b7055203fc24d838f1a1a001467d877b0ed201b410f833f02ae0e5438b835100021db43fe80a1026a0de40358507029e03ac05f80bd04ea103c19d833f02ae0aa41b6869b023204ec2888ae70dae12941778ed501b621ba0a7c50706760e540c7825f0d36053c239846d0d660c6a0a7c4451cc60bfc150414b80fa01ac5ae8351025f0cec1b940ad80fa020c0568c0906a20f640358b5d01330cec04c8bff013e1bd4144814a815b01f424d806b1aa6055c0938bf500d62d742e3819d00fa011404182e3005e051c0e883e907b203dc056876700da087c1a88c030ca603bc74e40ad80fa020c171802f028e11e41ec83510f621ddc2e380ef04ce04ec08b86bd020a05a41688ca0805f0b1403e835301060f6401781691dee02b409d8351180e044e28386b50caa0cec18e40ad83a201f429c836d0b6e0aa404182e307b2018c2b68279015a055c19f8d5b0f5e0efa056c07d0a720aa41b6808305c611e403181d11aba071c01f8a7b0ada077c2838ef7026a0de40cd822b045236640898d51015a0aaa089c395007e07e435c8c6d188611cc23a82830a5211141ae8c8d04f9024e0978112805f01f41a9802f043e06d2017c07d06a6020c0e880930b6e0db4604802f06a1024e041806b03be024c5fa802f8b8e01f4283813506f20f6419d8653033a00bc32984a281df194c19d85070d6a05cc18e80ee812701f40ef8507010607441ec836d18120cec04986270c5204ec35a831d1a46053c0d7409383be074403e836d18120cec154850701060b8c23c83e900c6079409d80930ffa1d943e78d5b1ce2182c304833f000a071c0ab806d072a050c26884d7031e22cc477890f120a07ac2bc825d08be2542049c51515ce1b5c04941e587d207947818173867605ca0f2c6b50a0e0f64031806b10121f1c5fa833b0caa0c7445a41df80fa0d420e8c3d900fa0dd2041c07d010601f414e816903be0cfc1ec837503a20db40f2847b07521df41438c08853b077c1e1833f07b201f41ba81d106da16dc03183e903ca11ec3a487af0a3a0a9c5f48597081e0dfc1a882af12aa33f41c64287826a0de40cd82870286056c0aa8cfb0ec638cc157428789fa08360cd83311d0e063c5768d9883cb01f40f241d180fa07440f2c6b706a5074660481df03ca0744604807d07ae0aba0f2c07d026a13f41bf83850722071c09d84491a56006c02881a90115077e143806b17ea01f41bc8053038e0a741ec83750792018c0ef8169041a0d4c23d8d5d027607941a8420d80fa0de402981c7026a0f641ba8383199a04ec1c589c9043e0bfa0efc1df00fa0de402981c707b20dd414e802d068216dc1f481350792011427e806306a611ec1d187c90ef602ac03e8353026a0de403182af0142321c67d874b05a2050c0c983311d0e063c499820c853b0f6403e8375053a01f41b6813b00d633945fa429d89fa01f41b6837900a6071c042813f053a0d4c09b87bd0eee126c198829b055e0e3c0508cfb060600ac09b87bd0ede02fc5a3840f1a4e05a214ec07d010a077c09f428780fa055a06bc3070412035c0c4427d8336328416e83ac8227024c16b86f102260a746468d16815710c407b818702720a1c00f80ab014e03446468e8704fa067415543f7845639fa1c1c41f09c900861cd83cf0a062bec21485110a4614c401087850bcd0c6e20f831a851b02846438ceb0e9505f6207870e805f08ac18e8d990d7200ba084ce9707060a3206dc17d0212036c7764057843a145402b8068828b0d540a28374814b0d84052808c818b0f8c13980c503b10f86095812304a90e7e1988ddd1a1e2c342aa8ca70ca2007c00a8ddf073e081a1eec03d02ad0f6e048808881830244134404d80760304025804c87b301f460382c50c1e0d420afc50308522bec01085310a46320c0af401d800600743d943d789fa09421dfc3bf06d90f0603e82ae877f2f5409d43bd879a0162191c323079e366c1ce85c907750e7e09c8dc8873b123c0bc40df81be05e2154c49b0796008c1b6405797b6015a057c2a9015d0a9e1e2839c811711dc04541518732054211fcd53047d00361cf800c819b0334153419d833a351a089c497022506de13681b6877710d42f741d18786074201cc63100710ea61e48216835f38b41db81ae873b0cfc1f480630b6e0e721d3c54f18950036000800c863b1d0c18e874487430f0c06b439d9c9e35ca045c5c71a6e351c68340238046022a156c023055900c601180308727008c75b416b804605aa1c7c023135904a601181288713008c5e34387804626f21bec02314050dee01189f886f3008c4cc43778046265a1bac02315750dc6011899a86db008c55c436180462d621abc023136d0d560118a6086a7008c525435180462af21a6c02316450d260118a06868f008c4fd4337804626e2197c02316d90ca60118ba68643008c5dd431980462f22188c02316ad0c3e0118b24860f008c5c442f980462782179c02315650bc60118bb285db008c5d842eb80462eda172c023175d0b8e0118ab485c3008c5df42d980462e4216ac02317290b2e0118b968593008c57c42c780462c6a161c02313d90afe0118b20856f008c59342b580462c7a157c02314710a7e0118b28851f008c58c427f80462e72139c023177909c60118bb484d7)))) (q (q (ReplayFast.packedGroup 6 0x56427f84b707e601ec7124085831202440b4407b82b213fc273871107e612dc03d408388ae3892038c45d1c4901be04d85270015018e048815680af0e3c09283e1056901360e08219051e0d044ef40318796008c178401d8122071a002c01d00ae001407484f101e1001600e8057010a0e9424d83f5003a001402b83ef018a09e4013810b012635ec0378341011a020c1e48061043602b401880690eb6023c1e4804d07c5015e002801d07620ebc1d284ed00ae0fd41f78063055202d4048809d00e20df419780cd1271027604e8392816b04d40b480cd004e09e4049815680e302440388d41004e09e404480938a6a00fc692407180aa01840b181cd030205840c48d5d06762dac35a86551a460a4c060406380ae0fd4002801d074a13b40318251004e09e46bd83db02ad00b61a0802d0b6e340409d806117bd018e1fa83ef076201c41e483d500c6024c13582e103620d4414f85b708f20d04030821d0169024e02a822d03420cec07680c105261ae46918093042103b63508129069205cc68081f281830cec11680c11a3e05cc0768207194d03b6152806a80c70fd40048279059a172c031405d852e0a5402e406387ea196c35a83b1066a024c03182108183258410a8c3105ed024e19a82d31a3e1cfc173832514b2134c6cc8cab18ad01c618c832907120db40488939045a0cec12880710b0a1ad40b986551a3e348c10a801b1d9901c6187813702961ef40a1814d0eee33ec1244063847601c411c8e2280af001400e84ed00c60ec406483af01a603f433483b917ea00a41e480e908f2000c08c821d181a047404980ab021e041441b82d1042231fc080811300ae0392031c0d301920ee41d88063007e02be08c800317e9018e0cd821303c20c2c16883c901d211e4606811d066a38a414d810f058204141068837043602f2002c14f003a0014031808d95ea09a2037c1d909e20232031c01d000a02440424005829e04cc1f784ed02aa00140e3804700de018c09f406f87de0e940e3803306ea04d41bc8c030b16155411d807100de055c6cc818f099e0ce405781850a560abc084813a80c704cc1f781c702d2011c01983a506ea0074171837106ee079c1da813b071604dc2a7863107422d1c3e187c502ae1fac3a682230b1a16442888517057a1a6468c881f055e03b43cf8221032a074a002c14f003a03040a7813307de0014022c0910381001623c8155029e04cc1f78033003a13b40488307000a01141da8208808b0be401983070b96011c1e5856d0212035c022828e800b02240318189000a082409b8b470f7a03ac3bb8335025a374c09c818f043233e414740058c9e1ad41cd88250a5a00142d94155829e05464dd8a92829f04cc1f78033003a3ad4168814f018a377418486530ca2050c17081b106a207ec0a68485026e048c6b18ce0818b031427880a4829f04cc1f78033003a09cc13584f10ca63774052413387620e941dc8e5517e903f60958123020a04cc087401d87e60ee400e8bf507620e9472a401d87e62d741f980c907e2040406983b9181a04741f583a509da007408c80fd0c4e18b431480bd01ca06b41cd86b502e6137c38587f908d632bc079835f196103f61f983f10202034c1f5827b0772303408e83b109da054410d821d029e02f4334815502b600fc0ce876301fa06dc63641518b6e034c01483cb00c22fd40b381510bc9059e06983cb00c21b5c24e83b31aba039200ec01d17e9054661e87fd093e28ba0a7c3f301a6303425b821b043a02f4106866882972d1c07589b4828f03a41908003004d002e1ac85f0800f0f240058007029105061dd83cf0b920e72094ced1037500060008356823b000419b411980020b22087c00104990416000811c8203000408740f18002285a074c0010201039600080f081b7000407440d580020392069c00101a9032600080d2817b000406440ad825604a2042c35509e20b8a041c31109e20c8203ec54f12d501ae0ce83f70555018e687858b011101460488354809b05241b040458b3e3cd419e804c8003021403e813f058a01f4000805102ae011403e81f105c501460e8806300a2000403e843b06a10146028807d038e05fc09d40638002011403e82e309ee04d402a805103a216dc1f485d307d61124120894312ae1c0418a8157058a054409d83bf0c521edc3f586070a9624dc07d8c508003000403e82f2808b0b14022800100fa0ba41794045858a0f04022806b17ea01f400082f3026a073a022c00100fa0bcc0228157027a098c1a8404580fa0d4c0158045014212040a3800105e6140c02883d906ea16dc1f384c500c601ac19f83c5010a343410b813f022e1d3c0c98331031a134c0b7406d876e170c2e285e906dd014603e836d00fa301c0ef807d000202e417940498a06093a017c2970546014416d40058b5a107c0eb81fd0401000600282c5181201f404183d90002045c19880b3013e0d42000c005058a302403e8001038e020c171802f08f207441a8807d05c6051c024806d0f8a01f41ec80ef026e04ea036c3e90ed61df40368105043e0b443764005858a302403e8001038e0d0404182e3005e051c23c81d106da0ea43be8cfb06a204bc15740019812074403e80ad06da16dc154808305c600bc0a380ff07d2126c035814b055e0e3c686800102ce050442e400180fa) (q (ReplayFast.packedGroup 6 0xd3417482ec801b0064001801500361e840088061010e0084006858504c2083c0e483cd0b6e08742408341162a00b406c87bd02460d34174809c801b008400c801500361e84008800d06522d1c07580490f5a00c2024c001026e1ef43bb8011008e0c347218341010e092400a801b064212041be805500c21f1c2da822d01560c3c0388210801b07ac0088061010e0f3468086290b6e087428a81d9044a178c00684811aed008600c80150036004413981db07120d041e6821d01260adc097826a8033000400a8019069203340b1401980320084001801500360044030808700920cbc1228199039a01645b54049800200640108003002a01240f980cc80930004043801500360124029801100c2012c6ae81290199014e1c982e5090208ca025c00106fa0332024c001002a0124066837d00a60b0a024c001002a01544b383cf0a52012c0948048809701a40f9804a80d3005400d801100c2021c0258387068e0df402cc4811ab9012e00080cd002900660008021002a00441e68018804300046878001002a3774329818080330df4066832e8007000c00080150702000400a833100aa0df41168ca703ee07fc618807900e60ec4025806a8007000c1a08015003606c4089847e8007000400a808b00361e8404380190042000c1c380cd0489000e00080150022000c02c81a30586033202cc01500aa0e6c0af801500b210c408a866d030101660008481008e00441e68029010e015c1168ccd02c605b42db80a11a1a050c0718bcc8043000400a8129019a073200cc0150022000c1e6808b0052021c10e8019044a076c16c85b701b20e6c0f681d5186a1d6c03481c28033004410e801500060f34045805500c2021c00c80590ec21d6c40180930b6e03640a48257004208ca049c0010022021c02c875d0eb6011c0148061048e028460f8c130e960b442da819318e5006600880150006022c00c827f056e045413540198022087400a8003079a00a404385b700320b1c12b82e918260b543ad8069824601a200cc5b7002a021c00c8255022a089a00cc001073600441e6801500360154014808718261ff43ad802100d2015c0918187086235ec07b837b0032029c0738471074a0772045c001002a006c3d08055002201840438243068e09cc0ec83410116051c19082cb079a16dc0668199043a024c02c80ab057d024e00d87610eb6200c3a4802108f60b92045c4250001005600a8093000233d40524053802231a40294015811e0046000808706a6022c0a2801b05c6120404981c7016a02bc00082af00560f7c023834101520db409a8055010e08b467a80cd06ea05a42db8d0102760e6c0118503079e10a457d83630a4614c40088015190601dc63582310971008e00082af06a6120403282f30046015c1d187c91a1a1dec146814301c502d60e3808706a6120409a8055015602be0008157070a02a41b680b7010e0d4c032813519ea03341ba80f902d102a600080a9015e377204ac0011a620e5417d8095039502be3298350815b1c7c3688252815300040198144813b0bb409b81c2813720d40004095800211840d2402f896a00ba049ccd3000102366988000811733d4000408787f60002029c0011da227c44fb832d134d007e1c58ea6800f0004025815d00e900061dc800101b6001c05c8bf4800f2d7406980c9015e000406d8b5d027a098c1dc400181a604445fa801b01d211e40698001006603241e48c0d023a001c08c8bed0d8217341178cb918fe02540ce810f0cd2069c00f8015033e0b4410e883701520412003c3b9000200cc0648c0d023a1ecc3f88c6906fe09ec11a80e48003022c06980910202034c029808d08f202f40008055011e0f2c08c80f1000e04ac091810514f6043a003c11d00520184034821d0cd20cc401f8ccd0336167c57680e51d0e357413d8395000e14f468e808703c5001e1ca803f1e260d941d2835a8003034c05e84790b6e0f2c03087610eb61d743af8803145e356c003877117d6034c046811904f611e4014808f07720ccc06a800106860d140788507047e041409580930dae1b6c36c83b30ea603943cb87a5103a0a2c46d84a5018602fc15882768127141c11f810502560e54606811d0b6e0f2c258840f0126189c31480e50d6a0ecc23586f10dca111433c8cc103e9024e2f08c3d0a2208742758668811b023c05e800301e1014e1dc808d01ca0324069809302320e4437a808f01e2141c19a84db00a6043a049c0c907a2046c5fa408d97ea032404583b9098a03bc5ae408b81a603a400d811081070534159407b890203d4405883680e304945fd4067837a1484024402f83062f9a00dc08300e213f406986b7021e00bc08c807b0662000c064801b0722014e14d8c95020900be03880d301061adc606805304f62fd40238341021e048c23d802907960184606811d01560414050802f019207a40808a2f1aba1d6c0728059199a0874334402f8b8e0f4472a83b8803701c407285c701a613f4606811d033a06fc033827b06fe0fac2248d2b005e06a400d808a810701c406d848909f2034c03d813d185203240018c6b023101ee5fa80719aae01c454989bb00e3015403d815909fe12dc1f9808300f6056427f84b707e601c403d808d09fe11d407d844b02b212dc6558ea8811b01ec0ac84ff096e0fcc22f8e2480f7) (ReplayFast.packedGroup 6 0x23c6158074801f009403a800f00e6034c28383350001003e009802500ea006c00780fd001e029401c802f005100e6044801300720e6c04c800f014a0f2404e85b7004a01d400d807907ca0074045802b0126015401d803f1d1a14d42078cd90242066c0e2821304ea0b4472b8ca90ed900ee025821d0051003e0128075001e0ed4069400f8072026400e808b01420194009809d005601a401d80530682011c09b87bd0eee003c2e38176807702241e88013007203fc01280750036024c02a8021072a04040668445046e037c2ca85f48073022401c80a50126015401d8053004205ec18985c702f60374057403b8072029400e808b004a01d4014811f003601e424080a100ca004c04e802b0682011c01d8069026e1ef43bb800f020e064c1688dd4807739b404440398112009403a8029003601e42408065002602741e6802f043a012c01c80531aba0bf40344039832e0222017c3cd0112004c04e85b70ba603fc0128075003601e41f2801d0116036407a83bd0682050c3b080530fd602dc10f80fd00120e5c31385af0199004e044802500ea006c03c801d0116024c02a8033014a00e404c802900760f34009807b00e5004e1e780a9018204c4247832302820e7400980b106d213042e4802e807300cc052801d0116009403a801b00f20f2401c8073005201ec01dc02900660294076821d009500e60128075015200c4035402582e2039a00ec02500720072012c0e7004a02f401d80390216009401e89bb008900ee01e8025073203142268445017e155c2ae80390216193c02a803a808b0e64062844d088a02fc2ab855d00aa034c327803a807b009400d803d0816021c004403d804e10c4031403b865602ec6944025804a009c031803d01de00ec01c8044807b00ec01c8045086200f40108019072a03341b38bef00ed00ee01280270072071c0ab83dd004200642188395019a0d9c28580ef0d9a01da012c0e7007200946a9801c804b020c01980f70072049c01280630076071c014813b06ea0bcc0f78631012e013c0b4882d0a9603ac09c8787094d025e0128f34807704e4012808301ee00e408580d104da024404c80d30a0e025c01d8281019e029c0598c02812f03a402786f5094d00960198025012e0422012c0390196031c012801d803a014a012c0190156152401240ab8032008418080cc812f025c28380f70316296402a8039021602ac04881c700e2023204bc03902160154029809b011a296403880aa8107020c04b82e900e9025e0418085811e00a2041c09705d2014200ac631002900e6073808300720a440314083821200e4142802680df009c031403985d200e2031c063011100e6023806f0106035c031804700de020c06b8027006602140938091027600e41ba40d7813202241e180270066035a041c06f0106022406983b5004d020e048835100de020c1da80271c85020e03785d3004e055a037c06f010604541a8406b80d60122041c06f02d20bcc027813b0716006c17183df0052079c01e843101060dd4054803306da03e428a8d6100d617342a5861f0c4a027c39085070272129a041c38b00523404318836d04de0052037c36b00de013c07480910132020c052803307a2038c68c8a7b1c7a01cc09181391279020e034804b1a02039404e406f81220454069401183de0042000c0830001000e001806e821704a4000404580060112084c00302a10216001808480f701ec000410583720002005c00300150136001804c82030fb400040d78006035a07ec00304f103ee001834a81f3000c0ba40f183660002077ceeb000103b66308000802f005c00040e181c20002004c003001103ae17d800081d3000c15640e780060b7a040c0030101039622d800081c7000c0b540db8aaa000206ac3050001034e0018a92819b1e4c00040c98fc20002062ccf70001009e0008003004d030e76880008183376400040bf97e2000205ecc79000102e668d8000816f2fdc00040b59d9e0002059ccab000102be001831e815730c4000407780ee0002054c3f5000102960018938813f000c17a40898006022204ec003060d0266001894e8127000c17c408b80060a3a043c0030cb501e6001826880eb000c132407380060862038c239000101ae11e800080d3000c104405984760002029c0030381013e00182048097000c0c4404980f2000201ac075000100c60a68000805b054c0004029800604fa010c3ef000100660278000802b07bc6d4813680230e9c09b400d8e7e31f41674003800233d40008cd30002005400d80110052021c0068003048e09cc0ed84810682011c00c82710246008402482b680430004016800c8033000400181db008e0d040438247002a006c1398481001a004401482e9056e04940244003810e00c400c8003001a00841128035002a006c04c8226806b021c0088047061a095c1c3801500aa02aa018c003003200340108015003600440438031022e049409183310166027c01a8b4701d6064428182ea806b075417481c2806300340188001002a377432981b080630064001800d0042068400a801b010e04dc3de87770062014c28180348063000475a830905a23c6a010c1c90682011c0008021010e098400a801b041e1204008802900620d34024c0a104b100c6000802d873e0052010c08704c2005400881250246))) (q (ReplayFast.packedGroup 5 0xd42002c0010066006401483790276004c09a82e302ae00141a84009800e0244004809f0086000401980190276004c09a82e302ae00161ba847907220c9c06d8d090f6a0d545f58021002e059400280488013000c00080290276003c0198375026a027c073850707a2010c00385c70b16036c0278027066a002c6cc800d126a14440e3805b00290006011802900120074043804b01ce0cd4000401d805200240168649004a096a001c0250005004604a800c8007000c01e801b062e001c014801d005600cc1a8837106ee0bcc009813505c60dd409d85070c62092c0108157001a071c09b801f0f8216fc017838b002200542de867f0572080a017c4790822028c03f40218006004c1798391064e32543d783530f7600c409b80208057006c011c0e501f9007600d82e306a20ed418b8001805a0d441ba83e506da16dc009802b0a0e00bc0e38341008e00d400e800106a50076001836d003a03fc0114035800600b41a8836d005e071c1a0837507ca16dc17984790552004c00d80f90a0e1ad410f8035006e0d4c6868c1303561f8c404860b0e021344257403586a204d400d80090086141c018818f007e03cc059402f800600b41ba801305e6001c05f808d0136152c10f814300621c741a98a0d101100b600d803b06a100362e383950202162c01780cd089a013c69b866f03961b34059805908aa115c338871f0019006600180188043026c0e340178006045c01b803105ae043400b401980520bca00bc0b500620ebc01a4003800e26ec012800700a20ff403780070122000c07381351062010c1e98066800720c404f804d069e00e401083d3106200cc00c80c90186010c2808045020a02b41ce809b011a1bcc00e80710006010400b802d00be02e2001c3d3004205e4245848d018620c40218002809b00e4019815701c2023201cc13b038e0e2c003803306ea00e400a404b80520b8a024c0d5067202e2022c3ab00d900463188010807f0a6402e403d80a2001a01dc03301f500de00e8056805f008472040298122001a013c0591d01004e00e82ae801f07bc003c00f00aa0074049808b0052004c04c812b010a01d400d807908f2009c04080530a6e0aec02380d30f5e001401d8031000e01740598048804f021403a800f005200740458013013204ac20a80370136050c0188073014233ec08187748027003c0138029078e00740458037002600bc0298047011e01d400d850300f200ec3d7817d19d100ee039848100a6007404580a1001e00a409283c700c200dc5ee8c13009a041c2da8cee807314440de402f811a039c00c802101260154064807101e1004e00780270052) (q (ReplayFast.packedGroup 1 0xf2000c001000600a41a883b501cd000e00380910006001400480010066001c09d813506a20dd4073800f0c62002c4a48011041601f40e3400b866a) (ReplayFast.packedGroup 0 0x1280010036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22483 : (runProg 6 (evenMask 217) (s22483,get4 s22483 0) p22483).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [4, 32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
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
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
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
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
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
  intro h4 h8 h64 h68 h70 h85 h86 h94 h104 h108
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s22483 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3813,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1036 u68 68),(R Z6618 u104 104),(R Z1036 u68 68),(R Z1036 u68 68)⟩,(R u57 Z2076 57),Z2813⟩,⟨⟨(R u8 Z357 8),Z4284,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1347,(R (R Z6958 u64 64) u70 70),Z1347,Z1347⟩,(R u37 Z2291 37),(R u57 Z2949 57)⟩,⟨⟨Z631,Z4588,Z631,Z631⟩,⟨(R u27 Z1571 27),(R Z7146 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u108 Z2473 108),Z3211⟩,⟨⟨Z807,(R Z6042 u70 70),Z807,Z807⟩,⟨Z1819,(R Z7661 u104 104),Z1819,Z1819⟩,Z2660,Z3488⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1155,(R (R Z6893 u70 70) u104 104),Z1155,Z1155⟩,(R u108 Z2147 108),Z2856⟩,⟨⟨(R u1 Z411 1),(R Z4352 u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1387 91),(R Z6999 u70 70),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2335,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z678,Z4700,Z678,Z678⟩,⟨(R (R Z1632 u30 30) u64 64),(R Z7267 u104 104),(R (R Z1632 u30 30) u64 64),(R (R Z1632 u30 30) u64 64)⟩,Z2568,Z3292⟩,⟨⟨Z883,(R Z6082 u70 70),Z883,Z883⟩,⟨(R u37 Z1883 37),(R Z7770 u104 104),(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2686,Z3579⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3884,(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨Z1194,(R Z6917 u70 70),Z1194,Z1194⟩,Z2188,(R Z2885 u64 64)⟩,⟨⟨Z483,Z4432,Z483,Z483⟩,⟨(R u91 Z1422 91),(R Z7023 u70 70),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2380,(R u57 Z3106 57)⟩,⟨⟨(R Z719 u70 70),Z5123,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7376 u64 64) u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2589,Z3314⟩,⟨⟨(R Z932 u86 86),Z6288,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u37 Z1909 37),(R Z7812 u104 104),(R u37 Z1909 37),(R u37 Z1909 37)⟩,(R u101 Z2729 101),Z3647⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4132 u86 86),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1249 u86 86),(R (R Z6938 u70 70) u104 104),(R Z1249 u86 86),(R Z1249 u86 86)⟩,(R u108 Z2260 108),(R u57 Z2915 57)⟩,⟨⟨(R u91 Z554 91),Z4536,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u94 Z1529 94),(R Z7074 u104 104),(R u94 Z1529 94),(R u94 Z1529 94)⟩,Z2427,Z3186⟩,⟨⟨Z765,Z5545,Z765,Z765⟩,⟨Z1759,(R Z7504 u104 104),Z1759,Z1759⟩,Z2639,Z3378⟩,⟨⟨Z985,(R Z6464 u104 104),Z985,Z985⟩,(R u37 Z1970 37),Z2774,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3820,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1040 u68 68),(R (R Z6626 u64 64) u104 104),(R Z1040 u68 68),(R Z1040 u68 68)⟩,(R u121 Z2100 121),Z2829⟩,⟨⟨(R u8 Z361 8),Z4300,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1357,(R Z6976 u70 70),Z1357,Z1357⟩,(R u101 Z2304 101),(R u121 Z2973 121)⟩,⟨⟨Z647,Z4644,Z647,Z647⟩,⟨(R u91 Z1586 91),(R Z7150 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u57 Z2490 57),Z3239⟩,⟨⟨(R Z824 u72 72),(R Z6054 u70 70),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u4 Z1825 4),(R Z7665 u104 104),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2665,Z3496⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3863,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u85 Z1175 85),(R Z6898 u70 70),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u108 Z2154 108),Z2860⟩,⟨⟨(R u65 Z437 65),(R Z4364 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1392 91),(R Z7004 u70 70),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2345,(R (R Z3073 u44 44) u64 64)⟩,⟨⟨Z686,Z4716,Z686,Z686⟩,⟨Z1641,(R (R Z7271 u64 64) u104 104),Z1641,Z1641⟩,Z2577,Z3298⟩,⟨⟨Z896,(R Z6090 u70 70),Z896,Z896⟩,⟨(R u101 Z1891 101),(R Z7774 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2692,Z3617⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4064 u86 86),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u8 Z1207 8),(R Z6923 u70 70),(R u8 Z1207 8),(R u8 Z1207 8)⟩,(R u108 Z2201 108),Z2890⟩,⟨⟨Z501,Z4456,Z501,Z501⟩,⟨(R u91 Z1426 91),(R Z7027 u70 70),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2385,(R u121 Z3132 121)⟩,⟨⟨Z749,Z5369,Z749,Z749⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z7426 u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2593,Z3319⟩,⟨⟨Z936,(R Z6320 u104 104),Z936,Z936⟩,⟨(R u37 Z1913 37),(R (R Z7816 u64 64) u104 104),(R u37 Z1913 37),(R u37 Z1913 37)⟩,(R u101 Z2738 101),Z3663⟩⟩,⟨⟨⟨Z272,Z4180,Z272,Z272⟩,⟨(R (R Z1253 u72 72) u86 86),(R Z6943 u70 70),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,(R u108 Z2269 108),(R u121 Z2932 121)⟩,⟨⟨Z560,Z4552,Z560,Z560⟩,⟨(R u94 Z1539 94),(R Z7087 u104 104),(R u94 Z1539 94),(R u94 Z1539 94)⟩,Z2432,(R u94 Z3193 94)⟩,⟨⟨Z773,Z5734,Z773,Z773⟩,⟨Z1763,(R Z7541 u104 104),Z1763,Z1763⟩,Z2645,Z3386⟩,⟨⟨Z1002,Z6488,Z1002,Z1002⟩,(R u37 Z1974 37),Z2781,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),Z6696,(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,Z2124,Z2834⟩,⟨⟨(R u8 (R u4 Z365 4) 8),(R Z4316 u86 86),(R u8 (R u4 Z365 4) 8),(R u8 (R u4 Z365 4) 8)⟩,⟨(R u91 Z1378 91),(R Z6980 u70 70),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u101 Z2313 101),(R u121 Z2979 121)⟩,⟨⟨(R Z668 u69 69),Z4660,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1596 91),Z7176,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2541,Z3247⟩,⟨⟨(R Z829 u72 72),(R Z6064 u70 70),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u4 Z1834 4),(R Z7733 u104 104),(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2672,Z3536⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3873,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1180,(R Z6903 u70 70),Z1180,Z1180⟩,(R u108 Z2158 108),Z2866⟩,⟨⟨(R u65 Z450 65),Z4384,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1397 27),(R (R Z7008 u64 64) u70 70),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2354,Z3089⟩,⟨⟨Z701,Z4732,Z701,Z701⟩,⟨(R u94 Z1646 94),(R Z7354 u104 104),(R u94 Z1646 94),(R u94 Z1646 94)⟩,Z2581,Z3302⟩,⟨⟨Z906,Z6122,Z906,Z906⟩,⟨(R u101 Z1896 101),(R Z7804 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2698,Z3633⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4088,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u8 Z1215 8),(R Z6928 u70 70),(R u8 Z1215 8),(R u8 Z1215 8)⟩,(R u108 Z2250 108),Z2898⟩,⟨⟨Z508,Z4472,Z508,Z508⟩,⟨Z1447,(R Z7031 u70 70),Z1447,Z1447⟩,Z2392,(R u121 Z3142 121)⟩,⟨⟨Z754,Z5400,Z754,Z754⟩,⟨Z1726,(R Z7462 u104 104),Z1726,Z1726⟩,Z2606,Z3339⟩,⟨⟨(R u27 Z954 27),(R Z6370 u104 104),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u101 Z1937 101),(R u101 (R u85 Z2746 85) 101),Z3670⟩⟩,⟨⟨⟨Z346,Z4248,Z346,Z346⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6949 u70 70),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u108 Z2273 108),(R u121 Z2939 121)⟩,⟨⟨Z592,Z4564,Z592,Z592⟩,⟨(R u94 (R Z1550 u86 86) 94),Z7109,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,Z2439,(R u94 Z3197 94)⟩,⟨⟨Z777,Z5775,Z777,Z777⟩,⟨Z1788,(R (R Z7545 u64 64) u104 104),Z1788,Z1788⟩,Z2649,Z3415⟩,⟨⟨Z1011,Z6556,Z1011,Z1011⟩,(R u101 Z1998 101),(R Z2802 u86 86),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3840,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1108,(R Z6887 u70 70),Z1108,Z1108⟩,Z2137,Z2850⟩,⟨⟨(R u8 (R u4 Z371 4) 8),(R Z4336 u86 86),(R u8 (R u4 Z371 4) 8),(R u8 (R u4 Z371 4) 8)⟩,⟨(R u91 Z1382 91),(R Z6995 u70 70),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2325,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z672,Z4684,Z672,Z672⟩,⟨(R (R Z1628 u30 30) u64 64),(R Z7230 u104 104),(R (R Z1628 u30 30) u64 64),(R (R Z1628 u30 30) u64 64)⟩,Z2557,Z3259⟩,⟨⟨(R u65 Z859 65),(R (R Z6070 u70 70) u104 104),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u108 Z1852 108),(R Z7744 u104 104),(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2676,Z3564⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1186 85),(R (R Z6909 u70 70) u104 104),(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2163,Z2875⟩,⟨⟨Z475,Z4412,Z475,Z475⟩,⟨(R u27 Z1401 27),(R (R Z7013 u70 70) u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2376,(R u108 Z3097 108)⟩,⟨⟨(R u94 Z709 94),Z5079,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1651,(R Z7372 u104 104),Z1651,Z1651⟩,Z2585,Z3310⟩,⟨⟨Z924,(R Z6140 u104 104),Z924,Z924⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z7808 u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u37 Z2706 37),Z3641⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z4112,(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,⟨(R u8 Z1221 8),(R Z6932 u70 70),(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R u108 Z2254 108),(R Z2908 u104 104)⟩,⟨⟨(R u27 Z518 27),Z4516,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u94 (R u85 Z1482 85) 94),(R (R Z7035 u64 64) u70 70),(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,Z2404,Z3166⟩,⟨⟨Z759,(R Z5468 u86 86),Z759,Z759⟩,⟨Z1737,(R Z7466 u104 104),Z1737,Z1737⟩,Z2626,Z3359⟩,⟨⟨(R u91 Z973 91),Z6456,(R u91 Z973 91),(R u91 Z973 91)⟩,(R u37 Z1960 37),Z2766,Z3692⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z4264,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R Z1330 u30 30),(R Z6954 u70 70),(R Z1330 u30 30),(R Z1330 u30 30)⟩,(R u37 Z2278 37),(R u121 Z2945 121)⟩,⟨⟨(R u108 Z607 108),Z4573,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u27 Z1559 27),(R Z7129 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2465,(R u94 Z3202 94)⟩,⟨⟨(R u8 Z795 8),(R Z6030 u70 70),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1814,Z7648,Z1814,Z1814⟩,Z2655,Z3445⟩,⟨⟨Z1026,(R Z6608 u104 104),Z1026,Z1026⟩,(R u8 Z2029 8),Z2806,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3816,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1037,(R Z6620 u104 104),Z1037,Z1037⟩,(R u57 Z2080 57),Z2815⟩,⟨⟨(R u8 (R u4 Z358 4) 8),Z4288,(R u8 (R u4 Z358 4) 8),(R u8 (R u4 Z358 4) 8)⟩,⟨Z1348,(R Z6972 u70 70),Z1348,Z1348⟩,(R u37 Z2294 37),(R u57 Z2950 57)⟩,⟨⟨Z640,Z4608,Z640,Z640⟩,⟨(R u91 Z1580 91),(R Z7147 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u108 Z2474 108),Z3225⟩,⟨⟨Z809,(R Z6044 u70 70),Z809,Z809⟩,⟨Z1821,(R Z7662 u104 104),Z1821,Z1821⟩,Z2662,Z3489⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3860,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1157,(R Z6895 u70 70),Z1157,Z1157⟩,Z2148,Z2857⟩,⟨⟨(R u1 Z415 1),(R Z4353 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u91 Z1388 91),(R (R Z7000 u64 64) u70 70),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2339,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z680,Z4704,Z680,Z680⟩,⟨(R u94 Z1634 94),(R Z7268 u104 104),(R u94 Z1634 94),(R u94 Z1634 94)⟩,Z2570,Z3293⟩,⟨⟨Z885,(R Z6084 u70 70),Z885,Z885⟩,⟨(R u37 Z1888 37),(R Z7771 u104 104),(R u37 Z1888 37),(R u37 Z1888 37)⟩,Z2688,Z3613⟩⟩,⟨⟨⟨Z88,Z3886,Z88,Z88⟩,⟨Z1199,(R Z6918 u70 70),Z1199,Z1199⟩,(R u108 Z2197 108),Z2886⟩,⟨⟨Z484,Z4436,Z484,Z484⟩,⟨(R u91 Z1423 91),(R Z7024 u70 70),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2381,(R u57 Z3111 57)⟩,⟨⟨Z724,(R Z5215 u86 86),Z724,Z724⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7383,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2590,Z3315⟩,⟨⟨Z933,(R Z6317 u104 104),Z933,Z933⟩,⟨(R u37 Z1910 37),(R Z7813 u104 104),(R u37 Z1910 37),(R u37 Z1910 37)⟩,(R u101 Z2732 101),Z3649⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4140,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R Z1250 u72 72) u86 86),(R Z6940 u70 70),(R (R Z1250 u72 72) u86 86),(R (R Z1250 u72 72) u86 86)⟩,(R u108 Z2262 108),(R u57 Z2929 57)⟩,⟨⟨(R u91 Z555 91),Z4540,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u94 Z1530 94),Z7078,(R u94 Z1530 94),(R u94 Z1530 94)⟩,Z2429,Z3187⟩,⟨⟨Z768,Z5710,Z768,Z768⟩,⟨Z1760,Z7509,Z1760,Z1760⟩,Z2641,Z3380⟩,⟨⟨Z989,Z6478,Z989,Z989⟩,(R u37 Z1971 37),Z2776,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3823,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1041 u68 68),(R (R Z6628 u64 64) u104 104),(R Z1041 u68 68),(R Z1041 u68 68)⟩,(R u121 Z2106 121),Z2830⟩,⟨⟨(R u8 Z362 8),Z4304,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u27 Z1363 27),(R Z6977 u70 70),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u101 Z2307 101),(R u121 Z2974 121)⟩,⟨⟨Z650,Z4656,Z650,Z650⟩,⟨(R u91 Z1590 91),(R (R Z7151 u64 64) u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u121 Z2516 121),Z3240⟩,⟨⟨(R Z825 u72 72),(R Z6055 u70 70),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u4 Z1828 4),(R (R Z7666 u64 64) u104 104),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2668,Z3506⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3864,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u85 Z1176 85),(R Z6899 u70 70),(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R u108 Z2155 108),Z2862⟩,⟨⟨(R u65 Z441 65),(R Z4368 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1393 91),(R Z7005 u70 70),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2348,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨Z689,Z4720,Z689,Z689⟩,⟨Z1642,(R Z7299 u104 104),Z1642,Z1642⟩,Z2578,Z3299⟩,⟨⟨Z897,(R Z6092 u70 70),Z897,Z897⟩,⟨(R u101 Z1892 101),(R (R Z7775 u64 64) u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2693,Z3619⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4072,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u8 Z1209 8),(R (R Z6924 u70 70) u104 104),(R u8 Z1209 8),(R u8 Z1209 8)⟩,(R u108 Z2203 108),Z2892⟩,⟨⟨Z503,Z4460,Z503,Z503⟩,⟨(R u91 Z1428 91),(R Z7028 u70 70),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2386,(R u121 Z3136 121)⟩,⟨⟨Z751,Z5376,Z751,Z751⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7430,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2594,Z3321⟩,⟨⟨(R u27 Z941 27),Z6344,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1914 37),(R (R Z7817 u64 64) u104 104),(R u37 Z1914 37),(R u37 Z1914 37)⟩,(R u101 Z2740 101),Z3665⟩⟩,⟨⟨⟨Z300,Z4188,Z300,Z300⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6944 u70 70),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u108 Z2270 108),(R u121 Z2933 121)⟩,⟨⟨Z565,Z4556,Z565,Z565⟩,⟨(R u94 Z1545 94),Z7091,(R u94 Z1545 94),(R u94 Z1545 94)⟩,Z2433,(R u94 Z3194 94)⟩,⟨⟨Z774,Z5743,Z774,Z774⟩,⟨Z1765,(R Z7542 u104 104),Z1765,Z1765⟩,Z2646,Z3390⟩,⟨⟨(R u4 Z1005 4),(R Z6538 u104 104),(R u4 Z1005 4),(R u4 Z1005 4)⟩,(R u101 Z1995 101),Z2784,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),(R Z6884 u70 70),(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,Z2126,Z2839⟩,⟨⟨(R u8 (R u4 Z366 4) 8),(R Z4320 u86 86),(R u8 (R u4 Z366 4) 8),(R u8 (R u4 Z366 4) 8)⟩,⟨(R u91 Z1379 91),(R (R Z6981 u64 64) u70 70),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u101 Z2316 101),(R u121 Z2980 121)⟩,⟨⟨(R Z669 u69 69),Z4668,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1597 91),(R Z7180 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2553,Z3251⟩,⟨⟨Z830,(R Z6066 u70 70),Z830,Z830⟩,⟨(R u4 Z1837 4),Z7737,(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2673,Z3538⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1182,(R Z6905 u70 70),Z1182,Z1182⟩,(R u108 Z2159 108),Z2869⟩,⟨⟨Z455,Z4395,Z455,Z455⟩,⟨(R u27 Z1398 27),(R (R Z7010 u70 70) u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2365,(R u108 Z3090 108)⟩,⟨⟨(R u94 Z703 94),Z4917,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 Z1647 94),(R Z7362 u104 104),(R u94 Z1647 94),(R u94 Z1647 94)⟩,Z2582,Z3304⟩,⟨⟨Z907,(R Z6137 u104 104),Z907,Z907⟩,⟨(R u101 Z1898 101),(R Z7805 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2699,Z3635⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4096,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u8 Z1217 8),(R Z6929 u70 70),(R u8 Z1217 8),(R u8 Z1217 8)⟩,(R u108 Z2251 108),Z2900⟩,⟨⟨Z509,Z4500,Z509,Z509⟩,⟨(R u94 (R u85 Z1475 85) 94),(R Z7032 u70 70),(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,Z2395,(R u121 Z3144 121)⟩,⟨⟨Z755,Z5401,Z755,Z755⟩,⟨Z1733,(R Z7463 u104 104),Z1733,Z1733⟩,Z2613,Z3341⟩,⟨⟨Z959,(R Z6372 u104 104),Z959,Z959⟩,(R u101 Z1939 101),Z2753,Z3689⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z4249,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6950 u70 70),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u108 Z2274 108),(R u121 Z2941 121)⟩,⟨⟨(R u108 Z598 108),Z4565,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u94 (R Z1552 u86 86) 94),(R Z7110 u104 104),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,Z2450,Z3198⟩,⟨⟨(R u8 Z785 8),Z5778,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1791,Z7562,Z1791,Z1791⟩,Z2651,Z3417⟩,⟨⟨Z1016,(R Z6570 u104 104),Z1016,Z1016⟩,(R u101 Z1999 101),(R Z2803 u86 86),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3841,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1111,(R Z6889 u70 70),Z1111,Z1111⟩,(R Z2140 u44 44),Z2853⟩,⟨⟨(R u8 (R u4 Z372 4) 8),(R Z4340 u86 86),(R u8 (R u4 Z372 4) 8),(R u8 (R u4 Z372 4) 8)⟩,⟨(R u91 Z1383 91),(R Z6996 u70 70),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2329,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z673,Z4688,Z673,Z673⟩,⟨(R (R Z1629 u30 30) u64 64),(R Z7249 u104 104),(R (R Z1629 u30 30) u64 64),(R (R Z1629 u30 30) u64 64)⟩,Z2558,Z3260⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z6071 u70 70) u104 104),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u108 Z1858 108),(R Z7745 u104 104),(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z2680,Z3566⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 Z1188 85),(R Z6913 u70 70),(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2168,Z2878⟩,⟨⟨Z478,Z4416,Z478,Z478⟩,⟨(R u27 Z1403 27),(R (R Z7014 u70 70) u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2377,(R u108 Z3098 108)⟩,⟨⟨Z710,Z5081,Z710,Z710⟩,⟨Z1652,(R Z7373 u104 104),Z1652,Z1652⟩,Z2586,Z3311⟩,⟨⟨Z929,(R Z6262 u104 104),Z929,Z929⟩,⟨(R u37 Z1906 37),(R Z7809 u104 104),(R u37 Z1906 37),(R u37 Z1906 37)⟩,(R u37 Z2708 37),Z3642⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z4116,(R u8 (R u4 Z159 4) 8),(R u8 (R u4 Z159 4) 8)⟩,⟨Z1232,(R Z6934 u70 70),Z1232,Z1232⟩,(R u108 Z2257 108),(R Z2909 u104 104)⟩,⟨⟨(R u91 Z544 91),Z4527,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u85 Z1487 85),(R (R Z7036 u64 64) u70 70),(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2406,Z3175⟩,⟨⟨Z760,(R Z5470 u86 86),Z760,Z760⟩,⟨Z1752,(R (R Z7467 u64 64) u104 104),Z1752,Z1752⟩,Z2627,Z3372⟩,⟨⟨(R u91 Z977 91),(R Z6461 u104 104),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u37 Z1961 37),Z2767,Z3694⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4268,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u94 Z1344 94),(R Z6955 u70 70),(R u94 Z1344 94),(R u94 Z1344 94)⟩,(R u37 Z2285 37),Z2946⟩,⟨⟨(R u108 Z610 108),Z4576,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1560 27),Z7133,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u108 Z2467 108),(R u94 Z3203 94)⟩,⟨⟨(R u8 Z797 8),(R Z6032 u70 70),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1815,Z7649,Z1815,Z1815⟩,Z2656,Z3446⟩,⟨⟨Z1028,(R Z6612 u104 104),Z1028,Z1028⟩,(R u8 Z2030 8),Z2807,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3817,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1038 u68 68),(R Z6622 u104 104),(R Z1038 u68 68),(R Z1038 u68 68)⟩,Z2086,Z2824⟩,⟨⟨(R u8 (R u4 Z359 4) 8),Z4292,(R u8 (R u4 Z359 4) 8),(R u8 (R u4 Z359 4) 8)⟩,⟨(R u94 Z1350 94),(R Z6973 u70 70),(R u94 Z1350 94),(R u94 Z1350 94)⟩,(R u37 Z2296 37),(R u57 Z2953 57)⟩,⟨⟨Z642,Z4623,Z642,Z642⟩,⟨(R u91 Z1584 91),(R Z7148 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2477,Z3231⟩,⟨⟨Z810,(R Z6046 u70 70),Z810,Z810⟩,⟨(R u4 Z1822 4),(R Z7663 u104 104),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2663,Z3491⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3861,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1169 u21 21),(R Z6896 u70 70),(R Z1169 u21 21),(R Z1169 u21 21)⟩,Z2150,Z2858⟩,⟨⟨(R u1 Z417 1),(R Z4356 u86 86),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1390 91),(R (R Z7001 u70 70) u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2341,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z682,Z4708,Z682,Z682⟩,⟨(R u94 Z1636 94),(R Z7269 u104 104),(R u94 Z1636 94),(R u94 Z1636 94)⟩,Z2573,Z3295⟩,⟨⟨Z888,(R Z6086 u70 70),Z888,Z888⟩,⟨(R u101 Z1889 101),(R Z7772 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2689,Z3614⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3898,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1201,(R Z6920 u70 70),Z1201,Z1201⟩,(R u108 Z2198 108),Z2887⟩,⟨⟨Z485,Z4448,Z485,Z485⟩,⟨(R u91 Z1424 91),(R Z7025 u70 70),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2382,(R u57 Z3117 57)⟩,⟨⟨Z728,Z5271,Z728,Z728⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7401,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2591,Z3316⟩,⟨⟨(R Z934 u86 86),(R Z6318 u104 104),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u37 Z1911 37),(R (R Z7814 u64 64) u104 104),(R u37 Z1911 37),(R u37 Z1911 37)⟩,(R u101 Z2734 101),Z3651⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4172,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R Z1251 u72 72) u86 86),(R Z6941 u70 70),(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,(R u108 Z2265 108),(R u121 Z2930 121)⟩,⟨⟨(R u91 Z557 91),Z4544,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u94 Z1533 94),Z7083,(R u94 Z1533 94),(R u94 Z1533 94)⟩,Z2430,(R u94 Z3188 94)⟩,⟨⟨Z770,Z5711,Z770,Z770⟩,⟨Z1761,(R Z7523 u104 104),Z1761,Z1761⟩,Z2642,Z3382⟩,⟨⟨(R u4 Z999 4),Z6482,(R u4 Z999 4),(R u4 Z999 4)⟩,(R u37 Z1972 37),Z2777,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3824,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),Z6684,(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,Z2112,Z2831⟩,⟨⟨(R u8 Z363 8),Z4308,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u27 Z1371 27),(R Z6978 u70 70),(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R u101 Z2310 101),(R u121 Z2976 121)⟩,⟨⟨(R Z665 u69 69),Z4657,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1591 91),Z7165,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 Z2529 121),Z3245⟩,⟨⟨(R Z827 u72 72),(R Z6056 u70 70),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1830,Z7683,Z1830,Z1830⟩,Z2670,Z3509⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3866,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u85 Z1177 85),(R (R Z6900 u64 64) u70 70),(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u108 Z2156 108),Z2863⟩,⟨⟨(R u65 Z443 65),Z4372,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1395 27),(R Z7006 u70 70),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2351,(R Z3076 u44 44)⟩,⟨⟨Z698,Z4724,Z698,Z698⟩,⟨(R u94 Z1643 94),(R Z7312 u104 104),(R u94 Z1643 94),(R u94 Z1643 94)⟩,Z2579,Z3300⟩,⟨⟨Z898,(R Z6094 u70 70),Z898,Z898⟩,⟨(R u101 Z1894 101),Z7789,(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2694,Z3620⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4080,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u8 Z1211 8),(R Z6926 u70 70),(R u8 Z1211 8),(R u8 Z1211 8)⟩,(R u108 Z2205 108),Z2894⟩,⟨⟨Z506,Z4464,Z506,Z506⟩,⟨(R u91 Z1429 91),(R Z7029 u70 70),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2388,(R u121 Z3137 121)⟩,⟨⟨Z752,Z5383,Z752,Z752⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z7445 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2595,Z3326⟩,⟨⟨(R u27 Z945 27),Z6354,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u37 Z1915 37),(R u101 (R u85 Z2742 85) 101),Z3666⟩⟩,⟨⟨⟨Z326,Z4192,Z326,Z326⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6945 u64 64) u70 70),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u108 Z2271 108),(R u121 Z2934 121)⟩,⟨⟨(R u4 Z567 4),Z4561,(R u4 Z567 4),(R u4 Z567 4)⟩,⟨(R u94 (R Z1547 u86 86) 94),Z7092,(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,Z2435,Z3195⟩,⟨⟨Z775,Z5771,Z775,Z775⟩,⟨Z1773,(R Z7543 u104 104),Z1773,Z1773⟩,Z2647,Z3412⟩,⟨⟨(R u4 Z1006 4),(R Z6540 u104 104),(R u4 Z1006 4),(R u4 Z1006 4)⟩,(R u101 Z1996 101),Z2800,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z6885 u70 70),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,Z2135,Z2840⟩,⟨⟨(R u8 Z369 8),(R Z4328 u86 86),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u91 Z1380 91),(R Z6992 u70 70),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u101 Z2317 101),(R u121 Z2981 121)⟩,⟨⟨(R Z670 u69 69),Z4676,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1598 91),(R Z7194 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2554,Z3257⟩,⟨⟨(R u1 Z833 1),(R Z6068 u70 70),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u108 Z1846 108),(R Z7742 u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2674,Z3540⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1183,(R Z6907 u70 70),Z1183,Z1183⟩,Z2160,Z2871⟩,⟨⟨Z459,Z4407,Z459,Z459⟩,⟨(R u27 Z1399 27),(R (R Z7011 u70 70) u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2369,(R u108 Z3095 108)⟩,⟨⟨Z704,Z4941,Z704,Z704⟩,⟨(R u94 Z1648 94),Z7365,(R u94 Z1648 94),(R u94 Z1648 94)⟩,Z2583,Z3305⟩,⟨⟨Z909,(R Z6138 u104 104),Z909,Z909⟩,⟨(R u101 Z1899 101),(R Z7806 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2700,Z3637⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4104,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u8 Z1218 8),(R Z6930 u70 70),(R u8 Z1218 8),(R u8 Z1218 8)⟩,(R u108 Z2252 108),Z2903⟩,⟨⟨Z510,Z4504,Z510,Z510⟩,⟨(R u94 Z1476 94),(R (R Z7033 u64 64) u70 70),(R u94 Z1476 94),(R u94 Z1476 94)⟩,Z2398,(R u121 Z3149 121)⟩,⟨⟨Z757,(R Z5421 u86 86),Z757,Z757⟩,⟨Z1734,(R Z7464 u104 104),Z1734,Z1734⟩,Z2616,Z3351⟩,⟨⟨(R u91 Z967 91),Z6390,(R u91 Z967 91),(R u91 Z967 91)⟩,Z1958,Z2755,Z3690⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),(R Z4256 u86 86),(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1307,(R (R Z6951 u70 70) u104 104),Z1307,Z1307⟩,(R u108 Z2275 108),(R u121 Z2942 121)⟩,⟨⟨Z603,Z4568,Z603,Z603⟩,⟨(R u27 Z1554 27),Z7114,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R (R Z2460 u44 44) u64 64),(R u94 Z3199 94)⟩,⟨⟨(R u8 Z791 8),Z5783,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1812,Z7643,Z1812,Z1812⟩,Z2652,Z3441⟩,⟨⟨Z1019,(R Z6572 u104 104),Z1019,Z1019⟩,(R u101 Z2000 101),(R Z2804 u86 86),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1114,(R Z6891 u70 70),Z1114,Z1114⟩,(R u108 Z2144 108),Z2854⟩,⟨⟨(R u8 Z373 8),(R Z4344 u86 86),(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u91 Z1384 91),(R Z6997 u70 70),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2332,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z675,Z4692,Z675,Z675⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z7257 u104 104),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2560,Z3262⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z6072 u70 70) u104 104),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z7746 u104 104),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,Z2683,Z3568⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 Z1190 85),(R Z6914 u70 70),(R u85 Z1190 85),(R u85 Z1190 85)⟩,Z2170,(R Z2881 u64 64)⟩,⟨⟨Z480,Z4424,Z480,Z480⟩,⟨(R u27 Z1404 27),(R (R (R Z7015 u64 64) u70 70) u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2378,Z3100⟩,⟨⟨(R u94 Z713 94),Z5083,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1659,(R Z7374 u104 104),Z1659,Z1659⟩,Z2587,Z3312⟩,⟨⟨(R Z930 u86 86),(R Z6264 u104 104),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u37 Z1907 37),(R Z7810 u104 104),(R u37 Z1907 37),(R u37 Z1907 37)⟩,(R u37 Z2712 37),Z3644⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z4123,(R u8 (R u4 Z160 4) 8),(R u8 (R u4 Z160 4) 8)⟩,⟨Z1234,(R Z6936 u70 70),Z1234,Z1234⟩,(R u108 Z2258 108),(R Z2910 u104 104)⟩,⟨⟨(R u91 Z548 91),Z4528,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u85 Z1493 85),(R Z7045 u104 104),(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2418,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z761,(R Z5472 u86 86),Z761,Z761⟩,⟨Z1755,Z7474,Z1755,Z1755⟩,Z2630,Z3375⟩,⟨⟨(R u91 Z979 91),(R Z6462 u104 104),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u37 Z1962 37),Z2768,Z3703⟩⟩,⟨⟨⟨(R u8 (R u4 Z354 4) 8),Z4272,(R u8 (R u4 Z354 4) 8),(R u8 (R u4 Z354 4) 8)⟩,⟨(R u94 Z1345 94),(R Z6956 u70 70),(R u94 Z1345 94),(R u94 Z1345 94)⟩,(R u37 Z2287 37),(R u57 Z2947 57)⟩,⟨⟨(R Z612 u68 68),Z4580,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u27 Z1565 27),Z7134,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u108 Z2468 108),(R u94 Z3204 94)⟩,⟨⟨Z804,(R Z6038 u70 70),Z804,Z804⟩,⟨Z1817,Z7650,Z1817,Z1817⟩,Z2657,Z3449⟩,⟨⟨Z1030,(R Z6614 u104 104),Z1030,Z1030⟩,(R u8 Z2031 8),Z2811,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3818,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1039 u68 68),(R Z6624 u104 104),(R Z1039 u68 68),(R Z1039 u68 68)⟩,(R u121 Z2093 121),Z2827⟩,⟨⟨(R u8 (R u4 Z360 4) 8),Z4296,(R u8 (R u4 Z360 4) 8),(R u8 (R u4 Z360 4) 8)⟩,⟨(R u94 Z1352 94),(R (R Z6974 u70 70) u104 104),(R u94 Z1352 94),(R u94 Z1352 94)⟩,Z2299,(R u57 Z2955 57)⟩,⟨⟨Z643,Z4628,Z643,Z643⟩,⟨(R u91 Z1585 91),(R Z7149 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u108 Z2480 108),(R Z3233 u64 64)⟩,⟨⟨Z815,(R Z6053 u70 70),Z815,Z815⟩,⟨Z1824,(R Z7664 u104 104),Z1824,Z1824⟩,Z2664,Z3495⟩⟩,⟨⟨⟨Z35,Z3862,Z35,Z35⟩,⟨Z1173,(R Z6897 u70 70),Z1173,Z1173⟩,Z2152,Z2859⟩,⟨⟨(R u65 Z434 65),(R Z4360 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1391 91),(R Z7003 u70 70),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2342,Z3052⟩,⟨⟨Z684,Z4712,Z684,Z684⟩,⟨Z1640,(R Z7270 u104 104),Z1640,Z1640⟩,Z2574,Z3297⟩,⟨⟨Z894,(R Z6088 u70 70),Z894,Z894⟩,⟨(R u101 Z1890 101),(R Z7773 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2691,Z3616⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4060,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1202,(R Z6922 u70 70),Z1202,Z1202⟩,(R u108 Z2200 108),Z2889⟩,⟨⟨Z492,Z4452,Z492,Z492⟩,⟨(R u91 Z1425 91),(R (R Z7026 u64 64) u70 70),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2383,(R u57 Z3118 57)⟩,⟨⟨Z739,(R Z5323 u86 86),Z739,Z739⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z7403 u104 104),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2592,Z3317⟩,⟨⟨(R Z935 u86 86),(R Z6319 u104 104),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u37 Z1912 37),(R Z7815 u104 104),(R u37 Z1912 37),(R u37 Z1912 37)⟩,(R u101 (R u85 Z2736 85) 101),Z3661⟩⟩,⟨⟨⟨(R u8 Z261 8),Z4176,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R Z1252 u72 72),(R Z6942 u70 70),(R Z1252 u72 72),(R Z1252 u72 72)⟩,(R u108 Z2267 108),(R u121 Z2931 121)⟩,⟨⟨(R u91 Z558 91),Z4548,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u94 Z1536 94),Z7085,(R u94 Z1536 94),(R u94 Z1536 94)⟩,Z2431,Z3192⟩,⟨⟨Z772,Z5713,Z772,Z772⟩,⟨Z1762,(R Z7531 u104 104),Z1762,Z1762⟩,Z2644,Z3384⟩,⟨⟨(R u4 Z1001 4),Z6486,(R u4 Z1001 4),(R u4 Z1001 4)⟩,(R u37 Z1973 37),Z2778,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3828,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),Z6694,(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,Z2117,Z2832⟩,⟨⟨(R u8 (R u4 Z364 4) 8),Z4312,(R u8 (R u4 Z364 4) 8),(R u8 (R u4 Z364 4) 8)⟩,⟨(R u27 Z1377 27),(R Z6979 u70 70),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u101 Z2311 101),(R u121 Z2977 121)⟩,⟨⟨(R Z666 u69 69),Z4659,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1592 91),Z7167,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2537,Z3246⟩,⟨⟨(R Z828 u72 72),(R Z6062 u70 70),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u4 Z1831 4),Z7685,(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2671,Z3512⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3868,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u85 Z1178 85),(R Z6902 u70 70),(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R u108 Z2157 108),Z2865⟩,⟨⟨(R u65 Z447 65),Z4380,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1396 27),(R Z7007 u70 70),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2353,(R (R Z3077 u44 44) u64 64)⟩,⟨⟨(R u94 Z700 94),Z4728,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u94 Z1644 94),(R Z7335 u104 104),(R u94 Z1644 94),(R u94 Z1644 94)⟩,Z2580,Z3301⟩,⟨⟨Z901,(R Z6096 u70 70),Z901,Z901⟩,⟨(R u101 Z1895 101),(R Z7803 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2695,Z3632⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4084,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u8 Z1213 8),(R Z6927 u70 70),(R u8 Z1213 8),(R u8 Z1213 8)⟩,Z2222,Z2896⟩,⟨⟨Z507,Z4468,Z507,Z507⟩,⟨Z1446,(R (R Z7030 u64 64) u70 70),Z1446,Z1446⟩,Z2389,(R u121 Z3138 121)⟩,⟨⟨Z753,Z5388,Z753,Z753⟩,⟨Z1712,(R Z7453 u104 104),Z1712,Z1712⟩,Z2600,Z3327⟩,⟨⟨(R u27 Z951 27),Z6365,(R u27 Z951 27),(R u27 Z951 27)⟩,(R u101 Z1936 101),(R u101 (R u85 Z2745 85) 101),Z3668⟩⟩,⟨⟨⟨Z345,Z4227,Z345,Z345⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6947 u70 70),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u108 Z2272 108),(R u121 Z2938 121)⟩,⟨⟨(R u4 Z576 4),Z4563,(R u4 Z576 4),(R u4 Z576 4)⟩,⟨(R u94 (R Z1548 u86 86) 94),Z7108,(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,Z2437,Z3196⟩,⟨⟨Z776,Z5774,Z776,Z776⟩,⟨Z1787,(R Z7544 u104 104),Z1787,Z1787⟩,Z2648,Z3413⟩,⟨⟨(R u4 Z1008 4),Z6554,(R u4 Z1008 4),(R u4 Z1008 4)⟩,(R u101 Z1997 101),(R Z2801 u86 86),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3835,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1107,(R Z6886 u70 70),Z1107,Z1107⟩,Z2136,Z2841⟩,⟨⟨(R u8 (R u4 Z370 4) 8),(R Z4332 u86 86),(R u8 (R u4 Z370 4) 8),(R u8 (R u4 Z370 4) 8)⟩,⟨(R u91 Z1381 91),(R (R Z6993 u70 70) u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u101 Z2320 101),(R u121 Z2982 121)⟩,⟨⟨Z671,Z4680,Z671,Z671⟩,⟨Z1606,(R Z7207 u104 104),Z1606,Z1606⟩,Z2556,Z3258⟩,⟨⟨(R u1 Z840 1),(R (R Z6069 u70 70) u104 104),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1847,(R Z7743 u104 104),Z1847,Z1847⟩,Z2675,Z3563⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1184,(R Z6908 u70 70),Z1184,Z1184⟩,Z2161,Z2872⟩,⟨⟨Z471,Z4408,Z471,Z471⟩,⟨(R u27 Z1400 27),(R (R Z7012 u70 70) u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2375,Z3096⟩,⟨⟨(R u94 Z707 94),Z5066,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1649,(R Z7371 u104 104),Z1649,Z1649⟩,Z2584,Z3308⟩,⟨⟨Z918,(R Z6139 u104 104),Z918,Z918⟩,⟨(R u101 Z1901 101),(R (R Z7807 u64 64) u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u37 Z2703 37),Z3639⟩⟩,⟨⟨⟨(R u8 (R u4 Z147 4) 8),Z4108,(R u8 (R u4 Z147 4) 8),(R u8 (R u4 Z147 4) 8)⟩,⟨(R u8 Z1220 8),(R (R Z6931 u64 64) u70 70),(R u8 Z1220 8),(R u8 Z1220 8)⟩,(R u108 Z2253 108),(R Z2906 u104 104)⟩,⟨⟨Z511,Z4512,Z511,Z511⟩,⟨(R u94 (R u85 Z1481 85) 94),(R Z7034 u70 70),(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,Z2401,Z3158⟩,⟨⟨Z758,(R Z5454 u86 86),Z758,Z758⟩,⟨Z1735,(R Z7465 u104 104),Z1735,Z1735⟩,Z2623,Z3353⟩,⟨⟨(R u91 Z971 91),Z6454,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u37 Z1959 37),Z2764,Z3691⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z4260,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R Z1329 u30 30),(R Z6953 u70 70),(R Z1329 u30 30),(R Z1329 u30 30)⟩,Z2276,(R u121 Z2943 121)⟩,⟨⟨(R u108 Z604 108),Z4572,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u27 Z1558 27),Z7115,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u108 Z2462 108),(R u94 Z3200 94)⟩,⟨⟨(R u8 Z794 8),Z5785,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1813,(R Z7644 u104 104),Z1813,Z1813⟩,Z2654,Z3443⟩,⟨⟨Z1022,Z6588,Z1022,Z1022⟩,(R Z2009 u104 104),(R Z2805 u86 86),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3858,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1148,(R Z6892 u70 70),Z1148,Z1148⟩,(R u108 Z2145 108),Z2855⟩,⟨⟨Z406,(R Z4348 u86 86),Z406,Z406⟩,⟨(R u91 Z1385 91),(R Z6998 u70 70),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2333,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z676,Z4696,Z676,Z676⟩,⟨(R Z1631 u64 64),(R Z7266 u104 104),(R Z1631 u64 64),(R Z1631 u64 64)⟩,Z2565,Z3263⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z6080 u70 70),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u37 Z1874 37),(R (R Z7747 u64 64) u104 104),(R u37 Z1874 37),(R u37 Z1874 37)⟩,Z2685,Z3572⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1193,(R Z6915 u70 70),Z1193,Z1193⟩,Z2181,(R Z2884 u64 64)⟩,⟨⟨Z481,Z4428,Z481,Z481⟩,⟨(R u91 Z1421 91),(R Z7022 u70 70),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2379,Z3105⟩,⟨⟨(R u94 Z716 94),Z5086,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z7375 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2588,Z3313⟩,⟨⟨(R Z931 u86 86),Z6286,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u37 Z1908 37),(R (R Z7811 u64 64) u104 104),(R u37 Z1908 37),(R u37 Z1908 37)⟩,(R u37 Z2714 37),Z3645⟩⟩,⟨⟨⟨(R u4 Z165 4),Z4128,(R u4 Z165 4),(R u4 Z165 4)⟩,⟨(R (R Z1248 u72 72) u86 86),(R Z6937 u70 70),(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,(R u108 Z2259 108),(R Z2911 u104 104)⟩,⟨⟨(R u91 Z550 91),Z4532,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u94 Z1527 94),(R Z7060 u104 104),(R u94 Z1527 94),(R u94 Z1527 94)⟩,Z2425,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z764,Z5544,Z764,Z764⟩,⟨Z1758,Z7502,Z1758,Z1758⟩,Z2632,Z3376⟩,⟨⟨(R u91 Z980 91),(R Z6463 u104 104),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u37 Z1969 37),Z2771,Z3713⟩⟩,⟨⟨⟨(R u8 Z356 8),Z4276,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u94 Z1346 94),(R Z6957 u70 70),(R u94 Z1346 94),(R u94 Z1346 94)⟩,(R u37 Z2290 37),(R u57 Z2948 57)⟩,⟨⟨Z618,Z4584,Z618,Z618⟩,⟨(R u27 Z1566 27),(R Z7137 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2471,Z3205⟩,⟨⟨Z806,(R Z6040 u70 70),Z806,Z806⟩,⟨Z1818,(R Z7652 u104 104),Z1818,Z1818⟩,Z2658,Z3467⟩,⟨⟨Z1033,(R Z6616 u104 104),Z1033,Z1033⟩,Z2032,Z2812,Z3811⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22483 ok22483)
