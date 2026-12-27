import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s40864 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3227913) (lf 1062963872275464228) (lf 155655)) (node (lf 58827831861283) (lf 1144008872681259052) (lf 58827831861283) (lf 58827831861283)) (node (lf 1035945575395639430) (lf 9371846796239801221150) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642313) (lf 130853897633902) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 46732801122323) (lf 3440961) (lf 990899681972944964) (lf 46732801122323)) (node (lf 93091568025198314593337364) (lf 1026926277485690944) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 8486403088396713525292) (lf 14430134419) (lf 14430134419)) (node (lf 62129856929895) (lf 103363622961194) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 8043618172539877081226) (lf 3359091) (lf 1062963874422947908) (lf 8043618172539877081226)) (node (lf 1126003273486450842) (lf 125357412712548) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14832853203) (lf 9298122885732774887482) (lf 14832853203) (lf 14832853203)) (node (lf 974935) (lf 990873288056324116) (lf 974935) (lf 974935))) (node (node (lf 55528357437477) (lf 107212853477404) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575583) (lf 6862999529118679597084) (lf 12953575583) (lf 12953575583)) (node (lf 64328477483077) (lf 9298276031209849946212) (lf 64328477483077) (lf 64328477483077)) (node (lf 2089087) (lf 7231970438291049119770) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335435) (lf 3162395) (lf 127555160834090) (lf 1335435)) (node (lf 11068532865973856059428) (lf 837768491234181172) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 647245) (lf 9371720700947792756776) (lf 647245) (lf 647245)) (node (lf 128108474212521) (lf 1062957276212330564) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 117110136283269) (lf 3195211) (lf 129756332163180) (lf 117110136283269)) (node (lf 516119) (lf 1026930679290298440) (lf 516119) (lf 516119)) (node (lf 16443482325) (lf 1116987273641721900) (lf 16443482325) (lf 16443482325)) (node (lf 139654017630382) (lf 127555161145448) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 121506572230805) (lf 3375485) (lf 999913479773864006) (lf 121506572230805)) (node (lf 35738221912093) (lf 139647305891952) (lf 35738221912093) (lf 35738221912093)) (node (lf 68725718556701) (lf 1135012667535917120) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056315) (lf 8560136008302017871892) (lf 2056315) (lf 2056315))) (node (node (lf 99517145063557) (lf 1026907585788018718) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575613) (lf 7822320292945868685340) (lf 12953575613) (lf 12953575613)) (node (lf 134705812644037) (lf 13959807027) (lf 134705812644037) (lf 134705812644037)) (node (lf 1153061709118554302) (lf 990906277566316570) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 13356032135) (lf 3424553) (lf 1071964470836232234) (lf 13356032135)) (node (lf 131404458762415) (lf 1116999922052169780) (lf 131404458762415) (lf 131404458762415)) (node (lf 1925339) (lf 8412670153098246389800) (lf 1925339) (lf 1925339)) (node (lf 16040960235) (lf 1044957166320730163) (lf 16040960235) (lf 16040960235))) (node (node (lf 14429642899) (lf 3293533) (lf 7305793462074738245692) (lf 14429642899)) (node (lf 3825639465) (lf 1117009265149542484) (lf 3825639465) (lf 3825639465)) (node (lf 14967038103) (lf 9371846805035894243374) (lf 14967038103) (lf 14967038103)) (node (lf 2007219) (lf 1071964472984059972) (lf 2007219) (lf 2007219))) (node (node (lf 14966579355) (lf 900803497686532120) (lf 1062971571809648734) (lf 14966579355)) (node (lf 103916399599773) (lf 8412426952121298173980) (lf 103916399599773) (lf 103916399599773)) (node (lf 69825498701911) (lf 8486529204579442917448) (lf 69825498701911) (lf 69825498701911)) (node (lf 68727732019293) (lf 8191345242015231868948) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 6912598055) (lf 107213658783784) (lf 6912598055) (lf 6912598055)) (node (lf 680003) (lf 9371909845535072895004) (lf 680003) (lf 680003)) (node (lf 108203214782563847118798886) (lf 1062947928685772826) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 70926889590881) (lf 846766893926006820) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 86871016292486) (lf 3522869) (lf 1071977664975962154) (lf 86871016292486)) (node (lf 105564995961004) (lf 102263910432826) (lf 105564995961004) (lf 105564995961004)) (node (lf 15906611405) (lf 810742498443296812) (lf 15906611405) (lf 15906611405)) (node (lf 110016824881924623630434348) (lf 96767359172634) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 32437539397651) (lf 3309929) (lf 1153035866433650748) (lf 32437539397651)) (node (lf 16711622825) (lf 125357412614240) (lf 16711622825) (lf 16711622825)) (node (lf 136353804878024) (lf 1116991671688364084) (lf 136353804878024) (lf 136353804878024)) (node (lf 7852564565) (lf 1071986463216615532) (lf 7852564565) (lf 7852564565))) (node (node (lf 105563720745112) (lf 756690508633669660) (lf 8781695136252470034526) (lf 105563720745112)) (node (lf 9298023808194401632412) (lf 6862963500321660567580) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 193522637217886) (lf 1135024762163822678) (lf 193522637217886) (lf 193522637217886)) (node (lf 141304224719085) (lf 891797393312661530) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 97318121824421) (lf 864785695783780396) (lf 97318121824421) (lf 97318121824421)) (node (lf 7822338331541218279556) (lf 1144000075715706908) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129454243941) (lf 13960110122) (lf 62129454243941) (lf 62129454243941)) (node (lf 141304291885248) (lf 1153018272636993572) (lf 141304291885248) (lf 141304291885248))))) (node (node (node (node (lf 548899) (lf 3244301) (lf 8707854084876131860516) (lf 548899)) (node (lf 10994736881380184383522) (lf 900827139535339566) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 7047028807) (lf 1026907583976079390) (lf 7047028807) (lf 7047028807)) (node (lf 108807751488355205487820872) (lf 114361826246707) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 46732801187861) (lf 3195205) (lf 1071964475265761348) (lf 46732801187861)) (node (lf 101716973625493) (lf 107215269527616) (lf 101716973625493) (lf 101716973625493)) (node (lf 51132995625029) (lf 9371846803936382615596) (lf 51132995625029) (lf 51132995625029)) (node (lf 69826438291503) (lf 120955809267754) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 51129237069845) (lf 3506547) (lf 8707854102468317904964) (lf 51129237069845)) (node (lf 35738222026797) (lf 1135032463510175844) (lf 35738222026797) (lf 35738222026797)) (node (lf 16846151899) (lf 9150611983537613340730) (lf 16846151899) (lf 16846151899)) (node (lf 13872528070710259515448) (lf 891809493175287828) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10773348923201055662114) (lf 107212853608476) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 17114325179) (lf 9297969746852769595420) (lf 17114325179) (lf 17114325179)) (node (lf 59930162274341) (lf 1144050653250650224) (lf 59930162274341) (lf 59930162274341)) (node (lf 115457138711701987074490430) (lf 8707709964190497603610) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1597603) (lf 3293467) (lf 891816085010481194) (lf 1597603)) (node (lf 130304812884133) (lf 900818890849321012) (lf 130304812884133) (lf 130304812884133)) (node (lf 745551) (lf 8412553059507934543912) (lf 745551) (lf 745551)) (node (lf 1049465172316979368) (lf 1062958375723958342) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7822230218758660702340) (lf 3342667) (lf 1044956071641022556) (lf 7822230218758660702340)) (node (lf 1564857) (lf 1117002668079775816) (lf 1564857) (lf 1564857)) (node (lf 16443416725) (lf 1026915280557473836) (lf 16443416725) (lf 16443416725)) (node (lf 70926084202601) (lf 882808890587643964) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 14832607389) (lf 3506557) (lf 1153035867104739398) (lf 14832607389)) (node (lf 68723570810925) (lf 1135043458626453624) (lf 68723570810925) (lf 68723570810925)) (node (lf 105181121517887267174711324) (lf 1116998268758130752) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 17114833147) (lf 8117450179329202356244) (lf 17114833147) (lf 17114833147))) (node (node (lf 125906229502117) (lf 878296496611885096) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559225) (lf 900805694897848348) (lf 12953559225) (lf 12953559225)) (node (lf 134706081079461) (lf 127555362472040) (lf 134706081079461) (lf 134706081079461)) (node (lf 2105473) (lf 1071971070859132954) (lf 2105473) (lf 2105473)))) (node (node (node (lf 335897) (lf 3195179) (lf 1044943972181000234) (lf 335897)) (node (lf 855780697969049742) (lf 1144013269854871604) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1679437) (lf 1144006672785342504) (lf 1679437) (lf 1679437)) (node (lf 16846282987) (lf 1153049059969204328) (lf 16846282987) (lf 16846282987))) (node (node (lf 7895918115861830975622) (lf 3277151) (lf 8560172059089269456956) (lf 7895918115861830975622)) (node (lf 4362543129) (lf 1144030862913814612) (lf 4362543129) (lf 4362543129)) (node (lf 122609976533143) (lf 8486340042399976734772) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859795) (lf 1044943974731415622) (lf 1859795) (lf 1859795))) (node (node (lf 14966579343) (lf 83572212629528) (lf 1071984268622545000) (lf 14966579343)) (node (lf 106115557138589) (lf 6346436651858344083484) (lf 106115557138589) (lf 106115557138589)) (node (lf 69825364418591) (lf 1035937872975020104) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889361469) (lf 8560289130689348747284) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 15503532199) (lf 92368305782824) (lf 15503532199) (lf 15503532199)) (node (lf 1728707) (lf 1116978477548699676) (lf 1728707) (lf 1728707)) (node (lf 131407277777095) (lf 98417296883748) (lf 131407277777095) (lf 131407277777095)) (node (lf 70926889394241) (lf 990882084149346340) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1204243) (lf 3522871) (lf 1071984262045827114) (lf 1204243)) (node (lf 434227) (lf 1135009370007896122) (lf 434227) (lf 434227)) (node (lf 7449862223) (lf 7822257251347178405932) (lf 7449862223) (lf 7449862223)) (node (lf 139104127639725) (lf 1062934183985119258) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10404368998033204142098) (lf 3309933) (lf 8560289152679581302844) (lf 10404368998033204142098)) (node (lf 33539064422427) (lf 13087146080) (lf 33539064422427) (lf 33539064422427)) (node (lf 136353804779672) (lf 900822186498523194) (lf 136353804779672) (lf 136353804779672)) (node (lf 16712114405) (lf 7231817312605183361044) (lf 16712114405) (lf 16712114405))) (node (node (lf 12886196376) (lf 774704902311346204) (lf 9445804950002544263272) (lf 12886196376)) (node (lf 4362592315) (lf 7895981168451274506268) (lf 4362592315) (lf 4362592315)) (node (lf 15772459235) (lf 1144039658134208608) (lf 15772459235) (lf 15772459235)) (node (lf 141304224653501) (lf 1062934181702877210) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 128104984289445) (lf 954870334929666092) (lf 128104984289445) (lf 128104984289445)) (node (lf 1630279) (lf 6346436652957855711262) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 129754385449002) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195139) (lf 8707709969688055742500) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 9445777891021384646692) (lf 1204357)) (node (lf 59926403964965) (lf 1026927929101942830) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595147973) (lf 6862963506918730334248) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835916005) (lf 1044938479656304700) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10182981059645553180693) (lf 3342661) (lf 999907980739330118) (lf 10182981059645553180693)) (node (lf 6936804533563976614036) (lf 1135014321366990912) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308438262509879316) (lf 9150539918246993887276) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 110621361578709332299202606) (lf 130851414065194) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 4093878293) (lf 3408249) (lf 8781650085962545086532) (lf 4093878293)) (node (lf 33539064504349) (lf 1117019164512288870) (lf 33539064504349) (lf 33539064504349)) (node (lf 9224371956933029675162) (lf 9298276008120105762874) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018101) (lf 1044931880506163220) (lf 17249018101) (lf 17249018101))) (node (node (lf 99517145063587) (lf 1135014318951071772) (lf 99517145063587) (lf 99517145063587)) (node (lf 1581121) (lf 7822257242551085383708) (lf 1581121) (lf 1581121)) (node (lf 128108474425541) (lf 81373390331924) (lf 128108474425541) (lf 128108474425541)) (node (lf 141304358887647) (lf 8117450182627737239578) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 13221798021) (lf 3440927) (lf 1062952873400696874) (lf 13221798021)) (node (lf 129754989961380) (lf 98965375418420) (lf 129754989961380) (lf 129754989961380)) (node (lf 876635) (lf 7822320299542938452008) (lf 876635) (lf 876635)) (node (lf 1925227) (lf 127557308932200) (lf 1925227) (lf 1925227))) (node (node (lf 5838675991) (lf 3359063) (lf 1044957171152650334) (lf 5838675991)) (node (lf 1466535) (lf 1144024265844047944) (lf 1466535) (lf 1466535)) (node (lf 9003002017000365523092) (lf 9150620983040286703660) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1657395039200723048) (lf 1062952875682791484) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 52228882915351) (lf 3408255) (lf 8781695123058330501190) (lf 52228882915351)) (node (lf 95509714830349899919622172) (lf 9297861658262689251352) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1135028616763703500) (lf 9372062987713613070400) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 17114816747) (lf 936857584076898324) (lf 17114816747) (lf 17114816747))) (node (node (lf 8412526040113757855906) (lf 837761898996252712) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953526449) (lf 954848889352650780) (lf 12953526449) (lf 12953526449)) (node (lf 9003074085041039229092) (lf 114359141818388) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70927023841345) (lf 8707854079378573721626) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1188989886728962054) (lf 3326251) (lf 122059750096938) (lf 1188989886728962054)) (node (lf 1071961176664227982) (lf 900827140340645946) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7315628109) (lf 9298185926231953539112) (lf 7315628109) (lf 7315628109)) (node (lf 68726792478765) (lf 81373390258196) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10268893333) (lf 3473761) (lf 936857586761252924) (lf 10268893333)) (node (lf 12953526453) (lf 1026938372113596502) (lf 12953526453) (lf 12953526453)) (node (lf 14430150809) (lf 9371783757939645825076) (lf 14430150809) (lf 14430150809)) (node (lf 2007157) (lf 129756331884652) (lf 2007157) (lf 2007157))) (node (node (lf 122606218076303) (lf 83572212760600) (lf 1153052360450244718) (lf 122606218076303)) (node (lf 139101174472861) (lf 756690505747988508) (lf 139101174472861) (lf 139101174472861)) (node (lf 140202699612319) (lf 1144024264971518024) (lf 140202699612319) (lf 140202699612319)) (node (lf 114852675792889672658288700) (lf 8781713109969049321492) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15503581351) (lf 1134999474403246120) (lf 15503581351) (lf 15503581351)) (node (lf 97926681115943860034904130) (lf 1026906484464451612) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 131407143526567) (lf 114361223118884) (lf 131407143526567) (lf 131407143526567)) (node (lf 70926084087873) (lf 1071946878649974820) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 10134659219) (lf 3506491) (lf 114361827196988) (lf 10134659219)) (node (lf 1482931) (lf 900825487919087680) (lf 1482931) (lf 1482931)) (node (lf 1712332) (lf 7379562415175108132908) (lf 1712332) (lf 1712332)) (node (lf 139104127393965) (lf 846766899429081124) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 102815008792731) (lf 3260783) (lf 9445777904215524180028) (lf 102815008792731)) (node (lf 67623924883483) (lf 138546787385411) (lf 67623924883483) (lf 67623924883483)) (node (lf 6241869907) (lf 9150485882748046737466) (lf 6241869907) (lf 6241869907)) (node (lf 16980549845) (lf 7231862348601457147924) (lf 16980549845) (lf 16980549845))) (node (node (lf 2886000675) (lf 878304192388087836) (lf 2886000675) (lf 2886000675)) (node (lf 4228341807) (lf 9150359765465805717532) (lf 4228341807) (lf 4228341807)) (node (lf 8634112179769926238370) (lf 1135043453861691488) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 139104664395965) (lf 891809493577941018) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8560118009301034123428) (lf 1026915282369413164) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 98531217821732469624815622) (lf 7895981169550786134046) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500754985) (lf 103366106939452) (lf 66527500754985) (lf 66527500754985)) (node (lf 3318163) (lf 8191237164420267802660) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3408153) (lf 107763951239210) (lf 1204359)) (node (lf 4094009381) (lf 1116988374428614702) (lf 4094009381) (lf 4094009381)) (node (lf 128107132035269) (lf 8412490009113151242280) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835915945) (lf 114362364092484) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 99516339658901) (lf 3260743) (lf 1153030368070205510) (lf 99516339658901)) (node (lf 9002857884217955877012) (lf 954873085252239432) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510330785989) (lf 9298122878036193493036) (lf 121510330785989) (lf 121510330785989)) (node (lf 140203773452463) (lf 108863463473222) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10537361557) (lf 3506553) (lf 9445777908613570691140) (lf 10537361557)) (node (lf 68723570860061) (lf 136348770959472) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718605853) (lf 900825486107148352) (lf 68725718605853) (lf 68725718605853)) (node (lf 141303956185273) (lf 7305757411287486660628) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 125906229436579) (lf 878296495940796446) (lf 125906229436579) (lf 125906229436579)) (node (lf 1441222253865320508) (lf 9150422815860589019164) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 125909316706469) (lf 12013649962) (lf 125909316706469) (lf 125909316706469)) (node (lf 140204578824383) (lf 8781532969282489057306) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 10134610055) (lf 3227941) (lf 990899676335603754) (lf 10134610055)) (node (lf 1360147564766552102) (lf 1035935128759353396) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 1925325) (lf 900812291967615016) (lf 1925325) (lf 1925325)) (node (lf 8255299691) (lf 140751448465536) (lf 8255299691) (lf 8255299691))) (node (node (lf 10671562903) (lf 3178845) (lf 1071984266475061352) (lf 10671562903)) (node (lf 1368215) (lf 1026937272601968724) (lf 1368215) (lf 1368215)) (node (lf 12618104422856248573974) (lf 9372062976718496792620) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 111830139851395718072385586) (lf 990899679691243588) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1288081174635470870) (lf 810731505138958360) (lf 1062970472298020956) (lf 1288081174635470870)) (node (lf 106115557187757) (lf 1026904285441196056) (lf 106115557187757) (lf 106115557187757)) (node (lf 9298154428528259072156) (lf 9150539933640156676168) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 16846119099) (lf 1044949472692207636) (lf 16846119099) (lf 16846119099))) (node (node (lf 8412526040113757855876) (lf 900827139132686376) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9445602264933595545776) (lf 9298113862040845713436) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9003074085041038983332) (lf 84665818234906) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 70927023743073) (lf 8781695098869074690074) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 630829) (lf 3375413) (lf 140751448047658) (lf 630829)) (node (lf 106114751766697) (lf 107214866743354) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832771277) (lf 1116985074618597416) (lf 14832771277) (lf 14832771277)) (node (lf 68726792429613) (lf 990873291412176916) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 12416393365) (lf 3391845) (lf 999913479102775356) (lf 12416393365)) (node (lf 12953526441) (lf 1135024763170685014) (lf 12953526441) (lf 12953526441)) (node (lf 16711852233) (lf 8412616116499787612212) (lf 16711852233) (lf 16711852233)) (node (lf 8121131061) (lf 1062970467868835932) (lf 8121131061) (lf 8121131061))) (node (node (lf 10671595673) (lf 1134990678310223896) (lf 8781695135152958406748) (lf 10671595673)) (node (lf 139100905906333) (lf 9150341751067296202780) (lf 139100905906333) (lf 139100905906333)) (node (lf 139652943790238) (lf 1026937270790029396) (lf 139652943790238) (lf 139652943790238)) (node (lf 141304224768189) (lf 8560027925209495666714) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 57727112241189) (lf 810742495423397932) (lf 57727112241189) (lf 57727112241189)) (node (lf 125907840344261) (lf 1035913683719208988) (lf 125907840344261) (lf 125907840344261)) (node (lf 1044962122311188646) (lf 103366105989162) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 141304224751809) (lf 114361021792292) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 14161207443) (lf 3309885) (lf 1062952877964492860) (lf 14161207443)) (node (lf 1482805) (lf 963877535526600768) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 9371810775139363586092) (lf 14430150867) (lf 14430150867)) (node (lf 1135037413930401964) (lf 1044925283033743396) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 6862900449933387776138) (lf 3441009) (lf 8707755023276515573828) (lf 6862900449933387776138)) (node (lf 138001394393243) (lf 139651063988320) (lf 138001394393243) (lf 138001394393243)) (node (lf 6376087579) (lf 8412670162993851039802) (lf 6376087579) (lf 6376087579)) (node (lf 16443416757) (lf 8707601874500905631764) (lf 16443416757) (lf 16443416757))) (node (node (lf 55528088969251) (lf 900827138327379996) (lf 55528088969251) (lf 55528088969251)) (node (lf 8523341871) (lf 783712103512260636) (lf 8523341871) (lf 8523341871)) (node (lf 59930162520133) (lf 9150621013826612281444) (lf 59930162520133) (lf 59930162520133)) (node (lf 9445872513900345000124) (lf 1044931880908816410) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1044936280432255140) (lf 1116987274916986924) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1035945575462789314) (lf 9371720695450234617886) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 62129454227497) (lf 13960085623) (lf 62129454227497) (lf 62129454227497)) (node (lf 3514795) (lf 8560181053094384680996) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286727) (lf 3326217) (lf 1071971071530221604) (lf 286727)) (node (lf 10994520702001000833058) (lf 1144021519279570988) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1646665) (lf 9150539910550412492830) (lf 1646665) (lf 1646665)) (node (lf 66528037642281) (lf 140749300564019) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 29139004497941) (lf 3522881) (lf 999906881227702340) (lf 29139004497941)) (node (lf 93091568007182266614972436) (lf 1026927930309902400) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14698569875) (lf 900814490990870572) (lf 14698569875) (lf 14698569875)) (node (lf 69826572574823) (lf 107761669537834) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1286173) (lf 3391859) (lf 1071971073677705284) (lf 1286173)) (node (lf 1126004372998078618) (lf 1117018061242564708) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16846135515) (lf 1135009369001033786) (lf 16846135515) (lf 16846135515)) (node (lf 2039929) (lf 1062930883167993876) (lf 2039929) (lf 2039929))) (node (node (lf 55528894308389) (lf 1026906486276390940) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114341567) (lf 7084360458003596869660) (lf 17114341567) (lf 17114341567)) (node (lf 64328477483045) (lf 1117019159479058534) (lf 64328477483045) (lf 64328477483045)) (node (lf 70927023726687) (lf 936852086921330714) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1597579) (lf 3195163) (lf 129754184122410) (lf 1597579)) (node (lf 103915728511141) (lf 878304193998700596) (lf 103915728511141) (lf 103915728511141)) (node (lf 630851) (lf 8412499016312405999656) (lf 630851) (lf 630851)) (node (lf 136904835670185) (lf 1071964475467087940) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 6641530511650192507012) (lf 3244363) (lf 130855843790958) (lf 6641530511650192507012)) (node (lf 319511) (lf 1035937878545055816) (lf 319511) (lf 319511)) (node (lf 14832803989) (lf 1135001672419639340) (lf 14832803989) (lf 14832803989)) (node (lf 1144045712696983726) (lf 129754184401004) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 121508719730843) (lf 3391869) (lf 1044949476047650886) (lf 121508719730843)) (node (lf 68723839311917) (lf 139646433361987) (lf 68723839311917) (lf 68723839311917)) (node (lf 105181121531399715726983244) (lf 1144019866924875840) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8523849851) (lf 8707709960891962720276) (lf 8523849851) (lf 8523849851))) (node (node (lf 125906229469349) (lf 107212987826206) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575601) (lf 900805693824106524) (lf 12953575601) (lf 12953575601)) (node (lf 134705812644005) (lf 13960110222) (lf 134705812644005) (lf 134705812644005)) (node (lf 1153061709118423230) (lf 999913476821073946) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 891803995751956615) (lf 3457321) (lf 114362497417258) (lf 891803995751956615)) (node (lf 131403519221903) (lf 1135006071473012788) (lf 131403519221903) (lf 131403519221903)) (node (lf 1794187) (lf 9298113868637915480104) (lf 1794187) (lf 1794187)) (node (lf 15906726115) (lf 1062977067421630568) (lf 15906726115) (lf 15906726115))) (node (node (lf 10671546503) (lf 3342685) (lf 936856487249608764) (lf 10671546503)) (node (lf 3825639449) (lf 1117009268907638868) (lf 3825639449) (lf 3825639449)) (node (lf 14430036119) (lf 1026916380069101614) (lf 14430036119) (lf 14430036119)) (node (lf 2056419) (lf 1153029266276876356) (lf 2056419) (lf 2056419))) (node (node (lf 10671546511) (lf 900827138058944536) (lf 1071978771064406110) (lf 10671546511)) (node (lf 139100906021037) (lf 9150296715071022415900) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332690001951) (lf 1026930673720262728) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889558109) (lf 8560280123490093989908) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 11342766243) (lf 1026913083346157608) (lf 11342766243) (lf 11342766243)) (node (lf 811075) (lf 1026906483659112476) (lf 811075) (lf 811075)) (node (lf 108203214755541699262988326) (lf 1071941381091909658) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 70926889590849) (lf 882795691481841700) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 95667109314694) (lf 3359031) (lf 1044957166320730154) (lf 95667109314694)) (node (lf 105564995961000) (lf 107214866874426) (lf 105564995961000) (lf 105564995961000)) (node (lf 1062970472298815684) (lf 9297969755648862617644) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 110016824868412175078228012) (lf 882790198889971738) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 32437673615379) (lf 3441003) (lf 8560280145480326545468) (lf 32437673615379)) (node (lf 16711622809) (lf 126453166162016) (lf 16711622809) (lf 16711622809)) (node (lf 117661972889752) (lf 1144013269855240244) (lf 117661972889752) (lf 117661972889752)) (node (lf 7852564533) (lf 1153051256509431916) (lf 7852564533) (lf 7852564533))) (node (node (lf 10604478616) (lf 756690503801831452) (lf 9445795937305731367006) (lf 10604478616)) (node (lf 9298010295745849426076) (lf 7084324429206577840156) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 193522637217884) (lf 1026938370301657174) (lf 193522637217884) (lf 193522637217884)) (node (lf 141304224719069) (lf 114359544397850) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 128104447402149) (lf 864785690951942188) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412634141899923931268) (lf 9298275991627431346204) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755045) (lf 13959618602) (lf 66527500755045) (lf 66527500755045)) (node (lf 141304291852480) (lf 7231970443788607258660) (lf 141304291852480) (lf 141304291852480))))) (node (node (node (node (lf 1161964990027153414) (lf 3260685) (lf 8560289139485441769508) (lf 1161964990027153414)) (node (lf 1417261) (lf 954870335063883822) (lf 1417261) (lf 1417261)) (node (lf 7047028805) (lf 9298185920734395400222) (lf 7047028805) (lf 7047028805)) (node (lf 108807456308923179341512744) (lf 114361827221564) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10182836931263069331474) (lf 3227973) (lf 1153029268558577732) (lf 10182836931263069331474)) (node (lf 103915996881045) (lf 1116998270033264704) (lf 103915996881045) (lf 103915996881045)) (node (lf 46734814781461) (lf 954857685445673004) (lf 46734814781461) (lf 46734814781461)) (node (lf 110621361578709332567834702) (lf 122055320911914) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 4093878299) (lf 3539315) (lf 8781641078763290329156) (lf 4093878299)) (node (lf 35738222026781) (lf 1144039659006836836) (lf 35738222026781) (lf 35738222026781)) (node (lf 14967070875) (lf 9298185936127558189114) (lf 14967070875) (lf 14967070875)) (node (lf 13872496543863466164280) (lf 114361021661204) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10773348927599370608674) (lf 1116978478823964700) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12819226783) (lf 9371756723147742019612) (lf 12819226783) (lf 12819226783)) (node (lf 107598678076773038304280644) (lf 1144052852273938544) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 141304358985967) (lf 9445579727140221845530) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 7158066364012550996100) (lf 3326235) (lf 114361826246698) (lf 7158066364012550996100)) (node (lf 103365905588388) (lf 900827139937992756) (lf 103365905588388) (lf 103365905588388)) (node (lf 876623) (lf 9150422822457658785832) (lf 876623) (lf 876623)) (node (lf 9150634525732254580904) (lf 120960238452787) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7822230220957683957892) (lf 3162451) (lf 1062970470150537308) (lf 7822230220957683957892)) (node (lf 1515687) (lf 1117002671837872200) (lf 1515687) (lf 1515687)) (node (lf 134705007206597) (lf 9150611975841031946284) (lf 134705007206597) (lf 134705007206597)) (node (lf 70926084186217) (lf 114361826918460) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 121508719730837) (lf 3539325) (lf 8707854103567829532742) (lf 121508719730837)) (node (lf 68723570810909) (lf 1144050654123114616) (lf 68723570810909) (lf 68723570810909)) (node (lf 121510733455517) (lf 1135012667536048192) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980599019) (lf 8191237155624174780436) (lf 16980599019) (lf 16980599019))) (node (node (lf 125905692565637) (lf 878297596123529256) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953559217) (lf 9150485866255372320796) (lf 12953559217) (lf 12953559217)) (node (lf 130307497435301) (lf 129754385727596) (lf 130307497435301) (lf 130307497435301)) (node (lf 70927023841401) (lf 1153035864151949338) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 598041) (lf 3244331) (lf 1062958370958917674) (lf 598041)) (node (lf 1071961176731410598) (lf 1144021519816441908) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6241755205) (lf 8486529186987256873000) (lf 6241755205) (lf 6241755205)) (node (lf 1126030764565946594) (lf 1071986465699643500) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1253401) (lf 3318163) (lf 8707746011679214305340) (lf 1253401)) (node (lf 8120705081) (lf 1144030866671910996) (lf 8120705081) (lf 8120705081)) (node (lf 999917328870719638) (lf 837768494254080052) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1859763) (lf 120960238862428) (lf 1859763) (lf 1859763))) (node (node (lf 14966841503) (lf 107212585041944) (lf 1153049061915361384) (lf 14966841503)) (node (lf 139101174472885) (lf 6862945485923151052828) (lf 139101174472885) (lf 139101174472885)) (node (lf 105785658228184424664186958) (lf 9150620998433449492552) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 68727329366109) (lf 9445732846229017837588) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 11745419427) (lf 107213658914856) (lf 11745419427) (lf 11745419427)) (node (lf 1859779) (lf 1134992876326617116) (lf 1859779) (lf 1859779)) (node (lf 131407277777063) (lf 98418103189540) (lf 131407277777063) (lf 131407277777063)) (node (lf 70926621089889) (lf 999889283538305060) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 1812111379) (lf 3359035) (lf 1153052355081388074) (lf 1812111379)) (node (lf 483379) (lf 1135014320964337722) (lf 483379) (lf 483379)) (node (lf 14027423944) (lf 837764095133827116) (lf 14027423944) (lf 14027423944)) (node (lf 139104127590605) (lf 1153006176532693018) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10404369013426501156891) (lf 3342701) (lf 8707863105269526151228) (lf 10404369013426501156891)) (node (lf 67624059232299) (lf 136348770959456) (lf 67624059232299) (lf 67624059232299)) (node (lf 136353670561944) (lf 8412616119798322495546) (lf 136353670561944) (lf 136353670561944)) (node (lf 16712114389) (lf 7305604288900155785236) (lf 16712114389) (lf 16712114389))) (node (node (lf 12886179992) (lf 878296495806578716) (lf 12886179992) (lf 12886179992)) (node (lf 4362592303) (lf 774704904257503260) (lf 4362592303) (lf 4362592303)) (node (lf 15369789603) (lf 136347495825504) (lf 15369789603) (lf 15369789603)) (node (lf 141304224522429) (lf 1153006175592464410) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 128105521160357) (lf 94567328907308) (lf 128105521160357) (lf 128105521160357)) (node (lf 56630687899719) (lf 7379454321087469649950) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243913) (lf 130849266098218) (lf 62129454243913) (lf 62129454243913)) (node (lf 3227907) (lf 8781496945983028166692) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1335429) (lf 3227925) (lf 8781713118765142343716) (lf 1335429)) (node (lf 4094009387) (lf 1035935128356700206) (lf 4094009387) (lf 4094009387)) (node (lf 14027399367) (lf 7379472340983537303592) (lf 14027399367) (lf 14027399367)) (node (lf 128108608659657) (lf 1062952878165819452) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 99516071190675) (lf 3162439) (lf 1044943977013116998) (lf 99516071190675)) (node (lf 9002857885867424759972) (lf 1144019867797536832) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832804051) (lf 9298113870836938735660) (lf 14832804051) (lf 14832804051)) (node (lf 110621361574202983892762670) (lf 140747018862634) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 6241361941) (lf 3424633) (lf 9445732872617296904260) (lf 6241361941)) (node (lf 68723570860085) (lf 1135033563021803622) (lf 68723570860085) (lf 68723570860085)) (node (lf 1810525) (lf 9372080998813587701818) (lf 1810525) (lf 1810525)) (node (lf 16712114409) (lf 1062946279015677972) (lf 16712114409) (lf 16712114409))) (node (node (lf 125905424130211) (lf 1144000076588236828) (lf 125905424130211) (lf 125905424130211)) (node (lf 1441187619047702584) (lf 837755299040804892) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 128108474425509) (lf 84671925215258) (lf 128108474425509) (lf 128108474425509)) (node (lf 141304358887615) (lf 8191237158922709663770) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 107763146588293) (lf 3490079) (lf 1071960072789655594) (lf 107763146588293)) (node (lf 1062952877965025444) (lf 107214464090164) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 12175328519692063703106) (lf 900812290893873192) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 7449976939) (lf 129756332187756) (lf 7449976939) (lf 7449976939))) (node (node (lf 5838659603) (lf 3408215) (lf 1062971569662165086) (lf 5838659603)) (node (lf 1466519) (lf 1144024269602144328) (lf 1466519) (lf 1466519)) (node (lf 1761367) (lf 1116987273641852972) (lf 1761367) (lf 1761367)) (node (lf 1657395039200706664) (lf 1153024868230365244) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1288063580369010710) (lf 3441023) (lf 9445777909713082318918) (lf 1288063580369010710)) (node (lf 95509714816837451367415836) (lf 6346436649659320827928) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 995415378645057692) (lf 9372081002112122585152) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 17114816731) (lf 8117459186528457113620) (lf 17114816731) (lf 17114816731))) (node (node (lf 8412490009117514285188) (lf 878304193193394216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197695665) (lf 8412670146501176623132) (lf 141300197695665) (lf 141300197695665)) (node (lf 8707908163813707907236) (lf 114361222987796) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 70927023808625) (lf 8560289133987883630618) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1171595) (lf 3440941) (lf 127557308317738) (lf 1171595)) (node (lf 97318524526761) (lf 954865384912748602) (lf 97318524526761) (lf 97318524526761)) (node (lf 761933) (lf 9371972902526925963304) (lf 761933) (lf 761933)) (node (lf 68727060930661) (lf 96766956519444) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1253527) (lf 3490145) (lf 8560181066288524214332) (lf 1253527)) (node (lf 12416622761) (lf 1035945575126450262) (lf 12416622761) (lf 12416622761)) (node (lf 16711868617) (lf 864790092018352180) (lf 16711868617) (lf 16711868617)) (node (lf 8389599349) (lf 130855843512430) (lf 8389599349) (lf 8389599349))) (node (node (lf 122606218043535) (lf 107212585173016) (lf 8560289170271767347292) (lf 122606218043535)) (node (lf 103915996946589) (lf 8412471988117571960860) (lf 103915996946589) (lf 103915996946589)) (node (lf 140202699579551) (lf 9372062992111659581512) (lf 140202699579551) (lf 140202699579551)) (node (lf 114852565098911132447113276) (lf 9445804903823055896596) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15503515783) (lf 1135014319756378152) (lf 15503515783) (lf 15503515783)) (node (lf 11953868503918762827842) (lf 9150611967044938924060) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 131407143297191) (lf 1044933530847346724) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304359002361) (lf 1153011673150603300) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 10403094675) (lf 3522875) (lf 990895283926433852) (lf 10403094675)) (node (lf 1532083) (lf 900827140743299136) (lf 1532083) (lf 1532083)) (node (lf 1712328) (lf 864785693971841068) (lf 1712328) (lf 1712328)) (node (lf 1135037413930598604) (lf 882795696448110628) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 120407194837147) (lf 3285391) (lf 8781713131959281877052) (lf 120407194837147)) (node (lf 94905178124558541550665770) (lf 138551552344160) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241869851) (lf 9298059835337991585850) (lf 6241869851) (lf 6241869851)) (node (lf 16980549813) (lf 936838892378947604) (lf 16980549813) (lf 16980549813))) (node (node (lf 11208532131) (lf 878307490923020316) (lf 11208532131) (lf 11208532131)) (node (lf 4228341791) (lf 9297933718055750565916) (lf 4228341791) (lf 4228341791)) (node (lf 1876069) (lf 1144050653250650208) (lf 1876069) (lf 1876069)) (node (lf 139104127525053) (lf 114361021710362) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1044931881915957412) (lf 1026927928967725100) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 127008023060679) (lf 774706003769131038) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273269289) (lf 107764153450564) (lf 57731273269289) (lf 57731273269289)) (node (lf 3326211) (lf 8560172045895129923620) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335431) (lf 3424537) (lf 13960085546) (lf 1335431)) (node (lf 59927477723173) (lf 1116999921649516590) (lf 59927477723173) (lf 59927477723173)) (node (lf 15638012101) (lf 8486276985408123666472) (lf 15638012101) (lf 15638012101)) (node (lf 128108608430249) (lf 990899682174271556) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 99516071190661) (lf 3293511) (lf 120960239140956) (lf 99516071190661)) (node (lf 516153) (lf 109960491696200) (lf 516153) (lf 516153)) (node (lf 121510330785941) (lf 9371909854331165917228) (lf 121510330785941) (lf 121510330785941)) (node (lf 139654017663206) (lf 13960085646) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 12684861595) (lf 3539321) (lf 8781713136357328388164) (lf 12684861595)) (node (lf 35738221977645) (lf 136352529055856) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725987057749) (lf 9371846814931498893376) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249018041) (lf 936852086518677524) (lf 17249018041) (lf 17249018041))) (node (node (lf 99517413531813) (lf 878307491057238046) (lf 99517413531813) (lf 99517413531813)) (node (lf 1441222253865320504) (lf 9297996768450533867548) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 134706081112293) (lf 11812323379) (lf 134706081112293) (lf 134706081112293)) (node (lf 140204578693311) (lf 936857584479551514) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 11208351879) (lf 3309861) (lf 999906875724562474) (lf 11208351879)) (node (lf 97318524477583) (lf 98965375549492) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679499) (lf 9150485872852442087464) (lf 1679499) (lf 1679499)) (node (lf 7449960491) (lf 1044956071842349148) (lf 7449960491) (lf 7449960491))) (node (node (lf 10268893319) (lf 3195229) (lf 1153049059767877736) (lf 10268893319)) (node (lf 855785096216887446) (lf 1026937276360065108) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 14967038163) (lf 9372080991117006307372) (lf 14967038163) (lf 14967038163)) (node (lf 2056437) (lf 999906878946000964) (lf 2056437) (lf 2056437))) (node (node (lf 10671579287) (lf 878300893584719896) (lf 1071977671552778332) (lf 10671579287)) (node (lf 139101174472891) (lf 6346391615862070296604) (lf 139101174472891) (lf 139101174472891)) (node (lf 1135028616360984732) (lf 9371900862525073948744) (lf 1135028616360984732) (lf 1135028616360984732)) (node (lf 9372081034554964132026) (lf 1062963871201722388) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1368103) (lf 954855489308098600) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 963856088607408156) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 882803943590625306) (lf 1892455) (lf 1892455)) (node (lf 70927023743041) (lf 8781713113267584204826) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 147339658756124) (lf 3391797) (lf 999920069864292394) (lf 147339658756124)) (node (lf 864788446912544936) (lf 1026922978950807610) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 15906513101) (lf 1144006672785473576) (lf 15906513101) (lf 15906513101)) (node (lf 110016824881924623630630988) (lf 1044916486940721172) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1515673) (lf 3359079) (lf 1044949475376562236) (lf 1515673)) (node (lf 12953526425) (lf 1144031962425442390) (lf 12953526425) (lf 12953526425)) (node (lf 14295834777) (lf 9371846808334429126708) (lf 14295834777) (lf 14295834777)) (node (lf 8389566565) (lf 1153042460416409692) (lf 8389566565) (lf 8389566565))) (node (node (lf 12953313437) (lf 1135014318682636312) (lf 9445777921807710224476) (lf 12953313437)) (node (lf 7084401006900703232156) (lf 9297915703657241051164) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 139652943757470) (lf 9298185950421209350228) (lf 139652943757470) (lf 139652943757470)) (node (lf 139105067180253) (lf 8707601877799440515098) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 7046766631) (lf 878300894926897196) (lf 7046766631) (lf 7046766631)) (node (lf 125908377215173) (lf 9150620974244193681436) (lf 125908377215173) (lf 125908377215173)) (node (lf 1071984270166769830) (lf 107764152565802) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 141304291885304) (lf 1044931881579905060) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 14161240211) (lf 3350935) (lf 1153024870512066620) (lf 14161240211)) (node (lf 33538661720085) (lf 105562445185088) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698586323) (lf 7822320301741961707564) (lf 14698586323) (lf 14698586323)) (node (lf 9298226494919463764140) (lf 1062939681543258148) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 8043492070650799079562) (lf 3457393) (lf 990906280384888900) (lf 8043492070650799079562)) (node (lf 855787295844221082) (lf 1035953267949748324) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6107586587) (lf 8486457139288823463994) (lf 6107586587) (lf 6107586587)) (node (lf 991351) (lf 96766955700244) (lf 991351) (lf 991351))) (node (node (lf 29140078338083) (lf 954870333855924252) (lf 29140078338083) (lf 29140078338083)) (node (lf 8523341855) (lf 783712104586002460) (lf 8523341855) (lf 8523341855)) (node (lf 55531981545509) (lf 1117018059967430756) (lf 55531981545509) (lf 55531981545509)) (node (lf 9445872513899808129212) (lf 1062946279418331162) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 32438747504683) (lf 1116999921515298860) (lf 32438747504683) (lf 32438747504683)) (node (lf 963880284776317062) (lf 9297942726354516951070) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 66527500738633) (lf 120958292983900) (lf 66527500738633) (lf 66527500738633)) (node (lf 3547567) (lf 990906278237405220) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286739) (lf 3178765) (lf 1153035864823037988) (lf 286739)) (node (lf 10994736874783114616866) (lf 878300895061114926) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 57729259987013) (lf 9298122870339612098590) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129453998121) (lf 140749300564087) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 46731190542357) (lf 3547567) (lf 1044942877501489220) (lf 46731190542357)) (node (lf 103916265447589) (lf 1035935129564659776) (lf 103916265447589) (lf 103916265447589)) (node (lf 8043744303020015894674) (lf 9150485875051465343020) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129856897071) (lf 108861181181994) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1946378261) (lf 3424627) (lf 1153035866970521668) (lf 1946378261)) (node (lf 1548349) (lf 1117018065000661092) (lf 1548349) (lf 1548349)) (node (lf 14832853147) (lf 1144016568389992506) (lf 14832853147) (lf 14832853147)) (node (lf 13872528070710259515496) (lf 846773496901500948) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 55528894341157) (lf 1026927927893983260) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325103) (lf 7379508363183486566428) (lf 12819325103) (lf 12819325103)) (node (lf 57731139018789) (lf 1144040757645934694) (lf 57731139018789) (lf 57731139018789)) (node (lf 115457138711704186634747966) (lf 8117414153830718210074) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1335443) (lf 3244315) (lf 140749300564010) (lf 1335443)) (node (lf 130304007577765) (lf 864790093830291508) (lf 130304007577765) (lf 130304007577765)) (node (lf 745549) (lf 7822257249148155150376) (lf 745549) (lf 745549)) (node (lf 1117020816129425608) (lf 114362498310214) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7822122132367603810436) (lf 3260747) (lf 140751448440960) (lf 7822122132367603810436)) (node (lf 93696104730989123072213014) (lf 109960491827272) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16443416773) (lf 1144008871808598060) (lf 16443416773) (lf 16443416773)) (node (lf 62129856946281) (lf 130853696028782) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12684861589) (lf 3416479) (lf 1062963874557165638) (lf 12684861589)) (node (lf 68723839311901) (lf 139651063988336) (lf 68723839311901) (lf 68723839311901)) (node (lf 105180088500219139439820828) (lf 1026926275673751616) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8389615675) (lf 9445579723841686962196) (lf 8389615675) (lf 8389615675))) (node (node (lf 125905424130181) (lf 1116979578335592478) (lf 125905424130181) (lf 125905424130181)) (node (lf 17248559295) (lf 8412616103305648078876) (lf 17248559295) (lf 17248559295)) (node (lf 128108474179749) (lf 13959807095) (lf 128108474179749) (lf 128108474179749)) (node (lf 1153061708313116862) (lf 1044949473094860826) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 335879) (lf 3522857) (lf 990900775847247914) (lf 335879)) (node (lf 131403384938639) (lf 1135014320561684532) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925259) (lf 1026913080728879144) (lf 1925259) (lf 1925259)) (node (lf 16846266603) (lf 1071984266676387944) (lf 16846266603) (lf 16846266603))) (node (node (lf 14429708439) (lf 3162463) (lf 8117450201319434911804) (lf 14429708439)) (node (lf 8120639541) (lf 1135023663659057236) (lf 8120639541) (lf 8120639541)) (node (lf 122609976631495) (lf 7084387492795500675124) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056403) (lf 114362498007110) (lf 2056403) (lf 2056403))) (node (node (lf 14966579351) (lf 954846693215076376) (lf 1153043564357222494) (lf 14966579351)) (node (lf 139100906021021) (lf 9297870667660967264284) (lf 139100906021021) (lf 139100906021021)) (node (lf 69825498701855) (lf 9150611991234194735176) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889492573) (lf 8707854076080038838292) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 11745435815) (lf 1026927928699289640) (lf 11745435815) (lf 11745435815)) (node (lf 1614019) (lf 1035913683048071196) (lf 1614019) (lf 1614019)) (node (lf 131407277777123) (lf 1071955127940530202) (lf 131407277777123) (lf 131407277777123)) (node (lf 70926889525345) (lf 891802890870800420) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 95668115988618) (lf 3408183) (lf 1071978764487606314) (lf 95668115988618)) (node (lf 105564995944616) (lf 1116994971498381370) (lf 105564995944616) (lf 105564995944616)) (node (lf 6375989319) (lf 7084387488397454164012) (lf 6375989319) (lf 6375989319)) (node (lf 110016824881924623227781164) (lf 114359545217050) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 50031738707987) (lf 3178861) (lf 8707854098070271393852) (lf 50031738707987)) (node (lf 9150449853405299277976) (lf 126456924258400) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 136353804877976) (lf 864793390553235514) (lf 136353804877976) (lf 136353804877976)) (node (lf 7852433461) (lf 792718206744870932) (lf 7852433461) (lf 7852433461))) (node (node (lf 105563720745112) (lf 878294296783290396) (lf 8781713156148537688168) (lf 105563720745112)) (node (lf 9298023808193998979228) (lf 7379472334386467536924) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6913040483) (lf 125351842578528) (lf 6913040483) (lf 6913040483)) (node (lf 141304224719037) (lf 990876586591207450) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 128104984289447) (lf 878307491996762156) (lf 128104984289447) (lf 128104984289447)) (node (lf 8412670170696942895236) (lf 9372062967922403770396) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273498697) (lf 122057803939882) (lf 57731273498697) (lf 57731273498697)) (node (lf 141304157634752) (lf 936852087592419364) (lf 141304157634752) (lf 141304157634752))))) (node (node (node (node (lf 1106053) (lf 3293453) (lf 8707908128071660404772) (lf 1106053)) (node (lf 33538124898341) (lf 107214061436974) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912455614661) (lf 9298194927933650157598) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807751488355205487591464) (lf 114361826730044) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10182981046451145187346) (lf 3260741) (lf 114362498285638) (lf 10182981046451145187346)) (node (lf 134702859460773) (lf 1116999922857476160) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327672045637) (lf 8412670155297269645356) (lf 64327672045637) (lf 64327672045637)) (node (lf 110620845065368920025317422) (lf 127552879132714) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 6241361947) (lf 3252619) (lf 9445723865418042146884) (lf 6241361947)) (node (lf 68723839311931) (lf 1144039662764933220) (lf 68723839311931) (lf 68723839311931)) (node (lf 14698569883) (lf 9298194943326812946490) (lf 14698569883) (lf 14698569883)) (node (lf 13872528070710259417144) (lf 990888684977618964) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10773348927599370633253) (lf 1116999920441557020) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 17114325167) (lf 7084387479601361141788) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076773038304280612) (lf 9372081032898448162936) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304358985951) (lf 7305793443383040573466) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 11074183301) (lf 3359007) (lf 999902477677985834) (lf 11074183301)) (node (lf 129754184655012) (lf 954870335466537012) (lf 129754184655012) (lf 129754184655012)) (node (lf 745539) (lf 9297996775047603634216) (lf 745539) (lf 745539)) (node (lf 1117020816129196200) (lf 120960239165532) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 7822230220957885309060) (lf 3375445) (lf 1071977669405294684) (lf 7822230220957885309060)) (node (lf 1515671) (lf 1135017066589290568) (lf 1515671) (lf 1515671)) (node (lf 121510330671253) (lf 9298185928430976794668) (lf 121510330671253) (lf 121510330671253)) (node (lf 13577380161132323242088) (lf 990895281644732476) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 990895282651873428) (lf 3359103) (lf 8707863110767084290118) (lf 990895282651873428)) (node (lf 68723570745373) (lf 1144050657881211000) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103053766813) (lf 1144019866925006912) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599003) (lf 8560172037099036901396) (lf 16980599003) (lf 16980599003))) (node (node (lf 125906229436549) (lf 810740301231980584) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197728433) (lf 9298059818845317169180) (lf 141300197728433) (lf 141300197728433)) (node (lf 134705543946405) (lf 98418103058452) (lf 134705543946405) (lf 134705543946405)) (node (lf 70927023841393) (lf 8191345245313766752282) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 598057) (lf 3260715) (lf 1071965570347876394) (lf 598057)) (node (lf 1071953480082833550) (lf 864793392365174842) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 7315497029) (lf 1026913081534218280) (lf 7315497029) (lf 7315497029)) (node (lf 1941613) (lf 1153052358504087662) (lf 1941613) (lf 1941613))) (node (node (lf 1677910037) (lf 3375457) (lf 8781532987974186729532) (lf 1677910037)) (node (lf 8120639529) (lf 117657073090646) (lf 8120639529) (lf 8120639529)) (node (lf 14430150857) (lf 9150422829054728552500) (lf 14430150857) (lf 14430150857)) (node (lf 1728691) (lf 122059750490206) (lf 1728691) (lf 1728691))) (node (node (lf 87421577519247) (lf 1026904287253135384) (lf 1071986467645800556) (lf 87421577519247)) (node (lf 106115557073053) (lf 7379454319987958022172) (lf 106115557073053) (lf 106115557073053)) (node (lf 105785658228184424664121374) (lf 1117002666804641864) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 68726792364093) (lf 8781695095570539806740) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15503515811) (lf 1116985075893731368) (lf 15503515811) (lf 15503515811)) (node (lf 1613893) (lf 1144000075715575836) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 882803944261713956) (lf 128108608413863) (lf 128108608413863)) (node (lf 70926621089857) (lf 1044925280483098660) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 1812127763) (lf 3391803) (lf 882808892869345340) (lf 1812127763)) (node (lf 417827) (lf 1144016569262653498) (lf 417827) (lf 417827)) (node (lf 14027423944) (lf 8412553061706957799468) (lf 14027423944) (lf 14027423944)) (node (lf 139104127590573) (lf 90169483280420) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10404369013426366930962) (lf 3162479) (lf 8707908141265799938108) (lf 10404369013426366930962)) (node (lf 67624059232283) (lf 136352529055840) (lf 67624059232283) (lf 67624059232283)) (node (lf 1794139) (lf 8486403096093294919738) (lf 1794139) (lf 1794139)) (node (lf 16712114357) (lf 936833394820726804) (lf 16712114357) (lf 16712114357))) (node (node (lf 1335331) (lf 878300893853155356) (lf 1335331) (lf 1335331)) (node (lf 4362592287) (lf 8412490002516081475612) (lf 4362592287) (lf 4362592287)) (node (lf 15772475619) (lf 138546787516512) (lf 15772475619) (lf 15772475619)) (node (lf 139104664527069) (lf 846773497304154138) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 128105521225897) (lf 94564442988588) (lf 128105521225897) (lf 128105521225897)) (node (lf 98530627489893313900199942) (lf 7822176178857304195102) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243881) (lf 130853897093162) (lf 62129454243881) (lf 62129454243881)) (node (lf 3260675) (lf 936856485638996004) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 9445804912619148918820) (lf 1597573)) (node (lf 59927477723179) (lf 95666840666158) (lf 59927477723179) (lf 59927477723179)) (node (lf 15638012103) (lf 7895981175048344272936) (lf 15638012103) (lf 15638012103)) (node (lf 128108608659625) (lf 1071960077420576828) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 99516339626131) (lf 3211591) (lf 1062958375522631750) (lf 99516339626131)) (node (lf 9002857885867424759956) (lf 1144021520621748288) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916741) (lf 963864884700430380) (lf 14295916741) (lf 14295916741)) (node (lf 131407411994799) (lf 103365905334332) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 51131384569877) (lf 3449251) (lf 8707908145663846449220) (lf 51131384569877)) (node (lf 33539064438813) (lf 1144040758518464614) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555816989) (lf 7822320312737077985344) (lf 53332555816989) (lf 53332555816989)) (node (lf 16712114361) (lf 1153018271563251732) (lf 16712114361) (lf 16712114361))) (node (node (lf 99517413499043) (lf 756691608145297438) (lf 99517413499043) (lf 99517413499043)) (node (lf 11806492703664705601592) (lf 8412553052910864777244) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 130307497681093) (lf 90169483354148) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304358756543) (lf 8560172040397571784730) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1105927) (lf 3178789) (lf 1153024867290284074) (lf 1105927)) (node (lf 1433647) (lf 1026919680415924276) (lf 1433647) (lf 1433647)) (node (lf 1679555) (lf 8412616109902717845544) (lf 1679555) (lf 1679555)) (node (lf 7315742763) (lf 130855843250227) (lf 7315742763) (lf 7315742763))) (node (node (lf 5838725143) (lf 3424599) (lf 1071978768916922462) (lf 5838725143)) (node (lf 1564839) (lf 116557561462868) (lf 1564839) (lf 1564839)) (node (lf 52232641470535) (lf 1144008871808729132) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007733) (lf 891820487888912452) (lf 1007733) (lf 1007733))) (node (node (lf 1288081172555055126) (lf 3473791) (lf 999920077514719324) (lf 1288081172555055126)) (node (lf 95509714830349899516968988) (lf 8412616101106624823320) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1135028616763703452) (lf 8486457146985404858440) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17114816699) (lf 990906277163663380) (lf 17114816699) (lf 17114816699))) (node (node (lf 8412526037914533249156) (lf 864783496760524840) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17248559289) (lf 954848890426392604) (lf 17248559289) (lf 17248559289)) (node (lf 9003056068993060733092) (lf 1044933529773604884) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 70927023808609) (lf 8707863086577828479002) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1269899) (lf 3457325) (lf 129756331606058) (lf 1269899)) (node (lf 106114751783085) (lf 954870335869190202) (lf 106114751783085) (lf 106114751783085)) (node (lf 893005) (lf 1035920280788975656) (lf 893005) (lf 893005)) (node (lf 62129722662957) (lf 882786900355088404) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 12416393365) (lf 3514795) (lf 8707755018878469062716) (lf 12416393365)) (node (lf 12416622745) (lf 117657073221718) (lf 12416622745) (lf 12416622745)) (node (lf 14430052505) (lf 9298023803242437673012) (lf 14430052505) (lf 14430052505)) (node (lf 8121131109) (lf 140751448162432) (lf 8121131109) (lf 8121131109))) (node (node (lf 122608365592719) (lf 1116976279800709144) (lf 9445732885811436437596) (lf 122608365592719)) (node (lf 139100905971885) (lf 8486258964412544385052) (lf 139100905971885) (lf 139100905971885)) (node (lf 139652943790294) (lf 9372081006510169096264) (lf 139652943790294) (lf 139652943790294)) (node (lf 141304224768237) (lf 738675004102967322) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 8486285992611741450374) (lf 1144006673658003496) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940561512800755778) (lf 9298185919634883772444) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1071984270166999238) (lf 1071946878650048548) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 141304359002305) (lf 846773497975242788) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 14161191059) (lf 3178813) (lf 999902483181191228) (lf 14161191059)) (node (lf 1466531) (lf 954868683447631936) (lf 1466531) (lf 1466531)) (node (lf 5839167571) (lf 9150449846254446313516) (lf 5839167571) (lf 5839167571)) (node (lf 1135037413930598572) (lf 114360216305700) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 102815008776339) (lf 3309935) (lf 9445795918614033694780) (lf 102815008776339)) (node (lf 94905178124558541550665754) (lf 139647305891936) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6376087635) (lf 9371846811632964010042) (lf 6376087635) (lf 6376087635)) (node (lf 16443547861) (lf 8117306064141126238228) (lf 16443547861) (lf 16443547861))) (node (node (lf 15235063971) (lf 900805696709787676) (lf 15235063971) (lf 15235063971)) (node (lf 8523341883) (lf 6862972507520915324956) (lf 8523341883) (lf 8523341883)) (node (lf 57731139264581) (lf 1144052852273938528) (lf 57731139264581) (lf 57731139264581)) (node (lf 9445872513900345131228) (lf 990888685380272154) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1044936279962468516) (lf 94567329038380) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 127007083520135) (lf 9150359766565317345310) (lf 127007083520135) (lf 127007083520135)) (node (lf 66528037642341) (lf 13960085555) (lf 66528037642341) (lf 66528037642341)) (node (lf 3350935) (lf 8707745998485074772004) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3490073) (lf 120958090969130) (lf 1597575)) (node (lf 7315234853) (lf 1135014320159031342) (lf 7315234853) (lf 7315234853)) (node (lf 15638077641) (lf 774711502401011752) (lf 15638077641) (lf 15638077641)) (node (lf 136904835899593) (lf 999906881429028932) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 117110136316053) (lf 3342663) (lf 122059750768734) (lf 117110136316053)) (node (lf 466967) (lf 109964249792584) (lf 466967) (lf 466967)) (node (lf 117112149942421) (lf 1026915279752134700) (lf 117112149942421) (lf 117112149942421)) (node (lf 131407344877742) (lf 120958091378780) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14832345243) (lf 3187075) (lf 9445795923012080205892) (lf 14832345243)) (node (lf 35738221977629) (lf 138547794247792) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332555767837) (lf 105560633245760) (lf 53332555767837) (lf 53332555767837)) (node (lf 16712016057) (lf 8117414150532183326740) (lf 16712016057) (lf 16712016057))) (node (node (lf 95119098552453) (lf 954870333990141982) (lf 95119098552453) (lf 95119098552453)) (node (lf 1441222253865304120) (lf 9371783744745506291740) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 130307766132933) (lf 103363622961203) (lf 130307766132933) (lf 130307766132933)) (node (lf 140203773386943) (lf 8560181047596826542106) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 13355835527) (lf 3326245) (lf 1044942872669356074) (lf 13355835527)) (node (lf 131403519221927) (lf 107214464221236) (lf 131403519221927) (lf 131403519221927)) (node (lf 1794243) (lf 9371846801737359360040) (lf 1794243) (lf 1794243)) (node (lf 8255266859) (lf 1062970470351863900) (lf 8255266859) (lf 8255266859))) (node (node (lf 14429659287) (lf 3244381) (lf 1071986465498316908) (lf 14429659287)) (node (lf 1515577) (lf 116557561593940) (lf 1515577) (lf 1515577)) (node (lf 14430134471) (lf 9297996778346138517550) (lf 14430134471) (lf 14430134471)) (node (lf 2007267) (lf 1044942875219787844) (lf 2007267) (lf 2007267))) (node (node (lf 10671579279) (lf 864774700667502616) (lf 1153042464845594716) (lf 10671579279)) (node (lf 103916399665325) (lf 7895918118056491204636) (lf 103916399665325) (lf 103916399665325)) (node (lf 1826911) (lf 1135017065582428232) (lf 1826911) (lf 1826911)) (node (lf 2072701) (lf 1071971070456479764) (lf 2072701) (lf 2072701))) (node (node (lf 3154452519) (lf 954870334661230632) (lf 3154452519) (lf 3154452519)) (node (lf 565315) (lf 9150548916650155622428) (lf 565315) (lf 565315)) (node (lf 61029942616135) (lf 114359544471578) (lf 61029942616135) (lf 61029942616135)) (node (lf 70927023611969) (lf 9445804907121590779930) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 96217938911367) (lf 3424565) (lf 1044956066809085994) (lf 96217938911367)) (node (lf 864788446912544936) (lf 1026927929907249210) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14832738501) (lf 6862999537914772619308) (lf 14832738501) (lf 14832738501)) (node (lf 110016824881924623630630956) (lf 1062930885450235924) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1269787) (lf 3408231) (lf 1062963873886076988) (lf 1269787)) (node (lf 16711688377) (lf 1144031966183538774) (lf 16711688377) (lf 16711688377)) (node (lf 16711852185) (lf 98963563479092) (lf 16711852185) (lf 16711852185)) (node (lf 8389566549) (lf 1062977064938602600) (lf 8389566549) (lf 8389566549))) (node (node (lf 12953313433) (lf 1143997877564981272) (lf 8781713149551467921500) (lf 12953313433)) (node (lf 9298023808194401697964) (lf 6420241642551826022428) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70925010329693) (lf 1135023662652325972) (lf 70925010329693) (lf 70925010329693)) (node (lf 139105067180221) (lf 96767358353434) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 7046766629) (lf 837764098019508268) (lf 7046766629) (lf 7046766629)) (node (lf 125908377247941) (lf 1116978477548830748) (lf 125908377247941) (lf 125908377247941)) (node (lf 1071983720075411622) (lf 108863664209962) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 1157564759124410560) (lf 1062946280089419812) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 7748434236364146507923) (lf 3375425) (lf 891820490170613828) (lf 7748434236364146507923)) (node (lf 93089501971846011145191444) (lf 105559559266368) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14295916691) (lf 7896107278036934131756) (lf 14295916691) (lf 14295916691)) (node (lf 1135037413527748780) (lf 1153011674090831908) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 8043618172539944263818) (lf 3482023) (lf 999913479639646276) (lf 8043618172539944263818)) (node (lf 1126004373065261234) (lf 1035953271707844708) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8255135771) (lf 9150539925943575281722) (lf 8255135771) (lf 8255135771)) (node (lf 1040503) (lf 846758097832984596) (lf 1040503) (lf 1040503))) (node (node (lf 55528894275619) (lf 963877533110681628) (lf 55528894275619) (lf 55528894275619)) (node (lf 12953575611) (lf 9150368772665060474908) (lf 12953575611) (lf 12953575611)) (node (lf 59930430971973) (lf 1135032458745348196) (lf 59930430971973) (lf 59930430971973)) (node (lf 9335178535360133824700) (lf 1071953478673088538) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 32438613270563) (lf 1135001673426501676) (lf 32438613270563) (lf 32438613270563)) (node (lf 1035937878814244998) (lf 9297996769550045495326) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500738601) (lf 127555362750568) (lf 66527500738601) (lf 66527500738601)) (node (lf 3383707) (lf 999913477492162596) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 548883) (lf 3195149) (lf 8560280132286187012132) (lf 548883)) (node (lf 10994736881380318609451) (lf 878307492130979886) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 4899528773) (lf 1134993975838244894) (lf 4899528773) (lf 4899528773)) (node (lf 66527500509225) (lf 882808893070671932) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 46732801155093) (lf 3178821) (lf 1062957276011003972) (lf 46732801155093)) (node (lf 103916265447573) (lf 105562445316160) (lf 103916265447573) (lf 103916265447573)) (node (lf 1744981) (lf 9298059827641410191404) (lf 1744981) (lf 1744981)) (node (lf 69826572574767) (lf 13959807018) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 33537051025429) (lf 3473779) (lf 8560280149878373056580) (lf 33537051025429)) (node (lf 35738222026805) (lf 1135032459752079460) (lf 35738222026805) (lf 35738222026805)) (node (lf 14967070931) (lf 1026922977138868282) (lf 14967070931) (lf 14967070931)) (node (lf 113643749955258445950943288) (lf 882802293920530452) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10773132750418941878306) (lf 85771236016156) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 12819325087) (lf 9150395794262824747036) (lf 12819325087) (lf 12819325087)) (node (lf 64328745918533) (lf 1135043453861691504) (lf 64328745918533) (lf 64328745918533)) (node (lf 115457138711704186634616894) (lf 8560136011600552755226) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1597587) (lf 3277083) (lf 882808885621522474) (lf 1597587)) (node (lf 130304812916909) (lf 878307492533633076) (lf 130304812916909) (lf 130304812916909)) (node (lf 876621) (lf 837761896110571560) (lf 876621) (lf 876621)) (node (lf 1117020816129425576) (lf 114362497818694) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 7822230220957885309074) (lf 3293515) (lf 999920075367235676) (lf 7822230220957885309074)) (node (lf 1515699) (lf 109964249923656) (lf 1515699) (lf 1515699)) (node (lf 14295802005) (lf 8486529189186280128556) (lf 14295802005) (lf 14295802005)) (node (lf 70926084202605) (lf 140749300678784) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 14832345237) (lf 3441021) (lf 1071971073811923014) (lf 14832345237)) (node (lf 33538661785629) (lf 1135043454868357240) (lf 33538661785629) (lf 33538661785629)) (node (lf 105181121531399715726917660) (lf 9371972915721065496640) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 8523833403) (lf 936856484565254164) (lf 8523833403) (lf 8523833403))) (node (node (lf 99517413499013) (lf 1144021518340046878) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115557171377) (lf 8486403079600620503068) (lf 106115557171377) (lf 106115557171377)) (node (lf 134706081079493) (lf 120955809267763) (lf 134706081079493) (lf 134706081079493)) (node (lf 1148555359906676926) (lf 1062963871604375578) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 2751668231) (lf 3162411) (lf 999907975236206634) (lf 2751668231)) (node (lf 131404458745999) (lf 1144013270727770164) (lf 131404458745999) (lf 131404458745999)) (node (lf 1053962173263921290) (lf 1134999473396383784) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 16040943843) (lf 1153049056546455603) (lf 16040943843) (lf 16040943843))) (node (node (lf 14429642887) (lf 3211615) (lf 8191237177614407335996) (lf 14429642887)) (node (lf 4362543145) (lf 1135023667417153620) (lf 4362543145) (lf 4362543145)) (node (lf 118211661586583) (lf 8412553066105004310580) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056371) (lf 990900779202871366) (lf 2056371) (lf 2056371))) (node (node (lf 12819095695) (lf 954870333587488792) (lf 1062977069367787624) (lf 12819095695)) (node (lf 106115557138605) (lf 9371657643955939688476) (lf 106115557138605) (lf 106115557138605)) (node (lf 52232909938719) (lf 9371972920119112007752) (lf 52232909938719) (lf 52232909938719)) (node (lf 70926889492541) (lf 9445723839029763080212) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 11342766215) (lf 1035935127954047016) (lf 11342766215) (lf 11342766215)) (node (lf 1630403) (lf 85769423945756) (lf 1630403) (lf 1630403)) (node (lf 128108608643271) (lf 90163376373796) (lf 128108608643271) (lf 128108608643271)) (node (lf 70926889525313) (lf 114360215486500) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 783713206178758790) (lf 3424567) (lf 1062977062656868394) (lf 783713206178758790)) (node (lf 1466419) (lf 1116999922454822970) (lf 1466419) (lf 1466419)) (node (lf 7449731143) (lf 7379535393577343860780) (lf 7449731143) (lf 7449731143)) (node (lf 139104127639781) (lf 1044919785475604506) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10404224882845128286226) (lf 3244397) (lf 9445723861019995635772) (lf 10404224882845128286226)) (node (lf 1531963) (lf 9329049696) (lf 1531963) (lf 1531963)) (node (lf 1117010369560772760) (lf 9298023806540972556346) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16980582645) (lf 6936669407425293664276) (lf 16980582645) (lf 16980582645))) (node (node (lf 12886196380) (lf 774704907143184412) (lf 9445795942803289505896) (lf 12886196380)) (node (lf 1564735) (lf 7822194192156302082076) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 1135032458745249888) (lf 15504023779) (lf 15504023779)) (node (lf 141304224653533) (lf 1044919782924959770) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 101716705222821) (lf 900827139401121836) (lf 101716705222821) (lf 101716705222821)) (node (lf 8412670172895966150788) (lf 9372080982320913285148) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273498665) (lf 127555362160682) (lf 57731273498665) (lf 57731273498665)) (node (lf 3162371) (lf 8560136017098110894116) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138821) (lf 3326221) (lf 8781695104366632828964) (lf 1138821)) (node (lf 3020251173) (lf 1026916381881040942) (lf 3020251173) (lf 3020251173)) (node (lf 13490512069) (lf 9298275992726942973982) (lf 13490512069) (lf 13490512069)) (node (lf 108807751488355205353373736) (lf 1044938474622779443) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10182981059645553156114) (lf 3293509) (lf 990900781484572742) (lf 10182981059645553156114)) (node (lf 134702322458773) (lf 1135012668542779456) (lf 134702322458773) (lf 134702322458773)) (node (lf 51132995510293) (lf 8486457131592242069548) (lf 51132995510293) (lf 51132995510293)) (node (lf 110621361578709332567638062) (lf 129751902421034) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 51131384569883) (lf 3375481) (lf 8560289157077627813956) (lf 51131384569883)) (node (lf 33539064504365) (lf 126456924340326) (lf 33539064504365) (lf 33539064504365)) (node (lf 16846119067) (lf 1144016568390123578) (lf 16846119067) (lf 16846119067)) (node (lf 141303956283625) (lf 999895884232376340) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 95119098552483) (lf 1134992877333479452) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114325151) (lf 7379535384781250838556) (lf 17114325151) (lf 17114325151)) (node (lf 130307766132963) (lf 13960110199) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304358985919) (lf 936856484967907354) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 13221666949) (lf 3408159) (lf 1044938474622779434) (lf 13221666949)) (node (lf 129754989985965) (lf 963869285632622644) (lf 129754989985965) (lf 129754989985965)) (node (lf 876611) (lf 8412580081105698816040) (lf 876611) (lf 876611)) (node (lf 1117020815994978472) (lf 122059750793310) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 2080579607) (lf 3490133) (lf 1153042462698111068) (lf 2080579607)) (node (lf 1564851) (lf 1135017070347386952) (lf 1564851) (lf 1564851)) (node (lf 134704470204565) (lf 1035922479812231212) (lf 134704470204565) (lf 134704470204565)) (node (lf 1657386792662171752) (lf 1044938477173276732) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1302559) (lf 3383707) (lf 8707908146763358076998) (lf 1302559)) (node (lf 95507501207548606221221916) (lf 1144052856904466556) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 139103053717661) (lf 9298276011418640646208) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980598971) (lf 8781532965983954173972) (lf 16980598971) (lf 16980598971))) (node (node (lf 6641602578041397330052) (lf 878300894658461736) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17248559293) (lf 9371846795140289593372) (lf 17248559293) (lf 17248559293)) (node (lf 9003074085041039229124) (lf 846758101792555028) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 70927023841377) (lf 8560280126788628873242) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 4899282969) (lf 3309867) (lf 120960238452778) (lf 4899282969)) (node (lf 1071961176731410574) (lf 878307492936286266) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 630853) (lf 9150611973642008690728) (lf 630853) (lf 630853)) (node (lf 59930565189677) (lf 738671712278970388) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 1261038683667218452) (lf 3440993) (lf 9445615774628938547260) (lf 1261038683667218452)) (node (lf 8120639513) (lf 117660831187030) (lf 8120639513) (lf 8120639513)) (node (lf 16711868629) (lf 9297996781644673400884) (lf 16711868629) (lf 16711868629)) (node (lf 1126034062429536434) (lf 127557308629096) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 105014032031887) (lf 1035935126880305176) (lf 1153051260938616940) (lf 105014032031887)) (node (lf 139101174472877) (lf 7822176177757792567324) (lf 139101174472877) (lf 139101174472877)) (node (lf 140202699612375) (lf 1135017065582559304) (lf 140202699612375) (lf 140202699612375)) (node (lf 114852675792889672658419772) (lf 9445777882225291624468) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 11745419399) (lf 1116999921246863400) (lf 11745419399) (lf 11745419399)) (node (lf 55531042054213) (lf 8486529180390187106332) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526599) (lf 114360215560228) (lf 131407143526599) (lf 131407143526599)) (node (lf 70926620958785) (lf 1062939679261016100) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 5570256915) (lf 3440955) (lf 891816092124102716) (lf 5570256915)) (node (lf 417811) (lf 1144021520219095098) (lf 417811) (lf 417811)) (node (lf 14027423944) (lf 9297996777246626889772) (lf 14027423944) (lf 14027423944)) (node (lf 130307497500845) (lf 96768030261284) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 87421711769747) (lf 3211631) (lf 8781695117560772362300) (lf 87421711769747)) (node (lf 34638576050203) (lf 138547794247776) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376104027) (lf 900822187572265018) (lf 6376104027) (lf 6376104027)) (node (lf 16980549861) (lf 8117261028144852451348) (lf 16980549861) (lf 16980549861))) (node (node (lf 2885984291) (lf 837755301926486044) (lf 2885984291) (lf 2885984291)) (node (lf 8523358271) (lf 774704905331245084) (lf 8523358271) (lf 8523358271)) (node (lf 15504007331) (lf 139646433362016) (lf 15504007331) (lf 15504007331)) (node (lf 139104664527037) (lf 882802294323183642) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 828759099802173604) (lf 107213927219244) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 98531217785703672605851654) (lf 7379472335485979164702) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 140749501890602) (lf 66527500755017) (lf 66527500755017)) (node (lf 3293443) (lf 8117450188125295378468) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138823) (lf 3375385) (lf 103365904662570) (lf 1138823)) (node (lf 7315234859) (lf 107214061568046) (lf 7315234859) (lf 7315234859)) (node (lf 14027399365) (lf 774711501327269928) (lf 14027399365) (lf 14027399365)) (node (lf 136904835915977) (lf 891820490371940420) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 117110136283283) (lf 3227975) (lf 1071965574777389126) (lf 117110136283283)) (node (lf 9002839869819446395028) (lf 954873081494143048) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916693) (lf 9150548925446248644652) (lf 14295916693) (lf 14295916693)) (node (lf 140203773485231) (lf 107763951845444) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 6241624093) (lf 3473785) (lf 8781695121958818873412) (lf 6241624093)) (node (lf 68723570860077) (lf 1144040762276560998) (lf 68723570860077) (lf 68723570860077)) (node (lf 51133398294557) (lf 8412616123096857378880) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249018089) (lf 7231970434992514236436) (lf 17249018089) (lf 17249018089))) (node (node (lf 125905692565667) (lf 878294296917508126) (lf 125905692565667) (lf 125905692565667)) (node (lf 11806492703664705601592) (lf 837755300114546716) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 130307497681061) (lf 9529876522) (lf 130307497681061) (lf 130307497681061)) (node (lf 140204578824415) (lf 8707745992987516633114) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 581639) (lf 3195173) (lf 114362363183146) (lf 581639)) (node (lf 61026049810471) (lf 1026927929504596020) (lf 61026049810471) (lf 61026049810471)) (node (lf 1794253) (lf 8486403086197690269736) (lf 1794253) (lf 1794253)) (node (lf 7449960547) (lf 130855843815534) (lf 7449960547) (lf 7449960547))) (node (node (lf 10268893331) (lf 3539287) (lf 1153043562209738846) (lf 10268893331)) (node (lf 1564823) (lf 116561319559252) (lf 1564823) (lf 1564823)) (node (lf 12618104422856248672278) (lf 9298276000423524368428) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1007699) (lf 114362363789380) (lf 1007699) (lf 1007699))) (node (node (lf 10551960982613777399830) (lf 878294296514854936) (lf 1044956073788506204) (lf 10551960982613777399830)) (node (lf 106115557187765) (lf 9371846792941266337816) (lf 106115557187765) (lf 106115557187765)) (node (lf 1135028616763637916) (lf 954873079682203720) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 16846250171) (lf 999913476418420756) (lf 16846250171) (lf 16846250171))) (node (node (lf 8412526040113556504708) (lf 878307491728326696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17248559281) (lf 9150539909450900865052) (lf 17248559281) (lf 17248559281)) (node (lf 9003074083391570215076) (lf 1071955127537877012) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 70927023808577) (lf 8707908122574102265882) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 368669) (lf 3440943) (lf 130855843250218) (lf 368669)) (node (lf 106114751783081) (lf 102263910301754) (lf 106114751783081) (lf 106114751783081)) (node (lf 14027432133) (lf 9150620980841263448104) (lf 14027432133) (lf 14027432133)) (node (lf 68727060930605) (lf 114359142563860) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1253525) (lf 3539297) (lf 990906279848017980) (lf 1253525)) (node (lf 16711622837) (lf 1117010364661170262) (lf 16711622837) (lf 16711622837)) (node (lf 16711868569) (lf 7822320306140008218676) (lf 16711868569) (lf 16711868569)) (node (lf 8121131093) (lf 1044956069359321180) (lf 8121131093) (lf 8121131093))) (node (node (lf 8191210140077751713934) (lf 1116999920173121560) (lf 8707908158857985982556) (lf 8191210140077751713934)) (node (lf 139100905971869) (lf 756690506821730332) (lf 139100905971869) (lf 139100905971869)) (node (lf 122610177982622) (lf 1026937269984690260) (lf 122610177982622) (lf 122610177982622)) (node (lf 141304224768221) (lf 936838892781600794) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 1384489) (lf 1144021519011135528) (lf 1384489) (lf 1384489)) (node (lf 11953940565911115702338) (lf 9371972895929856196636) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1071984270166999206) (lf 12013928490) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 141304358969537) (lf 882802294994272292) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 10403111059) (lf 3277117) (lf 1044938479454978108) (lf 10403111059)) (node (lf 1466515) (lf 954870336271843392) (lf 1466515) (lf 1466515)) (node (lf 102157552558725185994768402) (lf 9298023798844391161900) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1067481769849749676) (lf 990882087505199140) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 120409073901723) (lf 3342703) (lf 936857587298123844) (lf 120409073901723)) (node (lf 105016045559963) (lf 139646433230915) (lf 105016045559963) (lf 105016045559963)) (node (lf 8255168603) (lf 954865382027067450) (lf 8255168603) (lf 8255168603)) (node (lf 16443547829) (lf 8560027921910960783380) (lf 16443547829) (lf 16443547829))) (node (node (lf 1351717) (lf 900805692213452828) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 7822203199355556839452) (lf 4228243487) (lf 4228243487)) (node (lf 57731139264549) (lf 1035953266137808996) (lf 57731139264549) (lf 57731139264549)) (node (lf 9445872513900345131196) (lf 999895884635029530) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1044936280432255142) (lf 107213927350316) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 127008023044231) (lf 9297933719155262193694) (lf 127008023044231) (lf 127008023044231)) (node (lf 62129454227529) (lf 13960110256) (lf 62129454227529) (lf 62129454227529)) (node (lf 3416479) (lf 936857585150640164) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204363) (lf 3522841) (lf 122057602613290) (lf 1204363)) (node (lf 7315365933) (lf 1144021519413788718) (lf 7315365933) (lf 7315365933)) (node (lf 1044949476249747652) (lf 9150359772062875484200) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136904835899561) (lf 1044942877702815812) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 117110136348821) (lf 3162443) (lf 127557308907624) (lf 117110136348821)) (node (lf 516135) (lf 1026930675532202056) (lf 516135) (lf 516135)) (node (lf 14832804037) (lf 94565516967980) (lf 14832804037) (lf 14832804037)) (node (lf 139654017663150) (lf 122057603006558) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 103914386186389) (lf 3219847) (lf 990906280519106630) (lf 103914386186389)) (node (lf 68723839311925) (lf 138551552344176) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725987057693) (lf 1116998268757999680) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153058410180968632) (lf 8191201126827155750932) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 125905692598437) (lf 107212987695134) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691421873) (lf 9298023790048298139676) (lf 106115691421873) (lf 106115691421873)) (node (lf 130307766132901) (lf 107764153172036) (lf 130307766132901) (lf 130307766132901)) (node (lf 1153061709118554334) (lf 8707755000186771390490) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 13355901063) (lf 3408169) (lf 1062957271447273514) (lf 13355901063)) (node (lf 105015240155279) (lf 1116991672963498036) (lf 105015240155279) (lf 105015240155279)) (node (lf 1925315) (lf 954855486422417448) (lf 1925315) (lf 1925315)) (node (lf 109412288176133265261609002) (lf 1071977669606621276) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 10671546515) (lf 3277149) (lf 1153051258791133292) (lf 10671546515)) (node (lf 4362543157) (lf 116561319690324) (lf 4362543157) (lf 4362543157)) (node (lf 14967038151) (lf 8412616113201252728878) (lf 14967038151) (lf 14967038151)) (node (lf 2007251) (lf 1062957273729302596) (lf 2007251) (lf 2007251))) (node (node (lf 12819095707) (lf 878307490654584856) (lf 1044957173300133982) (lf 12819095707)) (node (lf 139100906021045) (lf 711654509474201628) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690034775) (lf 1144024264971386952) (lf 53332690034775) (lf 53332690034775)) (node (lf 70926889607261) (lf 1153035863749296148) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 6912548903) (lf 92368305651752) (lf 6912548903) (lf 6912548903)) (node (lf 581699) (lf 9298122869240100470812) (lf 581699) (lf 581699)) (node (lf 61029808365639) (lf 114361223036954) (lf 61029808365639) (lf 61029808365639)) (node (lf 70926889590897) (lf 96768029442084) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 783713206178758790) (lf 3473717) (lf 1062970465587003434) (lf 783713206178758790)) (node (lf 97318457409704) (lf 1035935129162006586) (lf 97318457409704) (lf 97318457409704)) (node (lf 15906480325) (lf 7084360466799689891884) (lf 15906480325) (lf 15906480325)) (node (lf 110016382146554406048989228) (lf 1153002877997809684) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 32437673631771) (lf 3424615) (lf 1071971073140834364) (lf 32437673631771)) (node (lf 12416524441) (lf 125353654517856) (lf 12416524441) (lf 12416524441)) (node (lf 16711753881) (lf 1144013269855109172) (lf 16711753881) (lf 16711753881)) (node (lf 8389566517) (lf 1153049057486176360) (lf 8389566517) (lf 8389566517))) (node (node (lf 12953297049) (lf 1144021517937393688) (lf 9445795936206219739228) (lf 12953297049)) (node (lf 9298023808194401697948) (lf 6641602571436743295004) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 193520556818524) (lf 9298276022413756923988) (lf 193520556818524) (lf 193520556818524)) (node (lf 139105067049149) (lf 846761396367867930) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10920940896786378440740) (lf 878304193461829676) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 8412670172896167502018) (lf 1134992876326748188) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1908841) (lf 13959061546) (lf 1908841) (lf 1908841)) (node (lf 1157564759124410560) (lf 1071953479344177188) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 1220629) (lf 3408193) (lf 114362364067908) (lf 1220629)) (node (lf 93091568025198314593337380) (lf 107215269396544) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698602707) (lf 900814489917128748) (lf 14698602707) (lf 14698602707)) (node (lf 1957999) (lf 11812323370) (lf 1957999) (lf 1957999))) (node (node (lf 8043618171440365453450) (lf 3539313) (lf 1044949475913433156) (lf 8043618171440365453450)) (node (lf 9224227824150620029082) (lf 125353654616164) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14967087323) (lf 9298113878533520130106) (lf 14967087323) (lf 14967087323)) (node (lf 974951) (lf 114359141744660) (lf 974951) (lf 974951))) (node (node (lf 29140078370853) (lf 85771235885084) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575599) (lf 9297942725255005323292) (lf 12953575599) (lf 12953575599)) (node (lf 59930430971941) (lf 1144039658134306916) (lf 59930430971941) (lf 59930430971941)) (node (lf 9445872510601273245884) (lf 1153018271965904922) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 58827831877675) (lf 1135014320024813612) (lf 58827831877675) (lf 58827831877675)) (node (lf 8486466154191170060422) (lf 9298059819944828796958) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731139051561) (lf 129754386006124) (lf 57731139051561) (lf 57731139051561)) (node (lf 3178761) (lf 1044949473765949476) (lf 3178761) (lf 3178761)))))))
set_option maxRecDepth 524288 in
private def p40864 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b4437486e70dd6008413c800f036a1cfc49e843b00460f9c35d8941160e1f1457f49418876110c29884b3030629344a084df155a1ebc5588383240125060c182c104f2007c00780a9128225643e28950928309a438080b1010e0a0c77a88590aba1ff48c8473f8876110c2988023001e0f9c160827904d21c0400f8ab515be2bbc23a8183149a2a6c26f80a91292021c1418ef51dee3bc442c873f0aea240249ec0230876003c1f382c104d224f44a08ab515be2bbc0c1831f04fe216c3fb8819149a2a6c26f91eb0162273604380ce928324f4011843b001e0f9c16087c912822c1c0c189cd23d6137c5568a4d8bfe0f3c7f949cd84d202c4043828315b2033a49ec43b088614c4011800f07ce09e400f8a7514f62a0454781830a363fbc1e78a7109be02a48f580871de9076e4da82c104f224e438086af003e003c15382a905ba0b8c54b84d90152273453a8a7b127a1b9404380b123de29349028a9303b61ca43d1853d22fe22c43fe8817019d076e53a86e514f6110c21d80550a622a3c28d8f431dde3c0417781daa40b1c0425984430f0215041ba855503b63d228f7c05506061cbc39a8a8f0f5e2a4a4e6c049139924063fe89010d714646458917e95b328a440c4acd8ace176254bc2e323de26d2517c87f1453249442d49d58e6a1e8a0edc2c104d207740ed9191050525163fe8863054924e6357893913aa1c7a420c881122a210246dc92f11b5250656287c914e924e64da86ed128228bc26984d71452013c49c494180421bb400786e9036a1bac37389b50d5e110c21d801f159a134c26b8531015248144a08a97128925064a08183129a013c54f494195b225344ac89410a3617fc8034ad9810e3bd428d9210959b1b9c56c8acd0f8a2b5254bc04f152d27564da804913a947fe57a91db8f762b9a4eac2e305ba24f44e6c9490fa225424dac6af139a26d44e449d19036245444049b5937e1f443e289b513a20b74468c6e70e3d1abe2ef91db23fe273438989d5087611c44df91e70fa21f144da89d107061ca43d187a10a7a19fc1d587790eee144c326855f0d5e234447dc8fd11f5482e1c187292403482c3d149d593aa1ee44df51ffa3b647fc900920d96561ee457552038fa21ee45495201a402137c90687b9240548360268ab0a40301244ae87b9129147fe8fc91e7242a48348ff91db23ee1c7430b861d09b2134c90187c507061114221843b003e005c1d5921304aa19dc900815b0aae03249035201888610ec299877b2401484e2228021002e1a740ea87a50f42484c90bc6c70575485690691eea427007c00b84c1028a0322908c04f1559483e39486cea41b47fc8ed920d0706137c26a8aeb24161f143d18729164d48368ff838323b6479426b920b0f461ca490187c5009a2ab2571cacd15c60fac54d520b888605742ab52098dee0a5a8f7c04923dd481e1c687a30f4a1b1c11e82baa3ff476c8fd91f923ce47fc13152059292013c54d51ffa3fe1ca4389871d088610ec1c687a10f4608f413291fd240a135c26e855702b214ca902d1d723fe05ac0b483590a5e05143bb82bb0cda089413892030fa224f453a8a81144a060c0438ef2a40701340248a9b09be2522900c04912b147fe8ff87d10f8a2a3a8ffca7b0f8e2bba8fec7290eea089c3bc51fb95161f4457551f98876207620e846e8ff31fe440e51f7809225528fac2730e6a1b3a8f9d101042e40da8f8c2af0d9d093e37f8565049d47be0268940a3db09c4149429784e20a5a8f5c94912b21f2449e4fbf9f7e083c10e9022a3d3087c80b4fbf9fba085c7df51e780a63a6a8f2c9cd009a2aa28f1c7bd150d478622a82170c6a19828edd1db13922c6455284df009225428efc92f1161477639487a0a3b701344e451d9809a2732127c3eb0b85093612682b5049d475e06b812702d54756046888d102b23cc40a51d38a0a03ea3bfc13f027603fc13982ba852309c4148477b8efe1aec3bd51d184e61cbc18051cf84e60bea8e6c6f10ef916e60e6856f0bad16ce2d986bd0b714636219805b231a227a8e5cd231ade1f346b951c985520ad40fa4d879a52361c3d88d88a38f049c2568532a38b1bd42d751c385be07da8e0c4691d8a3b348dfc3c711c312fc1fd47f18fe223828dec8e71117243444551bb85b207dc42bc2b5077112e638084b8847308e41528857122a219a1fec3c707f946e65958aeb0f7a2a2a8dbc2d905be05a20fcc1c90bb507ce0f982ab03f146d60298062a36707448d8c5670bad46be48e88468feb1fd444e51ad877a11342be83d4a357149c8d4c80b234f23cc45f51a5877a11342c483d4a34715fc0ee8188a34311ec367519f8dde1b3a427c7f1109d46763208446a337223c41dc8cb1075466628386cea32f190433b4849923e21228cac50b088d22ce25b86b91166464e4928902912724744495191854a21644978862a31f211c8c6c91d1009462e22d846ea313089433b5187923a20828c2c8e9119620328c1c8091073243441c51818a361b743a848d391aa234a179c36904d607ec18482f2a2ff11d425b517d83920aea8bdc3890e6a0bfa8bcc193034a00aa8bbc69922eb07442ee5173a2e6360c2fc8c56a2e717842f38c58a2e317842f28d4ca2df07242eb458d8bc215942c6516d83da079415d45c18aca17028b5c18f033a00aa382c6fb0e09) (ReplayFast.packedGroup 6 0xb84373871f0c321ca43bb8863090a12ec3d18ef5132b0e3434e497f84b2216c1154955801e10ec01183e100aa474422280210cee06dc3bb89950e521ee45008b0b156229b45238ac9061e19541e790ca916301548e881d908761fdc16c895511622bac5328a3f0f722cac1c183b904b2095c4fc8a1908e20c3c0fd902a916325540ec87f705b21ff4010800f14ea26c41c183b904b206dc458495583b21fdc16c87fd0042003c58c8a7507060ee412c88b1137606da3fbc95515ce1fdc58c4955a3f625543e58a7a91631ff402a91d103b211144bf89bb13622bac8fd87b905b22cac4588729070626b44c549b18dde07642228443087629d44aa87cb0e5229ec4d8877893771cf40ec8445088610ec5738b190f6a1f3c53a8aa9150e1ca44d8c53305b20e0c4d6c7a10772095c0af869d09d613940e4861507e62b324bfc99512fe1f2c3e789ad150e0b641dc838314e925fe21d84450cee299451f8b0313f225fc58c49ad932a25543e58a3b14c22bfc54389f5030a095c1878fc103f628524cac43b088a19dc52b8a3115ce2b7c4f5897f830a0c3c32a8fe892ab1f343e78ae68ffb1bc43fe852f0ef21dec394895512bb29d41c9495583b2111421d82e109b21c7c30f846b0cee216c115825912a325248ff8a7a9293480c8f18b2090b707a48f347fd8de201548e881d9088a10ec029802300421ff442d87290ef21ddc2498863131622c658c91fb05b20e0c1dc825900ae27e2431c2e10e3e186430f85710cee1b3c15782b10f421a74129824890b70764221801f001e216c8dc82e109b21374267871f0146155430c88b110c6476c53d485b83b2110c011801705b2216c1c984d909ba133c38f83fb0aaa1864458886314ae28c44bf894915c60c440418f189163005c01183fb14da291c4c98adb1562257458a831101060fac78c48638f72254456a8a3b130e2984041854106223c7a42dc01f001e028c26e839387262baa3fec01f001e218c3fe80a309a226b23fec7fd0e5229d23fec6f110c601548e8877714ea076416c84450876008c00b83830f461e841dc825704b21a7433b81c90c2a2b3447084db15821ff43e5897f00ae27aa3feca1512a229844c389f503f6020c1888efc83b71bec36b917f0e1636bc45841d983b2076c42d81d90ffa076e21d81db075611c48f341db92aa057c0ec81db12fe1f2c4c341db92aa076c0ec8995135b482c53a499592b225540ae815f03b6035c77884430876134426a853308da265452191e6932b01544df89bb135a265457789b094870e8c0ed843b12aa057c22184d10a661dec26a8b2701ae3bc406980db03b21c0c7738f010cda18bc52181131517045c7904a7594ea2a2a780c77b088a10ec010800f04be06bc33b86ef0ef21b0c36385b50576074431641db83b60762593c43b0046003c26884d507c121861c48b268ff71fec430428184d20a0277ac7290f3d3bc6138834b05a21bcc14a4ee78c06181c5524daf925e243a4e8c9d1019d210e47e8842964f015458ec2730e6a0c0a577c0890a3a037c7774ad99102244e48a891295af0e3c25d855683b7076c3df87cb15dd2b0651887cb14752ab634c82509553111421d8b21163a1dec3948677151f1bbc3bc4a8b95ce1ecc57a4a758f961ed459049c98ff2246214cc271053125564aa81d892b301541398958936b1ca43bb495592aa252402489be934b210c47e891692ab1f2c4a880491391250613882d10529218e3fe885b94f61f3457347fd8f961fde3e78a868d5f1c2c13f827d945224420edcb1d0f822b9a0ecc9b503b6250451f8a7504fa07621c9cb190f722caa13ec2c104d201540948aeb23ee05640af89a515161f241b68b270a5e47445608a650dca0c1c1c9887f0fee216c13f817702fe060c4fc8b030cda08c20ecca75136a076c4a08a3f05821abc221843b13163bc429985371dea255404181d9155a216c3fb8819019e02c40278ad915ad076651f8083058209a402a91d114ca0c447908daf1dfa3b9c54782ef1552133456b80b1019e205c40c87fd0fee218c42d82a503b209f277aca750876110c29981db1de93bc600f800f094602aa547c605163129d60ed8ef114ea13548f24a759de2076c54780d715d6057c0ae898b14ea14745608ef589b64792778c1db23ee26d256cc4cd15512ab618282c104d209f4140817f0dbe27e4593834f02d52936773810d1e3925060ed8055149a262c5568941025a0d5c1a48b2715161f245754941955a076c526898b128209c4221843b025214c4379829505a22a3a556c9b503b62934556898a958b1bcc3bc4ab58de61ca43bc4aad813247da54bc7fb110529364a0801f001e040c5268a9381ae0292526c1031282110c21d853303b625045608a4d0a3a2baa526c1db149a2aa44da804912aa135453a815d151f47ec58c4a7595ae2bac2218055134a155c2a18f41020a3eb2526c1db23b1290e02a8f43020a3eba512c5670b5d206e48a881a92b30df417d494183b62c6457586f904e21f143dc91fb164e2cac168834b0e520a542518778927b01fc06741db8d5e076c39f8a31127a1c7c16e8a250fa228ea49ec6e714861f1451d49398dd22b34155871e8e7f1bb416b871e83b7008413c800f0d5e076c38f86e9036a1bac37386d1136a24e439f893d158a1f1455e493d8d5e26d449c81db0e3e)) (q (ReplayFast.packedGroup 6 0x4374032840921b648943fa4065a44a0192939c7830d1d019686e87f500c9498627f8ad69b5f090c34e47f588ba0f14029841b093e497c1ef83e11fca15cc006821d0fe9019686e90db00ca208422e83c5093e14cc29d83e70a064982032d0dd21b6049c410811d1f06117424f80649043014c00680311fca08742bf87f5957a18cc6d790de80cb3c6c03583c500a6437422a83e70ae61fd47f2821d00b62af440284310c66247486f88210486019407447f58ae600dc86e8e0b0b5a49cc3fa927583ce0784564927502d2034c15d823f04c149d656480530746095c15d803900bd1fd613283bf0762057c4a0871f035e13940b684b300160fb43fa87f2a4e7082c55e92718c6a40aa937c02d0365489622e83c50206127c29d85330a0a140c7c18777020a1bbc9128f1aa4db0e8c1208262a4d7085c74052698c661a3a933c3d524cb46f432f5263842e40aa401c87b100549863778776a4bf0f1422e849f00620f828c9c74d0a4d219615286b9232621920dcc1eb057506c60dc801303614976029803b048a018a92dc2d105b6028a92cc14d0575495e28086cea407480c232846722854956427882890d30a944428868a3f31f848fc87e2a4a71c5c2754823923e208a928c0250151493e317862d0ace1772387c70f0fc949361e2845707c148a6029850b02a248a2403c91f100d492e0cf81f2a4930f242235247878a00c41f150f1883a43c2922d0c50e8a433a8bdc27322f5490e53f8a950f6a2a3245fc8bf11e62232914d22901f53eb608581171f593c7609e8f1ca4831ccc3d1523f8e9a198290fc41d08e5211e90f8846a423484491ec43708e148ee054812ca47347dc29b42ff84e60e1c17f523784e60bfa91ac7470e9a3b6a17ec27305f9489e1c892270661237e48a88dea467059c0b182db077148c60b380d7025948be065808a9207240c35c522d9f560ba482c522b803606ca914c01900c120ce46a8832a44f0ba4743521988ba486220cc457083211aa90cc3c5243214c2032c12f00c9489601783e6a43312ac24c92189027243440952239226233a910c821243f247444348b5922a22d290ec2e30575486e27f8536a433484c22352158d9e473c39d52138c92191c367521182922caa906c05300c9482e57782bb0e321f92902c1b505120aea901d12708d24482900c45908d947fe0138446a3f71e742ac51f98dce1df28e3c45d238d47de39782fca3e70f2c36751f181b605a28f7c55d0a4d47ae13c818ca3cb116423851e3871a092a8edcaef02d14766243852890ef23cc43b51b990f6203a8c8c49f0a65404e25185329177247c45d4fef8e2e1f8a7a0c4ff0ab13c7e27f8b2a9e3b01cc8e94f198afa16148094f0185621b2c2eb4efd8b921a72773c12902d536be1218062904f23cc4134b2b8f221562593c7590eca1b3a590c71b09d12c6606b84a701492c56111825a95eb1c5c3f248c195522302577c3a5076a0aea575c27704ea00aa573d1850cc12b8e2e4841107f92b6e38d84e495af05242ab4ad5805e117425683e09593050c0a382ba958306fc2e04abd88aa016c8c2865e9553232c4744aa580620f9254dc4410aad27561c489d495270b840fb4a8784e2026416a829494f7015417dc27305f529d606b816a94e301540298a6d855a0aa40ab4a65915210ca17dc38705f529861c183b894af479c523c43b08e12006486880093bb27744b7831712cd277618c832d13b9290e12481d10d3524b66d7892c945f28bc1404a3f8ce608b217ac26b01be0bd251dc26b05e928c6497892c94330b8438f4a1580d603a2444c91f1111280607489f9a30e20124fac80f10f622424f5c0531d4d220e44188851255217648a885c90d724bc43549e1871609224dfc10d1dd126ee0e485d89327007c0078a9292ab0dfc4dd495193161ecc4c948b18b1e1b3a1c9c2e111a10a4e1c98951002e07641c987f705c21b9c38f86230c320ff40118445004225fc2b8843b001e0f8c8fc829300a61ca443088b10d3a0e340e2824903d2094c33b8775137e0d5c4aa89f913ea27ac3e889e093f329c43e88a9a93eb47cc4fc84071fee0844821495580a628ec57f895513e926fe221843b06b614cc251829687270a4c0ec82d907261bbc4bf8a01163226fc53a4a0183b20b641c986ef12fe0a4c4df8a75241926fe16c844500a60e0c8ee89bb0d3a072430a83ab03ed26ee0e28257049125fe30f871e87270a4c1a8834f072627d402b898687270764149839323f2177c21d8445069e19dc007834b004206dc19d8305137626fc4bf8a3f1606061432a900092ff1f2c52b8a3115be09ac36c897e93f341541079000937f27e43e589ea9377076414983930876188c23583ab23cd0e4e1a7800f069600840db82d907260eac0f84393888a0ad40e281c90d3a477453a88d1072526c625f8556935b124c367497f830a1aba4aac1851ce91abe37d82c50d5d252606b80a291631ca43d091f10e52110c77a8ad70f41218e0e282508ffb1b143bc429383b21ff413882d30de60a4c0d1819b052a1114221843b0cee1dec251885b824e14ca3fec05523a2076422284430876014c0118021003e003c3fe88b105c21b9c38f86230c3e0f84235886310b625545738a3b14c22af45528aff12920f3c4bf89f5061e06147f14955887611ac4aa897f129229ec3dd8af490c7) (q (ReplayFast.packedGroup 6 0xfba961c13f0ca323f407f464f891e1144328864f258314a445f929ca57f05bc10252bd8b920fe295dc4d107f54ae625f83f8a56f002410252b58c6a05bc959c7f314c94a260b480cb0119498e27984ef1f0648a486c50dd880e0f4a481c20510a22992032c0652512240a706c46921b20524755490392060192278c41507f90196278806521ae437422a8e0d100a3aac931813d1f0647de086805a9c1b13c40978eab027a38347c144f189e247dc755459382ea164a958cae3082200341f2528782322b02278d0dd00ca435c278926308aa382c86f86a70c66438483883b71d564a1c9538f1b00b6040c0b08061241a00ec11f91f0a50f2034402884f241a018411a8019007a40ac8688207077e0b9c3f684ed09e604047c144f19d5613c4943890309e34374755926300ca435c22a84f1025e04f47c1810d1c1a49c6402805a9c1b019486b810d21ba1154938929689e3437403290d71d5641c422a917121be498c27892a71e36016c081810d1f0638260398ac101f21ce4906823f05f913c63198e091c1a20348dc8aa911ea213c330865f0e821d2c90682350d1e1a348158565040a081c004837514ca13c435c84f310e628ea957c17300554ab627980eaa557127436752a9876e098a953c11300b54a9601783e6a547046449152a18b3216b4367529f8a162caa94ec48f07ad4a6e37486110ace16c28c8c02d23214a6647a868ca52f461c27980e9000e1fb294ac4f3252701ac07652918b7a0fba947c68d251b23d444d528b9e3604647c14ac180e603ea032c06515824a26755928782924364234846521be434401e9285a4fe41c2941c45d005e12b41f3527f848646d2560c06512073aac4819070921345b41314065a0e22b04032890921ba11547058eab028e04f47c1927f21be498c92e890515923c6c1d89281a3e205aa93fc13d1f06050c0a384551c161a9c35290e121b60edc8b6816b04ca098c105823b120a47c478d527d828a0aea93dc41115a948e627c8a00a3ef45c483851f181a2035415d45938b2645fe2e285709583019448490dd20e22b04755917184864832560cac120e105f60be87e69583437c35390e1076e059a497c5470fd9249601e8066924701cc052491f8a02140c2cc86ce923b172c0ea4909a1ba242408e81271e3641c47558f8308aa240c9318904922b17241fe490d807a2b8a484d0710206437422a81271e36498c02d91b9023a3e0c7558905205618d448490d1121700f403049099c160efc53284ed09f243642ac8061241a0e3401c803b0576241e1d891f0920b04bc0a48a0109f24362481d20d00c2090c01e90df08ce434247ec27324711dfe02a877e8d5f1b6435748ed8dfe2b022e0c6ff0b81170e37f85c287a70ef41e943d7877a0f5a1e8c3bd07a10f561de83d4896f1c0425b48d58e0245fa384c6fb0e111c3637d870c8e0f1bec383470b8df61c2a3c3c6fd0f0d1e2637e87888f0b1bf43c243f1877e0fc21f7c3bf07dd22a62f1917084ff09a413f428384d20a0a1f6c3bf07d9229608c88a8910b09cc8fb4873910a21ca422c8851089207e442881e90f7245445242a5922a0a923f9c87b0fe5214643d8850907b21ec41e482b90f620aa44fc91f113d1fa648f87e8906f247c41b48af91aa22ba42ac8fd10a9238e492890291b3249449148cb924a2362436c92510d920b6497882c90f3232c43c47eb921a1faa44bc90d112d11de48e84768fdb24743f647e7923a1f9a462c91d11d922ae48e88c48d73242c35c48a792121ae2452c9050d71228e48386b88c7f238c31f4477915611da219c8a5086522864518432913f22842194867914e10ca3f6c89f08650a9643382a480171fb400547e98fd2002a3f9c7f300151fbe3f7800a8fd71fac00547e78fce002a933c3bd081615f4226926692ff0b844bf4aa5878a2a9249cc6111271474e02a91d281fb015407e40f980aa03e207fc05501fd040602a8100a35b102c8d64401878e10021fcc3c707f1019e0298066860709cc181430184e60c0207dc05501f512161e4848487c30f141f0407d84ee01f214ac27105290ffe1e383fe87f70f1c1fd4571879615c21efc3c507bd0f9e1e283e687cb0f141f243e3878a0f8a030c05300c13c761e28f1c95ab0f1456a42938f520a4a0ecc7a903b1019603290d120e2437470584551d56014c01e91b500c208ec097813d02922b248158f8321b20ec410b84f924f605ac06a8a011e3523ce347854d11e323c4464c8f3119128060828a00a4f7040c0938f1b140301ac500805aa4af174c0ea51918576035414480a29e3b00c422e84ab0b5a0f9a474c50324ad203e1e3840f15a91fd622e919080cb41c475590dd1c1601943fa8103101e018c78d48a980a63c72031c05323ae035c1d88163159200ec11d8062901f040c705810500be3e0a3fac0372186101c3fa8455077e498c02d880d101e232c43d88e9112222a41e98487205618d4219866109da1cf429a405f80a604f48e98167003201dc1d183b100be49de11d82ba91eb232c47a47f588aa0efc08e8f8324c6016c407887b115222741f684b3205618d421984ed09f22b5c86c4065a1ba01941db87f5020605ac0b3813d1f06041493d48218b22168436747f58fea436c410927724f149ee06b8f1aa4f311741e2849f07cd49de2b9902b244b18d410b8abc80cb) (ReplayFast.packedGroup 6 0x2b24998d16d265f0ec4131532388c219cc924c76d0eb623a492486ce920b43441df840321be119c48290d720e24b56227808100ca4c8c402888707aa0f4c2b98487091e3c6c06b92fd1fca4c9c21b92d500b604347c1932d827a4a1a97ec22503d200b40d98025014924168688037077e100c83881799c160194040844f00c6017c78d8f8300d6041497e8fe525aa241402d8163100a202406587e71002222c028817907a94cae230859b0b1e4ca647485370a661d6c4d652ef88364bba993c4530102019496a9323100a4a9c02d8f1b021a3e0c09e8073250e03e4220920d0ce64c961c28884a64702049318453263e1fb2977d2ef1fca019422f83c500a6434420190db03ba4c7486f8641088e4a1483893218c8245c4121925d029204f434e869f0bb21ccc3648510a50b019432083c500a6117c22380811c16127c29d876d11d2165493c800d25094c7601b83bf0102119c2de83ef112a2274411880300a241c4065931d21ae498c98f8453113d4c7e31d902aa63b020470587f500c613b428281631e363e0c097931b820a2852977d07100ca089497752fd844a4bf28c4c64123112c660178b1881cb112c072463f90f618fa98cc4050a554c5e3b086cea607118497bc7670ce514ae2c283d481cb123c1e94081810240ac0728eab007a14ac94290de99db1cf4339452b8c7641c401e91b5046a33b40818065044a3f94485816f025e052409e820521b23e0c42691af09f2209c40280e900b601ac2298f1b024e435a072c08119da040c07290df1d5614ac861844f00b62024445907100ca382c112917104863f940ad81470286098c972916d21b514ae07290df20564344755805300ca190404083c508be111c981845321ae14ac97b822b262700c42d583e6a5ef3aac0408065044a090c7f2816f25ed4c0e8158ced0206016c83888051126203441d806508be190401b822522e2090c93f8fe502921a74006816f21b216ec981846507de100c1f140e5a1a200dc1df902b010233b4081863b08ce3aac98990c3089e016c40287ed20e22034427880519da01941128fe502de08143f380e504114c4e8159071020633b475590d108ce18ec01b83bf010201941128fe502de4c4c02d880d100a213c3f387ed04120814072c0e5046a3e0c98ac13d24194c4e0b78ced1d56434431d8037077e114c97b90d7046a049c08e82051e363e0c425806b0fd54bde03290d1006e0efc6768103084a114c86b8127023a3c6c7c192f700d64c0c005882701d204bc033800d24f14c4620d83e2a61f1f943f193098e521e9a945c3890e6a1e9a040c081218640ac94590709163166c458528b99da040c227805b23720ef498490d11d564a2c48590df029204f4706863b21b23e0c27c8a64a6171f4c3bc530999da040c227805b100a224c7058037080e3aac94590df08ce0fbc2de930921b5020681592ef1fca05bc032845f19da040c0408f1b024e00bc86b845300b6203441d93032601020604092ef1fca05bc6768103261618c4755803d121646d40978149027a08d486c8f83040a13e4035884d104e03a2985c07f01024bbc7f2806508be0f146768103261619ec7558053007a111c030852d261b04f4096530b82de117c1e28e0b0b2a169c98188391012016c2298eab21ae014c97cc8e9088d0206838806519da4bbc7f290d11d5600dc0b7845f1c164be432086450c86437c233930921b610242de83ef112a20dc978930301020f9c0178f1aa6134c140f681e5260f2b24030920d007208fc15d530584ca097c1d1815b076208ec647c06100720aea040d0d121be119c01b83bf1c16436c2ea81dd081216f40c383ef112a4bc43f48081191d4c0e2b9859d0312077486d52f9a1a24bbc7f2816f00ca117c6768103259e436c0ee92f91e36049c01790d708a6016c406883b031215cc980c4a707cd4be60ee8037077e33b403292f725f2062297bcced020620d441c87e7101201ac02d8f8308a6047486b52db88be4b6a96bc1fd01d933b696b90711d56082c676928ba2e2090c0ad826099db437c75592f72186113c1058e0b205618ec67690d72516434401e890b236a056c0a3814304760aec97fc1e704c94a2e0328e0b08ce00dc203928b112a0fb41f784b30b7616f486d81e90b3e189c12f826503621bb411d823f02b60ec40af82bb0072250404a80c8a5170ef4444889f07a613cc247928a99db437c815863b1d564bdc861844f077a082c081806508c2049c08e8f1b1f0601ac97e90db19da242c09781491c1a436497dc4f914ca20ac0744ceda186102c81590df077a434401b92fb0c8a190c1808ceca5fb11840f4859f0cfa09940d8876d128133b623385df0b7a107c2ea83ef19da22540fe87e8a5f7119c10592df21b616f41f7889511120f5497cc5730ced4bde96b820b25df00c4032845f0b560f9c70592ef25eb1914979c64325e3125425286cea5df117c33b52ed89e603b2975c4c901914b8e2c2840525c54ba64498886a5cf130c06452e58b0a102c1ea52e387aa16f4443889307dd4b861d1817304a14b7e2cf8676a5bb1cbc1d183b7246e04743bc52db8b5619da96cc5950d9d4b5e7f292d5841e40aa969c6f10ef14b4644987fea59f117c2ce8676a59b1e442aa52cb81ae494a964c06b021203a239cc73905fd4b1e15d80bf817e030c01552c5880e)))) (q (q (ReplayFast.packedGroup 6 0x19f2a0fc1d10bad507628580fc95d700ac57581cb05752106420839aa8371cac3968446a50300bc2079280a8330de43c25417801a006c0db5415848e504e0a3920ca8230f1422e8446a81f1b64385540d8dba14843a8540b82ae502601e91b4a80f02d42a184b8a80b1c8c3c2540386ae2a1aa00c6f3150d273605789cc85ff03c417f53df8f860b2c9ef8708a7ff1c5c27253fd8c8219e29fdc7290f4547be27791eea7f313fc22353bd80624ef29e0c3bf27814fde2b9860aa7eb182c3f8889aa7e70e3c3d353f1890a3aaa9f7c20b00b54fb639e8530a7d714cc29d84ed0e7a1fb44728660a6ef2a6c2aa838f0f4105c60b881c10409217e421885e95834ddc56053e9870e22129f3c14902d1018e093806280bf047402f53e5888219da9f1c11d0a0a14ca9f0c3b70e2e1d9c3f253df95b20e52955c49309423c6a257c4af25554f7606d80d305754f6e08684f30a494f6621991a70a454f5e08c814115814bf62cf92fc9d5719f433b872b1d554f562ce9282a7a707a49e8c22504c94f3e107816f00b61fac40453cd8b3a465a9e5c14900c14f2611a920ca78f0edc0b553c58c8a190c25584990d9d4f0e1db8264a56b01ac27992b4907b20f447553c1915e18cc44b53bf8ece14c29dec5ab24f14eee4428100a77316ac11283e725ea19da9dbc16f03114ed693f803b04b54ece279889ea5f701ac97d53b1829245c29d7c1490ab1096e8b8824315920ec40f3825aa75b085c81753ab908e46929aad355088d4ea6320869ea71f1bdc9c75299a532219a9d3c73d0cf548de3979236a74b129c20d83e0a747466c0c453a1805602540db528588ce4a129cfd2e907a9054e0a98060a70f4e1c074539d8a12141c9b9539b9552219a9ccc01900c14e5e2848446a72b16241eb53938c6a1fb244bc89711414e4626183faa71f06a48f6538d8c6a227a9b7c4a726dd4e2e25983faa71318d41025387800a08129c2c2c50e0d4e0e22683d2a70314dc29986f10e561b3a9bfc41512294df61e3841511c14dee39a83890f414de61c88262a6ef0e1c07f53758a1e14349b9473782a2142c030920d088e006411f873702014dce2ca85a70d9d4dc624f936f881e0f829b6c5a503694dae44b8824a6d346e402d53678dde16c29b2c4f926c711a43f6527780c249dc8da536185aa0a529afcf8300b54d761c282fc848b091412382baa4ef0e2c93b535b89da111a9acc12126af01cc07f535581fe1cde39b82fca6a713fc298535187c20f8c2c892f0a69f09e40c5534d833200aa9a2c4f901d14cf631d8204a67700e4948c03b0575435e22f90d6a4b300c421b850f0a1a4a841f348af88ce4a4227ec14f24b113ee27d84fd092222bc453532782024c861c4873505f94b56017928188be129c1f0526f803606d28f5c3c72339248e0908922a32b010415d50df8976121286dc0690201436632080552329435e2d5918890cb071412542ef85de0bc443250d18b9218a2861c81510150ffe2e683fe82fb05f4047507181461be4052502b8e5e0bfa7f2c4a3014d3e0e4fa83d49e371914755c6430d9d383605180a50df247b2705c679088e1cf4276852892ef06bc0d985a9052924162dd869c80cb241475590db00ca41c24b1c487079e47ac053417991d21b3c32284468103014c320859f267501960408e0b02f2435c229806521a2242c7068147028604f48b68f83021a258c026897680cb05e486b8e0b2666437c1df846700ca430c20392d480cb382c032933321be119c1df845f0b3a4cfc9938fe482f3382c032933321be02040bc803d268a242c8da902b1fca04bc0a38149028604f411a823b0c7605bc10782bb21b23e0c10283b109f22134413931b25023c6a0bcc06521a20efc01b933d24de05e486152858c76227a937c06508c249ba86dceab120a4a1486d9070a63f17ec5ac50db8102382c99c90daa4c7227c46350dba1ae436c029808100ca382c86880370812498c86f864122e2090c92e932125b204f4564869d21863e0c1d88acd021a09845d282250b0a3f9296cc3c508be111a931c3bf0102498c22984670b7a0fbc44a931f113d4a164828eab20e20204705933921b64b6403290d1006e4a14861844f269a3f94972888711264b8c86f864122e2090c0a4869d21b216ec23283eea5c7119c971534da1a2019423090db20564d3486f8641048649748c48acd0d394d361df806508c2020423385bd0c760fbc44a8889113e0f4c276931d890e14ca942d0d121b64b64032933f1fca077498e928521bd4d2e01680a4a69312f4242533f88be4cfa77ec6411df94d1e26e816aa68b167c230822503d24b7c33e862f0362110432286430eda0b5c367829509264d0e25e807509094b6603284610102382c20590c30fea127c29d85030a020f7c3b692d8a68300940d9533f8b56491a99ec461080e430c937c59d093e0f7a056d26f0529029e0568011014d4cee2c993229c1b00f40328e0b24fe242c8da902b21be051c0a48143027a08d411d8e0d0c7645b486c8f83159213e41d8886704ca213c1058225040a05bc7f24905920a3aac0408e0b20e24ce601e890b236a08ec56483b1266f036c0b5532988c216a42cb9328a66b1d6c36743db88be16542d383db11d214e43338446a5df143436749059c163aac97790c3083e24148389333a2e2090c92e81470286) (q (ReplayFast.packedGroup 6 0x41479a551582525452a92c6d929294ace02a92b2aa470e343d255218092270aa8fc3850d3d47f637391fcaa3b01541a191d0aa3746bc8c38207040610c400280ecaa3323644885517a306062a9efc6d327bd54563b58536aa270ae412847878e4e1e1aa88c2d30dee068c14b49d193a20e6a420c2c71082077aa87c2d70529543616b86ed23d921de19988771015542e222843b044a19e2a84d183030d541e222843b05a6066c11891ed0dee1bcc3395505a39e0c0415486bb23d9540e11a8262aa031be404f8940a9ff0cdc4ac54f78ed219e2959c385239d07fe02a94f683fb07f40ff92b2a9ef53dc09654fd8ee619e2a7dc21729f3115402d54f78132110c21d82d502520a54a0086f90a6153d631a8ae694c30b743eb8a60a9e7104c23954f18f2a052c2ac54ef8d2223c42a554ed8ee21b3aa75c06d015e03a2a74c03d0055539e26185d3057553960b78208a97713cc17494c5000a52eaa14c3c72851538e097920ca9c30b5414854df851601cca2354dd84865022a6dc21900b5536611f93dca9af40fc10990ca85c70b8c468522b801a48aaa6ac01b0b720ff2a69c46729614a3e233928f296123de346885111ed53462b385d4a99f083c81f52d1a5a20142a66c3ab1dcd532e2168007085e531417494c99052531e4278208a98b0ba408780eca98701dc09d80faa98304941d78364a91b18eca46460d8b52165c36746098e061cfc306860903ae15cc0d848f380c246d4097823511e54f9621b93e4a97f1d343198ae690d309ac1b988688b8706fc2e1478986f61e222e1c5650b8547fe02a850f05f247fa923c457248d52f6320846127f24904223428d851a1b3a433c635042a0ba42198867104e213c0768005284952ee8c391af01d6080ca5cc12f279152de22783d2a8f3106c24f9478a96b08fc11d93dd29672b240b454b1806e0fbaa57c5950b4e23a429854ad87a6148e45f8522a95701840b4803900762bbaa54c6bd0961529e2cf8674a94b04f448554a3886e11b2292c52500b55286209846ca93f052448548e1878e103c470549d91160f42a4dc7690ce952661d392fea92f13fc9dfc461277d235605a88d4a92b0b1438443ff80820ffaa49c71709d1465601f9194a9230e3c080548f82a20402a46c7830d15522e23383eca4a300b492881b6a913077c4d2870aa90f17ec3855485878e111aa41c03d07f547fe8ff80fea4df0034937548188ba0f9aa3fc02d015251f601281b4a8f71d8c3b691e5229d51e622e83dea8ef04ac05354758dae1c22a39c38f0f4951c6a388e731cf215f473d5471a8e216142c48edca8e33afc2bf8ebca8df4a84a36c03107cd31961908327062a33125b1cc6518be2d7c1838b6298bf3194185831118bd31be10f8c6ea897512c61d85e9186d51ae11293fca05f51ac833821f205d51ae10b821321d9516e2278e1893f301ac07689f900b531965b08c5d063a31927e7c21323d2408a1afc27304e20d7a387c7630e1d3f0610e82171f8131be10982191f9d318ea2d8c7718c60c1c637545ba8b631941898c5ea8b70c3418f8c5ca3d3085c8f446658172055a05dc09d28b502de05d80b70055197632e84270cc951a609384ad005e02aaa33c1290ed614d21afc129075e1dac1af546593ea016a8cdd19b0319518e41d9461901a016aa2fc58f11d15176060802aa8b71be414b5459843e08747ea5405a0f208647ee4931889e43fa391c723280a1d4446c89308ff7128447446b98ff61ae2a2bc54111a950fe205840921ed50f6a1f943ca8ab194c5b95453888210dc33953858db24e12a28c91311f1513e2f88bd8a89b21ac490544b8c0617b46a54c578bd618043028c56a89300fc1fe5447805a028aa22c0710145510e3098acca88311542278e20a87f50fca2086050bee313aa20d43f18b217fc6bd543f8c02181c2fd8c4ca87b50f4a1f8d430bfa3532a1fc5f90c063512a1ecc39187617d461a543b80220034064543989960fcc27554378ae60f92a14c03d11c1508608684f301d114968d485248a77222407245358a6a10dc29d473782a21cdc00e8060a7d303fc9f480faa01b1e0c2a650079052213c1034ff38c76115435382170d1e016c8dc88f69def0b7c0fa4ae788aa2b9c02d4dd39ffe11cc23884031ffe479480384531ba63bdca14845708b63fcc80680e5112246e4a10805aa86b0eac13052c9823a474a805c50b0282155a7fcd295011e0c4c2944fe78e9a14a27edc4f325913d661d7816a9ba739e47ed8fff1ba604647ac8127200e13cc22981251fce402c8b8890b241a403c7fc8235077e119c7e6863b04260ba45328851040d402e7f38f59285204bc0a4815b201650d4130847108b608c2a1ac4530486403c7e684690c76084ca19d29724e1374ea198dd302ce058c73c8fdb241a08ec1d191f0a867374c73c814328663f6c93b80d5076205aaa19c1471ba600ec56491f102d60ec47ed543187a622fc292542d8f062f32a14cdd3020650a47ed8e79285a3d640858fe7075605ac0b380d101aa50be93b803b159150b60818dd3114a04f48038061241a045c01d823f1fce47c41d58160a85704f403054299dee040c08281111eb23f9c7ed9429027a39e2a14c3ab02cd4b0e96180faa84f0a1c05154258c6a0822a11c03707d9285627c8a14a843085c7e6467d8daa1c1233ac6750872) (ReplayFast.packedGroup 6 0x4bb24cac9950d354e8e09f83a302cd37ae8f894269bab37ac1078dd4a6e313fc29953138b4a2a92980c26d04d2062a94cc50326e543d608d82f7027e03e2878c33b068a0582873c1410a16046c07d50e188b25282346c5bd0d19433e1c5824aa0f72224477486f922621ba81ac83910953e2e02693b69d6710748c54e0988d24a6255cd0e1157247948734ab9a1c241ec7598f2521ea11cc55c90cf1c123e2c404888b235a43c27c5d0e11e4a43d4a7d90349e4b116c2384e09820604340898f8b1e4a04f470452af812600aa8f9d16d04c9460625f84152579404e01e937e961751545b74b07807a4df2581c3c923e52bfe2938631274d1036206846e95f70efc27784650fd92b7e20493c095a315cc1ef4ab993860192556c02f26012a7e28593d695031674a3c4a7b8a0a04743fa4a5b89de14a252bc45f262528d622e93708e7303dc39c4a0fa7460f524f8c4bf09c5270e22b89a1882e11ba4c1c4ef26c5256620488ae929b18cc352865e86870d0c992427daa6a09f49c2493380e603e246ac3c700824aba440c5b508be16c243fc4c10aad0f761ee85af08c212c2430c7a513aa0e0c1b046978d2e111a3a7c7250ea117063718280859f1b6c16743978a8623521cac6f9013a4d820ffc09903fd07060e086850b810d0636a85fd05e70b3438342cf8cb21c9418b874e8163015405887a9072e2c1c179830523a2296c1a089f106120c3c18a8a81146a260c3ec83952a02500458189331572253448982cf28e90d061798305072e2c1c05887a906822a043ec8aff16060e5449989130d6a270ca83952514691ad616686030e190e5602a8397160e0bcc18291d114b602c41db895886830e5c58382f3060a01548e88a5b060e28d4185898328022534a83952085e70e5c58380b10f52014c1a08a81072a268458588610fa6296c5818aff10fe0b2c440887d122621ac384870d0d6a1b6430185e9146a270c57d8355039227c41798a0f071a2ab24d0c0b1072e2c1c1ca8759068201544d08a5b068a0c0c1c3816693430d04540836f01621ea402a805310fe1c9c43e8a310f0e1e1429e867f14ae283c53d89a10716544c0ab4a7b8a8a2b7a52bc72701621ea41a08a8106de21fc43e8a3114ae1e12523c67f0f090e561a08a8100aa0e5c58391d114b60da405887a900a60e54440887d122628c456f8a4716161c9c3c387850a7a15142a089a115a203140ab838b141e295e3438afe948f0e5c58380b10f52111421d87d30e522c0c57f82cb0e121c3436886d90dae180c51a8ab913860b4c14a9507094619dc8e649d189460a524acc0b1072e2c1c3ea8b0b15fe1ea41ba8727074a1e141268687141d21fe05887a906d20e621cac055072e2c1c8e88a5b01621ea41b4839505960b2458189d112990e5e05887a912b20e5c54083830fae2c0c57f86d310fe291c49389130e121c14a4a82cf059a17a451a894d13862bec13881c927b921fe222873d087625640588397150219cc4308a5b060a0c5c43f89f0948f2564058839715021f5c58186d3088a1cf421d867315fe2b7c4308a5b0e4a1ea43a8874f0a3e195c4c189f1069a21fe1db822e872f2b7c39e84430876003c00b8a47072e253426e84d709be0f9c55c853107f62a7c235851b21f6101c88f439795be25640588a4710c2296c1b4830d0e4a1ea4164839710fe23648c08ab909b2012c54f4a4792b2218452d8369061a4f7c5814a4392261c224e8c43b09be11ac032495986821cf43f080b09037477c490424d888a014c521824c868302c41db8a5685e303140ab40b181620a4c583834105e22c2a1a0ca5700a602c40ec834112aa283c4308a5b05262c1c222843b04b227c433d8aff0cae07ec747434181620a4c5838a810f8e2bfa178c7ad15fd02c64f5953f13e2014c05882231d6654fc4f880b104460154aa1819b13860bc452d951d29fe473c1808a7b160e2a0415483670d76268419282c7052a260c03f8099129a02bc4e842f1aa820ba452340b1aa8254fc4f8805500a602c418282f1150254ac51a834100aa5412178d53f13e202c4aa0805500a60bc41a0ca5b05d239aa058c0b115020eaca9742f186722562058c0b106d20dbca9b40b1aa7e27c40298341146a02c44c183531d6502c65238341146a5504a9f89f1088610ec0818399110221fc40d88d90162043408290e720263c92058c355067a2c1c52d82f1281a2ae437c93df16060b5c26e84cf052e2534568807f059202c2523c05500a639aa1a0c05500a60d04735485d89ba028a1a0c2bf072a220440d885d0682041414086d90dca2c0c55c84dd099e253456880b18162033a1a0c2bf072a21fc46c888110ba5504a9f80531306291c0eb8eb313e20d041ac8a5b160e0bc436f827f0e9e0a043a88455254e55168c193b6948f260c15f839510fe2364440885d07225504a9f89f100a6540c5238065044e0d041ac8a5b160e3b8c17886df08aa09fc140875102de4a9c8c79388aa8700840078a35036a54ac12c8a80aa7f54fcaa0c0531d2554fe1058445087619dc02982171dc554f610b8fd29dcb0434772552b860e54aaa9dc6d30c061c1aa9cc1bd03bd220e16586d3061a1c941cb88830e9d54de52d8861161554d636c827eaa670b44a98c6f323d954be5238064aa5b02d411c552b863e296ca8e8b06aa53085c73655279f42))) (q (ReplayFast.packedGroup 6 0x56663cb873a87a315cc1e848ed804a06da471c28928fd237647188dd11d9565e21b8554ab2b08d4ac1901aab2705bcac753aba756560aac8caa90cb9563e2c48a0eab1b401c073558b84e209d40da558989b614c2148c19b05a60d4c148558784e209d436086cb0b5e06d2ac2c0b90575560e31a8211257d56063199264aaff13cc0878866aafb0e14125557b804a06baa3bc28b28ed55e61238924a73305449cc8100aaef102c84f55758c6a4edc41e8662aae74c842ac5571880e4492ab7c407211906e60f181b8aadb01dc080556b850a019208fc073023e511aab4c50501f9433e48590cf2811559e11a9408aacb102c20391228ee31fec299877111d11fee29b87fb0a694d662829358a6333f1c829931920854d360d6934caac706c47788264a68300449a0556184e209d40db555f83ce0a240d8555d842608647e3555b889e0434aab9559a352016a0a9c03902a5555e279810d0a4d55567fd913b1b72413aaa9c28b024a55461d58364aa9f10dc2208678a60f00b498381b1282e06dc0f081e72a9209d4647530784e20a2498382b9007649daaa6c03d1216050c93b554b827a03f299ec2250b3e07a40d88271267923f609e8505023a474c07e80192a9223f2a7fc05b13ea0f4aa06c44f02160ba4a06805a9fd753fc7f582131fa1552611f814700cd488607292211fb5551e1d5953f876e2ae2a7fc219041e40ca99ed33d047608fca31cc8f26c70ec40f68264a67b46d4906825f0072051c8b6531d8486371ca0a86410d3e54fc13086c7076e1e8a976c2270ee619d2948c0e513ea4a9a715c55309c9373e29a80a70ee61db48f64dc38b0a05bc5074dbd844e52526dcc16f267905e623081789b63118433984410a61369e23394229b3b13e43f64d9b8816100c20394292245365e277863b26c5365601b942c9b27079c62e4d9189e613bc7d14ced84e209cc1b1465184ee09cc07f40c39b62030c6cd82271b3a368422d8ced0206045c08581111b4e364c6c8850500e64e8c3284ced9b62366c6d0845b018608946ca8d97044e3674105826b04da09a4227805b252220342b9884f10f20824199863119d936c66d891e51b7136c66e18db908c2030c105826f089e0ef46fa80651bbe08946e78db11b7a042c02d93cf101a00d4427927f29fe38d243bc87700b5370e06182271be936e67928df5263a030c10594631c560194137826d089e0ef408b805b101a201442791870fce4bb401a8db924fe50046e15463889e38aca31805b2a87045c0325463827a09bc13683bd100a1f9c01a8060a63b030c1139462a18705440304db184de09a422788a51b624c74088808f2186016aa9ac11d027a4e648e940c38186518e7928df4a5df143c977534b888214da980c487014d4a46227821928c64c02947d1a723dd383e06b934a8187030c7928da09bab12f43674dc782924832668c03b236933362de928e9993005401481ae98bb0a140d840c398ba097c13082d904ce48348da838101864a4262ec267047608fc62e8dd4998f1bdc8f64c5daa6a099ca9f8cc7236608fc11d8cd1079a31740f38267191d3176135826903ea390416982e105fa332c62e8ccd1992371c2f48e0e998f08fc11d8cd104ce54d46638dd584ca0ec46474cc7847e19d4442823b04ce5484135826903ea0b4c1708ccb18ba33346638dc70bea383a668d43528aa54d4133953f19a246cc11f823b04ae3754a90c1e7191d37561358269079a07d416982df1c82550c3b491dd2a8e3174a908dd4aa8f550c1a2816aaa870d94aa0c35d21e3046c1814e418d761b0c2da4cd1a8aa19d43b4875d047e08ec133953f2a6a3c941338e3519a2323e5648c8e99a30e4c3d082d305be334448590f103f25482668c26b04d2052409e8303199633446668cc70bea3902a9fc2430c8236bc93f869f04be098490680c3071e0b648be553b818a0aeaa9bc76927f554d6a9a825f241a07b40f28267159154d61339537047e08eca9a82650762323aa9ac2672a6954de11f823b0286099ca9b826507622b22a9bc26722d954d68b6803900c1486e12f826105b207d2723c4610ee604a490d4e419c821e0c723527388d249caa99c1290a6d54be20283d4aa5716f435487831b095486135826919a2332c3418cc8a8c3213ca30551d87620992a89c6ef0b690e9e1d38264a97f0a2c0d8548d843e52fa9a8c41b26a1218677a886091071f0c4414c6588d2523262fcc6518bd27e608289f8939b0b0c4e652dd87564b72327c4310c9d470623391c084fb0b1413e54c589e65312a65c7bf2a75521e00494caa8971b54a434fcf860a3f3a62bcc5728953f0610f8fc0a5d700fc97552df844a4b7a23bc3c108ed1abe13486ae881b115c20641c18bc207023c3c3750f0d170e2f385c2a74b00bc9d25395889a4e52a07c2c5281d437e28390dea6df00bc9b752a788a64a9a94fc141253d4a56084929491db179c4765265889a49941ea550186925402a82c34b2a6502ee16a80baa8071bcca0145938c8e164a4bfc6e912fd53fe135826d29fb18ec104549588c253f2a2ac3ab04c902b605681b0a80318eca004dc7842608646e3542d880a22baa06c80d0c76531aa00c26b04da084c10453df8a0a047429b531d823a141498e53d7841e240a9e0c55d285940362ae900ca5db043497653a78dee16ba976c26f04d6) (q (ReplayFast.packedGroup 6 0x1f8ca81937f0b921e4c01f916d0c59540e22783b7243e563c34991d71cae1c5c3f2876b00ca044402d880d15521cf42018ed32a0618cc73a85890cc5563e105821d04ca482e0f48e748d27487c1db844f0d2639d48d2888f1122213c8dc880300b6040c0b580cb0e1e4aa40eb95b32b1d1c3e11a95831d0d1a4ead18693243e368c1db870f089e164c0f488e91d0e49b413182650c6a08d411e822300ca546c732811d2986482c15d873d0e32581cade55a38d26487c1db8ed30c66540c73a85892b7a1cf457a5503876e07a413187170fc618b41c681d104a11a4e90f83b7089e3a1c31a86931cea16248d2816f111e283c42781d72a060812349d21f0d26568c76285c91d0e18d46d183b70e1e113c2c981e911d249b41318265046a08f411180652a36399408e94c324160aec39e87192bda56f2ad1c693243e0edc22791d715ea577c72b876b1d9a0194232811100b620144048893111652c48d283d50b7639d42b981e92b451a4e90f8ed30d261054762551b85d2042ca8d92708d2718cc90f83b7089e119c38b91d70fc61f9472b87810e7a1dacade80650ae616240888e7500b607a440682630c4e23d411a85bb0d2558ee0eb9502ac7310d423855fb889e22448dc805b110e0ef431995b10a3256f2afac531135b12844d655f38a6214dc243810329fd573637e86ff0d15048e28281230a6d56d638b862e823f0a2c08f559f88b24d4aacac44f07aa52dc2b9959e9f07016c2b98f82aa8710e434e54df820a4d9493852619e723e9491c913e8a8f0ba4a8d44fba14258cc27d90a1089e0ef42a38f0b01ae550c8098b072146427431992611fb2537c4028835110e016c8d29395009a040c4b154df93064d9484d88a51ee5498693094df00b5550e01e909f0afa550c7ec9577234a223c4279594aa87113c930957726bd151e27d90a1089e0ef42a39013160e428c84e86332a862034402880929be2aa44c1936511163f6484d8f73272a162408e84872b6a198aaa1c05b254e58e2a6fcb07213a404c8518469214218cc01e84f10b9a37dc402898326ca1fb484d8f7309da04f4ae4811d124a004407e83852be9151e84f95770afa113c2a383d489f74284b1984fa8b7f586c44344fba142113c27d8fd90b1216fc785956f234a223c448884f2372016c08194df214657ec31995bd0e7a1464b15909aa9bf040c06b8df72b2a505492e8019001a323caf080a321360a1caa145bfaade113c8d28547912246e4b1d805a89f742346fa8df92142113c1de956f2b9a428c31984670a8e3c2c930805b100a202444987ed111652c427683d5296e16fc99685871ee613cc27d526181ae040c930909b021a045c7b994df00c9498606b9477114a01940858f728a8f113c1de9291213658ec02d880511261fb4a1184b30a8e498484e4547ac363dcc29f8547027a047459f55cda1424234b1e909f2ade37dca0a925d191e4f7438e81eb2be63c2c016828905ca0ea4b1f801b2b9958fe92e9415191e0ea4144802d055a0184117815b035e00948c855f3a4ba37dca0a8c8f0e3a4f7422792912c76426c02d88051012224c44583d5296e15cc24384eb09ca12cca118465213a57cc6e3563d9bee113c202952f110e22448c388932372016c0818d952146505492e8c8f27ba0ab4b1d8f0b005a0a24af59191014e04bc09e806909463dcca10909aac774a44b1cc105213658dea9a8f72ac6b4a447855633842e406aacad595236954be227857d2a5d58c682893651ec555a608e95689fcf123c2778fe6ac5f0ebcb16c11b02c958ae2518534ac530df419d8884ac4f049c29a562581ae049c29a81652a0a029ab11c11d0a0a552ab10c71d05c9578606b84a32bc1587e089961d8e8a2b9ab0dc4651b39585eb0b9148abff400caff8f56ac3309c40544fff8b1215f47ff46b98d7209fab0bc405224d13de31c84f70fd958562fe8bd0ac2707442ed56118dde16dab07c92d0f0958360948534ac171ca43d393f3071a2492b04c2d10575581e2b9862eac0b1c742745603800a03a2704c4f91c11433e01e83fd281207448675601904a204c025808cabff18cc9b255fd824e4642afdc44d077a3f64851908d234a56c444355f9829238bc56455f78292019a934c46724c213fc25985591b4e1e0444d88f524d157d69ee813d2b920474012807702ca0aec0dc83a905a25732af9c2470292498427f84c109a615640dc95f18d32189a460c8c10cb956aead593feabdf136c0b555ed8ae6189aaf5c0610032028c1688160abd34644144947ca097365c82555e7905603b2af2d25d282a09c41688c8eabc713e444f88eeabab00f4aea55e1824e0292aefc7911fdd577606b95db824a0a2c05355d98e9a043c29355d78e661e82aeac4bf0292156c200869900cd574e9098994aba32bbc0b255cf8e3a0aeaae6c22f035d572e3ea91dcab9304f496455c7872a0a543798534ab8b0494ae1c3a902d557061bf83b8ab7f54c405355bd889a0f548de8662ab77121c9c155b98c66260aadbc88b270556d639e8534ab67000c02855b18c66119c3f655af8c66119c44f48b3891a122445955ad87061e92ad2c4972b4951de2519476ab5712cca1154bb821e52eaad4c4bb0d9d569e2e98400ab4b01d486f55a38e2e189a482c905296156860ba8570ab3f121ca3f559d8ec614c2acdc6330cc1) (ReplayFast.packedGroup 6 0x1cf4b3e4b318d56197c32e86350e8e3a02585c16d1a4a1c3c3498edf1d5e1d1c74686351c9e2cc458595bc96631c3c69286931dbe05b47578e8d1c9e29d412c8ecf1dbe3abc3a3864d23ca3b5c3bd811701ae2d6c0248b309c9f18d43a3844f0206049c08c805b15ce3b5c733880d05d2556c43c966096171c3c692869302da3abc3268ecf23ca3b5c3bd8117161505b66928e4f0e1e1a4c22783ab04460494145955106b61cf4173816d1d1a15f41ea888f155219743558e9282db00b431a95bd0ae606dc012816d0156082424395b710955a0631986a70cb5349610f82171a4a3a02b3fc1272c5559f622c85369a4b113c3878e4f042e3a342be83d5111e2aa4105802d0d2619341d58125051655441ad873d0e5e09cc6928e911d0e563ca4c826123ca07841208775057647c403890709a4b18cc352865a8c1f1aac32e860f1a4959ee03281111e7e1aac3a3865c9e871aac32e8d250f923592545ca8b1e8559e6032967582223ce291ac3ab1f81183e3e1860e9cfb16242be8dd29c9f1c3c32683cd0d26113ca3883d5111e2aa441d884f246a0eacb3d8e4f2cee39f476a8e5f252259fa73ec64d079a51c435596789cef39940828e569c9f48d4b3d844f0c9a0f34387947107aa223c55485b30d260874b3a8e791cfa393c08181290d5639dc3a296718c9e196a91ac44f0c9a0f34387947107aa22448dc888f15521a4cb38805b246a59f476a8ab9022e59fe8f28edaacfb113c1ea88912372016c3558ecf1d5e045c8f28ed6a46b1974b3e8ed51572479491a567d8e8e1d1403291e51d5959ee227864d079a1c3ca3883d5111e213c41d8aa90b661a4c1d581252cea59dcb3c86ab1cfa21dc74956799cf221dc74656778cbe197431a8e871d261d14744d1e51d1159d610e8e791cfa1aacb39c05717a159c610e821f1ce159be14382baacdb009400980aaab7f09c4139835a9e8f044408b8f46ab77035c09384a32b7e58aaa94d52920a14fae22783bd0d4e18cc3308ae711ce040c44595bb27d559ae0399190acd31a9cad95667a0b2546c7d5565f8d4e18ccad9537982164de2387d21f0e1d58ee2c491a5111e20ec4278877ab0658ec9db470f90ee597c43b8e750b124694447883b109e1c3a43bc8772ccb085c74355b38e8e0444573487790ee07a4349844f2b1e368c76a95a31cae019494881110e8e3b2c02d95bd15ce20242b986a711163b4c9c1926d090e3a1c9bc8e65023a1414b3285332b664f729bcc05b101a21e4a8d82e9046a4de41985665a4da047428285350a66058c0b595630872050412a93fb0d3d21de01680d703d21a4c227958f1daa01943a38e8710ee22448dc805b0216045cb31ce651d9601ccaf04877805a113c9c19595090e09e49518e6502160ba443b50d1882a4342acdc6a72b3559863e88330acbf087473a470f9cea590c38755818d4e5602387ce750c9a1c3c131825f075608c2b2ec11100b5596e3a3822300c952fe11194beacb31d1c0858ae6ab1f0eacac756518206016a9b4c89102064da2b03c63520ad54a6ac18ffca9cf1f943f0871b0f263a2e8ca83fb29ce0ff2742ce8b02d536668ca91be8d271a4ca9496068d273664b0382170d2618cc7484693889e0edc34996512cb215f41ea888f15521fc46cc9607041609940eb82171d0a3a42745c0b902cd3a16352860f0cb61c0c39e87e49b331a4cb28844f2cb215f41ea88872c0e087c10b820b076e3a1c6cc8e8108e64794a4c826504c23a240f08241057602f474580570826034c742816b15f604943278e50acb31a4cb039657842e3a32b2ac47328ce136ca6640bd828a11c40b48437017a155ab29c6a524cd581e34996072ca3100c239964d88163b3ab03c693076e113cb03857d07aa22448dc805b02065934ade86351d0e47940b58e892522035c728564d82060edc39e96512c9a14d40b584dd0fc9594639e810325220edc0b587e501ae137c2398e56ac9f088caa9564d876e3b2c239816b09be1f92b03c3b71d9e3a348f28ed72522396cb03918701ae05ac0b48103024a04640978eaf1cce0ba49565607889e201402d810314e954a610e95288a33223c443889115521fb48dc86630a32016aaf6c5c92c0e5124af6916cac971c5c90587e4ac931b2c2db5647a5de0402b22c88526421f82b1ec10d26d1519608b9464ab6710e42e5823d0d39563e1118264a91b045ca46520babbe1bbc3174693ab1e101c2018693243e0edc326844f1d96368c7628717241658f473a821d2b66239c44583d7253a121c72b80d709d558f61db87170fca1f8c39481e90c5e18b42b385a30b9a1b3c3be84bd0446524c12e838d27b9563e90f83b72b1e58f490f83b71cea16248d2888f1076213c38782632c87075cb20d3b71d0d58f690f83b72b1e58f40f48693243e0edc227926d04c609947658da31d0e08d411e82232522019472b81172a3600b48f8805b1cca2024951888b2b7558f690f83b72b1e58f2b1fc5a30de606c2b1ec1e90d26487c1db844f077a3b2c76992910c66395c1318265046a088c0328e87022e546c02d8e65100a2a7c4c18eccac0f172448a862d2892010438c82bb2bdb09043c986a0abbf18bc31685670b6d56ce38b87e50e7a482c33195a38c6a3a1a905c5730b12482c31755039da6534c7624693a43e0edc6d1958f0d26100c2038ec50e2e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d1494884f50aba13bcaad8523090e22b4121917124fe4974a0a8263027a050c0ad801911ce3bb2456cfa91e7a04640398e0e89ef12449c68d2703d203dc22788ad0446019480887470c6a56f42b9937909ee49fc999800d2b15239e6df9190915b07a407b844f2022563c12f8065046a090ca8d84f79c6e44ec02f8fa889eb03dc69381e9271a13d424893eb228513d622781491b8e4d64b2182550ae6059c9b483d489234e3469381e901ee1a9cac085732c861244948948d0a2e11a4a5f8064892303dc69381e9271a56042b996430af2161c35386330cfe1ea422783bd27561e0c2349489044601943a395b32b36239447391af118a13dc3f6888b2b9a13d49c18491115a2404a008ddea91307a491595490f4a32d29ecc2cd29114eae07b8d2703d24e34ac085732c861a9c3198e2f2bd256cc03283ab044658c46c994b4a71b03dc10b901101ee349c0f4820b26b2087c10b938d0e8a46f42b981b100ca4144145855d09de3bfc2478522a71b03dc10f8217209e01946f083ab2c62533406d94b4a6b34f2c6e3800d003600ec11f81af04e23f269ee8c8f07624f9a693c0f71a4e1d1480796491f921624ade8635202356dc82b4fc981ee349c8079649272a400a693c7a901ee19341e68fc926b240449c6941527b218c432386490f464ccc36085b727561624ade92650e8e1f1c3d680650756349a9d5d38d272a03da9c6cfc9202203dc2279003234a22448dc805b227638dc031805f1e7a04147d4501181ee08748089002a6b303dc0a48dc722e208d482b93ab20053f4610e82171fa13f2607b844f077a18cc7e4900f2b0216247fe92699ff63744031805f1de6537c7ab4fc98d4e4d6407b93cb0292371c01d8235047e3f24ac0858924d20ec46e88c8ea4d305a46e893dc9f93052410e82171f9249a47e2535981ee19341e6901312161054807938d028e050c71b916d2a9a0ec49ac4523889e148c9c15235841648d413245178e8a113c1de86330d4e566c57388e511ce1fb44458517270552fea5f8f36a37b113c1ea91bd2d0159362c495bcac931d1422783bd0c665604353959b0b122b9c4728103021a260c7fe92291ead590e9e581491b8e054c006801b007648ac11f958b036a0aec12a82d502d157a689a95e91e6d58c61d58b14abd32294a5f8fa32bbf596403255d3a7b210e423853d98486371ca0a93d90d3d56de6f09332ab230eac1d8815d1c194fae1218dc71c5e4cca9ecd3330d8e1e8a9cacdd126654e36ac085890d4e18cc07b844f077a527c48594091f8e3ff409e823508d249cc477938d09f23d5a8e0c3d521a758c444350118416090c91a8260a01f085c10e8fc69dbf16242be901093eb113c95389f525393a4e0a089b09ca3100c23945a3875629d207bc0f7080611cc2d14e4f880e434a6e2c5890afa403a598cdc50575258e2348b308d271d14acd45a381ee100c3498e5112c6393c71c840b080e452c89481e90b45393e07b8e4f2c99399e15482ab055a38c40819679005a57a2727c96303d2394472780f70806113c2038edf00ca1d1c8e08e930c6a198c47591b900b6399c088811726fe3b2c72b8019001a5782749cde12086168e2e4937f257a434431684bd0b461c749098e92a38303dc4b18e5103d215cc8688e669dbf47044b1c9632c9a03da4b1c6931daa0f3432680f71c9e394472f8e7512c6203441d8edf1ccd4d6638e80db0c5e577c37b82e49dbf100cb21937f0b924344316871d0e2616dc36586471d2726548ca496381ee258c733c4071d89258e2278e4f00b6394407b8403257a1724a24937f003200341e6864d1d263b7c0f681d7008239d472f869312c659dc6d18e87057618d4aba83a31cce474e3e287bf1a3d3b7e08184d7099e02940b583ab074601948b681111b653a4e9bf80410b925124868926d0c5a1c7438996490575397e20185730b1237442038ff70b924af486894490c4a12f48b687132ba5394676980f708163b3c07b84071cbe393c20186931daa3b1476f86a723820194749948d005a394476551c183d2563a76fc0f7080e18cc72f8e4f0d263b5476286a71dbe01947499659291a00b4b314edf8d263b5472f81e90c66393c07b8403089e0ef41d58223297e4d0491581b11cae47049be8ecd16621e0ca6f8ecb1cca04a428280ff10c20cfc6528c790f9232ea749c6331daa59a472b4e5f9c9e03dc3498e5e8123223440a80909d1356444064e6b8d4a1a9c8a54e5f889e39d42c489631cbe3b4a733c6630f8e197a72fc6331cbe197a4b1c589089e239c4758839111646e49ca805b009a040c0c680891cae035c4b14e5f8d4e3b52727c0f70816393a72dc6f726c1394606b84a32bc213ac00c861107f9393eb32921f2cad34968d3852896631d14319844f077a1574277898327b223941e79680961700641fd470f804a035ca2340f79662113c387857d07aa223c5548b0b01ee1a4c8f296770d56397c9488eda96631c3c585844f0afa0f544478aa90d263b5435596768e1f2c2c07b870f1cb64a4476b91e50e1e3b3a585c2170d263a4c2278b0b0afa0f544478aa9042e03dc3558e511d0e3a242278745022659c2585c2170e1e3a320b6c45927d503de6928693089e05b4585857d07aa223c4488aa92372016c0818b3115723a4c08581170c6a39ac76d95bd00e64d648e980f71daa) (q (ReplayFast.packedGroup 6 0x18cc7e68fc50d4a3332307c0f700c605b43078633043e085c10e820b089e0ef4a4f890b027a349c2be83d5110e372463984691b3a260c7b58f5f2caa3d92639d49f1bca31cc8164dc99f964d947aa4d2784164eb47e68de718e75264aa6460f842e148c3078b39889e15f41ea888711263654821460f842e414a291c633089e0ef4a4f890b027a414c2be91c082db03dc11f823b043e085c10e820b00c6551c132936303d2372464740638c1e394407b860f00c61ea40b6824324ba5054a048dc708e210e434e869f0bb21b0c3d14517a82a4974121820b042e087c13083ab07623764647416d81ee113c59c8d2702da145c2be86ab07aa49944478635155219743a38e0f0e8e08ec11f8ded2066323c1d58223050a3b9a28bc0f700c6113c1de8e450a2e458463991b52812483401d9131027a2b242328fb903ce13e4b1890ef0a4641a2639c0631c8a03dc307844f046a08ec11f9069191e0ab4639822323ca43bc8ac951b25223ee47a68d93823259aa639c0f700c6391411d823f118b323c0f3951c8a2f391427a416d9a4e2ce407b860f00c618cc35395810afa23148da94091b8e483400c803b007204f40a38c730446145c3a3948d2cb23e747d7846702d9145eac0857d0c66113c1de8e091c2257f428b4c7381ee2ce469388c5241a051c8da803b001a56042b9922b2ac25482462d5810afa15cc35380f70c1e018c3d4864d089e0ef411f8f210f4a231411191e50a2e1dec3a3948d1b161e0c8a948c5846a1a9c6398061027a364c3a39307118931ce3d4922b282e095c39f8c73196a1edc6594d93846a18cc09e814300ba4c1c7048d9307564c1c93b88c504e209cc39e835c9e4308fc11d93cb001a590c0f382532ac2323a28bd5810afa43a487184690a2d38268748f8729be3c82462c6a70c66566c57388e5118a49cc7a481051f65349e03182171a4e1a9c35590689a4f087c10b820b167203dc031844f1a4e3824834857d07aa223c443888d1552224c8d38f431c1f46d4906803b1bda40cc7078ac89e871ea411d823f209a37b48198c8f07560a14773865b0856508c2598f4320ca4f740b594cd020647bc8304f438292156caeb85569dcf1cf43a2836502524182704cd27043e085c59c80f70c1e113c1de86331c1215f41ea91bd111e221c39e874511ea224c77391b51b8e483401a813d115e3d849b290469dcf08d49398ee71b2a411a773d3cb006a22bc814904509fe04a4b3e4e09843e085c07b80631c1246d4906803b028e379c9d68c8f1c1f079cb184e09843e085c10580f700c608ec11f8de7275a323c1d58d93050a15cc8de873d0e8a0d94094905c9a4f087c10b820b167203dc3078063281200f411d8d271bda40ccaa68d932362104c1fe4d2781ee502411a890b027a527c10b860f00c6113c1de86331a4e15f41ea91bd111e1d1447a927321c2416a693d0631ece11a4af192729673183c0318b391a4e1a9c35591e51b8a45643a295bd0c6a41a2693cb3900c619341e685b3089e349c6e283d524ca223c31a8aa90cba1d1c834903307563d0a693ce7d2b012ce66938b390d4e3f42693c217043a113c693857d07aa221c7e888931b2a3f12693c21d00c6374a59cc217043a018c07b949f28123f447e58fcd046a18cc939907b2359183e307840300c603dcab2890b281200f41fe81470476090c78091b327ba349c59c857d1ffe383c8a44d278f5239ac35591489673012c59c460f80c603dc307824322e24974a0a94091b8e04f46938e090d5638c464783b11ccf079c1314e0980c6382430780f7048650246e39171027a349c733857d24ba46b4933888f0c6a2aa46f0865d2cb6096a733d171027a49747188fa520a6096c31a82232bbd349e1e6841f089e0ef47ff83d5110e224c69386ab224644fc7d28465296236742dd86310d39183e70480630c1e4524355960724cd183e0318e090c1e03dc1e686330d4e56042b9857d1c1e107c8918c8308ce088c28b8065226e56ccb2c8f39114a3e92707ce31293e5024aa69053227e08d40f3878308d2563c7338ff28c1f193422783cd0b663ffc1ea9581111e45248018aa90fe21aac0ee860f195209646264e09843e01941d58217043a082c07b826104ca08ec11f8fc71bc25482693c64d079a16cc73e8d4292c713e4291c10b10cd12463a3959a80c7487c07b844f0922100c031840712c6404c48594092906404471b813d028e050c11a823b2a76085c7d4916d27ba0ec438e85232a3655ac1724963a24e22b671293328a47404c48594092906404471b9003028e050c11a823b2a76560c0b7858922da4f741d8871d10960b9441c934e80c7124407b844f077a18cc29181e909ee349c70789631c12101c456911f1c4a537c0318f309c1311a43c186a70c66242ca04803d09e204f411a85bb1c123d8c6df8ff302064ce2707c4910a4607a407b84f71a4e1a9c3198e2f080e4484485954d027a0ec438e80db1f460b94b2c956a9a4f03dc10b821f1bc2019482883ab2c62258c11d823f209e4f7477348e78446364a291c6a70c66124407b844f077a403c27b852312c649a42c4865f11ca23149b29273046a502420388ad9c4a3e6c02f911e8a473ff42c484070cbe44844729409235e08d4a9444f7960e13d42038e2489eb371c11f93cb00763f22248c0f71a4e07a49c6849109ee) (ReplayFast.packedGroup 6 0x3dc0b6824328120f3420f9171027a505492e806304b60c74131826103ce088c0cf87371572473c2be922d19d50c761d88e39191d096e07b806302da096c103824328120f3420f927f001a006492e91710c9a113c2d98edf07aa32fc4478891155246e402d835f04c6345c0fa82df05a60b841b582bd166a33646a2839b0db2020c18e8a2e86bf040c1d595912cf6211a12dd25d0416087410b8fd31bde096a103c0f702da090c10395d308e611c4954861b087236ba103c0f702da145c1218207076e4aa40f495b72c764e52103c0f702da018c71c933282db018c07b844f02da0d7c23182071b8e46d4906803b027a051c28c864b07aa15f46e28e45108e399c647464b912246e402d81030c960edc239930f09be05aa325c1031c9a3ef46478105076229d47a94519a41a051c8da80390076371c3258e4d2662323a103c0f708c60d7c0b6864d079a08d411d823f0d1a1c6410391e50a32079c1298c8f0d821b2c71f85af25224c1c6db451988e210dc8f28473076e08fc11d8235089e563cb228ccd261e137c38d851902d1081e0b6835f08c608d407b823b047e1a3438c8063089e39348b4906b191e15f48d6863503ce223c44895bd109e46e4103805b2b1e0c6455c471981ee018c2278dc507aa223c448884f2372016c0818719076e11cc0b3816b0292137c9874719a02a560c835468da43e118e1af806301ee1a3443b940908c61c640eb81e103ce45448a48e37224e2b248d6803700ce224401c880300a2032c8ed471990ee0d7c031871890ef0d7c03180f708c6454443b81e71c6e372243bc8772b1e118a43bc16d06be1a3407b90570c6a08d422791491c6e01942be951b2b7a3ea43a6805f22751a361af80630d1a118c0f48719a5524542346c35f02da018c07b823f08c645441db8e090e3238dc07b835f00c637248a84519827a050c59885192a36385456445199bda2b22231c35f02da018c82b9151076e58ec801435f82da018c07b864d16720d7c6e384630d1a46d4906803b028e211c28c887703ce1cdc307822323ca323c36393f323f121de07b8063241a46d401d884704c5146607b806302da2ce4231835f0d1a48348da803b108e051c6e3940923ca098c0fa82e1261e2ce4319844f077a3b7c899915b07aa119c28c4847876e0ec439bce4915911a3623180f706be371ca04816d00c6383c90183b70d1a1cdc11182608e6f03dc6e393151672113c1de9053227e01944b18fa48d1b0f3420f8b390c66193422785b31cfa32fc1ea9265110e448c342889329a5118e90f84628c970edc23982630c464c3a231c0f706be371ca04920308c607a4b1892a901ee371c0318ab9262a113c1de91451f56258c82c446381ee0d7ca048dc7240605b423183b704c2098c0eb81e503da19341188dc70c96059c1ac8af48c97113c09e8ac90d1a564c6e84523822e042c7d044638c66018c07b844f077a401471c8589234a221c28c914526ca44f402f8faa86bf05b459c806301ee193411a823b047e31cc1af846323ca148c1db8471086e192cb228ccd261e1c6c693464b8446526464795bf1c7604949488db48a47113c724915b191e4a440f38f4f2b1e03541448ab928ca5652231c0f7167218cc22783bd23ca374c73e91a5108e221c82e84632bf64122231d49f121604f47b3936520c50d7e63980f7046a05b459c80630c9a113c1e683bd10ee383c1af841f08c601942918e311c221cdc02f864a967318cc2be86a524c9192e89f8de7226d148e59c905288c7088ca4c8c830d4a38c46e4435f80c605b46398e0f01ee21dc11a80530c9a0f341e3949f1216148c09e8e1104465264aa686cd0d8e1b2c1af864b08c614442234e118c66113c032951b2ca63e92707c6331cd649942be914a90ef18cc031844f1c1e0edc73e83d524ca223c352883b109e414c43b8dd29c1f18cc76f8e6b24c9349e64786c70f4e47e2666c14927ce4e649184c73a43e31cc0f480f7047e05b466683b72b1e382403287191a4e03dc032823f0476113c1de9535191e38b46f08de71c5d349e22782351a4e3722704c3b703d2113c9e58149001a059c27a81031f06562a666c1e901ee08d4031864d089e0f341de958f199a2ae439b9059228a379ca9a913c9bcf365c08b92708e6f014c39b953508c5349e6f0951b1b7d1c6638c930e999b2ae4227966698e7487c07b823502da31cc6668589234a211c4478de12086213cafd84f52aaa017c3464ccd81ee1934693823104aa08fc11d816d00c640146e884f51b920ab46668de5827a377608d81669a4f03dc11f823502da018c2278d27234a211c4488de120b246e41db826500b645b40818e849a4f03dc0318d27055a0acc8028dc9876e52d2693c0f7047e08ec6e89363057531ce07b823f047608d40b6864d293e242c09e81430d1a211c6398231199b18cc22783bd1ba23ff47ab82bb2bfe537c4438ef3270647c409282872601211e8d288471b7131ce07b93631ba25532346c633089e0ef47e390d3234905b6031820b042e05b4346860f20d51a3610f8217041603dc11d823f1fa237b466690328c1f0edc130416d80c6082c10f816d2a8e09820b6c633043e085c10e820b01ee113c11a823b047e05b43078c731a4e15f435283d5111e23d46e484670d1937268148ddd1999349e10593ad1bce3336a4c8c8e98e7))) (q (ReplayFast.packedGroup 6 0x16c736d18f1b7139ae3b5812298c31d7ca764b699f82318259dcb6b1676150c5b44e69aaba0192733c10102593976092828b06b5384624d8075014930e662b8d4d1a9217c461c40e781ce03ac002843104113336666810b022e3ec2666cf89021a439259cc0631672333472e92911c223b6272fcdc52681333666680631cbe3ac459c844f005a384476c811700b62034402880910f2461c44583d3090e035c9518e691d1e53141748069255a02a4097827902d20e441974e5f80c62ce47088ed92522168c72e4e1180c647947684dab824a29d2666cb39008a177c031844f079a39eca3881dd141e05bc7474c6198de40c41078fe89673018c6308ccd00c639746d583ab00ae082c7688b3923ca3b6459a8e6902363a149d18dc528a9373e24984849b9313fc4d84dc583ce078415d4da981ae51da675c3170a51333603185a318c12ce60318b3898c33ac41098e8e966b03944468815091e4884035812f25112c2e10c8064808b01146e4887b9e4a3b3a036cceb04260864736404795d6073c15d4045a43e36a40368ccd089e395c59a80450ae60f5444891b900b6044443d8064808b2cd42308e57089e0ef497680651d0e044402d880d100a202441d884f10f2224c44583d3090e36c439e8047044a39d413d816f0666061c17480451cca4f3c282811d00d23842023cdb10eda118474392ed00ca368c72b9197008e373c76995031cea0a646dc8685161521ee113887a961709ec630404788c219d43b686771e36105425e8b0b1b8900060c38001008e022a71dc7671b6133366d4806d041633346e7c1e90b3e558ca53487b875611843b992ed0252529c9fe859b2aa2544414b825d055621ea641c11121c931c679181171e8921ee154825090b71b9c3bc477f80e6046407f463d8efe03ea214c429085603b60768005041112360b7940c80db3724792806c8913089c33a876f1d5501b60368ece823f13fc42d406d9b923acc08f8dc91b9e113c76585a300ca045c02d880911160f4c22785a300ca045c02d88051126035c2438c711d8a01b476684651c9a56ac76a406d891a12246d280d70186113c29e8a9f1cca3914086806500b620344028809109e21e48c3888b07aa15cc64182251cea3a1c2bd816f2a365314174806d255a08241bb81390c7a21ec4184c8381ae39140328a9f1cca368c33a873d244e05a4132814b028a45b2638c0d7082a27c476692531daa39340328227075638ec6418c7104ca1f3430f8c849c9b113c724c1172ab238fa722c125075605aa71fc74923dd38ee113812527ca19d45b280a7021a0cfc9ab8e649b9f128c09380d723ae4bf41d88dce9c2303ec07f813f1c2138569768e1185fa221432286729c1f089ca4d4e09888214e26e4c0631b523b7208fcdc9023e084c7464def892e12126f6c2191ba5372608f8213243e3a1a6d4d21f18e5345e03981190145047e08f8d17243e3aba675ce71041e3a022d1c1250b45047e0928d17243e33ac1058da90756515413081c51b920a2caa9835b0eba0e1418191f1023d372673c820f1d1933ae68b921f19d537169f293f09b6f417c10790089b6b3da41078f5a9b3701a4a104d278eaa1b3a68bc065199a3b3c145820b03d206c42cf8c7299d7018c76e4cd98ee6118433d4ccd9cea32fe1078e8698e7018c7684b399cf6083c7474b359cae4a447654b318576211c1318a2f87061a7a423c23d108d258e13b961890ef09c413a81ae908f090415d4803aae64e6239bc38f0aa91c6607f807b0d9d1a360ee93b68c9700b4ac5801b007248122dfc4591039146611a869e8a2f02a427bc2712c11096e088806482db042c07bc2e9284a0014073406381ee096ca04816d0806018c239956480c7487c07b825b281205b4031864d089e0c741db871704c2098c3f2820b03ae07a439e84f71cbe56dcaba939489ef0edc3f187e50e5209846e393f308c7059c1ac8230863b101c894425b84b603dc11f8243047605b42018063063a11cc201864d1b365594485803d29060ff40a184bd1e02175c15d93dd0d7a1b0c1d881e70f4e118c38d933928721f7c17283570a5e1df2231c40b22950c760b6840308e6096c07b823f048608ec11a816d0806018c807831d076e366cab2890b007a0ff40a18f0105760d7e38d930e84b703dc11f824302da100c12d83b708e61c5c27b930e84b7487c12d81e901ee08d40b68063089e416410b958f1572599c203813d121644a212dc0f7046a05b4201846303ae07b412b825b08e6403c1af85191ba2145a28cc5892b0640d49db451783da37221afc40308e63784a5a425b80c6096c1af446382da100c32683cd246a0d7c1db964a86bf08d40b68063243e0c7682c90050b12560c42588391f15096e10e953c840f04f4080416d81ee19341e6816d048645c492e94152812371c0a1820704b6479423884390d3a1a7c2ec86c90d961af436184cb191e1e8c30792a903ce0b7c170823109ca5714258425b840e03dc0b69171027a090c6e39409282a49741e6841f04b60edc95482610a2e0c740f38223033e473c1af863500ca118c2be8d172b7a0c3467544639c62323a1afd41524ba3784647431d889e0ef40fa82e1063a18d4b1d8fff1eae3fdc7fe85bf07a90c7632683cd0b66107c227905326323ffc8289043110e350c6a28465112617a4a58425b840e) (q (ReplayFast.packedGroup 6 0x2fc464a8bf30a9232925f8cc9b17e215045fc4c9b8a86151464d537786120c8c18d8cce9b0f34ac6c393a31a594d5622e93769f9f3f3ca024d2b8f0234aa1ebc44f07ad4cbe2309394a34b00c48d2519b8062466a7c5c4511f153b7e1e28edea53b0efcb0d528589465892879c2232931220e1b48882a1db0efc9424ac18b2e4fd246ec07315811b9637288dc9b9f14346e744f1807a13c2872c225294d435616694caa197112c94e48f388d223ca83cc05526a90bbe13582ee87b70f141ed503188d253ba304c5df0c113fa601693a09d6311049c04e1380ca384c4e190ca9c270ef4032844f20f2487c876840b20623fa497288871c264354870947121c9384e227806520f2487c87683bd20623fa497288871126102c7098eb109ea41d401b846525c652c487985bb0486550c23850319c263ac427a907500ca40c48f294f321ca43542778465112e43cc93f824324ba45c4a0a80391592371499748978c76225c4ac4fb992b216f47dc889aa8ef101459c547188960ef459c803d24fe40c4a4f90f31b2e41d2a32c78b0d35517e28291c6a8b300bc06b84a7254551562a19074a87310dc2ab5429a4ba50546475337876a4cdaa12c3bf2b6150862099428a80b47a483c5401953e3e029fcc3b70fc143a62c790e8917f0f5445f8526a7eb05d49f8c5cf26294fb63249350a1d71054af65075a0ea0192863cae3001a499283ad0c720e923c601788f0a18f3c9487580631386431a9f5c3650e5e0c0a8d5c11323564a9a9ebd087210a1aac84553b9822e536a9d6d45928094eae1bf838b02d136369d18d871a5f4e8c6c64d2b9a5e361c9d18d2a9a5f1ecc3dd87ad1a5d36363e38d8ca7471f343db93a29a571ecc3d58d2aa7471f0c6c5539984ae0b64ae043d787ae016a926ca6d236d23c620b84a724991a2e478868a8243141409085328d2b1a540e8907aa72b1d9c29b538da3ae049c7f295052c552af610f811115794e0e12192a8a6f339043395377895a047a0a8d0c302a245649b6c03b2afa48329b5c8e1146b003451a536982a215629acc0d713e14d3e3b493fca663114caab456f839a15bc2ec4c5f8c064e1246ec2c3010e0a0a37fc6ff0aca23725c6cbe117ba1ed45e34b6396c6317c5c68b8106122e0a5c6c31b061e2e3268fd331269e347c3dd8d72a6af08641079016a69f1ee43e88d30a6631f343e587b31a454c66016828b036d4c563218570a60f133c26c83faa6030f1422e93f8a5fb46d41c58060a5db11843b393fc81831204060807c81db20ac42880eca5d30df439d52d1890e2a928c8c03103d2464295ac03d07f93f9609380d71fc94ab61398277027a046407c435b824a0d6a4a4c27104ee25221adc27304e20eac113835aa463089c91852558a1609cc13b9254a53308940f4859f036149c620a9270a4f31dccb0652718b9218b213ac27504e200b40da526980a609d413b83c729d1454e08e9152a4cf190423093f8a3370ac4153919b24ce08940fb526588be4992933c27504e216ac0da52658b3a10441f1525582820402000c003000148d61398277027a046c07c523184e609c43b9812906c5489e6e5820f1bad3f4e2ce8fd2a40b176435151c188be167433951bd862650928d2c225233709d413885ab036d464613a827126d945a623091ea9bb3083c10c8dd8a2c3090c320869ca2b3142c9cc4b9f973e0c4c5c651538a0a1942899c44f0426016ca068805000a461ca624de78426379a898c453089e43ea877c4611d561db433a50e98b3605e2871c2e9206d124622a821f092140b6208902ca1a700c451a507b8ada175a816c5a52059217e42f827e9b9f12f46e7506b88be4e92834c59b28bd07e60fc94d10b7206ca832c02f094e106c1f24e8d9d1a226a831c5ab20c3117c556505f88362b5282ec1e90b4a56d282dc5731c1d413624f8530a0934ba44ac409181220f4a6e7c07b1b9d411e16a95c6a08b084c02d5035806249e2819c4bb26ed0f5e1eb8808a05b00c422e83e2a05301ec86f501591d24fb2808c45f277140262d294789fff1d9c2308db1255619ca091c46102453fce7de92f5259d3f4e20d86289fa3127c3b393bf1b62140494c4fcd8e2e18927e5c7670ce93f263428db892b300dc4ac4fc580d64f3a7e1c01121bd3f0678182e70201122622f859d1f7a12542444fbd88be106c2ce83de9f7323d46324fb3913223242a54f9d841a3e727d7c4b31b4d3e761748f0295bf00dc2338ade8d2711443494d95a35a4ba46ca4f8b8e8a5a027c4c5bd0d4a10240ee857f27ea534a7c3c409006e077496888ae9f07114495a4f6b859a077a7b3c6f305313d8678d8cd89ce3083c7384f5f907a197a7adc20f20ad3abe27c92392636109c7574f558216536a7a9c453226d3d3627c936b26353d2613d8cde9e8718ec0b793d691ef18ec47b8db89e47087410b8fc29e43276c0c189f29cf315fc73c4f0382de53f277cc4f9020e0ba40b7863b041a532494943a7844e0e9a777c11104f6545c02d40f7842a03da773d147080a449276fc3cb086a10fc33c95130ced0f5e44583d69d5f495495f452b8a5616148cd4c83820a3e12638cc710226320a725ce4b05753a3e09e962c8ffb1afc3fe4a4d949a042c08b8eee9d1b23d43454e81820203ec08d82fc82471dcc0914e7b9e06083c77c4e79843a18cc3528abc9ce3) (ReplayFast.packedGroup 6 0x307c2f68cb29a9736046a585ed00ae2f6a6c0c05716b135ee42391b298b330e462b8d830be63162598cca702be2cc412f4d0997562d642f98bda995301345ac4b31994e0fcc6a185df05aa09c40ca81a9044a02c45828bd3287a42646bd8ca923aa026c1fa85d90bb6191c5984ca987e615246848ef11b020c6470986ab2a7d329e1f98d4304b2068c6538cab02be015c5e94ca79a86068c12c83f305aa09c41d1815f22fa32a42f48ca700ae2f3a654d67319510fce6a183f303c20e8c98450af81ae0a526a5c05717b92fc634f84412692484a454c8a9296a352c2fa8d48931715cc8b990ae87e7262c2b98549074605740af83f3086a10dc07e8f4b17e13eb60888a4c9e97350c16a8195034e426427b81d323aa35140154bf19a8605741d1857305aa09c491580612132097c0e8884704a10cb61968b4b16b60c5c5a4432d8ab63eb45f8832d062a30b26bccb4d0bfa2eaa6a2c2950d7e01f21f9cd430ae642641d184f703a2097c11281a702ba405ca1e8403072a51b40af83b71316177c16a847101ae351414a8ef1208e1afc35d86bd0f42175446a83f300fa402c0328d790a82532c889916322aa3a547a554cb971a1aa48a14d79967235de08b81111e51262e2b98d430bbe0e5416a843b088607fc4c5946d287a426406b82951de21aec29c83a3076e11c427b8d450f4225747a38ab89a8b174c20f4d4381ae53824c5c98b0bfa25826a0cd411a8635dc3008d789a8717bc2f58d7a9a8335146a085e91a8552d62fb85fb1b05529e5ed85e716b150865c98b990f6a2e72957cbd5172a0c5c5b651d5839a47528b9c5fd0bea272a857c9cf163617e45825099a13245cc6bd90af1af1476e290851f156d47560e9809aa0e72ce475e4fd58e9a01924d2cf6b0da6269261bc5e70bfe352261acc37186a17b43028d40986b30dc61a85eb189530de2f085f90bee30da4d2c9a50e092cf610f874d16e5152606b8fd48a83150459e8bbb0a922f3259ec5450a862f022a0cb3f167a15045a3506f8076018280bc03b0476019a7eac2d506fa0a5435d82fc9edb00ec0334f0588da3a6a74ac74d022a123c5dc4df196d62dcc28d8b668a2f13541fe84ca83874d34663409b81364aba0bdc1c70385054e03294a700ca05ec839844b02a641d490f907708e253cc22d94b520de384c4438afb0c6a405a0bdd1e500c9054e0328e951faa4f2c6e381cf02a60524782906d02f6113ca658a9f1eda37c4279810d01ae145c8ed848715720f4c44691a70a521d147928e129e0b05ec478806482f73c1403294a723aa05ec74a51d5891e3f568f2907282f74f2c00d800d1b8e073c0a98149284241bc227803729960ef46f894b7111a224440a91b910063db48ea806b020a032c3f9808f00b605a48ed827902f6082c9cc81af1fa9200e0a4850b1005532e203906f2843508474a54c9a84a2392a62c649088d52fe3a291ee941f16140ee8a0ea96b115c22d906d235a384a08fc4a3023d529e4e1906c8d031a04a585499889e0f52a44d3dd2c094e060cd93808387070c015456b8ad600aaa38c6d50bea1c1aa28c7310f3d23e62c488f8a89b0ef42258d96a80b09ec0c6426f822e4d7a136c26d04de1fca8cec05323394fd622b846e966b042459a53ed8ece14d2693c795071615622c7c58f1e361d842cd86748b1f19dc33c859b0b1e349a9d0c45109e62b7a932d03d05d23e5285fc6c90d86144285bc6bb0d8616da857c5ed189d426684c90af189a178c62a50af8bfa17c46bb50a5a7421c1a84cc6030bd217d4625508b8bc23f8283cc61913753f8634189349eff24d433f91749e2b1a1c49ac7850d6223ec49a4ea78bfe060c6e94e03a39e0bf4039850f20f127ae07688ea88ef429423b91e5215d11de70190b708ee4264a108ea688ef3a9c7bf8e03216e42fc84589eb08ee3c54203814901ae4f2c6e381630a2e05a4006801b024a121c04f9399157252dc44891b900b6536c10581af1fc13dfe70190b708ee3c540868a9f1efd42fe852847711e23c5285dc64125b127ae70190b708ee3c544f5844f08aa114c84590bf215e4294256928309fe567c33394109c07429470194f32131409601792649c0b03b45324e03a14a11dc78a88f12116113c701841d217611c48f2845b215e42fc8d6888715f6381481253a38e7e13aa702c6351c09145e0b48061241a006400681cf00724eac28b539787020ee223bc4772116429422b939708d93a4e2858e92a72f429423b841721154c069099300a3ab01ac08291d5296d11de23b90af23ca429223bce03214a4e5c23b90b6a72f100c0728113214a4a44443844b0826426457d864f1c0b3c9485f4e0388e6429223bc47708e123e610e83d68d7312849a94587886e0f149cb93508af310e49f64477886e115c22d908b08ee3dfc0a093a32522101c4d8909888ef115c845845b217e381470188f900d613cc2478113086e114c95383d713f2280440288091016161c2c48579025e204c8d38557011a023c29484b306260b0c3a084770d71091e1238066a74742fc47cc2172049237e46f88f8a74351443585395a89a28ea9c0c2d32a61274616b89d0a61309c416982ba999f0e34984439d8fa63bd21ccc39d05360e62662c7bb1ae9326e64d830f06520c9c5cd4c9b99362e041968cce99370c5c18a8b8897f30ca418b8cc497e3)))) (q (q (ReplayFast.packedGroup 6 0x17c42fe8bce93bb1bdc4ee8cc697a332bc0af8787174e177c27b838116ee02c416a80d7052a1af42ec892529423a6a5cac5df23852d062eb8bf10bb127762ef83f304e2068c5d38acd0ace2fc42eb481b8d0e50623c3c96102be32bc27b838107e615241ca82d513ba4e3c5ba881b172a2d045eb8bb317a62f0c2a28d630f0d206e5ba815f195e13dc1c083f30a920e546bb8d6528422f445f2881b17912ec65d887c1176d35de36a86e1176d359605884f7074a11da5e8cbe717a22f2c3c38be2972f117c9524b7585aa2d7637690ae93bb24b40af8caf09ee0e045bb83f3016215245ba8153072a307c3708b5d0a6a27745cb851b1eea35945b082e920393596109901c972f2e6c5f38bd116e61e1c0fd8be3203e135c2ad47878f6a1e1a18bcbdf062e2e5a5bac0b102a6057c657854905aa315c9574b5d96ea2dfc18b8b5c9ac71b5c36e8be29ab30b34a3a4d418c060bca5f2c7c10f5e2f925e8cbcb168a15145f349dd972627745e54ba596a62e943028bd09a1317fc6ab4b31966234222ffcd410bfe4c7a6a0cbd30c0e2d4a496c4f707021524496843702be03f2496c15f1a811e1e382892d0f0d355e6bc8ba49a972f245e185fd16a135065bb854909ee0e0407c801900ce02c42388e9a915322a46a04d458876110c2994d079a0e147428f8d5a9a0f355c2908d66995f02c406b8cae821f043c661c1531e1a041c7ba410f80ca04540878eec995f040c8238c70994f39640888eac98e32ef461fc15302223c325dec11702a52e6661f8521188d2dee21b855896ef0dfc27b4b4b80c209225a4c2132a35024e16a80931a89277618b8b6a90371eac5e647538082569a0ffc7c117bd02c606b815f13ba07fc0588549072a0b5413894e1052a3bc482381770da21bb437b83a302ba0edc26a93dd1b8a06ec80b8b7716f62d245f18b43177a2dc45e98bc9173219643928397062e146c40d875296934f645a58b5b16922d4418b87c115712dee5d88bb7169e2ee43e089a496ef05dc12a822516f62edc5bb8c55169d2dee5bd8bdd17c62f4c5e486530a363b625bdcc7118aa2dec5bf87bf134931c65ab8b5316b62d4432987bf0a36457a4eec54905aa09c408189dd194e32bca70829502ba1bdc1d18dc518e132be65381030a9205744994ca781ae320e0819047149931c649980f92682538262cc435087a14ca62bc6f7215d277608189dd01ae411a4eec549016207fc201825502ba277459ec0d7149b3eb452681131905277608183952ad203f4499843729c248340d4946d008a35dc628496181ae3bc20ffcb3d03fe10ec058854905aa315c4ba846f12c2541c62c496180ca111421d896713ba54c40268961034607a433b902e98b301344b04c57967a07fc21d839508de110c21d853300ca015406b8fac98ab06f49ec4bad96b601345d64c5397462eac3e08bac98a343140898f16987310e47044c1f96ce2e4418b8bb8967b2cf46a14bdba2da18ba59ecc570de61bb437b828f04e215240af8c3918b20e5455286bb0d7e02c423983a302ba0edc6e28bdb268201f4112941d0f462cf46388063220e044c7964b3d971a3ce455c8ca716792f6e13883950a9202c462b86f30dda1bdc1478c59187205741d184f71b8a0edc0af8aa50d7603e46298c5118aa095433a8bdb171a32bc60f4bdb97b6018c6384c5582e611cc12f81a70056315489b897923b62aba628c4730f4208f412f81a7044a3142629c27118ae1bdc3768395016205741d184f71b8a11cc00681cf245608946294caf9e9e2ae4653d1671d2a456a62cc15f208d315e16a90ae98a309c41f98dc5202e3154628825e98a730e462984f718ab078446a825f184606a41f24c5384e2371427b825f202e31460d48aa520e530e60f4862f0c5a06a4658825e967b2cf488c81a90c5d2cf63bd8b3d1872311662092451c2531063a48747221130e65ef8be30f662f9a59ec77b1572443459e911c971b2e3461c87c50f5a2f3261ccbe30f962f2a5d0c213043e40fa391cba1175a146c5d143f787ee1c8a604c2e9181130a611d8cd09847559487f4c1fa19240f49328c0984262d825edcf95220e043c86440b18bbe02c41db873e971f2eb45c7831716c92f6662c8c3918ae17bc3038c54974f2e9c5ec8b550bd22d5a5ecc603289d2e9e5ac8bdd0bda2f6a534c55b0a8241d24fec5f116a127764ee89fd14d20c544c74b31966217bc3038b5496632d342f88ba68e47121439d86ce87eb0fec56643f3870613da058c15d02be0fcc6538b311a862f6412f81a9183e0b5484c8195016250f41fa81d31986026c14a86bb0da20ad47a58ef10a920e54a0e80fd195e135428285d3076e1e8460486031852308c6208c4518a2314c1b887cb0a3a0c643438722981335646b18c091aca35f42a1851d0f824552661c9c50c062c02657cbd91a86329c12f83f3035250f484c83f5202e2cc460f81bb0bbe15241ca86bd051e175433f83b709aa411c6578c4d188231143e5851d1db532be37d82cd0c06330c6838d6318120dc4135952c983f2f443018b5287eb0e8c27b404387ea48340214bd99662329c12a8cb121321bdc5438c1f0c0617c4657805717b1307e60f85e916aa015c60d4c1f96ae015c60e4b31994e2cc465890990dee2a1c60f4cb186fe074427b4c1f9662095465385df05aa09c46bd8d4b1962) (q (ReplayFast.packedGroup 6 0xfac2e1424f853e0a6c6058c0f17fe2ff4602944b0bf60dc44878bfb11b632c41278c0c826f04dc02b8bf6826f09c42908cf31a22340468580b50a8604dc4188913116a512ca0382cd07d630b48be8d0c8a430c5c02b8c98862f02d42a18316896f150c06f8373016a0c5e09b8831105e22d443684b70d6e0bd20d0c319008605742ff4093a87e308a048c04306920d1c1a5809307ee24ac19b8091195a32346368cab193a2db43e086dd062e158c46989288123010c1a483470696024c1fb892b01220cdc18282d504e2068463f8b6518ce31ec6438c850e4a1b843e08751124e2484489886b0e0a356417a85e318262fbc640838122f906860218349068e0d2c04983f712560cdc0d085f7079e0eac18c85212101159e2b3867c8bef0fdc6458c9318d232443e086db0cfa244c5b38927062d148604883e507be003422b839f9d360b3e0ae8060834317dc2fd8cb2812724ac04881c700860d2419b834b05aa09c4290809300ae1c8c0d083e5059e0f3c4c7839f12f234242f2917d296925e602b809312f2196432a8bde931f015c16783cf07ca259a4bcd087222a0e7c5ed42cf97722e445db8bb10bf60b3ca8c867c92cf421c10b90188343010c1a4834b0a4202440e383ab00ae3efc39181a10f0f013423e45218632071c3c3852092c33d140828fb0925b407c10b90b29257010c49583af0e7d24ae06b8043068e0244376831906920d2c16a8271052e0eac0ae83a1037213dc0e583f708fa015c02687228123137c02183ab012121ce0c08dd28f0f0eac02140918632071c021834706920d2c065815d075e035c048909b08ee0fdc04990a10e8a19546b68bdf0a3a35722a4c4fb1d3502461d7847708060d1c1a4834b04f2107420b85490bfe024c3c38f13210e123c225805701211e1e1d7847706920d2c3a28787210a3c44247805717711e1e1d0857d09ee41bc74b45ff874215b60e584f68a930fdc85590a9210215f46568cab0f823272290d0ab0a2f085c80e40939a0e024a1fbcdf10a2e0fdc65145178a42147c645447d8a2e11f428f851b169d145e6218c470a3a2d6a23ecb9916a10fde28e8c9287cf110c21e802a8633010c1a4833706960b5413885350176027424984db02ba0e84ab4807d063206440d0917d09ee0fdc28b85710ff50c661a3922b075601849008e9a839f030403e847d09c1071e021834b068e19d2058c7c108ed026e22f83e681272f545d9851b1785010e058804302be026c4b080d72a2253840cd81a1039e071c049831907ee145c33d8fce8a2f10ec21a817a87ef111421f817a8633259c4b5817a838f152416a804302ba057c04d80d729c20a5437686bf03c60e540e481c704e203f4a0e92590a2e1384200923d083d073e1ca853518e1026e4b082d516ba0b540588043056a057c1ca853501360ee43d48549039e0c641fb8d031a2230b428e856c87ef026c29080b102be05742a483f701ba035c661456d8ace356218cc0b101360c642b642f586e60bd22b6c26b05aa02c402182b507721ea40ae81bb0ada35c46238c0706e6035c16686fb05aa0a5437b8d670682243c4a280b51ac2013426a8d3c8adb026c0e780d70a9205740af83950a6a320c28e80f90032018465343f79eea24cc61f41cf81360b540588043056a0ee43d481bb0a920e540e78d5f19fe310c1668153062a324c9c78d5b0bfa0d0448b884311f635740ef86b302ee193411941cf8162057c1ca8535013615240e78cf706330c640a941cf81360b540588043056a0ee43d4815f02ba15241ca851f039e300c67e837301be0c643928a3b1f0a21cc499892b052a1b4418b41cf8136147c16a80b100860ad41dc87a902ba15241ca86d3039e0b341fb85fd0be215b418b8a43124d15b61ca82d514aa294c67c8cfb0dee475414a43f78a3e15b218bc3190e9d073e5f68c2506e6037c18c8725272a1d3a04dc2d50162010c15a83b90f52057c2a48395062e2dd404d873d039e2edc5a786d305e6245c47d8bb502a61acc60f8653271e2eca0e7c2d50162010c15a815f072a026c39e853516ea0c5c1dc87a902ba358c0e783f68adb42a490f909a8acf2464469856287ef06ec5e48bc716a2350448b88431ed605dc6a141cf8a36072e8378e9c81372dd418b80b10086057c1fb896103760e544c88b7f1772263c5f18b5b039e072c6b1809b29c205dc9ec43f782ba08d47b6832d9d42487c74d431785aa2d7418b80b10086057c0ae8395179e32c47b689611a9614d45f88bd716a617d45ab431785aa315a0e1d2230ac1010e0588549072a0b5413883f316ee13dc1c08caf125a024c0af87870bbe010c376950d0e7e135c3ec84df14d214d40fb81c3271e159c1968605062e2dba0e1c5df03ee070c5a0856d02ea02b4117867308b6483474d41c3974a30d461b8b5680871e1c2ef892d02be024c6578b7707e602c416a8b9517a210ec21a84390086070c5e7869f05aa175c2dc86bd01360a52021c2d5072a15241f984f7195e24b4049815f0f0e25840588b9517a210ec21a843708720fdc1c08b770bfe2f3c0218d568bff0b541ca8caf125a024c0af878716ee27722b3cb8f02a50fde2ef8271080617fc59886f703862b342b383f692eb25d44bc802a97af17f45ea8bd717652fc65db8be317af146c74e4bcf979e529c5e94bcf979e2d4c2f18b54979f) (ReplayFast.packedGroup 6 0x1b2c15885d91c4a107c6d1840b1bc20ef48b08e3712b2119c2de8895112e352444480b10d5252dc1ea8e2d1c72121c2b98e3a8567158c17a86cb05620abc15382b3243e53cc23985d90806113c7928e43167238a48f28471247a38f421c840d1b8213cc6d78e4b08ce0ef444b8de88b87100c02245b18c821a6a2b6c6a91f71158e03182f48a9f113c139c20f1b85070e4e182f50386368c1398e30854b08d41218db91c6d09ce8c88dd104e209dc1398dbf0ac638b4a348db3150204147198455054a016c4068805109e378431a854f2b05158e6f082731b7e0434229820f00b62034402884f0a4201941d585631c6e090c9d8940904c238bc7128227253a18d471945639b7218ec2a7c2352812371c712929d1c5d14868c394ba84e709cca529159255a04f48a992351c4a38bc6d991711c5a37641df92a71c6e114c4028d971bc113de39e91d8862f106c92941c38386270c6d141c38bbe0bd436586c70d820ac415782a7062e070c121927f2762502400685d922c21a7435084390f460edc9c1826103ea067c11183e328da1df41fbc4d90fc9070e18b85df05ea070c1fb8de11c4a38dc716895908a602c425bd0ed11290fde20b83f6881b09cc13b8206816302c42778e2e87ef177c0e18f0107ee115c22f840c87ef177c0e18f0108de0fdc8d2840d9c66389471b84090b7a1a946a443f78bbe3c0436082b1054e07d45ec871f076e0fdc9e593e7001a13741f043f78bbe0a9c3608f0117b21c7c1db8263046a099423781c30d961b1c15787a724064fe41fb85b104620f7c1ac934687ef082c2ef8f010cda30d47128dd11c6e37842de88f6862f0bd436585df05620c5c2ec915304e209dca34845d134236cc6df8e25020a01ac1fb8e37276245c48b08de11c5e04bc71984f908aa085c50043f7806e0efc2ef8959112a201c3f48de129f605bc719919b1ba10c5e01e840f24fe3c0495a42f59bee0bd47928dfe85eb0bd48f28dfa85eb0c5c6e583f7005a36b44e18df305ea102c90f8dfc85eb0bd494843f793860c5c6e5864d243e0f9e15882a703ee561a18bcdf707ce462c18b43f39a5636346994317862e05dc11643e787ce10746fe43e782ee1b2c36085df07ce16d46fb84170bbe1b043658df7110211aa1f3c3e70b0a37cc4e18df687cf375c1f38dff1bee116c0ee82b102ee0a9c0f78c4d0bbe0c5c105868d106a46bc11583f30ce618c4320907b257e38043428c4a87e7313436082a70ed20d3c38f8477185e1f3462743e782ee0c5c326822c862f05dc9138df7054e0ac418b81f11bfa1b2c0ee83e707e6306c20685d887e730742f5841718250f9e153817705620c5c0f88dfd0d961b042da8df30b0a306218bd21f1bed0bd610b8dd6854b08746e841cf842e376a0e5c1491e81070e780840f256904de2058b3881bf092c6e340b589a20f82058c27304ee13b4279948f1b7d0276571800d08224af421c864907c20f8c23c88208123153c920404381ae02c426884d500860e8427b80912a220ebc0ae83ab013a04dc1a4834b05ea072c3c381ce8163037c04880d72a220b549048043075e0e840ae83ab013a04dc1a38349066e0d2c18282f5016a2d445ac80b116b502d60bb951103860f9c23b8317176215b436e87450a362eec5e48b930e0202d416687ab04d60dcc5e683f303760a949ec88530a4208846588562862f2f2c5f18b9b17722efc3da86fb059a02d41cb8be7116e0fcc0dd886885eb0e841d5834706920d2c02b81c387ee15b206fc09101ae544402183af02ba0eac09b834706920cdc1a5830509b6070c2e180df00ae305c60a84b717d1037e23b85fb059a015c2ff860705ea2fdc06f831685eb1c943e086d317e61c2c43782f48bff2fbc63f84b718f917ee02b8ca1192e12dc5fa43179946326418b8bf68b8711dc2e1804d184e30ac3e08c2c8b8733a467887c119e5070e0e183e7968a2d0c0588b3e8387070c0e7cc5308ed070e5d68ca9039e070c0588bba839f02c42e141c38da601345a887c10a86070c382409d826e024437b804306920cdc1a58535017602740cc81ad09b60eac0ae83a12ad2073c2ff83e706e217ea18bc373062d17fe90084f700763a6a2fdc53708764d322fbc5f716b22eac3028bdc8bef17dc5a6860116ad17de30386031751170e5e48b510c0e2e8a1b8c3c9078a10d429b84b083ff0dc40ff8be30f8a2f720ffc7cb03fd158e5b58b9303f62de2290cbc513fa2f221f5c73b16050dee1e284350cf216da18cc8fb0d650a7e34e87a0849f0e0c3d1413781ae04da0e3cf5b200504de04882d52412137c02183af0e7e167c2d2813683431ccc8cc413788e60eac74d813389f641fa048c09109ba010c1d580910176027418c81c700860d1c1a4833706960c1416a81a109b613440ae83a1075e04cc09b824f08ee0a7c1b8cbcb17921efc5e3429f98a6013414f8235125a371c74d943908d90a7e14f87c117ca2d645be81c507e50a7e5f18b5b16fe1ed40e283f317cd093e1a483470df214f42a088610f460fcc92e86c51d36491c258413796762dac5b68b7316ca2dc43e085fb038619f2099c1370a3e015c5f98c6b192a037c1b98725016a0bd44388833026504de09b8057194504de127810d026d093e14d824f06e60dec1bb8cf31a2234046858d13197a512c1f98cb1121e071468688db185a))) (q (ReplayFast.packedGroup 6 0x9f6394802d002205dc13e839d1dea4fcc3d3928b0f521da43b387d52c8e159c0968a4d17b2236213ec02d002a003c0bb918b10a61ea43b487670f261f543e98885088e14340968a4d17562d8c5c285f704f923665d58b6304fa2e12429c729001a1c34127838f071a091c12e8e9a8fbf0ad42ec89948efb0e3415a8015001e100c38282f50e9e176434e474f801e00341fd847f23d51c369fd8015001e06860d084468e031cb4380470991ee117c1f1456b879615aa35ac5b5044a16ba2b3c2b50f26175a28fc47308e2134cacb439585be2cfa1bcc7290dce1f4c3bb435386f23c521a2c52f25a50cf61629470864b1cbc3be43218a164da216ad49d11410a4612b872482f7374c11291468143498c2a640979aa6346c1658b7919b6025c48b884301420b540bd8c8906420c149c78d47067a3554192830d175e33d404c8a870522214c35d8c3d02ee17f4a9c935d19810cf616a8305271e351c165940316ee54c45d78c3d02ee0c2c2fe88de864305ec6448b7919b6028416a8d531a3634fc3e7832128062ddc1aa8baf187a0e549c78d3b1a8e14742fe8566864305ec6448d5316f2336c04b891111b2346c69f87cf1aaa1f7c3698ab9067a0d4c67a8baf0a3e1d3a0bdc0a11aa62de466d809712362a5c68d8d3f0f9e0e6419183211aaa500c5d740a196de34fc68d8b371aa62de466d809712362a5c48c87f90f9e0b4c050819b19120e64165830506460d146aa8c010de602bc49e829481432de466d82d31a7e346c6a9809712362a5c3e78399060a47b437c84ea812f346c69f87cf05962acc55894751a761c2438686d50bbe351c35a8c3d2a220b4c0d18097014205ec0fa46b58d6a35425bccd531a7e346c3e795251aa6346c69f8b790f9e246c54b839896f31f3c165831b063e0c1c6448d5519ea0d0c660952516eb246c54b8b74868b0c8c6aa8309064233d45d780f181e20e1c1a24b7786aa4e025bac36b07352dc616c825907712dbe61e8049166d2b66165839b15b251c246fd53919ea0d0c66041c18d0a070446f86b08a6b127c29a4b6da32a10025b5c6eb0be52d9e00f800f01452d7e99d8066810b0224042893a9393503c4e480ce96bb0b441a383b8808703440214b5b83a20aea5a8c69b03a21a7a5a7cd191a9e0c346774b4d8f224b3426987e28adf15bc2ec83cb00551c4e27584e30e2656a25a2c76708c208947ff86792a9e16a478d8493277d24ae1898b5e925324ac4944b43924246725a0c769051608a4a604b3f838a158a48fd283238e3c7448f4b3b84523d8218bc0d7094e0c5a598cd6b1ada1f0c68e4a53893e583251dca3b23ca294a583cc8f27ba570a568c78308d229a62de8e8d12b1294e51d8105022201fc0818e7700ca36fc7b983ab299a059c74280db285d1dc63fd877109263182521c407167128ee08281131eea04140898fa11476270c7c84a3b820a044c7d080631e4a3ec24fec3af0ed22bd24eec82128f1263e474849924265042140c089050125e616f82e109d124b6333866b088d24ae4958c770f5631d2495c7b70f6232da494ccbb18f21f0c65c492792c623a42308e11266a14e2490c501088643a247bd39d2175236e286860c918318d4108865e917f08a498c48b590e219e2459c7550ec22c0a440c43f086a19e2438c75d0ede2c0a437c6f3052921b603584f3091e0394443888d230e20548d38ff890d70ad415481f690d3112c33c86770e7a15cc45f45858b0a4eda429c09929c120d656093430d9d20ce27f9514906311443a288c1297d20be01b8f828f0f121c56847518fae1e82392c2d9038a07ba391c5a508362a92385c075005a04ac145849b01551c1628384468e0311fc30646fb88b6465a36ec0410ba60ff2365c635042a48fa35bc6411b7919f622792e28c0f043427994308c0b01dc72f4601939254922fdc7d327f517ce16e871e8bd70e0c920457b87164b1a2b1c38b2b0910ae36f831f04fd1036284855487e30d5c56243ef8dda543a1adc0f105f50a5e37682d7052d031e063945c868b0d1491b42f5a8a23bd433c42eb841a3c0a159c5df0cfe1ea435487831dea35446c285ef0be6362450c8c5a854b070c0198e1923ca070c0198e1b0566387492a8dbb09e60bd40e18033054a5104710921f29e6387c70b8adf1c464ec46cf42b3838600cc70d82f508e210e427781c3054a51040198e210d960ac490f94f31c3e385c2ec8adf1c4636bc6cf42a58066070c7928e1884cf19cc11285b48163101c02240338ac60ef40e182f504e20acc7198de1081a4a646e8816f0bd6516c107835b00ca02c471682671b6600cc088926900b6389440280370fce01ac8a98dbe84cf02c471682711fc902ce20394b0816309c494c8dd11bc2083c0b78d8f077a099c058811700b6203440288092372213c449888b054a17ec7128407006e09bca5b87e70af617fc71b91610b760fbc1f8842b08ca02cc10482eb116517fe31d846714c917ee77e8b071c6e365c717435b8ac60acc71982f506b6158c1598e3305ea09c420692991ba2378410785eb038636cc01992691c4a101c94892311c5917ae1598da2881b0acc71882f51bc20ef40e182b1054e516c2068da324d200f4485927f285604bcafc8e371b7e18ec23484f908664d94413888726364b946d9802d1ba1103615981c328b6158c71882f51c66) (q (ReplayFast.packedGroup 6 0xba40734ba3887a15625ccc5df07960f145d189c70bf2180c57e8b9916212e8e1e583c50bd217b42f089cf173227125cfc5e90bda273a5cdc603138d2e6637486b4972b07242ee4b938de606d25c8c43510392e3e58089c50c062c125c2c309060e276a5bfc005030d0c76b1c83c5063a44125bcd3dd2c410eee38e9276863b11dcb1c843f087a10d41dd8015003a009c1e38063089e453c5bc8f3f2bc20c7489e8b7f0bbe4b7c0229005265a4f2c8da927f1f56480c11a905922a213cc7a14b7fac722de479f80d7078e11dc18e8063229e0a941e2801d083e250c0248ed51372018497e91b5028637141298ede96f358e423b8063229e2de41528b7f0eb6113c1e3843f087a10d418e95f3041619e25bfc43d086a0f2c581947b2be921a621e886896f358e41e3913d16f22dfc08d8b85063a4a425c2cab9042641625bfd639087a009c07d813d1da92de6b1c913d078e3eac5bc963908ee018c8a78b7d854a10fc21a822711692de655c831d10db041c4364b5ba35214a2436c44b10d92cde029850929892ac61089574834f085480d4195832a069c0154a8ba82a49749068dc7027a490485f9204950f2e7c183831f173526fe08894da924f117424f840f07bd237e02a850522d1236e08d92289143046c0a0941c90d311843ad85368f3314c404f85368efb035c2518127124d1d3e3cc93a88ccf09dc03d860c8acf04ecab641a190d21d3c3aa87690efa06b401681a5002a003c00685ab0cce19ac33681a11142111c8da806125fa1ce49e5813d02861444380812d0d9a159c3ec83b516b62e9a450c1a10e9e06942d5866d27863a5a0d0c1a10cce003c4508453002a19ac46d81130cda15cc2019499111a469c54348db8e9e00b40d2866b0cda11c49e18f0a91431df4016866b114211c479a48a18e9e1da43be802d002a003c2d586670cd619b446d8e1b218a044422388a123a240e40968c091f21236e3a7877d034a19b446d93c31d39236e2b981a10806526444891b9089e236c02d877d0e9e1da446f8213110e461c3338033002a003c006866b00c2111c09784ed263622847b248df9e4a019246dc66700660054007866b1476228422348698efa167c33588690e9e1da40d0877d005a005400785ab0b3e199c335866d0ae6237c7968a8b11b5237e0d0802d002a003c2d5859f0cce19ac336857311be11c487f48df8226236e2298403293222348d384471c16123c91e8f3890d311c489b474f8e9e19ac238474f8e9e19b42d581a10e0a167c20f81a520fe21a475b48a18e5a236a3a7c1a1080615cc3be844f07aa22348d388df0cda16ac382859f005a069400a800f0cce19ac3a789bf1142107a4dfc9bf02262a1e2478e0a937f3cfc2ae8f368e9f06843be866d0b561c1401681a5002a003c2cf86670cd61d3a46fc5ab0e0a2a1a3a7c41f08061d3c450d09b1d9621a698293388e9f1d3c9ad88688e9f044c08b80652b1e3c2a380ca3b137e3ca22fbc44b295911ae5a88acd0d3506863be802d001a16ac2cf873d0ae606841fa8473226e3ce487f913f0226123c27788de87eb11cc9e58ece8343068433385f70d3617dc1fa877d0b5619ac2b985bb08d638b487d844f150e102c1ea9135110e224c380911f08ca52c2380c00f0cce19ac3a794850e5a18322fbc3f50efa0054007800d0b56167c333866b0ae617dca5091bf21f644ec2279135077a102c1ea84691116413c31d935b114117de2b985f708e643ea2fbc4732276447c0498b3687eb00b42d5866b0bee2ac42fb8b7908e600b42b9840b2932221c1fa8f3d289a3bfa1fac02d1b66068400a800f001a167c333866b088e2d4434d870107e92de6016866b08d636cc5438f36966f4124a4c4ab188da3c9a2fbc77d005a005400785ab0cce19ac37785f7096211ec22348df88964b022fbc473035a06942d5866d0bee123c2058705186234dc46f85ed1a6a2cdc49c87690fb22ac40324b37802a003c3358b6f283618322fbc1a50b3e1bbc08985f7166d2dbe00684bd07f517de2fb8b3f8fb217ca2fbc4eb02be17da59bc5ab034a19b4132907e956331ec66b831b1a292a1e00a800f0cce19ac223941b11ef141c30648df986234dc3018d388e1b26b486f439d873a1c3465287b31941236675080451d791df6377866b0cce003c00a82a50b2e4be2386c7b90f9632e21ceccb3196a1ed464f427d89a612120d0c2a504fa1ca40d6802d034a0054007800d0b2e167c333866b0cda1bbc30681a1073a111c286870d248217ac4ca82b5071e0e34123944304ba104c74d470d8ed21d9c3ea812d22f6159e5b1826502a50e76394802d0022236477a8ccf27e61e9c94587690ece1f5412e96470ace04b45268b63174e41da13ec729035a00b40d280110b2e167c33686ef073a1c343b487670faa1f4c13e930f199e4fcc94582af0ace0974b238bd9025a2d8c83b427d8b5619ac23587050cd611ac1ce8729035a06942cb85ab0b3e199c33686ef0c1a09f43a780928e1b0e7439481ad034a165c2cf86670cd619b437787a3055e18343be827c873b165c2d586670cd61bbc1ce879d0f22462c3868705806638621cec6670cd600540078729073a477415787050c1923663e988d1055247721cec7950faa1d9c3b4918b0e520194b22839c90a7099474d439d835a00b4008866d16c604b428581411d01) (ReplayFast.packedGroup 6 0xb7438a85d916061a6c54287290f8e2c4a4dcc3c504060c745cf8df30bbe1ad41e583c713720fc45d88871175a2e6c4dd898b174a2a0a5cdcb110bea2bf24dcc5df04060f1418e8b9f0d5242243ef86b507960f1c4dc82ab05b217645cd8b108fbf10fc1e583c70fbd26e61e282031be626e418e4b9f863a177c35a820307960f1c58789bb0bb20ac415582b5178e262c5d28a8913730ee44388300916b01244a946b597922f145e585df17922f1419885bb040610fc1e286b50bd237cc4dc8a8d160a265434e82d90772071445a819f03e11ad62ef8bc9178a0cc42dd820316022c6c54482d9173e1ad415881f6973f0c7421f8435078a19e458f819f0f5639040f88b25056a071414f46b58cda27dc377843f078a0f1c4388b03175a4e64397846b164a285c35a8a6286632e7c1988b1a978b177c5e38bc505ba2a242f689b69793177c18e8bd10e7e1b045e38bc50e2a2f245ea8bd70bda1f1c4e2866d13a52f5e5ea8b010cda2c7c3e48ae897ab17842f389ca97a32e945e5c5e30bc22c6a5d2c39104060c745d38ba4978b0b845e34ba58bbe0f141e48b1b07e22c145d8866d1be62e925d3c31d16fb1f343e78ae893b71ca4581442b857e10aa4dcc3c5078e42242de907c90d30f141e390c10b7a43322f8c6e90b69099e20f89b88407080c5be8267054a0f1c1e585d5087e10d401185f10cee4c8c339822513b621a45d38b010bc6179c58d839313952e9e2f08b990bd20e4c582486984160a941e290c9222e40f46e9910710d2114c08b86851cda536a4edc43f086a080c13382a50be219dc33983cb078e17541e28b0f15fa276c79290fe93b72e642fa8393162117c621f8435063a080c13385f10cf23b7c5be83c90c1a2eb4101831d04ce17c476f89db0052005439f8ac592fe06ba4edc43f086a0c7410182670be219e439783c7079617545db89db17622e9c5628b2d17771f2c57c4ac5878a1ecc5628a6704ae1ad450d4ba796221ecc58b4ac5878a1ecc34189cf0bda445a4edc31d16362c943da8ae88d6b07ec34490408be30f1c1e585d5078a1ad433686e907e209641978ebd066b2e6458d8b0f066317c44e5426796fa080c18e843f078a0f1c1338bc51c3e0cc45dd846a86632f2c10183c504ce2f1470f83c716fa432421f831d086a0f2c011801d0cee4c8c8c486730416441ca988dd30e7a21a45d3845329b620344058879234e0cd48f7910f158a176415a888513b60cc493290c31d792b16105831d087e265434e869b110a095456289db0f962a325e5c203078a099c5e2843f07960f1c15585d91b5e3af2133c43f086a0f2c1e283c70e7e1b045e382ab05c21c542ec8b0317921a6c3948266979310d41e583c5079233242da8eaa978f10fc21a88d10e3e1ba433946c1854e1b0438f4bc5887e2df421a83c5178a16ec34e8daf0d364c845e485ed0bd2178458289cf14ce094c4aa93fd13f62f1c5464bc9978a16ec5be843f0d364c846d7869d086a0f1458d8a630bc617c458089cb04a625549fe89f715122f1e5d683091c0d2f16b1c8b7d04060f2c1e283c71c322f1475b9161083e024c4dd8aab0c0626e25e2c43f063a0f2c1e38b0f137617644c58b5116022eee1808bad887e10d41e5802324922e463948a8e84072df41014ac5a642276c53f4a23863a2b14a8688758e522ec2434c20b063a2c044348a8910ea2c6c3db8b250e524c8456289db147921d6a8686e7147a2c0c39789da90d30964a8289cb030628f2101cb9100ca0f145c8843f086a4b7c1018fec8f8710fc21a83c90cee2edc39488b08b3710f421a84dd0a610fc65d68b1f16361f0c544432f803a09548da4301865e2bb457987bf15d1080e1e28b911c3210fc21a92df063a0f2418086730b3622c410183f08a3310f401381591ccd0fc62b98219078a146489883f1022e1d2402d8a6b1016469c8f78219206e43f40b782e91dde3e3c54f8f268a330f1421a83cb002a009caf087fb023a40dc7c78f2705d209ec14c8a2287e30f1487d432f865e2c7c3e58b28865f1f143e08b1a85d72a7455787c5154d080e5c883c50406040c08b886921f5080e173821917220f14101887510f246bc40694db084e539481b4203863a4c845d982e704322e441e28331065e1d2413d82032cfe3c9a101c219087e0f14898903900b605bc406884f05d6080c28c910a86030f145c8903704320f145c884351c320f2c21f8023249244c45d3805b101a21e4427873d25be10f401383f105ce1cbc990888506020ccc175838527d2046413d93a91e5d0fc610c83c522622e9c02d880d10f22eec1f88bc512e10fc639e83c507e20cd44ed8331178b0ba47c749db863a0c1c4ef8a630f761f3453791fd14cd0cd639e831d13b60cd451e87bb0f9a292c8fe8a4087e31cf418e827907e25414a86833517871ca45dfcbb1164a1edc58d4bbb974e1cf410c831d087a0f1401393e90202046409f8141027a4fec72a827b066a3d9c5dcca330f7a292a5dbca0313ee1ecc4fd4bb197621eec3e68b2c976b1ecc50f4bb397661eec3e38b2e97672c943d88b1e97632a543d98a8c975b2eb454887bf15192eb63e687c716512eae3e68aec8a4f114caac8526974f10f41e2802702062e9c9f490c5175304347c04ba7887a0f140138103022e042c9f48f90974b3b7c394860c916b10fc21a88b481cf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fc29b806518822f7e1018a6a97970ce418e8067086a11c41e28bdf10d228bc5e282db05a20ee401383110086005470681e9087e00a41e3869b0d3e2f2c49c825503650b6e18e8067086a11c41e28bdf10d20c445e28015004e028c0558bad05b6137437887770e522f2a5efc311178a019c18e8015004e2ba45f280a301562eb426e86f10eee1ca45ef4be586222f1419c8015004e0b440218e0d02c6254c1c083b903d22f8e02489ca97bf2c945ebc7b516351846308869c97972f14033831d145e2f7c1dc4311887a2f2c5e28067086a1dec29986f10eee1cbc19c85bf0e523bc45eb8989147a298c188806497af2f14033831d078a21a45e88bdf045e2f5a5efc43f0d3e0f1412a8bd7946e0e725e8cbc5087e1a7c9cc869b145e019c18e83c5005200541e382dd12720ee40da825510ae27bc3dc8a0297972f1419c8067063a10f421a83c500520074180853705ba0fbc2388bd1179621a432894c3145e0aec1dc8bd583ca08f448e4bd1878a262458f8a3d065631421b8c43d0dd60dc25e5c43d086a0f1429b870113221f144c04bc5875610d41e2847120fd2eb618e8015004e028c05584dd06012e4e01480150dde2e4a42bcf2310ad2e860f48cc8971f01244ad4a2f887e288e1bf8a2e90d3440435391028e7706147fa46598ca627ca19cc73b0cb20ce41a8886913ee015c4c448698e76019c1e283ab27ad0ce619c87df86020c7232cc3390e760c741a7830086731cec033831d087a10d41e28015004e1cfc2f982dd11a21bac32c834d067214e407f80ab0e0258e45c789888cb317cc37482dd11a21cfc033831d0fbe0f14b1c8b8f163e2c040148015036e0f1432c8857a99e3fd23efc067063a0f143ef89f68e770c7403383c50e761f7eb1c8b8e8e771f7c1e28857065e3aa43ef8857065e095412c8067063a0f14434873b163e1d1c75f473b887e0f2c1e38ba1161e175434f872906f21ddc377873a90d31f7c42b832f078a3af242bc067078a28dc4fb47df80ce0f149eb87df144627da3efc067078a4f5c18e87df10ae2c7c3bd91e520fd215e1e28747210d1f7e03383c527ae0f2c1e388570bb22c3c8648ba110d21f7c5b84ba197aa0cc458086e90be52e3e88086ab21fd28dea6b82171742409a511d087043e41b249fc9d3155e2c247538a448f872c0432c8b1e8e77262c5c7456585ba10fc21e8a6125d20ee2199c6f10961080e03290e31f1d019e39d843500ce10fc33940678e760f141018df3066615940eb843f086a0f2c014801500464924438908120da019c5418a890f863f5c0da811712e6500c024893e8f8705dc0c18a23144d1ad6790817f030228da033c3c5040637cc438873b0d6a42142b281d700ce0f1416e862f083a41fa033c3c5003a0ee4ae0838100ce3a5a39dc3c5040637cc35a9085063a167c7eb873b10e219b48369019041a1f0c30e8bad13cd1cee5e2873a97932a4418e8bc795121f1453f4bc584062eb239dc31d05d60f1410186b5210a0c7430e830086671ad4101831d078a0e4419990850e762eb45df83f10f8e18745574bad878a100c5d64bbf87e21874553473b86661cea43cc38916390cce35a8203078a421418e833310f209c43798b030e522e961c88bbe90f3080c43c83c5178d21e610183c51be641b42b281d713560ccc39e8203063a10fc21a83cb078a008c7eb9249210221e4783827b14821f3451e4879878a005401380d7014602a40818119090e3dbc42dc45329b613cc5ad4333863a080c373873d0aca075c21f843507960f1401480230e3a216c138827910e24924a8683ef0b3e02b4105906d2102406408b845300b620344058879234e0ccc8f782e921062a7c7b7485b8dce15940eb8203063a0f1400a802710b626ac5d284df083a02a470c8871160641b43948bb91e0e09ec7eb4ba584062f124d5c029002a167c0da485b8dce0c741e284d9231638644388b0310b61ca45dc8ba50f7a26ac5374ba594b226ae18380648acb080c18e8ba50aca26ac5cf8623178b0f145d6d18b20fd2e7e4e087d1139526ae2b28881863a1c965be858b96361f44576456593561c945d28203063a10fc21a83c5079226dc2b28bc924861ca433b8df311611596392831d1512159454a87b914fd159639289ab136e2ddc513866d15061b8c4408ba50d6a19341e583c5078e45dc3948a850aca162c4658911281e2a343738b031d6638624d5c725174a0c745cf89ab07e12e7e3928bad0639216e21f84350796008c397924910b526ae21f84350c3e19ca440c203173e0f1474b473b887e10d43394725974a080c21f843d086a0f244d582d9178a1c941dc82af07060df439d472593562f14440822904060f143928b9f1d2d1cee39d88b10ce52f164d582d9174a080c5e283b9069e10fc21a83c50cee1884438846f1c312f2621f84350c3e19da5e2c203003a0dfc1c08067176358e474d49ab9792275c5e28bb1174a080c1e289cb17960dfc9d489ab0d0e42225e5c203078a0ee4438921f1c312f265e28bb104060f141c183b9178f37cc4384bc5863a0b744e789cb0f9627025d8c31d13a6272c3e289c0975b272c4db87c713a52e9635a8203078a42125cfc01d236926e61c6886490af0aac42b471587960f1c54289bb136d1ad635a85df04060c7421f83cb078a0f1c5cf86a91be642244dc8bc70556) (ReplayFast.packedGroup 6 0x6d437682950f3218622dfc3ab0fbe0b742c5c5bf0b151866027831d087e00a400a83c704aa096434e9639046224e42cd81b505d6185c39f4611964a1f1457c45bf887e10d433c87df009e0c7421e8029078e0b6c39f86ed052a07a490f80ad0f321874175859b80ca1d243a384072255162e21f84350cf2013c01983ab07461f7c16e8355087a009ca86859b2642162c0af815b020216fc37584cf0be6155c30895ac8b7f10f421a8015004e16fa2c5c3ab06aa10fc21a86790fbe54342cd9321087a14dc5d6858a8b7f02a4298812c8b372da4501458b887a009c07f8b69149a25aa299cbe312a50fae21f843d06fa0faa1bcc7b30f5a2ca21aac31d06aa1eb43d78ae886ab2c7c3dc8af286672acc58683cf15950a064af804b1565073e1e78ae0810b28cc0448ab6810702145168083128d021e55f80891479013e18e8379009e166a033c12b10e9013e0e7828107960f141e48bcb05021b9c043804f0206019c21e83c5004e1ddc39780ff14763c5c0858ee8839f0a043738087009e040c033843f086a0f143bd877523fe1c02043c0870502013c0818015004e162a043c04f0206021c033831d087a0f1401385bf039e03fc299877b06aa1c04199828b10ae27943de89ee8a6716fc14086ed04e2013c081843d086a0f2c1e48c6113a214ca2dfc31d06f2166e5d9873a86f3021c18e837906222f1c548458b90ba02aa1bcc28100ce0f14373872913b62f143ba433f887a10d429b4311863a2e844ad428185020c445d38281810e0c741f88087151a0de419f82a513b61bbc3798a83050217f42f1871486f3021c18e8ba524850cfe18e8a610bbe0c7419f828104e21bcc4ed8ba5010e0c7413886f313b6162a199c2710de6276c1e283550516215c5014281809e040c00a8027050202ac251804f0206005401380ab0de2021c033831d0eea1ca45d2858a8503013c0438067078a0f245d38a27058a1b641bc877b060a503c4888a2905020ccc53b4379863a021c02782a506f2162e54a87b514fd0de63948103087a10d458186f10a650cfe043831d0b162a320e7c6f30e5e0cfc3bb404f839e0c745be804f039e0c462c5831c852f0f2c1e293a6809f0a5c0e78067063a013c1bc812b97be1f443dd8af8809f166c09581cf0622021c033831d07960f1401480150b7e06d44d186e90f8e013a2dfc297062210f421a879907dd166e18e81cf03ae16fc5d089a2809f16bc2cd8bbf12a6013c4e542db8052005456281b6852f0b6c094831082570c4416d8619110254340958296910318640e782db010e019c18e83f1063a0d5c37989b51749186630c8881039d2e7e5d58ae890d31f443e78b1a8c332f0c5dc85bf80ce2f441bc8311039e0c7421f83c5173e2f7c1c986190b7e1a6c4344bdf964a1ef45744bd186220f2c1e283c9179731845e2ce190b7e1b025dccbc30dce0b6c1888bc50ae6073c033831d078a2ee43638dcd0eee0d6435a4bb98dce0f2c1e283c918c22c0c1bc872f1772060c7f1830714b21ef45374bc39786268c0e74bc39786073a5e2c1cf010e019c18e8bc507e2247458487c716012f161e583c5178a584457087cf16092f1648e8ae10fa22c020e7c31105b6021c033831d1512073c5e28a90839f0f2c1e283c914fe1ee43e58a95151a0de463083591c42073c4f24875952a1ee4544473b810e2f22188c2db010e019c18e8029002a0c445e28a910ef60d5c1ac873b035e06dc377897f0eea21d4544473b810e2f1454880670ef60d6439d89e4978b0c740438bc686230c445e1c31d17431f243e38ae894c3021c1f8431185b6021c033831d005200541888a610ef60d5c1ac8ba1036e1bbc5e187749743019c3bd8359063a0f1442b89fb0f9a27da530c311010e0fc418e417f87960f140bf8181148a2c244e4c6f70b6d24761e583c512390c4618889a3863a256e58f87d115e5247637485b686230b6c033831d0ef60c443dd835706b200a400a86e7067206dc4fb873b878a215a188c2db00ce1dec1ab8359005200543738339036e1dd439483c51406292c1888b0d0caa1cea19cc3cb078a16bc2db861f19910c4637380670eea1ca459242db810e25cc18e89810fa22622043c31d05b60ce4188895b123a021c5748b250a5e1ebc58f495b86720c445e28067063a0f143bd8c45163e2bcc3dc8b2e810f0b6c0ad843d06720c442ac815f178a0f1409383ef123a2ba44d18953157e28f459280870a8a3caa48ecbc506720b6c09383ef062210d42388067063a0f145e88868867310d416d847102be056c5e283390bbe019c18e83010ef6049c2978ef1139224745768a331296267c4ad8ab6923b0f143e58a4112ae247456149c99346254c58d8abf147a256e05782c5010e2722188c43505b611c40ad8bc500ce0c7421e83c506f20c4443495ad163e155c62284cf0a610c465e28a61054a019c1bc82dd070610d416d847102be056c19c831d087a0f1400a80270622543430884cf0a6202a46228a4512b62b1c48ec0871e4d184621e8029003a009c2ab80c9240e0aec8b6891c86232f14530806706f20b6c0ad8339063a10fc21e83c50052005401381e9264204041888c452bc20fbc5d081b504aa1842188c43508e22c7c57983c50f8a2f7a16dcbc500ce0c7421e8435078a0054013831108e20b6c138804320e22c0c5e593210e52)) (q (ReplayFast.packedGroup 6 0x2c045418a11085619fc34e833707660c7c582442b96020f2c1e283c70bba2bf43428ec087e358e41f841c183822c4a1f8c297053e0d540c0817f03d2096400e8253236a39d42c48b0915ea075214fc17f030207a421f8435052e19cc1f8829f04b20edc1d581d51c2631bc4ff43f1878a58e4880429f8856060421f8435052e19cc1f8846f0c4a0a7c38b831087e305fc0c0862307e21f9418e442b82fe060419b83f115ea0c72194c3110f520f2c1e383370bba2ca433f86d5063f0b2c852429f878e55c45394181887e10d414b8673065205fc215829703022c7c5808253003a46d41e28ebd04b22a241e38e7d0336088c51e831f1c9e01120c0c43f078e0f2c0bf89bb0856094c34e801d236a0a5c14f87a9086a19cc1e285b315fa284434291170302170c23745b3878e0f2c0bf89bb0ca62c4c0e08a1c88570a5c21f84350ce60ca41aac35513fe19644fb43558f86195c32a8b08865358e48a3429f878e0f2c4dd843f086a19cc18881d5163e2a445848b1304b2095c4ff8a1d0d3a19543429164852f05fc21f843507960f141e382970f520c440ea835515222cbc12c8257070619e414f89bb0b5e1a7435d87a0853f10fc1e281e90c2a42dc14f429788562c7c18e843f086a0f2c1e285e70b6a19e44fb85b30b5e0a5c0bb8711147a2c6c19486ae8bcf163418e442b863a10ac2c69639087e10d42da8679228d16d60bf819f04b20d043f2442b863a05fc1e283c72c7210ac129858d083e024c557865713cd10ae326817f085616361db8af488570f142d9819f0c1d0ece1e583c50da21b6c36985b716090cd63428b1684ab05dc32685b682ff05fc0ea8255066a1f941bdc71703a90cd61db81d4865f26bc18f89b684ab0954163d63904cf0f141e3809304cd09560bf81d50f5210fc21a83cb078a0f1c1638177065e193412a86730b6a0d0436896390126107c5538aab05e60c6618c8916865f0b1c0bb817f04aa58e41e281770b660f1c049841f15422a9c3299146862b58e420f42c7887e10d40148015062a0b1c0d981af0cf20a5a163d639062a05fc1e583c5003a0f1c19a91b504860cbc049841f22ea2a9c5398aa317320b1c0df81df107e28a4465842b145606a455086db0ca6163219ac225044605fc0ea83c5078e0cd41d98fd506f644021d9c3c507650cd621e843507960f140148015066a14dc8e281b50f3254041f787e4876743ec1e283c701262ce21bdcee716710cd621e84350a610c566e9825582fe075412a843f086a0f1418a837b0b660d0419a867886f72c042f68afc86830f2c1e285f0862b05fc0ea83cb078e17640e892a884ab10fc1e583c70bce17e44c58b0f0bb217540e8869f0fae098a0bfc17f1652274c17584df171d06f62ef81df037e01345898617155d06061e2801d078e08d434291b5222e585c59c417f93a6060412a87a902fe28740de8b1f04c6097c30183ad07664e3c5228c5f122e210c47d8f6b009a05dc55783150c262c4c34286b0862b0f141e385b31e4a107a0bfc2550e0621cc4e98b1f0c0609543d48181087e10d41e583c513fe19e40bf831506f616cc3688340862b095413283ad13a610d421f867913fe05fc0c0870319921bdc18a87da86830bcc48b804d10862abc7b58613037e2c4a18acb1f0c061ea416683cb07920f1c8bb91f52c722c4c53581bf00ca3dac18a88451322246ca809475158d05fe0bb817e84ab0c74381830083031c0c3ef92a913a62c242fe870307960f1c42e87a90682245c47d8181037606fc58985dd22ee19fc58f87dd0d5a095432a89fe83032c244e987030bfa21743d48341122e210c7b5818113fe21ce12a87e490bb2c244e983cb005200541e3831106aa2a44597825522ee189c4ff81b310e51c0628087008fa3087cad94611822a18422dfd1a50b7d0ce637483388d97114436547bb844e53da2ffc3bf0bfd1ebe22894be86470c8c5fc47778f7634ba3bac45f27991d463738b3e8e8f0e0cae5473b806637ca0eac73d03a91c5606a95ea8e031b1481946ed84323bba375c44b28611b662298de68c9700ec325416d842e05b2308c4511fcd16fe01890108b3710e4758458b88a646aa246c10b22650fae2308e1487bb084c2464371843e597a1a6c3bf2b5d0d26109940c867f1bd41ee405fa2a6017a175c2eb13a50cde1e583c720f10bae0268aae85b701240268942830b1ad44e289af030a26a20eac311063a2f1c3ef8355087a0f241e381d5056e0abc1c1838106fa0fac1d08af914de269c2ac86ed0996292c56e831328a907560ea87df05ba0ee4175831d06e210fc21a8679087a009c7df82db05160cdc1a4833f01fe0d321b8c9ef0f8a27da1a6c43f086a19e418e8371069a1f144f789810cae476c4b0434d93ee26248ed851712c10bae21a847103aa1f7c16e83b9069a2d745d68371087a10d429b831d0b16262404382ea8b171f144c0808505d7476c79a41d5863a0d54308804f00660eac1d187df05ba10d42df87510f4a1aec2f9881d0c3245b490b858b0db217cc16e804f063a10f421a8029002a00741e382550462075449c8617036a0bac14a87990b351b6621f8435005200741e386790ce6095449c81d48c3310f40a2887e8b7f1f7c21f8435078e16fc12a869d127219cc3ef83c7087e16fc12a869d127200a412c83ab05ba10f421a80150462) (q (ReplayFast.packedGroup 6 0x4f2c0ae80c527fd067e18e83b702fe0c743ec87d5078e0f2c17585d52c720c740cf8379213d067e0bf83cb078a1bbc2d781859bee22ca0c0d09f211a16f4851417f830a06040cf817f0fca1c5c148417fac7206140bf8181087a10d41e283c70fca1c5c26f84dd01262a742988aaf1532146c84d41a9835207c20c2d639086a10fc0c281bd068e19e40bf83af063d07565768c55141906f60c282d1037a05fc14b41bd887e10d4339938f0cf106161608177030a07942ef81bd033e0b1c4e989cb135e273c19b87bf058a1c1c48b891911f61fe416d81d5060a0cac18989651366057c49b83cb078a1acc32685b7216e1bd417f89bd139a265a0eac19f13a607540bf83af02a50b6e0f285df033e06f416389cf1396274c3df89af058a0cdc383891b152e0b6c1cc89b6858f06f41638b2903aa1f940de82c702fe58e4024831912ad0b1e02481e50bbe05fc0de830106220cdc179891711f60c741e296390fca0cbc1638952865f58e40bf8319803a0e7a188c17f037a079418085df078a2c7c5228c5f122e23ecb1c82c7a0fe0b1c35942c1830a07942ef81bd033e0b044e98a45165201345578613162606fc7b5884512360c049c242c1830a07940de819f065e07543d4831103ca177c0de819f0582272c4e7831927090b060de8337062206140f2804d06620b040ea87a90bbe2c6c5558613162206fc0ef883f108a28a447f827f0d5a0c14189868314ce4c84596433183aa1ea42ef9385134a245c02681bf11f60cc45878613154d0cc62ef86b2865f177c4d78a3d148a290402690d51456245c3098843147206fc7b54311886a079440e817f078a41fc163c64d0a9106160bf819f058e00a400a81b5087e10d43398184858f00a400a81b5087e10d451f41e582fe06f40cf81e5058e58e484f41e5ac720f2c1e385d90baa49740f242db865e274a163c331138e2c3c3018b108523070416d82c684cf0df417e41bd84ce1ba40bf83cb078a0f2439d86cf037a39042d78177052106f60bf81bd060a099c37483cb07920f1439d86cf0e2e15940c04291837a58e4182817f078a00a400a801d004e0f1c148841f01262abc5158e9b06560c4c030897506b62942148c19f02fe26ac7ec4267837a0c140cf817f087e10d401480150ce606d4119818586aa06147ee41bd833e099c66496390379099e21f8435052206f423782670ce6170a175c43f002a008c00e8027078e2d442b7869a84cf18741a041bd833e10fc21a81bd0ce60d0430e837b05d506f60cf817f078a0f1c48e81bd083e024c133893f06222a9a0dec91d06f606f2188caa11456060c3298fdc837b067c4e98a4516120b04371818310be06f2148c19f02fe10d41e583c5005200540da86e902a608a42d7861d08de0a420cfc17f033e193414bd6390523094c74d41f187960f144e4419f87660c440ea8291087e10d41f88673052e1f741c68679033e07140bf88650f160f141e485e103e21cec45845e187920a9c458924a8b8705fc1164291833e0a441d9419f886a10fc2e1819f0cf20fc6b1c83f08b8758e421f84350ce60fc60bf90a086f30de458d8379161e178c580428d879600a400a83c9036e55841464379973617842f48b0486230de41d981c502fe10fc1e283c72c720c4434d83f10b850c46b1c817f078a0f1c18885c3955e1626846840720fd0c46b1c817f078a10fc1bc867f163e10d42e185df0c42188c3398b0916521b543ef87a921420c4485283551fb20b142c445c3878e0f2c1d9917716260e34b1c817f078a1cec1bc8b1f038a170c0c082d9191e09222e1c3c50e760f2c1e4878b0d9e1c4459485e9213d0fc61e583c707e10de60bf83b307960f1c8ba8b13163e0de434189b9165d0de61d983cb078e45d45898b1f02fe10d41bc8297165217a485c862108de428a2c4c19b14890de61d983cb078e45d45898b1f1612178421f84350ce607140bf83c5212e422485e90b906aa1624abe8fdf14d6066c5228407155e188c594837923c62cba1bcc37906ea1c9cb0793848b6b46d475242978c3e0a5a2d9c01d236a2ec2215c3cb078e2e521f8c61b0bb10ece00e91b502fe2ec215cc2ad057103161e483c7018a132a15cc2b903ed0cde36f86d314810ca600e921702ae07148da431f8a92013a188d07f0b124282129c3c5026507960bf8e9a83030c445e4417f82fe0f2c1e381810bbe26ec0f28253063e177c19483150bd207045554329886a0f1c194431f84a607941e383cb02fe06042ef89bb086a0a5c18f8329880611bcab2431f8bbe0c542f081c115410c560e08aa2853f177c1e283c7038258e40498aa30bc22a82129c3c7079605fc0c085df13762c3c14f8b1b052e2c042f28252852f10fc21a83cb078a0d04374819f052d0a7e1e383cb02fe06042ef89bb161e17bc129c1c1154d07961e383cb02fe06042ef89bb087e10d41e281c108de024c5538aa30bd217845558aa103ca1ba412982978cf216ba0f2caa3154e10d4237843f078a1a745048685220507061e283c7062906060bf843f003a0a5c0c081e903ca0a7c1aa825904a646d41f8804f0f520c7c0e08b1f1512285c36d83290d3a0cdc58d82cb16ea1c1a194c17f052e06040f2829f06aa09641f8804f07960f1c2ee8fcd0c461f920e0c04f0f52194c5488a1d0652070218fc04f0f5210fc21a86731612) (ReplayFast.packedGroup 6 0x21bc4b64023803a012c01192fd1761008e0bf8023069e01340248087033e020a043c17f0092013400a804b06960d3c04186f1078a009c05183c909621dcc1d7804f23ca1522041c97b00ae27a2011c04d009205fc00e8023156e25ec62c810f159658e4032808302ba2e8c03080868107005401380a51de2020c08b8f34821f01340118c59009225ec025817f0faa4fec1dc92330ef605040df8f25021d008e00e81bd059e008c0de817f009601340df83b9002a009c05182711166012cb1c8252837b58e40de41bf802a009c92d402380962ec41e283c902fe1bc4258963902fe1bc40258435087e0f2c0118df7037e013c92484fa837f37dc1e583c90eae1b3a0dec04b1d35067e0258435003a057426d80611e09012e1db831d037e012c0cf87b90f662bb20cfcbd715d1012e0df819f063a137426c804b0f7206f44a9404b9296012c54e41bf809e00cc0bf819f0de2276c18e8af9164a1f2c59684dd09b20a020cfc04f00660c74024817f156e2afc3dc87cb15962b0c042c6e713b501360bf815b02be0d44024808515d22adc4a5899f2a021bc4297804d015e28cc03f82690586033c40b881f123606fc3bc872f0e52296457c83750dfa067c0dd8944837f1ea43ec952515d9067e0bf8049156e1bc400e8061004e0c743bc87b30d8e2bb416e84cf09b2032414883a305750216b1c801d02b601840af8049087a02143c08559010e067c18e87b90f6a254c58d84d9037b012c553419f803a0184b1c83b71d35021e4ce85451d990216024817f010a09c4a8086f313b62b2a042c17f02b6057c02480850f521f543ec8a4b010e1804596408582fe0d440248085145a067c525408582fe01241a88085157e2c940cfc7290689021618e815b02be05fc1a88049087a1f2c042881f010e1ca41c193fb068a155c4a38ac309a6012c54c40879596269c4af86f1009a02bc161893c810b013c0ad815f009205fc45b88d7010a2b2c59689a712be133c26c80af15ba2acc2a18407097102161a8872907064fec1a2853d1586157c37385130ef101361e283c90a5e12c2024c19f009a05fc0429403009222d2042c17f009a3bc42438015004e010c052404d802a121c013804d015631640248989010e2ba4b1c851d1e690136024819f02be22d2024c19f02fe0f14b1c8705037a072430186d7039e07546a08917108601240f880851ed601340df8314810b05fc0cf83c500920f2c0bb95052a2601340e08aa1030628aa024c19f03921b5c0bf83c52c721c140de81cf03aa350448b88fb0c060f2c04286b30c9a01240bb9611078a06f40bf819f0392180cb1c8705039e075436b8d41122e23ec04286b30c9a075c02481772416100ca8282cd214a18cc33f873d079600741e386270d6a45d410591b52c9a3ada024c6030dae0b34852867f1a82245c421890f23be075c1e583c71ed601240dd82a3037e17749278b17129e515c26a8ad2810b067c0e486d702fe0f14b1c8705037a073c0ea8d41122e23ec421890f14620b3430181d707962be404281ef03ca07ec57281bf0d06077c12a86ac83f70f2c1e483c722ea1b3c506872106a507be1e583c9078e189c36787210e5e206c52c8a0d06ea291c8ba4085833e072436b817f078a58e438281bd039e07546a0891114520b3424386ef0de62b8451981830dca0a0c4a5808502be26020eac7b31775073e36b860303ae1f543a389db063a1bbc3798b930f962b8451981831ba657c40ea41c9837a067c1e296390e0a075c0bf801d03921d1c4ed86ef0de62e4c5828a4103063f6493f8e74839306f4576819f078a58e438281d702fe0f2c1e48b2d0f720c740e481f10bbe07bc0e7919f0c5d07c61e583c705d617520f7c19f078a58e438281bd15da2cb43dc831d02fe075c0e488b307960f242ef8613160a073c36786f3172629040c18fd92002018c7f641cf87960f1c390872f06a6299c50d83751efd072659683c50e0a05fc21f869b16221a0c85191031166018c8a641bd833e0f14b1c870502fe1f64373831d13b606f43dc81c91566137c024895e839301340cf41bd878a1c1437389db0fb21d440de83cb07921b3c397872115f22b9452c868304d6072430e804d15390726572875103ae18a457084d30dc21bfc23a8ace837b013c18e8487078e24e430b83330f72073c54e419f82fe10fc0cf87a9009e06f416c81f1145e072412b80330d3e1a748be861927f5072651782d9009e05fc21f843d086a007401383b906a20cec1a780ff039207144aa8b4b279611c40a18329049e13ec175869b0c2a19da0e4c17f145e0b641dc834f087e0f2c1e3869f0d3a1ca40e489bb0c2a0a340f741f18f5205fc3a3842b03e207ec14b82c105b61ea40f881fb003a08d42da41fb8e0610ac0bf8747003a096412b8bb7236a58a416082db1d2207ec53187b314dd0b065da8a1683e305fc00e82c104b2095c8da81f12c52095c215874707560b1c50b8a1b143e284c1c9868303d23faa163c42b0e8e0b1c16dc2db066a2c9216dc6870d122c3a0f8c04f13f60e4c311861f03e10b1e7f581e90ea2299c0fd8e90858316cc14bc37f10c90a4621a8f0483e327cc1e789e6837b067c0de89d7138205fc1e289cb2c721f2c4e786e70e0a276a0dec19f13821ee44e5419f837a067a0f2c67f0d6106f618e83b72c72121c74d801d00c2)))) (q (q (ReplayFast.packedGroup 6 0xc96a3c8591063f04a43b842e782de18d49e782e704110c76113943485cf0b9c86d43198b3a0a9471d93c526050c561df87ed11261a02189c4610ee604a49958672862301ec964430b822e38fa180d2f11f790bfe978871281ef04bc07b42f3a426075a175c7ef0862531a16dd25d282a0b3e9ee94aa859b041c035816f05d21fac4129292823f047c9428a6d2b750b2e28481d685830e3c9d442978a1219240eb41c98452526a0d3c4610c82069c13581c920d20a5a019c461058a00cc16042c98c824bda163d2ab0a610b163b686b885831c0478d40338ece525c38b87db092600cc7ff42a383de0a7a150c5c526290a7e8cc81d6852f1dcc3394291844e1d749fe419583de144200ac01503290a3600a8b368507005449640bf802a02fa140c0150af5011e00a8046818f005406340b7802a02da135c015233909a600a8e0284cf005486c4255802a499a129c015269905e600a817883f7005434b41f1802a52f20f7c0152835079600a8aea83bf00547f441db802a45e20ebc015088d075600a916a80570054015412b802a19eca0d812a839f416c1ea41cd84264a420e4c01508c24674490822b27c90706004842f1ebe06220dfc2e900d656320ded4872afd06ee07685fe834f45842e281a68353045c8c941a7802a1904029846116864c8a0c5c663237a062a0c2c6bf0a2105fe3aa9316825706cc0d881750df21b3a087c119126503c6115858e818b24cc943850f04cd022616981a3198d021e1bf82ab05a20b649378b4a810b00540e681d30055020e5ec91b32879019ea1e8acd17b1013e51d805a809b11544a6404b875e1f92024c0ab09b6028a019c78d116100a60e2869c804f101c89040238de61b3a00ac0150f52013c0198067002b00540bf83cb07920c743b187570d9e0f14b1c8704803b1ca4373930a802b05fc1e296390e0a019c18e8023009a0f241e58b27009647e439780150046059c0b480d70a3100560bf83c52c721c14033831d004601341e483cb164e012c8fc872f0e421f8c37383c7002a2a2454a8a4f06ea00742ef8353126a3f84503867f0105007654a8a8907960f140f885af150a422c541401580960f14b1c870500ce0c74011804d079205fc1e58b2723f21c8439787e30dce04ac00a8a6314de1c5c0f885af14be422c52e4015878a58e43828067063a0f240bf83cb164e01940bf830b060e0c2400a898901e227da00ac04b078a58e43828067063a008c02683c902fe0f2c59391f90e421cbc095801512da056449d82c9073621f45188a4b07960f1c40d8785140a19fc341917514710056024804b078a58e43828067063a008c02683c902fe0f2c59391f90e5e04ac3f182d72a1a05dc00a940312d62ddc0d4896504c626142b185f90376210200ac3c52c721c14033831d0046012c3f183c902fe0f2c59383ef009a00a400a801d004e0f1c0438085013e1c5c26c809312e9021e0bf80230fc61b9c1e583c5003a0314269871703e216bc14f83f4810b0f141e384e30e2e107a025c08502fe0f14b1c870513b61bcc37783c900ce0c741e58b27009a1ca48e687d30112021c5618abf145a2aec56c806506d60da418d8a0b00962952044c08907920f14b1c870500ce0c740bf83cb00462c9c0b480d726421462044c02302cd021e0bf8049078a58e438283c900ce0c741e58b27009a1ca48e687d3010e022400e817f0e520e3c3d3927f07920f14b1c870500ce0c741e58023164e10f40138e8527d2055a044c0c502b21392043c08502fe0f14b1c870513b61bcc37783c900ce0c741e58b27009a1ca48e687d30aa6021c00a802702b2050491d40878a7a005401380ab010e05045264087931226344c2897d059617d456c82a103b502160bf83c52c721c144ed86f30dde1b441e48067063a0f2c0118b27009a1ca48e687d314fe2a245468a771506289c2fa82c5067a429448789190cfe477c46980850a7a1582042c3c9078e1e9c9f982b71336132c1cb8a7880cf008c0bf8067010a043a026c8b302fd01260bf804d063a58e40c2804d063a01240439639045e0222024c04d063a05fc1e280490e7622ca078ca3d28062ddc299404982fe01240788359045d03c6011804d063a58e4024817f07960f141e4873b164e22cc0a980f10de6276c19287e307de04647e789df033f3dcc174901a81e30f24026831d02fe0f2c1e2873b164e054c4598049005200545c280f10dce0ce419281b7275a277a078c3c900460c740bf83cb078a1cec5938153170a22cc01480150fc6276c37781b7033e4eb44fb89f301e20db456c40f193be03c44cc419f94820c6c4fd412b86de0da4537404d80460134087c725037a29fa026c17f0dce008c02689db00cf019c0958a7e8113008c4f28065034e4282041d17515090126011816b004605fc00a80270092020c37887650dce1bcc18e80ab021e21a44b98a77144e14740448f0c810701240bf84350106021c18e804f021e137c2368df710e21522087c023173e29fa041c04902fe0f2c1e4810f0106008c18e819f037b2a343e58a88833f0c74011817f086a067a087c02302fe10d4087831d10d2067e26f846d1bee276c033410f8092021e0bf83cb0792020e593804dac7237da025c34313d10126024802702fe10f49f44049967a05fc0118167205625c4011897302fe054c18380d701b6) (q (ReplayFast.packedGroup 6 0x4860058e9b21ae3adc112853b01020fa404984dd07a2019487983ab063a563c11e854f1d963b5442381f50242395a0fac113166a069c73281f51d990f460058e9b01020fa486b80931d6e44c420f82250c8207347438ecb0426045c02d8b65100a046473282e907a107367438ecb039a395a068c02d0516049406894448a9f0eac70781a3039114ee12083a304c1136e0928e5d1b264faa0e4c2290c8207243b4846b06ca0d743c590f086d7089498e4087810e05a215ed25d282a323c16d930d266d07d603b90e6824300b4145812523e25112061c0811d9e10146d280c3089e1184326867f022207d49af805b1daa15d42c088051012461c44594b7090e4f8c73281211d9a13e41b5929c8243118409041a78aba13bc0d342398426406a0fac2c925da15cc105935e834f123c375400b81020fa429d800b01260f240b8d07f1fb2427c2a7901a819b40dc7c790fd1d5e3c9a04dd07f20363dcc2278b48801714ec0fa925d282a069c00581251bee323c8f895c2801707d40d3864100a64b64276853b24ba5054040867f1bee323c04d82bd07920efc7ec8df51bf2427c785901b1ee600dc51d820f081205bc03587ef0fce1fcc00593cf109e1ffc44e88270842109c02894b126364afc0b880cd047109a63b98a52813704f4030800d08be323c1f783a907c6026c26d8e8e834f117c29d81f5282a02040d38269239e07cc1e4822b80ca08ac7ec901b1ee64d5c1748c1084d30464134810e834f14ec0fa83bf00ca158c29a8037034d158e7ec80810792426c0328f0b20364d5c13d816f2a124a9a29dc1f524ba505404083e90486458498e93b122e207c426e93a90bb204f464786c3217e0ec43d1826b04c619c417087e483eb3a6c0fa80811cea3b3c0ee853a895f5504aa841f589ba020422f8563155a16542b2822707560c74092829110a608f40fa8ef705a612bc05345658102117c2b18aad0ae600bc032938d094e035c9518e691cca39d47438ecf1d961a34229883b101a3d522b1c45f010219042b18dbd044e465c2b98e751d0e395c765820f254e202441c868d1d9d158e0408065077e39a47438ecf1cea395c01b81dd02de0bac13d81871cca20ec53d880d254e3b2a2afce4107661e8c235453b9d0e3adc7678e75080a153a236c461023a11b2292c44f26bd069e7ec8f0b1ee60bac80d413b8abe016a040c13b034e4cf419b907f0276069c99e8df70102505492e83372136167c64781eb0a32019415684070a4a364c28ec51d2035149699e859f191e07ac28c8525005a0354144864b036a0184012944702b62de2292c4072136019421e851d842658d228cc22918b9069e09d8e9b21ae147209dc641034e137499985df077e39d428c8037259e470474382270e7a0194292813b1cc914962ce810b05d6395c5cb93d5090e216c76541a78a763a6c6fb941524ba47c464795c5034d0d5622984f3021a14920d3ce9b282a14ec0d3835505fa043a0d3ce9b1bee069c11587751d3601947ec8f732136406c9ab91311eaa157e29088048a7714ec74d8df7282a497464785630c823a6c29d813d045637dca0a80610032159444286790892157c2b980651fb23c2c80d816f0dd9159607c81010236143c286822b1162157a2b1c3a901b63a3a2afc67527ca4eea2a2c03705d514ee74d8df701020efc7ec8f731e16426c80d8037147601ac22993ce8a6b1184282826a8a672dfc04742eb82de0ba410682cd00d60baa297ca3b1f8905f624789f500b620140be880888db1414961417d902605f2150c213206d04ee32091c10b3a106c150813b027e45b45ed846d1fa514762ef851981623ada150c59d08be3ef420d83e30022004c15086f125e21cbcb2344df88a6296a26ec1c30e0907c6029824322c24974a0a93a9159a0b240f844d3889e122a1e8d187235e224c1e885468973118414c86f90eda14e2258ca3b02163bb2040c081034d0f6e2308fe5024e12642518271083e35141ed92a4893359fc7f280d709461d9c9d1448b85d227e2237c46f25490dfe114837f004a4c62087c13d021d11d60a591fa88df07bc257429f852e0a7a236c5cb2b9d0dde02290fe84730ddc11c444788be465a21fc41f16c910f681b8f6310da3bfa21ac73d16b510ae06b835283b30a4c0ec924b27f9103603a80730a210fd602a807300550fc634e8995049106160f781850ef10fbe02a937503ad0f46214823512090f3e5ab8b530bea2d621e5c02b02eb120c03e412b80a6190496c8a5708f600c42d5845f0cf604ac0f782b910d605d497843c9a13e07747ec43c7854e0ac40fb8876878b09ac14688f682eb05d42b885d1261206da1d9c2b5159a26521adc0d706b50e7e20d905c873719144d64397808e2d7a1bfc28b024a511a1bdc49507c10de608b8113021a41d4a008f1686eb1d5c298436f845233621b6d2f10f2e1032164c46105910dae245810725260bb4174863e86d31e5c9d7435b894e576a1aac50f26590d4e1458125288e029c012848707a222fa1a7c4f32bb10d1e08d82f901f90d1624c8a5686870044a3e43418a762252165c64505950cf632195a086772254a584339836e0ae4984433788364cfa042c0850add0cd69b983de824309541499352823f11842518121023d0cce3b5853486632154451432f80d6041c047432b8f9e334a194c41b09d5) (ReplayFast.packedGroup 6 0x77c46a819105764b9c090c15b04c903d626e804500ee0a248ca80d7044a14cc016931d00ca2b0413980a5239e4c1c29180f504a615c4a85898712de1d543948951245903d626e8045051246541128533005a435c8c4843b0192235401582c10322100c1e7837680ef0114112853b008a089426e8121072203d4096805500ee076c11e40f5808a089498e806509ba03d426488850b022d8c4aa83b717224ea207ac225263a03d4442858116c637144aa83b7028a0daa07ac2250c82542caa780f50ac615d452640f5a642473c07a8b5103b6547431e44c9844a553c2bd84c91499160611288850aca0edc5b1457b844a553c2b191cf099301dc07d439182420114112931d00ca137433a93e5072206c4442812d1b8a2d8c1db8955275213249fd4121808a089498e80650c82137486b802d0a66028c08181190b02035c05484870b0a079c09081db232a542c98385710e7a1d54394869f12ba08d48a591052262102c2bd4585805a13740d7826504be006c1d8815b0add160602290d7044a028c08c810309ba14cc98e91890cea557ca0b81b108921cf40f08dc5024247c49288487260e4b9c0ad82f1058209842008403046a1a643f18eb700ca15ee73294b7169222348279051251e41622bac07701fd15c624b860c8adf4b9c4234567834609922b2c66b03422a3c0f78021035d158e64d8b7312562d82051c02d09ba14cc05180490dba47c2090c1e11b8a47c409044c9899205142ab45518de6250443781e710a5153e68f91cb1ad61edc68e454784824ea43c98ab4879f0f3c2a386032c29151e5ee85f917a513de01688ed09ed14ce0168019004a01c46e281af05120aec4239256819300b446a80c887b7011411283da81930aec8ca84c323e2032227bc02d288e505c05584d100920fea26cc1db04c90e4626c853309ed0c8e1c88c63064633541878ce68a6b0154039802d11aa09cc8f880a287e734ac1f98d870eee1efc6984533844a0aa41c1886f0a3b068c33a44f7844a19d49f28ef108de09920edc1e7232a076a11ec26504be0ec40ad815f047a465497382ba89b301dc112867527ca06c42378241027e4c9c9d4446f9b8a22142b34077844a0044012807700f606bc0db860d03ce3714423874e88db08942d481a3128209921c1c24107050e461c8937718c50e0e9d4838304b90f6e12093a907060982160c2c504820b02162d53b232a0fea139c07300aa0a3c14492ef11ba4fa48ca82530ce908ae205886c84134c84a8f82fc83e3052c3ce855a800320ec409800082e3090c236892527520e3c9fd4045808a3f640228e75008a002ca6e8ff6808b0114005908d001601147628045001622b40058045211a002c0228171223e07c4762417180163b14005904302e20194113931c82e3083c0b784532246077408b805b101a20ec9db81870b0a15cc13d90f720c23cc2022c17120263a6c809804481234bbc8f5404589ba19042e489950b62431c2ef8eb7008a100c48a92bd2bda512400b9195012245b49b194850cde18a20b8c20904e609a40b8420984e605c435b83da82e308ac74d817103ba13620b8c27309ba05c4162822b00ca237c732810b04323a1c766816f05d213e427b94db084e0824425884d1072209c23744f7901a201441d918708df590494985732506395a1b5d3fb275105c611581711d6d08ae13994dd079253740f9846104d6237c4858739045509ce139836b1d350fbe22f846f0ce50dae13983ef06d5136e0928dea87df083c80d436b84e6426c1f7845f04d613b401e827308a652946fb940924ba242c97e8c8f1ee608d4097901b021a28045a4805b1e160194402802f024a47c4143836a87df09cc1edc17120fd09ce0b884d903ba537475b8ecb197e137413983db1d9909ce229864109de09cc732810d00b62034405883b234e59042b9840f07dd09ce26e840f04e50fbe22f867309ee0f7a139c45f0c8201541f792d90ce60f8c1ef800d0de20ff42e792ee82e309cc1e483cd213e102c0b84273889e537426c81dd081609cc74344d9a9ba3b3a162c6b70c82095427f84d9058a007c2d385952566134c3ad9598858b095400f864108c24ea434e87970b9e0b1426944d984aa008400f864108c219cc3b6875b27e2134e38686ce88db090c13589250aa24ea21e8d37f007e0f42223d373172d0f6e470840f001a005c38443d1a32a45b438e927086d7461c6cd80a2839311dc84d8e4d213904ae10792a68243051497540c38226069a042c7530575020613d81110a65017682785471f41002e04083e90c82002c061836b1bee017423093bd04d6140c280860d06de01941ed846104d613b429a901b1e1641fc7b9821309a50176061800b06d637dc92e9415191e0ab404083e900ba08a41d482850392021404984db010f426c785907f08ee044c59a81a71ee6236c84e40858016030c1b58df7010204aa02ec0c300160dac6fb925d282a323c156808107d2019402e8093226202146c9909b20363dcc5de82130275021684d851d20fd017603280c300160dac6fb925d282a323c156805301020fa43208a57006216ac99f906325b2111c23d820b27ba0af426c8a8b010e04bc0a4813d00ba12c4096807d010a07545e78f5324c1030e04083e902420f6c0058e9b0242435c75b86411b7a01947438e570426030a0fac66708d9))) (q (ReplayFast.packedGroup 6 0x16a45608641053e110c00e860c80ef014c01e83cb04d501260ea802d01560124a2386dd238606bc00d92ba803b13142ab4015819201dc1f780c900ee0564096801501de007200ac077008a005404d91e7048a094a04dc0ff002a01dc0ac91e7008a2b043208df70b52032409692ef0506026c0b941598136011403b802d078e0564144828e82b3026c03b8045005a0f1c064801502ea3a6c8f3803d00c205640ae4175813601dc32080ff02e706ac191415d808a00b432085a9158219ac14182a303de10342b880a88137011456080150b5216ac382866f004601dc07f8e9b281208d404d40ff80ee054a064c641008a00542d48077019205cc6fb91e702ea25040cb8a2303aa03fc33581a10ea20a0c2b281ef035e23543ea860d00361a7c23d847f1696057427240ff808a03240b980150b5205d44a0864100ee37dc0cb81d52a9e06ac07f8a4d0ac6054a0eac0112af505d60b9801502ea396c0b5417580ee19040ba81ab9d3600f4030813d065505d603b80c902e905ce02281730512032403b802d078e0a3a0b9c0c900ee011401683c70c8205cc0cb81af004a006cb3680492576511a0cbc86b05b200a20bacb6302a505ce0228015019201dc01683c702e619040a9832b16c505ce2d48ac125de237429a40f987e61f7423b40c9808a00542d485ab00ee2b040cb81ab0cde1c1401180c923ce47ac07c8245005503e63208483018201f43068753055a0adc399942902e5032603b91e70192011400a85a914ea17cc03b866d1582190433785ab0e0a008c8f5829f0bd611dc0ef8b8c8193011403b80150b561c1474d9337285102463d58d6e80470154048401581f201dc011886b019246ec15c8045002a37dc320802905a63a6c0a9803d00c2221409e812d02ea2d8a0c2c1db00c903e603b802310d603248dd80151bee190401482d31d36054c01e8061027a04b4526832b055502e65a89216804701dc00e802300ee37dc32080b901b60612011c07701f20fbc07c8077002a01140ea8ef10ea206c433880231d35075607c8077002a0324320801d047a0ee416e831b03fe0d0c5264185847a0aec11584d50ea5056e320823d028204f49fd8b5113c21a7a07cc015093a05aa064c0c900ee190407c91c305be21ac158802881f301dc06480f902ba007207cc077019203e40ac801c81f301dc0ad8e9b0c821d5402280c9002a1d849b081b1041219c4560949f04d603e428886cd0579056e00a80c90c82514c339845f03aa1f94742818509ae1d4a064c2c50c82005403b80c902b605ac1c8812c82b71f541da8b5103ed0326162801500ee011432084790992056c77887d5074a49bc06444c9802a12760968077072111e6162801500ee0114320816b02c63bc43a887d503622d4434f867100462782162c077002a0b14096839107df056c00e439182d20d0e09e8e9a858b01dc00a86410ce6117ca29816b074a0ed40ea8095812a3a6a115c6dd05890756328822a830b1f843f28793243905d6029867102ea075207cc185027a09dc07c41858c821d843aa92ef04121c62011c05303de1904a428015008a2b041b5888500460d0caea818486871d841a1919b2342295a1a1c22b0d9e11fc23d84e4804704f4aa580f90a1a1cb413b802306850e0e060802a86d708f4abc432ba642547c8e7417582ea09aa178cb3105e235c43e68d2086372ae47a383cf22950c360e4907e861333841958cdc85e31f1c8e942e58f5a1f14691422b9c3238c46df8db300ca08ac71642ab950e2e045c4830d17050a3ea148e9a849b058c9cb816a848b00f474d40f58a12566200ac64100ee0054079c23d048903265a88b4b0d3d02661878ce4802b01dc00a801d92163a6a00ac04500ee091c064864101ea0a3c144809f0132005404a80f30ea61394124873f27521e2c00e9453106903cea9d82f10aa62d4204ad25d191d005602282470512465404f8095051e00b402a80f311aa005427e8675049220d439493a881eb011403b824701ae03d2123c2b1049903d603b8045055603d42678753048d03d603b80f504eb052474d417384921a7a07ac0c9008a01dc07a815b023205cc15c940b046a09d2160c31b0612332a0c8c699032211e42004173808a00b40da82e502e62b2474d42ab808a01dc07a80c9023200b432080a928fe0064038802905560b84160824902ae38ac9d442c1a36a08d403b827581360192139c7e50f164c5a126c2a703ee09d2123ca9324de4c1a064c641019208f403b8245aaf23a6a0efc52300c903d63208ac108be295c1f78673093a0644126869e819301dc07a8271008a0a2474d8641008a032403882bb048a174c34e40c980a600b446a8ac9019100a615c802903ed03d6320804500ee03d411e824681eb01dc022864104e60ae4032802d158219344a480d71a2e2d9ca2380a70a4600640128075260e473c0db81df01ea19c437882b583de1b3a139c045005a1c3c0da424785520ad40fb926f048e3a6a11ec38f07161a7a0efcb71076a2bbc014d17d00510646378920e81eb2a1c5c38b831712220c5c04077808a089403b819101ea0e0c2a3851c832301dc0228225263a11b40c841db822e044479a4191844a154433a40f580ee011426e82250a66035c144919501ea06440d181210ade097a0c8c4dd008a0a248ca80d7044a14cc01691890876) (q (ReplayFast.packedGroup 6 0x3bc32282290cea16a478d84450b2e16ac005964f0756025406380c9162a06b4142941f04a24654200848111a903be74d82290cf210ec33a85a90b2e16ac005964f075602540638852812b0eac33a82a90e3e063c12e951101de0d741f982f70129063e15482b707560e14903836107e6046c04a40c78326079c8b78dc5034a031c5b6407980f228ec7994175a23e157489040678bbe019a041c5df010505ce22881a882e311440de40c5823203120aec46714d102fe23380be802b004400a415b8f8e0b920acc44f29fd055e229830a828b14241b4412188a20d3a07dc50306e903d632480f481f3165c19e40c18a7a0aca05fc3bf112d02de22986068147102c507409188a609ba043c0bf02ad01e60868a3b1dd5011603a849704a602a2007c6bd0d861de2005c00b001e42340228225263a002c0078ec480ef27541c286a080930ecc9fd402989762b5a00ac4810029008e201933f012500862f98048802b031c265400f808a003c86380150e0a460432085c9132a16c42cf8efd15824fec2fd87d52be209cc0f581b9098e2db200ac00f0c8201142cf90e50b92404c1f881e321a1003e00a800f04aa479c00a800f04aa007c230804515824624a3584dd0b521d6c269400f802a1184022864100520dbc1649189001e008415382af0771008602280150c82118456080210eda1d6c92488e900461b3a010c015005211840229189001e2b041f787fa801f005423080450052462400782a9055e0a3a007c045005200542309189059219041b788df001e0a9c15882470d8207dc33980651c6212c4043852d079d003e02280290122005423091890592237c320800f03360ae40ce818f1fca01dc926815700f23a2c0b493fb24825622007c01500521904230800f0eda19ca007c0450c820dbc56088e922d2003c010877d036a0a549b08a7102d1024600a864108c219da014c0450b5600543828029008a16a456088e9010f479c8b44029808a16a42308ac10c8251ac26e875b249223a43068023935a007c9a4401d9ad602446b64015808a00541148641005219dc0228029003a008c6fb83c51d3500a60228015005200746fb8023086e08a456086750ede1d7436784c5010d00a60228023003a37dc01487970c1a131421b808784ea155a014c4370c822d445bd869f275e278200ec0150046190426e8045158200a4148918928d618342d4801d098a141c14f823d0aaa007c00b848503220eac0a28dc5162900a60228023002a137421b8229158200a433a88e70ede1d7436784c50ea6155c0f8927c805319041148ac10b5219ac01488a121ce0be43334029886e00a45a88b7b0aaa08f4879953a80530eac3ce879701de0c0c36781a306c213140908556804700540148df70046021c1d49428810f3a6c014c02307560052011c045002a08a40148023010e4d3c23b4087808a005411480290c8219dc0118045002a08a4014934f0c8216ac05b80a30eba06841e381d90c1a47ac24188d51d3600f41b58253010e47c40ae40b7808a008c00a822900524d3c051875d03420f1c30681d923d611fc23d8403016e0b8c27140a38052011400a822927f9025604a80f28047011456084dd005246242d48023002a0a44306946b04524d3c0b890d701460254079807509ba011411483db04ca03046e28443098e37ba079d13d1d6e3cfc59a8faa8147028c02284dd0052462400a82910c1a1fdc8f5848301831374022822907b6136205bc40309c1028e022802923120054114934f009325fc1324029808a0054114864100521d74335876900920d2c12781b116a21a7c16c825703ed012600a80290ed2190402493fb06d60f6c74d40858e7e28640d84049802a00a43b786410eba011456080851bee1b3c33584370452012403c81b1268248ac1ab84bd07f657bc2424049802a00a43b7875d008a2b0402480851bee1b3c3b4866b08be14648db815b249a12f44bc8403010d02568a5840b2209021632080290d3e00543b4866b008a239c46882431daa153c765855d1d9901f609e80fa80f321ac15c81f722fa0714351402ba136157484e4029808a0054320802904e20a140158a2307560252015c045002a08a433a8029035a066414282710876028c07c807d0f161e4c3069195005601e4240808480fb190400a80450452012433a8029050a06640d680a301f209c456089d50e7e0d8408d80f3087646543d1802b0d8a030419f807d016e139207cc7e10e7e03e2051c045002a08a433a85670053011400a82290c82028c6fb8159032e21ac014835d05c203e43f289d482b300540518df702b20e841d4809482b3011400a822903aa19d42d4843715820d740ac817307ee1f843f2827d23e905ce22f8159002a0114114835d0146190402489d516a21a7c114835d070a100c043824882b30054022822906ca046c1ae815910f21f820acc6dd002a0114114835d0092028c320845f13aa1a7c114835d070a0924043957720fd03fe6b78d6d0f623472051c045014607840f38015045219d40c981a509ba190421d83ab01de1a7c4238281016e05a2077c3ab06ba0e2439a80c9875612ba051c0452b1e005204dd19527220aea024c015024a012400a8045051608a433584f68093190400a8045051608a467683650136065c024409b802a0114114828b06ca0d8c1be80a2803b) (ReplayFast.packedGroup 6 0x84c0d088050fda36742768f7303ae588c32282fd070a50220d0c44f00b6042cb1b40d5889e00f423487a900165534a5295492812242c1d887a5046a04bc0d0933d26c655740d18f6324723bfc09380d502d5068e227846100a62d247ab80f309da075c334871d07e506868298b491f490676152800b01de047c04a40f3889e0ef4ab38f4280bb03cc032805d019a010c06087a9033a08e40e4419d877a01940ce844f08d24cf47348e4d223e413c7fd8407006e05bc1ee8fa1034213b499681db00b62034402884f11263f2496241a18c76240c8768685067503ce060913100ba03341de82a5008603cc0cb901b213644c4846944d110e13bc8768895077a11a42c48037258a030c3428f0b1e86035c1a98fd8832f0c7411f823b044e518a02ec19700ca030406683bd00861ea40ce805d04720c3202ec44f00ca529499e8e692812077c02d8e4d046a0174402419d8d5244dc0cdc6d920a5065e02186a90182066c152802b0aba065c89b419b819a03040219131007a0ef4152878301e6065c80d909b09de0ef4234863b113e231c2a584152715065eaa6822726c503ce35484690016025489b9053063a041c27782351e86374a066c2a500861e0c06087a9001641fc079933d206e3fb40c880ef00ca0a8402fc0cd21ee0efc7f6938d00be3c9c0008f8e819b0194a52940912163e3c10182352a4604bc17d810b019a049c5ce4191a67a3fb481b846921f613bc0c890f7077e065c0ccc6d900c9065e81b831d226208d47a14191a06e5534a52940903da3e3c11a83a700ca44c45a440ad8f4a548ca0940a385ea32d2021c0c100160a9488190a320ae028c0328043200608340568191077a000402f8fa88087019400591030182415c3d48225267a45242278213081602b423082f500863cf445281271f520ba45a4810b16c208d417d920c80871ea408885250ae619d4021839c8147002c06090572206089c077831d226208ec11f81072006071c0b780a328c64522083c31d047e08ec8798c8e800309ec10684f9059a0ba408392931052000441240c5823203140b0411f82521dcc230934b0625030674d80c10f520a940108eb71cea3b3400580ef00ca11843d482a500423b4c3c1811f1cae09ec08881991cca4f7c77a81968333002c76983dd1d0d065e08e850509722e2a0c8d38d1e790406a28879f1dea4de2077c4610ee604a4113954f0a6d031e10c8e4881833b3476584ef1d6e0ef489887a9054a00840058e7501563b4c0328469063a08d47a18e86815b031c89d40ab8432393204ac095213d026652b92db0e564b4a03acd1f0a9e01d43e787bd1b1101d62a78d1f1a5a1ed4694402180423a6a022c1271fca035c144824c80871b9c04240218016011477a80ad020203043b98065005a049c00580ad044a3b5401090ef01ae3842010c02d0eda1d6c1128021032e183404c81271c2201d424d80430155026613281a301310306022800b015a04043b98065277a1db43ad8461044a3bd476a80c10cee021422286430336064477881b1282e07848b7819901de22a41bb40ef81de107a0c8c2650132079c43740c1801601140568101277a3b543b980650eda089477a81a10b2e0084236819701320ec40d587730eb607d475b85730ee601943b6875b00163b3c258840b0a4a084c8288e91033a0302056c2250b3e07a49b193d32c7e563c12f92e10159040611280450202295c96d872b25e504060d280450202002c0c883ab00ca3adc1de8e871d9a3b2c36c8ed28323089489893e504c208d40c88065264a06a2080c225034a4f94022810107560e8c77881b11daa11bc0d64101808a002c11281a527ca098413281e103ce3b541288385071606b408080fd0022009443781b681fb046c07e41ad9d6e3b3c73281ad021a549a0d6c40b1d9a395c0d38eca835716e48b7897683531dfc7328b491d0d06962d58573001644c475b8ecf08160ef41ea88871d0e3b347658d971da506763068597083e26b499484bd02be13920ccc403004606641fc419b8eda1dcc1f591d1070e0c440bc4199897a05e204cc39d1a3e02620cbc7730eb607d48e8409986120b0404c419397ba1ed45f0419181ae0dfa0c7d13b0aba450a079d0ff0d52440a077c5d71baa1002063ce4d2285011602290e51d35022623084410a0614043068672808b3a6c02282250cea118433c86450b2e553cafa40459d363b540228089044a19d42d5800b0b5217ccad680c700460dda063c2250cea16ac20f800b0046031c3548ed2818f35346a887ab1a9d02260778088812b1aa485140899d36022400582612a460fcc76a40898cea16a40108e9a808b03bc33a85970112025400580452376542c1d180c6808b3a6c04483b107464654a8586750b52165caa7800b2b5a025407981ad0332250402183f5008a3c6c90a40f381120ec41d191952a1619d42cb800b012a075412f941f16da0ff4261840303ca00b433a85ab00ca073475b4089811203be1128e9a81931e943cf82a90d761c7a044ce9b0cea16a42cb80950016542c13281e71432022406382b701920fcc903826081932ae4191838504c1025611486750b2e0254a4a8129073630e204ac0c91d3608a433a800b0b5216acb2783ab012602543d280ef1432068c1f98365023603ca077c3ab10a50326114954f01921184a9940c99d36))))) (q (q (q (ReplayFast.packedGroup 6 0x47040e1801d8c86191418040118006003c54080030386003c00587a90182167422f801d0f0600842ae83371f7a106c83280571ff64bd425283e3030a0a6479a806523821de4008827b1d961cb43978b8b040e04b2010c003001e00743c1800b0f5203042ce80211ad22bdc0218227044a019403a82592a0a312466f81831ff61b647e340758f5201d469186e72a1a1de466f872f060e3412021c00f0006002c3d4801d0f06117c02183371cd2015e0e18488803b070c00e8ff28043439433a822700ca00743c18d6f1ad235d405687bf0e9209646b98ffb189254340c18cde803b002c079913a801f000c3d4800b001e0254010801d0f06015c77a93bd03e60f2462d405780161ea404a80c90006117c077879f0e664132010c00b001e025400e87830056032200ec00b2146003e00187a90016003c0108783003a3bd43b9876d00ca015c112866d25060a6404c86a919c635fc055818318b60e4c12c807481573f1c493856d1fed02666e990531e7229ec13d8fa51492000202bc00300ae1dcc032876d00161ea477a80ab0ea20e749de95051bda1aa46718327061e064c96e8d0e80af1dcc032876d00161ea477a80030386193406486a900ae0894336817b25063ce414c8f4880af117c06a8ded00850086001800f001600743b9876d00ca4ef453d938d20063ea479e829904f6415c8e8800105d2288200ec003001e070c24f80fe801f000c0e1845f0f52002c0108783003a3bd402b855d226e0a4c2df86a91ff6026411387fd001e039c03a81dd04b2316a04cccb5020202aa02bc00b0f52007477a80210f06032457b86a9226e015c113819b00c9015e00587a91dea000c22f80430156015c5e6835100ca02646f6401d8042000c0e1801d0aba44dc354904f1d9603342b68174803b00843c180030016032400e86a9044e44dc03290530e922bc436c40218006117c3d4800b2276063c07982f5003a02ac3a8839d00160084801810187562c2a055c7a9015601d2010c00303861ea40108107013103ce229800b044e089403280c72005035622f85ab068a3aaa00ec6750b4e117c3d482f501e603542f9801c81e719d42d3845f0f520bd408080ad0be603ca077c7a91b161f243e08d2d01de3622080c45f0f520bd433a80ad1aea169c3df85f31ae503fe22f94af1b6103ce3d687b31ae103be5b585f30b4e36c2064c7a91ade56b477a80c881cf1b9c15a40d58f5203fc064c0c905e1031627c848a8183514477a91c0815b056c6628d2081570e4c13240a38426039a044c4610ee6089c6de954f058d017e2b983d680870bd465240278d16152a001c043213a010c005914321fa009c23080c101de414447e907504263e8c227810b07ba0d245a4805b1ffa000c11a8805267a5024449913f012622bc89040278086030402f90fd226a022483a813d294a4144013821325223cdc06b80c4811338bc84e813d07560c7480b94d91d1d017e02180c121fa3e8c89a805f20ea002c8a1848d20a1017e89a844b021a427400591431c5e0c740839051046a39c47fe405d82de083ca3082048087017c00587a90182010c3c1805d015641fc044844f077a028c0cf8064814711843b98129014613b429b40a3a0364234152800b21da23bc632811f030102260d08461054a1dcc09480891ee6141429b4089a0361dcc230846909f203cc7ec80890a6d017e060800b0f52010c3c1805d015603bc03282a508c223f40518191267a11a402f844f2aba03548218f631f8e101c7aa880511264e3405694231ade3bfc2a1923881ab030400580ab01de01943d480430f060174152846111fa028c0c8933d2aba017c22784690c7606941ee8f9b0356101c22783bd0016016c40280ad11261fb46b7853f2845028e3d4803d2a9a5024aa483b12a46035202fc00b015603bc03280c108c2017402187830f5240dc15080a3044a017c7f640ab820202ac84d802b00ba010c060901b09de41fc225908d08d21e0c31d90ed118e23bc2a694b90d1d064620f80931aa24a2cad68ef5169d02ae0608043054a04040c89131032e01940ce904f2086055c05588b91f8e224c99e895920a506761de84690db2084c88f80370ada44dc99e8ffb07ba3e8409e819d09da4cb40ed805b279e2034034884f1f81067609e93c91e85065e0608043054a040402e87830f52002c18e81972a46107c0498d50832343dc0c890370ada43fa080c05d054a010c3c180c1007a0334015909b09de23cc31d901a819b00f43c187a900165534a52954907621e9406680d59a5a01948e78d0f00ea0c1c16b8ce2819b0ec41d382e100e901760608043019a017406a819d00ca0ef43c187a90016113c080819fa036423423480530c76084c0cf811d2b9204f44529623004a0054785937b0222016c5e08b47125e20120cfc2130c763dcc0cf84f903450406227806508c2010c3548469018223f4080905320863d8c99e840709f2042c7e38315100a536a080c0c108c223f403280430d521e0c3d48101267a0194109844f034a0f747cd84070352016c0d5d38d096106a64068805109e224c7e494d2834b084c31d8ff71eae13e417481a3821606ea080c21308c2002c326841f0126068c112817b02020f747d2811d114a59d45d741a385ea322206ac19d00ca1aa415280d50343113c0328461077a11a4029901b0c76) (q (ReplayFast.packedGroup 6 0x114c40888151026461c40588bd252a33ac9534173822e05ca147c21d0afe0a3c02d42d389f20ba431d8213200e03aa090c24723520482166c113021a3bb20b9c173048d0a5e029839683b344942ff905482c3114c9ed40b9823e0582017c4a701ae00bc4b1841b03b215e427184c1094e00bc06b89632b4a4e948328437104211d43cb80b88527117424f935303720a4c14b42c98e8a2d6a158c02d07ce12fc06b9359257246fc2748d9909522894158871b045e0212145c00b220101167f2938d0516011214cc299005507ae82c88b90f5d05c60f58170858f171497742c58816101c89742c1823e47a2153c635042e0a9a15ec21302b10ae622a804e856b190434d89952a6d0ace3d4802a8563003400c84db232901ee0a082a500f50abe8a9824085571aac418426fa39249b2120c45d00aa4f8c024864704dd05ce8d4817281a30eac11180d1048102f61d58223017a0902154c125284d02468f4809102a50a9e355961e85470bac03242658d561f42024c0550a0a075a00fc6410092157c114801e832b06540eb424184c209941208dc48093012423542a188b239aa14fc2e900c908463858c60838715fc108868c813b070c04e42998d56427a14acfb712b23e7a148d15712b244aa147d18500990a2610f8064850b15fc0ee8ab082fb114c0be4077a30201da040c2190101060e2298182832748d40c940ada50202b2051c10b0145070621181c0801f14f400740298a0e00a2122c245269d007e12293fc802b007c00a42838df6002a135c24504d5099e122826685033c94005427da316002a13ac41b05fd09ce1538b7884df12ac4c7425f877a0b5212ecef50f3e1ccc29842598cca059a12bc50f068d01ee285807b21cd094e3f18ccf0fc90946353815a849f114c9dc4185830a536c032424da0aa018c81b41bb88aa06ea124d0ff00c6451a123c21f29f1091622d800a8137099404d826083ef11840fb41ff876e07fa11ec38d16f508ee250959c841b2dec1064233843e49aa115c83d118108362ac855b0a0e14240d142098f062c8a076c2e901d9081e00695f6831b1c8c2c992f0810f1e1c0c64025824e475c25180d7271a00b44c980a502c6248c0128381010d080e030800d0e2902ee09482270ee65544a6680bb24f107fe9e193c704c20e540b341f78ece3f2c33c954f0a6215a41cd41f5847e504a0f7c1270946035c7f284eb278e1cfa0f5c2e9042a10a20f2c8bb09e62bfc9d941db844a07a49be859f2455076638e832883ab28d457141cd82524dc20e4c177271906f62b9849f28d906d60da8f548377087cb2e41b9893e11749a88fc313b906de0948b06836b463c7ce41b189f202fa0d7d28b06b902662078098835b109c0ae41aba3921e920d4cf1b0cf506968738802834700c4a3792a1099a0f8a0d0c41b10420f7a0cfca3b1dc9041e2078106833b117c32292f50669060e08684f30c76084c17494871c09005e0c18016832f117c7de91b307bd005e00b819683372dbc207837a832f103c47084bf2572003402091b10bae0f8c3618437136215540a587a11b324f74590409ba392218a039c073018d005e20888e1097e010400b814b2912026a0c9c3ab027a3a3c80b93dd2a92006487a4191881e520a0c7c76927f1005e47084bf1362003400b8a9b0b0d030624394370cc501ee1a3807b2542088c28580c10c0a439a0c1c40f0dba12fc95c81f10b9e4f741b689f0813b172404e899507a105ee73181091ca901de2e4937f07a243ac00c824100ee26543508441292105c610a817082eb11744194165a7262014a7d408b84f60444045415b82261d14953961f101610c4692413f890e0562022c0452719047e1d483a10575041e1fd94d507050406946869081ff05046ee40fd8afa1492073c4f32849035606a90c502163e4206ac117175100ae01590a0815b103c092802f01ae0d6c2538b1907ca13ac00c929b07f900ae0738477213a152474d907f01fa0ebc6d58f0b08aa1374277811301fe106c7f78af5015a040406a908d0056582a080c455100a22e4a7c8529043a121c9898fd881ab11941df84ef01a903fe2778455213e03fc8518adf211a103c86740ff875e36ac785845509ba0b6c097813d1ee658cc91c40fd8042426a073c477213a152407e907f23d2054c26e8e9b23ce29ec7b984f90216039ca7c908d100a242c01e9187025e4c6c9a28f0b00d200bc93d9283095a589c48f856b26cd039e23283bf08aa039c0a940fd82a6137483f909b08aa1d3408b91e901fa3a6c02d88051016469c26f84870e46106c18b82331fb2494c78582bd04f6538485189d92b7103f68f481532136045c3a6845509ba427c74d805b01e6201440590a3234e50a426f8487057a036c01792a31ee6148480d40f38d4a5232077c4092845039e27c810b10ce406a06ad3932035034e2e38624819b04640b140c98fc64c3c1c78164818f049458c404b82520ebc025934728cd012e3b5804a818304fc17b80fc815b1cf43a68af5075e0192055c78f0fc5005601280148133249c8d992b480eb10549654043882a034c26194928057106c38b8ae3257a172400684bd0c4a15e4a32882080431dac529401188a6031a007c003001e2a04008802b00421cf40088003001e426c277804304161674832858b1e15010e001800f03863fca010c003001e) (ReplayFast.packedGroup 6 0x440c87b90fb1e4e3fb47c78345206d06860d981a509d5020e0d9802900a6020c20d84eb038a068428481d7275d071606d841b0052052421b8b7b29e21e349ee8b5f104207140e8862a810706cc04a8135025a019c0a4801b03e6081c21b94f1028a13ac06d93dd16be07440414207825a019c04a81b3026a12fc0a4801b028a07cc1ef94d117b2427a0d9c1350292135ca554135829252ac0a4855b0f2a04d2096c1491b8e52ac0968d27071a06cc2ad412d829241bc16740678292019c09682a5295606cc0d2d4f1034906ce26a94a2834b052409ad06f27b904b6033812d02920a94099c4d1295504b60338149003604b452b8029097e1c8c0998135041a1e349508aa5028b1354a554135a4aa38dc6df8e2d1c4a38cc9d08e30826704b40a4802900623d04a40878d054a4a82096c095025a13ec099412da92e04b2099ce1909ea41fa096d131279600f400c80670966006c15284f5034a41fc84d80b59ee6428c846901b2ade13cc25b8da6815f4f7456d4067812a019c9e54095854a13d2033c1490ab61e5400d8dc70076092a00dc2a50292019c4e1813500364f2c01c803b0032025410687970f3a0aec099812c812b02bc3cb81452762002c19d822d016a0252099c50b1d0102d603393cb005202d413a4095879207cc04a40af8292019c9e593b10cfe14f49d78b7b0a12141c099800b016a09d4057414580ce4f2c9d8867f029214f459592110f221424283800b054a02d413a820d015d006e103843700ce117c22b93cb0076006c0068019276219fc0a4853d0052051415280d7005e031c23a80af045e4a840d9420780ce4ec433f81490a7a0a34099800b00520a9425380d7274a51bc05741339342019a04ac09508ed019e033800b0265019e91e81352796003400c814900ce0694152942901b6058c0b495e5075248ea0fdc6352c3904ce9d8813280cf05242ab84cf099a4f2c01d8475007211cc13593b109f6386415d93af007a05246e391b70d32019c31690fe826b4ec4029825523ca13ec09a907e83e328ec1668f3483670ce40d940af845a3efc0574135854a0524014805309fe3d0422e813503f6081a09ac05309fe127c98092190dde520205ac039001a00640a480db016a04d414b40b58f3a07c45bd84d5016904d69d88df6815f0f240f98be9182e2ccc05780950ac22334518882d0f1204e409a8c2106e6037460883671639025604a8c1c84eb006c00688210af245fc13a437b88a6115489c4369a28a11dc79289c322c6018c889434b9e4a4512163d0f504950ad61d48daa85070ebc6d54267a9c6028a122c2670ede0b1c15a41558f4205541a540d981b2238a00fc245003e0a0a1abc2171cfd0cf622b8e9683ff3c941ab8473076e100c2388453167210dc22b8ebf243e104c1b48eb5067a3b0456f81ff09de1e0475d851f0fc50cf61db833d1d6a0efc2298b4d1d7613bc232837582ca3a0a188d18306210cf6081833d02d50d5e1528f2506ae11cc23884030892115c1ba8b390aba3afc90f8ebb0e8a0da4355837b017a3a0c119837929e90dee75f8e73050a3a0a1abcf2506ae270c90f837706a3018c1a84377a9e63ad21abcf2506ea3c944e18a431d7e3b041ab82171d050dd677189c300c63b0a1b7d21f1d410db605f8e7e86d72b7c75a43698806105c46c430f8b4a00c4988414381ae391426e806503be086c1b483b702d204bc0a38143061e0dac1b2828f22450dae0bb8fa922920be402d857f101a201441d91872c0606221b4d15122520d9631983bf23190d8e75b819b80c63a6a0c9c51308a61a9407980651b56064c798819b1f3601e4404923915ce204c097851b25110d761a983b70612094c2c690fd0e524fcc130839f08c5066e229805b03260b32043c40f03364dca040c27b010e02021abc6330e8a1a9c229869315ce239428a942486a73b348a0806309f50cae174832a86a32ce42058edc869f4fcc3d3834b871a48321a4c00b1da50d1e9d28ecf26de3e247624345877e119c41743438d9252a21a0c1030f5d0cfe22880072b710cf608980d71ca90b5e10982d6867758cc850433586e20192195c6350d9613cc4f54329812610fa193c007085a03a2179c5ad07b20bca191d147224650948a44083810618b484f4095812a002c84f831b8d5642820c5c63502de062a096c0db02d2058c1d4812c862b209c40594f8820f00f408343138c6650943f683bd1d690c4610d9404861f0edc1298908861b1134a16857d080a4e7a019d3bd08c24b7c019800286171b2435e8597167507fe31986a502b9075e284873103ad06be0568064831f0edc9e181ff025a383c0c787692a2206ba17dc63305f5094e38b83b704a50c261db8fee814b029405380712cdd0c1e4fe806486070194096827b245e058a158c4132571052e2538446813f1074a51841d097e26c439b84bf07fe0c0a020c4bf01ae13a49ac91bf007e0104158926f0296027cae8873e860736648f896048603428c84f92e31fb10bfe1ad806485fb13bc806423b890e577207dc0fb04761b3a17dc6a724e50be68a481dd20050bde24a902885eb0cdc73442f1a1420cdc7ec42eb88ba51e424f85730b22168480a866285cb386487d8f8f08c204749f180490926190c2cd42e3883a445216ec6330d4a2b4216cd42d080a0d0216bc065043e415216ac4f30226))) (q (ReplayFast.packedGroup 6 0x4b542ce8fbd003a39d472b8487022602ac76a801100ca015c74d40ab88a6144c4fe8673086a0612051c7171fde4c3c05593f302d1027e0498e9b01260f3403d80830a7a000c76a83bd00ce16343b48065012b1b6474340939d6601ea041c07b002e3c94766407b9d463b4490f8edd026e3afc4e18ed080cf3b4c0338f251dc1019e752806700c63b02033c9c31da500fe01f92ad027a0464101942880ab0ad4a1440418bb6584c668403f821e50ac09e936c805f085c2bf954529f500a6185831e8037113c02d8b49101a201411a884f230e099a00bc01b007e005c22d8055005e00a474b8eb31d42102c0338e5301ca221c4498281294201047524067807e0a0400d802f002e019c2098e9900522a7c73084f3007e3acc750845306da3a92033c03f2316005a020c9591d3100fe00d802f00ce398402a8e971d460a9400b802901263a64086803f1ca6027c041840b008100fe00d802f01263a6400b8413237e00fc15881d300ce398402a8e97005201ec205836e80f73a8c152807b05822cd2049c02f0036015474b8407010700bc00d8ea30052005c02a8e9700ce39841ab807b821a3a8c07e836e80cf00a4017801b1d46114402a8e97153e394c2478067254e20244458e9321ba3a62033c01b005e0d5a020c0d7002e0a9402a802f097e0ac42099359237e13a424384a903a62a4c47c8a250082374a02ac9c3002d00be00b921f002e270c00d80171e4a0d44014802f0a7a3af475483791d7e03cc76080551cc62a7c94f8e551d860a9c7414055802e3c9400d8ebf005207fc090402f8036005c79289c3243e0d441bb80290036005c4e183ab01fe3c9490f83511cc613cc2d18e5500d605ec75e8ebf08a60a941df803715be3b0405e8e73279e3a0a00bc01b1d36006c7438da30052019c0178e6500aa2a7c72b801705ee01ec7628ecf01063b4422f83490596256480588950346201c0958e748107006c0178e6500f63b3c6d18067002e3b140148a9f1cae044c74394fb054e201476a8893253e2564769407b803600bc732850b00aa019c6d1807b003a4b6203dc01b1b46019c00b8ec5006e0efc014802f1cca2a7c72b81130282142c2298e871da2085ca7d880d109e01ec1738e7480f7006c7438029005e399454f8e5702263b44a7d880d155205040338da30a2601ec187839f00ca1dec5bd8ed509224c8476980f5031900be033801b0052114c7438da3021a13cc0178e5700d6005c0418ec51d9e0efc01b841b279e39d499f839f0e463b4476a8487059253ea041c06b005213cc00d810d08a63a1c6d180171d8a0efc01b80bf279e0d247698e751da2085c1538a011daa04bc3c8820c805f00a4279801b021a019c2298e871b4600bc7678017094e3b1405f83491da253ec40688051076213c8c381c302e239d4aee8064805f019c01484f3003604342298e871b46005c017906b1d8a3b4c76883bf08ce0592033c01b1d0e00a475b80631da20d240338e65091a01941d58dab00363a1c75b80631da20d2401480671cca123403283ab021a0ef472b806b166a102c2038ecf1d8a076c9be8e75006a083c0be40678036018c768834900522a7c7498e571d8a00dc16c80b08053024c04a82a500ce00a400d8e9b01063b4409b8eb726aa05d472b8065022206ec4068805109e461c0518ed304823c7c74380f71cc9028e00d80831da2019c0148e9b012a04dc75b817500ca4d5472b81bb100a224c4ac936b1d89020e00d809500ce13fc0149497265e391c243810300ca3a1c04182131d6e102c0ac409580ce13fc014801b012a024c7688e9b06923b3c9978e470ece0c6408e806521ca3a1c75b8e6507ba39d204ac2a500ce00a400d80931d363b3c03183091d6e1e340dc4093a3ca019e00d8ecb1e4a006c76c801b1d3a006c765803380c611c422b8eb88053006c0148ecb1e4a006c0148ed900663ae40318e9c8067006c01489c31d9500a68f2801b1daa3a1c03380291da2391c230806501063adc0198e65153e4f8c7498e57090e3b140888407057900ce00d80831d6e113c7438e4700ca084c08583dd00b639d474d880d100a213c8c38893014604bc33f8da30066372476789591d89020e00d8e8714f6399400d93551cae391c0328da3002e4ef47628e75077e1512014c01b1d0e019c76a8e9b00c600a475b406780363b541a48ed31da218d40338e5726aa3adc031804480cf006c1b1801b1b46117424f8293039a3b3c13280648053006c22e9355093e395c0e683348037025400d8dc70292020c11e847080370254014801b0f36020a00dc01b0052019c0aa40298036072c0a4855b097e4ebc276832116f6025401482a500ce426c23b90a3211a024c7ec80b521421144a1288e5043a1a4a05ac01b03960254152802902922dec9d784410a12156c25984bf21360c847b9908d006e024c7ec80b520fe0efc0a581f11e16114c03593cf203502d684690a309f655bc225948b06022254458810d100e4fbc33b4093896614240d1907f089602d2033c2a500cd020e00d814920de037a033c135029204cc04a8135097e04b403387a9029214f40d9808301e20f240f9841f012630ec5f58c331862158446788cd122620b4a3a829b053a04e2078c135029205140418095026a12fc014812d00ce006c96581a10a1613fc21b81a513fa03c20d2c4fb2202) (q (ReplayFast.packedGroup 6 0x17c01280330026487c14083511ca60d44089848f09de112c7508e991d4610142be80fd08ca193c12f40738026487c74f802106a1017ea798012804b009402f8ed700db487c009405f8026017c209803304fa01340128eb9026e3a7202fc04d004a3ae4763805f004251dc74e405f804a3b1c0268eb901623a72026c013082e4fd400940338066004a012d1e50025008600982810065004e00b80211d9a004c0078ed4802701cc76580211d36009472b876708c24f7c51d8013090e368c24f80891ffe2d1475b806d00bd004e0398ecb004249e403280251cae026c009402580e60094765401380e63b2c010846127c6399493c806500263b4c7668e871df2031473a844f14ae3ada010ced106c63b44010806500ee004c769821f00e63b2c22e84550c663b346d193e31cca042c123880d100a2aa494e8ec505d6249c7678573009901de039849f1d9500860398ecb02520ccc0098ed31d9a3b543c18ed10d4e01cc765812908ba368c529849f063e29ec12e875f0d9251bc73a8be1068e39da009ce9b0042395c0098ed500163b4403b8e751d0e085cad180731d96368c03181271d6e117482f8f1d095a4a0ca2f8ecf0b32399435588e90a721cf41088ae70216019203bc0211cae01cc0e48eca8043002c7688ecd00e63b2c0108ecf1d0e18d410b8e9b010201dc53d8eb680ef002c6d18a4300ee3b12040c00b1da211540398ecb1cca013c402929d1d8a018c0ea8eb68043002c768845500263b5435580211cea3a1c025c57f0456070a010c00b1da20d8c0058ed100263b54355845500e63b2c78e8e9b2b463a1c3e8821700ca0eac1118129004223ac8dc8a7b0571008635585df0cbe19842b9873d010a0d844ea892880273a6c0398ecb00163b4422a8ecd1b46018c75b8013123e008472b8e8700ca08cc0628a7b1cc9004e0398ecb00263b3c0058ed100c63adc1db8e7503ba15fc025826f00ca020472b812728be09649e34081862206ea009c00b05663b440398ecb1b46018c75b845d06121c5c20d849f0f2613ac1f093dd001a004c5ea40739d363a1c0458eb7010601cc040835b1cad020603d800b1da2114431a80171d9a023c4028afb1d8a202c8d3880d1552022c75b80730062085c0408ed509de020c1d78da30226103ca73873d018214a2047c07300f6002c76882170106368c95380d11cad01ce03d800b1da2085c0458eb7002e3b3473a808f29f24a9c039408f80f6002c768863501163adc228880d100a20ec57d81c31d8a0274767408b80f6002c639408380ca020c73a8e9b00f6005c766800b1da21d34127811700c62034402880b1d6e2aa441d884f234e137c2438e8700f6002c768821b0e9a114431a828503162bec767857325623b12041c0171d9a01ec0058ed100ca1d3422880831cae04547438635042a3a6cb2e8063101a20144058eb715522bec8d386631d8a137c2b9840f25a1020e0328e8700f6002c7688e9b022e018ca7d8eb7101a2014a2c884f230e05c473240818102399400b8ecd0aba01ec0058ed10e8a043499888c32372022a040c0811d6e020ca2c8e568107005c766855d09de01ec0058ed10e8a59942c5408180f6002c0cd8ed080cf005c75d40339e4a487c019807b0102019c4e18083012604dc0478ebe81273b240588ebc811f115400b8067026e3ad475d836b004a256416e84f91caa22547618e63100e0a840dd8ea881073a847518e991b2a3a5a019c07b0065020687080339db200cc74e407b810201ec00b80831d76270c766408d842e07ea041c063002e3a7a040c06700f602042778453010602344e1921f1d7a53cc1b5408d9d6e022c0898073822e043472b806500e63992045d4fb1d0d020e040808309de18cc229880d100a20244058aa9284a260c19f8813234e024c7628eb7081e027c76a808d00ca045c3a680f30a523b3c243839f062e494c73a8e570196022a046c0811d6e3b142778ed5075a0c146d08da507820f0c0568e57022602d439e874b0e8216344808ecf10b221f473c839914fa146c047808d058609fa05ac0ad1cae044c2078da30c66114c2948487016a1a9476787170b1a13843b28759097a1b3c41080d2816b196c5738573043a2a9473a409f8e8a1a9c8f08e868127270c402846909de114ca79831281073a6c74b841711e2394c0898083101a2aa420c8ea11cf239bc923857306ae0132041ce9b11e2394c1ab92a68103114c1de95b9110e46b4031832c80f701ec792808308a6020476a809300ca045c0ab88c32372016c04dc2131d0d024e0408ed501263b3c041807b00ce026c04f933f081e3a1c2b68ec4813f019c03d80830126020404d8ecf1daa39d404f840325aa395c74386a9041e4a9c406883b11ea1a342f28c64813f01ec033808301263b3c040809b1cea3a6c11381dd1daa1e0c29e8e870ada083c762840f191206ac609409b9daa14f4001408181263b3c041807b08a6019c040809b1d6e102c743944d1d36221c0e7409b80f602043b48da30126025474d8227075a026a04ac45f045216ac52b92f50cf502060498ecf010613bc03d845300ce019404a8eb7010239d499f840f1d0e02fc762408188be07741278219101a2014404883b1126204c4ac8ec52502103c0408e56812b01941de80948127020c03d8093016a027c75b40b59b4613bc19b841b08be) (ReplayFast.packedGroup 6 0x414c82b904312b2226c3f88895111216f400b905100460894152807308c24ef45a2841f206e416424c90dd0f061aa477f84870c1228ec12e84eb012e057c5d7407980e2005c03990031eae3ff47fb8dd309f202fc7e340718026005c05e807900e24cf47e390031fee18ec1df80a300064014184858d0eaa0d3a051c013267a028c0398f5720d6015c77982f529bd028e229844f1ff62a047f6407180f201c405e80731f4e4534892900109f20efc0f4958f20aa0194019863b02161b64076913903b24024227910080f301c4051807901c2415483580571f7a2a0477f8065090e413c13d82d5065d03860398f6280f302f40388079077e028c073807301e23e9c02b8a8101c103c610780bd00e201e41df80a301ce00dc0bb8017054a01cc27c80f101ea3cec05680d100ca1124192837a81eb4e9482f8449227258f40ec40f1a0d6015c54080651df21b6479a40e780e63ea48a6906b00ae037e82b8f3d00020192051c079006e0efc038801700e6037c7d49103229a113c001905722a203441db80a301ae3cf206fc079077e01c405e801700e6037c7d380031ec63eac9f089fd01c306647d040df80f200dc1df817700e202f400b920309f2037c03280e1036a3be41ee9131271a3c9a070c017240601c403c83bf006e02f427c80df00ca093400b8073000640dc82c840727c20edc051904f01ae10f206fc01701be09344fe800320b1037e107816f01be440422781d9237221443f9805b01c23c0a06fc01713fa000c18e9105046a113c7a1407980e202f400b8073224a3e6c893904300f243dc00183dd060e44a203cd04300e63e6c83580571e623be40324071854a01cc22a806300e210bc1df912721ee01e47fb821d01be417c1758f3111d646e402740df80e20efc89380791fee087403190f700e63e6c003842f08aa005c901911f021a016c406880510122aa494b88130d2604bc894831704a60edc2c68f3102ce0c0c1ac826080f3018c87b84550b4a1c8c804839f20864194243911f2252085c1288f3080e3018c22a80bd002e480c039807100f2037c7d48f8f1eae16943919009073e3d8c83284871f423eac10b82511dd9037e03184550c9a13e406f91031fda18cc126821700ce537c086810b1e4e43ec6d4806481bf1154152841b01be117492f905f28f2400c77985910c66537c18f828881bf13e422a80df094e419418b87230ae640148018ffb29923e2a06fc4f900e607c4033845520ae3f1c8279425073e07aa03cc06300e63fdc7cd90f70b4a402427c904320ca01e4033407180c6115405e8073043a01c47cd912721ee18cca6f841b26ca3cc456a880523ee447a038c21d00c6115405e82a500e601c4027880d100a2aa406c863329be56e47c782eb1f41036603980371f52034e068905680e3087403180bd00e601c47d491031e7a13e482f831722764544086855d01a501c610e817700c61154039863300e23c9c7c7938d253a43ec060c80523ed01c6319845500e601c4776906520be0c5c2b98fa11f562bec4728f8a80e3004c20d8455002e0a94039929d11ca2014175805b03e2077c06384a701ae006403880150776139a05ec017228644841df8037017a414400b914108aa0d4c87e9143042e03041b486a701b23ff42d2872320124194243913502b63cda06cc455002e01cc7d181b500ca0eac0688dab1e6d034e3a2852681a301cc29740c1802e0d7205ec013002e448401b83bf00e63e8c99e90511ffa02f487e800307ba0c1c1a540bd8026005c99e8ffd20a201cc7d1906b00ae0a8c79b40b5854a08940188a57066e07e407c92f0815f0a448ae4081912601cc4ac82e31f2a039c040409f80e63d8c7ab809f1f4d017e0fa801280a7004c152824324fe5054a148019001a00e41d8805f05be11c422b8053055201ea029c01324fe00e41529429282a4ccca6e91e5002e30a4238843900a602d42ec86c90d860d0c26580af0f4502d600982430d3d02c69da8012815b45347d390552282400477c8f3a813f070c7d2409d827a004a04dd13712b2447a036d13b20ae450c3a4821309de157403640939216004a047c20f20a5022e7fe820f20a10226a9a8012810b50240094083817e4152040c063220d01ce00982a500e630a409e8907191d01ee13182611b8a08c203bc013007205340304073802608fc0a7920c80db045c293406788aa059202fc0130486098a029cdaf002501360a8801280670b5c032402583ce036200dc0130426006a010c053002701b4010801310f63b72009c0211d420084026801311e2018c75e4021804a01ec14080331d46008402f8033004a1d142be86ab00ce054c11981171d12091a033c6ab0afa00943a2804d002e3a7c277855d081646b42fb888f090e2aa4aee80730cb90086019802108ed017e019804d002623c474b403385020084026801311e204dc75f8ec30d5600cc0268013004a23c408b85a31d5100ce026801311e200847618ebf004a02347414021809a004c478805f0066008475f403380be00940198edd050201ea019c033050204dc751405f8c9a017c1a8804d0026017c478802500ce168c0ff84ef02e63aa2039c21d1cdd017e0128013009a11c4239833d1d42100c2be82830121013600b804d00e63aec02f802500663ad423283bf09de3954229811305020dd475f407380e6)))) (q (q (ReplayFast.packedGroup 6 0xbf41af905880b301cc31d82131692016c7d18fa1101a1b6442792b680a311249b79130804701cc79b8eed09620b4c77f400f8026001c485812f281208d40398fa920ae003c032810b04262d2400d84270892440c0df936f1e79003e00980172286001c485812f054a55341d8803d2a9230a40db913b001e36ac79e400f88a601cc7d484f920ae48e498d81c7042e2094473914d111615cc2d590cb2205001e0398007001e3ea489383bf006e016489d84530046034c79e402380a201940928023044e01cc0078fa900b244ec0868453224e00dc1df800702ee01c482b81c7279e0ca403480c680a301cc0078fa900b244ec086845300e245248938409006e0efc00b914309f2001c0bb82f91c6a0864127801101b22034402880922a23cf441d918710020edc06b805102d204bc0374059801e449c1df80731f52005c8a18023000e05dc9c680bb01bd003e011800700e2005c152807300da07740078fa31f3600dc33e89591f0e3e3c44a80cb08be201c02c807904d23f440328fab29b61e0c35481ac80f301cc007800700e2008c0368f9b002e02d47d08453017e3d8a02cc0731f36256444d87f10b7a10240818a3b278e3bb47d58aad0d524fda007c071000e008c036817700e6003c0818a3b021a042c03283ab00b23e1c065816a80b33cc49c6911e801f001c038802300da05dc00b9203001e448402c8453089e447c87b938d04d23cc40328ef92085016600b912109f2389c0ee9043041e05bc31d81b500b6019440688050756089c41d884f230e1fb43468187257e3c0c19383c30782278c2c1823702620afc177400f800e01c4011806d03ba05dc00b9203077e00dc33e840912b216f444a889b100e1fc40078f5500b60194107880700b6082c00b808b206e13e422f8269113e413c31887bb20b21aa42ae860b0ae60792007c037077e01c4003802300da256444e826d112a212441b88231f0e19f4212845300b201bc007816f1e06038c3f9400f802e0a9481b904f20a23f44007905880df53ac0ee931b01d203ac002806f030e062437182c30aee033c40c87f91452170417482ed1bc6229a036c177002e01cc7d2913f22460efc01b806d1ea624c49c682691e72019477c905280db01cc7d2806d1e720344829406d82ee00a400b913f271a44dc0368805011e016a036cd9720a500a60398fa51476043479c938d226d008e003817700e2005c9018073004600a48a38fa5227e448c22a8633043a13e41df834d06ca537c44a810d1e724e3404d40298046001c0bb8017240601cc01491251f0e032c036837b271a5334056806480db01cc7d3801701064502014c1dd00e611547c486a50c6608742bf91211f36197c0e084f92735008e009800702ee01c400b920300e63ea48a19127229a452427c83bf08aa08742bf80d91e7a4e3489d810d0556050a003c01724060a940398023000e3ea48a191272006453427c83bf00c6415c03391031476043479e891f2275001e014802300e2005c039800720023d5c7fe8ff700f2374a003c029004601c400b920300e601b405a80070646451c7d29137100a0434a7d9052800f004c039801700da02d404b863315be44847cd911f021a03cc821806700ca085c00383ab0446064c4f640b59b2244d427c8fa0812f005c03991411f4e4494041c4f9010501b600b806d083e07bc04b8249049a256444a880700e618ec05a91411f4e038479d40b580e6018c10b82b91e4d025e892806321ed01b61529035123e11742b9859900da44948918f31063e1a943198abd00c901b600b8073012e451c7d2913f0c664a74402806c812f256444a880700d901e627c8ade80db117478e82a511d20c7c3fa80332ca100a60118071054a01cc212844908aa0dec22791471f4e453489290012202256448f9035112a415479d8599104628ec949831f053d008e0118453089e00a4801913b277a440a014c023089e114c2138071002e0a940148ffd1fee374c7fd8fed1fa240143c186a902b900a62298071002e00a489a911f209e028c7a9856d227900a6112844f002e0a949de81f721ee43f449890370ada4412011c071002e0a940398079012e008c7d1913f2286448405f895909e6225489a88070052019408590448047089400b920300e601b431d80bd1f3613e401180650216084c0c180c501da447c7988a65024e25a2011c06d017a01c401182a5005202d488f80a321ee513489480c3110e10ac798406d80e2008c00b80731f52039c89d80a322a201b42ae8065016a440c06180b704763cf205ac2a5016a1d7404a40e780e63ea403882a5277a107c24c8f3d0052019410980c48053118401440e180d601cc51d84f9006e0efc94e8a65100a20ac3f992d7009d02f601b83bf044a01c400b9203054a01cc31d80e1277a07dc20f80bd093215b479c8fa5147601aca6f84f903fa579c2ff40e18c7601c40118017240601cc05180bd0ada3e9489b929d0306157445c806502c2121c52b95dd21fe030c79c40bd80e63eac0d8914a8147004c1128017054a01cc1db818f2786035c0f081e72965025e0098079044a1934038801724060a94039905120a6410c82b8f631bbe378c1df895909f2225444c88071176227c46486390c6e025c827810d00b6028c82c92752785028e3c1855d02ae47bc2a582210e8612d4198409780e2) (q (ReplayFast.packedGroup 6 0x4a088c013000213ea087d5c90025041e27880128203404c00940ff991e004a07ec02102f103e6492801281ef23cc00940f5a82a004a079c02125b103c692e801281df2b2400940ed800242f2075c0011eed00ee01d8012807300e400940e980023dc2073c0011e25038e00090aa81c3000484340df8002425206cc0012045035600090a081a7000485940d1800242c2067c001214d032e000907e818f000485140c58002426a061c0012039030600090b8817b00047bc40bb800242b205bc0011e1902d600090b48163000484140af80024202056c0011e0d028e0008f1081430004787409f80023c2a04dc00121110266000909c812f00047b7408f80023dea045c0011eb9020e0008f74810300047be407b80023dca03cc001210901ce000909e80e30004854406f80024062036c001203d01a6000902080c7000480d406180023bea02fc001211d0176000909080b300047844057800241f2029c00121250146000908c808300040f9403d80023f62019d20d002500c60308012805346d40094025828e004a011c03d0025001e35382092b71001602080128003004c152800100be3c946148005000e018c0118b690b460eac0db8db71cf600947288b34804b008c0038063000a000479280731b69008e0098005041630a402f82a51189003e2de8100800f004c0038005000230a44e18f2500be0a9464790f310ad001e002800113863c9451b40058002270c039800500c6001c00791e501a9003e0098007020630a402f82a5160d001e009800f000a018c22a80011e4a014c61489c3243e017c152807300b6201401191171f2a11a43198c8f000e0092011c013000a1154007806300023c940298c291386017c152807300523e6464784f9120e04bc91c8f2f0b46433401190408053004c002845500b62014449800f00c6000461489c300be0a9403984690c6625646478907025e0094a798f8c804b461c1938d9c801f004c002806308aa000479280531852270c90f805f002e0a940398f93221e444464793dd0762241c0b5812f02060a3c02d8ff1101a2014554884f230e40ec4a6816d0ae6239c83a4007825e241a002c0011e4a0014029921f002e01cc8f294f3000e3eec7da8f9f052a3ec444a84ef21da3da2003c00123ca3c9403980071476333408685a31e89001e000921f000e3c94a7982c523ca0ef40028053002e016c0ac8525100a46e42438893015e13cc2478025001e412c8964025802615cc0008f2500a630a490f805f054a459478c8f51004a323a007c0370002487c7928005285a17fc833400780023c944e1800500a6487c039911b1f2e4794a798473221243e404080c0800b112423840018026008400b82a500e6001c14094dd24fe497499994150032003400780050842108c212842708921154227837b22823e9c8929147051657840db849f1e760194019948107c228ec00080ed2002227478e859901de23a4259848505e50016009800722e204bc93f800d00325054152933324ba0a0400b807328524f74014820b006201440db82a9044602d40f8805b101a201441d9187013e03a498d80051e72468c779405180260a940039429076249fc01c941504860a0403d4031802600a410582a5000e50a41d8941524ba4f740079171025e49fc00680190502005c03991411f4e48e479d91d70552077c89c813b00c900a600982a5000e090c92e80b12666486a011c10b05d20c54075400f8026001c8b8812f24fe00e400c9415054a090c140801700e63d8c8289055049a50a427c84550762003c5008eff018e01ea007c2a5000e0a0482a820b0162403a003c013002e0a940398007007a242c6149549025e003c01181b7016a168c01880291dfe3d8c828904f14024c6c234820b1046231c17e9059031e4154028900e8063004c0108007185200f4aa482a5004606dca04801700e61124898837b0322103c02b8227097a4ad40ce81972366065425281a88053004c007863b00e6001c614803d2a920a9401181b70b4607c4a0482352a9a00a402e90f300260a94003954d055a00f4aa483b10046089c8f98073002e30a40db80b5001e242c09794091ff6374c1d382e1261e3ff423490052a461e0c354855d16460282014c013001e18ec0398017000e30a401e9549054a008c0db80b5121604bca04823500a201640148f571ff6043401840298026001c614803d2a920a9401181b7281208d4aa683b100e6560c425884f107220340e194fb005207c40f6828704e5016631d807322823e9c89c900108d20434107943280a3004c01182a5000e43ccaa64031842e53ec4068805109e461c9c340238042004c0078007121604bca048235002e01cc03280510962008c034863b042606fc036965d00b220344278db91eae01bc7d380631f1e40b4018810680df004c152954d03ce0ec49e8406d8026001ca04807308aa114c2278fa71f4201b417240698026005c0039409046a242c097800f00ca0144011807309620a94aa68f6320a201ac9a288271016091c82a806908a6113c827903700db2a0404c4069876226fcb2e8fc704164bfa028c01300ca003c0039409046a0a94aa683b1002e01cc8eb81df00a20164827905100d2201445c94db00b638fc7e3803301464162034c013001e005c003905108d2242c09782a52a9a0ec401e95491156) (ReplayFast.packedGroup 6 0xb40628453002e026427c8023018e01cc0178051017e018a017c02f0022270c207933f007a00d61078062805f00444e18073005a0314229802301ba031c00b80990006027c9539239100a04bc449895900a2103c07c81210d2a507c85f80f2805b00444e182a508ba00b406a802f006a16542d380fd0d8a021a01ac02f124e0042017c011138600b406a802f00e6000c04f806b0046031c02883bf006e256444a87e9277a00444e1803d02de018a017ca81002100b600889c3002e026427c8023018e1154016821d007a00bc0288adf201201ca017d0d3002100b622a80111386008c06386330c9a037400b80990006027ca6f923905720efc097880d00a223d407c823505f600aa013c011138611543268003013e041400b809909f2008c063846900c6056c03394fb247200241df880d025e014442780f9046a029a011c0111386008c06282af00f6018c00889c30016035431a8023018a1154017845d002e0264001809f01ba041415c880d100a20ec94e805103aa01cc07781c3244a06f401e40238022270c00580d50006027c00b802300f604240138051027603bc031808d0055009e00889c30006027c011807b0212002c06a8017013213bc01340238022270c00b809909de002c06a8003013e044c0118051004f0efc232806700c5008e04e80928023032c00891e5015d004600b80cb29e600440098097021a02c427780268023114c05884ef0022461c0568023012e4a54035931b025e024c0188057006a0efc94e87e7040201ba011c113016213bc0998023004f015c1df8465007e0384033806e802322e415280170162009c00882810252051407080db02560d040b14027804e008c02b8017016213bc065809b007e00b4070403f9e4a032a013c0cb0062004404d802700ae00fc79280e0807f005c05884ef019600b62288adf243e01e2013d4f3019500464028453013a025c140810d0282016a001c00300220142001c02d0202000c0168045004e105408a84c3097a12cc08385c70b9a0a94062804b007e04aa025c017013213bc06385bb004615743c181172061009e0168045082a045425981070b76005c001802b0132031c06a80c508d215743c1863309de009a021c2350109000e02580cb0222005c001812b054a00b4083804300e9012e0168411204a04ec08a80d5018e12fc353802a8087010c24b85cd0b8e00fe577817f15e900b6059802d06f6004400b815b007e516407781272246447c89290431f36012c086832b05fe3fda077c15301de451a093c0b3005a00fca2c815b018a035403d8063021a0cac0d74117846a00a2077c15d0055029e06a938900c500b6008802d25020142016c02d024a019406583bd002e02cc00580c5018e026436c8062805b03bc06580b32262002c06b8017014e09e406280c7013203242348117005a2d04951806500f6060c031411780e6102c0a48041007a11f42958769029503be243800b002e02cc03980c5018e0264065840b296e221ca2680628193032c08b81108167049c0ab8011101e0142022c80f0946032c088812727da0112017c00b02b500460598011005e418c065402f802e00ac017801102b603bc06480d481df00bc06240c9802e1d1404c80cb09de1574a2c835b03be149a059c3cd022204c406b802f079a0444898801707d2002c9018407002200b401b8b4100ca02cc95181df01de107c06484e281df00bc0088b41005a035c95181df00ca005c1f4800b240600dc9ff80c9896605541f68895100e016a059c11100222d04032802f079a44c400b83e90016480c203848707a6221c44980b30192040c0aa8158819304442dd80d7001600b44a4813d0016005c2cf87170192189c1da81e301de058a017c011024e00bc0abc0cb0222055c25193ec805f00bc48f4157879a0444098c017022f000c095403f8222032a008d38d002100be13b827128d1004601b802f00220314065844b0222002c0ab4011805e00dc00b83bf018a00f404c80cb089613bc2328111080e002c06380d7007e04ac2ae8783022e12cc008848721ba02e64438d9700c5004608880170132002c06384ef0896004421980a58c76018a008c111002e026400880650016031c46482fd025e029403184ef08963d0c11a8130814b049415280b9056e50ec052411788ca3ecca45403f880e04444fe80650296045c1278159100a121c4498faf27fd00be00b83e9007e01040a48073018a00f404c840908a6119401780d50016117c09e8aad28b252c4a68807b112a04344038b5500b604940a5402f80e600f40a4945900f604340178062807f00fc83580d4807f031401e821d007e0434a2c807a807f005c04c94f91016469c3d78317025500060008fce8027004c000803e82cb3794009404d800201320b0c001058d015602a801282bf0644009415d80020c6a0adc0010675055e000830082ab000411c4045800201120a9c0010531054600082f081230004048414f836e004a0a6c001033d00ae000802a80fb01f4009414b80024d5a0a4c0010791051e00091e8828b0b6c0094143800255ba0a0c00112cd04f60008180827724340094047960e004a010c021008d04e68378012826f00045de41358002145a099d42b002504c67b68012825b00040a9412b800211da094d4290025048695a80128233588c0094115a906))) (q (ReplayFast.packedGroup 5 0x47c0b28135009d002e07a80f1000e0a940388089029e28ec05e8015025900162328037000e0004002801f006608d40058783001e008c038400f8d52003a011d1e50005005600d8068801f003ca16400b8a7a1ea400a800a803f14f43d48015000a000400f800b8016030200fc09d025e00dc000800323ca001c03880831e9a50b200ed21f00050056a3995230065004600380e3061a02ea005c00323ca54ac05d40018006001c00084070816002690f80528003001c0728887230e005c1528001001203ac7ed886d166a04bc09683a1075204e407f40098006001c07288870002002c22583bd09de069c0958f25002204b41d78b3501d2023c23280088023001c072888d234e1844436808e801701fc0a64009a726022a000c113013a00cc00380e5112246e400b80012522082c004800b025a084c036400b826600ec00c8007079a0a9408d816100fa007c122954e8013005c06994fb00d9000600381a702564a440018f25026600ec03b82a515de05940004003800e0ef40018111013e002c063844f0012031400b80990022050c05c80e48023001c001809f00120314089848f012604bc04e807b00d63f6cb0092208013001c088844f0006027c004801100a2005c04c8015009e007444390dd090e49e4015401d80f601440038111089e002c06380a525390056004807b000e0444227801100a2005c04c84f90016031c8dc85ff00c50046004807b002e026400381110016031c2348003013e28ec22783bd012604bc05292fa8013001c088800b00120134003811108c2012432286430a0a0f341528dcf135a03ec0644009800e04440058003013e005c04e8119021e047404c928b002a048c12d8540800f00444e1801d00f6001c53d80c4800f00444e1800701aa007403d809d0046031c00b8099054a13bc22980270256002408d962f13fa1da40318073012a02fc0a4804100a211f4268815e801300444e18003013e044c2298017013213bc01180c700ca00b402d880d2372213c031863b0db217fc004805100860812016c011138600ae0aa8064804f00444e18003013e044c00b809909de157401380650e92055429340278022270c00b80990aba008c06387830f52007403d8003013e044c04e811b04ae1e7c5e640078022270c00e807b0046031c00b80990006027c3198455004e0314089802b0f521a9c1b887af2c3e019445c820b02362184003402b8022270c32680170055009e00889c3003a29ec03d401d8022270c00e802701a9007600889c30006027c01680c50212005c04c84f9054a193422f802f0b3a05447de801d090e02ac095855d006a0d52017c0111386) (q (ReplayFast.packedGroup 4 0x8c05b84ef243e028c79280e7235a221c9c98060800b001c22783bd002e008c002805d019e101c00980eb09e6043400480d3001602d4233806700d9002e00b80d3019e000c00382a5243e0154068857d0121002600b8003002603ac2798eb301a20a0405a80bf00d900160018f250046001c00180d7001e0014074805f01be043400591ad0011001606b800f000e113c152840708ca0014071808309f2003401280150022042c0968055008e3d6405d803b02560d3401488ef046a0bea008c0e3000e0ef4008401581c6001c1de81030023019c061400d81ae001c15280310066058c0b48019001a00e49d58021020604941688147027e02a2007c09d01990016003800f011e0434008812d000a0362008c0d7002e0a940928dab00aa3d64ad680ed278204aa007c4ef01ae0a940078103026e043453a8f59074204ac02a80470aba020401d86330d4e1e0c07b400f89de11940038003077a019c005952f243e01a2005c88d1122469c8dc87af29f204ac1418146800b042c00d4001800200140118017019d00160018001000a479402f4005800600140958f25006e000400382a50046038c90f8071002254bc0a28887025e02748c38a3b142a020a002c01d0002001c152800501e20a04005802301c6113c094952f055a22448dc81bb025a) (ReplayFast.packedGroup 0 0x129e6000a000c0010006001c1de844f000a016400b80a108ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40864 : (runProg 6 (evenMask 217) (s40864,get4 s40864 0) p40864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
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
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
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
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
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
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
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
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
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
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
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
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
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
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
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
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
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
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h4 h6 h8 h68 h70 h80 h85 h103 h108 h112 h120 h123
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u6 (R u4 (R u1 Z36 1) 4) 6)
  have u72 := (R u8 Z353 8)
  have u7 := (R u8 (R u6 (R u4 Z354 4) 6) 8)
  have u16 := (R u8 (R u6 (R u4 Z364 4) 6) 8)
  have u24 := (R u8 (R u6 (R u4 Z365 4) 6) 8)
  have u40 := (R u8 (R u6 (R u4 Z366 4) 6) 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s40864 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3353,(R Z7543 u40 40),(R u1 Z9 1)⟩,⟨Z1060,Z4366,Z1060,Z1060⟩,⟨(R Z1817 u103 103),Z5276,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2664,(R Z6486 u24 24),Z2664,Z2664⟩⟩,⟨⟨Z469,Z3616,(R Z7646 u24 24),Z469⟩,⟨Z1330,Z4530,Z1330,Z1330⟩,⟨(R u121 Z2106 121),Z5468,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2807,(R (R Z7096 u7 7) u85 85),Z2807,Z2807⟩⟩,⟨⟨Z670,Z3833,(R Z7745 u40 40),Z670⟩,⟨(R Z1498 u85 85),(R Z4680 u120 120),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u101 Z2307 101),Z5685,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7221 u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z896,(R Z4164 u112 112),Z896,Z896⟩,⟨(R u91 Z1585 91),Z5115,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2555,Z5860,Z2555,Z2555⟩,⟨Z3211,Z7343,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3441,(R (R Z7574 u24 24) u85 85),(R u65 Z29 65)⟩,⟨(R Z1117 u24 24),Z4423,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u37 Z1873 37),Z5326,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2689,Z6558,Z2689,Z2689⟩⟩,⟨⟨Z505,Z3663,(R (R Z7664 u24 24) u40 40),Z505⟩,⟨(R u27 Z1372 27),Z4568,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2155 108),(R Z5491 u112 112),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z7114 u7 7) u24 24),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z704,Z3873,(R Z7771 u40 40),Z704⟩,⟨Z1514,(R Z4718 u120 120),Z1514,Z1514⟩,⟨Z2348,(R Z5736 u112 112),Z2348,Z2348⟩,⟨Z3105,Z7244,Z3105,Z3105⟩⟩,⟨⟨Z923,Z4230,Z923,Z923⟩,⟨(R u80 Z1635 80),Z5148,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2581,(R (R Z6137 u7 7) u40 40),Z2581,Z2581⟩,⟨(R Z3259 u123 123),(R Z7371 u40 40),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3510,(R Z7595 u85 85),(R u65 Z130 65)⟩,⟨Z1183,Z4460,Z1183,Z1183⟩,⟨(R u101 Z1901 101),Z5384,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2729 101),Z6673,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z554 91),Z3747,Z7688,(R u91 Z554 91)⟩,⟨(R u27 Z1396 27),Z4610,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2203 108),Z5550,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2934 121),(R Z7135 u7 7),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u80 Z754 80),Z4082,(R Z7809 u40 40),(R u80 Z754 80)⟩,⟨Z1534,Z5067,Z1534,Z1534⟩,⟨Z2388,Z5774,Z2388,Z2388⟩,⟨Z3166,Z7278,Z3166,Z3166⟩⟩,⟨⟨(R u27 Z954 27),(R Z4288 u112 112),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5171,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2616,Z6282,Z2616,Z2616⟩,⟨Z3276,(R Z7490 u85 85),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R (R Z348 u72 72) u103 103),Z3570,(R Z7621 u85 85),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z4498 u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u101 Z1939 101),(R Z5439 u120 120),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2777,(R (R Z7056 u7 7) u24 24),Z2777,Z2777⟩⟩,⟨⟨Z624,Z3799,(R Z7711 u40 40),Z624⟩,⟨(R u91 Z1429 91),(R Z4652 u112 112),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R u108 Z2270 108) u112 112),(R Z5647 u120 120),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨(R u57 Z2954 57),(R Z7170 u7 7),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z4126,Z7844,(R u80 (R Z824 u72 72) 80)⟩,⟨Z1550,Z5090,Z1550,Z1550⟩,⟨(R (R (R Z2460 u16 16) u40 40) u44 44),(R Z5821 u112 112),(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R (R Z2460 u16 16) u40 40) u44 44)⟩,⟨Z3195,(R Z7323 u85 85),Z3195,Z3195⟩⟩,⟨⟨Z1016,Z4326,Z1016,Z1016⟩,⟨Z1760,(R Z5189 u120 120),Z1760,Z1760⟩,⟨Z2648,(R (R Z6418 u40 40) u85 85),Z2648,Z2648⟩,⟨(R (R Z3314 u112 112) u120 120),(R Z7511 u24 24),(R (R Z3314 u112 112) u120 120),(R (R Z3314 u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3375,Z7554,(R u1 Z17 1)⟩,⟨(R Z1067 u5 5),Z4384,(R Z1067 u5 5),(R Z1067 u5 5)⟩,⟨(R u4 Z1828 4),(R Z5299 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2668,(R Z6501 u40 40),Z2668,Z2668⟩⟩,⟨⟨Z478,Z3633,(R Z7650 u24 24),Z478⟩,⟨Z1347,(R Z4540 u120 120),Z1347,Z1347⟩,⟨Z2122,Z5472,Z2122,Z2122⟩,⟨Z2824,(R (R Z7101 u7 7) u85 85),Z2824,Z2824⟩⟩,⟨⟨Z678,Z3840,Z7756,Z678⟩,⟨Z1502,Z4688,Z1502,Z1502⟩,⟨(R u101 Z2316 101),Z5695,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3075 u44 44),(R Z7229 u24 24),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R Z906 u2 2),(R Z4176 u120 120),(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R u91 Z1592 91),Z5125,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2560,(R Z5870 u120 120),Z2560,Z2560⟩,⟨Z3236,Z7350,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3447,(R Z7579 u85 85),(R u65 Z33 65)⟩,⟨Z1139,Z4430,Z1139,Z1139⟩,⟨(R u37 Z1879 37),Z5357,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2696 u120 120),Z6590,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z509,Z3670,(R Z7674 u24 24),Z509⟩,⟨(R u91 Z1379 91),Z4578,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2159 108),(R Z5495 u120 120),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z2864,(R Z7118 u7 7),Z2864,Z2864⟩⟩,⟨⟨(R u80 Z713 80),Z3878,(R Z7775 u40 40),(R u80 Z713 80)⟩,⟨Z1518,Z4724,Z1518,Z1518⟩,⟨Z2354,(R Z5747 u120 120),Z2354,Z2354⟩,⟨(R u121 Z3132 121),Z7251,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z927,Z4256,Z927,Z927⟩,⟨(R u80 Z1644 80),(R Z5153 u120 120),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2585,(R Z6154 u7 7),Z2585,Z2585⟩,⟨Z3264,(R Z7375 u40 40),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z3519,(R Z7601 u85 85),(R u8 (R u4 Z158 4) 8)⟩,⟨(R Z1195 u85 85),Z4467,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1905,(R Z5402 u112 112),Z1905,Z1905⟩,⟨(R u101 Z2740 101),Z6698,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z560,Z3754,Z7693,Z560⟩,⟨(R u27 Z1400 27),Z4618,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2214,Z5593,Z2214,Z2214⟩,⟨(R u121 Z2942 121),(R Z7141 u7 7),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u80 Z759 80),(R Z4094 u112 112),(R Z7813 u40 40),(R u80 Z759 80)⟩,⟨Z1538,Z5073,Z1538,Z1538⟩,⟨Z2401,(R Z5779 u120 120),Z2401,Z2401⟩,⟨Z3174,Z7283,Z3174,Z3174⟩⟩,⟨⟨(R u91 Z971 91),(R Z4298 u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5175 u112 112),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2626,(R Z6350 u85 85),Z2626,Z2626⟩,⟨Z3280,(R Z7495 u85 85),Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z406,Z3579,(R Z7628 u85 85),Z406⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4506,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z1972 37),Z5445,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2788,(R Z7065 u7 7),Z2788,Z2788⟩⟩,⟨⟨(R Z640 u5 5),Z3816,Z7723,(R Z640 u5 5)⟩,⟨Z1455,(R (R Z4660 u112 112) u120 120),Z1455,Z1455⟩,⟨(R (R u108 Z2274 108) u112 112),(R Z5665 u112 112),(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨(R u121 Z2974 121),Z7178,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R u80 (R Z828 u72 72) 80) u112 112),Z4131,Z7851,(R (R u80 (R Z828 u72 72) 80) u112 112)⟩,⟨(R u27 Z1554 27),Z5094,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2519 121),(R Z5842 u112 112),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3199,(R Z7329 u85 85),Z3199,Z3199⟩⟩,⟨⟨Z1028,Z4336,Z1028,Z1028⟩,⟨Z1765,Z5193,Z1765,Z1765⟩,⟨Z2652,(R Z6438 u85 85),Z2652,Z2652⟩,⟨Z3319,Z7519,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,Z7563,(R u65 Z21 65)⟩,⟨Z1102,Z4400,Z1102,Z1102⟩,⟨Z1847,Z5315,Z1847,Z1847⟩,⟨Z2675,Z6518,Z2675,Z2675⟩⟩,⟨⟨(R Z485 u2 2),Z3641,(R Z7655 u24 24),(R Z485 u2 2)⟩,⟨Z1354,Z4548,Z1354,Z1354⟩,⟨(R Z2140 u44 44),Z5478,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2831,(R (R Z7105 u7 7) u85 85),Z2831,Z2831⟩⟩,⟨⟨(R u6 Z688 6),Z3859,Z7761,(R u6 Z688 6)⟩,⟨Z1506,Z4700,Z1506,Z1506⟩,⟨Z2325,Z5705,Z2325,Z2325⟩,⟨(R u108 Z3090 108),(R Z7234 u24 24),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z911,Z4184,Z911,Z911⟩,⟨Z1606,Z5129,Z1606,Z1606⟩,⟨Z2570,(R Z6101 u7 7),Z2570,Z2570⟩,⟨Z3245,Z7356,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3463,(R Z7585 u85 85),(R u65 Z71 65)⟩,⟨(R (R Z1146 u70 70) u85 85),(R Z4442 u112 112),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u37 Z1885 37),Z5373,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2700,(R Z6614 u40 40),Z2700,Z2700⟩⟩,⟨⟨(R u27 Z522 27),Z3716,(R Z7678 u24 24),(R u27 Z522 27)⟩,⟨(R u91 Z1384 91),Z4586,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2168,Z5500,Z2168,Z2168⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7125 u7 7),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z737,Z3882,Z7792,Z737⟩,⟨Z1524,Z4919,Z1524,Z1524⟩,⟨(R Z2376 u112 112),Z5751,(R Z2376 u112 112),(R Z2376 u112 112)⟩,⟨(R u121 Z3142 121),(R Z7257 u40 40),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z931,Z4266,Z931,Z931⟩,⟨(R u80 Z1649 80),(R Z5158 u112 112),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2589,(R Z6201 u40 40),Z2589,Z2589⟩,⟨Z3268,Z7385,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u2 2) 4),Z3525,(R (R Z7607 u40 40) u85 85),(R u4 (R Z165 u2 2) 4)⟩,⟨(R Z1200 u85 85),Z4476,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1913 37),Z5406,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2762,(R (R Z7040 u7 7) u85 85),Z2762,Z2762⟩⟩,⟨⟨(R u80 Z592 80),Z3761,(R Z7697 u40 40),(R u80 Z592 80)⟩,⟨(R u91 Z1421 91),Z4626,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2253 108),Z5597,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z2946,(R (R Z7149 u7 7) u40 40),Z2946,Z2946⟩⟩,⟨⟨Z765,(R Z4106 u120 120),(R Z7817 u40 40),Z765⟩,⟨Z1542,(R Z5081 u112 112),Z1542,Z1542⟩,⟨Z2424,(R Z5785 u120 120),Z2424,Z2424⟩,⟨Z3181,Z7290,Z3181,Z3181⟩⟩,⟨⟨(R u91 Z980 91),Z4306,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1733,(R Z5179 u120 120),Z1733,Z1733⟩,⟨Z2633,(R Z6370 u40 40),Z2633,Z2633⟩,⟨Z3284,(R Z7499 u85 85),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z434 65),Z3595,(R (R Z7635 u24 24) u40 40),(R u65 Z434 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4514,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R (R (R Z2061 u72 72) u103 103) u112 112) u120 120),Z5454,(R (R (R (R Z2061 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2061 u72 72) u103 103) u112 112) u120 120)⟩,⟨Z2799,(R Z7084 u7 7),Z2799,Z2799⟩⟩,⟨⟨Z647,Z3822,Z7729,Z647⟩,⟨Z1467,(R Z4667 u112 112),Z1467,Z1467⟩,⟨(R u37 Z2281 37),Z5669,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2978 121),Z7205,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u1 Z842 1),Z4144,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u27 Z1564 27),Z5099,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2537,(R Z5850 u112 112),Z2537,Z2537⟩,⟨Z3203,(R Z7334 u24 24),Z3203,Z3203⟩⟩,⟨⟨Z1037,Z4346,Z1037,Z1037⟩,⟨Z1789,Z5214,Z1789,Z1789⟩,⟨Z2656,(R Z6450 u24 24),Z2656,Z2656⟩,⟨Z3326,Z7526,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3433,(R (R Z7568 u24 24) u85 85),(R u65 Z25 65)⟩,⟨(R u6 Z1112 6),Z4410,(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨Z1856,Z5321,Z1856,Z1856⟩,⟨Z2682,(R Z6538 u40 40),Z2682,Z2682⟩⟩,⟨⟨Z497,Z3647,(R Z7659 u24 24),Z497⟩,⟨Z1358,Z4556,Z1358,Z1358⟩,⟨Z2148,Z5486,Z2148,Z2148⟩,⟨Z2850,(R (R Z7109 u7 7) u24 24),Z2850,Z2850⟩⟩,⟨⟨(R u80 Z698 80),Z3863,Z7765,(R u80 Z698 80)⟩,⟨Z1510,(R Z4710 u120 120),Z1510,Z1510⟩,⟨Z2339,(R Z5713 u120 120),Z2339,Z2339⟩,⟨Z3096,Z7239,Z3096,Z3096⟩⟩,⟨⟨Z918,Z4196,Z918,Z918⟩,⟨(R (R Z1630 u16 16) u24 24),Z5135,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨Z2577,(R (R Z6118 u7 7) u85 85),Z2577,Z2577⟩,⟨Z3252,Z7360,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3491,(R Z7591 u85 85),(R u65 Z125 65)⟩,⟨(R (R Z1173 u7 7) u24 24),Z4452,(R (R Z1173 u7 7) u24 24),(R (R Z1173 u7 7) u24 24)⟩,⟨(R u101 Z1892 101),(R Z5378 u120 120),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 Z2714 37),(R Z6626 u40 40),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u91 Z544 91),Z3742,(R Z7683 u24 24),(R u91 Z544 91)⟩,⟨(R u91 Z1390 91),Z4598,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2195 u44 44),Z5507,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2929 57),(R Z7131 u7 7),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z749 u7 7) u16 16),Z4070,(R Z7805 u40 40),(R (R Z749 u7 7) u16 16)⟩,⟨Z1528,(R Z5043 u120 120),Z1528,Z1528⟩,⟨Z2380,Z5758,Z2380,Z2380⟩,⟨(R u121 Z3150 121),(R Z7268 u40 40),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z935,Z4276,Z935,Z935⟩,⟨Z1654,Z5163,Z1654,Z1654⟩,⟨Z2593,(R Z6241 u85 85),Z2593,Z2593⟩,⟨Z3272,Z7393,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u8 (R u6 Z263 6) 8),Z3563,(R (R Z7611 u40 40) u85 85),(R u8 (R u6 Z263 6) 8)⟩,⟨Z1238,(R Z4488 u112 112),Z1238,Z1238⟩,⟨(R u101 Z1933 101),(R Z5412 u120 120),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2771,(R Z7047 u7 7),Z2771,Z2771⟩⟩,⟨⟨(R u108 Z607 108),Z3776,(R Z7707 u40 40),(R u108 Z607 108)⟩,⟨(R u91 Z1425 91),Z4642,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2263 108),Z5611,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z2950 57),(R Z7160 u7 7),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u80 Z804 80),Z4114,Z7838,(R u80 Z804 80)⟩,⟨Z1546,Z5085,Z1546,Z1546⟩,⟨(R (R Z2432 u103 103) u112 112),(R Z5803 u120 120),(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,⟨Z3188,Z7316,Z3188,Z3188⟩⟩,⟨⟨Z993,Z4319,Z993,Z993⟩,⟨Z1750,(R Z5183 u120 120),Z1750,Z1750⟩,⟨(R Z2644 u123 123),(R Z6406 u85 85),(R Z2644 u123 123),(R Z2644 u123 123)⟩,⟨Z3303,(R (R Z7504 u24 24) u40 40),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z447 65),Z3603,(R Z7640 u24 24),(R u65 Z447 65)⟩,⟨Z1307,Z4524,Z1307,Z1307⟩,⟨(R u121 Z2093 121),Z5463,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2803 u120 120),(R Z7091 u7 7),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z665,Z3828,Z7738,Z665⟩,⟨Z1483,(R Z4672 u112 112),Z1483,Z1483⟩,⟨(R u37 Z2291 37),Z5674,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2982 121),Z7212,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z887,Z4152,Z887,Z887⟩,⟨(R u27 Z1571 27),(R Z5108 u112 112),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2547,Z5854,Z2547,Z2547⟩,⟨Z3207,(R Z7339 u24 24),Z3207,Z3207⟩⟩,⟨⟨(R Z1041 u68 68),Z4358,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R Z1812 u103 103),Z5221,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2660,(R (R Z6463 u24 24) u40 40),Z2660,Z2660⟩,⟨Z3337,Z7535,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3359,(R Z7544 u40 40),(R u1 Z10 1)⟩,⟨(R Z1063 u5 5),Z4368,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨Z1818,Z5282,Z1818,Z1818⟩,⟨Z2665,(R Z6489 u24 24),Z2665,Z2665⟩⟩,⟨⟨Z471,Z3619,(R Z7647 u24 24),Z471⟩,⟨Z1331,Z4532,Z1331,Z1331⟩,⟨(R u121 Z2109 121),(R Z5469 u120 120),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2811,(R (R Z7097 u7 7) u85 85),Z2811,Z2811⟩⟩,⟨⟨Z671,Z3835,(R Z7746 u40 40),Z671⟩,⟨(R Z1499 u85 85),Z4682,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u101 Z2310 101),(R Z5691 u112 112),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3052,(R Z7224 u85 85),Z3052,Z3052⟩⟩,⟨⟨Z898,Z4166,Z898,Z898⟩,⟨(R u91 Z1586 91),Z5116,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2556,(R Z5863 u120 120),Z2556,Z2556⟩,⟨Z3219,(R Z7345 u40 40),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3443,(R (R Z7575 u24 24) u85 85),(R u65 Z30 65)⟩,⟨Z1132,Z4424,Z1132,Z1132⟩,⟨(R u37 Z1874 37),Z5334,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2693,Z6562,Z2693,Z2693⟩⟩,⟨⟨Z506,Z3665,(R (R Z7665 u24 24) u40 40),Z506⟩,⟨(R u27 Z1374 27),Z4572,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2156 108),(R Z5492 u112 112),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R Z2858 u103 103),(R (R Z7115 u7 7) u24 24),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z707,Z3874,(R Z7772 u40 40),Z707⟩,⟨Z1515,(R Z4719 u120 120),Z1515,Z1515⟩,⟨Z2350,(R Z5737 u112 112),Z2350,Z2350⟩,⟨(R u57 Z3106 57),Z7245,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z924,(R Z4240 u120 120),Z924,Z924⟩,⟨(R u80 Z1640 80),(R Z5150 u112 112),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2582,(R (R Z6138 u7 7) u40 40),Z2582,Z2582⟩,⟨(R Z3260 u123 123),(R Z7372 u40 40),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3512,(R (R Z7597 u40 40) u85 85),(R Z139 u68 68)⟩,⟨Z1184,Z4462,Z1184,Z1184⟩,⟨(R u101 Z1902 101),Z5388,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u101 Z2732 101),Z6690,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z555 91),Z3749,(R Z7689 u40 40),(R u91 Z555 91)⟩,⟨(R u27 Z1397 27),Z4612,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2205 108),(R Z5573 u120 120),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2939 121),(R Z7136 u7 7),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u80 Z755 80),Z4084,(R Z7810 u40 40),(R u80 Z755 80)⟩,⟨Z1535,Z5070,Z1535,Z1535⟩,⟨Z2389,(R Z5775 u120 120),Z2389,Z2389⟩,⟨Z3170,Z7279,Z3170,Z3170⟩⟩,⟨⟨(R u91 Z964 91),Z4290,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5172 u112 112),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2618,Z6285,Z2618,Z2618⟩,⟨Z3277,(R Z7491 u85 85),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R (R Z349 u72 72) u103 103),Z3572,(R Z7623 u85 85),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z4500 u120 120),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R Z1957 u70 70),Z5441,(R Z1957 u70 70),(R Z1957 u70 70)⟩,⟨Z2778,(R Z7058 u7 7),Z2778,Z2778⟩⟩,⟨⟨Z630,Z3805,Z7719,Z630⟩,⟨(R u91 Z1430 91),(R Z4654 u112 112),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R u108 Z2271 108) u112 112),(R Z5649 u120 120),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨(R u57 Z2955 57),(R Z7171 u7 7),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R u80 (R Z825 u72 72) 80) u112 112),Z4127,Z7847,(R (R u80 (R Z825 u72 72) 80) u112 112)⟩,⟨Z1551,Z5091,Z1551,Z1551⟩,⟨(R (R (R Z2461 u16 16) u40 40) u44 44),(R Z5824 u120 120),(R (R (R Z2461 u16 16) u40 40) u44 44),(R (R (R Z2461 u16 16) u40 40) u44 44)⟩,⟨Z3196,(R (R Z7324 u40 40) u85 85),Z3196,Z3196⟩⟩,⟨⟨Z1019,Z4327,Z1019,Z1019⟩,⟨Z1761,Z5190,Z1761,Z1761⟩,⟨Z2649,(R (R Z6419 u40 40) u85 85),Z2649,Z2649⟩,⟨(R (R Z3315 u112 112) u120 120),Z7512,(R (R Z3315 u112 112) u120 120),(R (R Z3315 u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3376,Z7557,(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨Z1095,Z4388,Z1095,Z1095⟩,⟨(R u4 Z1834 4),Z5301,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2670,(R Z6502 u40 40),Z2670,Z2670⟩⟩,⟨⟨(R Z480 u2 2),Z3635,(R Z7651 u24 24),(R Z480 u2 2)⟩,⟨Z1350,Z4542,Z1350,Z1350⟩,⟨Z2126,(R Z5474 u112 112),Z2126,Z2126⟩,⟨Z2827,(R (R Z7102 u7 7) u85 85),Z2827,Z2827⟩⟩,⟨⟨(R u6 Z679 6),Z3841,Z7757,(R u6 Z679 6)⟩,⟨Z1503,Z4690,Z1503,Z1503⟩,⟨(R u101 Z2317 101),Z5696,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3076 u44 44),(R (R Z7230 u24 24) u40 40),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R Z908 u2 2),Z4178,(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R u91 Z1596 91),Z5126,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2562,(R Z5871 u120 120),Z2562,Z2562⟩,⟨Z3239,Z7352,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3449,(R (R Z7580 u40 40) u85 85),(R u65 Z34 65)⟩,⟨(R (R Z1142 u70 70) u85 85),Z4432,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u37 Z1880 37),Z5360,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2697,(R Z6605 u40 40),Z2697,Z2697⟩⟩,⟨⟨Z510,Z3697,(R Z7675 u24 24),Z510⟩,⟨(R u91 Z1380 91),Z4580,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2160,Z5496,Z2160,Z2160⟩,⟨Z2870,(R (R Z7120 u7 7) u40 40),Z2870,Z2870⟩⟩,⟨⟨Z716,Z3879,Z7784,Z716⟩,⟨Z1519,Z4726,Z1519,Z1519⟩,⟨Z2362,(R Z5748 u120 120),Z2362,Z2362⟩,⟨(R u121 Z3136 121),Z7252,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z928,Z4260,Z928,Z928⟩,⟨(R u80 Z1646 80),Z5154,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2586,(R Z6158 u7 7),Z2586,Z2586⟩,⟨Z3265,(R Z7376 u40 40),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z3521,(R Z7602 u85 85),(R u8 (R u4 Z159 4) 8)⟩,⟨(R Z1196 u85 85),Z4468,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1910 37),Z5403,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R Z2748 u85 85),Z6702,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z565,Z3756,Z7694,Z565⟩,⟨(R u27 Z1401 27),Z4620,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2222 u123 123),(R Z5594 u120 120),(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u121 Z2943 121),(R (R Z7146 u7 7) u40 40),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u80 Z760 80),(R Z4096 u112 112),(R Z7814 u40 40),(R u80 Z760 80)⟩,⟨Z1539,Z5076,Z1539,Z1539⟩,⟨Z2403,Z5780,Z2403,Z2403⟩,⟨Z3175,Z7286,Z3175,Z3175⟩⟩,⟨⟨(R u91 Z973 91),(R Z4300 u120 120),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5176 u112 112),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2627,(R Z6354 u24 24),Z2627,Z2627⟩,⟨Z3281,(R Z7496 u85 85),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u1 Z411 1),Z3589,(R Z7632 u85 85),(R u1 Z411 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4508,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R (R Z2058 u103 103) u112 112) u120 120),(R Z5447 u112 112),(R (R (R Z2058 u103 103) u112 112) u120 120),(R (R (R Z2058 u103 103) u112 112) u120 120)⟩,⟨Z2796,(R Z7067 u7 7),Z2796,Z2796⟩⟩,⟨⟨(R Z642 u5 5),Z3817,Z7724,(R Z642 u5 5)⟩,⟨Z1456,(R Z4662 u112 112),Z1456,Z1456⟩,⟨(R (R u108 Z2275 108) u112 112),Z5666,(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨(R u121 Z2975 121),Z7179,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R u80 (R Z829 u72 72) 80) u112 112),Z4132,(R (R u80 (R Z829 u72 72) 80) u112 112),(R (R u80 (R Z829 u72 72) 80) u112 112)⟩,⟨(R u27 Z1558 27),(R Z5095 u112 112),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2523 121),(R (R Z5847 u112 112) u120 120),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3200,(R Z7331 u85 85),Z3200,Z3200⟩⟩,⟨⟨Z1030,(R Z4342 u112 112),Z1030,Z1030⟩,⟨Z1773,Z5198,Z1773,Z1773⟩,⟨Z2653,(R Z6441 u85 85),Z2653,Z2653⟩,⟨Z3321,Z7520,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3415,Z7564,(R u65 Z22 65)⟩,⟨(R u6 Z1103 6),Z4404,(R u6 Z1103 6),(R u6 Z1103 6)⟩,⟨(R u108 Z1849 108),Z5317,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2676,Z6522,Z2676,Z2676⟩⟩,⟨⟨Z488,Z3642,(R Z7656 u24 24),Z488⟩,⟨Z1355,Z4550,Z1355,Z1355⟩,⟨(R u108 Z2144 108),Z5479,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2832,(R (R Z7106 u7 7) u85 85),Z2832,Z2832⟩⟩,⟨⟨(R u6 Z689 6),Z3860,Z7762,(R u6 Z689 6)⟩,⟨Z1507,Z4704,Z1507,Z1507⟩,⟨Z2329,Z5707,Z2329,Z2329⟩,⟨(R u108 Z3092 108),(R Z7235 u24 24),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z913,Z4186,Z913,Z913⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5131 u112 112),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2571,(R Z6105 u7 7),Z2571,Z2571⟩,⟨Z3246,Z7357,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3465,(R Z7586 u85 85),(R (R Z87 u68 68) u70 70)⟩,⟨(R Z1147 u70 70),(R Z4444 u112 112),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u37 (R Z1888 u5 5) 37),(R Z5375 u112 112),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨(R u37 Z2703 37),(R Z6618 u40 40),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u27 Z528 27),Z3718,(R Z7679 u24 24),(R u27 Z528 27)⟩,⟨(R u91 Z1385 91),Z4588,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2170,(R Z5503 u120 120),Z2170,Z2170⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7127 u7 7),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z745 u7 7) u16 16),Z3883,Z7793,(R (R Z745 u7 7) u16 16)⟩,⟨Z1525,Z4937,Z1525,Z1525⟩,⟨(R Z2377 u112 112),Z5752,(R Z2377 u112 112),(R Z2377 u112 112)⟩,⟨(R u121 Z3143 121),Z7259,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z932,Z4268,Z932,Z932⟩,⟨Z1650,Z5159,Z1650,Z1650⟩,⟨Z2590,(R Z6202 u40 40),Z2590,Z2590⟩,⟨Z3269,Z7388,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3530,(R (R Z7608 u40 40) u85 85),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1228,Z4478,Z1228,Z1228⟩,⟨(R u37 (R u6 Z1914 6) 37),Z5407,(R u37 (R u6 Z1914 6) 37),(R u37 (R u6 Z1914 6) 37)⟩,⟨Z2764,(R (R Z7041 u7 7) u24 24),Z2764,Z2764⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z3762,Z7701,(R u108 (R u80 Z598 80) 108)⟩,⟨(R u91 Z1422 91),Z4632,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2257 108),(R Z5604 u120 120),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2947 57),(R (R Z7150 u7 7) u40 40),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z768,(R Z4108 u120 120),Z7833,Z768⟩,⟨Z1543,Z5082,Z1543,Z1543⟩,⟨Z2427,Z5787,Z2427,Z2427⟩,⟨Z3183,Z7292,Z3183,Z3183⟩⟩,⟨⟨(R u91 Z982 91),Z4308,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1734 u2 2),Z5180,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨Z2639,Z6386,Z2639,Z2639⟩,⟨Z3291,(R Z7500 u85 85),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z437 65),Z3596,(R Z7637 u24 24),(R u65 Z437 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4516,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R (R (R Z2062 u72 72) u103 103) u112 112) u120 120),(R Z5460 u120 120),(R (R (R (R Z2062 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2062 u72 72) u103 103) u112 112) u120 120)⟩,⟨(R Z2800 u120 120),(R Z7085 u7 7),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z648,Z3823,Z7730,Z648⟩,⟨Z1469,(R Z4668 u112 112),Z1469,Z1469⟩,⟨(R u37 Z2285 37),Z5670,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2979 121),(R Z7207 u40 40),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4148,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1565 27),Z5100,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2541,(R Z5851 u112 112),Z2541,Z2541⟩,⟨Z3204,(R (R Z7335 u24 24) u40 40),Z3204,Z3204⟩⟩,⟨⟨(R Z1038 u68 68),Z4348,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1799,(R Z5215 u112 112),Z1799,Z1799⟩,⟨Z2657,(R Z6454 u24 24),Z2657,Z2657⟩,⟨Z3327,Z7527,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3434,(R (R (R Z7570 u24 24) u40 40) u85 85),(R u65 Z26 65)⟩,⟨Z1113,Z4412,Z1113,Z1113⟩,⟨(R u108 Z1858 108),Z5322,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2683,Z6546,Z2683,Z2683⟩⟩,⟨⟨Z499,Z3649,(R (R Z7661 u24 24) u40 40),Z499⟩,⟨(R u27 Z1363 27),(R Z4562 u112 112),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2150,Z5487,Z2150,Z2150⟩,⟨(R (R Z2853 u103 103) u120 120),(R (R (R Z7110 u7 7) u24 24) u40 40),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨(R u80 Z700 80),Z3864,Z7766,(R u80 Z700 80)⟩,⟨Z1511,(R Z4712 u120 120),Z1511,Z1511⟩,⟨Z2341,Z5716,Z2341,Z2341⟩,⟨(R u108 Z3097 108),(R Z7240 u40 40),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z920,Z4212,Z920,Z920⟩,⟨(R (R Z1631 u16 16) u24 24),Z5136,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨Z2578,(R (R Z6121 u7 7) u24 24),Z2578,Z2578⟩,⟨Z3253,(R Z7362 u40 40),Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3495,(R Z7592 u85 85),(R u65 Z126 65)⟩,⟨Z1180,(R Z4454 u120 120),Z1180,Z1180⟩,⟨(R u101 Z1893 101),Z5379,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u37 Z2716 37),Z6658,(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R u91 Z546 91),Z3743,(R Z7684 u24 24),(R u91 Z546 91)⟩,⟨(R (R u91 Z1393 91) u123 123),Z4600,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u108 Z2197 108),Z5508,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2931 121),(R Z7132 u7 7),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u80 Z751 80),Z4072,(R Z7806 u40 40),(R u80 Z751 80)⟩,⟨Z1530,Z5058,Z1530,Z1530⟩,⟨(R Z2381 u112 112),Z5760,(R Z2381 u112 112),(R Z2381 u112 112)⟩,⟨Z3155,(R Z7269 u40 40),Z3155,Z3155⟩⟩,⟨⟨Z936,Z4278,Z936,Z936⟩,⟨Z1659,(R Z5165 u112 112),Z1659,Z1659⟩,⟨Z2594,Z6254,Z2594,Z2594⟩,⟨Z3273,Z7395,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u6 (R (R Z272 u2 2) u5 5) 6),Z3564,(R Z7618 u85 85),(R u6 (R (R Z272 u2 2) u5 5) 6)⟩,⟨(R Z1248 u72 72),Z4490,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z1934 101),(R Z5414 u120 120),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2774,(R Z7049 u7 7),Z2774,Z2774⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z3784,(R Z7708 u40 40),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u91 Z1426 91),Z4646,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2264 108),Z5616,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 Z2951 57),(R Z7162 u7 7),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u80 Z806 80),Z4116,Z7839,(R u80 Z806 80)⟩,⟨Z1547,Z5086,Z1547,Z1547⟩,⟨(R (R Z2433 u103 103) u112 112),Z5805,(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,⟨Z3192,Z7317,Z3192,Z3192⟩⟩,⟨⟨(R u4 Z999 4),Z4320,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨Z1752,Z5184,Z1752,Z1752⟩,⟨(R Z2645 u123 123),(R Z6410 u85 85),(R Z2645 u123 123),(R Z2645 u123 123)⟩,⟨(R (R Z3311 u112 112) u120 120),(R Z7508 u24 24),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z450 65),Z3613,(R Z7642 u24 24),(R u65 Z450 65)⟩,⟨Z1324,(R Z4526 u112 112),Z1324,Z1324⟩,⟨(R u121 Z2096 121),Z5464,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2804,(R Z7092 u7 7),Z2804,Z2804⟩⟩,⟨⟨Z666,Z3829,(R Z7742 u40 40),Z666⟩,⟨(R Z1494 u85 85),Z4674,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u37 Z2294 37),Z5675,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7215 u24 24) u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z888,Z4156,Z888,Z888⟩,⟨(R u27 Z1572 27),(R Z5111 u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2551,(R Z5857 u120 120),Z2551,Z2551⟩,⟨Z3208,(R Z7340 u24 24),Z3208,Z3208⟩⟩,⟨⟨Z1044,Z4360,Z1044,Z1044⟩,⟨(R Z1813 u103 103),Z5233,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2661,(R Z6470 u24 24),Z2661,Z2661⟩,⟨Z3339,(R Z7540 u40 40),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3372,(R Z7545 u40 40),(R u1 Z15 1)⟩,⟨(R Z1065 u5 5),Z4372,(R Z1065 u5 5),(R Z1065 u5 5)⟩,⟨Z1821,Z5290,Z1821,Z1821⟩,⟨Z2666,(R Z6491 u24 24),Z2666,Z2666⟩⟩,⟨⟨Z472,Z3620,(R Z7648 u24 24),Z472⟩,⟨Z1344,Z4536,Z1344,Z1344⟩,⟨Z2112,Z5470,Z2112,Z2112⟩,⟨Z2813,(R (R Z7098 u7 7) u85 85),Z2813,Z2813⟩⟩,⟨⟨(R u6 Z676 6),Z3837,(R Z7747 u40 40),(R u6 Z676 6)⟩,⟨Z1500,Z4684,Z1500,Z1500⟩,⟨(R u101 Z2311 101),(R Z5692 u112 112),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3073 u44 44),(R Z7227 u24 24),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z901,Z4168,Z901,Z901⟩,⟨(R u91 Z1590 91),Z5117,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2557,(R Z5865 u120 120),Z2557,Z2557⟩,⟨Z3233,Z7347,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3445,(R (R Z7577 u24 24) u85 85),(R u65 Z31 65)⟩,⟨Z1134,Z4426,Z1134,Z1134⟩,⟨(R u37 Z1875 37),Z5354,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R Z2694 u120 120),(R Z6570 u40 40),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z507,Z3666,(R (R Z7666 u24 24) u40 40),Z507⟩,⟨(R u27 Z1377 27),(R Z4574 u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2157 108),(R Z5493 u112 112),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z2860,(R (R Z7116 u7 7) u24 24),Z2860,Z2860⟩⟩,⟨⟨(R u80 Z709 80),Z3875,(R Z7773 u40 40),(R u80 Z709 80)⟩,⟨Z1516,(R Z4720 u120 120),Z1516,Z1516⟩,⟨Z2351,(R Z5739 u120 120),Z2351,Z2351⟩,⟨(R u57 Z3112 57),Z7247,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z925,Z4242,Z925,Z925⟩,⟨(R u80 Z1642 80),Z5151,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2583,(R (R Z6139 u7 7) u40 40),Z2583,Z2583⟩,⟨(R Z3262 u123 123),(R Z7373 u40 40),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z147 4) 8),Z3515,(R Z7599 u85 85),(R u8 (R u4 Z147 4) 8)⟩,⟨Z1193,Z4464,Z1193,Z1193⟩,⟨(R u101 Z1903 101),(R Z5397 u112 112),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u101 Z2734 101),Z6694,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z557 91),Z3750,Z7691,(R u91 Z557 91)⟩,⟨(R u27 Z1398 27),Z4614,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2207,Z5587,Z2207,Z2207⟩,⟨(R u121 Z2940 121),(R (R Z7137 u7 7) u40 40),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u80 Z757 80),Z4086,(R Z7811 u40 40),(R u80 Z757 80)⟩,⟨Z1536,Z5071,Z1536,Z1536⟩,⟨Z2392,Z5776,Z2392,Z2392⟩,⟨Z3172,Z7280,Z3172,Z3172⟩⟩,⟨⟨(R u91 Z967 91),Z4292,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5173 u112 112),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2621,Z6286,Z2621,Z2621⟩,⟨Z3278,(R Z7492 u85 85),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R (R Z350 u72 72) u103 103),Z3574,(R Z7625 u85 85),(R (R Z350 u72 72) u103 103)⟩,⟨(R (R Z1253 u72 72) u120 120),Z4502,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u37 Z1969 37),Z5443,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2779,(R (R Z7060 u7 7) u40 40),Z2779,Z2779⟩⟩,⟨⟨Z637,Z3810,Z7720,Z637⟩,⟨Z1446,(R Z4656 u112 112),Z1446,Z1446⟩,⟨(R (R u108 Z2272 108) u112 112),(R Z5659 u120 120),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨(R u57 Z2956 57),(R Z7176 u24 24),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R u80 Z826 80) u112 112),Z4128,Z7849,(R (R u80 Z826 80) u112 112)⟩,⟨Z1552,Z5092,Z1552,Z1552⟩,⟨(R u57 Z2490 57),(R (R Z5839 u112 112) u120 120),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3197,(R Z7326 u85 85),Z3197,Z3197⟩⟩,⟨⟨Z1022,Z4328,Z1022,Z1022⟩,⟨Z1762,Z5191,Z1762,Z1762⟩,⟨Z2650,(R Z6430 u85 85),Z2650,Z2650⟩,⟨(R (R Z3316 u112 112) u120 120),(R Z7514 u40 40),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3378,Z7561,(R u65 Z19 65)⟩,⟨Z1100,(R Z4396 u112 112),Z1100,Z1100⟩,⟨Z1845,Z5305,Z1845,Z1845⟩,⟨Z2672,(R Z6503 u40 40),Z2672,Z2672⟩⟩,⟨⟨(R Z481 u2 2),Z3637,(R (R Z7652 u24 24) u40 40),(R Z481 u2 2)⟩,⟨Z1351,Z4544,Z1351,Z1351⟩,⟨Z2134,Z5475,Z2134,Z2134⟩,⟨Z2829,(R (R Z7103 u7 7) u85 85),Z2829,Z2829⟩⟩,⟨⟨(R u6 Z680 6),Z3854,Z7758,(R u6 Z680 6)⟩,⟨Z1504,Z4692,Z1504,Z1504⟩,⟨(R u101 Z2320 101),Z5700,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3077 u44 44),(R Z7232 u24 24),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨(R Z909 u2 2),Z4180,(R Z909 u2 2),(R Z909 u2 2)⟩,⟨(R u91 Z1597 91),Z5127,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2563,Z5872,Z2563,Z2563⟩,⟨Z3240,Z7353,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3460,(R Z7583 u85 85),(R u65 Z69 65)⟩,⟨(R (R Z1144 u70 70) u85 85),Z4436,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u37 Z1882 37),Z5361,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2698 u120 120),(R Z6606 u40 40),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z511,Z3707,(R Z7676 u24 24),Z511⟩,⟨(R u91 Z1381 91),Z4582,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2161,Z5497,Z2161,Z2161⟩,⟨(R Z2881 u24 24),(R Z7122 u7 7),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z722 u70 70),Z3880,Z7788,(R Z722 u70 70)⟩,⟨Z1520,Z4728,Z1520,Z1520⟩,⟨Z2365,(R Z5749 u120 120),Z2365,Z2365⟩,⟨(R u121 Z3137 121),Z7253,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z929,Z4262,Z929,Z929⟩,⟨Z1647,Z5155,Z1647,Z1647⟩,⟨Z2587,(R Z6186 u24 24),Z2587,Z2587⟩,⟨Z3266,Z7383,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z3522,(R Z7603 u85 85),(R u8 (R u4 Z160 4) 8)⟩,⟨(R Z1197 u85 85),Z4470,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1911 37),(R Z5404 u120 120),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2753,Z6710,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z567 4),Z3758,Z7695,(R u4 Z567 4)⟩,⟨(R u27 Z1403 27),(R Z4622 u112 112),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2251 108),Z5595,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2944 121),(R (R Z7147 u7 7) u40 40),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z761,Z4098,(R Z7815 u40 40),Z761⟩,⟨Z1540,Z5078,Z1540,Z1540⟩,⟨Z2406,(R Z5783 u120 120),Z2406,Z2406⟩,⟨Z3178,Z7288,Z3178,Z3178⟩⟩,⟨⟨(R u91 Z977 91),Z4302,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1712,(R Z5177 u112 112),Z1712,Z1712⟩,⟨Z2630,Z6362,Z2630,Z2630⟩,⟨Z3282,(R Z7497 u85 85),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u1 Z417 1),Z3591,(R Z7633 u24 24),(R u1 Z417 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4510,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R (R Z2059 u72 72) u103 103) u112 112),Z5448,(R (R (R Z2059 u72 72) u103 103) u112 112),(R (R (R Z2059 u72 72) u103 103) u112 112)⟩,⟨Z2797,(R (R Z7082 u7 7) u85 85),Z2797,Z2797⟩⟩,⟨⟨(R Z643 u5 5),Z3818,Z7727,(R Z643 u5 5)⟩,⟨Z1457,(R Z4664 u112 112),Z1457,Z1457⟩,⟨Z2276,Z5667,Z2276,Z2276⟩,⟨(R u121 Z2976 121),(R Z7180 u40 40),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z830,Z4140,Z830,Z830⟩,⟨(R u27 Z1559 27),Z5096,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2525 121),(R (R Z5848 u112 112) u120 120),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3201,(R Z7332 u24 24),Z3201,Z3201⟩⟩,⟨⟨Z1033,(R Z4343 u112 112),Z1033,Z1033⟩,⟨Z1787,Z5199,Z1787,Z1787⟩,⟨Z2654,(R Z6442 u85 85),Z2654,Z2654⟩,⟨Z3323,(R Z7523 u40 40),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,Z7566,(R u65 Z23 65)⟩,⟨Z1104,(R Z4406 u120 120),Z1104,Z1104⟩,⟨(R u108 Z1852 108),Z5319,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2677,Z6526,Z2677,Z2677⟩⟩,⟨⟨Z491,Z3644,(R Z7657 u24 24),Z491⟩,⟨Z1356,Z4552,Z1356,Z1356⟩,⟨(R u108 Z2145 108),(R Z5481 u112 112),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2845,(R (R Z7107 u7 7) u24 24),Z2845,Z2845⟩⟩,⟨⟨Z690,Z3861,Z7763,Z690⟩,⟨Z1508,Z4706,Z1508,Z1508⟩,⟨Z2333,Z5708,Z2333,Z2333⟩,⟨(R u108 Z3094 108),(R Z7237 u24 24),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z914,Z4190,Z914,Z914⟩,⟨(R Z1628 u24 24),Z5132,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2573,(R Z6113 u7 7),Z2573,Z2573⟩,⟨Z3247,Z7358,Z3247,Z3247⟩⟩⟩,⟨⟨⟨Z88,Z3488,(R Z7587 u85 85),Z88⟩,⟨Z1148,Z4446,Z1148,Z1148⟩,⟨(R u101 Z1890 101),Z5376,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 Z2710 37),(R Z6621 u40 40),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R u27 Z531 27),Z3719,(R Z7680 u24 24),(R u27 Z531 27)⟩,⟨(R u91 Z1387 91),(R Z4594 u112 112),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2181,(R Z5505 u120 120),Z2181,Z2181⟩,⟨(R u57 Z2915 57),(R Z7128 u7 7),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R (R Z746 u7 7) u16 16),Z3884,(R Z7803 u40 40),(R (R Z746 u7 7) u16 16)⟩,⟨Z1526,Z5015,Z1526,Z1526⟩,⟨(R Z2378 u112 112),Z5756,(R Z2378 u112 112),(R Z2378 u112 112)⟩,⟨(R u121 Z3144 121),(R Z7266 u40 40),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z933,Z4270,Z933,Z933⟩,⟨(R u80 Z1651 80),(R Z5161 u120 120),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2591,Z6218,Z2591,Z2591⟩,⟨Z3270,Z7389,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3531,(R (R Z7609 u40 40) u85 85),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1229,Z4480,Z1229,Z1229⟩,⟨(R u37 (R u6 Z1915 6) 37),(R Z5408 u120 120),(R u37 (R u6 Z1915 6) 37),(R u37 (R u6 Z1915 6) 37)⟩,⟨Z2766,(R Z7043 u7 7),Z2766,Z2766⟩⟩,⟨⟨(R u80 Z603 80),Z3763,Z7702,(R u80 Z603 80)⟩,⟨(R u91 Z1423 91),(R Z4634 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2258 108),Z5606,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2948 57),(R (R Z7151 u7 7) u40 40),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z770,Z4110,Z7836,Z770⟩,⟨Z1544,Z5083,Z1544,Z1544⟩,⟨(R (R Z2429 u103 103) u112 112),Z5788,(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,⟨Z3186,(R Z7307 u85 85),Z3186,Z3186⟩⟩,⟨⟨Z985,Z4310,Z985,Z985⟩,⟨(R Z1735 u2 2),Z5181,(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨(R Z2641 u123 123),Z6393,(R Z2641 u123 123),(R Z2641 u123 123)⟩,⟨Z3294,(R Z7501 u24 24),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z441 65),Z3598,(R Z7638 u24 24),(R u65 Z441 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4518,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u57 Z2067 57),Z5461,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2801 u120 120),(R (R Z7087 u7 7) u40 40),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z656,Z3824,Z7731,Z656⟩,⟨Z1470,(R Z4670 u112 112),Z1470,Z1470⟩,⟨(R u37 Z2287 37),Z5671,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2980 121),Z7209,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4150,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1566 27),Z5103,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2544,(R Z5852 u112 112),Z2544,Z2544⟩,⟨Z3205,(R Z7337 u24 24),Z3205,Z3205⟩⟩,⟨⟨(R Z1039 u68 68),(R Z4354 u120 120),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1801,Z5219,Z1801,Z1801⟩,⟨Z2658,(R (R Z6461 u24 24) u40 40),Z2658,Z2658⟩,⟨Z3328,Z7528,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3437,(R (R Z7572 u24 24) u85 85),(R u65 Z27 65)⟩,⟨(R u6 Z1114 6),Z4416,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u108 Z1861 108),(R Z5323 u120 120),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2687,Z6550,Z2687,Z2687⟩⟩,⟨⟨Z501,Z3651,(R (R Z7662 u24 24) u40 40),Z501⟩,⟨(R u27 Z1365 27),(R Z4564 u112 112),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2152,(R Z5488 u112 112),Z2152,Z2152⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z7112 u7 7) u24 24),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u80 Z701 80),Z3866,Z7767,(R u80 Z701 80)⟩,⟨Z1512,(R Z4714 u120 120),Z1512,Z1512⟩,⟨Z2342,(R (R Z5734 u112 112) u120 120),Z2342,Z2342⟩,⟨(R u108 Z3098 108),Z7242,(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩,⟨⟨Z921,Z4220,Z921,Z921⟩,⟨(R (R Z1632 u16 16) u24 24),Z5137,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨Z2579,(R Z6125 u7 7),Z2579,Z2579⟩,⟨Z3257,Z7366,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3496,(R Z7593 u85 85),(R u65 Z127 65)⟩,⟨Z1181,(R Z4456 u120 120),Z1181,Z1181⟩,⟨(R u101 Z1898 101),Z5381,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u37 Z2720 37),Z6662,(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨(R u91 Z548 91),Z3745,(R Z7685 u24 24),(R u91 Z548 91)⟩,⟨Z1394,(R Z4606 u120 120),Z1394,Z1394⟩,⟨(R u108 Z2198 108),Z5530,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2932 121),(R Z7133 u7 7),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u80 Z752 80),Z4078,(R Z7807 u40 40),(R u80 Z752 80)⟩,⟨Z1531,Z5065,Z1531,Z1531⟩,⟨Z2382,(R Z5772 u112 112),Z2382,Z2382⟩,⟨Z3158,(R Z7270 u40 40),Z3158,Z3158⟩⟩,⟨⟨(R u27 Z941 27),Z4280,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5169,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2600,(R Z6261 u40 40),Z2600,Z2600⟩,⟨Z3274,Z7397,Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z343,Z3566,(R Z7619 u85 85),Z343⟩,⟨(R Z1249 u120 120),Z4492,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u101 Z1936 101),Z5431,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2775,(R Z7050 u7 7),Z2775,Z2775⟩⟩,⟨⟨Z618,Z3786,(R Z7709 u40 40),Z618⟩,⟨(R u91 Z1427 91),Z4648,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2265 108),(R (R Z5634 u112 112) u120 120),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z2952 57),(R Z7167 u7 7),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u80 Z809 80),Z4118,Z7840,(R u80 Z809 80)⟩,⟨Z1548,Z5088,Z1548,Z1548⟩,⟨Z2438,(R Z5812 u120 120),Z2438,Z2438⟩,⟨Z3193,(R (R Z7320 u24 24) u85 85),Z3193,Z3193⟩⟩,⟨⟨(R u4 Z1005 4),Z4322,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1755,(R Z5187 u120 120),Z1755,Z1755⟩,⟨(R Z2646 u123 123),(R Z6414 u85 85),(R Z2646 u123 123),(R Z2646 u123 123)⟩,⟨(R Z3312 u120 120),(R Z7509 u24 24),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨Z455,Z3614,(R Z7643 u24 24),Z455⟩,⟨Z1328,(R Z4527 u112 112),Z1328,Z1328⟩,⟨(R u121 Z2100 121),Z5465,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2805 u120 120),(R Z7094 u7 7),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z668,Z3830,(R Z7743 u40 40),Z668⟩,⟨(R Z1495 u85 85),Z4676,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u37 Z2296 37),Z5677,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7216 u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z892,Z4160,Z892,Z892⟩,⟨(R u91 Z1580 91),Z5112,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2553,(R Z5858 u120 120),Z2553,Z2553⟩,⟨Z3209,(R Z7341 u24 24),Z3209,Z3209⟩⟩,⟨⟨Z1047,Z4362,Z1047,Z1047⟩,⟨(R Z1814 u103 103),Z5256,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2662,(R Z6478 u24 24),Z2662,Z2662⟩,⟨Z3341,(R Z7541 u40 40),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3373,Z7553,(R u1 Z16 1)⟩,⟨(R Z1066 u5 5),Z4380,(R Z1066 u5 5),(R Z1066 u5 5)⟩,⟨(R u4 Z1822 4),(R Z5296 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2667,Z6494,Z2667,Z2667⟩⟩,⟨⟨Z475,Z3632,(R Z7649 u24 24),Z475⟩,⟨Z1345,(R Z4538 u120 120),Z1345,Z1345⟩,⟨Z2117,Z5471,Z2117,Z2117⟩,⟨Z2815,(R (R (R Z7099 u7 7) u40 40) u85 85),Z2815,Z2815⟩⟩,⟨⟨Z677,Z3839,Z7755,Z677⟩,⟨Z1501,Z4686,Z1501,Z1501⟩,⟨(R u101 Z2313 101),(R Z5694 u120 120),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3074,(R Z7228 u24 24),Z3074,Z3074⟩⟩,⟨⟨(R Z904 u2 2),(R Z4174 u120 120),(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R u91 Z1591 91),Z5124,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2558,(R Z5869 u120 120),Z2558,Z2558⟩,⟨Z3234,Z7349,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3446,(R Z7578 u85 85),(R u65 Z32 65)⟩,⟨Z1136,Z4428,Z1136,Z1136⟩,⟨(R u37 Z1876 37),(R Z5356 u112 112),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R Z2695 u120 120),(R Z6571 u40 40),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z508,Z3668,(R Z7673 u24 24),Z508⟩,⟨(R u91 Z1378 91),(R Z4576 u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2158 108),Z5494,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z2861,(R (R Z7117 u7 7) u24 24),Z2861,Z2861⟩⟩,⟨⟨(R u80 Z710 80),Z3876,(R Z7774 u40 40),(R u80 Z710 80)⟩,⟨Z1517,Z4722,Z1517,Z1517⟩,⟨Z2353,Z5742,Z2353,Z2353⟩,⟨(R u57 Z3118 57),(R Z7249 u40 40),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z926,Z4252,Z926,Z926⟩,⟨Z1643,Z5152,Z1643,Z1643⟩,⟨Z2584,(R Z6145 u7 7),Z2584,Z2584⟩,⟨(R Z3263 u123 123),(R Z7374 u40 40),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3517,(R Z7600 u85 85),(R u4 Z149 4)⟩,⟨Z1194,Z4466,Z1194,Z1194⟩,⟨(R (R u101 Z1904 101) u103 103),(R Z5401 u112 112),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R u101 Z2738 101),Z6697,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z558 91),Z3752,Z7692,(R u91 Z558 91)⟩,⟨(R u27 Z1399 27),Z4616,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2211,Z5592,Z2211,Z2211⟩,⟨(R u121 Z2941 121),(R Z7139 u7 7),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u80 Z758 80),Z4088,(R Z7812 u40 40),(R u80 Z758 80)⟩,⟨Z1537,Z5072,Z1537,Z1537⟩,⟨Z2395,Z5778,Z2395,Z2395⟩,⟨Z3173,Z7282,Z3173,Z3173⟩⟩,⟨⟨(R u91 Z970 91),Z4296,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z5174 u112 112) u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2623,(R Z6349 u85 85),Z2623,Z2623⟩,⟨Z3279,(R (R Z7493 u40 40) u85 85),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R Z352 u103 103),Z3575,(R Z7627 u85 85),(R Z352 u103 103)⟩,⟨Z1254,Z4504,Z1254,Z1254⟩,⟨(R u37 Z1970 37),Z5444,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2784,(R Z7064 u7 7),Z2784,Z2784⟩⟩,⟨⟨(R Z639 u5 5),Z3813,Z7722,(R Z639 u5 5)⟩,⟨Z1447,(R (R Z4658 u112 112) u120 120),Z1447,Z1447⟩,⟨(R u108 Z2273 108),Z5661,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z2973 121),Z7177,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u112 112),Z4130,Z7850,(R (R u80 (R Z827 u72 72) 80) u112 112)⟩,⟨Z1553,Z5093,Z1553,Z1553⟩,⟨(R u121 Z2516 121),(R Z5841 u112 112),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3198,(R Z7328 u85 85),Z3198,Z3198⟩⟩,⟨⟨Z1026,Z4332,Z1026,Z1026⟩,⟨Z1763,Z5192,Z1763,Z1763⟩,⟨Z2651,(R Z6434 u85 85),Z2651,Z2651⟩,⟨Z3317,Z7518,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3380,Z7562,(R u65 Z20 65)⟩,⟨(R u6 Z1101 6),Z4398,(R u6 Z1101 6),(R u6 Z1101 6)⟩,⟨(R u108 Z1846 108),Z5310,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2673,Z6517,Z2673,Z2673⟩⟩,⟨⟨(R Z484 u2 2),Z3639,(R Z7654 u24 24),(R Z484 u2 2)⟩,⟨Z1353,Z4546,Z1353,Z1353⟩,⟨Z2135,Z5476,Z2135,Z2135⟩,⟨Z2830,(R (R Z7104 u7 7) u85 85),Z2830,Z2830⟩⟩,⟨⟨Z681,Z3858,Z7759,Z681⟩,⟨Z1505,(R Z4696 u120 120),Z1505,Z1505⟩,⟨(R u101 Z2322 101),(R Z5704 u120 120),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3089,(R Z7233 u24 24),Z3089,Z3089⟩⟩,⟨⟨Z910,Z4182,Z910,Z910⟩,⟨(R u91 Z1598 91),Z5128,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2568,(R Z5923 u40 40),Z2568,Z2568⟩,⟨Z3241,(R Z7354 u40 40),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3462,(R Z7584 u85 85),(R u65 Z70 65)⟩,⟨(R (R Z1145 u70 70) u85 85),Z4438,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u37 Z1883 37),Z5367,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2699 u120 120),(R Z6610 u40 40),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3713,(R Z7677 u24 24),(R u27 Z518 27)⟩,⟨(R u91 Z1383 91),Z4584,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2163,(R Z5499 u120 120),Z2163,Z2163⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7124 u7 7),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z724,Z3881,Z7791,Z724⟩,⟨Z1521,Z4732,Z1521,Z1521⟩,⟨Z2374,Z5750,Z2374,Z2374⟩,⟨(R u121 Z3138 121),Z7255,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z930,Z4264,Z930,Z930⟩,⟨(R u80 Z1648 80),Z5156,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2588,Z6191,Z2588,Z2588⟩,⟨Z3267,Z7384,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3524,(R (R Z7606 u40 40) u85 85),(R u4 Z161 4)⟩,⟨(R Z1198 u85 85),Z4472,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 (R u6 Z1912 6) 37),Z5405,(R u37 (R u6 Z1912 6) 37),(R u37 (R u6 Z1912 6) 37)⟩,⟨Z2760,(R Z7039 u7 7),Z2760,Z2760⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3760,Z7696,(R (R Z588 u16 16) u44 44)⟩,⟨(R u27 Z1404 27),(R Z4624 u112 112),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2252 108),Z5596,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R (R u121 Z2945 121) u123 123),(R (R Z7148 u7 7) u40 40),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨Z764,Z4104,(R Z7816 u40 40),Z764⟩,⟨Z1541,Z5079,Z1541,Z1541⟩,⟨Z2420,(R Z5784 u120 120),Z2420,Z2420⟩,⟨Z3180,Z7289,Z3180,Z3180⟩⟩,⟨⟨(R u91 Z979 91),Z4304,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1726,Z5178,Z1726,Z1726⟩,⟨Z2632,(R Z6369 u40 40),Z2632,Z2632⟩,⟨Z3283,(R Z7498 u85 85),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z424 1),Z3593,(R Z7634 u24 24),(R u1 Z424 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4512,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R (R Z2060 u72 72) u103 103) u120 120),Z5452,(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R (R Z2060 u72 72) u103 103) u120 120)⟩,⟨Z2798,(R (R Z7083 u7 7) u24 24),Z2798,Z2798⟩⟩,⟨⟨Z645,Z3820,Z7728,Z645⟩,⟨Z1461,(R Z4666 u112 112),Z1461,Z1461⟩,⟨(R u37 Z2278 37),(R Z5668 u120 120),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2977 121),Z7182,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u1 Z836 1),Z4142,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u27 Z1560 27),(R Z5098 u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2529 121),(R (R Z5849 u112 112) u120 120),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3202,(R Z7333 u24 24),Z3202,Z3202⟩⟩,⟨⟨(R Z1036 u68 68),(R Z4344 u112 112),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1788,Z5212,Z1788,Z1788⟩,⟨Z2655,(R Z6446 u85 85),Z2655,Z2655⟩,⟨Z3325,Z7525,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3432,(R (R Z7567 u24 24) u85 85),(R u65 Z24 65)⟩,⟨(R u6 Z1105 6),(R Z4408 u120 120),(R u6 Z1105 6),(R u6 Z1105 6)⟩,⟨(R u108 Z1855 108),(R Z5320 u112 112),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2681,Z6534,Z2681,Z2681⟩⟩,⟨⟨Z495,Z3645,(R Z7658 u24 24),Z495⟩,⟨Z1357,Z4554,Z1357,Z1357⟩,⟨(R u108 Z2147 108),Z5485,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z2847,(R (R Z7108 u7 7) u24 24),Z2847,Z2847⟩⟩,⟨⟨(R u6 Z691 6),Z3862,Z7764,(R u6 Z691 6)⟩,⟨Z1509,Z4708,Z1509,Z1509⟩,⟨Z2336,Z5711,Z2336,Z2336⟩,⟨(R u108 Z3095 108),Z7238,(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨Z916,Z4192,Z916,Z916⟩,⟨(R Z1629 u16 16),(R Z5134 u120 120),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2574,(R (R Z6117 u7 7) u85 85),Z2574,Z2574⟩,⟨Z3251,Z7359,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3489,(R (R Z7589 u40 40) u85 85),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1161,Z4448,Z1161,Z1161⟩,⟨(R u101 Z1891 101),Z5377,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 Z2712 37),(R Z6622 u40 40),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u91 Z541 91),Z3724,(R Z7681 u24 24),(R u91 Z541 91)⟩,⟨(R u91 Z1388 91),(R Z4596 u112 112),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2193 u44 44),Z5506,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2924 57),(R (R Z7129 u7 7) u40 40),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z747 u16 16),Z4060,(R Z7804 u40 40),(R Z747 u16 16)⟩,⟨Z1527,Z5020,Z1527,Z1527⟩,⟨(R Z2379 u112 112),(R Z5757 u120 120),(R Z2379 u112 112),(R Z2379 u112 112)⟩,⟨(R u121 Z3149 121),(R Z7267 u40 40),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z934,Z4272,Z934,Z934⟩,⟨(R u80 Z1652 80),Z5162,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2592,Z6226,Z2592,Z2592⟩,⟨Z3271,Z7392,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u8 (R u6 Z261 6) 8),Z3539,(R (R Z7610 u40 40) u85 85),(R u8 (R u6 Z261 6) 8)⟩,⟨Z1232,(R Z4486 u112 112),Z1232,Z1232⟩,⟨(R u101 Z1932 101),Z5409,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2768,(R (R Z7045 u7 7) u40 40),Z2768,Z2768⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z3764,(R Z7706 u40 40),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u91 Z1424 91),Z4638,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2259 108),Z5608,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z2949 57),(R Z7159 u7 7),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z776,Z4112,Z7837,Z776⟩,⟨Z1545,(R Z5084 u120 120),Z1545,Z1545⟩,⟨(R (R Z2430 u103 103) u112 112),(R Z5796 u112 112),(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,⟨Z3187,(R Z7312 u40 40),Z3187,Z3187⟩⟩,⟨⟨Z989,Z4312,Z989,Z989⟩,⟨(R Z1737 u2 2),Z5182,(R Z1737 u2 2),(R Z1737 u2 2)⟩,⟨(R Z2642 u123 123),(R (R Z6402 u24 24) u85 85),(R Z2642 u123 123),(R Z2642 u123 123)⟩,⟨Z3297,(R Z7502 u24 24),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z443 65),Z3602,(R Z7639 u24 24),(R u65 Z443 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4520,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2086,Z5462,Z2086,Z2086⟩,⟨(R Z2802 u120 120),(R Z7089 u7 7),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z660,Z3825,(R Z7733 u40 40),Z660⟩,⟨Z1476,(R Z4671 u112 112),Z1476,Z1476⟩,⟨(R u37 Z2290 37),(R Z5673 u112 112),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2981 121),Z7211,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z883,Z4151,Z883,Z883⟩,⟨(R u27 Z1570 27),Z5106,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2545,(R Z5853 u120 120),Z2545,Z2545⟩,⟨Z3206,(R Z7338 u24 24),Z3206,Z3206⟩⟩,⟨⟨(R Z1040 u68 68),(R Z4356 u120 120),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1811,Z5220,Z1811,Z1811⟩,⟨Z2659,(R (R Z6462 u24 24) u40 40),Z2659,Z2659⟩,⟨Z3331,(R Z7531 u40 40),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3439,(R (R Z7573 u24 24) u85 85),(R u65 Z28 65)⟩,⟨(R u6 Z1115 6),Z4420,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R Z1867 u68 68),Z5324,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2688,Z6554,Z2688,Z2688⟩⟩,⟨⟨Z504,Z3661,(R (R Z7663 u24 24) u40 40),Z504⟩,⟨(R u27 Z1371 27),Z4566,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2154 108),(R (R Z5490 u112 112) u120 120),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R (R Z2856 u103 103) u120 120),(R (R Z7113 u7 7) u24 24),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨Z703,Z3868,(R Z7770 u40 40),Z703⟩,⟨Z1513,(R Z4716 u120 120),Z1513,Z1513⟩,⟨Z2345,(R Z5735 u112 112),Z2345,Z2345⟩,⟨(R Z3100 u123 123),Z7243,(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨Z922,(R Z4228 u112 112),Z922,Z922⟩,⟨Z1634,Z5146,Z1634,Z1634⟩,⟨Z2580,(R Z6130 u7 7),Z2580,Z2580⟩,⟨(R Z3258 u123 123),Z7367,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3509,(R Z7594 u85 85),(R u65 Z129 65)⟩,⟨Z1182,Z4458,Z1182,Z1182⟩,⟨(R u101 Z1899 101),(R Z5383 u112 112),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2722,Z6666,Z2722,Z2722⟩⟩,⟨⟨(R u91 Z550 91),Z3746,(R Z7686 u24 24),(R u91 Z550 91)⟩,⟨(R u27 Z1395 27),(R Z4608 u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2201 108),Z5545,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2933 121),(R Z7134 u7 7),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u80 Z753 80),Z4080,(R Z7808 u40 40),(R u80 Z753 80)⟩,⟨Z1533,(R Z5066 u112 112),Z1533,Z1533⟩,⟨Z2383,(R Z5773 u112 112),Z2383,Z2383⟩,⟨Z3161,(R Z7271 u40 40),Z3161,Z3161⟩⟩,⟨⟨(R u27 Z945 27),(R Z4286 u112 112),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5170,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2606,(R Z6262 u40 40),Z2606,Z2606⟩,⟨Z3275,(R (R Z7489 u24 24) u85 85),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R Z347 u72 72),Z3568,(R Z7620 u85 85),(R Z347 u72 72)⟩,⟨(R (R Z1250 u72 72) u120 120),Z4496,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u101 Z1937 101),Z5432,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2776,(R Z7052 u7 7),Z2776,Z2776⟩⟩,⟨⟨Z621,Z3787,(R Z7710 u40 40),Z621⟩,⟨(R u91 Z1428 91),(R Z4650 u112 112),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2269 108),(R Z5637 u112 112),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z2953 57),(R Z7169 u7 7),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u80 Z815 80),Z4120,Z7841,(R u80 Z815 80)⟩,⟨Z1549,Z5089,Z1549,Z1549⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),Z5814,(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨Z3194,(R Z7321 u85 85),Z3194,Z3194⟩⟩,⟨⟨(R Z1011 u24 24),Z4324,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1759,(R Z5188 u120 120),Z1759,Z1759⟩,⟨Z2647,(R (R Z6417 u40 40) u85 85),Z2647,Z2647⟩,⟨(R Z3313 u112 112),(R Z7510 u24 24),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩⟩,⟨⟨⟨Z459,Z3615,(R (R Z7644 u24 24) u40 40),Z459⟩,⟨Z1329,(R Z4528 u112 112),Z1329,Z1329⟩,⟨(R u121 Z2102 121),(R Z5466 u112 112),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2806,(R (R (R Z7095 u7 7) u24 24) u85 85),Z2806,Z2806⟩⟩,⟨⟨Z669,Z3832,(R Z7744 u40 40),Z669⟩,⟨Z1496,(R Z4678 u120 120),Z1496,Z1496⟩,⟨(R u101 Z2304 101),Z5678,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7219 u40 40) u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z894,(R Z4162 u112 112),Z894,Z894⟩,⟨(R u91 Z1584 91),Z5113,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2554,(R Z5859 u120 120),Z2554,Z2554⟩,⟨Z3210,(R Z7342 u24 24),Z3210,Z3210⟩⟩,⟨⟨Z1051,Z4364,Z1051,Z1051⟩,⟨Z1815,Z5275,Z1815,Z1815⟩,⟨Z2663,(R Z6482 u24 24),Z2663,Z2663⟩,⟨Z3351,(R Z7542 u40 40),Z3351,Z3351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40864 ok40864)
