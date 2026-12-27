import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s16693 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1153024867290284046) (lf 57349) (lf 57349)) (lf 1515687) (lf 16980484285) (lf 103366106218556)) (node (node (lf 10134659219) (lf 1044916484390453268) (lf 10134659219) (lf 10134659219)) (lf 9445602264933595545776) (lf 3195205) (lf 1152996279987585032)) (node (node (lf 12684861581) (lf 1062939679395774500) (lf 12684861581) (lf 12684861581)) (lf 15504007331) (lf 1035920280788975656) (lf 693631310173945868)) (node (node (lf 59926672416805) (lf 127550328717380) (lf 59926672416805) (lf 59926672416805)) (lf 62129856946281) (lf 1144050653250650224) (lf 76972122750988))) (node (node (node (lf 4630585349) (lf 129749620555790) (lf 4630585349) (lf 4630585349)) (lf 16711622837) (lf 70927023743041) (lf 135805524607044)) (node (node (lf 7822122132367603810436) (lf 8560081968405024210970) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12175328519691929403402) (lf 3211609) (lf 6493992579054663139336)) (node (node (lf 1351717) (lf 1153018270220582960) (lf 1351717) (lf 1351717)) (lf 1099005867797004452) (lf 1116987273641852972) (lf 666609715362562060)) (node (node (lf 15906218125) (lf 127550731649094) (lf 15906218125) (lf 15906218125)) (lf 2023651) (lf 846775145632071692) (lf 1062926485256241164))) (node (node (node (lf 4764803079) (lf 693635713857699860) (lf 4764803079) (lf 4764803079)) (lf 68723839311925) (lf 141304291852480) (lf 135805256188008)) (node (node (lf 84122774184073) (lf 84669778034714) (lf 84122774184073) (lf 84122774184073)) (lf 16510541974) (lf 3424627) (lf 792708308590264328)) (node (node (lf 15503532199) (lf 9445777897618454413360) (lf 15503532199) (lf 15503532199)) (lf 62129454227497) (lf 1135009369001033786) (lf 738667309266403340)) (node (lf 26941189365801) (lf 16443547861) (lf 12013043726) (lf 84667093172238))) (node (node (node (lf 81000834017453136196747268) (lf 9445525680646158417940) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 12953575611) (lf 3457297) (lf 8559919828922833928200)) (node (node (lf 33537051025429) (lf 846766897281597476) (lf 33537051025429) (lf 33537051025429)) (lf 2064596) (lf 7895990175650529263644) (lf 1152996279988027400)) (node (node (lf 128104984289445) (lf 103360401965116) (lf 128104984289445) (lf 128104984289445)) (lf 110016382146554406048989228) (lf 1035953265466703968) (lf 9445525676248111906828)) (node (lf 1532083) (lf 1121531563521933496) (lf 1112518860265586708) (lf 846773490995822606)))) (node (node (node (node (lf 77978150488493595035746308) (lf 127550328700942) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1466519) (lf 115457138711704186634616894) (lf 1044938479656304700)) (node (node (lf 7748434236364146507923) (lf 8707908119275567382548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11953868503918561476612) (lf 3342661) (lf 6936642379230459625480)) (node (node (lf 12819095707) (lf 846773492874969136) (lf 12819095707) (lf 12819095707)) (lf 59930430971973) (lf 8412526040109193527340) (lf 76970511679500)) (node (node (lf 33538124849165) (lf 127550328864836) (lf 33538124849165) (lf 33538124849165)) (lf 62129856913457) (lf 98415418048520) (lf 1152998479011299340))) (node (node (node (lf 2483200005) (lf 129749620604942) (lf 2483200005) (lf 2483200005)) (lf 12416524441) (lf 70926889590849) (lf 16576659526)) (node (node (lf 10268893331) (lf 846761398247063578) (lf 10268893331) (lf 10268893331)) (lf 6107619411) (lf 3318163) (lf 738665111585325064)) (node (node (lf 99517145063587) (lf 1062946276331012144) (lf 99517145063587) (lf 99517145063587)) (lf 61029942616135) (lf 963865985285799982) (lf 8707529812508821061644)) (node (node (lf 103915728511117) (lf 1153049056546455640) (lf 103915728511117) (lf 103915728511117)) (lf 2056403) (lf 98415686647820) (lf 792714901499052046))) (node (node (node (lf 11208302727) (lf 738671708655091732) (lf 11208302727) (lf 11208302727)) (lf 95509714830349899919687708) (lf 3178761) (lf 135805524623468)) (node (node (lf 101715094446217) (lf 792723698934480932) (lf 101715094446217) (lf 101715094446217)) (lf 66526963769431) (lf 3187075) (lf 846751502642413576)) (node (node (lf 15503515783) (lf 103359999148092) (lf 15503515783) (lf 15503515783)) (lf 13282160193960349040680) (lf 1144019866924875840) (lf 8560027917512914272268)) (node (lf 3288703017) (lf 1040503) (lf 16576462862) (lf 1062934181702746126))) (node (node (node (lf 11544002701) (lf 8707709960891962720276) (lf 11544002701) (lf 11544002701)) (lf 12819325103) (lf 3277077) (lf 666607512983814152)) (node (node (lf 1286299) (lf 90166262267940) (lf 1286299) (lf 1286299)) (lf 16913170588) (lf 85769423945756) (lf 1062924286098604040)) (node (node (lf 128105521225897) (lf 1153024867290513468) (lf 128105521225897) (lf 128105521225897)) (lf 139104127590573) (lf 138546787516512) (lf 846753702068322316)) (node (lf 33538661720085) (lf 16980598971) (lf 135800692457508) (lf 96763331870734)))) (node (node (node (node (lf 1204359) (lf 5906153486) (lf 1204359) (lf 1204359)) (lf 2023591) (lf 140754603131070) (lf 12013060164)) (node (node (lf 83418980840616371656237074) (lf 1153002877058138132) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (lf 1468229559387742274) (lf 3260743) (lf 6493947543058389352456)) (node (node (lf 12886196380) (lf 846773494351364144) (lf 12886196380) (lf 12886196380)) (lf 64328208785445) (lf 8412679162496524402732) (lf 1062926485121253388)) (node (node (lf 11879686309) (lf 127550328913988) (lf 11879686309) (lf 11879686309)) (lf 70926084153393) (lf 1044933528968298504) (lf 76973196640268))) (node (node (node (lf 10000343173) (lf 127550731649038) (lf 10000343173) (lf 10000343173)) (lf 12819341499) (lf 70926621089889) (lf 12013387864)) (node (node (lf 10671546515) (lf 84668301475866) (lf 10671546515) (lf 10671546515)) (lf 1744981) (lf 3195245) (lf 738665113061720072)) (node (node (lf 6641602578041397330052) (lf 1062946276331159600) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1908841) (lf 963869283820683316) (lf 693631312992616460)) (node (node (lf 8707709976289488437388) (lf 129749754937438) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 9224480056518695862450) (lf 1044933529236733964) (lf 81369766199310))) (node (node (node (lf 10268778629) (lf 6936768486617095995412) (lf 10268778629) (lf 10268778629)) (lf 106115557138605) (lf 3244301) (lf 5460866824533992112136)) (node (node (lf 85232590831888008332066826) (lf 8560081973902582349860) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 53332287332377) (lf 8412490000317058220056) (lf 846751504118808584)) (node (node (lf 57727649128485) (lf 103361475543100) (lf 57727649128485) (lf 57727649128485)) (lf 16712016101) (lf 963886874932985940) (lf 6936768482219049484300)) (node (lf 106114751766697) (lf 2023639) (lf 16576659470) (lf 90164517175310))) (node (node (node (lf 1006739465) (lf 81370169245716) (lf 1006739465) (lf 1006739465)) (lf 17114325167) (lf 3277083) (lf 846751500762988552)) (node (node (lf 12684861595) (lf 1062939679261245476) (lf 12684861595) (lf 12684861595)) (lf 52232909938719) (lf 1116978477548830748) (lf 74774173433864)) (node (node (lf 12550791341) (lf 8707908141265799938108) (lf 12550791341) (lf 12550791341)) (lf 16913375404) (lf 1035953266137808996) (lf 76970512121868)) (node (lf 103915996881045) (lf 70926889492541) (lf 1062947929356861476) (lf 1153018270220419086)))) (node (node (node (node (lf 1089541) (lf 7382548494) (lf 1089541) (lf 1089541)) (lf 8120639529) (lf 70927023808625) (lf 16576659524)) (node (node (lf 117108257235091) (lf 792718201376342042) (lf 117108257235091) (lf 117108257235091)) (lf 1900680) (lf 3195211) (lf 693629115311538184)) (node (node (lf 11208532131) (lf 96763332034608) (lf 11208532131) (lf 11208532131)) (lf 130307766132901) (lf 1144008871808598060) (lf 6051198665889813790732)) (node (node (lf 12684992677) (lf 127550731649092) (lf 12684992677) (lf 12684992677)) (lf 2007267) (lf 135798813736968) (lf 76973196689420))) (node (node (node (lf 11074183301) (lf 6051225691885624573972) (lf 11074183301) (lf 11074183301)) (lf 1548349) (lf 116061638510494949099438144) (lf 16576790622)) (node (node (lf 14429642887) (lf 84669777870874) (lf 14429642887) (lf 14429642887)) (lf 134154714497172) (lf 3244399) (lf 792708307113869320)) (node (node (lf 8412526040113556504708) (lf 1062946276331208752) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 66528037642343) (lf 1144013269855109172) (lf 8559982881516640485388)) (node (lf 11879702695) (lf 16712114357) (lf 135799082172428) (lf 81371242594318))) (node (node (node (lf 122891) (lf 792714904586289172) (lf 122891) (lf 122891)) (lf 7084401006900703232156) (lf 3211535) (lf 630578719186059272)) (node (node (lf 102265185861787) (lf 846766894597242916) (lf 102265185861787) (lf 102265185861787)) (lf 12691792317210438565912) (lf 9150539907251877609496) (lf 74773099479048)) (node (node (lf 97318121824393) (lf 1044938474622861372) (lf 97318121824393) (lf 97318121824393)) (lf 7449976939) (lf 117655261151318) (lf 792710506539778060)) (node (lf 105564995961000) (lf 141303956185273) (lf 135805524606990) (lf 1044925280483049486))) (node (node (node (lf 149536802717708) (lf 1153002877057794068) (lf 149536802717708) (lf 149536802717708)) (lf 12953575601) (lf 3473717) (lf 74773099036680)) (node (node (lf 12684861581) (lf 90167336173604) (lf 12684861581) (lf 12684861581)) (lf 12913288357382577635358) (lf 1144006672785342504) (lf 9445777875628221857800)) (node (node (lf 12483674274) (lf 9445795918614033694780) (lf 12483674274) (lf 12483674274)) (lf 13503584177088541573222) (lf 9372063007504822370404) (lf 1062926485121695756)) (node (lf 9002839869819446395028) (lf 17249050861) (lf 135801497747504) (lf 103360401735694))))) (node (node (node (node (node (lf 155653) (lf 4698177550) (lf 155653) (lf 155653)) (lf 1515671) (lf 9445872513900345131196) (lf 135802303217724)) (node (node (lf 10403094675) (lf 1062930883168370708) (lf 10403094675) (lf 10403094675)) (lf 565315) (lf 3227973) (lf 5682263782215928414216)) (node (node (lf 1302559) (lf 1153011673151160356) (lf 1302559) (lf 1302559)) (lf 1876069) (lf 9150620980841263448104) (lf 738667307118739468)) (node (node (lf 33538393350157) (lf 129749620408388) (lf 33538393350157) (lf 33538393350157)) (lf 70926084202605) (lf 806221308240166920) (lf 1044912086343794700))) (node (node (node (lf 1409392645) (lf 7382695950) (lf 1409392645) (lf 1409392645)) (lf 12953526441) (lf 70927023611969) (lf 12013387844)) (node (node (lf 7822230220957885309074) (lf 8707655920994969059354) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 7315497029) (lf 3277145) (lf 6936714436824497684488)) (node (node (lf 55528894308389) (lf 96762929397808) (lf 55528894308389) (lf 55528894308389)) (lf 1099008066820260004) (lf 1144008871808729132) (lf 666609716570521612)) (node (node (lf 103915728511141) (lf 129749754937414) (lf 103915728511141) (lf 103915728511141)) (lf 2023635) (lf 98415686483980) (lf 9445795892225754628108))) (node (node (node (lf 4764852231) (lf 6493992585651732906004) (lf 4764852231) (lf 4764852231)) (lf 68723839311917) (lf 141304157634752) (lf 1153049059969204328)) (node (node (lf 10268893321) (lf 9445777885523826507802) (lf 10268893321) (lf 10268893321)) (lf 53332287348821) (lf 3252619) (lf 9445525674049088651272)) (node (node (lf 11745419427) (lf 1062946276465541168) (lf 11745419427) (lf 11745419427)) (lf 66527500738601) (lf 105560633245760) (lf 738667309400621068)) (node (lf 3288719405) (lf 16443547829) (lf 7986511886) (lf 84668301131790))) (node (node (node (lf 94568470126724) (lf 846758098370002964) (lf 94568470126724) (lf 94568470126724)) (lf 12953575599) (lf 3490065) (lf 8707493781512778776584)) (node (node (lf 33537051025421) (lf 9445579732637779984420) (lf 33537051025421) (lf 33537051025421)) (lf 1736860) (lf 7896017197248293535772) (lf 1062924286098456584)) (node (node (lf 101716168319113) (lf 1044938474623008828) (lf 101716168319113) (lf 101716168319113)) (lf 110016824881924623630434348) (lf 1117018059967332448) (lf 846753700323491852)) (node (lf 1466531) (lf 1153058410315186360) (lf 846775147242684452) (lf 96761587040270)))) (node (node (node (node (lf 1106053) (lf 129749620391950) (lf 1106053) (lf 1106053)) (lf 1564839) (lf 140754603163894) (lf 1112516663926652988)) (node (node (lf 1220629) (lf 1044916484793237524) (lf 1220629) (lf 1220629)) (lf 11953940561512599404548) (lf 3162439) (lf 666607516205088776)) (node (node (lf 104464276209814) (lf 846773493277622320) (lf 104464276209814) (lf 104464276209814)) (lf 59930430971941) (lf 8412553061706957799468) (lf 76971719639052)) (node (node (lf 59927477723173) (lf 129749620555844) (lf 59927477723173) (lf 59927477723173)) (lf 70926084202545) (lf 135798813409288) (lf 76972122898444))) (node (node (node (lf 4630683653) (lf 7382745102) (lf 4630683653) (lf 4630683653)) (lf 16711622825) (lf 70926889525345) (lf 12013387846)) (node (node (lf 10671562903) (lf 8560136011600552755226) (lf 10671562903) (lf 10671562903)) (lf 14430150867) (lf 3514795) (lf 738665111987978248)) (node (node (lf 125906229436579) (lf 96764405792816) (lf 125906229436579) (lf 125906229436579)) (lf 135255501365474) (lf 837768493180338228) (lf 666609718046916620)) (node (node (lf 130304812916909) (lf 129749754937432) (lf 130304812916909) (lf 130304812916909)) (lf 1859795) (lf 135799081992204) (lf 846758097832804366))) (node (node (node (lf 1122313) (lf 738671709057744916) (lf 1122313) (lf 1122313)) (lf 139101174472891) (lf 3326217) (lf 140749501890670)) (node (node (lf 12416393353) (lf 792723699068698660) (lf 12416393353) (lf 12416393353)) (lf 53332287348761) (lf 3219847) (lf 846751503045066760)) (node (node (lf 8486285992611741450374) (lf 103360401801276) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13282196226605860044840) (lf 1116998268758130752) (lf 8707601870102859120652)) (node (lf 4362477613) (lf 2040055) (lf 12013207566) (lf 84669777526798))) (node (node (node (lf 94568470126724) (lf 9445579723841686962196) (lf 94568470126724) (lf 94568470126724)) (lf 12819325087) (lf 3162395) (lf 693629111150690312)) (node (node (lf 103914386186389) (lf 1044925280483311652) (lf 103914386186389) (lf 103914386186389)) (lf 53332690034775) (lf 1116978477548699676) (lf 74774173384712)) (node (node (lf 128104984289417) (lf 1044938474623057980) (lf 128104984289417) (lf 128104984289417)) (lf 16913375460) (lf 139646433362016) (lf 8707709956493916209164)) (node (lf 93091568025198314593337380) (lf 17114816699) (lf 135800692654116) (lf 1044931877552914446)))) (node (node (node (node (lf 1335431) (lf 6308806670) (lf 1335431) (lf 1335431)) (lf 2023575) (lf 140204511772862) (lf 16576462916)) (node (node (lf 83418980840616371454885892) (lf 738675005847797786) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1468220762288046086) (lf 3293511) (lf 6936669400828223897608)) (node (node (lf 12886196376) (lf 9445579739234849751088) (lf 12886196376) (lf 12886196376)) (lf 130307766132963) (lf 1026915279752134700) (lf 76973196034060)) (node (node (lf 12685025453) (lf 129749620604996) (lf 12685025453) (lf 12685025453)) (lf 111830139851395718072385586) (lf 1112516660436992008) (lf 1152998479011446796))) (node (node (node (lf 11074084997) (lf 1153049056546455566) (lf 11074084997) (lf 11074084997)) (lf 12685107355) (lf 70926621089857) (lf 16576790616)) (node (node (lf 14429642899) (lf 84668704129050) (lf 14429642899) (lf 14429642899)) (lf 48933972254741) (lf 3244397) (lf 6936768480020026228744)) (node (node (lf 8412526040113757855906) (lf 96764405940272) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 62129454243941) (lf 9371909858729212428340) (lf 693631313126834188)) (node (lf 1433647) (lf 16980582645) (lf 1112516660705427468) (lf 81370168852494))) (node (node (node (lf 11342651529) (lf 792714902841458708) (lf 11342651529) (lf 11342651529)) (lf 106115557138589) (lf 3293453) (lf 5682227753418909384712)) (node (node (lf 85232590957988797898440714) (lf 8707655926492527198244) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 66526426865689) (lf 7822230218754297856024) (lf 9445579717244617195528)) (node (node (lf 57727112224777) (lf 1153024867290349628) (lf 57727112224777) (lf 57727112224777)) (lf 15638241449) (lf 9150548947436481200212) (lf 792710504794947596)) (node (lf 864788446912544936) (lf 2039929) (lf 127555362160654) (lf 90164651393038))) (node (node (node (lf 3288457229) (lf 1044916484390289428) (lf 3288457229) (lf 3288457229)) (lf 17114325151) (lf 3326235) (lf 74771354206216)) (node (node (lf 10537312397) (lf 90167336026148) (lf 10537312397) (lf 10537312397)) (lf 12913288357932669026390) (lf 1144000075715706908) (lf 1152996279988240392)) (node (node (lf 102266259734690) (lf 1044938475025793084) (lf 102266259734690) (lf 102266259734690)) (lf 62129856897071) (lf 9150621013826612281444) (lf 76971720081420)) (node (lf 134702859460773) (lf 17249050875) (lf 1112518861339328548) (lf 103358656905230)))) (node (node (node (node (lf 872488965) (lf 140746078863374) (lf 872488965) (lf 872488965)) (lf 12953526453) (lf 70927023808609) (lf 127555362160708)) (node (node (lf 117108257235077) (lf 792718201510559770) (lf 117108257235077) (lf 117108257235077)) (lf 745549) (lf 3244363) (lf 693629115714191368)) (node (node (lf 1351843) (lf 1044931877553078320) (lf 1351843) (lf 1351843)) (lf 134706081079461) (lf 8486529189186280128556) (lf 6493920523659648335884)) (node (node (lf 11611185293) (lf 140746079191108) (lf 11611185293) (lf 11611185293)) (lf 2007251) (lf 135799081385996) (lf 1152998479011495948))) (node (node (node (lf 738671712145571973) (lf 6493947549655459119124) (lf 738671712145571973) (lf 738671712145571973)) (lf 35738222026805) (lf 141304359002305) (lf 1062977067421630568)) (node (node (lf 1253401) (lf 1153006175592677402) (lf 1253401) (lf 1253401)) (lf 52232775721031) (lf 3285391) (lf 792708307516522504)) (node (node (lf 8412526040113757855876) (lf 96764405989424) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 62129454243881) (lf 1144013269855240244) (lf 8707556834106585333772)) (node (lf 12819243183) (lf 16980549861) (lf 1153019920293822476) (lf 792718200033984526))) (node (node (node (lf 221195) (lf 8560081965106489327636) (lf 221195) (lf 221195)) (lf 9298023808194401632412) (lf 3244303) (lf 630578719320277000)) (node (node (lf 102265051635858) (lf 846766895805202468) (lf 102265051635858) (lf 102265051635858)) (lf 12691900403601495457816) (lf 963853889584152600) (lf 1044909887320522760)) (node (node (lf 128104984289447) (lf 1062952873400778812) (lf 128104984289447) (lf 128104984289447)) (lf 1941613) (lf 1117010363385905238) (lf 8560081960708442816524)) (node (lf 105564995944616) (lf 1153058410315284712) (lf 12013387790) (lf 1062939679260966926))) (node (node (node (lf 149536802717704) (lf 81369766608916) (lf 149536802717704) (lf 149536802717704)) (lf 12953559217) (lf 3309885) (lf 1044909887320080392)) (node (node (lf 1286285) (lf 1044925280483524644) (lf 1286285) (lf 1286285)) (lf 70925010329689) (lf 8486529186987256873000) (lf 1062924286232985608)) (node (node (lf 1417261) (lf 1153024867290693692) (lf 1417261) (lf 1417261)) (lf 13503521126143666995246) (lf 9372081021903331885156) (lf 76973196476428)) (node (lf 9002857884217955877012) (lf 17249050813) (lf 135801497763888) (lf 1044938474622779406))))) (node (node (node (node (node (lf 286727) (lf 5906137102) (lf 286727) (lf 286727)) (lf 1564851) (lf 2089087) (lf 103366106267708)) (node (node (lf 14161191059) (lf 81371243151380) (lf 14161191059) (lf 14161191059)) (lf 581699) (lf 3260741) (lf 6051198663690790535176)) (node (node (lf 52228882915343) (lf 846773491532791856) (lf 52228882915343) (lf 52228882915343)) (lf 59930430972003) (lf 1116985074618597416) (lf 792710503452491788)) (node (node (lf 59927477755949) (lf 7382548548) (lf 59927477755949) (lf 59927477755949)) (lf 62129856946225) (lf 806234502379896840) (lf 1062926485121712140))) (node (node (node (lf 2483134469) (lf 140746079010830) (lf 2483134469) (lf 2483134469)) (lf 12953526425) (lf 70926889590897) (lf 16576790596)) (node (node (lf 7822230218758660702340) (lf 9445525683944693301274) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 5167947789) (lf 3162463) (lf 738665110243147784)) (node (node (lf 88255274378863047984037892) (lf 96763332050992) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1099008067021611172) (lf 9372062976718496792620) (lf 666609716973174796)) (node (node (lf 97318390243469) (lf 1062977062656868440) (lf 97318390243469) (lf 97318390243469)) (lf 2023603) (lf 98415686500364) (lf 1152998479011627020))) (node (node (node (lf 4765048839) (lf 738671707312914452) (lf 4765048839) (lf 4765048839)) (lf 68723570810925) (lf 3260675) (lf 1153057309863182440)) (node (node (lf 10268876937) (lf 1153006175593021466) (lf 10268876937) (lf 10268876937)) (lf 66526426882133) (lf 3424633) (lf 846751501300236296)) (node (node (lf 15503515811) (lf 9445795912016963928112) (lf 15503515811) (lf 15503515811)) (lf 66528037642281) (lf 1116998268757999680) (lf 738667310608580620)) (node (lf 3288719401) (lf 16443416757) (lf 16576446478) (lf 84668703784974))) (node (node (node (lf 10470137988) (lf 846758100114833428) (lf 10470137988) (lf 10470137988)) (lf 12953575583) (lf 3195157) (lf 630578722004631560)) (node (node (lf 33537050976269) (lf 90164651655204) (lf 33537050976269) (lf 33537050976269)) (lf 16913170588) (lf 7896071240443822080028) (lf 74774173237256)) (node (node (lf 128104447385737) (lf 1062952873400926268) (lf 128104447385737) (lf 128104447385737)) (lf 110016824868412175078228012) (lf 1144039658134208608) (lf 846753700457709580)) (node (lf 1466515) (lf 8389615707) (lf 98417297096740) (lf 96761721257998)))) (node (node (node (node (lf 1204357) (lf 7382532110) (lf 1204357) (lf 1204357)) (lf 2023615) (lf 1153061709118619838) (lf 103366106398780)) (node (node (lf 83417800140907063963435012) (lf 9445777882225291624468) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11953940565910645915652) (lf 3211591) (lf 8707529810309797806088)) (node (node (lf 12953297049) (lf 8560136023695180660784) (lf 12953297049) (lf 12953297049)) (lf 57731139018789) (lf 8412580083304722071596) (lf 76972122292236)) (node (node (lf 59926403915789) (lf 7382696004) (lf 59926403915789) (lf 59926403915789)) (lf 70926084186217) (lf 135798813556744) (lf 1044912086343942156))) (node (node (node (lf 4630814725) (lf 140746079059982) (lf 4630814725) (lf 4630814725)) (lf 16711622809) (lf 70926889525313) (lf 16576790598)) (node (node (lf 10268893319) (lf 846761399723458586) (lf 10268893319) (lf 10268893319)) (lf 14295916691) (lf 3309929) (lf 8560027915313891016712)) (node (node (lf 125906229469349) (lf 1153018270220599344) (lf 125906229469349) (lf 125906229469349)) (lf 1108013067185963174) (lf 864790090944610356) (lf 9445399575458545303564)) (node (node (lf 130304007577741) (lf 1062977062656868446) (lf 130304007577741) (lf 130304007577741)) (lf 1859763) (lf 98415686696972) (lf 81368424022030))) (node (node (node (lf 9740061028098481635332) (lf 8560027921910960783380) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 139100906021045) (lf 3178765) (lf 140754065293422)) (node (node (lf 828746454143238280) (lf 792723700276658212) (lf 828746454143238280) (lf 828746454143238280)) (lf 66526426882073) (lf 3441023) (lf 8560136001704948105224)) (node (node (lf 1384489) (lf 1044938474622844988) (lf 1384489) (lf 1384489)) (lf 13282196226605860028456) (lf 1144019866925006912) (lf 738667312084975628)) (node (lf 7583703081) (lf 2089207) (lf 16576610318) (lf 792723697592205326))) (node (node (node (lf 3154370575) (lf 81368558632980) (lf 3154370575) (lf 3154370575)) (lf 17114325179) (lf 3195163) (lf 738665108095483912)) (node (node (lf 10537361557) (lf 1062939679261229092) (lf 10537361557) (lf 10537361557)) (lf 69825498701915) (lf 1144000075715575836) (lf 1152996279988191240)) (node (node (lf 8560118009301034123428) (lf 1062952873400975420) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 138554371768492) (lf 1135043453861691488) (lf 846753703142064140)) (node (lf 103916265447589) (lf 2072701) (lf 1044933530847346724) (lf 1062946276330831886)))) (node (node (node (node (lf 1335443) (lf 127550328717326) (lf 1335443) (lf 1335443)) (lf 9076653869361316282518) (lf 2105473) (lf 12013207620)) (node (node (lf 83418980840616371656237060) (lf 738675005982015514) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 1468229558381068294) (lf 3342663) (lf 693629113969360904)) (node (node (lf 12886179992) (lf 96761721421872) (lf 12886179992) (lf 12886179992)) (lf 130307497681061) (lf 94565516967980) (lf 1152998479010840588)) (node (node (lf 11879686285) (lf 7382745156) (lf 11879686285) (lf 11879686285)) (lf 2023669) (lf 1062947927477813256) (lf 1044912086343991308))) (node (node (node (lf 10000375941) (lf 129749754937358) (lf 10000375941) (lf 10000375941)) (lf 16845856923) (lf 70926620958785) (lf 135805256138846)) (node (node (lf 10671546503) (lf 1044919782925172762) (lf 10671546503) (lf 10671546503)) (lf 14295916693) (lf 3309933) (lf 792708305771692040)) (node (node (lf 8412490009117514285188) (lf 1153018270220746800) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 66527500755045) (lf 1116991671688233012) (lf 693631314334793740)) (node (lf 61026184060943) (lf 16712114405) (lf 1062947927746248716) (lf 1044916484389896206))) (node (node (node (lf 756688309476966532) (lf 792714902975676436) (lf 756688309476966532) (lf 756688309476966532)) (lf 139101174472885) (lf 3326221) (lf 6051162634893771505672)) (node (node (lf 102815008792731) (lf 9445525689442251440164) (lf 102815008792731) (lf 102815008792731)) (lf 66526963769369) (lf 7896161310237346398232) (lf 74771488866312)) (node (node (lf 97318121824421) (lf 103359999164476) (lf 97318121824421) (lf 97318121824421)) (lf 16712016041) (lf 1117009263874277460) (lf 792710504929165324)) (node (lf 97318457409704) (lf 70926621024345) (lf 135805256138766) (lf 90165859352590))) (node (node (node (lf 3288457225) (lf 1062930883168206868) (lf 3288457225) (lf 3288457225)) (lf 1581121) (lf 3309861) (lf 74771488423944)) (node (node (lf 12684861589) (lf 1044925280483475492) (lf 12684861589) (lf 12684861589)) (lf 12913153249393756520478) (lf 9372062967922403770396) (lf 8707908112678497615880)) (node (node (lf 11678351522) (lf 9445777904215524180028) (lf 11678351522) (lf 11678351522)) (lf 69826572574767) (lf 1117018059967430756) (lf 76972122734604)) (node (lf 9002857885867424759972) (lf 16980599021) (lf 98417297440804) (lf 103358791122958)))) (node (node (node (node (lf 1409359877) (lf 6308954126) (lf 1409359877) (lf 1409359877)) (lf 12416622761) (lf 70927023808577) (lf 135805256138820)) (node (node (lf 117110136316053) (lf 792718202718519322) (lf 117110136316053) (lf 117110136316053)) (lf 876621) (lf 3260747) (lf 8707556831907562078216)) (node (node (lf 1368227) (lf 1062946276330995760) (lf 1368227) (lf 1368227)) (lf 1099008067021611234) (lf 1026915280557473836) (lf 6936642381429482881036)) (node (node (lf 15906218149) (lf 129749620555846) (lf 15906218149) (lf 15906218149)) (lf 2007219) (lf 806234502648332300) (lf 8707908114877520871436))) (node (node (node (lf 1105927) (lf 693635711039127572) (lf 1105927) (lf 1105927)) (lf 68723839311931) (lf 141304224751809) (lf 1112518865902731368)) (node (node (lf 48929945329673) (lf 1044919782925336602) (lf 48929945329673) (lf 48929945329673)) (lf 16510542034) (lf 3309935) (lf 8560081958509419560968)) (node (node (lf 11342766243) (lf 1153018270220795952) (lf 11342766243) (lf 11342766243)) (lf 66527500754985) (lf 9372062981116543303732) (lf 9445426597056309575692)) (node (lf 104465417232550) (lf 16980549845) (lf 1153057303689166860) (lf 846761396367736846))) (node (node (node (lf 1155085) (lf 8707655917696434176020) (lf 1155085) (lf 1155085)) (lf 9298023808193998979228) (lf 3326223) (lf 630578720528236552)) (node (node (lf 1286173) (lf 8560136017098110894116) (lf 1286173) (lf 1286173)) (lf 6376087579) (lf 9150548914451132366872) (lf 1062924286098440200)) (node (node (lf 101716705222821) (lf 103361475559484) (lf 101716705222821) (lf 101716705222821)) (lf 110016824881924623630630988) (lf 1144031961552781398) (lf 8707655913298387664908)) (node (lf 434227) (lf 9445854497302812360888) (lf 16576790542) (lf 90167335747598))) (node (node (node (lf 149536802701320) (lf 1062930883168223252) (lf 149536802701320) (lf 149536802701320)) (lf 12953526449) (lf 3350935) (lf 1062924286097997832)) (node (node (lf 1548445) (lf 90167336222756) (lf 1548445) (lf 1548445)) (lf 15504023779) (lf 1026913081534218280) (lf 1152996279988371464)) (node (node (lf 33538393350181) (lf 5906153540) (lf 33538393350181) (lf 33538393350181)) (lf 13503584177088541573166) (lf 1117019159479058534) (lf 1152998479011282956)) (node (lf 1515699) (lf 16980549869) (lf 1112516663121346608) (lf 1062952873400696846))))) (node (node (node (node (node (lf 548871) (lf 6308790286) (lf 548871) (lf 548871)) (lf 1466535) (lf 70927023726687) (lf 135802303266876)) (node (node (lf 10403111059) (lf 81371243200532) (lf 10403111059) (lf 10403111059)) (lf 11953940565911115702338) (lf 3293509) (lf 6493920521460625080328)) (node (node (lf 10671579287) (lf 846773491667009584) (lf 10671579287) (lf 10671579287)) (lf 64328745951333) (lf 810742497369554988) (lf 76970377461772)) (node (node (lf 59926672416781) (lf 6308954180) (lf 59926672416781) (lf 59926672416781)) (lf 70926084202601) (lf 1112479277041090568) (lf 76973196492812))) (node (node (node (lf 4630618117) (lf 127550328913934) (lf 4630618117) (lf 4630618117)) (lf 16711688377) (lf 70926889590881) (lf 140754065293380)) (node (node (lf 7822230220957885309060) (lf 846761396904886298) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 7315496973) (lf 3277151) (lf 738665110377365512)) (node (node (lf 88255274414894044227608580) (lf 1044931877553094704) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 1892455) (lf 7896017207143898185774) (lf 8559955859918876213260)) (node (node (lf 130304007577765) (lf 127550731649112) (lf 130304007577765) (lf 130304007577765)) (lf 2056419) (lf 135799081844748) (lf 738671705165299726))) (node (node (node (lf 10134560903) (lf 738671707447132180) (lf 10134560903) (lf 10134560903)) (lf 95509714830349899919687724) (lf 3318163) (lf 129754385465452)) (node (node (lf 12416393365) (lf 6936768495413189017636) (lf 12416393365) (lf 12416393365)) (lf 48934106603545) (lf 3449251) (lf 846751501434454024)) (node (node (lf 11745419399) (lf 1153018270220927024) (lf 11745419399) (lf 11745419399)) (lf 13282196226605860044900) (lf 1135012667535917120) (lf 738667311011233804)) (node (lf 4362477615) (lf 991351) (lf 12013060110) (lf 1044919782924828686))) (node (node (node (lf 11543879812) (lf 8560136008302017871892) (lf 11543879812) (lf 11543879812)) (lf 17114341567) (lf 3227925) (lf 9445363544462503018504)) (node (node (lf 10537361557) (lf 90165859614756) (lf 10537361557) (lf 10537361557)) (lf 2064540) (lf 963856088607408156) (lf 1152996279988043784)) (node (node (lf 101716705222793) (lf 103361475706940) (lf 101716705222793) (lf 101716705222793)) (lf 110016824881924623227781164) (lf 136347495825504) (lf 846753701665669132)) (node (lf 1482805) (lf 17114833147) (lf 135800692441124) (lf 96762929217550)))) (node (node (node (node (lf 1335429) (lf 140746078846990) (lf 1335429) (lf 1335429)) (lf 1368215) (lf 1153061709118619838) (lf 135802303397948)) (node (node (lf 83418980732527781374738436) (lf 1062930883302752276) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 97926681115943859833552900) (lf 3227975) (lf 666607519023661064)) (node (node (lf 10604478616) (lf 8707709976285125509168) (lf 10604478616) (lf 10604478616)) (lf 59930162274341) (lf 8412670155297269645356) (lf 1044912086343335948)) (node (node (lf 59927477723149) (lf 140746079010884) (lf 59927477723149) (lf 59927477723149)) (lf 62129722695729) (lf 135798813605896) (lf 1062926485121859596))) (node (node (node (lf 9463472261) (lf 1062977062656868366) (lf 9463472261) (lf 9463472261)) (lf 1531963) (lf 70926889394241) (lf 129754385449048)) (node (node (lf 14429659287) (lf 84667093516314) (lf 14429659287) (lf 14429659287)) (lf 14430134419) (lf 3178861) (lf 8707601867903835865096)) (node (node (lf 125906229436549) (lf 1044931877553242160) (lf 125906229436549) (lf 125906229436549)) (lf 135255501365414) (lf 8412580087702768582708) (lf 6493947545257412608012)) (node (node (lf 130303739076749) (lf 127550731649118) (lf 130303739076749) (lf 130303739076749)) (lf 1728691) (lf 135799082041356) (lf 81368558239758))) (node (node (node (lf 10268778631) (lf 8707601874500905631764) (lf 10268778631) (lf 10268778631)) (lf 139100906021037) (lf 3195149) (lf 630578715562180616)) (node (node (lf 1269787) (lf 792723700679311396) (lf 1269787) (lf 1269787)) (lf 66526963769429) (lf 3309953) (lf 8707709954294892953608)) (node (node (lf 26940786647049) (lf 1062952873400762428) (lf 26940786647049) (lf 26940786647049)) (lf 15638257893) (lf 9372062987713613070400) (lf 9445471633052583362572)) (node (lf 106114751783081) (lf 2023655) (lf 12013256718) (lf 846766893925957646))) (node (node (node (lf 9961448981879698046982) (lf 81369766592532) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 12819226783) (lf 3244315) (lf 792708304429236232)) (node (node (lf 10537361549) (lf 1044925280483328036) (lf 10537361549) (lf 10537361549)) (lf 69825364451415) (lf 1026906484464451612) (lf 1062924286098653192)) (node (node (lf 8560118005452542083208) (lf 103361475756092) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15906668716) (lf 1144050653250650208) (lf 9445579719443640451084)) (node (lf 101716973625493) (lf 70926889558125) (lf 1112516662316040228) (lf 96764405612558)))) (node (node (node (node (lf 89070240841860) (lf 129749620408334) (lf 89070240841860) (lf 89070240841860)) (lf 3825639449) (lf 70927023841377) (lf 16576610372)) (node (node (lf 99516071190675) (lf 738675008666370074) (lf 99516071190675) (lf 99516071190675)) (lf 1908873) (lf 3162443) (lf 693629114103578632)) (node (node (lf 1335331) (lf 96762929381424) (lf 1335331) (lf 1335331)) (lf 134706081112293) (lf 1116987273641721900) (lf 5682263784414951669772)) (node (node (lf 15906250925) (lf 1062977062656868420) (lf 15906250925) (lf 15906250925)) (lf 2056437) (lf 98415418392584) (lf 1062926485121908748))) (node (node (node (lf 11074117765) (lf 140746079191054) (lf 11074117765) (lf 11074117765)) (lf 9224227824150620029082) (lf 70926084087873) (lf 12013387870)) (node (node (lf 14429708439) (lf 1062934181703090202) (lf 14429708439) (lf 14429708439)) (lf 16443416725) (lf 3211631) (lf 792708305905909768)) (node (node (lf 8412526037914533249156) (lf 1044931877553291312) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 57731273498665) (lf 1135006070466150452) (lf 693631314737446924)) (node (lf 11142112670088899641358) (lf 16712114389) (lf 98415686828044) (lf 1062930883167813646))) (node (node (node (lf 106507) (lf 792714904183635988) (lf 106507) (lf 106507)) (lf 139100905971885) (lf 3162383) (lf 6493884492663606050824)) (node (node (lf 86871888846994) (lf 846766894463025188) (lf 86871888846994) (lf 86871888846994)) (lf 12691900407449987498068) (lf 954846690329395224) (lf 74772696825864)) (node (node (lf 92919941079177) (lf 103360401817660) (lf 92919941079177) (lf 92919941079177)) (lf 1117020816129425576) (lf 1117009263874408532) (lf 792710506137124876)) (node (lf 105564995961004) (lf 113643749955258445950943288) (lf 129754385448974) (lf 90166262005774))) (node (node (node (lf 3288440841) (lf 81371242987540) (lf 3288440841) (lf 3288440841)) (lf 12953575613) (lf 3506479) (lf 74772696383496)) (node (node (lf 1286293) (lf 1062939679261392932) (lf 1286293) (lf 1286293)) (lf 12913288357932668993566) (lf 8412490009113151242280) (lf 1044909887723470856)) (node (node (lf 12483657890) (lf 1062952873535307836) (lf 12483657890) (lf 12483657890)) (lf 69826438324271) (lf 9298276031209849946212) (lf 1044912086343778316)) (node (lf 9002857885867424759956) (lf 17249050869) (lf 1153057305299779620) (lf 103359999082510)))) (node (node (node (node (lf 2483101701) (lf 127550328864782) (lf 2483101701) (lf 2483101701)) (lf 12416622745) (lf 70927023743073) (lf 129754385449028)) (node (node (lf 6641530511650192507012) (lf 792718203121172506) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 876635) (lf 3342667) (lf 693629116787933192)) (node (node (lf 1859747) (lf 96764405776432) (lf 1859747) (lf 1859747)) (lf 1062977070778040484) (lf 9150611975841031946284) (lf 666609715228344332)) (node (node (lf 12684992653) (lf 1062977062656868422) (lf 12684992653) (lf 12684992653)) (lf 2056439) (lf 1112485874379390988) (lf 1044912086746726412))) (node (node (node (lf 1006706695) (lf 693635711173345300) (lf 1006706695) (lf 1006706695)) (lf 68723570860085) (lf 141304291885248) (lf 127555362209896)) (node (node (lf 10268893333) (lf 1062934181703254042) (lf 10268893333) (lf 10268893333)) (lf 135254360342678) (lf 3482023) (lf 8707655911099364409352)) (node (node (lf 11745435815) (lf 8707908134668730171440) (lf 11745435815) (lf 11745435815)) (lf 66528037642341) (lf 864793389479493690) (lf 6493992581253686394892)) (node (lf 1450033) (lf 16980549813) (lf 4563820558) (lf 84666958954510))) (node (node (node (lf 3020136461) (lf 792714905660030996) (lf 3020136461) (lf 3020136461)) (lf 8523341871) (lf 3440913) (lf 630578720930889736)) (node (node (lf 15944730714125) (lf 8707709969688055742500) (lf 15944730714125) (lf 15944730714125)) (lf 16980287645) (lf 1116976278525444120) (lf 74774173220872)) (node (node (lf 97318121808009) (lf 1153024867290366012) (lf 97318121808009) (lf 97318121808009)) (lf 110016824881924623630630956) (lf 1035945569556414550) (lf 792710507613519884)) (node (lf 1482931) (lf 1153058410315284664) (lf 1062947928283119636) (lf 1153011673150554126))) (node (node (node (lf 1812111379) (lf 81371243003924) (lf 1812111379) (lf 1812111379)) (lf 17248559281) (lf 3178821) (lf 74774172778504)) (node (node (lf 10537312397) (lf 8707908128071660404772) (lf 10537312397) (lf 10537312397)) (lf 15369789603) (lf 9150611973642008690728) (lf 666609712007069708)) (node (node (lf 26941055082509) (lf 6308806724) (lf 26941055082509) (lf 26941055082509)) (lf 13503584177088541540398) (lf 1144040757645934694) (lf 76971720097804)) (node (lf 1564857) (lf 16980549821) (lf 1112518862144634928) (lf 103361475477518))))))
set_option maxRecDepth 524288 in
private def p16693 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2342502c0830466036a0a1c01713de050c10a44d9888210fc1d984d8874709845024237872a0e8c15c40d581aa08da4dac28513690d261948349088e124a53dc3e902ed29e6203856a94ef09cc2084a6381ba05ec03044df806e137a288ca630a2129d607482e2949703ec5254a7387da0b9a161c29305860b2c0474a7187f20b9a537c27f03b526d6267835914d5034603f80d0824b26d409240a580220292536c02d061e0a3a535c48f093129a60178a6781de0192532c2a30511298e13580da94c31274248446d896211b2161c2c30525297e247846e94bb115403040b7816e0b02236c35908d9296e10f81f69483290403042bf8236067409a42af855e0afa52cc0ed0106036a52bc12b002d29560d3813494a70d641b9836093bb046c4ee4a5193a604c2527c17502ee04fc13481bc949b06840344a4b835a01a2524c46708dd291e1fc83de881304142044a4585760a420b6c22302d9290e0dc817485230ca41484a4193b20a2a51fc09f01420f140fa4a3d878607ea51dc07f01be0f5a51cc11f064128de0988135063607da51ac3f906e128ce15d8292846b065c1b740a7846a036a051c0a7001a028a518c19702e9285e06f8a16945f0acc144415982b20152516c3f906d5275e186828a87d7110c22083e787ce1042136c26d07d6104224fc31713ad0cb617e832c88e711c415040d185ba127c23980d088d7032c2354a2b852628a41444a27861a289a514c48b08fd289e145832908fe122c0f54a2586320dba511c1b3143d28861348a0485eb0bd425384908893122c22440b5816202d400b4a1780fe0342509c0fb00d113361a0806e8727011c02a4063832a018a14ac29507261332503c27f022527e6073851093c7039c4f149ed8366286a254c0e70951278e01c8a1693bb064409a44dd897a0dea26dc07f01a5133e19481ea899707ac1bd84c9897a124a261c0330985131e0af81da8987057c02a44c184f2284a25fc0c5140d12ee0ad81d8895b09bc255c1b9042902fe05f80c7042912a604180a082b305640b38214894b0a0c256447d80ae27b2204c02313b90f5e02d89e287930f1426d42cf85aa0b3a144c28305110a36141828c851f0a0c147428785060a1a145c28305150f1e1e383d6852b0f2420440d380b6034a148c285052107ae142829481a3016c06841dd83ba07aa037c05900dd0a4e142829280c3015c0304393898e0e4a239c47d08e5117623e845c892f132c24b44638956118a230c4bf08c1128e25484ce88f712a423d449d8976128a247c4c3091d1116264844489371324252439389820e4a150c49d0541126624d82a0892f12641504445892e0a82004c445001108b61e5822c881b0f3420643b587960ed21f1c3cb07c513661e584d888270f3c26e440b879a102a208c3cd08250f861e583e087bb0f2c1ee43db87960f6a1e8c3cd082102260f2808883ef077c0fb432b879e0caa196c3cf06590cbe1e7832e857b0f4415e42c187a20b021d2c3a513f1287e0ce89c8943b0ac417144a78976129a4eec05701be01fc4ee8060943706444e44a1987aa0d3250bc215018e07bc04f4a1582620f0c4e844bd895212f21bec40706f9284e13e8047808e012410a4a1180220152507c0fb141b06540344a0b93820d82225c02f00c904ee23e844a826704ec0078132889f132c2274a09805e27ea503c03100a908de0f0826b046d135e1e584d6940b078411b4a03823605da15fc3d1057d0896088810f044a0a02500c013026927fe009813088cb132c23244678986119a4edc02300561dc20cdc3d113b501ae01b819b00d527f608d813093d30adc4f440678336019a0c2c18503061e1222ac47d08a927ee07d806493f3081c1d6832c895b12b414549f7888e121a4fac0fd022911c625d847093e70c2c47349f18346074a4f7c1e503c6005a19bc33706c527b6153802300c20cdc1b044b5895212d2207c3cd04da103a4f5c24f13d30fa420149e7840607fc085449f893e0a824f2c0710d7d12c626584b087bf0f2c1ef422d845a0f7a4f1c2dd020a0342240c4cb0901278624584ae93bf100417349dd81a2116422649db85560afa4ecc45508fa12224ebc313076127561e683e70815274e0ef825504360efc0fb44c5898e13120fdc1df03f527460ef821b03ed273e1e583b904420f72207c3eb081d27361e181f883eb077c0fa41f983be07e2206c3e70819272e07b81149393046c0ba49c7811e13562428469897611a2192c3cb09a90c061e7814506020cb218fc31f07320c924e2c5490ad610cc2b745118106035a164c5110592144a4e1c0ff019912b62438349088f111c25641af835e019e01b8066938312cc241c4c3090526fe105828081ff00d407f806487c7089c1f1422b879608ac1f144df834a019a26ec141065d136611583e0858b0b1426c84dd0586137a26dc09d0571135e11683e289ab08b41f042c5859e136c16284d6859f0b2416784d4876b0ed41ed49bd85060a8c1848021051526ee151830906c126e614182a3061e00b414549b7818a027a4dac48708eb12a423a49b3835a019a1efc3b307bd14160168151061a0492281c19500cd122e264848a88db0e141b044578992115a235c0c304291166264846a868311b42658458866f12d4254845286670ccc2be83410a050cce19983370a09056e0b4815b0429) (q (ReplayFast.packedGroup 6 0x44257cc35907020d341ae83d307da110a56fc3590ffe257c3e54a5386aa0a622cccaa50885165e56287fe86ab0a5c5768adf04fe2bec2cb817b03ae076c0dd835507d5165e13f8027054a2bf418789b9090e11fc24484b508ae122c22a806101ba04540888af9020602ac0f582cd0366294c0ec85970b320d540ad827308812be601382a5061e2be43724afd8d4e1aa454886ab091a1ab257dcaed15be009c152866d061e063433f8af986b22b6c1f68aea939703144e54af788d60e4a57ac1a303b52bce0c884c695e328a45324aed84fe2bb256fc07104fe2bc40bd818d031e076c0b0835515be1f3a578c04b04fe009c1528aeb1522123404c80dd01ee0184228848314ca26e457887af05662042578c04115da0f663ea8a330fad02661f9827f022204541718a77015611041ec8355019a07640ed809904de05c406d85529523009c152844f090201845488a6495db05845764aef84fe2bb60c881da95d7009c17082e7056203744ec40f181e20b9a55dc1f11575268614b89a08bdf037c54985ee93770d641c089ba95d30a94013830905152b9e152802707022aca06cc0e901b12b96193837a95c703f41724ae1890226e2517c02b145d10ee21d840c95bf0fec2214add855a005a56dc2a3051627041b24ad9808228ca56bc2b114c92b56002804c81a708bc0694ad3802a0b2a222c3590889125e1ac849689bb099c1e844a586b20d8a0f7c359070a0602064c0c903dd07061948309070a0d64151828b12a6129424381c109b92b461ac8180959f121c25a835e81a3016c06841c9839212920c0c02d061e06044a9413783be078c1ce83ad063a04da566c031018202040504acb81020b2a0b1c16302ae0852075c0eb01b52b26055821483df07bc1654ac582362b12563c48b099d2b160cc831a95870d644a9428785620a1a55ec03302c62af2560c19902712afe08d8233033205ca55ec1ef02612aee04180eb05952a4e02d8a9294af04bc52b49d38266274c0ed4ab984f60972341c0e301ca1a0a55bc0e50566276603089d9051105a613e816903b50db60d5840106d92ac60d58aaa95270b742224a6d8082133a0f6c15d03d9289e0f281e101b502c605880ab059528860bb8a2102e904e601c81f1027107b60f68132944b0f0c0fa4a17872e0e9c1904a0b82ee2a5c51c49d7865215fe1c384070afd0bfe17f83bb064104960168124824f00a409348ef854e23ba204c2dd081125ee0168a2692f30a8c5364551830e15424bac02d13ad25a60d38a2482cb06740b2495f83322a4a4a9c2a314160a2a1dfc255077d0d9e10f8366922709ec0ed48e381d20b9a435c263037920061e1831c895300c406284a8877300cc1dc4109821209e4088431b80720c6a004c46900111dbe0c98231037605ca369c953005f00bc40043df942e0acc2378483152900be55a897512be010c4b483df12261b4c471802f08fe122c267897a8da7257c0218ab512ea2ac43b782a5004e289c4bd402f805e1b4c0198ab10ede2a544bc82b3002621ac52ac0c5098525e655a897515621dbc1528027005e1b4c4eb828b11c60c0c184815f14aa25e2536c2b314d90f7e55883de82cb00cc0b2811b063204d255ac02f052e1b4a559c32909492ac60178a090da500be4008ab10ede03ec0174ab180e220021dbc3b707b50496092828a805f019401786d300ea283448949b580b2010c4da42ab85560af2557c359087b0e041b04107820e27e21e3c3c5013a296a10cc219078d0f7e039876e877f086c1df81f4844f10f411383de8773057c09a421d87f60b9a096c21d078604b40fc4221877208841f04aad84420ee40fa4aab88020dc2554c0fd13bd2a9e1538060954b0edc1924341820a0f5c1a082cc954700cc0f68163026128160758a049543010c2674a9f83120182500c00b14012a7620382fb0add2a6e01989dc8a0700bc28142fd85fa0caa224c449009927d613d89f4810f021c08380d6863707c4098431586360c541d84a99843e02740664a97833a280a54ac2a5004e0a22549c11b046605da548c0dd14392a3e18c836c951b03bc1714139823604e2545c015026d029601880a500a92a26054808894ff10041ff831c94fb29f43e887d906121f6a53eca7d061a0c3c4174a7d90160c2c4044a4d8136026400b48f591ea1d5247dc0fd04b51d2642980e11131154e055810a86cf02742a940ad815a02a400b435f86be0a741b345e5808e005a2adc30f06161dda093c15103d2049a2aac0b3002d035606a83a30225154e1e281f88aa3063c0c688c685a70b4c487818911a50b4e0c1817f11bd0b3e3a4830f0f390b36021806e859700e404f42c786120c2c2f242c5858a0b3416782cb058e1552167c55305a2156a166c2d3059e0b342a848f58eb20aec3ab48ef830e0e141b141eb808607aa475c02f1365040608081a900d10cde153833700c11ab615d829380860a4a2f6c7d911d617b442688f5149a1d2401182a50d5a23bc23f848b00860a4c15d88fa949b03ec53e48d181f62932356ca7f11d517b607f874901ee17b22f7c44d00c1031e063827d022917b62f785ed0fb201cc03888d10d5a0564543c0c502290566062803104f209ec13e8a3f008e02040ac4a7d941201a435687d900ea29f2542c38314f12a0e0208292950300845174a7f85120acc47a4a7d832a) (ReplayFast.packedGroup 6 0x12d401c80710fb2183430786d1018a057c1c947d994e608c2373c027054a0c241458487096a03dc03882e707da08c455a4597831e009c152811b12e60d641c1859706060a2c24384b50fb1165e0bd83b900e21b322c2c039018a057c4ff84c2817f103c065827b02f603d40f8825903c22ae41ad835503ae05541348ac107760c741d080bf13e913be1ac838306b90d960c780cb081e009c152842f06120a2c24384b506ca1ffc379823086cb009c152840f0196063c21783090516121c25a817b04f603d40f88ab904b20fb40ae823186b20e041ae415d83c207c407a85970bba05740aa823106c910be2e985d50ff6046c56280f503e21dbc0ae815506cb02fc56582148197103c1928027054a161437384ef12060a2c2438489096a115403083651376032c13d81f881970d94277890300e2032a1ffc38d07e20d7a065c027054a0a2c24384b51376122422a8061019607e60fc86d301ca22420fcc0dd071a29cc1af40cb804e0a941458487096a26ec244845500c203741ad831f085e1bf444880df032623144618233022a0ffc12c80cb03f110be1c6842f06bd230e08a8ae306ce064c12e442f83261434217851286cb009c15284ef12060a2c244845500c20d9413d88c286cb13bc4818027054a0a2c244845500c20d94461c6a3095a1b4c072888c8d47222c072897286cb009c152828b0912115403080dd090e12d403886a306b212b41b2888d07da037c0c9825b0466230a351c027054a0a2c23f848b0dee26844d386ad135d13be351818f031a13bc46e88e1004e0a94145847f09162a8446c44ef86b60c7c0c686a30bda017c07e84ee8dcf0c942078585004e0a943738a8512060a2c244845500c2037424384b500e22b4c5438ad71376192c32681590df92b5e322864302b21be2543c027054a122422a806101ba121c25a8a8695a7009c152828b0912115403080dd090e12d42568a1115a60e341af83f10c1e1b44306815895a718fc32081590ded2846508838d06be0fc455ac9cb0da12a1601382a50dce240c1458487096a01c407a827b150a2a1e54889bb150e1bf2548ca870df12a1601380f504f60d6c18f84ad1422045406284d70dd6064c1ea851e94232a1c37b4903861e0c242f646e7804e0a940c6818f0dce23740178309071a0a2c24384b511c20d643ecc35d0de70fb4376c0f705cd1b9e0c6835b063e03d4351805f0bda13be277838d0702240a351c309031a17b22c2c40f06b60c7c192802714fa161435186ed0fb20d6c53e86e68ddb064c28e46a38b0a0d6c2078a7d063e0c9407e86a28b0b009c152835b081e29f41458487096a0c942c286ed0de61f664198381106d1bce01386e68ddb0d841af8359106e0fc43ff46e7871a12b441846a3831a1f643ef838d00be13ba2c3c0c50062045413e81d1142228fa2c2c18d031e1f3a18dc1f10635103e192840f0dce05ec0c682970dda1a8c13d81d703b609ec07e8071015604442c3858504de056a351c18f031a1a8a376c17b052e063c0b0835503b62ad413c83d100e21b243658a850da11a8e03886a28dcf103c1928ad3052e2a4424680710dda1b9c35686f295a7103c14b82a515d62a441f6848d00e20d8c37286eb0de31ab43784363804e0a941c1835906c60cdc25980dd09062b5c171431b95a60c6a55bc027054a2ada57ac19102ed29e61c189ef86b227ba207c325081e29e40bd818d031e0a5c3ef87cf04f6075c3ee81b307060d643eb837d0972123c1ec4a79881e0c940138297152212344f483d9061e12b433f882310322b6441543d98cda1f4c02083d893d3209440d882d15b21a02207c32502c20d544f4817b031e2ad43fb811b0ffe0e0c0bb840f0ff20bec53c49e9864a0a944f4829715d619e44ea867f0d0219dc542c2fb150927be1f880e5066d0b2e0c88a00848f031407b82cb03ce29641178191048e09d426349e982c20d54192835b004e0a944f48af500c2114c22884b5090627bc41287f707e2208c57cc38309492bd606e8af385c60b9c1de840307520ae24f7c2a515022a443d787b3091a2b624f4c16106aa0c941ad8027054a27bc3fb8af30912115403080dd01c61f0c52c859913d20b9a579c0271587294c53249ef82c20d5401389ef14a6299423f848b0feb1fd456c87f894a70ac42cc49ef82c20d54192835b004e0a944f7847f0912122c22a806101ba038c2cc82b705ce100c1f48a590f822b643e249ef82c200e401382a505160c0c4ee459981ee0b8a256c38315851046072806087ef0fc4071833686ab09ec57a432594a60d5413f8027054a0fdc192817b031a131c0ed81d7029a014c0d98a07020617b4184828b090e11fc25a844708ae2be416688f2864b09fc5738027054a0c94184828b0912115403080dd0156045408880cb009e014c02889ef095a0762192caf304fe166402981d90822009c152806101ba0c92573c3cb079a11022ccc27f004e0a9408a80dd00c210462288483137217b2192c115022209bc19243f794a60d5413f835b07ee05ec0c684c703b61f643e98a7d029a2b9c3ee43f786aa0d6c01382a515fe29f4145848908aa018406e8a5304fe044408a805303b209bc1aa83258b320fdc1f98411064a110257fcaf314a52bf61d0831c95f7040c0374af795462bda579c27f15e502ae05581148b33166417240ab8156))) (q (q (ReplayFast.packedGroup 6 0xe4083815f00be076c13a81ed06060a2c243847b03cf2a5c08d822f06e204c41f681e70491041e1f7821702f6059c08f8239062a2a5c50f811b03c20dc40dc81bb07d2288403880830b26041a18ac3ef0072085c0b3817b054a009c2e985d5152e046c1b8823507d20c0c18a828b010a11fc00b848b007a20544138a33103d0fbe10b811f031217b210bc29702ce085c0b3811f03120fbc152802700e21a9c11a83030d561aa4145846194521ab21f7c217054a009c11a8303051611fc24583d8842f00e40b0831913b9059e08f8189047201ec0b3882f11fe0b8403886f482cf0a5c08f8189047205ec03d816707de05840ed827f01ee085a0b3c23901ee059a083c10713c50fbe03d80710d5d059e3ed816114de085a08fc07b07de1184018817b018a0a5c4b8860b0c120e9c0af8167046a0dc450b83bb0642289408f8a21010611e6073809e88e70c0c11a446187de103e20782a5004e08d4181828b08fe122c217846100e21b2c35686c888c301c4363442f8ce21fd43fb440f80f61ff403886ce87ff03d406283f784f604521f7c0f502f60f7e50283b984f6075c08889f50376154a060c0c107250e9e02a84c103b50d9637a8071105d0b860c882e086c7057c1afc03303da046c09883c3064b27440ed42e182be00cc16581ed023604c455e83c3063a0e841d38a2102ea020c0dd85e483e7068c0f942cb83be078c09841f382be2b140af803303da046c3b78aa30262077c0f9831d07420eac1c98047002e257c544429f89161132135cae506ad05e60f081e302f107e61ac83090702254a0eec27f03ad05761f88af882ab0c3c56d413984f627c2069c481145d032e1e18a5a817f015c16e8473147501ee1928027054a02fc03d80d301960c241458487091212d422a89bb03f20182065c0d300f602fc065840f064a009c09c8155111a00bc55b89a882ab05540ee830302ba0e0c4b98ab7134d0576013807102ba07b60af8a9a83bb009c152828b095a12243518a5c82bb1b344f786f682ab222c43383f106c504e641987b5106229e43fd40d38196068c13d84c700f6034c09c8071004e0a94184828b0912115403080dd090e12d44dd80cb03460c9437e838d03ba0d7a09cc027054a01ec06983090516122422a8061090e12d44dd8239017e032c19287b9106e037c1c68adf12a50486567828a81a703f41ad840f0196068c08d802700f604843b7827b02aa057412d80d307da07b4181807115b60d6437b41218196068c03d80bf081e0c9401388330f6a20c41ac84ad07060c0c07e81ed02720d9419b407b817e032c207832500f604840c7829f02f60b2c08d80e904d6009c1528309051601c423f82830da21a4c1ac8a930d950b2e1ad8216853f063c0bd811b00e21b34135c03302be0ee409883c313a2131a10bc11b05ce0b8c1de840307d22bd2090c0fd02f601ec0908071042d0576019815f077204c40ef81f315fa057210bc0cb04f6055408d876f017e103c192825b015604441f68103042e00cc0af83b9154604c453f81df0742085210bc2a50612009c1458487096a08c437e868f071a0d74375829f07be257c34f41dd87da096a090c27b00f605ec065840f064a046c3b7815502421914321815d00e21be20aec03302be2bda090c0fd019605ec13d840f00f6055401382a502420a2c24384b502361dbc038825b13ea0fb427786410c7e11ac37b4121823605ec18181ed077203f40bd827b02aa046c3b780d384f602ac03885930b22085203dc18f017e032c090840f064a06fc01382a501a61eac3fd86d306120e3414587ff090e12141ac84b508d20d741f683ef05ce0b8406e80e905621ef403f808f0126085c0ee847908c201ec05e87f681a705ec1928027054a0574184828b090e12d4069883704620fb407e825b84f6044412d80f104d60b2a069c15d071a009c1528309051611fc22c8487096a063c0bd80bf0196034c07e836587da046c3b7827b04b608cc165c0ab02160442069c11b06ba08c414f8adf0f722bd406f807f01a5057613d817b081e0c9401382a5050620cc418835907060574145848708fe12d41ae83ed11f608cc3e38a93104d057620780cb02361dbc2ea85d304f605ec18181ed02aa085407e80aa82ab05540dc81d28273046c3b785d50ba6037406f87c7157e021c25540bf8196103c1928027054a02fc0ae813906120a2c0388487096a26ec16586fd150e192c326860e8597009c152813906120a2c244845500c2037424384b5071a0d7c1f683f10c1a068c0f88ab8827304e401382a505960a2c244807108aa018406e83650c8a190c37c860f15210d9601382a50516122422a806101ba121c25a84ad0c8218fc508860f0ded0b2e181836500e21be40af82cb14a90d9618186f3023606441dc836300e21bda09cc027034603d40f88ab907da04e41818adb00e20d642c286f68273068c09c415d817e0c9401382a502ba0d94184828b090e12d44dd87ff07fe20da1b2c40f017e0c94419815d0ff620c41f88027054a0d6457c838307ee12bc25987c70916120c53288270562207c40a84a915b219ea0aec0bf0196103c013823904f6068c07a81f1157209641f6842f06122b6c1ac815c817f032c2078325031e0d9405f802f0c1a165a307c0c509871304261460d8dce03dc13e8279004e0a94184828b090e) (ReplayFast.packedGroup 6 0x10842b74437883e10dc2a7425d886610c420c854883c7064412e417383c607840c8817288f300c40ef81e5018a11e2254c031136d11f62008ae2800b0014282425983c2077c13d81a304b106a60f081df035209ec12c447b83c607840d08176834b069412e4461834e097222ac1e303c2065c0bb425d82be0972224c0ef144d07ce0f9874682bb0a9c0c7815c800307e44dd8001158e12ba217c41305fa0c0409a435383660d4c0ea42f385762b642038491094e0bca075c08301d50ffe02081530892133a1b0c4cf13c20d821fdc40705f60aec17b43b981c6009454f43b181120eac19543a98f1207a41ea853486db0ea4201411f8616047a057c0af05810b5625b84b90902123c1458001099d0b2e2f085df0429097601982ca84b70ca41ea83870af9085e1868ab283e7101c3a741f18c8e192410a41e784fe04520cdc3f9087d03c620080f0823f06341ac838108f9021615a80850141030e341869301be1a22053c247014e066c0618099066201ec152802703ce0b8408f8965133a26ac44180e507622a8208fc07b023e11fc2458217156e21f4550888e823f0a94013811f0515079e03d82a5085e079c12e897507fe11fc55b848b042d079e198831f018a03dc0f889cb0b0e0c3413f83e30a3e144c16a84d0814f01ec0cd87fd0186029c3db8ab71041066e0cd8099066207cc123419b8132030c12381e704f60cc418f807b054a10bc4e5825d061a0ffc159819304f603f4055825b0a1e0fec116819b05930b2428f425d88aa0fbc42741e7813201ec15287db12ea11fc245809900f6097441041078326041a061c09901860ee4123836d03ce05ec1b143a782be00cc08d8a1503d9085e4bb8aa112b5079e198831f00f60a940f383a708aa12342408a2f042d0e9e15283a688ab23c4550890083cf0a941ff81e6885f23dc4ce83c113550ffe43e888f0783010c4bd43b982f603f408383b886db030c04c807b054a1edc4108a2f08fe122c12ec829102e291441a41e783da213a061c1e702f6026419880c30465079e04c80a700f60a94038825d03ce0db41d3c18912b6010c4bd897686db01ec0f841e783ce1aba12ec3ff048f0264119c331053107c62f985f102cd079e03881890d9d030e2c281f105c1029e04c807b0bb2175c19881670531026611980a70132091c0f382a5004e08d4181828b0912115403080dd05c62bac11b83c105720da41d583af055a0c840af8033098e07541d3827904fa1304061814283cf009c1528099014e08cc123825d046a0c0c145848708f6017c0bd812d06da10bc0c481e686db0db4433442f92d625641ec896287df28a4517436d82f60624426831782be0c4e01984c7023629441b8425d848e08cc0538099025a207c3fd80a701321ed40728233054a28bc55b848702f6062423d81e78bda057c01984c704ea079a096c0fd04f606ac200825d06da04b44894247814e0a62119c0a7013201ec417807b1112267c15289a5145e11fc24586ad1359029e14b80a682d3069c11940a7814e0264123807106260fbc01382a506060a2c244845500c2037423f848b00ba0c6401d831715622bac17184a906a60da411b82b9055a289c043810903aa05a4207c143028e08521f7c0a7062602641238071004e0a94181828b08fe122c18c8ab1081e062435486a70d5a1aaa1ecc461145d0c4e11a80a6848f0a9401382470cd208d4181831905160c4c3368189156219c2123c2a5004e091c11a830305160f64189cab106250f6601382a5046a0c0c145847f09160c6455883d9031210ba189c2a5004e11fc244848b08aa10442174247854a009c3d787b30f622b64246848107dd08ce0b0831913a62a3a053c297014d085e4b2818903da23da08fc30303d9029e04c807b054a047c038868d0dd2029c517411f80f60a943db867d10422a0423f848b023d041e07e823301b600540bb40998132009c1528107042e0c4c11a83030516122422a806101ba0314243847b13962bac558810f04f20fb41fa824714b2042c104821302cd091e13e80c5006207841d181670106182c1238a3e87ef29ec51043138532085e14b8099042e041c1fb831287630a7c0304313854a009c2cc80f705620adc15a8ab105120b9c23f848907ea122c22a8061095208d451383130762163c2c586ad0b1912a625484ab0d5a1b24071869889571b2c071869a845b08b4113811489531b1c071869687ef01c410bc217052e17542e98167818a03dc0b343df832e0dc210bc2990132085c1ef43ef88e60a2a1efc5cb0b9a0d962cc80f7056e0ad417383f507620c4c11a431581ea0fda10bc099054a009c2cc80f705620adc15a8289057a0b9c23f83f907ea275424589e9042e19d433c867f04930aec11cc2fb080e157210bc027054a0a2423f848b046a0c4c10b8ad90b9e17441d842178b8e17241d84099820e026403d82970c7618f41528027018a294c144848908aa018406e8167822a056606284c302b1026603d836500f60a94013809900e2294c14480a788fe122c37486e30d5a1bba04cc107054a009c04c806108a2120c529828881330264053411f9042205c56c88288133037403d81930ffa038c3e48a590b320b9c04c82b713d5029e03d80dd023e1ff407187c90106029c2cc82e701320adc201411f81ba0f7a083c2a5004e05ec08f816707de)) (q (ReplayFast.packedGroup 6 0x1f242008ae30f8a1f2c1588a45091a120454a87be83c70f5416b41e180e201dc06f80e50116037402587bd0f7609ec08a81110156279c06641df894e0fea0b3c8d90d5a00ba034c0ef1419003e4a48a0f0ece07840b387671366003c034416792aa259c3fb894902ce236c021816f0131059e26f876703be059c36441e180f60ffa0efc4df00e21d9a0b3c16702be06441af41678c06180403981670455073e0cb8a34835b01d411541a587ee0dc20bcc1b5080e0dfa0b9c35907020d820b7c2a512f5054e1378ac8817302e42aa409d815a027209bc9d506e101a60d6806906e203bc1fb40d7801a035a099c2fb05e503e60bc80f90266168c01a839d075e03ec15c82e28267043407c82530b1103e60868133026e03e42ca847b0b0503e60bc8133021a0e74103820503fa0ebc10481df02a600d407c89c305720694128862f05960ffc15980bd03d2134a0a9c13702f204cc22a85b4826f05e40d280a6826704cc104810d03fa270c1028209089203ec085810e826707c4151835b021a05e41d6839d00f6160c09b831d0b6226f41848487096a054c09980fd04b104ce0ef81330b4205bc0b985b7039e090c118416f83c2077c285851d0a120e3411d85bb04fe14320a9c5b1073a0d6c1d6831d021a160c0bc820703fa05bc2ce891302a609dc27b413782f201ec0f881df04aa04dc0f14255821a05e403d8583004207c4151835b075a0e741818323051605841aa848703b6168425a827f0b760fc427785b683e305e40c8817900f6078e2ce830f021a05e403d858300420a8c2d4828b08fe122c2d28ad90b5904de0b08132821b07c409b8179075a0e740f1829706420e9422a850304aa0cd408682e4866b029c2da42e5870215c4194807b0b49095612a863a858f0a941e041e383c605e20f8c17903c605e40f884550c3d07c609b83ad073a0d6c1918297021a186c1d283810ae20ca430841a588aa05e209bc13702f2081c10281fd041216dc31185db0c5618dc16381a511d612342fa8ae103e104de14b81370c46176c3158637058e17d431f82a5091a12044ba413782f211840af8033026d0b1e356863082f3081c10281bd02f109de13b818d031e178a13bc59d0316168212ac07b0b61094e03885c084a3137c2f84237804e07e210fc339066907960ef81e50951043648182c70c35027604e810d04a6095454c82e4813b0274086825304aa087c0ef8277018a27341728251046e011a128c2e507860ae41568a5683ef0a5c1904157913e037c42c41198066046204ec10d04a609541728a99021a094c12a82e506ce0944019809d0233055c08c409d821a094c12a82e5013a077c13b823708d504361e3810d05c5025e10f809703ed046608c81348673106c213857a83ef07dc1cd8088866b15e42bb84170ac50cce19a83330aea0ce42b9444580ea1d621f4c0710d750e8e1f483a287b71d4c38380750cb10ed603a8662845724141da822b0ea20f6c483422b876a1acc03887e0814b08ac1db80a487b723441ff802f0d6611141ed847e888b26e403388c687b7122c56c890887730a9414543b5805e0a5c1dc848d07690ee624083b914121d421dcc909120a0a9454a8a2f0562166442843b59212241c4868a4512210ece1ed83b507660daa16bc2bb05f60b5a1a2c13f03790d0e3568a2913710cfe4f98988867b14dc11d854682ab00b40aa433b89b2076219cc33b09fd0cd619c833d09fa0cd4280433d86860cf42b84339868a0ce419f84fa854324f449682a110c20ee407f8760877324d415088610b320ac449083b907cf28a454a428184ca0a02150c92105421d843f880fb00ca00dc46a8a13126a24b449e86ad091a12044bc844485430a841f386c2811f01fc070808e85430a8449e43b98d5a1fc2150c2a1091624b43f886ad12690a8623f82a101ba112c3b080df07722292150c47f054222945348761077329d41588a94854301fc28282dd00b61134015828308de11c42478a090ec20a94030817b125a0a841dc86d3155625141ac894687730ee427988d5128e05944a08a45126914161eb87f089e30ab406d4445834225121f3c0710fe109c613883e683530a1454940f981f206a2157c0830a2102ce05982ae87ff0ffc48787fd088a01d436744458ffa0ffc4878a0900e61daa1ffc94f07fe1b3c05385030ed50ffe4ad8445005d03ce00f83fe80c7040c06b403581e600d4031444592ca111443487fd01fe01c43b54445808228cc24a813b003a02f40268445121e01dc0a7876b00ce237a222c7fd00e2283c3b5425b850a11120cac35911dd00be2828865032a1b2c50487691296096c485807b12de25b40178197046a0a5c51a837112c225ac36983b505be0acc1c384f084b706543658a090ed201cc3fc41958ff2096c50981950ff114163fc80ff0ed2181c302850484b701c43b44195832a01d4485402f92ae252c17182e7077a01ec4b6896f14e200bc116896105720a5c1d580990656096a282c07100e61b2c0b3890a8333066450144f3831e060c4a244f187aa155a274c0731239134655084c98992130e1c0832906b20dea25cc07310a512ce2ad874085a7154416944ab80e6245a121c243048a14ba167c2f5059d10de0bf80730fb50bd6184830d0e9503b607682e285270aec17a8292884313cc278841b09d1097612e84370a8a) (ReplayFast.packedGroup 6 0x1e4c0eec0ad026e275a022c04500fb282414c4045867601143bf87850e421e0c4ed835905460c241c081f9056628bc2438485096a11a41ae83ed05ce238c07e87330eca09141d24045867601143ab875d0eb61c140ee871a808b0cec022879d0e1e1c9c3c682a3008628bc23f848b14661e52022c2990676012c022807d08c611da0eec2a3068d011602287110e52115455082b300561234240828d060607b417a404586520d64000838102f60b5426183790366077402281f3036f04e4102404585aa130c1c0832906b20de412f82a312f6010c02281b685ab0c2415182d4868f106c517433b86760a6206fc40705f6037a036c35907060fec036837c867728243a987730ef21dd438387770ee20d6452284d107020ca424981b3068e12f43be837904fe101419d43478e0e1ddc550832907aa124c2238347060607b4259449782b2272a13cc0f7018a272c08782790215120e0cb81a488f701cc48c4471823a28c2095c27f14de2b9c095446d8e8a1dfc3c683c10f211156504878e81a304140684185830a1d52077c0ef05cd0ea64c28043101908160af8204812701fc070809301190cb63a1877f0f060ea439043018602290c19643dd87ba28da06bc0ef01ae299a225c183156d0d9e4fc8652835703f40d58401157227d41b3847c878f0f1c4dc4449831e1042221c01f003a213a21fc9dd100227f2079c0bd01e508f613f843f088609b4556823c85a301b41bf408984220222049c2d1012510d603f84338d5a297c1eb41638066058c02a43a78306061c1ff4097812e0e9a0c2c18507fe061c3b2442d836a1342211c30905d9108619482bb0abd107e1fc88e2883b28a4522441b94522a8220cc49508ba0b3200ac015016910460118410882b01d440140c184260302205ca6b15b10f7610081bc86930d2452241ff87da238a06fc4150ad613744ea81ff01bd097612e841d07ba10d4211858087bb107412e854d0836152a1cbc24b04b10d1621084190862107c27a431b85ca0d120ffc3d1081607fc1cb83dc81eb03d4062831a86c306741b0423f854a08fa1d1c24b074504861518120885709fc221404d803a01320bcc38b02f10cfe481833e816b02d408540e381c6039441f44258f0602644c0433d8e6a038439142bf804200ac0138650850300cc15f40df81be0a042b684330a8d0a06216842b084a1512120c10f0502045211fc02713b108f611e833d0a8108f611e8241047e14fa11ec52b047a14b2094c129002d107612e89c50ace10742a1441989d61064276443b81820852214c03107710ea61d48764884f054450c4417881a1f3c0c187cc881b06240bf822a819306241f8409581ee03140198083010e0abc064809487ef1b6415d86d687e30c34176c2a505d90f9e0c48ab68793115c57d40c1806203021e3ca2915b10f16181828c85d3050c16084e285270b74149414383f60f141fe82e8817302e416040e78106039c51f4089841e0804024808902850ee6041801686670c0419941d7831e061c115412b8222045409581d6840b0644102413982be04e21d7c0c5157502ce05982c4875b1c5c0828724874f003454543a580fe0384049439d809206f21c6caab03490db6352830b0db90d8608d81a486bf07ec271420584ae074a04ac163072502460168204800702540018090829305140a480168527041417d8292869f00044644339854e2aba0bac175139228e219ac937104e01cc3ca43238546129218ec0730d710bf603a875685e701d438d42ed804e2902172c269152d05660f28158843b03f410e40a9804e0ee204bc0a9012d0b2e007890884cf099c21d4277804617ba12bc191074d05f61428496824f05f4093424d849a030c3b180e10e610936431883d01c61c7a0bbc257049a05da139c273081909be03886b484b308044df4255890625d2129c3591206254a128ca3b14be1ab2121c2a515d508a603886e0842f0e6c1b6415780ea1d7a09fc13f02ae146420c851683fb1fac04c880883c30ca42bf85bc82af107c2188524827f1484291841b0a2904be03986b4825708a409f40ad869e0bf2027c367079204ac09782ad015a295c0278a98809b010405e804c82a701cc49c413f827e054a090c3090241037e2b385690852150a061c1e101be008c061815703fa1a640c38297117a22c40fc88c083fb055c06180df113a01ec45841578186037c0f081570cd601cc348807b0d29055e14b80df018603740ab821703fa01ec3df41fd83fa008c153824305660a3c24384b505ce0fb40ca82311141090e45a88af054e1f143dd8a45030e11b4246423b8992291210bc0dd01be008c061815706b6039412182b3014e085c11d82a7051e01cc23f88a11136122c522424386b20a9c45388af116a22cc3568073065226d41c082bb0926124444c84bd093a27d4171837901760ac417682d884770c2403988a083fb1f1c18487be82af037c06181fd02ae1f2a0fec07b1171055e06f808b00e6226c0ab88990d5a07c615983e68187037c07280dd03e207f4061823b00e6228c05388b684770b9c20083f9045a22ac45686d307aa0e1c2b382fb005d085e039889e8187078406f808b01ba0a5c06189df0d3907f606f80e501ba22fc1738401115107c60f080df03fa07c43e1420582a2085a0fec2970cd507c606f87c101be1f1c07280df0f7a)))) (q (q (q (ReplayFast.packedGroup 6 0xe14b8009037e03e419880030e161bfc32787090e1a1c1c38180bd003a0acc15d8ad900f21234248849508be120424e813b098a0a3416c82db009a0c4417d8218800700ec0018126801309ec07e89f5022202ac066810713cd000e00180f3033600243c987230efe003c3c5840703d2007c39a80e90212238c0a183d1045a14ec29c84310a79007e007807f01c20d0411a819706a50026001819b01e6007c0e38009019e069439087330f1203a4084840705f6050c1e8853903d21d920d2c2bb0d5a12342488481093a069453a82b103b9069638b873d017a0acc17d82d8833728b41fc83510855033e2d7873701d2021c08488e314ea29c41e883fd045a1e6c15c825d055a09f410a840f08e10026004871d005e1d9403f82dd026610cc36980dd14e1002600f803f00b20024067872103d20acc03f80e1074a045e52483d6819f0b7408282bb0d5a04cc246849108ca129c17c8405019e1cb405e82b3011d033e13f819a8013033c141872503d20acc03f8197034a0e9408b8008838f1c7c3b887750ec6061439881e9057603a4043810914e2050c16083d10efa05e6203853281e71d0c38c87410e8e1d1415d86ad017a0074159848d0922120424e828d05b20c0c17d8a2d0e9d000e07987850e52110c3cb878f0ef21d2c1ff82bb0d5a02f40f482b3091a1244232849d011e000c16d873b01ba0f4c0848af304fe0faa079c03f06b205e400f81c7031603cc0ef87730e6a07fc0aa41df838e062c0e489b902aa11fc1f6848b11c61ccc356873683931c7c3b887750e6202f415d86ad01d2042453a849115e60ac424e827f05b60f4c1f541c7801e00bc3b283430ec503ce067835901e61c8c3b9878b067a0a0c068c2a301a103ce0c58359030a0a0c4dc82a301e6055423f848507da122c549846905ce1c943c0879b01ba01fc161823c830b033c38f87710eea093421a41798e861c643a087470e8a05663568135803a0acc57841278cba194432d865f0cb2195435682bf05660d0c24682450cc503ce187818b095903c61da875c80fb03cc39f404582a20c341a689f70519000603e804501fe03dc0008a7101e21dfc3c187090f1201d41ea865b13960f8c3c084dd153903c607b800101fe03c4387878d00ea06d433080c5021e040c166845b091e1ab43ca40f181ee29c407f8389065203c4385871507aa0d743868493080e0bec25e84a30872071c1bf40f181ee29c407f8075036a03c432e866701a6197a078c0f7018a043c08180b5859a116c2478aa0800303dc07f80010f0a169c3c187090b4a0d641c080750cb600c406289cb021e1dc41328181016a1d0a000c0f701fe06fc000870f0f1a01d40da8661018a043c08182cd08b6123c0e4400181fe03c4388820505aa00040e184c281e303dc07f81b5008607cc062810f0206106426740d38086133c24884a7092612f41948387080e0b441fd407d808a01f414c80f701fe272c069812701e21d542d380d8824f03fc3ad85b301b103c602180f7018a043c0818a7101fe133c07884910eae1d640ef82a081e3272c06280f701fe03640f384dd079e07842d7407d808a03fc03e87550b4e0a6406cc0f7092d01f602280f906760a6407b80ff1396034c03e875b0b660562069c7050b36056203ec329139603dc062810f04ca00c407f8aa1091a120403e80d30b3e02d604a811b0169034e06289f505c101f607f82cf063e01f43ae89b90e7d01f64e580c501ee03fc0ac81e713ea0f3c1ca839f07960f342de85610806087a022c04501a601f40df818501b21dfc2d387210f061c242d280750cb6013c15989db0e860c34146848708ea049c5548764809f00cc50f811b033a0b9418d81bd13fa04d41008a370726013c23e40d9830a036438586ff0e1e00ac159838906520d742468493090212f4517828d053a0c341bd8a230e0503660c281bf00ea06d40bc878d0f2a1ab424a845d059a040c082873901d203c406c8a71022209841124179836a010c0df83890652133c265848d0926125414e8481097a11741668179005628bc145846d0606287c18d82810cb905e639283ad02f203a4538872c830b1dc43838777065206d45508493092a12f422e82cd0eea04140bc8731083e1df2069c04505ea01f40694037941227ec01b86ae81a706fc06987850efe1c843c189db05460c2415981f914ca061424380fd096a1f62069c1bf01a61e7438787270f1a0a8c517847f09160726356833481a70e2419480d30dfe1c44015800105460c240e440d386520e2402181b51542132c268848d053a1ca4069878e85eb0bd403e877085eb01f43bb8045040b1de4216870683e701d40da84d10cc503ce03a8654808b0114079807d03e61d543c08299156208140d38362840b2ac43bf81cf046a1e241d98a3d05f60cb20f9c07d03e61d5c3ad87050e362a8401582b3091a1244240849d051a0c0c3ac8a2d03c60a820f9c1f30e1e1c9c3c6804300560acc3ca82f5146507ce0f9820500560acc1ae848d09020a34181830d06de069c1a3435d9542291438643478e8e1c0c35682f5891a091624081dd88e60a32079c04501e61dc4525891481e701140ee80f31496246a079c1af1496282448b8853119203cc35a41dd8eee1d4c0228775039e08d40cb81dd0ef9081639281cf046a065c0ee872c83e71e2c0e78235032e) (ReplayFast.packedGroup 6 0x96001800100d6073c0128099084a21cc45a8251132100960128093005d0096012809d054a03241e080e2813b21b443880d310f1024e1d986d3070e0f5417d8566804b030c0648025116622bc06981cf117500960f48189004a02744bf8a3b08de08d40cb8467012502760f48189004a2a842468465046a065c049c093147a141a035c06b014e265c4a6818b10e6265c45a82a700db10244c8406b80d6029c431818900cb21b4032887480d7030c08f83ff03120fc445b898300fe10cc4c94065854e0c2c021817280070004001810700c9000e00181ab00d601ec03640658bda03a41738a7500ca0ef404e806a800717b4001806500d60b8c17380b787fa027615c83ab064208d2001c5ed01ba0194035806d054a02dc1598a2f047e11fc0bd848b02ce0dbc550809d0606225405d8002816f0a0c02c8839108e212c356810505ba0aec248848f016a1264253837705f1027655b817b06e20dbc1fa83fd01aa282a036c893108a239412888e880d7029c476406580f60a9c42288d711ca112402dc29f154100ee48e84d1122900de469834f119500a61c0802d04a50066086815f0066064408d843f13fa076c0ea83a1043602741318392801b046c0c88abd143606ec0dc843a800700ac159807f138e0a32000c001052e000c50981a101f601ac07f801f001a00640148037029e016c3db8829102e00ec410405b829e0d641c281810f5a201c20a8805007700ec56c40378f4e1f6c3ea87d70fa21f4c09a8ad880531fb43f187cd0fca1f9c1e387e8803319b4337867d03de19ca006c05b00ea016c0da80fb142605ec0328019001a01ac07f8029006e035c06d80ef151a02dc0b8824f077a07ec036868d0dde1ba437183ff057607a4293406d836a0e14055852907ee1b5201bc06d01561bbc374869d006e1b8a036c6d50dae1b6434a80378d5a041420c40298d0a00dc35586a90d4a1a9c159802880b703ec00f806b00b603fc07d806b00da284c0bd8065003200340cf822b019e035c06d80ef151a02dc1368171077a07ec07880ab1262217449480d1127103c648b891910a62454068c1e9057614c429383750a65033e03e80ab10ba24e4451808f126102ae1ac80aa80fb01f448b40ab94e6055203ec91910a622643a48435122901b642188d3119a233c46481591195016e35c86bf0d6a1adc35d83430d41007e07f80fb020201a400f8af2807f0a8c540401f81f609fc0f381110156279c4e1400380020a5c00180f7003e193c01f871114e21c54386870b01ee1664384800f85560aec007403f8e1a1c2c38380210e122b6424684811585007e0008003052e007c07b803f00b629c42cc82ab00f20bf403a88f50eb208e4150405b85fa01d43ac859905621d4c010805a807f03dc07c859905620ad4173806d0b561e2c3bf8773007e1e3c1fa80ce807f008417383ed007e01641518a65090e11fc25a84570916096c0f58a8305e201f417582ef00de01e41b9856a80db01b407b82e70b320aac15b82b5018e2ac44b48a7107ea291c0fa807901a203c42d387430f12127c20382fb04ba0dbc29c856503a2048c27c40f1857608e42de80ce81a316bc067c49f046901b607b82e70b320aac15b82b1007e01b42d387810f0a1dc41ac828300420a8c532847f08ae2a4c39989f914b2021c157810302b601bc0d981d903aa09fc4f5406d85ce033c15d86ad09221274026807900da08e43d1406d8d5a12442538493097a1234240806d0efa008453240cf87da00fc3ba879700420a8c532848708fe12d422b848b03d60c9c03e879b045a13bc181830f06ae05843a3407d84fe04ac088817b02060c8c1b9806e803f197432d865f0d5a124424a849d08ba007c32b81b5059a040c0828366803f197432d80f70cbe0aec2cc82b105560b9c00f804d84fe079c1f98111017629dc16d83d30881007e333800f80f208e2001c2970006007c007870b0e0a1bfc3848707003a02f4159870d05762b6424684930922125424084bd093a04ec517828d05b6013414e830307a605340e681c504d5003e007807d063203360ce836e80fb007c17e82f3003a0f6c15980750eb2016e3aa875d00532bc4356401f801e193c32e86510cae196c32c81b50cbe007c3568319091a124c1b58481097a0fe45178667053a0332007c00f00521c2c38286ff0e121c343818ad9029e00ee24a813b009900a600782fd088a00ec0678aa905e60bf422281ad0052016c074808714e2050c03c82c100ea01f447a82a103d205e2067c07500fa03c41a18754805301fc070843300ea1d52007c64f0cba194432f86550cae00a40da86590566003c32d86ad091a124c24084bd145e0a3414e8303145a199c066c38b06f9003e32b8663070a003a03cc2e704e6099c088405b80ea1cba01dc0750ea5003e32c86550cc62b4432b4003852e002400181690076003c380870b0c9e1c2438687070e22016c16e82850199003e00f8079019e1c8c3b9878f001e1cd419e828306b20342067c01f00f2033c0e4873b0e661c5c15183d8819f01640c282dd05060afc067808f0e420334394408f817a0acc04740cf85060ffc3b280cd86b20a8c205408f80fe038408b808e80f31e2c39287970eea00bc39b80bd003a0acc53284d5011d00ee0b480e915da2bca00fc65d0ca2196c32f86590cc60acc35682bf15e1)) (q (ReplayFast.packedGroup 6 0x32004c039152e287c08d8269063606f4562814707720d82003c033033a287c08d805b063604c40bb8370800700040388001000e004c00480f714e2000c039800e8027002407b80070006004c000807314e21aec35e82a100330e1c06f40098006004c00c8001054a01cc00486868007001c000805d000600a4009c00100320a94013805d0006001c01b8093000201cc003800100ba000c00c8027054a00dc07c80130bf6013a009c007000201740018019054a004c01380371446059435683d9091a216c24080b5019e2a5201bc1a702be244c26381d50366095c52a803d14020c0c1b0828b13f20f2423f40138026001c000805d000605940198059018a03dc01b40598026001c000805d0006059400c82a500e621641f7806c8027001c000805d000605940d3846102be244c26381d50366095c52a8011002613043148635071a02d407b80628033001c000805d0006006404e802992d20a6200cc00100ba000c003801900520164049c19d152e287c08d8a4f04d20e7425f4059800e000402e8003003200a4039805880b7067454b8a1f0236293c13483dc80b303e42fc804e805300cc0d3846102be0a5c537842f098e0d5409b825714aa1304309861d13ae189a00cc00100ba000c003861908f600560d3815f01b20c4a003c03b000e005400c800100e6029c4f24019803200540018007000200a403982a501f217fc49486ad07b2123442e8481018a03dc04a89cb152a043c13282b1159a042a014c153000100560148015000201cc000807100b6001c02c800101ee1adc356848d0902287454a405b800201c4003805905461a1c1ec86b680b3000403983e880530a5c00080150006001c1518359050601cc02d802900b20c2411b80a903ae11fc1d7848b15261ab444d40598052000403980f9054601642fe8927012a1ab4450848d05ba05f2014c00100e60a8c1ac8283014200a442a80bf12be226a014c2a30d5a0f64246802910b5016e039833500da1234014c48115d10056003807b0001001e01d8007005200543bc402980b600a4060405b8052001c1ed40298002024c0038071000605841aa80290d8a1b54356848d15de016a060c007013b01cc1374093800e0a6202dc4b102ba08a2003c00700770174000401980060a5c00c40078002001c274829700060004003805b08f60a9c039891b012600ec16e81b3157e226202dc00108f60a5c001809d00b611e404a80730bf1016e03984b90456246c48a805b0049027604e82dd113206d4060409d854e01cc049c91b136a2452003c0010006057c00389930c42260c14b835501b2019443a8251116d001e001815f00020a9c1ac8093013a04e40d181b3052e03d4068800712be0302068c86d09a221ca060c8af09a222d204ec00302be00cc0f6819113fa0f0c14b82e10139024e001861912fe0a5c4c880d901261342003c105017e28ec00384cc81770cc404c408f8042023a022c02d008902de142840a8167082406040ab823a290a048c38901210286115802703ae07e455b885a813b064419289fc812706cc0db407d846a065c180406d926e2a84492404d80da02cc050402980e21b6200ac0710db9000e0018015000200a4038804d00e603dc538800f85420a5c35b80f70b32003c35d404d852e03dc049812f009a01cc35f404d831a02aa014c0f70662000414b859905620aac04c82e700e21b6436a8043057628cc248849d009a1b844ea8238802b000c000809d00e20054014807d00e61af435a830d015211fc2458aa10d6d01f607b8031018a00de4e58085021e29c413a810300da0af426e82c5056201cc15080bb152a121c23f84a30916126c01b893707f6249a01bc38707aa2a84492840705f610e2014c09301ee00c406289cb010a01cc53888cb05420af426e8249119d005600a8073005224dc49f891b0686249a014c02900f9005604980f7006203144e5810f006e0994173824b077e03ac00a809e813b000405180710139028e07b80c7053206ac01880c501b2043c0738213041a042a04ec0a3013a029c36d86dd06da0a9c0c68aaf095e122c55086d4814703dc0638031018a036418a80e7042609e204ec0f70bda0274053829914e2036403c83cf0bd217dc4eb85ea813b1a942f380d880db273c1db80a28007000405b800300da0272067c105056229d441d406d800201c40008003016e01cc35a82a500131adc1ec86ba800702dc00180010662002404c806d00e21b6436a86c50d4a094415d80e503d21a54074808711c629d416083bd06bd02ee48c8249122902de14b8002813b01c40398686812701cc350406d80e21a2a012c2a70891000e000800300da0094039891b10b6249c1528a2f08fe122c3568936804b01cc01280fd0052277c03e4029831a0c2c19c8029095e24542458aa080fb24741638928804b01cc206822b004a01f448a885501ca0fc203ec22b008605bc42980e503d201f448c80e9010e0aec1744025804a00a41f3885c804b214c012891c80db17b40398843119623240f88aa0806f17b41698073006d000e001810700060194035c0e905ce02dc53a406581d20b9c53a83bd057213c410b826d04fe079c5528440804b039408f400380060094554800100ca029c4cb8873116a0a9c0c6806c80cb029c0358065031a21d2035c0c3023e260c45b82511325) (ReplayFast.packedGroup 6 0x4d600187be825f000c3e5412d80061eea095c0030cd5049e00187ea8247000c2ea411f80061eba08bc0030ce904460018810821b000c3e64109800619c2083c0030fa1041600187d481f7000c3d340f580061c4a079c0030c9d03c600187ac81df000c3da40eb80061ee2073c0030f61038e001882a81bf000c3f740db800620da06bc0031045035600187f681a7000c3fd40d180061fca067c00310090306001880e817f000c40640bb800619ca05bc0030fc502d6001881c815f000c40940ab80061fa2051c003104d02860018678813f000c403409d800620a2049c0031059023e00187e4810b000c40a40758006206a039c003106901c6001866880df000c40f406d800620c2035c00310650196001880880c7000c3ee405b80061f6a02cc0030fbd013e00187d28087000c4104039800620ba01bc0030d0100be00186768043000c3eb401f8006209200ac0030bb9004e00185be80230094226848b08a612f425a802301ca063c153805706b2130c194815d0702096c5578a4505220cdc1bc83e505520c14183825f0529002e008800b013d00264018003804200240098a09002a0d6c0018075003e24ca004c01314120022016c32313822992004c00900060004375400d861229d447182b107da0a3c4e0800c802b004c46880148043002400040158012000c00089aa8027002400180010f2100361848230801300b40048021000600344d5807b009d00360048021000600544428633021a00340094021805e002414b8021021a000c30b898912fa00344738aa1091a1254258845d0086262c1538359031a0cfc21e402f80420054001886e80430a5c15280270012005400180a7006e028c440887b058e2122004c02f0012000c01080731266024c14b805a805f000c017800300e624c400180091246019414b892e80430054010402d80e2000c36b8247007100560388003002a01640168063052e25f44c48aa1092a117403989170087000c4be80430c2e185403e8235032e0f7c05583bb02ea06cc0dd827100de11ac0358103140d01ae4c3898f12fa275c4c4405980b2018e00a804e80b30054001898b002a000c36b8009000606fc14b898912fa010c267832909a212340d9844f004a0b2c13d81930272074c473831f067e104c0c6851a809f000c4c6402f80e624ca016c02d002b00bc1238015005f013c02c829700c6000c01780731262248c032c41b15d1018e0458297000e01cc02dc003124624bc16388cc80b301640af816b0116029c096806b090608d417f83de80b30a94011808b052e029c01b8197046a0f7c0ed83bb141601ac1d1404f800601cc0278933000601ec4d5808b010a0a5c47c81ab00d6269c4b380c30191013e00186ea809b0b7405b403980e20052017c00300e624ba010c003004100b600186d6804301cc42b401580060c72004c4ab000700240388009009e000c00a877b1496019200ac0150012013c468800302ad005600a804f000603e401080ff0b720d940514021802a0024016804f0042000c52581ab0f321cac3c3876d011e066c0d2402d8012012c14c40158012012c0278003035e00a40ab4009805e03fc00180150cca1b7c004804f00b202ec051401580c6000c016805b005a018c0178031052e0052016c063005e00c4062800901fe013c001877b0e9a1e1c3af80f7052e00b4538879f0f4a01341868391056200e41464063805e00240278013852e028a004c02f01fe000c004866500b200bc0048029009d0026027801300110056062804f004e0a9407b8a71009a0ac405782888027013c0b280030b32073c00a82b10c8218b432680130c7100be017800300c601b402c866480db2344027406380c6000c0368063013a018c050804f000603a41718a7105620aac05a8995133626144a882bb05f60394273406394120a5c03140a19552013a04ec0bf056602d2031c0030ef61cac159802b009e018c04e848d07f212041e2836a805f013c042804f0006292c0d5802f0dbe199434786b107ce1b42017c04f1496000c14b806b039e0274017888710fe21041498890805f013c0d580030186028405f8099019200bc456825112b902fe0018995130a094445c40a1800623f44798251112d0276001877b0f321cac3cf87a50f0e0acc009c3d5002502160d38317005101b6039885e80c7000c3c386ad0f31013e0318003009e282436f801f00cb01d448f4063809e000c5048063010a03fc504806500ea000c42f803f08fe122c05040658546000c3478a2f08fe122c37886e480c7283c027c09d00060194031804e80cb0274001806d00b6000c03689850752189404e80d9052e2654001899910ee094451988b90922019453a849d043a0ac40f1899a80db0274053806d0b320ac405aca95015f11fc24580730143000c49586ad127501b600180a7054a01b44d189b107b2223a04ec0030f421dec04e875f0f0e01d4332800305461e6414b86ad07b21e7c246872b061212041438598813b000c3bd82a30f0e000c2dc87990d5a0f64246872b090203642cc86650562008414440858df601d44a1406d800601b4039893a80db01ec1528073000624ac1ec885e80c7029c02c405b80e6247a02cc00300e601c4360404f80e21b7a01cc48708fe111c24586ad0e8e109c3cd40138d5a298416b400f857a02bc042400d82be))) (q (q (ReplayFast.packedGroup 6 0x2aa40318099002a01a400f80e7016a03541948407070e0394064837f13da0412003c0030002029c02440038002027c0788003017e00ec07a801b02ba02fc01d80f5054e004c0aa802f019e0a5c00480650476004452281b301a2123409c84b1020e06340b94003800202fc04f8029005e033c14b8065009a28b400c80c08003000c000815d000e0a5c01f4007800600040ae80b7013e019400680cf001202fc1948a450712124c2238007020e05441a4834b06060f5451680c0801b000c000803f02b9000600180f1013e003407a80b7017e00040328023019e002452281770919003601d80be800700b400180f50076037a001c02d01be000c016815b0546053401580ab00660a0c1ac8277025a00340008126805b000c0198049007200b4000c297000100b60138051005a035c08881c100dd00b601382b300ba01b41c2802c80bb009c1c7812102ea108a028c0eb046e03ba01cc153013a01cc028804f007101461528043145e10740af404f80ee0a5c017404981ea011601d8a09003900ce0bd8033142603d2019c045030e0e9c0bf815300b6257c061818702fe016c08d83a701fa02740e581c30002010c019801702be02e415d84e110d61392022c17b029a056c0558a13054603d40eb818d021a257c061812d008a11fc5178156808b0b7422c84db045e0662001c003007f2344010c00101e9000e14b803f11a203d4001806f024e2aa422580d2800700fc46880f5054a000c0ab80ab01be0124047400391a203d4003802101ae051c034800314e1008601f88d101ea0a941c480210222013c1598a2f0006011453883d5012500860488021020a012620e8a2e807f234407a82a5029a00fc14b811f01de03ac048800701f500fe0a688d1007d005e00b807b030a019c00a8098802f047400b400381ba03f4001823f05da0acc07d830d01dd005e024820b040e0844107805d0216005c0b1810f0226037407e825900060a5c176816b060628b200bc05d00ea01ac07e805300a203741528027052e005c001823f00c20acc22880fb04aa03ba00bc0dd009201c40bd82ed0606025c00b40718262032c08c406b80e20124028805302960b8c10580750112012456e405d80ea01240748a7511c601ac1de82b9055a13c400b803300a2083c160805d022a089c125839700060a5c1fc81f702d606c416440758092082c10780f7018a12fc087813d0852042a038c0710092050425f4071852e01c403e8075041e0b04162407d84020f841cc832a80eb01440a48071052e083c53a83b080e305040a2804900e200c4526805480e30a5c195806b87560e6415c40698662016403480df0722035c1ea80e305760bec2ac81710acd01a606b88d101ea0054038405991a203d402c80da802b234407a8063004e0cc4012848d09420ecc00a80cd01b5005619883d5002a038c194838700fa15f200aca4503c6005415980d901d5019e46880f5028e00240888029005e0a5c057808500c6006403a406387f228d4025c17b048500a646880f50037012c000c02f00ee0004055808f02ae0aec56c848d0902023c01781570082006c05b82a5145628bc158859902990006031801d005e010400080290532091c0d58107019e027c068819b14660aec0c480c1091a1244203813305f6113c25382f705360b740818411026a27e40784063848e002202bc06f01460924035404d813e00240568197146a04dc4eb80c0804b0a94227848101522a5418182b106de298c1714001805e007411980770002023c0538008800301dc000815b01320572000c0770036015c1ac82a7000202ac0ab804d15b204b42468a7509020ac414480b680030a9c1ac80f900ae0264031827f013e08740678ae7009a2b64246844f0002034409a802501d229d407881e7018e021c157809b0106103c25d400180ee0002031c359019e027c060804d05760e0c17d81350ab20aac53a400182de000201fc03701e9007606b802f014203ac00e807101ea234403980bd00ce037c26f810100d2018c0a1812f03d201fc070808d08d2121401f80be80cf0284075802f017a007403880f511a201cc509806702f6018c05f814f054625e41878489024a04ec56a40a180e201e607f80f480e300dc06f8247017d00de03b802f81e601c403c8a7502c205e407a802f02ca0a9c01b8159030e0284095835904ee0a0c05d40f380f21662016c02d07da090a03cc07901e602ec1588181030e2a5423f82a502fa045c050816106b20e1401681a907da04220c0c02f02c90426471812a81e705e407a407982b200de0bc80f5030200be14c8331005e02ec04c80f2805f056405d80f3022e00bc05082bb02c22aa40848183156e090c03883f901ee166401b8079055608e20c2c0a702b906060b2807b017505f6013801b0175033614b80c100b30a940358093015225d418180cd00b1024e03a801f00d611fc2458a45012505e601d816082ef061c22784b1154e06540bac0dd14e503ce46880f282e702fc0b58aaf00c900d60788035016d05c615e82c10736080c1f040f5800203d2001c003082d05be00181fc82d7000c53e4169800617620b3c0030b890596001867c82c3000c33f415f8006205a0aec0031015056e00187ec82b3000c337415780061f9a0aac0030b85054e00187b6829b000c3d44147800620620a1c0030ffd) (ReplayFast.packedGroup 4 0x1540e8822304810046002805700d9003e00188d101ea012c1b8400d8006234403180f48017001c00188d101ea0a6403182210002135c0524007800a000c0008065017e033c07b809f148a124424e82e314e20ac40f180c0800b019c001c0030086033c02280f5000a01ec0ab802701ae04440e0829700dd00160018043019e011407a800500f6055a001c00100f2001c001800b052e05ba005c00b000e029c04780ab000203dc0178027054a010415d8a1d1455002e00380030002022c0328035052e0082003c00100f2000c003804f00c9001e0df80030002012400280f7052e031400b89cb02460044009816d077e002c25f4005806e0122001c007000200240188a0901ea009c05382a501ee031400789cb001a00441f68227058a0ac4144848708fe11d4245801502d202740af80131466016c0018004802b009c1c781870241004e00089cb01ee0314087826503ca00c404a89e7021602cc0238081025202c2008c6ed0001003650480f5014e056c055808f15d20aec23f848b0522037a003c15d013e001c004c00101fe0082003c00101ee059c01880d900ea02dc0078009071e0cc405f832f0841000e21b815a80030004001800711a203d40138099004a019c246800d005e29b400e400d800e000400188d101ea009c01284b700ce)) (q (ReplayFast.packedGroup 2 0x1c006800b0006234407a8059001e2754002813f00be000416f83448003000c003800d001e275402c800b000a0dbc12e83fd000203b41d18a0a800b00042cc8003000e003c1b4800b000a003402c89d504ba100446880f5004e00942468001053200c415582df002201a4267803d0026293402983328027) (ReplayFast.packedGroup 0 0x414b80088003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16693 : (runProg 6 (evenMask 217) (s16693,get4 s16693 0) p16693).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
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
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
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
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h46 h80 h85 h98 h104 h108 h110 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u16 := (R u80 Z777 80)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u110 (R u104 (R u101 Z1933 101) 104) 110)
  have u40 := (R u104 Z2011 104)
  have u112 := (R u110 (R u104 (R u80 Z2476 80) 104) 110)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u103 := (R (R (R u104 (R (R Z2061 u72 72) u102 102) 104) u112 112) u120 120)
  have u100 := (R (R (R u104 (R (R Z2063 u72 72) u102 102) 104) u112 112) u120 120)
  have u36 := (R u100 Z1818 100)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u39 := (R u103 Z1958 103)
  have u99 := (R u104 (R u103 (R u101 Z1985 101) 103) 104)
  have u111 := (R u104 (R u103 (R u101 Z1986 101) 103) 104)
  have u119 := (R u104 (R u103 (R u101 Z1987 101) 103) 104)
  have u71 := (R u104 (R u103 (R u101 Z1988 101) 103) 104)
  have good : Claims4 f s16693 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z7127 u71 71),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u91 Z1380 91),(R u110 Z3204 110),(R Z6506 u108 108)⟩,⟨⟨(R u65 Z434 65),(R Z7274 u108 108),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1654,Z3633,(R Z6747 u71 71)⟩,⟨⟨(R u110 Z717 110),(R Z7564 u119 119),(R u110 Z717 110),(R u110 Z717 110)⟩,(R u121 Z2529 121),(R Z5408 u120 120),(R Z6885 u71 71)⟩,⟨⟨Z1108,(R (R Z7737 u98 98) u99 99),Z1108,Z1108⟩,Z2860,(R Z5870 u120 120),(R (R Z7004 u99 99) u111 111)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z7155 u71 71) u108 108),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u91 Z1424 91),Z3273,(R Z6560 u98 98)⟩,⟨⟨Z507,Z7339,Z507,Z507⟩,(R (R u37 Z1888 37) u39 39),Z3726,Z6794⟩,⟨⟨Z883,(R Z7651 u98 98),Z883,Z883⟩,(R Z2591 u98 98),(R Z5503 u120 120),(R Z6908 u99 99)⟩,⟨⟨(R u85 Z1131 85),(R (R Z7792 u99 99) u119 119),(R u85 Z1131 85),(R u85 Z1131 85)⟩,(R u121 Z2936 121),Z6058,(R Z7034 u119 119)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z7186 u119 119),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1513,(R (R Z3315 u112 112) u120 120),(R Z6696 u119 119)⟩,⟨⟨Z593,(R (R Z7381 u108 108) u119 119),Z593,Z593⟩,(R (R (R Z2221 u99 99) u108 108) u111 111),Z3837,(R Z6827 u119 119)⟩,⟨⟨(R u91 Z971 91),Z7684,(R u91 Z971 91),(R u91 Z971 91)⟩,Z2660,(R Z5691 u112 112),(R Z6949 u98 98)⟩,⟨Z1202,(R u121 Z2980 121),(R (R Z6130 u71 71) u98 98),(R (R Z7059 u71 71) u99 99)⟩⟩,⟨⟨⟨Z272,Z7237,Z272,Z272⟩,(R u91 Z1580 91),Z3395,Z6727⟩,⟨⟨Z677,(R Z7520 u119 119),Z677,Z677⟩,(R (R u110 (R (R Z2376 u102 102) u109 109) 110) u112 112),Z5107,(R Z6847 u98 98)⟩,⟨⟨Z1028,(R (R Z7713 u108 108) u111 111),Z1028,Z1028⟩,Z2776,(R Z5838 u112 112),Z6981⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z3102 u108 108),Z6224,(R Z7107 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7133 u71 71) u98 98),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u91 Z1385 91),Z3234,Z6518⟩,⟨⟨Z455,Z7287,Z455,Z455⟩,(R Z1734 u36 36),Z3641,Z6753⟩,⟨⟨(R u80 Z753 80),(R Z7636 u108 108),(R u80 Z753 80),(R u80 Z753 80)⟩,Z2553,Z5437,(R (R Z6892 u71 71) u99 99)⟩,⟨⟨Z1112,(R (R Z7750 u98 98) u108 108),Z1112,Z1112⟩,Z2866,(R Z5990 u98 98),(R Z7008 u99 99)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z7164 u71 71) u111 111),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u91 Z1428 91),Z3277,(R (R Z6584 u99 99) u111 111)⟩,⟨⟨(R u91 Z541 91),(R Z7346 u108 108),(R u91 Z541 91),(R u91 Z541 91)⟩,(R u57 Z2076 57),Z3756,(R Z6799 u108 108)⟩,⟨⟨Z911,(R Z7657 u99 99),Z911,Z911⟩,Z2600,(R Z5562 u120 120),Z6914⟩,⟨⟨Z1135,(R Z7829 u108 108),Z1135,Z1135⟩,(R u121 Z2940 121),(R Z6074 u108 108),(R Z7041 u71 71)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z7208 u108 108),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1523,Z3351,(R Z6704 u119 119)⟩,⟨⟨Z605,(R Z7502 u98 98),Z605,Z605⟩,Z2229,Z3866,(R Z6832 u108 108)⟩,⟨⟨(R u91 Z982 91),(R (R Z7690 u98 98) u108 108),(R u91 Z982 91),(R u91 Z982 91)⟩,(R Z2670 u36 36),(R Z5737 u112 112),Z6955⟩,⟨(R u8 Z1213 8),(R u57 (R u27 Z3012 27) 57),(R (R Z6136 u71 71) u99 99),(R Z7065 u71 71)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z7245,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,(R u91 Z1590 91),Z3417,(R Z6731 u71 71)⟩,⟨⟨(R u110 (R u80 Z701 80) 110),(R (R Z7526 u98 98) u111 111),(R u110 (R u80 Z701 80) 110),(R u110 (R u80 Z701 80) 110)⟩,(R u110 (R (R Z2380 u102 102) u109 109) 110),(R (R Z5174 u112 112) u120 120),(R Z6866 u108 108)⟩,⟨⟨Z1033,(R Z7717 u108 108),Z1033,Z1033⟩,Z2797,(R (R Z5848 u112 112) u120 120),(R Z6987 u111 111)⟩,⟨Z1324,(R u121 Z3138 121),(R Z6368 u99 99),(R (R Z7113 u71 71) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z7138 u71 71) u99 99) u108 108),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u91 Z1391 91),(R (R Z3262 u111 111) u119 119),(R (R Z6534 u98 98) u99 99)⟩,⟨⟨Z482,(R Z7292 u119 119),Z482,Z482⟩,(R (R Z1786 u36 36) u39 39),Z3647,Z6767⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u112 112),(R Z7641 u119 119),(R (R u80 (R Z827 u72 72) 80) u112 112),(R (R u80 (R Z827 u72 72) 80) u112 112)⟩,Z2561,Z5482,(R Z6898 u71 71)⟩,⟨⟨(R u85 Z1122 85),(R (R Z7759 u98 98) u111 111),(R u85 Z1122 85),(R u85 Z1122 85)⟩,Z2877,Z6014,(R (R Z7020 u108 108) u119 119)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z7168 u71 71) u119 119),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1475 85),Z3281,(R (R Z6646 u108 108) u119 119)⟩,⟨⟨(R u91 Z550 91),(R (R Z7355 u98 98) u108 108),(R u91 Z550 91),(R u91 Z550 91)⟩,Z2117,Z3811,(R Z6804 u119 119)⟩,⟨⟨Z930,(R Z7670 u108 108),Z930,Z930⟩,Z2647,(R Z5628 u120 120),(R Z6922 u98 98)⟩,⟨⟨Z1147,(R (R Z7846 u111 111) u119 119),Z1147,Z1147⟩,(R u121 Z2945 121),Z6086,(R (R Z7046 u71 71) u108 108)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z7227,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1537,Z3375,Z6714⟩,⟨⟨Z640,Z7508,Z640,Z640⟩,Z2236,Z4960,(R Z6837 u119 119)⟩,⟨⟨Z1002,(R (R Z7695 u98 98) u119 119),Z1002,Z1002⟩,(R u100 Z2687 100),(R Z5789 u112 112),Z6971⟩,⟨Z1238,(R u121 (R u91 Z3041 91) 121),(R (R Z6152 u71 71) u111 111),(R (R Z7085 u71 71) u98 98)⟩⟩,⟨⟨⟨(R u8 Z354 8),(R (R Z7252 u98 98) u111 111),(R u8 Z354 8),(R u8 Z354 8)⟩,(R u91 Z1597 91),Z3446,(R Z6737 u71 71)⟩,⟨⟨(R u110 Z707 110),(R Z7536 u99 99),(R u110 Z707 110),(R u110 Z707 110)⟩,Z2395,(R Z5187 u120 120),(R (R Z6876 u111 111) u119 119)⟩,⟨⟨(R u85 Z1070 85),Z7727,(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R (R (R Z2803 u102 102) u117 117) u120 120),(R Z5853 u120 120),(R (R Z6992 u98 98) u99 99)⟩,⟨Z1350,Z3173,Z6390,(R Z7117 u71 71)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z7143 u71 71) u99 99) u119 119),Z35,Z35⟩,(R u27 Z1403 27),Z3269,(R (R Z6552 u98 98) u111 111)⟩,⟨⟨Z489,(R Z7333 u98 98),Z489,Z489⟩,(R (R u100 (R (R Z1868 u98 98) u99 99) 100) u108 108),Z3663,(R Z6772 u108 108)⟩,⟨⟨(R u65 Z859 65),(R (R Z7647 u98 98) u111 111),(R u65 Z859 65),(R u65 Z859 65)⟩,Z2580,(R Z5493 u112 112),Z6903⟩,⟨⟨(R u85 Z1126 85),(R (R Z7764 u98 98) u119 119),(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R u121 Z2932 121),(R Z6024 u119 119),(R (R Z7029 u111 111) u119 119)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7174,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1500,Z3289,(R (R Z6684 u111 111) u119 119)⟩,⟨⟨(R u91 Z558 91),(R (R Z7360 u98 98) u119 119),(R u91 Z558 91),(R u91 Z558 91)⟩,(R (R Z2167 u98 98) u108 108),Z3821,(R Z6822 u108 108)⟩,⟨⟨Z934,(R Z7679 u111 111),Z934,Z934⟩,Z2652,(R Z5637 u112 112),Z6928⟩,⟨(R u85 Z1175 85),(R u121 Z2976 121),(R Z6096 u119 119),(R (R Z7051 u71 71) u119 119)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z7233 u111 111),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,Z1547,Z3384,(R Z6721 u98 98)⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z7513 u99 99),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,(R Z2245 u36 36),Z5026,(R (R Z6843 u98 98) u111 111)⟩,⟨⟨Z1021,(R Z7701 u99 99),Z1021,Z1021⟩,(R u37 Z2703 37),(R (R Z5819 u112 112) u120 120),(R Z6977 u111 111)⟩,⟨(R (R Z1252 u72 72) u120 120),Z3096,(R Z6160 u71 71),(R Z7091 u71 71)⟩⟩,⟨⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),(R Z7256 u98 98),(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,(R u80 Z1640 80),Z3568,(R (R Z6743 u71 71) u111 111)⟩,⟨⟨(R u80 Z711 80),(R (R Z7550 u108 108) u119 119),(R u80 Z711 80),(R u80 Z711 80)⟩,(R Z2408 u39 39),(R Z5402 u112 112),Z6880⟩,⟨⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z7731,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,(R Z2827 u39 39),Z5861,(R Z6998 u98 98)⟩,⟨Z1357,(R u110 Z3198 110),(R Z6456 u98 98),(R (R Z7123 u71 71) u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z7128 u71 71) u98 98) u99 99),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u91 Z1381 91),Z3206,(R Z6508 u108 108)⟩,⟨⟨(R u65 Z437 65),(R Z7275 u108 108),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u37 (R u1 Z1666 1) 37),Z3635,Z6748⟩,⟨⟨Z724,(R Z7566 u119 119),Z724,Z724⟩,Z2541,Z5409,(R Z6887 u71 71)⟩,⟨⟨Z1109,(R (R Z7738 u98 98) u99 99),Z1109,Z1109⟩,Z2861,Z5954,(R Z7005 u99 99)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z7156 u71 71) u108 108) u119 119),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u91 Z1425 91),Z3274,(R (R Z6562 u98 98) u119 119)⟩,⟨⟨Z508,Z7340,Z508,Z508⟩,(R u37 Z1911 37),Z3729,Z6795⟩,⟨⟨Z898,(R (R Z7653 u99 99) u108 108),Z898,Z898⟩,(R Z2592 u98 98),(R Z5505 u120 120),(R Z6910 u108 108)⟩,⟨⟨Z1132,(R (R Z7794 u99 99) u119 119),Z1132,Z1132⟩,(R u121 Z2937 121),(R Z6062 u98 98),Z7035⟩⟩,⟨⟨⟨(R u1 Z101 1),Z7203,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1515,(R (R Z3316 u112 112) u120 120),Z6698⟩,⟨⟨(R u80 Z596 80),Z7394,(R u80 Z596 80),(R u80 Z596 80)⟩,Z2224,Z3854,Z6828⟩,⟨⟨(R u91 Z973 91),(R Z7685 u119 119),(R u91 Z973 91),(R u91 Z973 91)⟩,Z2662,(R (R Z5734 u112 112) u120 120),(R Z6950 u99 99)⟩,⟨(R u8 Z1204 8),(R u121 Z2981 121),(R (R Z6131 u71 71) u98 98),(R (R Z7061 u71 71) u108 108)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z7238 u98 98),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,(R u91 Z1584 91),Z3397,Z6728⟩,⟨⟨Z679,Z7521,Z679,Z679⟩,(R (R u110 (R (R Z2377 u102 102) u109 109) 110) u112 112),Z5119,(R Z6853 u99 99)⟩,⟨⟨Z1029,(R Z7714 u108 108),Z1029,Z1029⟩,Z2777,(R Z5840 u112 112),(R Z6982 u98 98)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z3103 u108 108),Z6358,(R (R Z7108 u71 71) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7134 u71 71) u98 98),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u91 Z1387 91),(R (R Z3258 u111 111) u119 119),Z6520⟩,⟨⟨Z459,(R Z7288 u119 119),Z459,Z459⟩,(R Z1735 u36 36),Z3642,(R Z6754 u98 98)⟩,⟨⟨(R (R Z776 u71 71) u111 111),(R Z7638 u111 111),(R (R Z776 u71 71) u111 111),(R (R Z776 u71 71) u111 111)⟩,Z2554,Z5448,(R (R Z6894 u71 71) u108 108)⟩,⟨⟨Z1113,(R (R Z7751 u98 98) u108 108),Z1113,Z1113⟩,Z2868,(R Z5996 u99 99),(R (R Z7017 u108 108) u111 111)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z7165 u71 71) u111 111) u119 119),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u91 Z1429 91),Z3278,(R (R Z6594 u99 99) u119 119)⟩,⟨⟨(R u91 Z544 91),Z7349,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u121 Z2093 121),Z3763,(R Z6801 u111 111)⟩,⟨⟨Z918,(R (R Z7658 u99 99) u119 119),Z918,Z918⟩,(R (R Z2641 u99 99) u119 119),(R Z5591 u112 112),(R Z6915 u119 119)⟩,⟨⟨Z1136,(R (R Z7830 u108 108) u119 119),Z1136,Z1136⟩,(R u121 Z2942 121),(R Z6076 u108 108),(R Z7042 u71 71)⟩⟩,⟨⟨⟨Z141,(R Z7210 u111 111),Z141,Z141⟩,Z1530,Z3359,(R Z6710 u119 119)⟩,⟨⟨(R u80 Z608 80),(R Z7503 u99 99),(R u80 Z608 80),(R u80 Z608 80)⟩,Z2230,Z3868,(R Z6834 u111 111)⟩,⟨⟨Z985,(R (R Z7692 u98 98) u111 111),Z985,Z985⟩,(R Z2672 u36 36),(R Z5747 u120 120),Z6956⟩,⟨(R u8 Z1215 8),(R u121 (R u91 Z3029 91) 121),(R (R Z6142 u71 71) u108 108),(R (R Z7066 u71 71) u119 119)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z7247,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R u91 Z1591 91),Z3441,(R Z6732 u71 71)⟩,⟨⟨Z703,(R Z7527 u98 98),Z703,Z703⟩,Z2383,(R Z5175 u112 112),(R (R Z6867 u108 108) u119 119)⟩,⟨⟨Z1034,(R Z7723 u111 111),Z1034,Z1034⟩,(R (R (R Z2800 u102 102) u117 117) u120 120),(R (R Z5849 u112 112) u120 120),Z6989⟩,⟨Z1329,(R u121 Z3144 121),(R Z6384 u111 111),(R Z7114 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z7140 u71 71) u99 99) u111 111),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u91 Z1392 91),(R (R Z3263 u111 111) u119 119),(R (R Z6536 u98 98) u99 99)⟩,⟨⟨Z484,(R Z7310 u98 98),Z484,Z484⟩,(R (R Z1787 u36 36) u39 39),Z3649,Z6768⟩,⟨⟨(R (R u80 (R Z828 u72 72) 80) u112 112),Z7642,(R (R u80 (R Z828 u72 72) 80) u112 112),(R (R u80 (R Z828 u72 72) 80) u112 112)⟩,Z2568,(R Z5488 u112 112),(R (R Z6899 u71 71) u119 119)⟩,⟨⟨(R u85 Z1123 85),(R (R Z7760 u98 98) u111 111),(R u85 Z1123 85),(R u85 Z1123 85)⟩,(R u57 Z2929 57),Z6016,(R Z7021 u108 108)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7169 u71 71),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1481 85),Z3282,(R (R Z6648 u108 108) u119 119)⟩,⟨⟨(R u91 Z554 91),(R (R Z7357 u98 98) u111 111),(R u91 Z554 91),(R u91 Z554 91)⟩,Z2132,Z3813,Z6818⟩,⟨⟨Z931,(R (R Z7671 u108 108) u119 119),Z931,Z931⟩,Z2648,Z5631,(R Z6923 u99 99)⟩,⟨Z1148,(R u121 Z2973 121),Z6088,(R (R Z7048 u71 71) u111 111)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z7228 u98 98),(R u100 Z187 100),(R u100 Z187 100)⟩,Z1538,Z3378,Z6715⟩,⟨⟨Z643,Z7509,Z643,Z643⟩,Z2239,Z4982,Z6838⟩,⟨⟨Z1005,(R Z7696 u98 98),Z1005,Z1005⟩,(R u100 Z2689 100),Z5793,(R Z6972 u98 98)⟩,⟨(R Z1248 u72 72),Z3052,(R Z6154 u71 71),(R (R Z7086 u71 71) u99 99)⟩⟩,⟨⟨⟨(R u8 Z356 8),(R Z7253 u98 98),(R u8 Z356 8),(R u8 Z356 8)⟩,(R u91 Z1598 91),Z3449,(R (R Z6738 u71 71) u98 98)⟩,⟨⟨(R u80 Z708 80),(R (R Z7537 u99 99) u119 119),(R u80 Z708 80),(R u80 Z708 80)⟩,(R Z2403 u39 39),(R Z5189 u120 120),(R Z6877 u111 111)⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),(R Z7728 u119 119),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,Z2813,Z5854,(R (R Z6994 u98 98) u108 108)⟩,⟨Z1351,(R u110 Z3187 110),Z6392,(R (R Z7118 u71 71) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7144 u71 71) u99 99),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u91 Z1421 91),Z3270,(R Z6554 u98 98)⟩,⟨⟨Z500,(R Z7334 u99 99),Z500,Z500⟩,(R u37 Z1875 37),Z3665,(R Z6774 u111 111)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z7648 u98 98),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z2585,Z5494,Z6905⟩,⟨⟨(R u85 Z1127 85),(R (R Z7768 u98 98) u119 119),(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u121 Z2933 121),(R Z6032 u71 71),(R Z7030 u111 111)⟩⟩,⟨⟨⟨(R Z87 u98 98),Z7176,(R Z87 u98 98),(R Z87 u98 98)⟩,Z1501,Z3294,Z6690⟩,⟨⟨Z565,(R Z7361 u98 98),Z565,Z565⟩,Z2175,Z3823,(R Z6824 u111 111)⟩,⟨⟨Z935,(R (R Z7680 u111 111) u119 119),Z935,Z935⟩,Z2654,(R Z5649 u120 120),Z6929⟩,⟨(R u85 Z1176 85),(R u121 Z2977 121),Z6098,(R Z7056 u71 71)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z7234,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,Z1550,Z3385,(R Z6722 u99 99)⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z7515 u108 108),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,(R Z2247 u36 36),(R Z5029 u112 112),(R Z6844 u98 98)⟩,⟨⟨Z1022,(R Z7702 u99 99),Z1022,Z1022⟩,Z2753,(R Z5820 u112 112),Z6978⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z3099 u108 108),(R (R Z6162 u71 71) u119 119),(R Z7092 u71 71)⟩⟩,⟨⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R (R Z7258 u99 99) u108 108),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,(R u80 Z1646 80),Z3603,(R Z6744 u71 71)⟩,⟨⟨(R u110 (R u80 Z712 80) 110),(R Z7557 u111 111),(R u110 (R u80 Z712 80) 110),(R u110 (R u80 Z712 80) 110)⟩,Z2441,Z5403,(R Z6881 u119 119)⟩,⟨⟨Z1095,(R Z7732 u119 119),Z1095,Z1095⟩,(R Z2829 u39 39),Z5862,(R (R Z6999 u98 98) u119 119)⟩,⟨Z1358,(R u110 Z3200 110),(R Z6460 u99 99),(R Z7124 u71 71)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z7130 u71 71) u98 98) u108 108),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u91 Z1383 91),Z3211,(R Z6514 u111 111)⟩,⟨⟨(R u65 Z441 65),(R (R Z7276 u108 108) u119 119),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u37 (R u1 Z1672 1) 37),Z3637,Z6750⟩,⟨⟨Z739,(R Z7633 u98 98),Z739,Z739⟩,Z2542,(R Z5412 u120 120),(R Z6889 u71 71)⟩,⟨⟨Z1110,(R (R (R Z7739 u98 98) u99 99) u119 119),Z1110,Z1110⟩,Z2863,Z5974,(R Z7006 u99 99)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z7157 u71 71) u108 108),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u91 Z1426 91),Z3275,(R (R Z6564 u98 98) u119 119)⟩,⟨⟨Z509,Z7342,Z509,Z509⟩,(R u37 Z1912 37),Z3750,(R Z6796 u98 98)⟩,⟨⟨Z906,(R (R Z7655 u99 99) u111 111),Z906,Z906⟩,(R Z2593 u98 98),Z5507,(R Z6912 u111 111)⟩,⟨⟨Z1133,(R Z7827 u108 108),Z1133,Z1133⟩,(R u121 Z2938 121),(R Z6066 u99 99),(R Z7036 u119 119)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z7205 u98 98),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1518,Z3323,Z6700⟩,⟨⟨(R u80 Z602 80),(R Z7397 u119 119),(R u80 Z602 80),(R u80 Z602 80)⟩,Z2226,Z3860,(R Z6829 u98 98)⟩,⟨⟨(R u91 Z977 91),Z7686,(R u91 Z977 91),(R u91 Z977 91)⟩,Z2665,(R Z5735 u112 112),(R Z6952 u108 108)⟩,⟨(R u8 Z1207 8),(R u121 Z2982 121),(R (R Z6132 u71 71) u98 98),(R (R Z7063 u71 71) u111 111)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z7243 u111 111),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,(R u91 Z1585 91),Z3413,(R Z6729 u119 119)⟩,⟨⟨Z688,(R (R Z7522 u98 98) u99 99),Z688,Z688⟩,(R (R u110 (R Z2378 u109 109) 110) u112 112),Z5140,(R (R Z6854 u99 99) u119 119)⟩,⟨⟨Z1031,(R Z7715 u108 108),Z1031,Z1031⟩,Z2778,(R Z5842 u112 112),(R Z6983 u99 99)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R u57 Z3111 57),(R Z6362 u98 98),(R (R Z7109 u71 71) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z7135 u71 71) u98 98) u119 119),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z1389 91),(R Z3259 u119 119),(R Z6526 u119 119)⟩,⟨⟨Z480,Z7289,Z480,Z480⟩,(R Z1736 u36 36),Z3644,Z6761⟩,⟨⟨(R u80 Z815 80),Z7639,(R u80 Z815 80),(R u80 Z815 80)⟩,Z2557,Z5458,(R (R Z6896 u71 71) u111 111)⟩,⟨⟨Z1114,(R (R (R Z7752 u98 98) u108 108) u119 119),Z1114,Z1114⟩,Z2870,(R Z6004 u108 108),(R Z7018 u108 108)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z7166 u71 71) u111 111),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u91 Z1430 91),Z3279,(R (R Z6596 u99 99) u119 119)⟩,⟨⟨(R u91 Z546 91),(R Z7351 u119 119),(R u91 Z546 91),(R u91 Z546 91)⟩,(R u121 Z2100 121),Z3799,Z6802⟩,⟨⟨Z924,(R Z7659 u99 99),Z924,Z924⟩,(R Z2642 u119 119),(R Z5601 u112 112),Z6916⟩,⟨⟨Z1137,(R Z7843 u111 111),Z1137,Z1137⟩,(R u121 Z2943 121),(R Z6082 u111 111),(R (R Z7043 u71 71) u98 98)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z7211,(R Z165 u36 36),(R Z165 u36 36)⟩,Z1533,Z3372,(R Z6712 u119 119)⟩,⟨⟨(R Z615 u108 108),(R Z7505 u108 108),(R Z615 u108 108),(R Z615 u108 108)⟩,Z2233,Z3883,Z6835⟩,⟨⟨Z989,(R Z7693 u98 98),Z989,Z989⟩,(R Z2673 u36 36),(R Z5749 u120 120),(R Z6957 u119 119)⟩,⟨(R u8 Z1220 8),(R u121 (R u91 Z3038 91) 121),(R (R Z6144 u71 71) u108 108),(R Z7083 u71 71)⟩⟩,⟨⟨⟨(R u8 Z308 8),(R (R Z7248 u98 98) u99 99),(R u8 Z308 8),(R u8 Z308 8)⟩,(R u91 Z1592 91),Z3443,(R Z6734 u71 71)⟩,⟨⟨(R u110 Z704 110),(R Z7528 u98 98),(R u110 Z704 110),(R u110 Z704 110)⟩,Z2385,(R Z5177 u112 112),(R Z6868 u108 108)⟩,⟨⟨Z1037,(R Z7724 u111 111),Z1037,Z1037⟩,(R (R Z2801 u117 117) u120 120),(R Z5850 u112 112),(R Z6990 u119 119)⟩,⟨Z1344,Z3158,Z6386,(R Z7115 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7141 u71 71) u99 99),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u91 Z1393 91),Z3264,(R (R Z6542 u98 98) u108 108)⟩,⟨⟨Z485,(R Z7311 u99 99),Z485,Z485⟩,(R (R Z1788 u36 36) u39 39),Z3651,(R Z6769 u98 98)⟩,⟨⟨(R (R u80 (R Z829 u72 72) 80) u112 112),(R (R Z7643 u98 98) u99 99),(R (R u80 (R Z829 u72 72) 80) u112 112),(R (R u80 (R Z829 u72 72) 80) u112 112)⟩,Z2574,(R (R Z5490 u112 112) u120 120),(R Z6900 u71 71)⟩,⟨⟨(R u85 Z1124 85),(R (R (R Z7761 u98 98) u111 111) u119 119),(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u121 Z2930 121),Z6018,(R Z7027 u111 111)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z7170 u71 71) u119 119),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1493 85),Z3283,(R Z6676 u111 111)⟩,⟨⟨(R u91 Z555 91),(R Z7358 u98 98),(R u91 Z555 91),(R u91 Z555 91)⟩,(R u110 Z2150 110),Z3816,(R Z6819 u98 98)⟩,⟨⟨Z932,(R Z7672 u108 108),Z932,Z932⟩,Z2649,(R Z5635 u112 112),(R Z6925 u108 108)⟩,⟨Z1158,(R u121 Z2974 121),Z6090,(R Z7049 u71 71)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z7229 u99 99),(R Z188 u72 72),(R Z188 u72 72)⟩,Z1539,Z3380,Z6717⟩,⟨⟨Z647,Z7511,Z647,Z647⟩,Z2242,Z5021,(R (R Z6839 u98 98) u99 99)⟩,⟨⟨Z1016,(R (R Z7698 u99 99) u108 108),Z1016,Z1016⟩,(R u100 Z2693 100),(R Z5799 u112 112),(R Z6973 u99 99)⟩,⟨(R (R Z1250 u72 72) u120 120),Z3069,(R Z6156 u71 71),(R (R Z7088 u71 71) u108 108)⟩⟩,⟨⟨⟨(R u8 Z359 8),(R Z7254 u98 98),(R u8 Z359 8),(R u8 Z359 8)⟩,Z1606,Z3495,(R (R Z6739 u71 71) u99 99)⟩,⟨⟨(R u80 Z709 80),(R Z7548 u108 108),(R u80 Z709 80),(R u80 Z709 80)⟩,(R Z2404 u39 39),Z5191,Z6878⟩,⟨⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z7729,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,Z2815,(R Z5857 u120 120),(R (R Z6996 u98 98) u111 111)⟩,⟨Z1355,(R u110 Z3192 110),(R Z6394 u119 119),(R (R Z7119 u71 71) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z7153 u71 71) u108 108) u111 111),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u91 Z1422 91),Z3271,(R Z6556 u98 98)⟩,⟨⟨Z501,(R Z7336 u108 108),Z501,Z501⟩,(R u37 Z1876 37),Z3666,Z6776⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z7649 u98 98),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R Z2588 u98 98),(R Z5495 u120 120),Z6906⟩,⟨⟨(R u85 Z1128 85),(R (R Z7779 u99 99) u108 108),(R u85 Z1128 85),(R u85 Z1128 85)⟩,(R u121 Z2934 121),Z6046,Z7031⟩⟩,⟨⟨⟨Z88,(R Z7178 u98 98),Z88,Z88⟩,Z1504,Z3303,Z6692⟩,⟨⟨Z580,(R Z7379 u108 108),Z580,Z580⟩,(R (R (R Z2217 u99 99) u108 108) u111 111),Z3824,Z6825⟩,⟨⟨(R u91 Z964 91),(R Z7681 u111 111),(R u91 Z964 91),(R u91 Z964 91)⟩,Z2656,Z5651,Z6931⟩,⟨(R (R Z1199 u71 71) u119 119),(R u121 Z2978 121),Z6100,(R Z7057 u71 71)⟩⟩,⟨⟨⟨Z247,Z7235,Z247,Z247⟩,Z1552,Z3390,(R Z6724 u108 108)⟩,⟨⟨Z671,Z7518,Z671,Z671⟩,(R u37 Z2291 37),Z5033,(R Z6845 u98 98)⟩,⟨⟨Z1026,(R (R Z7703 u99 99) u119 119),Z1026,Z1026⟩,Z2774,(R Z5822 u112 112),Z6979⟩,⟨(R u57 (R u27 Z1258 27) 57),Z3100,(R (R Z6164 u71 71) u119 119),(R (R Z7093 u71 71) u119 119)⟩⟩,⟨⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R Z7262 u99 99),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,(R u80 Z1649 80),Z3613,(R Z6745 u71 71)⟩,⟨⟨(R u110 (R u80 Z713 80) 110),(R (R Z7559 u111 111) u119 119),(R u110 (R u80 Z713 80) 110),(R u110 (R u80 Z713 80) 110)⟩,(R u121 Z2516 121),(R Z5404 u120 120),(R Z6883 u119 119)⟩,⟨⟨Z1106,(R (R (R Z7734 u98 98) u99 99) u108 108),Z1106,Z1106⟩,(R Z2830 u39 39),(R Z5863 u120 120),(R Z7000 u98 98)⟩,⟨(R u91 Z1378 91),(R u110 Z3201 110),Z6480,(R Z7125 u71 71)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z7132 u71 71) u98 98) u111 111),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u91 Z1384 91),Z3219,(R Z6516 u111 111)⟩,⟨⟨(R u65 Z443 65),(R (R Z7285 u111 111) u119 119),(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1733 u36 36),Z3639,Z6752⟩,⟨⟨(R u80 Z751 80),(R Z7634 u99 99),(R u80 Z751 80),(R u80 Z751 80)⟩,Z2552,(R Z5436 u112 112),(R (R Z6891 u71 71) u98 98)⟩,⟨⟨Z1111,(R (R (R Z7749 u98 98) u108 108) u111 111),Z1111,Z1111⟩,Z2864,Z5976,(R (R Z7007 u99 99) u119 119)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z7163 u71 71) u111 111),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u91 Z1427 91),Z3276,(R Z6568 u98 98)⟩,⟨⟨Z511,(R Z7343 u98 98),Z511,Z511⟩,(R u37 Z1915 37),Z3754,(R Z6797 u99 99)⟩,⟨⟨Z909,(R Z7656 u99 99),Z909,Z909⟩,Z2594,Z5513,Z6913⟩,⟨⟨Z1134,(R (R Z7828 u108 108) u119 119),Z1134,Z1134⟩,(R u121 Z2939 121),(R Z6068 u99 99),(R Z7039 u71 71)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z7206 u99 99),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1522,Z3326,(R Z6702 u119 119)⟩,⟨⟨(R u80 Z603 80),Z7501,(R u80 Z603 80),(R u80 Z603 80)⟩,Z2227,Z3861,(R Z6830 u99 99)⟩,⟨⟨(R u91 Z979 91),(R Z7687 u119 119),(R u91 Z979 91),(R u91 Z979 91)⟩,(R Z2668 u36 36),(R Z5736 u112 112),(R Z6954 u111 111)⟩,⟨(R u8 Z1209 8),(R u57 (R u27 Z3003 27) 57),(R (R Z6134 u71 71) u99 99),(R Z7064 u71 71)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z7244,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,(R u91 Z1586 91),Z3415,Z6730⟩,⟨⟨(R u80 Z698 80),(R (R Z7524 u98 98) u108 108),(R u80 Z698 80),(R u80 Z698 80)⟩,(R (R u110 (R (R Z2379 u102 102) u109 109) 110) u112 112),(R Z5165 u112 112),(R Z6855 u99 99)⟩,⟨⟨Z1032,(R (R Z7716 u108 108) u119 119),Z1032,Z1032⟩,Z2779,(R (R Z5847 u112 112) u120 120),(R Z6985 u108 108)⟩,⟨Z1307,(R u121 Z3132 121),(R Z6364 u98 98),(R (R Z7111 u71 71) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7136 u71 71) u98 98),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u91 Z1390 91),(R Z3260 u111 111),(R Z6528 u119 119)⟩,⟨⟨Z481,(R Z7290 u119 119),Z481,Z481⟩,Z1737,Z3645,(R Z6762 u119 119)⟩,⟨⟨(R (R u80 (R Z825 u72 72) 80) u112 112),Z7640,(R (R u80 (R Z825 u72 72) 80) u112 112),(R (R u80 (R Z825 u72 72) 80) u112 112)⟩,Z2560,Z5475,(R Z6897 u71 71)⟩,⟨⟨Z1115,(R (R Z7753 u98 98) u108 108),Z1115,Z1115⟩,Z2872,(R Z6012 u111 111),(R Z7019 u108 108)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7167 u71 71),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1447,Z3280,(R Z6642 u108 108)⟩,⟨⟨(R u91 Z548 91),(R (R Z7353 u98 98) u99 99),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u121 Z2106 121),Z3810,Z6803⟩,⟨⟨Z929,(R Z7669 u108 108),Z929,Z929⟩,(R (R Z2645 u99 99) u119 119),Z5602,Z6920⟩,⟨⟨Z1140,(R (R Z7844 u111 111) u119 119),Z1140,Z1140⟩,(R u121 Z2944 121),(R Z6084 u111 111),(R (R Z7044 u71 71) u99 99)⟩⟩,⟨⟨⟨(R u100 Z176 100),Z7212,(R u100 Z176 100),(R u100 Z176 100)⟩,Z1535,Z3373,(R Z6713 u71 71)⟩,⟨⟨Z618,(R Z7507 u111 111),Z618,Z618⟩,Z2235,Z3891,Z6836⟩,⟨⟨Z1001,(R Z7694 u98 98),Z1001,Z1001⟩,(R u100 Z2676 100),Z5751,Z6958⟩,⟨Z1232,(R u121 (R u91 Z3040 91) 121),(R (R Z6150 u71 71) u111 111),(R Z7084 u71 71)⟩⟩,⟨⟨⟨(R Z326 u39 39),(R (R Z7250 u98 98) u108 108),(R Z326 u39 39),(R Z326 u39 39)⟩,(R u91 Z1596 91),Z3445,(R Z6736 u71 71)⟩,⟨⟨(R u110 Z706 110),(R Z7535 u99 99),(R u110 Z706 110),(R u110 Z706 110)⟩,Z2394,(R Z5179 u120 120),(R Z6875 u111 111)⟩,⟨⟨Z1039,(R (R Z7725 u111 111) u119 119),Z1039,Z1039⟩,(R (R (R Z2802 u102 102) u117 117) u120 120),(R Z5851 u112 112),Z6991⟩,⟨Z1347,Z3169,Z6388,(R (R Z7116 u71 71) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z7142 u71 71) u99 99),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R u27 Z1397 27),Z3267,(R (R Z6544 u98 98) u108 108)⟩,⟨⟨Z488,(R Z7318 u119 119),Z488,Z488⟩,(R u104 (R u100 Z1863 100) 104),Z3661,(R Z6770 u99 99)⟩,⟨⟨Z830,(R (R Z7645 u98 98) u108 108),Z830,Z830⟩,Z2578,(R Z5491 u112 112),Z6901⟩,⟨⟨(R u85 Z1125 85),(R Z7763 u98 98),(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R u121 Z2931 121),(R Z6022 u119 119),(R Z7028 u111 111)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7172 u71 71) u119 119),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1496,Z3284,(R (R Z6682 u111 111) u119 119)⟩,⟨⟨(R u91 Z557 91),(R Z7359 u98 98),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u110 Z2162 110),Z3820,(R Z6820 u99 99)⟩,⟨⟨Z933,(R Z7678 u111 111),Z933,Z933⟩,Z2651,(R Z5636 u112 112),(R Z6927 u111 111)⟩,⟨(R Z1169 u21 21),(R u121 Z2975 121),(R Z6094 u119 119),(R Z7050 u71 71)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z7231 u108 108),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,Z1544,Z3382,Z6719⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z7512 u98 98),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,(R Z2244 u36 36),(R Z5022 u112 112),(R (R Z6841 u98 98) u108 108)⟩,⟨⟨Z1018,(R (R Z7700 u99 99) u111 111),Z1018,Z1018⟩,(R Z2695 u120 120),(R Z5811 u120 120),(R Z6975 u108 108)⟩,⟨(R (R Z1251 u72 72) u120 120),Z3074,(R Z6158 u71 71),(R (R Z7090 u71 71) u111 111)⟩⟩,⟨⟨⟨(R u8 Z365 8),(R (R Z7255 u98 98) u119 119),(R u8 Z365 8),(R u8 Z365 8)⟩,(R u80 Z1635 80),Z3542,(R (R Z6741 u71 71) u108 108)⟩,⟨⟨(R u110 (R u80 Z710 80) 110),(R Z7549 u108 108),(R u110 (R u80 Z710 80) 110),(R u110 (R u80 Z710 80) 110)⟩,(R Z2407 u39 39),Z5321,(R Z6879 u119 119)⟩,⟨⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R Z7730 u119 119),(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,Z2821,Z5860,(R Z6997 u98 98)⟩,⟨Z1356,(R u110 Z3196 110),Z6400,(R (R Z7121 u71 71) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z7154 u71 71) u108 108),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u91 Z1423 91),Z3272,(R Z6558 u98 98)⟩,⟨⟨Z506,(R Z7338 u111 111),Z506,Z506⟩,(R u37 Z1885 37),Z3670,(R Z6777 u119 119)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z7650 u98 98) u119 119),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R Z2590 u98 98),Z5496,(R Z6907 u98 98)⟩,⟨⟨(R u85 Z1129 85),(R Z7791 u99 99),(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R u121 Z2935 121),Z6056,(R Z7032 u119 119)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z7179 u99 99),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1507,(R (R Z3314 u112 112) u120 120),(R Z6694 u119 119)⟩,⟨⟨(R u80 Z592 80),(R Z7380 u108 108),(R u80 Z592 80),(R u80 Z592 80)⟩,(R (R Z2220 u99 99) u108 108),Z3830,Z6826⟩,⟨⟨(R u91 Z967 91),Z7682,(R u91 Z967 91),(R u91 Z967 91)⟩,Z2658,(R Z5656 u112 112),Z6947⟩,⟨Z1201,(R u121 Z2979 121),(R (R Z6129 u71 71) u98 98),(R (R Z7058 u71 71) u98 98)⟩⟩,⟨⟨⟨(R u8 Z261 8),(R Z7236 u119 119),(R u8 Z261 8),(R u8 Z261 8)⟩,(R u27 Z1571 27),Z3394,(R Z6726 u111 111)⟩,⟨⟨Z676,Z7519,Z676,Z676⟩,(R u110 Z2374 110),(R Z5039 u112 112),(R (R Z6846 u98 98) u119 119)⟩,⟨⟨Z1027,(R Z7704 u99 99),Z1027,Z1027⟩,Z2775,(R Z5828 u120 120),(R Z6980 u119 119)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z3101 u108 108),Z6222,(R Z7094 u71 71)⟩⟩,⟨⟨⟨(R u1 Z411 1),(R (R Z7263 u99 99) u119 119),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u80 Z1652 80),Z3632,(R (R Z6746 u71 71) u119 119)⟩,⟨⟨(R u110 Z715 110),Z7561,(R u110 Z715 110),(R u110 Z715 110)⟩,(R u121 Z2523 121),Z5405,(R Z6884 u71 71)⟩,⟨⟨Z1107,(R (R (R Z7736 u98 98) u99 99) u111 111),Z1107,Z1107⟩,(R Z2831 u39 39),(R Z5865 u120 120),(R (R Z7002 u99 99) u108 108)⟩,⟨(R u91 Z1379 91),(R u110 Z3203 110),Z6484,(R (R Z7126 u71 71) u119 119)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16693 ok16693)
