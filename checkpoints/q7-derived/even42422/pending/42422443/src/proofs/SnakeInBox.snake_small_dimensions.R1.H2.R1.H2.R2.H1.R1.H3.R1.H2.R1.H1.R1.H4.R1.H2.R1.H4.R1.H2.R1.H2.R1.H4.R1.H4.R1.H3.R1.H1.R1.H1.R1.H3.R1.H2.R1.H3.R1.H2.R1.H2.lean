import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s26926 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878287699444989976) (lf 57349) (lf 57349)) (node (lf 466983) (lf 1144040757645934694) (lf 466983) (lf 466983)) (node (lf 14698569883) (lf 15838576652) (lf 14698569883) (lf 14698569883)) (lf 13872496543863466164280)) (node (node (lf 83418980732527781374738436) (lf 1026927928967725100) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35738221977629) (lf 9933086740) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876069) (lf 8117261028144852451348) (lf 1876069) (lf 1876069)) (lf 141304358985951)) (node (node (lf 121508719730843) (lf 1135024766928781398) (lf 121508719730843) (lf 121508719730843)) (node (lf 17248559293) (lf 15838576691) (lf 17248559293) (lf 17248559293)) (node (lf 128108608659657) (lf 1153029265336860720) (lf 128108608659657) (lf 128108608659657)) (lf 3326221)) (node (node (lf 57727649128457) (lf 837756399626174494) (lf 57727649128457) (lf 57727649128457)) (node (lf 6375989263) (lf 15972810760) (lf 6375989263) (lf 6375989263)) (node (lf 70926084202605) (lf 140752253354076) (lf 70926084202605) (lf 70926084202605)) (lf 3342663))) (node (node (node (lf 1409392645) (lf 878294296783290396) (lf 1409392645) (lf 1409392645)) (node (lf 1368215) (lf 1466376) (lf 1368215) (lf 1368215)) (node (lf 121510733455517) (lf 882786895388639246) (lf 121510733455517) (lf 121510733455517)) (lf 16980599019)) (node (node (lf 1677910023) (lf 900827139937992756) (lf 1677910023) (lf 1677910023)) (node (lf 103916399665309) (lf 107764152565808) (lf 103916399665309) (lf 103916399665309)) (node (lf 134706081112293) (lf 8560172037099036901396) (lf 134706081112293) (lf 134706081112293)) (lf 70927023808609)) (node (node (lf 999903581552459926) (lf 1144040762276560998) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117111478853765) (lf 1062971565098647603) (lf 117111478853765) (lf 117111478853765)) (node (lf 8255283307) (lf 8117450201319434911804) (lf 8255283307) (lf 8255283307)) (lf 3326235)) (node (node (lf 59926672416781) (lf 1008898683024703528) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698602707) (lf 81367081844748) (lf 14698602707) (lf 14698602707)) (lf 811059) (lf 3440993))) (node (node (node (lf 40134926082057) (lf 878296495940796446) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416622761) (lf 108863664209932) (lf 12416622761) (lf 12416622761)) (node (lf 69825364418591) (lf 122052099309582) (lf 69825364418591) (lf 69825364418591)) (lf 114852675792889672658419772)) (node (node (lf 1261038683667218452) (lf 1116999922454822970) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 9298023808194401632412) (lf 1112497972765573188) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 108203214755541699262988326) (lf 10335158298) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 141304359002361)) (node (node (lf 1843393) (lf 7895918118056491204636) (lf 1843393) (lf 1843393)) (node (lf 8486466157489772093634) (lf 129749619949576) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 62129722662957) (lf 8560181070686570725444) (lf 62129722662957) (lf 62129722662957)) (lf 3375413)) (node (node (lf 35737416622125) (lf 1116987273641852972) (lf 35737416622125) (lf 35737416622125)) (node (lf 134704470204565) (lf 1044919782924828684) (lf 134704470204565) (lf 134704470204565)) (lf 8389599349) (lf 3309933))) (node (node (node (lf 9961593105864873598986) (lf 878307491728326696) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 138001394393243) (lf 417806) (lf 138001394393243) (lf 138001394393243)) (node (lf 193522637217884) (lf 14764703758) (lf 193522637217884) (lf 193522637217884)) (lf 141304224522429)) (node (node (lf 1286173) (lf 1035937878545055816) (lf 1286173) (lf 1286173)) (node (lf 12819325103) (lf 13288529990) (lf 12819325103) (lf 12819325103)) (node (lf 62129454243913) (lf 127553684439066) (lf 62129454243913) (lf 62129454243913)) (lf 3195139)) (node (node (lf 125356406571140) (lf 7822284264148849655836) (lf 125356406571140) (lf 125356406571140)) (node (lf 876623) (lf 120952453464072) (lf 876623) (lf 876623)) (node (lf 69826572574823) (lf 8781713136357328388164) (lf 69826572574823) (lf 69826572574823)) (lf 3350935)) (node (node (lf 417811) (lf 9372062987713613070400) (lf 417811) (lf 417811)) (node (lf 1108003719927611542) (lf 891820483057057804) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16980549813) (lf 3506553)))) (node (node (node (node (lf 548883) (lf 878300893584719896) (lf 548883) (lf 548883)) (node (lf 93696104730989123072213014) (lf 1144052852273938544) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 51133398294557) (lf 1044956066809085964) (lf 51133398294557) (lf 51133398294557)) (lf 136905641238713)) (node (node (lf 117108525703317) (lf 1135014320024813612) (lf 117108525703317) (lf 117108525703317)) (node (lf 68723839311901) (lf 1112516661242298388) (lf 68723839311901) (lf 68723839311901)) (node (lf 64328745918533) (lf 9932505108) (lf 64328745918533) (lf 64328745918533)) (lf 140203773386943)) (node (node (lf 121508719730837) (lf 123158389456992) (lf 121508719730837) (lf 121508719730837)) (node (lf 565315) (lf 15972810803) (lf 565315) (lf 565315)) (node (lf 136904835899593) (lf 14898937904) (lf 136904835899593) (lf 136904835899593)) (lf 3260687)) (node (node (lf 15637749927) (lf 783718701655769128) (lf 15637749927) (lf 15637749927)) (node (lf 1958095) (lf 1044957166320730120) (lf 1958095) (lf 1958095)) (node (lf 70926084202545) (lf 140752387571806) (lf 70926084202545) (lf 70926084202545)) (lf 3342667))) (node (node (node (lf 13221666949) (lf 878307490923020316) (lf 13221666949) (lf 13221666949)) (node (lf 1515577) (lf 120954265763848) (lf 1515577) (lf 1515577)) (node (lf 139103322218653) (lf 1071938082556772366) (lf 139103322218653) (lf 139103322218653)) (lf 17114816731)) (node (node (lf 10671562903) (lf 1035935128759353396) (lf 10671562903) (lf 10671562903)) (node (lf 106115557138605) (lf 1466416) (lf 106115557138605) (lf 106115557138605)) (node (lf 16443580645) (lf 120956211920916) (lf 16443580645) (lf 16443580645)) (lf 70927023611969)) (node (node (lf 1581215) (lf 1135043458626453624) (lf 1581215) (lf 1581215)) (node (lf 1026930679425286276) (lf 81365202731016) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16846266603) (lf 9445615774628938547260) (lf 16846266603) (lf 16846266603)) (lf 3457315)) (node (node (lf 15906349229) (lf 9150620980841263448104) (lf 15906349229) (lf 15906349229)) (node (lf 51132995625029) (lf 9932275724) (lf 51132995625029) (lf 51132995625029)) (lf 2007267) (lf 3375461))) (node (node (node (lf 9740205152083657170950) (lf 954870333990141982) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12953526425) (lf 2023436) (lf 12953526425) (lf 12953526425)) (node (lf 122610245099679) (lf 882808885621522446) (lf 122610245099679) (lf 122610245099679)) (lf 114852675792886373586534460)) (node (node (lf 1269787) (lf 954870336271843392) (lf 1269787) (lf 1269787)) (node (lf 4362592303) (lf 16577495108) (lf 4362592303) (lf 4362592303)) (node (lf 131407143526599) (lf 7231970438291049119770) (lf 131407143526599) (lf 131407143526599)) (lf 141304358969537)) (node (node (lf 11611218053) (lf 9371657643955939688476) (lf 11611218053) (lf 11611218053)) (node (lf 8486466157489704943750) (lf 990873288056143880) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429734148749317144620) (lf 127556503011396) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3506485)) (node (node (lf 35737416605737) (lf 7822284277342989189172) (lf 35737416605737) (lf 35737416605737)) (node (lf 1098995421161226388) (lf 107756703318028) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8389566565) (lf 3457393))) (node (node (node (lf 10403094675) (lf 1008913530189774888) (lf 10403094675) (lf 10403094675)) (node (lf 1548349) (lf 135805524606990) (lf 1548349) (lf 1548349)) (node (lf 17248821471) (lf 15972810766) (lf 17248821471) (lf 17248821471)) (lf 139104127525053)) (node (node (lf 33537051025421) (lf 1144024269602144328) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325167) (lf 1044943973187911750) (lf 17114325167) (lf 17114325167)) (node (lf 57731273269289) (lf 8560289133987883630618) (lf 57731273269289) (lf 57731273269289)) (lf 3514795)) (node (node (lf 6912548903) (lf 9371909845535072895004) (lf 6912548903) (lf 6912548903)) (node (lf 1695939) (lf 1044938474622779400) (lf 1695939) (lf 1695939)) (node (lf 110620845065368920025317422) (lf 127556637229126) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3522881)) (node (node (lf 1482805) (lf 1035937872975020104) (lf 1482805) (lf 1482805)) (node (lf 6376104027) (lf 1044942872669356044) (lf 6376104027) (lf 6376104027)) (lf 991351) (lf 3375485)))) (node (node (node (node (lf 1597573) (lf 954870333587488792) (lf 1597573) (lf 1597573)) (node (lf 1515671) (lf 81367283171336) (lf 1515671) (lf 1515671)) (node (lf 68725718556701) (lf 1062971565098647564) (lf 68725718556701) (lf 68725718556701)) (lf 1153058410315284664)) (node (node (lf 6641530511650192507012) (lf 900827139535339566) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 95509714830349899919622172) (lf 882803943590625306) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 13134604255219359170628) (lf 1062930883168043028) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 9445881518900173848766)) (node (node (lf 34636696870927) (lf 1035953271707844708) (lf 34636696870927) (lf 34636696870927)) (node (lf 1728707) (lf 17180917811) (lf 1728707) (lf 1728707)) (node (lf 1117020816129425608) (lf 17180917808) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3375385)) (node (node (lf 12483674284) (lf 8486340035802906968104) (lf 12483674284) (lf 12483674284)) (node (lf 15101190345) (lf 3221340172) (lf 15101190345) (lf 15101190345)) (node (lf 70926084153393) (lf 130857722298476) (lf 70926084153393) (lf 70926084153393)) (lf 3424599))) (node (node (node (lf 1543577607) (lf 1008913529384468508) (lf 1543577607) (lf 1543577607)) (node (lf 8120639541) (lf 12012601356) (lf 8120639541) (lf 8120639541)) (node (lf 1135028616763703452) (lf 891797393312530446) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 2072701)) (node (node (lf 14429642899) (lf 1144021519816441908) (lf 14429642899) (lf 14429642899)) (node (lf 139101174472877) (lf 135804450734128) (lf 139101174472877) (lf 139101174472877)) (node (lf 15906676933) (lf 130851816718356) (lf 15906676933) (lf 15906676933)) (lf 70926889525345)) (node (node (lf 12953297049) (lf 8486258962213521129496) (lf 12953297049) (lf 12953297049)) (node (lf 56630687899719) (lf 108856348868616) (lf 56630687899719) (lf 56630687899719)) (node (lf 1958123) (lf 127555966140476) (lf 1958123) (lf 1958123)) (lf 3457321)) (node (node (lf 34637904994319) (lf 1144006672785473576) (lf 34637904994319) (lf 34637904994319)) (node (lf 12544308438262509879364) (lf 1062930883167813644) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2023635) (lf 3539301))) (node (node (node (lf 221195) (lf 107212987826206) (lf 221195) (lf 221195)) (node (lf 16711622809) (lf 135805256138764) (lf 16711622809) (lf 16711622809)) (node (lf 9371954918371161194654) (lf 891820483057057806) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 139105067180253)) (node (node (lf 85232590957988797898440714) (lf 1035935129564659776) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8523341883) (lf 1044942877702815812) (lf 8523341883) (lf 8523341883)) (node (lf 9076843046387410583718) (lf 107762474844186) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 141304224555201)) (node (node (lf 15369314437) (lf 9150341751067296202780) (lf 15369314437) (lf 15369314437)) (node (lf 57729259986953) (lf 882790193923571720) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127639781) (lf 8560280149878373056580) (lf 139104127639781) (lf 139104127639781)) (lf 3424567)) (node (node (lf 11215908654132681343016) (lf 1026922977138868282) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 52232641470535) (lf 122052099309580) (lf 52232641470535) (lf 52232641470535)) (lf 7852564533) (lf 3506547))) (node (node (node (lf 7748434236364146507923) (lf 1116999921246863400) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723839311931) (lf 135799618535444) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843421) (lf 1062971565098647566) (lf 1843421) (lf 1843421)) (lf 9445872513899808129212)) (node (node (lf 51129237020685) (lf 1035944475614822484) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806208975238779568176) (lf 14898937907) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 66527500738633) (lf 1062952873400696880) (lf 66527500738633) (lf 66527500738633)) (lf 3211529)) (node (node (lf 11342766215) (lf 1035913683719208988) (lf 11342766215) (lf 11342766215)) (node (lf 1925315) (lf 999906875724562440) (lf 1925315) (lf 1925315)) (node (lf 140203773255855) (lf 8560280150977884684358) (lf 140203773255855) (lf 140203773255855)) (lf 3227973)) (node (node (lf 12685090997) (lf 1135024762163953750) (lf 12685090997) (lf 12685090997)) (node (lf 6376087579) (lf 13288128524) (lf 6376087579) (lf 6376087579)) (lf 2040055) (lf 3359103)))) (node (node (node (node (lf 1089541) (lf 107212585173016) (lf 1089541) (lf 1089541)) (node (lf 1466519) (lf 103358119960584) (lf 1466519) (lf 1466519)) (node (lf 12839492372788973043740) (lf 1153049056546455564) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 8523849851)) (node (node (lf 7822230220957683957892) (lf 1135014320159031342) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115557187757) (lf 10335182874) (lf 106115557187757) (lf 106115557187757)) (node (lf 15638241507) (lf 8560136008302017871892) (lf 15638241507) (lf 15638241507)) (lf 70927023841393)) (node (node (lf 10671579287) (lf 1144039662764933220) (lf 10671579287) (lf 10671579287)) (node (lf 11953868501719538221060) (lf 1044956066809086003) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1117020815994978472) (lf 1071984262045827120) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3522841)) (node (node (lf 15704998062) (lf 8412616109902717845544) (lf 15704998062) (lf 15704998062)) (node (lf 5839167571) (lf 122052099031052) (lf 5839167571) (lf 5839167571)) (node (lf 1007733) (lf 8707908159957497610334) (lf 1007733) (lf 1007733)) (lf 3277149))) (node (node (node (lf 4764852231) (lf 1116999920441557020) (lf 4764852231) (lf 4764852231)) (node (lf 3825541145) (lf 98416625664012) (lf 3825541145) (lf 3825541145)) (node (lf 53332690001951) (lf 1153006175592333326) (lf 53332690001951) (lf 53332690001951)) (lf 70926889361469)) (node (node (lf 7895918115861830975622) (lf 963877535123947578) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 139100905971869) (lf 1112496872717058108) (lf 139100905971869) (lf 139100905971869)) (node (lf 61029942616135) (lf 8560289130689348747284) (lf 61029942616135) (lf 61029942616135)) (lf 70926621089857)) (node (node (lf 15101075613) (lf 1026904285441196056) (lf 15101075613) (lf 15101075613)) (node (lf 98531217821732469624815622) (lf 127550328242184) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129722712165) (lf 8707908141265799938108) (lf 62129722712165) (lf 62129722712165)) (lf 3211569)) (node (node (lf 16040452263) (lf 7084387488397454164012) (lf 16040452263) (lf 16040452263)) (node (lf 117112149942421) (lf 882790193923571724) (lf 117112149942421) (lf 117112149942421)) (lf 1859763) (lf 3391851))) (node (node (node (lf 9887652997285959254020) (lf 878296496611885096) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11585104750433446281242) (lf 16576282638) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1843297) (lf 1153029265336860686) (lf 1843297) (lf 1843297)) (lf 141304224719069)) (node (node (lf 981871590655615122) (lf 1144021520621748288) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953575611) (lf 1112518863486812228) (lf 12953575611) (lf 12953575611)) (node (lf 62129454243941) (lf 8560181047596826542106) (lf 62129454243941) (lf 62129454243941)) (lf 1157564759124213952)) (node (node (lf 98967590600836) (lf 6862999529118679597084) (lf 98967590600836) (lf 98967590600836)) (node (lf 15638012103) (lf 1062934181702746120) (lf 15638012103) (lf 15638012103)) (node (lf 138554371817644) (lf 8707863109667572662340) (lf 138554371817644) (lf 138554371817644)) (lf 3359035)) (node (node (lf 1466419) (lf 1116998268758130752) (lf 1466419) (lf 1466419)) (node (lf 122609976631495) (lf 12616957964) (lf 122609976631495) (lf 122609976631495)) (lf 16712114389) (lf 3408249))) (node (node (node (lf 29139004497941) (lf 878304193461829676) (lf 29139004497941) (lf 29139004497941)) (node (lf 33539064438813) (lf 891811142442729492) (lf 33539064438813) (lf 33539064438813)) (node (lf 6778806307) (lf 693635709696950292) (lf 6778806307) (lf 6778806307)) (lf 70927023726687)) (node (node (lf 12684861595) (lf 1144030866671910996) (lf 12684861595) (lf 12684861595)) (node (lf 11806492703664705568816) (lf 15570108467) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 66528037642281) (lf 999906875724562480) (lf 66528037642281) (lf 66528037642281)) (lf 3195149)) (node (node (lf 15503515783) (lf 8486258965512056012830) (lf 15503515783) (lf 15503515783)) (node (lf 6375989319) (lf 14764703752) (lf 6375989319) (lf 6375989319)) (node (lf 1144045712696787118) (lf 122060555403356) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3162439)) (node (node (lf 16443220149) (lf 9372063005305799114848) (lf 16443220149) (lf 16443220149)) (node (lf 14832853147) (lf 1062958370958917644) (lf 14832853147) (lf 14832853147)) (lf 2039929) (lf 3506559))))) (node (node (node (node (node (lf 155653) (lf 878294296514854936) (lf 155653) (lf 155653)) (node (lf 417831) (lf 9298276032309361573990) (lf 417831) (lf 417831)) (node (lf 16846119067) (lf 15972810764) (lf 16846119067) (lf 16846119067)) (lf 13872528070710259417144)) (node (node (lf 83418980840616371454885892) (lf 1035935128222482476) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 68723839311925) (lf 16577101844) (lf 68723839311925) (lf 68723839311925)) (node (lf 59930162520133) (lf 8559982885914686996500) (lf 59930162520133) (lf 59930162520133)) (lf 141304358985919)) (node (node (lf 12684861589) (lf 1144031966183538774) (lf 12684861589) (lf 12684861589)) (node (lf 17248559289) (lf 15839158380) (lf 17248559289) (lf 17248559289)) (node (lf 136904835915977) (lf 13288128560) (lf 136904835915977) (lf 136904835915977)) (lf 3162383)) (node (node (lf 10920940896786848227366) (lf 1026907583976079390) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 7449731087) (lf 17180917768) (lf 7449731087) (lf 7449731087)) (node (lf 62129856946225) (lf 127558247841886) (lf 62129856946225) (lf 62129856946225)) (lf 3162443))) (node (node (node (lf 4630618117) (lf 878297595318222876) (lf 4630618117) (lf 4630618117)) (node (lf 2023591) (lf 974856) (lf 2023591) (lf 2023591)) (node (lf 139103053766813) (lf 9932275726) (lf 139103053766813) (lf 139103053766813)) (lf 16980599003)) (node (node (lf 5838675991) (lf 954870335466537012) (lf 5838675991) (lf 5838675991)) (node (lf 139100906021045) (lf 135802839924784) (lf 139100906021045) (lf 139100906021045)) (node (lf 130307766132933) (lf 8707745989688981749780) (lf 130307766132933) (lf 130307766132933)) (lf 70927023808577)) (node (node (lf 1302685) (lf 136352529055856) (lf 1302685) (lf 1302685)) (node (lf 125907571875973) (lf 1062971569863491678) (lf 125907571875973) (lf 125907571875973)) (node (lf 13355992209000642732130) (lf 8560172059089269456956) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3440927)) (node (node (lf 59927477723149) (lf 1026913081534218280) (lf 59927477723149) (lf 59927477723149)) (node (lf 14430134419) (lf 846758097832804364) (lf 14430134419) (lf 14430134419)) (lf 111830139851395718072385586) (lf 3490145))) (node (node (node (lf 9740061028098481635332) (lf 878300893987373086) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12416622745) (lf 135802974158860) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862871) (lf 127550328537102) (lf 140202833862871) (lf 140202833862871)) (lf 114852675792889672658288700)) (node (node (lf 10268893333) (lf 1135014320964337722) (lf 10268893333) (lf 10268893333)) (node (lf 9298010295745849426076) (lf 13153894451) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 131407277777123) (lf 990876586591256602) (lf 131407277777123) (lf 131407277777123)) (lf 141304359002337)) (node (node (lf 1008911880251736216) (lf 8264852999531353325596) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 7896134315035445444742) (lf 693635708220506120) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68727060930605) (lf 8707755023276515573828) (lf 68727060930605) (lf 68727060930605)) (lf 3391797)) (node (node (lf 35737416622121) (lf 1144008871808729132) (lf 35737416622121) (lf 35737416622121)) (node (lf 1098999269653364932) (lf 1062934181702746124) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 8121131109) (lf 3342701))) (node (node (node (lf 1812111379) (lf 900827139132686376) (lf 1812111379) (lf 1812111379)) (node (lf 12819325083) (lf 1466382) (lf 12819325083) (lf 12819325083)) (node (lf 15101321437) (lf 14898937870) (lf 15101321437) (lf 15101321437)) (lf 139104664527069)) (node (node (lf 15944730714125) (lf 109964249923656) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325087) (lf 16577511494) (lf 12819325087) (lf 12819325087)) (node (lf 62129454243881) (lf 129752707727386) (lf 62129454243881) (lf 62129454243881)) (lf 3227907)) (node (node (lf 1368103) (lf 9150485866255372320796) (lf 1368103) (lf 1368103)) (node (lf 647179) (lf 127550328537096) (lf 647179) (lf 647179)) (node (lf 62129856897071) (lf 9445795923012080205892) (lf 62129856897071) (lf 62129856897071)) (lf 3375425)) (node (node (lf 1482931) (lf 9372081002112122585152) (lf 1482931) (lf 1482931)) (node (lf 1108007568553853078) (lf 13153894412) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16443547861) (lf 3539321)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878304192119652376) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1515699) (lf 9372081032898448162936) (lf 1515699) (lf 1515699)) (node (lf 68725987057749) (lf 1071977664975962124) (lf 68725987057749) (lf 68725987057749)) (lf 141303956185273)) (node (node (lf 117108257235077) (lf 878300895061114926) (lf 117108257235077) (lf 117108257235077)) (node (lf 33538661785629) (lf 1062930883168067604) (lf 33538661785629) (lf 33538661785629)) (node (lf 107598678076773038304280644) (lf 990873288056373268) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 9445881521099734106334)) (node (node (lf 990895282651873428) (lf 1117015865977405536) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 581699) (lf 15973376110) (lf 581699) (lf 581699)) (node (lf 136904835899561) (lf 15570108464) (lf 136904835899561) (lf 136904835899561)) (lf 3293455)) (node (node (lf 15637881001) (lf 8486313014205142695976) (lf 15637881001) (lf 15637881001)) (node (lf 14966972615) (lf 1062971565098647560) (lf 14966972615) (lf 14966972615)) (node (lf 70926084186217) (lf 129757942218856) (lf 70926084186217) (lf 70926084186217)) (lf 3490133))) (node (node (node (lf 1613957) (lf 900827138327379996) (lf 1613957) (lf 1613957)) (node (lf 4362543157) (lf 135804450734088) (lf 4362543157) (lf 4362543157)) (node (lf 1135030266232520916) (lf 1153002877057400846) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 17114816699)) (node (node (lf 10268893319) (lf 107214464221236) (lf 10268893319) (lf 10268893319)) (node (lf 106115557138589) (lf 974896) (lf 106115557138589) (lf 106115557138589)) (node (lf 15638241477) (lf 122055723565076) (lf 15638241477) (lf 15638241477)) (lf 70926889590897)) (node (node (lf 1843359) (lf 1144050657881211000) (lf 1843359) (lf 1843359)) (node (lf 8412670170696942895236) (lf 84664140267528) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1941739) (lf 108864268189756) (lf 1941739) (lf 1941739)) (lf 3375401)) (node (node (lf 15906349229) (lf 9298194933431208296488) (lf 15906349229) (lf 15906349229)) (node (lf 46734814781461) (lf 990873288056143884) (lf 46734814781461) (lf 46734814781461)) (lf 2007251) (lf 3391845))) (node (node (node (lf 9740205152083657170948) (lf 963877533244899358) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 16711688377) (lf 135804450734092) (lf 16711688377) (lf 16711688377)) (node (lf 140202699579599) (lf 891816085010481166) (lf 140202699579599) (lf 140202699579599)) (lf 141304224768237)) (node (node (lf 32437673631771) (lf 963877535526600768) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362592287) (lf 1112510067393658948) (lf 4362592287) (lf 4362592287)) (node (lf 131407143297191) (lf 103364428267546) (lf 131407143297191) (lf 131407143297191)) (lf 141304358772929)) (node (node (lf 15369347241) (lf 8412471988117571960860) (lf 15369347241) (lf 15369347241)) (node (lf 1646665) (lf 999880487445102600) (lf 1646665) (lf 1646665)) (node (lf 13429788193594314407980) (lf 129755526299716) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3522869)) (node (node (lf 62125695672361) (lf 1026919678603984948) (lf 62125695672361) (lf 62125695672361)) (node (lf 9003002017000365523092) (lf 108856349163532) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8389566549) (lf 3482023))) (node (node (node (lf 14161191059) (lf 1026927928699289640) (lf 14161191059) (lf 14161191059)) (node (lf 35738222026805) (lf 130853897093134) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843423) (lf 17180917774) (lf 1843423) (lf 1843423)) (lf 9445872513900345131228)) (node (node (lf 51129237069837) (lf 963886881576763476) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325151) (lf 14764703795) (lf 17114325151) (lf 17114325151)) (node (lf 66528037642341) (lf 8707908122574102265882) (lf 66528037642341) (lf 66528037642341)) (lf 3547567)) (node (node (lf 3154436131) (lf 9371954881531346681884) (lf 3154436131) (lf 3154436131)) (node (lf 1794255) (lf 1062952873400696840) (lf 1794255) (lf 1794255)) (node (lf 110621361578709332567638062) (lf 129755660517446) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3547567)) (node (node (lf 11363716799950966136882) (lf 9150620998433449492552) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6241869907) (lf 1062957271447273484) (lf 6241869907) (lf 6241869907)) (lf 1040503) (lf 3391869)))) (node (node (node (node (lf 1597575) (lf 963877532842246168) (lf 1597575) (lf 1597575)) (node (lf 2023609) (lf 135799618306056) (lf 2023609) (lf 2023609)) (node (lf 12839492374438441861204) (lf 1071978764487606284) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 1121531563521933496)) (node (node (lf 7822122132367603810436) (lf 1035935128356700206) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 95509714816837451367415836) (lf 1112496870435356698) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 13134604257418583777348) (lf 7231970434992514236436) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 9408965512754617893054)) (node (node (lf 52228882915343) (lf 125357412712548) (lf 52228882915343) (lf 52228882915343)) (node (lf 1859779) (lf 17181335680) (lf 1859779) (lf 1859779)) (node (lf 1117020816129425576) (lf 1044956066809086000) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3408153)) (node (node (lf 15704899756) (lf 837761897184313384) (lf 15704899756) (lf 15704899756)) (node (lf 1695945) (lf 107756703039500) (lf 1695945) (lf 1695945)) (node (lf 111225898279995991999184944) (lf 140753327095916) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3473751))) (node (node (node (lf 2617319431) (lf 1026927927893983260) (lf 2617319431) (lf 2617319431)) (node (lf 4362543145) (lf 16576004108) (lf 4362543145) (lf 4362543145)) (node (lf 1135030266232471708) (lf 10334978062) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 70926889607277)) (node (node (lf 10671546503) (lf 878307492936286266) (lf 10671546503) (lf 10671546503)) (node (lf 139101174472861) (lf 135805256138800) (lf 139101174472861) (lf 139101174472861)) (node (lf 16443547845) (lf 140747421515796) (lf 16443547845) (lf 16443547845)) (lf 70926889525313)) (node (node (lf 15100780697) (lf 9150341748868272947224) (lf 15100780697) (lf 15100780697)) (node (lf 98531217821735768226848834) (lf 98312) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925347) (lf 129754989428796) (lf 1925347) (lf 1925347)) (lf 3522857)) (node (node (lf 61026184060943) (lf 9298275998224501112872) (lf 61026184060943) (lf 61026184060943)) (node (lf 12544308438262509879316) (lf 1153002877057400844) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2056419) (lf 3359079))) (node (node (node (lf 1206980094170578948) (lf 1116999920575774750) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1531963) (lf 129754385448972) (lf 1531963) (lf 1531963)) (node (lf 9371954918371161129118) (lf 13153894414) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 139105067180221)) (node (node (lf 120409073901723) (lf 107215269527616) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228243487) (lf 1044942873676283972) (lf 4228243487) (lf 4228243487)) (node (lf 9076870068535266164902) (lf 8560172040397571784730) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 141303956119745)) (node (node (lf 15369412781) (lf 6641602571436743295004) (lf 15369412781) (lf 15369412781)) (node (lf 57729259970569) (lf 10334978056) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127590573) (lf 8707854102468317904964) (lf 139104127590573) (lf 139104127590573)) (lf 3473719)) (node (node (lf 11216124826914795126824) (lf 1008911877164236864) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 52232641372183) (lf 127550328537100) (lf 52232641372183) (lf 52232641372183)) (lf 7852433461) (lf 3539315))) (node (node (node (lf 1220629) (lf 1135014319756378152) (lf 1220629) (lf 1220629)) (node (lf 33539064504365) (lf 846758097833058324) (lf 33539064504365) (lf 33539064504365)) (node (lf 17248821469) (lf 1062977062656868366) (lf 17248821469) (lf 17248821469)) (lf 9335178535360133824700)) (node (node (lf 51131384569877) (lf 116561319690324) (lf 51131384569877) (lf 51131384569877)) (node (lf 96718788228421268288241712) (lf 14899634270) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 66527500738601) (lf 891820483057057840) (lf 66527500738601) (lf 66527500738601)) (lf 3227913)) (node (node (lf 15503532199) (lf 9150620974244193681436) (lf 15503532199) (lf 15503532199)) (node (lf 1925339) (lf 1044942872669356040) (lf 1925339) (lf 1925339)) (node (lf 1144045712696983758) (lf 9445723866517553774662) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3260741)) (node (node (lf 103916265447573) (lf 1117015860944175200) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967087323) (lf 990900775847247884) (lf 14967087323) (lf 14967087323)) (lf 2089207) (lf 3383707)))) (node (node (node (node (lf 872488965) (lf 1116999920173121560) (lf 872488965) (lf 872488965)) (node (lf 1564839) (lf 135802839924744) (lf 1564839) (lf 1564839)) (node (lf 12839492374438441811996) (lf 693635708220506126) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 8389615675)) (node (node (lf 7822230220957885309060) (lf 1144021519413788718) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106115557187741) (lf 12013748250) (lf 106115557187741) (lf 106115557187741)) (node (lf 130307497681093) (lf 7305793440084505690132) (lf 130307497681093) (lf 130307497681093)) (lf 70927023841377)) (node (node (lf 12819095707) (lf 126456924340326) (lf 12819095707) (lf 12819095707)) (node (lf 11953940559313576148996) (lf 1044956071842349148) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925227) (lf 1071986461069115440) (lf 1925227) (lf 1925227)) (lf 3162395)) (node (node (lf 1417261) (lf 8486403086197690269736) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 127550328258572) (lf 14430150867) (lf 14430150867)) (node (lf 958563) (lf 8781713156148537688168) (lf 958563) (lf 958563)) (lf 3342685))) (node (node (node (lf 13355901063) (lf 1135014318951071772) (lf 13355901063) (lf 13355901063)) (node (lf 8120639529) (lf 135800021008396) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701855) (lf 107756703318030) (lf 69825498701855) (lf 69825498701855)) (lf 68727329366077)) (node (node (lf 1253401) (lf 1008913531397734458) (lf 1253401) (lf 1253401)) (node (lf 139100905906333) (lf 12616958003) (lf 139100905906333) (lf 139100905906333)) (node (lf 61029808365639) (lf 8707908119275567382548) (lf 61029808365639) (lf 61029808365639)) (lf 70926620958785)) (node (node (lf 1581209) (lf 9150620972045170425880) (lf 1581209) (lf 1581209)) (node (lf 98531217821735768159698950) (lf 107756703039496) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68726792478821) (lf 108864805060676) (lf 68726792478821) (lf 68726792478821)) (lf 3244337)) (node (node (lf 16040583343) (lf 1008900882047959084) (lf 16040583343) (lf 16040583343)) (node (lf 134705007206597) (lf 891797393312530444) (lf 134705007206597) (lf 134705007206597)) (lf 1728691) (lf 3178861))) (node (node (node (lf 9961448981879698046982) (lf 878297596123529256) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 105016045559963) (lf 135802302988302) (lf 105016045559963) (lf 105016045559963)) (node (lf 70925010329693) (lf 13288128526) (lf 70925010329693) (lf 70925010329693)) (lf 141304224719037)) (node (node (lf 981886983952629915) (lf 954873085252239432) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953575599) (lf 1112519962998456388) (lf 12953575599) (lf 12953575599)) (node (lf 66527500755045) (lf 8707755000186771390490) (lf 66527500755045) (lf 66527500755045)) (lf 1157564758855778496)) (node (node (lf 125356406571176) (lf 7084360458003596869660) (lf 125356406571176) (lf 125356406571176)) (node (lf 15638012101) (lf 107756703318024) (lf 15638012101) (lf 15638012101)) (node (lf 1135037413930598572) (lf 8707908145663846449220) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3391803)) (node (node (lf 434227) (lf 1135012667536048192) (lf 434227) (lf 434227)) (node (lf 122609976533143) (lf 990895278289027084) (lf 122609976533143) (lf 122609976533143)) (lf 16712114357) (lf 3424633))) (node (node (node (lf 46731190542357) (lf 878307491996762156) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723570860077) (lf 1112497969544347668) (lf 68723570860077) (lf 68723570860077)) (node (lf 7181492323) (lf 6936669407425293664276) (lf 7181492323) (lf 7181492323)) (lf 115457138711704186634747966)) (node (node (lf 14832345243) (lf 1008923977362178134) (lf 14832345243) (lf 14832345243)) (node (lf 11806492703664571351088) (lf 15570722920) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 62129453998121) (lf 1044942872669356080) (lf 62129453998121) (lf 62129453998121)) (lf 3244301)) (node (node (lf 1384489) (lf 756691606333358110) (lf 1384489) (lf 1384489)) (node (lf 7449731143) (lf 14898937864) (lf 7449731143) (lf 7449731143)) (node (lf 1144045712428351662) (lf 127558113624156) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3211591)) (node (node (lf 16443154581) (lf 1117018059967430756) (lf 16443154581) (lf 16443154581)) (node (lf 14967070931) (lf 14764703756) (lf 14967070931) (lf 14967070931)) (lf 13872528070710259515496) (lf 3178881))))) (node (node (node (node (node (lf 155655) (lf 878296495538143256) (lf 155655) (lf 155655)) (node (lf 516135) (lf 1135043453861691504) (lf 516135) (lf 516135)) (node (lf 9224371956933029675162) (lf 17180917772) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141303956283625)) (node (node (lf 117108257235091) (lf 107213927350316) (lf 117108257235091) (lf 117108257235091)) (node (lf 35738221912093) (lf 1044933529773604884) (lf 35738221912093) (lf 35738221912093)) (node (lf 64328745951333) (lf 9445426601454356086804) (lf 64328745951333) (lf 64328745951333)) (lf 141304358887647)) (node (node (lf 14832345237) (lf 1026943873429831776) (lf 14832345237) (lf 14832345237)) (node (lf 1153027620231151800) (lf 15838666860) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 136904835915945) (lf 1044943972181000240) (lf 136904835915945) (lf 136904835915945)) (lf 3211535)) (node (node (lf 10920940896786378440712) (lf 1134993975838375966) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1695943) (lf 1044956066809085960) (lf 1695943) (lf 1695943)) (node (lf 70926084202601) (lf 129757271130206) (lf 70926084202601) (lf 70926084202601)) (lf 3195211))) (node (node (node (lf 4630683653) (lf 878300893853155356) (lf 4630683653) (lf 4630683653)) (node (lf 2023575) (lf 2023432) (lf 2023575) (lf 2023575)) (node (lf 139103322218709) (lf 1044916484389896206) (lf 139103322218709) (lf 139103322218709)) (lf 16980598971)) (node (node (lf 5838725143) (lf 1008913530995081268) (lf 5838725143) (lf 5838725143)) (node (lf 103916399599773) (lf 108856349188144) (lf 103916399599773) (lf 103916399599773)) (node (lf 15906709733) (lf 108861583835156) (lf 15906709733) (lf 15906709733)) (lf 70927023743073)) (node (node (lf 1302681) (lf 138551552344176) (lf 1302681) (lf 1302681)) (node (lf 1026937276696404162) (lf 1112519965414375528) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040960235) (lf 8707746011679214305340) (lf 16040960235) (lf 16040960235)) (lf 3490079)) (node (node (lf 1548461) (lf 9150611973642008690728) (lf 1548461) (lf 1548461)) (node (lf 8043744303020015894674) (lf 882786895388639244) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2023669) (lf 3514795))) (node (node (node (lf 9740205143286557491204) (lf 878304192522305566) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16711622837) (lf 417804) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862815) (lf 129749620228110) (lf 140202833862815) (lf 140202833862815)) (lf 114852675792889672121417788)) (node (node (lf 12416393365) (lf 1144021520219095098) (lf 12416393365) (lf 12416393365)) (node (lf 9298023808193998979228) (lf 13154803780) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 131407277777095) (lf 1044919782925008922) (lf 131407277777095) (lf 131407277777095)) (lf 141304359002305)) (node (node (lf 1306097771362959395) (lf 711654510547943452) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 8486430125394151096454) (lf 882786895388639240) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68726792429613) (lf 120959433146436) (lf 68726792429613) (lf 68726792429613)) (lf 3424565)) (node (node (lf 62125695688745) (lf 9372062976718496792620) (lf 62125695688745) (lf 62125695688745)) (node (lf 990909030104334484) (lf 1153006175592333324) (lf 990909030104334484) (lf 990909030104334484)) (lf 8121131093) (lf 3285391))) (node (node (node (lf 1812127763) (lf 954870334661230632) (lf 1812127763) (lf 1812127763)) (node (lf 16845856923) (lf 974862) (lf 16845856923) (lf 16845856923)) (node (lf 141302345490653) (lf 15570108430) (lf 141302345490653) (lf 141302345490653)) (lf 139104664527037)) (node (node (lf 33537051025429) (lf 1117002671837872200) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325179) (lf 999907980940656710) (lf 17114325179) (lf 17114325179)) (node (lf 66527500755017) (lf 130852219371546) (lf 66527500755017) (lf 66527500755017)) (lf 3252619)) (node (node (lf 2751782947) (lf 954848890426392604) (lf 2751782947) (lf 2751782947)) (node (lf 876635) (lf 12616957960) (lf 876635) (lf 876635)) (node (lf 69826572574767) (lf 120959567364166) (lf 69826572574767) (lf 69826572574767)) (lf 3408193)) (node (node (lf 1532083) (lf 1026930673720262728) (lf 1532083) (lf 1532083)) (node (lf 9076798001593970114710) (lf 990899676335603724) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16443547829) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 878307490654584856) (lf 1106053) (lf 1106053)) (node (lf 1564857) (lf 16576307208) (lf 1564857) (lf 1564857)) (node (lf 53332555767837) (lf 1153042459476590604) (lf 53332555767837) (lf 53332555767837)) (lf 1153058410315284712)) (node (node (lf 117110136316053) (lf 878304193596047406) (lf 117110136316053) (lf 117110136316053)) (node (lf 68723570810925) (lf 1112519959777230868) (lf 68723570810925) (lf 68723570810925)) (node (lf 13134604257418583777378) (lf 999880487445331988) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 9445881521099734106302)) (node (node (lf 1302559) (lf 1135030264486920288) (lf 1302559) (lf 1302559)) (node (lf 1614019) (lf 15972884590) (lf 1614019) (lf 1614019)) (node (lf 128108474212521) (lf 15838576688) (lf 128108474212521) (lf 128108474212521)) (lf 3326223)) (node (node (lf 127555698237606) (lf 810740299420041256) (lf 127555698237606) (lf 127555698237606)) (node (lf 16040714439) (lf 1153049056546455560) (lf 16040714439) (lf 16040714439)) (node (lf 62129722695729) (lf 130857453863016) (lf 62129722695729) (lf 62129722695729)) (lf 3539285))) (node (node (node (lf 1105927) (lf 954870333855924252) (lf 1105927) (lf 1105927)) (node (lf 3825639465) (lf 122052099334152) (lf 3825639465) (lf 3825639465)) (node (lf 1008927827197329564) (lf 84665616777230) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 16846119099)) (node (node (lf 14429659287) (lf 1116999922052169780) (lf 14429659287) (lf 14429659287)) (node (lf 139101174472885) (lf 2023472) (lf 139101174472885) (lf 139101174472885)) (node (lf 134706081079493) (lf 127553281785876) (lf 134706081079493) (lf 134706081079493)) (lf 70926889590881)) (node (node (lf 15101075615) (lf 1144052856904466556) (lf 15101075615) (lf 15101075615)) (node (lf 1026937276495052932) (lf 3221323784) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040943843) (lf 120958896275516) (lf 16040943843) (lf 16040943843)) (lf 3408169)) (node (node (lf 1433647) (lf 1116985074618597416) (lf 1433647) (lf 1433647)) (node (lf 51132995510293) (lf 999880487445102604) (lf 51132995510293) (lf 51132995510293)) (lf 2007219) (lf 3424613))) (node (node (node (lf 106507) (lf 1008913529518686238) (lf 106507) (lf 106507)) (node (lf 12416524441) (lf 122057803939852) (lf 12416524441) (lf 12416524441)) (node (lf 9371954918371161194702) (lf 12616957966) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304224768221)) (node (node (lf 85232590831888008332066826) (lf 1008913531800387648) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8523358271) (lf 1112511166905303108) (lf 8523358271) (lf 8523358271)) (node (lf 9076870068535266394310) (lf 8117414153830718210074) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 141304224751841)) (node (node (lf 12148088965) (lf 8486258964412544385052) (lf 12148088965) (lf 12148088965)) (node (lf 57729259987013) (lf 1044916484389896200) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429788191944845590572) (lf 130855037943876) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3359031)) (node (node (lf 62126769446957) (lf 9150620987438333214772) (lf 62126769446957) (lf 62126769446957)) (node (lf 1098999269653250196) (lf 393228) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 8389566517) (lf 3359091))) (node (node (node (lf 10403111059) (lf 1035935127954047016) (lf 10403111059) (lf 10403111059)) (node (lf 35738222026797) (lf 140749501890574) (lf 35738222026797) (lf 35738222026797)) (node (lf 17248821471) (lf 1044956066809085966) (lf 17248821471) (lf 17248821471)) (lf 9445872513900345131196)) (node (node (lf 51131384569883) (lf 1008922877850550356) (lf 51131384569883) (lf 51131384569883)) (node (lf 1581121) (lf 14765416540) (lf 1581121) (lf 1581121)) (node (lf 62129454227529) (lf 9445777885523826507802) (lf 62129454227529) (lf 62129454227529)) (lf 3383707)) (node (node (lf 6912598055) (lf 1026906484464451612) (lf 6912598055) (lf 6912598055)) (node (lf 1925327) (lf 13153894408) (lf 1925327) (lf 1925327)) (node (lf 140203773485231) (lf 130855172161606) (lf 140203773485231) (lf 140203773485231)) (lf 3178821)) (node (node (lf 93091568025198314593337364) (lf 1117002666804641864) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8255152219) (lf 1071964470836232204) (lf 8255152219) (lf 8255152219)) (lf 974951) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 1008913529116033048) (lf 1597587) (lf 1597587)) (node (lf 1564851) (lf 84665818103816) (lf 1564851) (lf 1564851)) (node (lf 12839366271999406669852) (lf 1153043558988234764) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 1153058410315186360)) (node (node (lf 7822230220957885309074) (lf 107214061568046) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 95509714830349899516968988) (lf 891797393312735258) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 130307766132963) (lf 103364025614356) (lf 130307766132963) (lf 130307766132963)) (lf 2105473)) (node (node (lf 52231030431771) (lf 1117018065000661092) (lf 52231030431771) (lf 52231030431771)) (node (lf 1613893) (lf 17180917879) (lf 1613893) (lf 1613893)) (node (lf 1049465172316979368) (lf 1044957166320730160) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3424537)) (node (node (lf 128655344124076) (lf 9150422822457658785832) (lf 128655344124076) (lf 128655344124076)) (node (lf 1843401) (lf 108856348885004) (lf 1843401) (lf 1843401)) (node (lf 13577380161132323209264) (lf 140753461313646) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3490135))) (node (node (node (lf 4764803079) (lf 1035935127148740636) (lf 4764803079) (lf 4764803079)) (node (lf 4362543129) (lf 98416222961676) (lf 4362543129) (lf 4362543129)) (node (lf 1826911) (lf 1044919782924828686) (lf 1826911) (lf 1826911)) (lf 70926889492573)) (node (node (lf 14429708439) (lf 900827140340645946) (lf 14429708439) (lf 14429708439)) (node (lf 103915996946589) (lf 135805658841136) (lf 103915996946589) (lf 103915996946589)) (node (lf 9003074085041039229124) (lf 8560280123490093989908) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 70926889394241)) (node (node (lf 1581213) (lf 7084360455804573614104) (lf 1581213) (lf 1581213)) (node (lf 98530627489893313900199942) (lf 120952453169160) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056427) (lf 130854501072956) (lf 2056427) (lf 2056427)) (lf 3359023)) (node (node (lf 61026049777679) (lf 6862999537914772619308) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510330785989) (lf 84665616777228) (lf 121510330785989) (lf 121510330785989)) (lf 2056403) (lf 3408231))) (node (node (node (lf 1206988890263601156) (lf 1135014319085289502) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11585104751533025091634) (lf 140749501890572) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9371954918370892693662) (lf 1044942872669356046) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 139105067049149)) (node (node (lf 120409073868947) (lf 1116999922857476160) (lf 120409073868947) (lf 120409073868947)) (node (lf 8523341871) (lf 1112516664463523908) (lf 8523341871) (lf 8523341871)) (node (lf 9076870067985174806694) (lf 8707745992987516633114) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1157564759124410592)) (node (node (lf 15369347205) (lf 6862963500321660567580) (lf 15369347205) (lf 15369347205)) (node (lf 13490512069) (lf 990876586591076360) (lf 13490512069) (lf 13490512069)) (node (lf 138554371817700) (lf 9445723865418042146884) (lf 138554371817700) (lf 138554371817700)) (lf 3506487)) (node (node (lf 11216124835161333678124) (lf 9150593972437638709312) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12618104422856248672278) (lf 129749620228108) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16980582645) (lf 3252619))) (node (node (node (lf 46730922074131) (lf 1144021519011135528) (lf 46730922074131) (lf 46730922074131)) (node (lf 33539064504349) (lf 882803943187972116) (lf 33539064504349) (lf 33539064504349)) (node (lf 2105569) (lf 1071986461069115406) (lf 2105569) (lf 2105569)) (lf 9445872510601273245884)) (node (node (lf 51131384569869) (lf 1117009268907638868) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806492703664705601592) (lf 14899142750) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 57731139051561) (lf 13153894448) (lf 57731139051561) (lf 57731139051561)) (lf 3326217)) (node (node (lf 11745419399) (lf 1116978477548830748) (lf 11745419399) (lf 11745419399)) (node (lf 128657491869890) (lf 13288128520) (lf 128657491869890) (lf 128657491869890)) (node (lf 1144045712696983726) (lf 8560289158177139441734) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3293509)) (node (node (lf 12416622741) (lf 1135030259722092640) (lf 12416622741) (lf 12416622741)) (node (lf 14832853203) (lf 999907975236206604) (lf 14832853203) (lf 14832853203)) (lf 2023655) (lf 3441023)))) (node (node (node (node (lf 1409359877) (lf 1135014318682636312) (lf 1409359877) (lf 1409359877)) (node (lf 1564823) (lf 108856349188104) (lf 1564823) (lf 1564823)) (node (lf 123709890978005) (lf 81367081844750) (lf 123709890978005) (lf 123709890978005)) (lf 8523833403)) (node (node (lf 1237015) (lf 878304193998700596) (lf 1237015) (lf 1237015)) (node (lf 139101174472891) (lf 10335739930) (lf 139101174472891) (lf 139101174472891)) (node (lf 15906676963) (lf 107762072190996) (lf 15906676963) (lf 15906676963)) (lf 70927023841345)) (node (node (lf 14966579355) (lf 1117019164512288870) (lf 14966579355) (lf 14966579355)) (node (lf 11953940565910645915652) (lf 1044956067815817308) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449976939) (lf 7305793462074738245692) (lf 7449976939) (lf 7449976939)) (lf 3195163)) (node (node (lf 33538393350157) (lf 900812291967615016) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698586323) (lf 129749619949580) (lf 14698586323) (lf 14698586323)) (lf 1007715) (lf 3318163))) (node (node (node (lf 13356032135) (lf 1144021518205829148) (lf 13356032135) (lf 13356032135)) (node (lf 8120639513) (lf 16576282636) (lf 8120639513) (lf 8120639513)) (node (lf 69825364451415) (lf 393230) (lf 69825364451415) (lf 69825364451415)) (lf 68726792364093)) (node (node (lf 13745439023113) (lf 1035935129162006586) (lf 13745439023113) (lf 13745439023113)) (node (lf 7084401006900703232156) (lf 12617932860) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 61029808136231) (lf 9445777882225291624468) (lf 61029808136231) (lf 61029808136231)) (lf 70926084087873)) (node (node (lf 1843353) (lf 6641539521041959993372) (lf 1843353) (lf 1843353)) (node (lf 127008023060679) (lf 114696) (lf 127008023060679) (lf 127008023060679)) (node (lf 59930565189677) (lf 8117459212916736180292) (lf 59930565189677) (lf 59930565189677)) (lf 3309873)) (node (node (lf 130854635823270) (lf 9150593961442522431532) (lf 130854635823270) (lf 130854635823270)) (node (lf 121510330671253) (lf 10334978060) (lf 121510330671253) (lf 121510330671253)) (lf 9224480056518695862450) (lf 3195245))) (node (node (node (lf 9961593097067773902854) (lf 878300894658461736) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12685107355) (lf 108863664209934) (lf 12685107355) (lf 12685107355)) (node (lf 1585337444088922204) (lf 1044943972181000206) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 141304224653533)) (node (node (lf 981886983818403986) (lf 1008916280780783688) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953575583) (lf 13288128563) (lf 12953575583) (lf 12953575583)) (node (lf 57731273498665) (lf 120956614574106) (lf 57731273498665) (lf 57731273498665)) (lf 1157563659344150720)) (node (node (lf 125355869667460) (lf 7379508363183486566428) (lf 125355869667460) (lf 125355869667460)) (node (lf 127556839325892) (lf 108856349163528) (lf 127556839325892) (lf 127556839325892)) (node (lf 138554371768492) (lf 8781695121958818873412) (lf 138554371768492) (lf 138554371768492)) (lf 3506491)) (node (node (lf 483379) (lf 1144019866925006912) (lf 483379) (lf 483379)) (node (lf 1108007568553951430) (lf 1044938474622779404) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16980549861) (lf 3449251))) (node (node (node (lf 46732801155093) (lf 900827139401121836) (lf 46732801155093) (lf 46732801155093)) (node (lf 68723570860061) (lf 9932529684) (lf 68723570860061) (lf 68723570860061)) (node (lf 15504023779) (lf 7231817312605183361044) (lf 15504023779) (lf 15504023779)) (lf 115457138711704186634616894)) (node (node (lf 103914386186389) (lf 1026938375871692886) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953575613) (lf 15570231400) (lf 12953575613) (lf 12953575613)) (node (lf 66527500509225) (lf 1062957271447273520) (lf 66527500509225) (lf 66527500509225)) (lf 3260685)) (node (node (lf 26940786663433) (lf 9150341752166807830558) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302181903) (lf 15570108424) (lf 5302181903) (lf 5302181903)) (node (lf 9372022478413690945710) (lf 129757136912476) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3227975)) (node (node (lf 9002857885867424759956) (lf 1135032458745348196) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16846151899) (lf 14898937868) (lf 16846151899) (lf 16846151899)) (lf 113643749955258445950943288) (lf 116561319460875))))) (node (node (node (node (node (lf 548871) (lf 878297595049787416) (lf 548871) (lf 548871)) (node (lf 319511) (lf 1144050653250650224) (lf 319511) (lf 319511)) (node (lf 1810525) (lf 999920069864292364) (lf 1810525) (lf 1810525)) (lf 141303956283577)) (node (node (lf 117110136283283) (lf 1116999921515298860) (lf 117110136283283) (lf 117110136283283)) (node (lf 68723839311917) (lf 1044916485397217300) (lf 68723839311917) (lf 68723839311917)) (node (lf 59930430971973) (lf 882786895388868628) (lf 59930430971973) (lf 59930430971973)) (lf 141304358887615)) (node (node (lf 14832607389) (lf 1035951072684589152) (lf 14832607389) (lf 14832607389)) (node (lf 1597507) (lf 16577822828) (lf 1597507) (lf 1597507)) (node (lf 128108608430249) (lf 14764703792) (lf 128108608430249) (lf 128108608430249)) (lf 3244303)) (node (node (lf 89464347826477860678582280) (lf 774711502401011752) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1827023) (lf 1062970465587003400) (lf 1827023) (lf 1827023)) (node (lf 62129856913457) (lf 130856782774366) (lf 62129856913457) (lf 62129856913457)) (lf 3244363))) (node (node (node (lf 1220741) (lf 878304192388087836) (lf 1220741) (lf 1220741)) (node (lf 9076653869361316282518) (lf 120952453488648) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123709890928797) (lf 1062930883167813646) (lf 123709890928797) (lf 123709890928797)) (lf 17114816747)) (node (node (lf 10268893331) (lf 1026927929504596020) (lf 10268893331) (lf 10268893331)) (node (lf 139100906021021) (lf 417840) (lf 139100906021021) (lf 139100906021021)) (node (lf 134705812644037) (lf 8560181044298291658772) (lf 134705812644037) (lf 134705812644037)) (lf 70927023743041)) (node (node (lf 15100797081) (lf 139651063988336) (lf 15100797081) (lf 15100797081)) (node (lf 954873085387358340) (lf 939622408) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906726115) (lf 8781532987974186729532) (lf 15906726115) (lf 15906726115)) (lf 3359011)) (node (node (lf 1941677) (lf 1035920280788975656) (lf 1941677) (lf 1941677)) (node (lf 1744981) (lf 891794094777597964) (lf 1744981) (lf 1744981)) (lf 2056437) (lf 3539297))) (node (node (node (lf 9740205152082650513412) (lf 878307491057238046) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12953526441) (lf 1466380) (lf 12953526441) (lf 12953526441)) (node (lf 140202699612375) (lf 130849266073614) (lf 140202699612375) (lf 140202699612375)) (lf 114852565098911132447113276)) (node (node (lf 101165338640532) (lf 900827140743299136) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362592315) (lf 13154312260) (lf 4362592315) (lf 4362592315)) (node (lf 131407277777063) (lf 1062934181702926362) (lf 131407277777063) (lf 131407277777063)) (lf 141304358969569)) (node (node (lf 12148121769) (lf 9297870667660967264284) (lf 12148121769) (lf 12148121769)) (node (lf 8486466154191170060422) (lf 9932275720) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429788193594314408036) (lf 122058944790596) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3473717)) (node (node (lf 62126769446959) (lf 7084387492795500675124) (lf 62126769446959) (lf 62126769446959)) (node (lf 1098999269653364884) (lf 103358119936012) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8121131061) (lf 3309935))) (node (node (node (lf 10134659219) (lf 963877533915988008) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150620029082) (lf 2023438) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101321437) (lf 15838576654) (lf 15101321437) (lf 15101321437)) (lf 139104664395965)) (node (node (lf 51129237069845) (lf 1135017070347386952) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819226783) (lf 1044943972181000243) (lf 12819226783) (lf 12819226783)) (node (lf 66527500754985) (lf 140747824168986) (lf 66527500754985) (lf 66527500754985)) (lf 3326211)) (node (node (lf 3154452519) (lf 8265105201110486532124) (lf 3154452519) (lf 3154452519)) (node (lf 12175328519692063621130) (lf 990895278289027080) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 69826438291503) (lf 122059079008326) (lf 69826438291503) (lf 69826438291503)) (lf 3440961)) (node (node (lf 1466515) (lf 9150611991234194735176) (lf 1466515) (lf 1466515)) (node (lf 1794139) (lf 999906875724562444) (lf 1794139) (lf 1794139)) (lf 16443416757) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 900827138058944536) (lf 1204357) (lf 1204357)) (node (lf 1515687) (lf 2023475) (lf 1515687) (lf 1515687)) (node (lf 68725987057693) (lf 1044957166320730124) (lf 68725987057693) (lf 68725987057693)) (lf 9445854497302812360888)) (node (node (lf 117110136348821) (lf 878307492130979886) (lf 117110136348821) (lf 117110136348821)) (node (lf 68723570810909) (lf 84665818284058) (lf 68723570810909) (lf 68723570810909)) (node (lf 13134568226422340206660) (lf 1044916484390125588) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 9445881521099733975230)) (node (node (lf 17044242358287) (lf 1144037463741677664) (lf 17044242358287) (lf 17044242358287)) (node (lf 1630403) (lf 16577839214) (lf 1630403) (lf 1630403)) (node (lf 136904835670185) (lf 15972810800) (lf 136904835670185) (lf 136904835670185)) (lf 3227925)) (node (node (lf 12550791341) (lf 9150395800859894513704) (lf 12550791341) (lf 12550791341)) (node (lf 16040845519) (lf 81365202747404) (lf 16040845519) (lf 16040845519)) (node (lf 70926084186161) (lf 140753058660456) (lf 70926084186161) (lf 70926084186161)) (lf 3359063))) (node (node (node (lf 1006706695) (lf 963877533110681628) (lf 1006706695) (lf 1006706695)) (node (lf 3825639449) (lf 122053777408008) (lf 3825639449) (lf 3825639449)) (node (lf 1135030266232520860) (lf 846761396367736846) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 9372081034554964132026)) (node (node (lf 10671546515) (lf 1135014320561684532) (lf 10671546515) (lf 10671546515)) (node (lf 106115557073053) (lf 120952453488688) (lf 106115557073053) (lf 106115557073053)) (node (lf 16443613413) (lf 129752305074196) (lf 16443613413) (lf 16443613413)) (lf 70926889590849)) (node (node (lf 1286297) (lf 7084252369413516525592) (lf 1286297) (lf 1286297)) (node (lf 1630279) (lf 107756703023112) (lf 1630279) (lf 1630279)) (node (lf 16846282987) (lf 122058407919676) (lf 16846282987) (lf 16846282987)) (lf 3424553)) (node (node (lf 26941189316623) (lf 1134999473396514856) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327135043605) (lf 1044916484389896204) (lf 64327135043605) (lf 64327135043605)) (lf 2056439) (lf 3457381))) (node (node (node (lf 122891) (lf 1026927928028200990) (lf 122891) (lf 122891)) (node (lf 16711622825) (lf 127555362160652) (lf 16711622825) (lf 16711622825)) (node (lf 8265145767599913156766) (lf 1071960072789655566) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304224768189)) (node (node (lf 85232590957989897477251082) (lf 1026927930309902400) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4228341791) (lf 1044942872669356083) (lf 4228341791) (lf 4228341791)) (node (lf 9076870068535266394278) (lf 8560136011600552755226) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 141304224751809)) (node (node (lf 15369412777) (lf 756690506821730332) (lf 15369412777) (lf 15369412777)) (node (lf 40136939708425) (lf 1062930883167813640) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429788193594314358828) (lf 140750642741316) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3408183)) (node (node (lf 62126769446953) (lf 1135006070466281524) (lf 62126769446953) (lf 62126769446953)) (node (lf 1761367) (lf 120952453464076) (lf 1761367) (lf 1761367)) (lf 7852564565) (lf 3391859))) (node (node (node (lf 14161240211) (lf 107213658914856) (lf 14161240211) (lf 14161240211)) (node (lf 35738222026781) (lf 140754065293326) (lf 35738222026781) (lf 35738222026781)) (node (lf 17248821469) (lf 1153042459476590606) (lf 17248821469) (lf 17248821469)) (lf 9445872513900345000124)) (node (node (lf 33537050976269) (lf 1026937276360065108) (lf 33537050976269) (lf 33537050976269)) (node (lf 70922862567473) (lf 16577691740) (lf 70922862567473) (lf 70922862567473)) (node (lf 62129454227497) (lf 12616958000) (lf 62129454227497) (lf 62129454227497)) (lf 3178761)) (node (node (lf 11745435815) (lf 9150611967044938924060) (lf 11745435815) (lf 11745435815)) (node (lf 1794243) (lf 990899676335603720) (lf 1794243) (lf 1794243)) (node (lf 140203773452463) (lf 140750776959046) (lf 140203773452463) (lf 140203773452463)) (lf 3195205)) (node (node (lf 11363716797751741530132) (lf 1026937270790029396) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 6241869851) (lf 1153029265336860684) (lf 6241869851) (lf 6241869851)) (lf 974935) (lf 3539325)))) (node (node (node (node (lf 106662426886276) (lf 1026927927625547800) (lf 106662426886276) (lf 106662426886276)) (node (lf 1466535) (lf 3422945288) (lf 1466535) (lf 1466535)) (node (lf 12839492374438441861148) (lf 1071984262045827084) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 2056315)) (node (node (lf 7822230218758660702340) (lf 1116999921649516590) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115557187765) (lf 891811142845382682) (lf 106115557187765) (lf 106115557187765)) (node (lf 128108474425541) (lf 8117414150532183326740) (lf 128108474425541) (lf 128108474425541)) (lf 70927023841401)) (node (node (lf 10551960982613777399830) (lf 1135032463510175844) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 55531042054213) (lf 17181892736) (lf 55531042054213) (lf 55531042054213)) (node (lf 1117020816129196200) (lf 1062971565098647600) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3490073)) (node (node (lf 15704998060) (lf 864783494948585512) (lf 15704998060) (lf 15704998060)) (node (lf 15034073288) (lf 114700) (lf 15034073288) (lf 15034073288)) (node (lf 13577380161132188991536) (lf 8560289170271767347292) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3178845))) (node (node (node (lf 1543626759) (lf 107212853608476) (lf 1543626759) (lf 1543626759)) (node (lf 8120705081) (lf 135799618306060) (lf 8120705081) (lf 8120705081)) (node (lf 69825498701911) (lf 1062934181702746126) (lf 69825498701911) (lf 69825498701911)) (lf 70926889492541)) (node (node (lf 14429642887) (lf 954870335869190202) (lf 14429642887) (lf 14429642887)) (node (lf 139100905971885) (lf 882808893070671932) (lf 139100905971885) (lf 139100905971885)) (node (lf 1892455) (lf 9445723839029763080212) (lf 1892455) (lf 1892455)) (lf 70926621089889)) (node (node (lf 1843357) (lf 7822284261949826400280) (lf 1843357) (lf 1843357)) (node (lf 98531217785703672605851654) (lf 122052099014664) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941613) (lf 140750105870396) (lf 1941613) (lf 1941613)) (lf 3178801)) (node (node (lf 11142328850567662002214) (lf 7084360466799689891884) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 121510330785941) (lf 846761396367736844) (lf 121510330785941) (lf 121510330785941)) (lf 1859795) (lf 3457383))) (node (node (node (lf 1206988891270258698) (lf 1144021518340046878) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 94905178124558541550665754) (lf 140754065293324) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9371950412022486253726) (lf 1062957271447273486) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304224719085)) (node (node (lf 837756402579759250) (lf 1135014321366990912) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8523341855) (lf 1062957276212330564) (lf 8523341855) (lf 8523341855)) (node (lf 1908841) (lf 108861986488346) (lf 1908841) (lf 1908841)) (lf 1157564759124410560)) (node (node (lf 15369412741) (lf 7084324429206577840156) (lf 15369412741) (lf 15369412741)) (node (lf 128106595147973) (lf 1044919782924828680) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307833233580) (lf 8560289157077627813956) (lf 130307833233580) (lf 130307833233580)) (lf 3522871)) (node (node (lf 11216124835161333661736) (lf 9371954901322555981888) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 12618104419007622332438) (lf 882808885621522444) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16712114405) (lf 3375481))) (node (node (node (lf 46732801122323) (lf 878300894926897196) (lf 46732801122323) (lf 46732801122323)) (node (lf 68723570860085) (lf 1112496870032703508) (lf 68723570860085) (lf 68723570860085)) (node (lf 6913040483) (lf 1153052355081388046) (lf 6913040483) (lf 6913040483)) (lf 2089087)) (node (node (lf 10537361557) (lf 1135023667417153620) (lf 10537361557) (lf 10537361557)) (node (lf 11806492703664705601584) (lf 16577708126) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 66528037642313) (lf 990899676335603760) (lf 66528037642313) (lf 66528037642313)) (lf 3178765)) (node (node (lf 15503581351) (lf 9298275991627431346204) (lf 15503581351) (lf 15503581351)) (node (lf 1695823) (lf 999907975236206600) (lf 1695823) (lf 1695823)) (node (lf 1076488969238724782) (lf 8707863110767084290118) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3342661)) (node (node (lf 12685058197) (lf 1144037459111051360) (lf 12685058197) (lf 12685058197)) (node (lf 16846135515) (lf 1044943972181000204) (lf 16846135515) (lf 16846135515)) (lf 2023639) (lf 3473791)))) (node (node (node (node (lf 4630585349) (lf 878288799225069596) (lf 4630585349) (lf 4630585349)) (node (lf 2023615) (lf 417800) (lf 2023615) (lf 2023615)) (node (lf 139103053766869) (lf 846758097832804366) (lf 139103053766869) (lf 139103053766869)) (lf 17114833147)) (node (node (lf 2080579607) (lf 878307492533633076) (lf 2080579607) (lf 2080579607)) (node (lf 103916399665325) (lf 16577151002) (lf 103916399665325) (lf 103916399665325)) (node (lf 15369789637) (lf 8117450179329202356244) (lf 15369789637) (lf 15369789637)) (lf 70927023808625)) (node (node (lf 14966579351) (lf 1135033563021803622) (lf 14966579351) (lf 14966579351)) (node (lf 125908377215173) (lf 1112516666074136668) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315742819) (lf 107764756545596) (lf 7315742819) (lf 7315742819)) (lf 3277083)) (node (node (lf 59927477755949) (lf 9150485872852442087464) (lf 59927477755949) (lf 59927477755949)) (node (lf 14295916691) (lf 693635708220506124) (lf 14295916691) (lf 14295916691)) (lf 1007667) (lf 3375457))) (node (node (node (lf 108862792450183) (lf 878294296917508126) (lf 108862792450183) (lf 108862792450183)) (node (lf 12953526453) (lf 135802839924748) (lf 12953526453) (lf 12953526453)) (node (lf 69825364451359) (lf 120952453464078) (lf 69825364451359) (lf 69825364451359)) (lf 114852675792889672658419804)) (node (node (lf 31337759285257) (lf 107214866874426) (lf 31337759285257) (lf 31337759285257)) (node (lf 9298023808194401697948) (lf 16577429564) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 108203214782563847118798886) (lf 882790193923751962) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 116061638510497148122693696)) (node (node (lf 15101075609) (lf 6862900449926877265948) (lf 15101075609) (lf 15101075609)) (node (lf 127007083520135) (lf 122052099031048) (lf 127007083520135) (lf 127007083520135)) (node (lf 68727060930661) (lf 8191246189211708604484) (lf 68727060930661) (lf 68727060930661)) (lf 3326257)) (node (node (lf 26941189365801) (lf 9371954890327439704108) (lf 26941189365801) (lf 26941189365801)) (node (lf 134705007206549) (lf 990876586591076364) (lf 134705007206549) (lf 134705007206549)) (lf 2007157) (lf 3244397))) (node (node (node (lf 9961593105863866925062) (lf 878304193193394216) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16845873339) (lf 135802974158862) (lf 16845873339) (lf 16845873339)) (node (lf 193522637217886) (lf 1062958370958917646) (lf 193522637217886) (lf 193522637217886)) (lf 141304224653501)) (node (node (lf 981886983952621714) (lf 1026930679290298440) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 17114341567) (lf 13289021510) (lf 17114341567) (lf 17114341567)) (node (lf 66528037642343) (lf 122056126218266) (lf 66528037642343) (lf 66528037642343)) (lf 3162371)) (node (node (lf 125356406538372) (lf 7084387479601361141788) (lf 125356406538372) (lf 125356406538372)) (node (lf 745551) (lf 393224) (lf 745551) (lf 745551)) (node (lf 1957999) (lf 9445777908613570691140) (lf 1957999) (lf 1957999)) (lf 3309885)) (node (node (lf 417827) (lf 9298276011418640646208) (lf 417827) (lf 417827)) (node (lf 1108007568553951382) (lf 1062952873400696844) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16980549845) (lf 3473785))) (node (node (node (lf 46732801187861) (lf 1008913530458210348) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738221977645) (lf 12013699092) (lf 35738221977645) (lf 35738221977645)) (node (lf 1053968771944571074) (lf 84672327663636) (lf 1053968771944571074) (lf 1053968771944571074)) (lf 141304358985967)) (node (node (lf 121506572230805) (lf 117660831318102) (lf 121506572230805) (lf 121506572230805)) (node (lf 17248559295) (lf 16577790056) (lf 17248559295) (lf 17248559295)) (node (lf 136904835916005) (lf 1071964470836232240) (lf 136904835916005) (lf 136904835916005)) (lf 3293453)) (node (node (lf 31339370061833) (lf 810734801861902366) (lf 31339370061833) (lf 31339370061833)) (node (lf 7449862223) (lf 15838576648) (lf 7449862223) (lf 7449862223)) (node (lf 62129856946281) (lf 130856648556636) (lf 62129856946281) (lf 62129856946281)) (lf 3293511)) (node (node (lf 516153) (lf 1117019159479058534) (lf 516153) (lf 516153)) (node (lf 14967070875) (lf 15570108428) (lf 14967070875) (lf 14967070875)) (lf 13872528070710259515448) (lf 13087145995))))))
set_option maxRecDepth 524288 in
private def p26926 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13407180631cae0162787c76f0de13c3601583bb09660cb2785c38d06e93bce1fb8ef29e1305ec240815c9e0f0dac21647c78f3a1f1a782c497094e16f2781c02702b9017e01c804f06161bc4382877b008a011c02e805f066a028c16981671b953c0631281969b973a3c02282391b951efe18d87bf0a911bd63b086f48ceb03ec33a4eff8c7a105a77ec0351d1d374610485a31ba21d3a77dc18b044d3be62ee86729def08fc12480909deb0e742024ef387ea16f2778c7a70eaf08243b587568e3b1f9c38e4eef8a660662776c6050db90c9e18683269dd71bc437cc7e70df13ba618883749dcf0c3401583289a53006c7664d219a4218d46944ee58af23b8e0cc8db383ca36ca3e2c8cd11b21a8446a47998f321f143b94ee187e610b276fc6290d1d3b7631e854a9db7006c0c080551bda075a765c42f085a18942ef8eca84cf079417182669db318e46be4ed785ce0b8c74c4ed583ca099a1f0c5f707c13b4e29a85bc9da30bbc148473f8ec21cfa767c39b0b793b360c08dd68f9f1f3c2d147258f4a1c92765c3b71d933afc2de4ea58046121c372404b8db23a942bc4049809600040244ec786b60e5a762c1ad1be11bce37987d50e753ad60178eb49d8700ac0af4ec1889a17dc05a83e08107020c387c7d50e1d1c6e38d87e50ed91e463d087dd0f213afe189853306e93af618980169d7714cc2de4e6d87e639b275cc3751d6f14bc29685bc9d033a04113860b0db93ad60c080469d6700541ba4eb18176024a757c3ff01b53a262368e889d5b1a142bc4eab903e04a44144ea9862616f2753c45b082d3976123830486c70d8c1af8e5c9d4b06b417681d48e031d843804ea381760112750c53106e93a7e1f9868508ca114a74ec53103253a6e03486749d3314c40cc4e978036015274ac3611d093a4e2fb85f308993a4626285768c1318242de4e8f8036011a746c25d01b53a2e04982ab012d1c7e3e2871e9d131a14229464f8c9e196c2de4e87834a0572742ce7d00a93a0e31e81a301ea152c6de80569d030bfc18182269cff079c00b4e7d9b7a152a6f8c01b030237c239ec79d0e79394e0118e529cf700a41de83268f8305a46cf44558f3a1f02228c45506d6114273cc36d06e6113a73bc0b107bd388e2f982e51c451a3e2f9868e9ceb093c0c64e738c3217ac34c85650cf539c602287038e061f943774e6f842208340904e6d88ce10ba3c4c78906cd39ae16f8304879b17c41e64e698faa1bca30ac5f10c291ef63f387bc9bab17c46ea4e259c4a07b2733c2511ba9399621b8d0884af077406582569cc7077412b4e618ec61fc63f987f09cbf0fc408980cc9cbb018c0664e5b9ca2015272cc7050edf1f9c3b74e57819a39566e086f69ca7394c02943cd8a1e0f32729c3191ca31c043b087769c9f1df43ea87068ed31da43b587ee8e8b1f743a24e4d80fa07b23acc7f30eb1392e0758c7c9c9305cc2684e47892a16f2722ce3303d938a671481ec9c8317c4285860e8f9317c43e44e358bd208c471a4dff85d215da3c7c5e90b8a36e43008e410f1d372e0c182091b961caa391c117041237fc3914c9981ea32623a5c0f3177d1bae375874a83db076c0f64e438be6187c34542ad83c60ab411f85e103f939063f987d68e631f2c3984e3f80fe10340658c809c7b1d9c3edc7dd0fb538ee2ee866e8dd31ba43f04e398e621f2c3ef4e3783c608fc0fe4e358c0207ac719c7430fb131ee63d80eb192d38c62f0866e9c5f1bac3b447158fba1c523c9c7930f6f1f2c3db4e2d8be2175c713820f0c1d38ae2f885db048a183a714c71301811f3638880c08ddb1bb43e685a28e271d0c3894e2788fa1342712c7650e871fb43a14e238c561a3a3a6c6ed0e9a0822710c7670e5f1f7439747b38fe61eca70fc0c10412372c38847c98baa183a38bc7cb0f910bc63b182f08dd31ba438b4e1d83ca17cc31585bc84ab077412a4e1b8fe61e3a70cc61f0d19385e29581929c2b02b40634e1387360f2233ac3f901b119c633a85a70ce138462ef86729c1f0be41048dcb0ec538362d385b5078d27de4eb89f70d7227e2502c9d9140a1a745034e0b820a0ef42164e09823a381e03480d89c0b178c25a424d849a06323dfc7bf0ee31f543b84e03848e0634700c21b060937fe3ee8750868b0c3c1a24dfd8be20f361278614878b0f142d583cc9bf7169c2da83c289a705cc2694df9849e184a6fbc2510c2937d623584549be7175c3064df180aa37be0e98ded8df21f9c39c4dd786a2375a6f5c309090e007c18d46e580aa1bec3728771063537a637e8de78f8a1e626f2c52b06e9378e1fd85bc84b7096c08d80d69bc314942ab4ddf807237760d98dd29bb70ffc1ba4055809a01526ecc3890aed375e01a80469bab17543084dd3809e017a6e8c7ed0f9d1de63f287789b9f160c2a44dcd84121d046e5c7f30e9937261a78d6e9b8f00e402f4db785d6187c6db4dc58dee370e3f287029b831f9438d4dbf8e3a1f9c3824dbd8f821e7437f47a38f4a1e8a6ddc2c703ba09b412a4db987320f526dbc5f3088a1b0c3474db58bea05cc1134db385ca18ac1334db18b9e15046d24daf8be615bc6d6c17709a936ae2b1816d036d36a66d389ff09de26a26d3c4d909ba26b26d2c4d908ee12326d1c0ad07bd368601d83489b3f11dc25f4d9d8292005a2fdc5e90bf5) (q (ReplayFast.packedGroup 6 0x3fa638f86ee9c1303dc7044fe78be2144a7f2c4a31ced3f8e37186fa9fc30dcc2aa4fc99d2214747e44fdf8cba10aa6dec01b0a9236f402a4fdd87de1d4a7edc02100a93f666e187368f7f0c24243858d0f7d3f5e29285789fab1c343c44fd380ce089a7e8c6f5008d3f3e79d831a9f770ff47dd4fcd87fa0fec7de4fcb80720df402e4fc98efa0d9a758c01f063201141d38eb080c306cc0304ddd870637727e3c2310bf93f16217842d0bbe18842de4fc3885a0e9c18c42e58c560b9434647558f461d527aac0251ea93f063c286409f7f100c2008fbd893612b42de4fbb8a6a0dd27dcc7c70e15373e28e8dce9f6f0fcc6f24fb586fe1d42121c24303f9374618b88ce87a70f4c6e84fb381fe01a406e4fb187e610aa7d7c6f10df23a227d6c06b07b20e921eac33706720de41ea4fab8056100c2008ecb06593a461bd8e909f531e2c3aa4fa78a520dd27b7c30f1edd367e07f8d9e9f4b00f4113436386c601727d1c05d1b8a014a7d0c5251bb53e7e2588e769f3b00bc0224f9b8046121c7cccf8100a53e5e2988dda9f2b064c7c9c19702de0b840de47e5871a1f927c8c45b08253e3e26285149f1b39447564f718bb63dc27c5c1130fa13dfe7bf8dc69f130e0408980609f0f02442f380929f0b11cc2174f8380aa3e06728831a9eff1c1437c80548a5314a429385bc9efb15641ba863107ce10627bdc06301c61eba7bcc337035a12dc2bb4f77861a0dd27bac40304ca03727b9c3811b713d6e1c08f5a9ee309143084f6f8a4a3c2a7b6c4b11dcd3c0e78181fc9ed73ce46e3409b866e393c6e340958136003c04a4f69834e05727b3c3f707f23b527b2c4010b793d8e3da878309193d863318ee98ca23bcc77485bc9ebf34a47758e969ebb03c41d687d29eb7044c02e4f59834e155a7abc6f900b13d561d68318888f0e8422383de9ea718c42aa4f51805612c41964f4f8c3e1a4a7a6c2e50c561a4a723c4a11c8d3d2e2c38df09e9311f42674f478d8219ba7a2c7b70e9d3c7e1c18f1e9e870c2401a834f0dce1ddc18c4f4183020d4c0238f0f063103461f780d09e7f1c040294f3d8dee014a79dc7790ed93ce60d68e169e6f0b8476a4f358ef61be40294f338ef21bba38dc71b1e5d3cc6342844c9e5f018c07380cc84cf18b41334f2d815e02cc00b471f9b860172384c71f0e120172795c6350b1e153a3f6c4830fd93ca629d84188e371c6c7564f27898a0d026edc38f1bb53c9621c833a9e4718d42c7854a9e430d3c18c4f1f805e37723c3c7870f69381e07b8e068eb71d6c3b24f1d8afa114425b83cf06753c6e1f48788819f0fbc0674f19877216f278bc0f10042016278ac02906593c4e264847e9d97127c25985bc8f730ffc3dc4ead875a0c72004cdc107de034400487509d4b0fbc74fc06301a13a4625c83368eff1f1c3bf4e898036014a73bc029077a0cb272fc5311caf0e347484e53805e017271ac1a11d2d031606180c5044d37d624c8dcb898611fa6dcc02f1ba5369e3b486429b3f01a404947f387ea0fdc24f85bc8fdb05143a747eb8366371a002c1130f5e001402e47e78a3a06cc2b547e5898a0d120b5c02f0dee370c6e9416582d605940e947dd8036372a3eac1e51d951f4e0268e528dcb008c37247d18042395a3e7c3091d491f2e2e38e348f830e3c75647b9871e3a223d7c0511cbd1eb62f687c08f570e1c6fa467d8bda367a260c5ed098112fe2f684be86330c2418c431d86120c7218dc30906350f562f783d48bff17bc6dc45e98bd217fa301c5e90c0517f62f485fc8c0317a430043d78bde0f5a2f5c5eb0cf919ee2f5867a86770c2c19d425983ba0962068c05101a1033e02880ce86670c2c199433986160ce219bc30b066d1e9626d8da6819b01440664061809e01820f5c1db03d507be0ed81ee80b7013c02d405d809e017219ac30b0669014e026805280af013402b4059809a01623b5c38f1d3d1cce3b587328e331dac38c47298fba1ca23b0c7dd0f591b9e3b086e68e431d84390470d8ec21c323a9c7e70ea5002e3f3800a8f2b1e943ca478b8f4a1e2a0a2c7cb02891e763e587ae8f0f1fb43e745238fda148a3c2c7ed0fd51e0e3f687aa8eb71fb43ad46e18fe61b8239ac7f30e691d7e3ce875e8dc71f54371477d8faa1df23a8c7e50ea11b7e3f286de8b471f4c2d147558fa2168a291c7b90a450d9e3c383668ea71e141b347518f060d9a104c75504111d3e3a982088e531d4410447278e9e08220a2c72902891b86393814480171b8400546e78dce002a371c6e300151b7e36f800a9b8f0df40278dc69ccf17c47334e7385aa39ca724c5f51c910e8e1d18e769c3317cc70c4e41849e3902716c4ff1c59389e2fa8e269bef17c46fb4df38be237ca6fcc5f11bf1134e2fa84d29bd70d4c6f54349861e0d221a0c30f068136861878da08d1717cc34546938be61a4a346c5f30d190e9618883a48c2717c4309460f8be2183a306c5f10c191a462f9869080e3079c03846118be218420fec1e303f913462fa84d09b5b17d46d644d58bea1352266c5f50999133e2fa84ce868f0c3c1a34343861e0d0a23fc31308fd0c961868324865b0c34196432b861a0caa194c30d0651368e2fb8da287bb17dc1ee43e58bee0f921efc5f707bd0f8e2fb83e29e1b0c347864e7b861a39ea70bc1a71c2d3c461d3842c9caf) (ReplayFast.packedGroup 6 0xeec1df83a702860fe41fb8301201e0c0c17683f3032e066c3f484f104b207440c6815f00321bcc4be858d09f625b44e8893313051bce3798d1d06321dd439e81d50b1a2f040318d3e8de73b0c69c41d183361444289817b03a20d6439c87370e761be43b78dc31cd224f43798d1d1fb631f249ec98b127a263c6e38efd171d263e64d8d1d174d24f600e8047127a0c6401a80e317c1262e4c58dc71f122dda4c5cb271a3a2cea49ec01d008e0c6402c803517c109663f4814307f20fdc180900f06e613d454b84330bc617647f0819703360dac2bb81ad05da0fcc12c85110a2605ec0e883590e6e370c62f42598fd2050c1fc83f70602403c1b9830309ea2a5c21983bf0bc617642f38fe106d615dc0dc81ad07e6101c4bc818d04b206045c58b6b16822d6449e8b4e8fd3050c1fc83f70602403c1b984f5152e10cc1df83bb032e066c1b58577035a0e9c1f98bc70f4a13c468e47a5990e32fc0318c7289f71e942438da909f613cc4d342598fd209624becc8f175e32840d08d1c92f327f467549718b8e3f1a49dc4e712e124ce065893304fa09d44e74933999234745db4259935e25ec4a7898d1326186c2e6827d01960962379cbbb173e2cac5da8035003a011c37981d08fd324cc49d87e9129a137c4a847e9819625e44d9898f0c36173413e82598c8e09643ac87e892f3137c4d5827d199524ee4be84df12f124ce4ca84df132124c627c84e313d513ee49884f909c625cc4e6893b09f6280a498c93309be25e44a689311322262c065807918f924ce4a889b3131e24cc27dc079051e324a270c4e109ee13ec4d44bc7976a2e445d08063178d34fe5d78bc117ba2e6c4f38c0e9a3b008c72d831898a3314469f897f1a3941161b9836b208717d42f9857296bb00e40178b5c98bf317c6e38c669fa700bc0234f4186e6065a66dc0e900ad2b9601d8344952f050c54b8ae509ea10cc1fc83f70602403c18183f506e60dac36a85770be606e40cb8cdb08fe3bcc0f381e31e823f4c288851302920d6465d4fd383c60f24015818d02bd3d06013809099b7050c572830305fe1b542f9843307ee0fd40aa815319b6089c7658f4100cf019c0484f4188660fd41e44c5798ae3352761c0631d862f5c5c989e717cd3b0e7ed86ff0dee1cf46e181d50b1a366662a903f1aad35de6788b449ab3007c7a04cc79a720c243728cc7173d34e66698b51177233c62c68df0998f0c24372802517823d045954c919a72331c648806319e134e661d8c431a72018c6438c8f0f9e2e8269ccbc718e6345e18486e498e7321c0718c72978f2f445d089e7178d310e6628cbf0f9e2ed261dcc4317221f3c61d4cf1998e324468b8cf113ce311266dc1e7012240f418f83c899770dbc10c803f1cfd315e6518d251ab2279c62b4c7399f2279461d4ae586e60dac3648572952f050c180830307f20fdc80784f51d32251481e8a798a06184a4a3c06313c924f608980e5127924fe2618612927b251c49e8277127d27f665d8d991a7231cc03189e781ca27924bfc11312fd26064fe89d104ee272a4bfc98512fe09dc4c049e59f121ebe6df87ae928b15bc36a44f582860fe418083f306e60dac32e841f0cb21b142b985f509ea13242628ef303c6025457d8b03157a2aa45798a9b14c629fc2c6811301ca25124d2cdc714f22b947bd8a9689eb050c18182ff06e60dac36285730af206e427a830107f20fdc8078659032e066c81e85f5083e0fe44fd82ad13ca269454d89e693f7009c04a809303c63f4a4f2c5f507e60f9c15689a509863bcc5798a631f1629fa4d2ce27031a3b0c1ae49a398ce36146578f8b19c513d64f284f1869640f2276c4f109ea13ec27689a489eb13c44d684f513f513c627b84fd09e2268a4f3c4c31de527960a186cf083e19641b9836b0d8a15cc2bc8cdb03720bfc18189e517fe17d42618a471de527962fa84d709a2389c2dc82271aee0cb426b835d031a26664cc89e713ca13cc4f649e789de13e44f34999933a267c27589989aef003c00680b899b717d41fa83f307be086477984c907b9317e6bb8cdb1f12317a820c6f700a940fe1c08db91f122d5a81ec389072d40ee017871f8e3e1bda81cc1a10b06152a81bc10d089d40d607890251bd21052819c039066d39f673e8058866b00e419a5031870e40be1ff811d089d40b631e84189e5f0fbc797502b8a56065a814c79908311c86390879a837f006c0178db900ba3a3c02282d3013e06fc0b387dc83e707cc048502784ba065a812c02101e2014a811c03506694086075901f8046014a794c30900460eb407880530dee1bec37e87510ee2379c794831ca03b01a480dc25d01b940662878df8a02f05dc2674e219c420be2310c6210c460dd280ac2d50cf5404e30f86c30cd540462e38600a01f0b6476a500d8c3219ea805c5cb046a0a0c72650098b8a030437485e8a00f189476a82e11c2d401634e82cd05e9400e16582f48b6316942d883c89fd717143518feb0bd1400603e80c09fff14942ac4ffd8c3e1a3a753c3e91d4d3f56027811307e23f5402e4ffb87e63fe61c783749f930c2c7e44ff785d61a4a7fac787097d3fce3a887bb0a9539e61b68e79089a0bac3464ff18e621d1a396c1830e5a12327f7c3730aad3fb607d83f908591cb63c1872c9fd738f41794f1987823c62798c38f1e61))) (q (ReplayFast.packedGroup 6 0x26e2053c1e503c615f2042c6591dd901de08382c080e3352c6b5834f16fd00b61b9814d0f4a19640168df5098d00b63d286610cb21974181814d010a02bc05d83f507f20fcc1f3837306de40f41a5904502763bcc36d86871b663a640cb81ad037215bc0cd80c5049a11fc240815502a632440538071002e00b427a80770e7632bc3728d768e772e943728bb080ef13d43f4873b0dca01dc5f3473b97be1cec0728bc280ef1e7c5c98d3917ae01dc4f347e980423f6c37d8e690ee2011418d87e90f3d13d627a89790dca32846ab8cd31f1631523e8c3010db91e96057808502761b72190cc5d02263362181c7a506060c8481e43038f4a0ef420f8085015e1b7418180a7018d02ae0d28192814f0dbc05580a7002d1e960a683f507ee00ac19690451d95131e8228ef2829b02bc0a682170416086481e8355018e00a465d414d8b5a07941b981970b72085c0a684c3207a0d640aa8cba85c7082c1714423804601520a6c1e506e6065c10b821903ce0214057836f029a09346ce803f098a0d64288414d841608640f180af02be009c063408b805e39c46e94085815e0fd41f9836f06d609440a68423020a030c3098da30f4a10cc0458085011a005c263803f1e4e40643dfc50902bd131e1b9836b098e06e42bb47a586e60dac36085730a0640f2303c1b90376089a2bec1070602198415f44c3834e12d2211c14d015e09442f883f506e6184c21181070602198436c84330792130c7798e1d03c60afa261c4971b95108e0a680af04a2184c1fa83f31b4617c41fc837306d6108c28484ff068215cc6d9819703360dcc1b584ff0ae61b042bb81ad0be20fd425584c307920384219442386e6372c77982e38432031a0a6c0af0cb217640978432815f0fe41f983e706e602bc0708421020e108c082814d207a0d2c09181350dba1b6430286070bb6175c6d98fe11d3206b40dc818d1e1a0b8c0af819b00321e944d1857c8f4b1e943e884f50b1a24cc24387bf177124ce4c089cb13de24e403e8ba28fa3015437b87d10b1a3e6c6f887e98fd234e23e8cdc30fa230d481f8ce88fa3360c0028c648f4b310c5e387a518760b9c7cd8d14800b37046e1838100090b8e0c9815b037206320e8c23d00fa40220a6c37307f202bc083810507e6053417181d10e73069c0cb42e79f12279438280031ead0b8e1f38a9f14ce2afc5568a4915062bdc089819d0fa107460578107084604140a68e9905c606e40d6836f06e60fe41fb80e107ea0fcc1f3819703360744240815502960b9c81e834b026a1b74284873906aa3244309821100e2005c016873b0dca34e43df80570dee1bec6e18e690fd23a3c0c08d988fd32cec5b88f8b16891efe27a8bd717ce2e4c2c6897e8dcb0c2437284f50f7e009400f8b288f7f163418486e506361efc3ba876d06c21cf46e181d31ba60604593473b8f3e13ec2be4739890232ec7658c910e7213ec39d879f98ae328c0318cd48e7734e402b86f71b8636642c68df118a2371c59d473989ea15f439d8739005e00e4598473b964e2e4c5ca8b8f030200746f58f0f1bad1ce62c6873900ee1e7c1c089e51ba62ee439d8b2a8f3f2cdc5fa8be71b8e1cee72c8dea8e732e8c5d6897f173d01de2c680631656331c0c08077131915f65ce8bb11822251c5e144fb80463e62261c3f907e60dcc6fa84ab1de62a6c27d84c30046008453a40b18162005a0e8c14d1d3202bc0838373032e066c211810505c607440af800d003215f423f856f026a1b622bec1ad020a108c0708ef30afa04d436e457d84160fd41fc83f30c2608641ef8739098a15f239cc36b069215f62618a3909f728d452689471461130e02c86f71b8637044d28a6283a3066c1fc83f307ce0dcc0e881b91bea11fc73a894485c738dc0fe82450db907467798a9b14c629fc5238f8b15e505361fc83f7015e041c2118db3201e1b620a4c5f50be615f2057c3f903a202bc0a482e304ce0c0433082c5029a13ea171cf4102930fe40e882e305ce052405742e3834a099a057c1d107f20fcc1b780af05c602bc0e882e787f20fcc1b782e7098513ee1fc83f306de0c0433082c105c70b8c261cf2d024102be1f983f903a239bc1b98ed7024202bc0cb826706021984162843302ae130a057c1a5015d130e112821906e640f436e85d914f202ce23f8ef2815f055405781d107e60fe476b8121016a089410c837306d6099c74c856f1b4211fc0158ef30cb210cc2ec851306ba40f2057c1d107e60fe476b8121044a088410c80af1cde04341f3837306d615e42b981ad0166107c33086591de6130c27d819b13f62d5c5a687d1167113ee0cd801913f613d402a86f71b86016c61a87d11849016e017805a89eb2f0469f8063175d02ce1b9836b0ae60fcc1fc8e6f08661b542ec893f1de502be1f983f903a20dcc1b784f50866198432c826705ce048410c8225016602bc7798e99002e065c0aa847f0ade135c737861309f51bce3f8879e89f704a436d42e785ce3a6227ac1d109ae13d427d841f07e60fe436e86d90c261a1c108812089f713d40e883f907e60dbc17f8121016602bc00b802b07ea009c1e444f5883e07442ec81290db913b60d282c483a313d42198a970bb2050c1fc83f70602403c36a81d10ade3a6212cc4ed133107461b9836b0aee06e40d684f508662a5c2f185e70bb2) (q (ReplayFast.packedGroup 6 0x2a9457386e7805e0d4c0c086df0dde011a371c1a70a5616842528e170e7237842ad82e10cc606f4107818902b73c0c0ad45a19576002c0118309009e07840ef8aaf033a015437b86df005e289a2cfc30f06e915c61a68e908a47013c0f081df0dc61c1c6e9440980460c2402781e103be00e437187071ed50d9e1b380e915750d9e80f86f7000a1024578800b06ce2baa204c04f06123a54017803914390d9e1c5830f1f6d0cde1fc80fb085d096e08d8a4c8407002c57541f38a561562041c30f04cd002e50f8ea90106002c584838300460c2402781e103be00bc3718e9514fa2a6438380e101ea017455d810d1469076607580d080170d9c2af80230612013c0f081df03b200e41be86df1d2a1bdc02a800b069e287a005c1df06120784005877b0dbe1db4373859f0406168418c831b066e102425f87890f6a14f429141d986ce15c475480830612013c0ec8a7d141e2b7454c8a1f0fca01a4017800d007a3a5407080f51576096c0f9457195ba0d6457c43678612013c1b38e95005e287a1b3c36706a6287a1b3c0f50106008c1b385710612013c0f081df14e6286418d876d0dbe00bc5084a8b8bca12d250cc481090e2a2c506c5250356155a1b3c38900460c2402781e103be00e41be86df0dc6002c3b687070ef60c646e38337081206b425b83670a3615da2b8c0e11d52008c184804f03c2077c54a80270ae2285401786df0dee1bbc3b68055008e0c6c0cd8f088ae301a407a80e100460c2402781e103b2077c2b88e9b133e1db436f802f141a28640fb825b018a024274dc3a7013207dc55d4a9580460c2402781e103be287454a802f00d21b7c377876d1d351f9656e87e515f13ace3d4848c9d5303ac8108e5501a13a6e0138eb081a307840ee80d09d2b07840ef80231fc6407a6ffcdff0ae507ce01d80c503e528d60348a349d1b119c2164083804607840ed9025075a020a73ac0231f1a4092041c0f101061bea4c7c99f131e407a3e9c3090fa539c607f8e9a9cdf11bc1cb4e6b8d9a399a72cc3f71f79096e07c825a9bbf04741ff80f901b11e6e3cd870120492ca601c837d1652377a727c4a502b938ce12886109c430e2c1ba4e098eda1ddc6e186f5037d37f61d38d1c9bdb06843e74dd786223aa26e5c353030233646f54da98bb218326d1c9a30ddd368618683b5083a3ae26cec35b1b3312ac7734d29803634a477589909aef0c2c1f483790ea115d62bb857505d614bc222868e9a7f12041924d3987fe3822692c35b09460ca268ac3e90831099e1c28de481a7034c1334ceb9eaa030219ac34f066933a61c0805c99b33f443bb4cd587d23ed2663c3511d2132fe28e857f0a9115ee1c5838f099915d62bd836d0ae9326e5e38e3312e1324603480d68ae30c3c01e80168adb15b42b883748c87186c32146418b92186c29f8640991f17440f64c73887217fa62fc07f081a0eca046c5e7011a090a62bc5c309e608ec2fe46e5847a1b92628c23b09f2180a5d0cc7901d62e82621c5d9203130ee2e084f90bf92fae2e681ec97bf1da43204bc78b8e07aa5e1c6cf049637522f4c5c70bd12f0634e8bbb8c3217aa5d8cdfd02bd2e9e81d8e88973b140c2b9456b870615aa5c7c661085d2e2e00d802f1f5e011a5bbc48109f52dae1ac87e486bf176c1af4b59846638840c141fd848a07f21afc2450c250286050835e93470df44d1435f813e01941af805c96af179c0478e368e5f1cbc0c14b4f8cd215625a2c0e717792d063608dd49677092c3648e6a965707546f680589653393c74846bf85de18e435f41d383a608cc0ea4a979a4a06745f54a838cce16f24f5c3f3070e27aa526c3f902023a3251cc2ef1db528d612e80d680cb019404f80cc81fb03f480e4a0383ee009c0ac49fd885e10b41ba86670caa0edc75449ef83e2062c0ac49eb88c6114a4f3cf1f036627423cfc3810f3d27467ec81d28fab1f5406e429185de0a422b5c56b1ba5273e01c8e90939b3fa4022456b8e161f1c2b549cb86f626524e4c47d0999271e01a83511bae3ccc74842918c720a42036c06d023203624dccde900ad26de0d5852b204d26d6257849d0b7926ce1c2835c935f18f428e8e7c935705a4260c477098124e61588670832b09740ca42618806098449c499986fa26624d4c359072e110c49f49a58cd211c4083855b085e12bc24e8ef2934700e46e187791ef2374a4cfc0230631266e1aa83248f0f11dc24385210f0e19f24ccc7791b8600e419a805d079e40da4cac035066d26460d08054931f0384788498b83423a524c1c31908271e642094981816a0f7a4bfc355064d25f620b8f3f0f3525e603783a492c311a41cb49578bbe0f1a4aace5500a511961f984651fbd254e11790008bff02942ff45e9846217a201dc03b1f49251e00286f6928b03a40024935806a0d3c022492f804e05821d9c39907651e963d2892f00f601e44e4492f926a24ba49bc30f1e1524d649a807f126d24fe1c68f26815b02b41f0493d8f061f6249cceb301b924ce013815e92630f3c3f4c37d06691e96497895b00fa25823cfc1131ca51cee07780528dcb17142f4457d884a177c33544f5888a0bac34844c79d960a2e015832c84f30a141458279138d02be057830312a609ac4ab4303815e09bc13a89b6837324c44cf84df133505360178fe9008d02be4aa89b50502) (ReplayFast.packedGroup 6 0x1bdc6e18f1f03692ede28e85831db92e8e37c908493f3120478a49d788d240f24afc01b00b1256e12585d70da618424acc1eb1fe206122ddc22f00fa07ba13cc5bb0b5a0f0a057c0af04f2257c4ac826d12b5257e13f827312bd27564eb8ba313aa1a9c4fc4ba38d4a1af44f049d78d721adc34f89d68a4f2f6c5d180e7176d11fe293847ea117088410780c6807714446ff824f007542261868ffaa10f187412a508581d6014a841c0e9033a0162674c02f19d142062ec8610819b1c74066507f8b5a16ec0f181e70786026283ec6691f1541d60d59074a0f703ec83250798a4a3fea83bc2170416063483b506fa0de2c0a83bc1e30962057a1abc4a306ae0ca283ac1e503c619a408382c2a0e7085c10581e3033600ac0b0815909560632838c4a30aa941be0f28408a0db066c834506b835241a60f2902a8323085c10a81e50322065c29881bca0cf0d9420c506587f2326a195c481074e0caa831c6311d09418675c8c94a0bf17942de4fcf9f9e408a82ec06b0131416e0bd8a029e77006c0228eeb1fb539661fa8e58998f00d466345719bd63cec2b850598476060a82bc5b50cd933360718ccc98f731ec07480f519012a0e2068ca8820319a408049ed8cc2040232ac655150524be0fb892e933b06e44f689e909ce2672826cfd908c61bdc3b6898e9ca301bc06e455d8aba3944826842ea0ab1dbc75dc07b063101de1fc810704ba01dc06e86550cce01bc75d8196800b03ac00249b39e022baa2cfc9b30b3e0d727ecc38708c63f62827c239005e36e402e8167209d414e2ea866e9d1b0fcc0828e8c9d23008c07a8e9120a318e47534f538a4a3d4a827c09f05a6387a826c0e116ed3b862318ee0a06701a407b80908f2740cc3c9492f86361204497504b8cd2156a824c0eb16a51e4e4b087e91f96371c0b6867d0f2631ca823cf710c22175c0af496d83ce25b281fc5f50be2145a81dc1e302b140ce6e3856312c140b673786110a31409e6ea86110bb210c20cac0fd06e6065280ec6311c813cde31b8f36a0232dec1a78d66a01f2de41a78d649b9337245c15009a012403c1a68b74a01f2df4804c353069e35a2803c4c5127e2b942b98dff07be16d4347500187021d427f9c6351e6d3c3e78786fe9fd7379c20c4fe98546065a7f3c6351a590f6e01d83db06913f8e3188fe188e210ba2a3c51d0afe151a64ccc99196932f669b80ef1979273601789cc837f1bc438281be9fbf03bc07a8cb69f1f0d647c74fd987e626627eac5810a3a3f4631b80ef1cf93cde2c08f369f8f03bc02c4fb79d2e3bac7ce4f8389023e0a7dac5f10be61b6a0dac383005e1bdc37d8dc31cd201746e981b500893ece5ab80de9f6304747bc49af81ea26ba3eec0eb171506d604f82d3036a1f727d7c6f90ede263a777c46f20793906011842b085e0e9c0708e4082030fe4080842e9da706647778ed29f53118c7d84f6b9ed60f7a756c0fb1d593e961d683e920593cce18080f902853bf607886351cf93ace1a78efc99b73ccc02246e186f2336a23cc4790dc23aca7ccc181138d3e3611e860092db078c04b46f389e625b22f5c5eb0de611726f7cdef13213e2e08384328e370fbc38d47978f2e10627c4c37f19b53de63da825d1e5f03e41b980da8e4310543908f2e9ed70e6c049441587de0eb407384149ecb07d404a44518bee17cc2284f63833e18f42a74f5d83362baa304c2271d8618242894f579b663a62162c2c5031e0afa7a1c2db06093d0631884329e7f14741bd87508ea714741bd875287670e647d483b29e6f14742a54f3380ea1b7a793c4771ec612fa0f8c1a503e20582788c2b502bd3c3e22a854e9e17078c0af4f09834a280a781c10908593bee0d28aae9dbb067c76e4eed862e106276bc51d0b063fca761c1891df53ae612e81a503213ab61fc80da99b7014466d42c184ba0b02754c4a90b793a961fc8fb29d37078c0b04e919bd20162741c3ef01d6105a728c3730ab1390602c8e51063137d657683ad14fd336e1f887508ae300d42b84cbb83c607941614c9b83ce079406e4c5f8a561552005c00b14c130ee1fc80fc978f178c1e44bc18cd215725abc4031ec92bae0cb8f3703251ce60b087390ab52b9e1b7801695770dcc2ad4aaf804e07dc0b04aa58022056254ac5f51fcd280625c85850cf228024d7c1a3135d26a61c289a8951f0e047ea4a7d846e3faa53cc01f1e851c6e012871a8013014400443038ba6317a13cc279060529ce1f88f8a8fcf160c3f34a35809a3a0a19ac37d066928761188c9a94331aac61d473b804a1cea270c1a319b506e627081b8942f085c65d402d88e600b250ac3091eb905160ef81448dc3077c3704a11804a3ab23e5c1db0f95283e1188bc693570b345e0496186fa40ca3f2c4dd13551ee61c389608f6b069481347ad8bb229e239cc2a3200d1b9e11890108dc704743dc45a181ce3a92291c4dd0f590aae1558b56881314ac39c43a38a5a37d21b3c5f70745099e2eb8e4084070db42ac400b84ce002c011852b0352080c5a78309009e07840ef8aaf16321b9c513420384ce06a429582030cd212942ad41f98b7a07e40b042678dc610242d08abb06ce008c184804f03c2077c70b81ad0f6a0c3c291819d00aa1bdc36f802f142a0fe41334523951e285c1fc802f1bca0ddc29147b58612013c0f081df143a)))) (q (q (ReplayFast.packedGroup 6 0x2e5c0ce8c4d0f6a26946198c612042168672a85a0882f15642ab86310902105a224c0230cd22d3c2aa819b1f050b3e224898082db05b42b3867c822f0b3c73181170e4a1d72879c1670386060a878c5251b7534fe1d38d3e8f7706846e787bb0f86370c3808ddd00022642877c3891f01132e0b784cb031943b66ce830d00563a1c0f8828b073e424c0c641f980563b2c0fc40cd8f3e044c1f88063019a1c1229ac53504be3402035c06b004e04240fb83b7013143ae1c383fb06e9438625090e10ab143a61d089b48e7314ac20484b100561ce2873c3551ed94106011904093cf161c0c089e69b9700bc6e544cb841a06f201ec03d09960d12820c9a3208142ae8558fd2a1cb00bc7e987031bb936861dd8da09b4700d46d18046a1c70d6c19450e18ca616f2800c04f200137360ed82cb1b9a2eea2f5c40b0d3617aa718c24b0c1d31ce12586d321012eee2e6828303d5056e122815a92a71764719478d8b761c4c4a943038456174c18182810f1a1bac0f647f9857238c22ffc44105ae17fc5dd87950ff11e4621c8c730f2211720fec5db03f902c605b80b0a1bf027c4a9468b8d16390c2ac4c7b890231ea86ec4270785436e21283c2a1b30d3c4ca47898a3a0e0c3c450d793461bda86acdc519d1282e0de819893c7276c50589e2a1a706b40b5c16b1d2d3ede00d8f989cb7006c72d80549f4f05a44ac4f4183660e0c4e84e5b9dd63aca6a9c6ff18f611541d38f410a9d33362568fa6996f0c7c1e24c7b8046396c18e4be586220c3421783ca976b18bc6eb4bab85be1a3a5cfc6291bc5039e5dc8be501ce2e925b3c0e717692d5628c8db50a212d161d68c7e93ff27fc07580e7176527fe60680e3196d269e5d48b4517f517ae30c843b05ae17aa12bc2cf04ad267613e864292ef20cc00b49739056005a3fbc53f0fee164a3fac5c50b9625da397c72f0fe91d2e5aa8b3501d22d9a0adc5db02b5149e3a5852718f603c466645278e96149a2ffc4410bfd25ae6698d2301d22fa24a6c5f10be61b52274c4e91a4234ca274c6390c6e354a0dcc4e9133a06e427284fd134d24ee4b5893b129a137c4a7493b89f224ea4b5c95112ea138c4b944e9933a06e44ff84e9135925a6145835c92cf12044b489668e9725ac3a58b9f01da2eaa3a5c0e50e9525ae0778c7a92d313cc275886e92cf21c449184ef1229103e208840f11d9252600d8fb6928741642e08e390bf525064a0894312ce11044b54943887610e44b449419286250421b8948952f2a5c0cf81a117ad424e0b880168eb70b243ad4f49803e0e045c58a1500a61bec73486f71b86006c8494e8388d23b1a297c6351d0505e61a0834308fa05e42de8f49080614bc49b5037809e370c3a8805d07ce40da826c3f320993e0629581a70812155c2ac84af093a26cc3128dd70b7a10041ba4df3803e3e0474b4dbb8c1a37cc2ea85548eb707046dd875b05e51a2e313868aa1a30e9c07087d2a19f05bc0de50cd86aa2dd2865c3e71e7d3f062e389710b6f3f043ec45b3861e0c341ae44058b6e16cc20250c9861e0e141ba50c78a0a3922862d0091a9116562b2867b0b2a1fde38b87f69f9b044c0a64dcb803e372a7d3c30d1f9a3e9a861d04f00893cd600d8f3512c143062bc857302ee13427f3c0291f7a0ca21abc02906ad0b463ac82d09b7f3dec6df879e9e9f118c794c387072d2bae2ef8e128f2701341f483811e511c8e37b87791b861c8c3c947698a562baa324c39f073a0372322d08501d6251a320c6b304e20bcc3b486408b3319142cc86489c1f17b411981691c1d0bee1748f4e85ef1b0472141ff85f607fc17b4ed99db23f9c6994ed98c6e3b62132c2651da542fe2e38e4512e142f61798e3d12e1282635186a7135928164ed8a051412277283bc6f1008d276e33b89daa00700ac83b4fc9846a400a370c30b0dc11f9e1c187e69bb70e246ed42d3893a0b4a2ddc5d30b750b4616890869f5b0fec7d64a198476286202fc37d00bd27f608489fc9e3b0e3c78e478789121e1a4d2c1ab13490dee1bd8fc89f8b0dcc7e250bb8c4e0dd25d1cba30e09279603180e713c942e631685bca16f17840af4f0587723c1285ac67f0ae542ce21c8d2e813700e4342838f0af215cc0d684b7013542c60d68e5e9e7f0c2c79f4ddb861a3a823ccc38f0a4a410c20481a71ffe155c2ee86251366375c6ed47238dee1bec3bc877112c2136418d441786361e6420b42d3899211fa05ec2d30472059c05e8722a15f01ac76550ad8ae637fc76f50ab869e368a854c475207940e628e9038a14f0d3c4d150a58b6e16a41e350a386b640f2850c3bd213f00a44bf509d86b240f26b1c35b1cf501861c180609a0306940cb458b8b16356c6b1859119f9162e84e8cfb0b16340284ec58f0b1a357a84dcf7101211dfe4e7877f1e2315fc25c851d06f615a214dc29b032d35d6788815c86430c846ba509980fa3272505ca09140a277e5048a0a93b7277c5028a0913b5277e34f86a70d32277a505c6b31415282635c86a31411276e34f869713b528263578a08996736046a783ad1965425e67a8d07075a322253ec2cd14f927464e88dd2a12b011c849d04f1f3942461fc80ff0859423e32e8f849f4b03cc7d24cdb803a336a710c3ff061e3882781c4631e0542361de8e8c9fe31bdc8424bdb801a00f47a48328836b) (q (ReplayFast.packedGroup 6 0x15442a9906902ee36ec0dc417782ee385a12bcf0d1c4e15ca0bbc49d094a405c0bb82571c4d0dde15e846b06ed0fee87583870c4226d21bbc2bd02ae009c00c84b1094a154431884811af611641bb83fb1aae32841f480f112f90fee22c8e7519720fa44be80eb19321ed4641437798122ebc5f48c0f07d20eb42098a10857b055c01380190962129424082bd07f60ddc6048baf17d228441cb876d17360e141c48dc317ee305c3f58bd286ef0e5c1bb83850712167c6a88b1d163231b46b8834f0af5167e2cf8ca11aba31546a090250dee370c3f58cfa8b3f002c73a8a870d2630942bdc31b1c1237ca1fdcb8516722dcc73a8b4c84af154449b904504ad0f8e0578551037e0f8a12bc55104ae24dc31189b487c70e3c2b943a597ea304c4e78b98868f1e6c20c4345a052284217dc45b12f90af60ab8027096212942a885dd078a0af42f886131b760844105864b136a0044007839721d60dac1c283e307490af60a884a5057906fe2fa8011093a12942a8857b06ea18841fd89b482af0544252859f08e2055c0df82bd83720e5c1c28389139106fe0df85f5002212742a885530bba0af41ba90691de50af615e81bf093a12941c690171c2d0af60df80af093a12942a884d113920e2478641bf82ae11c42cf865d0cd202bc25884a50aa6120417d8345072e35241b58377004e2ffc0058faf09f632f415e868b068e317457481be868f0dac7d7800b06ee009c00c86890bde06fc33e8c24868b0bec238859f0ca2006400684b1094a154c2408345068e0e341b585f720d226d41cd842d01c225745f48c55159e2dcc5698d5d036a3a224aec4fb17fd0bee2cf800d05f60e141a242fb8962129486242bd857a0bec4df869f13791a4e5a6834f194d1a2e59c8b69033a2d8a344c3771f9d167e2a98551094a12c4334859f07f226ca17dc6a50d6e271215ec9c113861a844dd41578cba12942a88dba815f154c83482bd0696187c2f9815702a2004424e84b1094a15442a985dd090226d487580af05ee0dac17d8e2320551a1e62a8d57194236fc6694653896212945f78be9165e07045e4456d894a303459a8c0903822f3a225c4b1094a353c5b68d4919ea07062c881c085f717cc32f8f8085ef0e241ba40af8c3e17cc013800f0ca6390c7fb86931e9a197c32e86c51f661a1c0858527015e24ec6918bdd0cba197c30f85f3004e003c7fb8f4d1f66149c27d42bd88960af417d8e16857b0af4361903c857b112c30f85f302ae054424e84a50aa2154c2ee868f042a26d415e82f68897187c24e85510aa6177422586890d0a41a42b6444b8aa2004430f85f30896386410a90eb1369194e36087c9041a3862225c65d0cbe17cc013800f093a12c42ee865303ca38745cf8f8108960f141d246538aa640aa17bc61f0be6009c007865305ee390c7fb86931e9a1a5432f865d0d8a3ecc343810b0a4e06e4345465384ae194a345c963015e28744ae465380220e241cb83750d863b7c30ec21b09a237fa15ec2e9043600441a590eb0d16095c2688dd884af00341c6834307423dba0e0c6530aa2154c0a88181130e055c24e84a50bba41a412b82b3132e0704504898905d215b212bc269131a00444a782bd132e0a747188993135a283c3a0875904ae26c416f856d8ada3ff212bc61d0d42095c4d0812d12f515b600885f30d1a2e7c7fc42bd930e0bb40e082bd13120b84504868d0ada3ff41fd8e1c941326c43068a08950b2c6c5428a4f142a2b426f7c5f70c4643a2343c21b0d0e133a000c58303423d040d980011bdd369e1198da721bd445630f85d50d8219b231fc7d90f0a1f7c3ce86950a7e13ac31f859d09192d9e87d8b67179d443e358910ea22738f470951118c4a19ca712c39d078507fe71281fe863f178c18f4e29813e0b2c3a6422f845e01e42e6828f1c51443e2058598a1bf1acc0e782f29df3154c77c4e1385920bca640c4f914392fae0c0814c978b116c64289a517892efe64089a5177d269e4d389a51c25045e06581168e2720047558825107620b411790df00fa1c4c5f5510d80fe01ec404510b80f632a208bc09f022d1ba637386e9018139162e380791c8a1b9a883c23f05520c12786c57302ee15e2764c4b10aad3af67dd8ec89c173af4268459b8a4a15ca249c535220d123e247859b09251fce73b8e0b1e1a1fca884c0231321441e73b806b1d952abe2588aaea20b14d44da4b8f88e62e3a63dc3a718f5001e6e1851d0ea2001c6ee49a581c62d4c0718c3301c603bc4d28cca9d3b069474e49a581c203bc071802121f64414238802f153e2a6c66889a519c633044c881a10dee370c6ee8ce5207a0d2c88351059b3a2a7c54d8ccb19c244141aa8cd7134a33046948ce2a20b3c340158ee7064e127c1da8ef32209441e68e807b1e75441632a8fe0934b19a44d283731fc1440e2fb85f50681396672c8abaa2030e141ac8396a1ff26446e28ddca1fb3bcc1da8eb71eed43ee07180f119b9384e65480eb18fd0c7e18f8e12a1f301fc0f650f7880226d287ac23f048e057a85fc37105b20b6c0cc4f918cca1562150c2a1032d2abe0d58aae9f0708c485f4e5586e20c4c18883690952140485a85bc969f177c1e14981831e18ba3aec64b0cae375a332c6530cca375a39cc3e90c6a3e42392c52b0f6a1ce233ec40904a614ac61e8a6314ce) (ReplayFast.packedGroup 6 0x105e7808dd687f705ec7b443e397163cd426e84fa877f060487243a591ae22bc13588c2868b3c7c0d08dc51d2d07ce1868d4f068a00441b483a503e63dc41cb83cd0f7d0e961a283690b660e5a0f9c34503e630141878d6f1706007c6e484d7077e0fec20987e10f460e941f18908874b2c5458883a487f70efc602830f1ade2e0c00f892307c731ac68881cb038a3dfa1dfc4d7068a07cc602830f1ade2e0c6e483fb0826242c4728871077e143428387a1122a2474491876107c5104e2e285fa87f70d140f98c05061e35bc5c18dc90fbe1f843ce87a3077e2374434850d0a0e2414483890907c736c472d43bf83e6301458a8b1117060c3c6e483a588c2117c2068f4918d507ce5c1801f061e37241a281f306e20c341b488db11da0d7426b8d6f074a23d41df8c6b1a2243948558d94877f0c3c6b787fd003e0c4411d86030fae1f843d987a308c2117c21a837906320f743b688eb0ef235dc21c8437132a212447c847b02d20bac25f855f0d210e9600883cd1ee21efa1a2c30f08e20d146e481f3061a004400a8137027a0e540498cb311b507ce0f98c0485f737a420c41f3874e0c34188830f1a9e35bc5c1803503e60f146fd83c305f6038408180f707490bee1878dc900460c643bb86f5002200547518f8683e72c4c58b837106de0da423881f3020e27f417d41f3861e0c346a78dc9074e008c18c87770e022c4c58b837106de0c4c1b48d3707c60bec7f081f3077e3ba402c81a31b250f8e187830d1a9e372486843a586e20c3c0118dc906321ddc3808f5d00b10d262ee84b4868b0c346a742fb86de0c3418883c50792177c7f042bd8046015c27d8d1d0e4620da0f9c36f061a005418780ef01d203d40f98ce701b2043415e8d551ae600e41be8d1105ef008c0ce871f00a90af600a836f01d2339c06e8c9b1fc211c4312842d0bbe2c5c6eb41f386de0da400a8c6f185629bc61c84710fa9079e1f9830d07760ed475e41c18b56415a0dfc1a9032d06e607c811d1d5d06d629283890af1023e215808f085d05de24e84af0962129426181f282af079c03789b481e70f7c71083e08033055c2a9855120d2006432f800d070a43246f780f282af1294258835d02ed05460178d5881e70d242fa8f80815f06045c5401982ee0d2c0ab8027003212c42528631015e03cc5278c0914a22ebc5f48c19075a105c1fd8c0e81e702bc0bb834b02ae009c00c800f096212942408151150a03cc07081b51aa232d458f831b21f61db420980d9023a370c0868d9719d231b20dac027094a055c0bb834b09622a14008855101e203ac5448c8308260e4c1ba40f382ee0d2c25284b1015e055c0a8848109f635440798d5e82a302bc0bb834b02ae009c0088019096212942a885530c6212045c28b73169a2e3418d80f1075a1dcc20b8de717120e1c7be40f3894a12c45688ad3159e05dc1a580190c62315402986fd036a379c6ae8ea707c6355a057c4810aa615440bb834b01e641a4057802700220e4c27d837502a206e407880eb1426104c5a141b982ae009c5158b49082643ea0a8c5dd02ae00440bb83930c4219bc24085530aa20d2c079906906ea02bc27d8345004e07040a881b91562104a0dcc9a5191505462a8801102ee0e4c1ba834b090213ec2a99069004e03c40758151082631e20a8c0f114e103ce15e8345015e03cc0bb8157004e004400c84b10aa21774318839306ea18840df83e70cde2b2c50d81b9038205420dfc0110aa2154c1ba81bf20d2104a0dfc2bd0aa200441ba83e7068a02bc0798157004e0064258863106ee06fc5b782fb16e106fe258802702ae02bc1bb85dd00221884337855106ea0f9c15e834501e6006431881c119ee05464be845b19f103ce0ab802702a2004425885510aa60e1c1ba83ff01e60ddc0df906907f506fe2fa85f108a2048c49d40f38aa200441c3837507fe05dc1a58027003200342a9848120d20c6c27d81bf07c60fec6f7876d134a0d243bc8a1314f6331c54640af857a055c0138011096215442a9848120d202bc1c383fb06ea11445258a37147e0ffc086871b147502be25284b1068a02bc0798be705ee0e241c289c917da28045f042f78bba055c00886210ca619ba079c5dd02ae0bdc311866f0ada0bdc1b5834502ee0d2c0138011003215442a9863109020c6c3b98de701e63a9c7be83ad17590bde1a281770696055c0578011003212942a8863109020bdc86489c9089603cc1d2444b980e302c5008bf2874b0c6c3b687730ef2379c75383a481e7009c5d4834502ee0d2c00c8631075a03cc20b8b371a5e07045e8441787d2116c4c1434582ee0d2c0ab8027003212c42a886310902105c52a8bef14ae2ecc60683ad07f630541f48345130627fc0798bc50f6a34da1fdc0110aa20fea20bc17702ae009c25885510902353c1a584fb13fe3f7c69b84170f6a2efa20bce750f6a3212209c62321ed0dde87d8412857b154c2a8815702ee41a415e85f5004e00441c883750c4226d420089a706ed104e7258c9e86ef17740ab801102ee0e44310866f0aa615441ba83e708b20d2c00c83770ada105c32943778bba055c0088177072218843378481069613ec22542bd82ee004400684b1094a15441c883751bde0d241ae41b9959603c453b417782a20ddc15e855308261b340dc906902ed104e1bb8151094a))) (q (q (ReplayFast.packedGroup 6 0x4ec1008139061a07bc568836f002200542458f43026a04a411f809116e62fa406c87990d0d122e1868ad115aa19944cb42db827208340f78201061a2b441b8831306d20c3c2bb862309a215640d5820e840307bc245813903e60c346ae8589040231540d988948403083416d820102f600440de820f035206fc14b8158837f0dc40df42e9852e065a08bc84d106222ec08b881483df0dc40f78249894a1552117c9251156206441b8851013e08ba0f7c20102f626fc1068371056207bc125867c83df0834158820f040205ec2a98a95027214dc0f9837106260da4187851305d213547eb82db1e86441c105822904923d844e181ef1232244c34f891483df0c3418885d1091e1ec43c186eb0fb207bc0398601138227162ef83ca938722ac456869f1161270647a88f30d3e23e2300c07d0c02206a174c20102f6083416f910705d126fe0088e4e841b0834100848b034e21ec0e588d29377032c66449a186e23d0c0cc480391ae07cc188830f0d22234c71686b10d32234446688d90662183c465479b918e1424348420d841a122a349c6910a12238a344c69311cd083610681f30e3e1a2410081cf041a0bb40f9837106de0c4c1868311002a155434889250942142435a8e1d11c6242445f8137025604f441b80d910a22064065804116a11c8e3cd89290d762432344c30d03e604e41778d23132e0836344820d061a2b22344c30d1a3e07cc177848b861a33d2174c011094a057a106d06b0cc908064d6820d0baa17c4100837106260c34008831106d200546ea8f711cce082c12788030cca3d8442e89a10786217c432809704d601f4649420d840226b470b8689027214dc0f9837106260c34188830f137608346d782e90aae144c7fe818f028e10d424582370d761ae44848db70886214447f80a50f1e26cc479448b861a0c4448a8923123a230445686bd08ee08ac13585d11216122c3d886eb191e01cc39188f50bbe10941e5472380fa43e440d8133107108360f98201041a1c8a4ddc201041a07cc39189ad0aa61a24250837106260c444c1ce1d032d08064d6820d0d1207cc1b8831110c208044c187a90be6187c2ab90691c8d1ea638d88d2840f0cc469d4201841a21844d681f311a608044de871a840308344d68861028e227c2a988cf0ba2234c70b81390a6e07cc189830f1b5e0ba44688e191ffa11dc2af848b0f521ecc25f8201040e26ec46a89bd849e37524ddc435061a0c4435b88cd0886232c3c788c91367177c86d49b192561a7449449ad9c2e264c0c78408934317c41b8831306d218947b09052931b1a8c493424785d63862106c371041a091c33e898d132f06a44c9c3710ab12636106824706e242fc182829d130f0ac40cb498386e2142c2ab420d841a21d44c181f310de1a7c5e18870841b08344c185f305be0c1433282b120d108364c181f3041a092c438886f0d3e1adc43a886908d63ff24c1c1f310e621bc358814110d11f5635688cc8f371abc35a890a8cfb3d0c33e83048d1304e41868d488cfb0b640cc462386260c3c2fa84d10cca083e1078e008c3b0c4c18788d11c922182307c44307b904e626b83711b760c340f9860f0b222a8426b879b0c460c4c18781390d221c6c33287d50b3e39244b38689119d167e48e84eb122104e626b830d03e6183c2c8858519fe18743cd862306260c3c09c820f048e13442cf891c8c3b0dc41898369061e187209cc30d154207cc1b78011002a0c14332867d17921d848838299055e04e409f847101ba02441bb460f83e6135c3cd862306260c3c48d8e4909a2085c107821b0c1e259c34488d3060a19944bdc1410ec1188e4c3898312f607cc26b879b130e260c27384b706e20c341b486230b22137c55087fd11aa24546ff8247060a052c33e462383e6135c3cd89871306139c1868913131a2b14311498d86e226260a585588f370dc41b490430f35188e1b486651f01139e31184e71245260e26b860f1306092c46984e310c1261e26b83711b76261a26ec4d909ba21ba4c3c68912f7136c26c89228d130bb40f9897b0d11260e127860e8d130c3418889230d2224542c8871b15422a8c344497b85da07cc18683110bf21ae435186911226249c2f9861f158a26d24b1c5f312bb187c6eb493b84562eea49bc01102b92376205883090570c341878ac109722b6a3fec30d061e33fc25c8cf28f370c3c18984cd061a2b0456a879b15b51f26133815889cf139c437460f86e21f2430785d70aa91f561b8831306d23d8430f8e3a8f7f410c56d479b8972161448d47738e36249c49186a311a51a46348892512461abc46947618ec2242c48686ab12111d863b089250d6e24a23b0c6b10d5a248a391c71b124e1a8c491471b8e361a9c35c892a8e3f1c7c35386b312591c7e493869d12491c6e46c869f11a91a4e020881c8d231a4446b86ab11a91a4635c86b312511a2e35c890a82731a2c35586b3107204e446a468b907624a409c86b911ad1a2630f89b48cfb0dc47c8466f91da0e5446d465390620e54415408b8036022a311c4df09c621c22cfc4f910d915ee0b984d4854f0a9c0cb456d839a0724471850d10dd154615081588987227c13b88b288f737444644461922621ac27c891488a3114413682711111114643d827b11ad09ce228887b04e6227a228c26d04d621da225c371032d) (ReplayFast.packedGroup 6 0x24a336c5e10c4a0a8c3364647876203841b7830d002a0374460826f056e3324065812710a50ade1b882b68a0b0c341888b4f027207cc099820111aa0ec4070836f061a004400a89230e36404c6db85e101b20f2e04c80e6856f0adc0cb42d181c2004400a8099061a03841b7801501ba039a15cc07f193d07ae35d86b9121104ce09981eb07960b4410081f305721a4435c86bb0852242215cc13303d60f2c16881f3057210a41d8c64712150ae6099868685430c4c1868a8a82670a840f583cb05a204e40f981330852445415ac5050d7a1a9c4874133856a07ac1688201027207cc189830d00220c3c15c815f0266175c71686b3096a38cc48d88ab103221bc26b869302d208ac14185cd0082256215cc2a107960b4408281fc856b07ac0f9837106260c440bd82b90e3e0ad40a385db13050ad60f981eb02f60ae438f82670796101c16881330d661ad41d842a183d607cc15a82a10d5a1c7a150c1eb03e60b4415a82a102661acc134820102720c4c1868011061e35d42eb8e2d096a38cc26b8693103222ac437891b008208d42e68fa68d5b099c0f581f305a20ad415081330d6a1acc1e58407076322ac48489130ba224ec213860f0e9223cc47f878b07320ec234bc0110f920582150c2d106e20a82345c6470d162422323c6bd0d76248a2c5c58b121e1a8c485458b8d761aa449542b985a20f2c21481eb03e626f415c4505924e1aa448442b990de1af443442b58be20f2c18983110caa08b61058dd483d70b4400881eb045a0ad415c82bb02c108b611682b5840207ac46788d7027207cc186830f11a61a4435886990a7e233446c8d430c1e232c15a8f710a090ad60088e2b176108b61e582d1040204e40f98429119a234c35286b711b2445446a41eb87960b44100813903e607ac11684290bba19b4466861f054f236435288d2845b080409c81f311ae0c346a586371a3d07ae1e5840705a2080413482a705760ad4152814b11ae227c45988610b9a186c11681eb0dd61fbc3238201027207cc186830f11a6162c2c7879b100633ca153c2d104020dc415382a103e600440ac82670d210a9e1b882a687970b441e5837104021ab434b88d68d5b07cc31882010d2207cc09c86ad061a13a4318820106e2234c3588699119a236430788cb0dd20a8615a82a08dd308044698139061a162c282c1f3002214143cd88c70aa3143c0af45058022200c198815f0a0a23421e5c2d1061a07cc09c83cb09d206942a846ad861a0c3c6a186351a79183e188830f0c1d154618681f3027213a41b880110aa20c340f9813909d20dc400886ad04ce0a840b046ad83e618c4100869087970dc41e582d10d2f04e433882a785760a9a1e5c3cb0d0f080430ac69103e50f2e16883cb0265081e127830d06220c3c30a80ad079a141448088e7040e247a2c0c7b30b02148a33ec5d9078504ce09c8313061a04cc13385d710e612d42848925039e38cc3448b5a82670c3400880151ee222bc0af824f0cfa243484088f70266207404b90988cfb07cc35e892487970b4409c83710ce2175433586250576065a168c201027207cc414867d0d0e20e416886b50d5220ec41e85d50c3e19aa168c2d1104a1a1c7b8883885a320c434388390cfa08044148139061a0044188801503d208ac34b880101221ab441d86710baa09a41e5866b202620b4312883d0ba6393441382d10e811ab60f48687107219f41008829027207cc189830d062218c434e84e9107a0afc6a58e1d0c6a176464f807d10591a5e3438839040220a40f98e6b10761acc41b4687840220a434381f28cfb080441481f30cfa20e4343c6b9106d19f6100882903e619f441886bd106d19f610088290c0239ac4008425105a00540088093061a3dc484c88248c0307cc1b7830d00220c4400a883b08621abc41c89531ee217642a2c091079108060a082008563248c49386971249080609a82008553214440c892311e622ac04f823100fa1ba2117c6a112450806100822f0022005409d8091047e0aa416c8304855308fc10089a0845f080409c836f061a0c441178671085a0a6e2ef83c8845f07cc3b0820103fa04a409d822f002a0dbc09480d9053607ca100c1f306de00542a2820105520abc14c82b101ba04fc300462386de17645f2460182820a6e1b7830d085e039c41d86b1106108061b8829b0c02004400a8201058704ec048420186e207bc100425f94ea1952100c6010a8a080409c81f304be2224358814110fd097e65d82c3061a097c311858f0a862f24643883b04ba2692311c30d00222b646eb84a902c118061b882e88a8b0dc4300813505d204ec008801501220dc40f7836f002a151409480d88c030dbc00a82a9055e0a6415880dd027e151641b836f061a039c0a0842e827f07cc00880150122026409f89530ec1123e00885dd216d122e29f888088c3177c04c4445895238721bbc83b10721ab4418420f888a388a100c313061e080410784d102720c342c5891b026a20dc00a836f02520364701896b09ba139c48985d71c610b6e4898545124908364b38460840304e41b7830d0022005409a8129027605042c580d904020aa41588091085e039c41b420182720c342c5820d106e00541b780d9061a0804073c37701cd08360088371002a0ba4048420186de0dc421781ef853a065a09cc20d05b6)) (q (ReplayFast.packedGroup 6 0x23fc45f83990146077416382710e9a08243a087951c9a0f5c45583310d2638aa107c0e7026607cc107826104861c7c0f986b301960dc41b4830f09ea0a9c1448e2d0aed0a9e1b485b30a0615d2144c12711c509d64748919062e23e2130c1eb03e5083e0f981eb01ce083a121c30d0622176410386010785083e09981f30d660c4c18888370e3e225442882070c1e0b2447988ff0bde0294107891304ce175c4378e331c3a08cc0b381c3103222fc0ee82711c520bc2107c1f30d66032c18b88e3079a21bc7b8823302ce37344554207861a0c44213867c81cf07cc17680e70d2203840088015040e254c7b88098840f038400880152135039e0f982ed01ce1a42100c5090aa104e618b8904824f244c18b88f281cf049c7b880e104ea039c14481f30d6604e420888f28273038413a82ed09da325a093c1271ee204ce0f982ed0d21049e07081f305da049c13a8690824f07cc35980e7024d01e688688a300f22042093c8f300fe22aa073c30d0789032e0f9830d027204cc07080cb041e049c12180e704ea352c100892d0c6a327c1e286468403032c0f980e704c20c3409980e1048609d409382010d3a22bc1408207103a01e464982bf04ba119a103c0cb01ce00441288207208d098609980e10196039c1218275024e080409c81f3061a235c44f8d4b0c6a327c03c807f101a254c46440e7841e08040f980e704c20a8e15a82a685370a6c4d28bd701ca2ee214dcc9318fa03a45d24261841e08040f9825f856a2332073c0e70196175412181270be204cc070820106de0c4c18683111cd6109409590270416375c32a8625193a038400a836f01b20c343d286ad0dd2227403c880a81cf032c2ea82430266038409c8371061a0da4338866b04c2039a121c127019604cc0708011002a090a107c127019604cc0708011002a083c121c09912a60242107c2010486083c44f88d7019604cc070813903e60c4c186831104ea13a415f8e1d0bb2232420882b88487032c09980e102720dbc2ea861f12c619ac1059026841f032c09980e102720dbc1868011002a049c12189530862026412f813301c2004409380150196090c4a9809906de10c418688af11ee01fc64f840d121a083c2334243848604cc07080cb024e004400a809104ea04e4186825f84be352a13ac36f061a0c4421885d90791097e0998289061a1d246904243826603840938011002a0244100830d103a22bc03c828119260afc7118ddf1cda119a0f5c1eb124a1af448641eb8d661ad448441279ee2032e10081f30d2207ac09982a3024e230413783cb002a03841b780dd03e60c341d882b71b6e214c0658a9112c6090c2f082d0824f07ac1e58687024e097c0f185e112c507ae10081f30d22080446a83cb04ea04e40f9829b12c617742f088cf03d613cc26d861c824f0f2c09980e1061a004400a81270132177c5628962879708040f9871b11a607cc100871b131a07cc100871b12450b461868311169e0b42121c13301c20c4c18680110622005412184250caa22b404c88f500fe29da15bc13301c204e41868011002a19c41218425115a026447a807f19250a8e09980e1040204e40f98011002a0a8c38d83cb0a0a0adc312866d0afa026412f89228a0b07cc10082a30f510f2e2c587c4854708040f983130622387471182a307961c8c46a87d511ad0f2e09980e102720dbc1868011002a19b42ef8099085a19c46ef80e685470c441898e1d0c5604cc0708139061a004400a820f1b661a1c151857d0cce0f2a13ac20103e609d4348420f86de005406e820f01b10ade4d886af0d4624b213ac4d7040207cc28281eb03c617844b1871b024e263410081f303c617844b188d90d42233400a813301c20dbc09c866d01ba0c3423880e6824f04e43368133040207cc09382b70ce1049e0f185e112c600540708011024e236435088cd084a024c09e88cc824f078c2f08963002a03841b780dd061a0044351858b118a109404982b70dd2049c42b41eb8266038410081f30022005413a80990bbe1b9c21281eb061a23343508ac51592257446c46e78266038400880150132171e2ef830d06220f0a13ac133040204e4186831104be227c11885c704ea19c413486e70fb21d0c87c89c5119109d60f98139040204cc14d827511b21a844668425119201fc1868c9c85370c3456b88d30b1e2aa213ac61f0be603841b78313061a0c4400a86551bae177c464842d00fe36dc64980d904ea36cc459425f83e60c3418886a30d720a6c12f86ea8e9304cc070836f002a119c06e8ddf1c451bae099830d01ce04e4338813301c20dbc00a901a88cf0c34073425f826603841b7830d085a097c3758c93050209bc458889d08ce388a375c0e106de0c3400a86471b6e03646d986ad0dd2227403f88b68dd309bc4dd46ad908601fc424425f86de03842168313061a0c4400a866704be191c2f98db71c3a195406c8a9110a2032c45f464791f201fc458425f86260c341888a7704bd141609980e1040207cc189830d00220c4400a88d50762141421288f5048622b404c828100fe29dc53a86ac848707cc099820111aa0ec421288f501c204e41b78313061a0c4400a81e30cda0374460826f0c8e090c40d807b14ee1ab632a8c92848717840f18313061a0c441218655152629dc0718a3e8c8f038400880150c8e) (ReplayFast.packedGroup 6 0x146447285f911ce0b4434a86d30d8e231c4748233039e0b3416a856511c2158427181690e5e403216ac51911ca17e447382d10da6231c36388e9059a186443188e3039e08cc34a82d521be1d8c3f88e730cf622442b0843111c10b5647188630bf2239c28c88e505a21b4c46386c711d2186416686050cd6228426b81cf0d2a0a1c43e81530a2a10c416a88908cd708cc1688695061a0c442e6828321be369c3b384070e8a0f0c0f683ad11b517e628c88e511c61b340f986bd11d21a9c376451990c6238c2fc86eb0a32237c38f88e70e36238c34a86c318ae23a42b287d70cd6238238fc8df11c613e41b8863105a21aac50c853f0aaa1f7c38b871f0d96231c0e785968e3f238c47485650b3e23842b08d9a8dd71bac471871b83e61ae437646eb8dd61bb60a088c68dd71a54431823b11c613e41898311039e2aa437588e70bba1b0c47482cd0b8a1f8c71782f30e361d742de864d04d2177437688a102a6444443e826d11691c6e471837106d217d4821903f164a158447046ed84d21774135827f116a21f42a991108b8b17f42e2868911b51bae17686950bf2238c3188a190a161b5c3f18e2f08ce22d4315854511420a0c64046e9861a0c442f190dc8dcf23d4472831712291af62ea89630d6b082c5a0417386260c3c0b946b383c617842de46af84fe21e2356c61f0baa3d1a352c43711fd1a76837875c8d17063c45f42a38d16233446a86b711a5097e151825e8d37232c21b88d88d330f9443a46978022005441680930a4d1a4e00880151ded08be11786a50d3e242a117c22f12111a26186831113651a1e2ef89628acf1a7c35b890e8acb0c4c187859f099913ce2b284f3124d15962b2856712350f961f2843b107d19f611182170eb919b61af815e87cb10d421b83e510cd19ae3d985610a45179e18683110bce0f0a32ac8f70a7e23ca323c3c311d515ee2bd883a8c670dc42aa81530ab1188e46888a912360a0c86f461d82d2416230ac92511560a0c469460f89ce21b448d84f912390e9624683a48c0321cc29f886e8b3f0dc4008801306d200541878f0d1c1615ca2bdc011002600544bb853f106d1516189831103c6417a261c87b050621da246c48d0985142e2f885f30dad136e28589230a16246c26d89128a17167c26c84df1229141e285854489a30c4c187857a82e705cc28384d084230844110818c8bb30dbc1888369061e0f741f080b508a50f96188830f016a0f922cac11d08a5162e11e823511a916062e685c1115915f62058d788aeb0b8420445518ace405212ac61b058e09c412a40e781ce0b4446b420985a20824496454586e20c4c18685d70296156425a448b85b62224245888485b70b6c2a18541122d141649283710ab2221415088ab051a287227fc2d10d2a239445a88a104ee3e0a27ac4391205061e11d818689e7158c49044ed8ac2224a274c7e31c5e119a246c28304e222720c3c1871c722862233c233058e09c486f443189ae0b4434a8313061e36b427f855f11be1fdc33d4427858e09c417943db9226138c48842d585aa16521ebc3731cf10ad60d182b4854f086415342a388b20a8a1e6c01f12690f2e0838b8e8763174c87c43a1862243aa1ccc23321e50c0e03f830286631a9c4ef42fd87e63c0a144c02105110bc61c38e8285bb008c18d42d983561c92128c2511c290b3e1d082ce807b0e3401e42d18c62045a02fc01b00bd026e1be809a85730e3480342b78a3a1e1a03bd07b00ed0ad60108fd08563008477e42a784220f6a14cc3091d290a260d18fd484c30c2c3a9413f86260c3c8634139827223b208bc0e703e6045c09f88cd0d62234a09fc137022e039c14481db11920dbc4148431082204f441488c90022005440680932215045e0a0828904120dbc1888369061e045c10e821505be0b7416c826105fa243c462885708a6176c1f288b1120609dc85941178512092c182811706e20ba434b8288822f0a241258305055e441c09f862306de10bc14c81f304120a9c13480e7025204ec30885a7175610d415888bb0c36045a158c01506de03743588713115622fc4798e3f10a10a9e49386b1121d0a2630a826792f607ca121c141026a20c2104c1f30cee082412182b084c30dc41b7821f05b22ed2121c69f0d3224a2104c0cb03e60044104824303b609847b8828912b6245c18b826711cd0a260f9824303b61a6410480cb0022256c09388e304cf0f340af426191ee1a64479424384861a6434d890884872494352890c841f0cc447e420981ce07cc46b869911a5039e0f980e70cee1c7a103c8f7062e245a073c1f305da039c34841eb9c3a230a073c0e7125a07cc1898311061e081c13385d71c5a21cc70e891f03d6249411981cf02d2230c2f684e30c1e38cc0ee82c712022074051874d0e56061c34485090b65081e07380cb03e6245c0f5892503b623dc2e7831711ce16cc1e684d70a0621cc48f8233039e05a423b81830e5a160439541db861a0044188801512a617648408207048a1512099c01102bd039e0f981eb041e039c0998243041207cc35980cb06260c3c38f88f31226049c3078daf0b96238c47f891b079a17bc1cc84dd08ee3dc445581db12761d043a386ed0f3a18cc246420983e61acc176831306220c3c13385d71c5a38cc38f88f310de206448d860f1c3a172c11985ed02d2))))) (q (q (q (ReplayFast.packedGroup 6 0x20647228836848301fc11281e503fe22fc2f9861f0a8a22ac0b68187045609ac3e541ff830e01fc1b481ff0d7209020ffc1ff02da061c03f82250be6187c2a28369113e08c411b824183e608f63618396846f08ac10a861f061a1a54151868f1b6e110c21a8847119602943c788c9040b109413c41ff80fe08940e6c6c50399061e03f82251552248c0c381cd83e62aa42c7906e830f248c36288d5039e0734141407f86260c440c381e902de0504102807f03fe23d42f18e1d0dd20afa0ffc16d03fe08ae189830f09ae13f427284f7046e21ba0ffc18702de0504348820504d2287203fc20504d205b40c3816f02821a442e9824103fe235446984f70bd23e0c3ec83ad00fe1e143218599105222cc2a182a510f507fe0b6818702de050410282410d2207fc11e892283ff061c115816d02de0504102824104d21a440f4827f03fe13dc85e84310bd23e0c16582c70fb20eb403e807f0f0a16642a18255050e0b5415282c510450b560928844850f049442041ff8456174c13481ff10360a1c3b387650e8a1e140f683b1075a20e4321859911820a94133428785e60b2c092885283ff08ac2e9807d03fd09fe0b6818702de050410282410d22073c0e6827f0507221c0a5887084ff174c13484f70bd23e0c3ec83ad00fa01fc3c28643027a09564028801054a202a120c2690d22249449484f71f0601f409e881c840b05b40c3816f02821a441028255124a24a446b84f7046209044b8826b0fc6230c717818f1132071c16482f884ab05041208283051e04dc4144241861e34ac1a78b64840b061c0b7814106e2156410282551a660904133c9230a86221a12ac1e9051a130a120c16d030e05bc0a0869103d200440ac8313061e287426b84e509ee08de724891a840b249446b8889039a09fc67741b786de09020c3c36904ce0b4416a82670be6061c44f85450c5622cc0a984df08a213420c3c267036e22b413381b7115605b427b8186836f054c2f985450c56137c268828704e221e20c3c267030e0c4c1888205036e08dc222848c846f22ac1688695046e17042fe87d70eb233bc0e3888b031e0952102c8ab06e2156443b8543050e34ca0dbc2d10d2a08dc2e085fd036e052c42e41b791561f8c71787d70e6a0c4c18781cf08ce22740c7888b02ce0b240db8dab0abe1334311418784ce0b4434a816d061e09a427f88ab0b02227c45684f7046e17f43f18e2f0a0e104442e81cf21be08140c3834f1a0910461688695115613dc11b85fd0fb21e14189831109d2186c44e8e1d0bc6228c288826905a21a541b885990822209415285591b15141e455816d115a13dc13483130622141c274861b088a2272274c26905a21a5427485118a86052c43b425584aa2272283c8ad11560b4434a8313061e217428b81cf1b5e10c444544ff84d2134427f44e98b8208dc2db85fc89a30b442f985450cfe1a54189830f1b5e133426884d709d2234c491889510de070c21844e985a217cc2a2867f09a20c3c1898daf0c56141c4478897111a216c2748a188a0f0b442f985450cfe134428381c7038a2182283c30f06260b442f985450cfe133426b84d502c6134431586170d2a141c46a894310c1141e16886950862230443882330eb6054c44344318b8208dc88985fc84cf17cc189830f124a24a4457854504ce039c34888d70cfe08dc218826909fe36bc268889910e6071c7098e3d18a110c621884ff82a6137e2f2837106260c342ac84b5029e145a218c5f30a8a235c31588c3124a0c4c1878daf1132071c0a9845119dd099e133836905ab1b2c1cb42418bc62f9211ec5e90fb21d0c49d42258bba258a0b7c369072d05b61b4839705aa10c4472816f02da08dc11e88c70276203a0b6c6ed11ca238c474869f03e6137c17686d70b8a1f5c3f187b30eb238bc27f8507116a0794312816d044a22820b6c507116a189413488e906e200440098369002a0a0413f897310fa10a40c78ef90af2224446f84d102da2382112c8e311ca137c18983110bc209040a385bd10fa053c112821f039a2d54559450784d609b4450814710f913fe166869f05e6071c0e6889110fa063c84388b489bf0c4c18784d709be3924470416f91c60b5421888e50e361b2c463837106260da418784ff0a0e392412688e102de137c2bb8891038e158c68c450791c60b5421888e50e361b0c47386cb118e170411b869509ae17f428385110fbe1c5c0a5887d039a165a288c543029621f2283c8e50b8208dc26b85fd0fbe1c5c28388e289ff10c447288e305aa1c6c36588c7046e1b0c47385c10d2a203c28888db0a32135c2fe87df0e2e13fc283c8df0a7e141a27fc43111ca238c38d86c311ce170436588c7046e1a5426b85fd0fc638bc3ec87850fae1d6422c83130622178c70e88b50c3609c43218427058e398c7e4856d0e4221f40a984fe8a33239c2e088e306e20c4c186830f1c92238426f85fd0fbe1e7428c88df1312381228cc30f06263924470853f1b49144640788c711ce1a5447288e306e21b943ef87d90e2e1d0c80588a1029e237c2aa853f0a0e13ac6c5450791c60c4c18784d70a2236bc26888910abe071c2c94431886223a436382d10d7a239a218c2d5049e10c447384e38d9a3752218c36906e20b5409f86770ae6238c47085610c62141c46f85550a7e364216ac8e310c6) (q (ReplayFast.packedGroup 6 0x27c37280dd106e18fc1508832822f04d41b78015025203646d980110276024c0a086c903fa045c0c441c7813a01fc0e389971675071e1b8807f06de264c2aa8135002a04a406c80110276024c0a0842b05da1d840f9830102a6149c75581bf9002027c06e418986de005406c842b11ee20ec461890d10aa38fc457409d80fe082404e86d302670e54102410b86e2092204ec369013a0e5a06ec839100220b40e8882481730f6c43540b580220054745409d80fe0dbc215834b04120dbc008801502760c0409a8129012603642938697103e194c41e85eb1075025e09a809280ff04cc34a80dd040a0e541a58313061a00441888015061e01fc2df85df0bba178432c80b90bb20f841ee80ad0d8a027410e8221016a10d4342809709aa136c15481bd021620444068807038e425a085c58b021622943c6866e8217117c3d087db0e2a3e3406088f500fa22b205cc07f0bc2177c0f780dd040a0e5409986590cb617742d385ad0b4a0c3418781bf06ba095400a8011012e057c0b98189017208344008811102a20344098303101102e61b783130622004c00a8123021602e406f82630c11083600a8011012e0dbc0a182eb1d86027403685270d2e1e3441241ef81ba08141ca807f0bbe04cc32c865b0bc21a54186830f06ba06fc26b825506de004400a8125025e036404c8db30a4e20e4414882504de287203fc0dd040a0e540df825512c60374102807f03de0d2c008820d0902143481d819b1a2e291a106ca21061e2b7c0088f0b1d3605ec0cd8e5b148d07be18782170022004c00a815b1c16136c57d41bf81ba08141ca836f02661b141b485d9089a0d2c187813502520c04221824119be2ff46b38d0918c634bc0ce80e9057a194a099c0dd040a0e541b7831106d20c3c0f982a3045e187c5d5813312c608641f08129089d04ce0df80dd040a0e540f982a3045e0b7c3338132837f0374102839503e60a8c03f83710ce224e40f7415b86260c341a441339cba123a06ecbc301ba11141b88d0081bb06fc3668369072e01fc88a85d506de1764226820d203204cc06e8cef1a5e07a434d869902b6073c49341e9921223340e7886882b70f9434d8437039e23fa06ec36f002a111406e85d506d20e5c80c85d9089a0d2c0ad883d0ca60bcc732882e82b7056c66e80e917f5056e07680f5177904ce2ea81bf0d9a0da41cb9019041a0dbc03f91150bb21134228834b0c620dc4070813303d2056c1af819b0a0615cc10f822d1b0a048c120422d86de0da42ec844d049e13ec116851d0a72361c48486a5124d093e1838bfb18062f345fe83e906fe160c3ff8ed6845b0dbc1b485d9089a0c1c0268023084639f437f86f70ebe0a541168d0f1a123354683422d86de0da42ec844d039e160c434887507ca361a10fcd331a6a2f64677851d0b06008c73e420d8baa01fc0df86cd06d20e5c22880110c9a0a0410586130a1e3c2a0dfc5d500fe0da4338860d037e14240edc471072d06fe2ea8611049e3dc4099407f86e201fc1ca82050baa1b3422281f303b606fc4b1820d04960ec42a98196841b01fc1ca84e3040906fe03f8395040a1b34116407f843e187c03f86b5050101fe12f81f3043e187c2f981ff06e20dbc1898369002a01fc1a582a305be06fc34382251ec2199472e8135027604a410683050d26036415485270ca61adc41c41bf83ca082c0df830484bf087c30f85f303fe0c4c18886c50cba195c3ae8e1d0b8e097c13982b31bea0aec13788c88567004400a896d025e026212fc65f0565087e12f864b0cae11ec140820b0c26097c23d84450cfa0da41cb821f06e2140c2b98a0a88f70da412f865f0cba0dbc12a85d9089a12343ae847b15ed12362e3830d002204ec09a844320fe37d434b447b8252090212fc1f3045e097c0f944678a6e1a72228c313061a142425a444583ca1894140425f9786097a221c36f002a326c06e80d90c4a04a412a82818be217546eb427384e622cc357889c84df0a04412826f11390a06140826b104d0aee2f9836f002a0aec09b810b024604d435680df054607943ae81f288770dbc1b48681089910c64348867087220fa208c92511ae073c43943b182da11ec09386a704e90be61508aa485e7208441481cf106d087e10f82150eb90ace55e8abf0eb9099e39987e30c0507160e281cf111d08ae1338928840b0acc03f822b04090b56413882d10760eb432142c59a060afe1a78b5e845701fc159822b08ea0952159c07f03e61dcc0a0822e854b06cc143c0231efd0a0e187900884ff0da413cc475072d08be117892b0ace249a12ac2a30db607ca120c23d121e13d442b423d847a213421b884a847b10ec22088fa846f0dbc1b485d9089908ae1b486d1072d081636a81410dad0736300886a80ff0da41cb807f08ea04e20c3c46f078504e60a080e680ff0c340b7807f040a1a1a03fc16f0d8607cc09c807f02da049c35c86e6827317cc30f81ff00fe05b40c38139114e227c18b88a304561b140e681f284571a1c186820483ff0c4c18886b2839b22ac35b88a4830f01fc49186e711aa0734343413980fe05b40c38687024e11ec36281f30d6e050409c418784620da411e8215041607940b6837103e608dc4c3830480ff17cc0b6807f0c3e08942a2820b042a061c11581ff115608c412088d30d8a0c1409d82b304d2) (ReplayFast.packedGroup 6 0x37463380e11f463002054c31300fe01b407381c70266181418880a30db23874020837101261554285836f061a0da41e183c9011e27f405a8d328147010403f837101261554186830f072a01c40b640898082071c03f806d01ce04cc302837101261554285836f06260c341888369061e043404480a30db2387405483dd015a031c439885f086221941388b2307860f244fe8d32815b02b405480a3008201fc03683710126155446684391b09031e05680a9014605bc1a58089008201fc03683710126155406381c903d2347421c8c10818f08cc05680a501520c4c03f806d01ce071c09986050622028c36c8e1d02de140c020850b0d2a2aa46eb8617018e077408a8271025e109c2e48bde825f0b2c049807f00da039c34a8e0f12210456165807f00da039c34a8e0f123d031e16580a506e2024c03f855500da039c34a88bb117a10e45908e0e815b071c03f806d01ce04cc188830f01520f74189860501461b6470e809311fe232c480886711fa22e40e782cb04661902054c06d00fe039c05186d9021a071c09986050a160dbc1888369061e113c34083e10432375a051c07f00da039c09986c70112043402081c70c0a0dc4049855506de0c34188836901460f3c22b8d850882061c47c40a3838e01fc03680e7026618141868311061e11a423783dd0c8d022603f806d01ce024c188830f0112028c234839507ba05b418b88fc814702241d3807f06de10ac03680e70db201040e381330c0a0dc404985550a160c441878d7d1606375c34083dd1202102c47d4089821a01040e3807f00da039c099860506e2024c2aa869506de0c4c1888369002a0f3c0528b01011205bc36c844f0a0638746c280df086210e467188cd03d2241c08a8e0e81130f3c1d3810d008201fc03680e702660dc4049855506de0da436384571b0a11041ca8274808301fc03680e70d2a0c441878041015a02241068655062e05b41ca812f024a0374051853f11fe21443c88908814701fc03680e7038e04cc305850b061a0104044836f041a195418b816d072a10ac0548011018e04bc83f86d90c0a375c341822702c6028c26b869511ae10440f58b5881530104044830f038e01fc03680e702660c4405686050a16024c34a82190152375c0c4891711fa213c47781cd072a1b1c2ff8274839b024c47788fd00fe245c03680e706de241421d842b087215f2044c1c700fe01b407381330c0a0dbc186831107860f240448f84831301fc03680e7038e04cc302850b043201040548221043a0c441b78313002a195418b816d072a1b6470e80df018a01fc1b7816d072a10ac09789a703dd010603f81c700da039c09986050a160c44187804107ba0f8410c8dd70d0211a436c40a3812601fc0e6404180fe071c03680e70266181426b804111ae21cc208881d120208cc2f780a30312060c39881eb154e1d3a0f5c31306220b3416381eb12590626036807f082221cc09981c702d2247c28182088083024c03f848b038e01b407381330c0a182c186831106d2062410684890c02120c29f88d311fe17bc051821f03fa08b40c2804102d2246c281816d205a0f0c093418586260c4416682c7124e387445f4041814617bc03688d3047201fc07381c70266181426b850b0d2a1ca43a787570e4e1e843db87310e86061449d8041115605b40f185031bae246c1ca8617098224242d183d108bd08b60ee868a843f01b44698239012601fc24581c709ae087c44a816705920e643958aa70e99087e03688d30472071c09984d7154e0824281891b02d2060c395874d058e1a2a106c09300fe0b6c03688cf122621ac0e782090696345c5e64209861e0b140b641fd80da07140f9c1c3112907be049807f0af502e605c84dd123613bc43641c78126004433681328273024c47883171221024e049813300fe01b4073850904fd04ce03f806d01ce08141ca86dc822f21bc30e891a816b01b403f83a4813b0dc42ac82f881270c3c049900902d9024e03f806d01ce0e5436e85d702ee1142036c07f012601b41b7830d0022005404e8135085e0b0c1e2409d86de0aac21785e6812701b4639813280db050405a809309ae027416f85f300fe0dbc3b08139026a037408b81e3047e071c47b88f511da20b42e085fb0fb21f843c287a3133a117445b84350c560a5c7a68ed500da181a0e3c09d012602d403f836f08561d840f9813b012e04d406e81171952135c1898311075e071c41d8839106e104c3ec863f0f0a20cc2f28e1d1c6e09a416a41c78ec201ec40d8819082620743ec8785103607cc18983110b9618fc40b899d0bca38744054117826a027409d807f022e071a0e8c1d11059045e134809706de10ac00a812901b236cc08b8ca903a301e4400807d1049071e09a813b012e02d403f876103e60dbc21582ed0602325c03c8712812f004400a80968313206429f8816827302d403f876103e60dbc04e8371002a04d4094830101b23b8a08bc8f7105a09f445b40b5813a01fc36482d111ee2cec09c813b026a3e2c05a811681bb037447b883b081a243206ec40f11ba20b2049c07f06de004400a8141027604d4215809301ba0c0416888f7022f207441d890d00f62a0a06ec13506de005409480d9002204ec049807f028210ac0e3809d05da045c293869706ee090c755883b100220e43fa840b03e6))) (q (q (ReplayFast.packedGroup 6 0x440098015061e1334705867f042e375c04e842b026a037404c8c9f027601e2056c09106e2022402080cb0aaa18cc04b86cb0be60dbc189830d061e2b4405684cd0cfe375c04e842b1aa204d406e40ad811218cc036891f115202b41478135106902b6036891d0082032c34a8089012218cc45489710fb21e143a18231123e1704365890712360dc42aa80970ab214dc186910f1a4607b447882af00e606da04bc0890a6e01b4054804101961a54189831109ae12842808e1d123a247c45488bd0c3609dc7e040918152010406c80ca811301b405480ad01ce022428681731236220c4888541029d022607380ad00da02a4020830d002202d42808089123621b444181cb018e150c48f8159012204ec1568097154601fa048c0ad016a022403680e701521404441891b10da031c2a1891f0022056409c8225124217740e5891d11a2024434488f114fa0a141368835117a10a488840c78152140448d8883039601041868cfc816b24dc056c0ad00820c345f140ad80820c341878d3b033602b4186804116d902b6054839500da0d2c02080cb06de0c3401a8e970dee1de44ca89cb06720de41e780b51e623532048c1e30082032c0e386dc80db01b44d6809103c612dc02080cb061a01b4056875d15aa129406381470a250246036810b0146024402080cb02da1d7409a8fb4821726b4036c041061a01b46a5409180da026404840ad822a049c0a584e6813302a4020830d0022005404c83951a960104065836f061a0c4404e83c30cba10ba048c06d00820c340738091194601041868371019629d453b875d04910246186806d0082352c1868311012201e41e4809d86e2177c2f1855480f301e40e840918082032c05483950216192c32b82e302763ed46eb406d896e14dc0998091124601b444281530296139c4378169013a22ac02080cb0d2a25c43ef87310fae1fc43d984810952287408b81310c62153c3e1873f02b6234c056826b0d15056e25b804101961a5417686c503aa249c27985510b3a12fa098c8ab0152010406583130622249413b88bf1c3a03661ca86d4813b22ac02080cb0d2a25c43ec874306260c340ad8e05124a23cc50e85bb0c2a0a3c40c8131106d024609980a9061a0c3c048850d06b9024609984b701220274020830d158a089204ec04106e20c341b4857301b10246273813300da02a402080cb061a02444438889013a21640448a1902d208ec3ef87310306160c0b18e551a990246054804101960e5436e83010082032c05483950dba054c09d809081b306246a6409181520e5402080cb0d2a0dbc1868011002a04a409a80d901220a6c0db81bf103d04ce0c3811500da010406586951246244c44284770b860714437813318ad071e2f0896304a907162e1804101961a540a388ab026625c20c3c041061a061c0c4c58319e9061e07384b70a2605ec020830d1a9a2db4186830f008234ec054834b06e20da46298be302df006c6d1407f8082032c18683110bbe01fc1e1416d80820c34562416380820dc418683690f7d04fe054804101960e547da406d833601b4063813f05b6053e18680411a9504fe036819b018e04fc0cd804106e20c34008816115463c040ff413f83360104186801102c204e454b4133927a124208ac4b709b5031e1b8855680db066c1b880c70ab2031c036817b03360104065830d00220c4432584e72076129456a89b4818f01b40bd819b154a04cc08a8139018e066c02080cb06e20ba4285413983360dc47f441338266066c036817b011212dc02080cb06e20c4c186831106d2248c0e58139044a15cc495856115b6193c693413980820c3409c4133833601b4020830d04d2045449181cb026604e61158cfc8267066c1348115124601b40bd8aa5011212dc0208371061a0da411285731256158456d8f010a890456036811502d2010406586950476099c020830d152e060a044c011207501b60cd80a900820c34008811500da2b44286903a80db01b40998115033602a402080cb0d2a0c34044850d029e356c11585050a8633ec457819f14390226036886f026621cc2a180891a6601041868ad90336031c552408980820c34437813310e6150c56c819b05f202a4065831306220a3413d885d10be179470e8e55011221d2099c19b096e02a40208371061a00441b4815b0bba143481d886f044a15cc43a856115b6105a036c115033602a402080cb06e20c342ac806d0a1a2b4456a875c80db0dc40cd855920da21bc25b804101960dc41868369044a1d742b9806d10e904be02080cb0cbe0c3455b8ab90eb9049e26b804101960dc4189830d06220da427385590bba197c0a781272086167c3ae86c51c3a09cc55b41278082032c33e84d710561d74105818c822b135c073c5b30151031e29a8544816b0c340208d46815b07140f988d2815305bc051c04108ea032a049c4f3112a13cc276889a811315846b0407f8c9a375a036c56115b501060208371012601fc2aa806d01ce0c341888369061e02240b6820502de0a0c09f86c708d211bc302857300e20f741e18139024e081c13a85610a7e083c6b64089872a0104049807f00da039c187816f0dba310c28789688083071c051807f00da039c09986050db20224020837101261554285836f061e35ac5818b7f1bae02a400f80350d0210ac6c28d7d06f2) (ReplayFast.packedGroup 6 0x28a14bc4730cc21f42148ceb71e2505a62988ee4806f0d9c7b540018342160c28e81b307061eec0008ddd0fce1fac03081d30ad205a43f2803705ae3d12147c38d005b00b4097428d8e1a0482142c02303423c3c4c842838ce63844259832c848712b42aa41418282090a140d0d51d2d084e31c8212848b275412282810d761aa45034281848a27544ee86a113b109fe07c8e5084fb03e406d427b86e60fdc1fa89b50aa909de29581a70ab109d670b82738aea433a138c36b215908b60ce822c83db067c0f6406d87e601b2127c5b5049d09be2528a0c812317dc048426d87160a9a135c04d0531099e24e847e84cb12548704263929a3a0212fc5ef0765001e027800684ab0d441f1424f8b5e0992111c5ed056d0486027878880230044090421381ea25f20c6c21304460632124c68508da1b6a122c9d513ee27cc35189d28437086c12284f90de509164ba84ef12dd090e4ed89e3140a0cc435589e0848300bc1c08fd30e06374a11fc02f012508de11b8fd2847b0eec87e423b8e6e02b211cc5d70c25030e07589472041019e01381f70206030c033412b880604ac70342378e061e7a119c0211f8d08c62aa8c7b085508be67587110f66386c29183d4845b03d4148422b80f6267a063c113018d08a629284b11eb108961028f80843f3efc06e40ad8b2202b210dc94f129613ac4a8420f8416085c0c6903a841b007c66c831a8413086c7138dfe840f12c46f042058a4a06ac764420196a603ac3a541ff8346068467741fd894a3bea0f9c0ef19dd07be0cd8dfc83db18dc76841eb830e34ca0f4c069002d078629a8efb215e005a0efc9990dde3b320eecd2f183e34e461741d789020b720e8cfb11349073e03180ca839b18f48338a34839703d482841c98a621f0209fc0391b861de46e9813f1f95071e37c805e838b109483841bf8dde0f32065c039019506de3b68f5483530f9c06e41899eca27ea0c3c5310f690616743808d02bd060e1fc80e482ef14ac0d4904a82e70fe4097416d87e604ba0b1c5310215053e298838f01ce053a0adc5ed0bde0cca0a9c38f208a3a4a0a7c38f2086378c06e414b80a23f720a3c38f01cd04fe08681ad1e3904e625384971de604ba008c0111e5902c600880b082670044849413180223e82097c0111d41049e0088f96822f004473f411580221882085c0111ff5039e0088fba81cb00446f240dd80220dd200bc011002d03661fa83f7136a2aea066c01120f1032e3d78f5a813714c404d40c78e12033a05cc0e5019902d61fa83b512f102b617781d68153173c79340a381ea3bfa04ec0f7192102662958198812f077c0f086de8127044c1c080eb1f4502462f18ece811f007c18e4089876a10b203fc0111dbe42ec3474079846a38a43e6406d80220e1c23183751d7e3a4c7e2404184ba066200ac38506aa0d0c5ed834080273b841c381e6802300442df80130152010418680150a6e11440448079012602642b2859f00da244c48c89110ac235742c687fc80db022403c8041012602642cf801500220c342428ad11aba01b42c18cfa80f300442df80a90026005429b845106de0c34188807907920f0c048807f072a023a048c0110b7e02a400980150a6e114403c848b011217c4020837106de0c341b485c90b9a18ec4898919114e078c1228dd70f5a18bc2b98911053e15846934089802216fc0548013002a14dc228804101960dbc18683110d8e1b0403c83c90786023c03f85c90b9a229a03cc01100f2245c2e788f680f300442e5807880ff004448b85d1115d01e62e488ee802b004c054804101960dc41b4801501121b045ce859e802b0104189830d061e01fc04480930132133400a8078811301fc1b88555029d01fe05480110b7e004c22881770026010406586cf011101b600880130be217242e7892500fe23ca00ac01301520c34187850f06b90046009804101960c3400880150d821b3c044809311b2234c46780990aca167c468856109b2357200ac011002617c4054804101960dc418680e70a1218142818555158a352c6eb80151a9a025c46986d30d92024411b85d9124e1a946a3401181520044114823300da16cc00980a900820dc418685090a1e155443586011a9501b600985d501260264309401180da004c1768093013202242ea801106be37e40af40998336010406580130d9a1b0431885f101520dc4186830706d2140c56282370ae61d741408d471a9a352c326837f1a8a0fa46298cf5009e3b5a049c013088a112a044c0130baa11142f880a90082032c228864b025e154c0ff827280db01b40f180130be2176c6eb80a90082032c1b8836f061a0c3c04485090a06155469d8ac3158e352c00a848b1a9a025c04c8d470d022604049409986220c3c21a83dd03c6004c2f885db1bae185c48d818511fe12f425d83d107a5025e020830d03110246484890d0a7e2412044c35f002501b603680e680f302e46a4406d802602a40088200802b0104065837106d242d2009c0150026010406580a30db9005600980890082032c29b906f027e1d72009c0890082032c00980150bea119a00ac0410196004c362806d12420224368846700820dbc18683690bee3a4c56681290479004e04483710ab2155405680130296183a009c09106e2022402080cb0aaa18cc04b86cb0be614dc1b78313061a)) (q (ReplayFast.packedGroup 6 0x6047e6413d871211c47f683bb0a5a08f209bd09d16d600342628359071204f409b803687b70f643bb801f005e011c37886f907b63a5a1eac70d07a90f6e0cd892f05890f6600f87010dea3a5c7e9819b20b60b1216dc01f005e1c0437a8e97049a407c023819b02f6280c645818705b50f5600f802f0e021bd474b824d008e066c74e817b140606b47b98c8c87a726641b990a683d703d40f543d1804e019c154c1a513de0aa20f8c1f105510f2e78c909e8787006c71a81811dd63f4a1a0c389098a0d641a0857315ca111a1dfc2dd076f066c1db43bb87f20372125d03d06aa0ddc16785250712410c73b83bd09363bcc215865d077507be292865d08de15640f7843284870e74121414f8416053a11cc3890a4a15cc2aa86d90daa14041258238838b0e242928247038a3b1a1ddc25704123ff215cc3590571090e4ab8243078d0ede2408de0876b3b845758e6c8767118c1f98ec113d5027e08a809e876300a41ad90e31e0a0c9a1d2c7cf030e07fa0b9c38902e50ce6070833886ef00a46924311870e0c42170cb572191079e6ce802b070a0d54110897f2206079a156c401080626d47f742979d963b9a0acc38701cd02ce1c383a11999029e6ce83770441021e013852b034e102470b8f9505c23c240ac81bd061a05d47838087002d021623a83011f6a029c15683cb052e021473783730a06142405941d584a634020e9c1b30a3a160c3f3854b03a607548028e6113550e6e252852b1eb10bae29580e706220e6a132c3870a56069c8348f8107420992141c2eb09323bea003c383000d027e015828280f3027c03c4077a0f601da04acdf701290e6e0d3876884e30dcc13843998712166a0bcd10302f10996132855687173bec7c0424d83fe3a5a0c2d08b049a0612004c0eb001242121bbcd9d00560d5400a897f1dce0f6425983c686eb391c2ab42d581620b521b7c4751d8d0da65b08b871452289c02a42cf895a0f0478a40959c5636a404a422793221bfc37b87c71b860e0c3f3800700c219dc11382ce84db007c1a983be844f04344f54221870a0d54773802b002a25fc24f839b07be08842678ae483f709b4113415f83f6057a1afc46f13d90d260d987eb1f723c42123c35b09460c920bbcbfb00db0d240368471069636741af811f96662f8c1a78bf080db2e5c1a48177166601b408f8bcd1fca2f8c01384a5003e0fec872411f87060414238836f179a3c7c383877d023e0ddc8118c01073236745f1411f88e24402036c34902ee0414238855f07e60e1c7468e6d076e01b4847839706b2091c1f0821d023e38644f54247848e113a036c34902ee3a341db8105211a2ccc23883a506ea01b41b44375869211c41c5436997f20da45f0406d870e0fcc1ba8a5300d90e96554806c86ef2fe41b48d9d17c10dbe1b78d9d17cd05de5cb847102ee44045f8417796660ddc5e68f1f0e0e1df45d4801d21ca05ec6ce8be317fa2924523838312c2408c25b8399180212940bb851507263e021cccf1f0e161f1c146843d0fcd0dde2388387179a0ddc5f8838b86b23ca21bbc3f306ea039460043758b0614740d980390fd615ac38386770efa24c4226436f97a20da4608434997f60d241b78bfe86d3007c78f87050ede0da4146436f86de0d2c73d837197c60d4c599436f88e20dbc5e68b9706e22ccc0c0801f21c90dc68508be286df0dc41ba8a3114662c9c5ca8f99003e0dba1bacb291662290c520818121ca007c3f98be086e32aa45c88a3d17962cb44e787810e1a1fcc6e38bc9035a15c470b8bd486df1fcc5c94333890e0cca1b4c3e71f850d261a4834b08e22ccc5ff835117e20d7e1c2839686932ffc5cb8b3317520c3c5e64333861214741998dea8687041419ccee1076e01b2199c7750eda11543a8854707ce3f8a123c24708990cc61f9838701c909d613a8f08865b26dc677432ba0c22d12165c2cb01210b3e5178b3f145a0a8c5a540079b86001a025c631009502261ef82cf01110c4e1d389f886230ffc06e430f8302007487242ef898a0e3449f8ae507bd0aee17782ba861b102470b80e505c23d9a183cba9075a2fea181cd7f142a32c217cc0e916a50bce12886dc85db03d47a442eb8a6a3bec0358ea88467068c11942e99cb210ba171c3bd21210b7e765815c8523131c76583c105223c6216dc40716ce2e8215bc46d056d0b5e0158e170962069c265815c85ab0ee41ef42d187723eb2160c0f90581028e0d180a2859b1ed41b980fc8013002437b42cb8716039a0e6c0f5033a015c37f86fd08aa379c0e642c78c7a1bfc37e84551bce419c76e41cd81ea3d8c19581cc8547000415142c5833a068469942c3873610aa02ac1a10002015215ec19d1929000637f80010ded0aee0ce802101de2caa154c6071d3909fe24382a8825b03c431a8f1705621bf41b28fea80ef069408383f91ef2097413f87b500ee14cc0968fc4856f047479942b3861240841f7870102410a162c6848705090a661858298827f0df409f42af84ea3da2156c36b07950aae2bf89ae8553354c21142a786963d22000c73d0f8e370c00042a383423f6a150c9450dee138210cc219042e00fc08b429f86960532146c309051a3c7a01bc34115ca00da14cc28d0fd5001e14c800685371bdc37e90011bce14ec68a42998fce10fc03041e180560782051c0f51372) (ReplayFast.packedGroup 6 0xe2429280b9008a01ec6bc81a9015901ee6df8171005e14941c4904315da341c66e80dd00fa063c6b28341055a35ec0cd81811ab23cec03d8b8a80fb0e24292834b06a6403c13c82b91af5011605e80b9003e00bc00683890a4a0eec4d2901f0dfe1bdc37d875f1b86429c734847103b60f941a58b8b09f61f4c022848100fa37842aa819b0c62070c68481e10302360a0e1c9a51b7e3dcc6608ccb03860a520c7c3890a4a268c0c786f70eda08ac80f40b9817a00341c4852501720e242928bfd17f60c1c1f4818b17e22f340a88bff068204ba05cc3bb07ca2f645fe80b91779063e1c48525031d02f605e8b46836f41044d1819b0eda075c6f040bd801a02f40aa834b166628540668b78817b003459980bd16f22dec0b8c3e9015b0eb450a80ad206902f61c485250776269480f86f71b822d4c7bd8b7a815b1164278403b819a00360068d4b007600340b880bd19ea38d40d086ff0e7a059c6a4858d03020f0c6f8834b035a275c2988d4f015a02ac68f416799ea38d437b846b02ce427469d4167871e14c40b1c4f1134502f60068be2812f0d440ef40799c6a06840c0858d1db61bdc37d8df11b8639a40d78ce900f2010a01dc00d193a00ec0068171005e00746a38d4917c636fc66881731a8a409407886ff0dee1bec3af8dc31cd23dcc0d68cf5034206042c680430a6201040cc8d1f04a618f4163807d052500ee0068c9d001a05c40178d4707120e045f18dbf19a205cc6a2902501e20fa437b8ba71b861de47b981ad0a62397c02085771a76347c25b8f25014500360068caf012e00ec0068171003e00bc2358d8b06a6300450a8d7d1a1a0fcc0c08faf20ed025e0068caf007600342358c0102ce28546be904d213a35aa01dc00d195e00ec0068171180236146df8d8b19c60d4c50a8d7d1a1a11c47f683a702a100f60c0815117160e9c7f689a4807700346578389001a0c240b8803d160636145838dbf19c605cc6be90251cea28541f486f709020d2c0389001098a2dac7c7851b007500f6600800d82e2003401e81ed08d6007c5d48c8913221bdc04b909d1949025e1c7834f07a500f60068171012e00f405e8d0b02c635ec1d68a15025a0d2c4eb8d8e817b0d4c3e78f9b03a207fa01ec03d012f003404b80bd02db28540b3c34b02a902f604b800d02e202f40adc35902a902f605e834f014a413450a8d06828b12242418188812f00341c7817108d6058c5fd8097213a2fc205ec38f02da359204bc34f1eaa1db43bc8335079e0df40ad87770dea007c017804f0612025c6e183ad086a3f2c6e383cd1fa602f481b8111021e059c05f80630a3e1d3c0a28a78817b3f2c6e38f9d017a3f4a006c00d195600340b881b703db32246e58cac836f0e04006838902e2007c0db8c891322068437b816b035a14c472b90a7194906de0068ba88313106c20c845f07da0fac3aa400d836e00340c483ad142a0d2c684812d21523622096c1a10259062600681891af106fe6e58d82836f00345fe418fa14e06fa006c18902e200346df8793031e06c46898cc306a60e920c7c00d02e21e4c1c081891a0e0684052816b2162063a0d8cdcb1af50036006803d82e22f346e58bfe801b05c40c48bfb07d20e245238a4903162fc429884c516d60d6401e82ef05722b946ff800d0b5616d423a8263055219ca0c5c34f061606da0c4c171003e06240c58c8913221bdc6e18cab0f3e05cc63f418b82e206240c58dcb014a11c40d88d8303c342746b341b188e2007c4c886f71b861bfc3af80a50342372c6df82811ee606b40d88173134a0c841478ced1d323a7412981ed199d06c684e818e831705c40c4818b1b7e34220c5c471031605cc4d28cc506a63e6a0c5c4d7213a40f46608aab154e340c1a583f91f5e017a052c01f13221bec73486f70ef2370c0d0802f009e0df41438fcb066a06c40d780a5003e0c2404b877903420d3c72d8df31a3a056c66d817f0fd906265d48171179a06246e58bff07122fc41ac81da831305c45fe818b069e0df400f80630f3e044c065870520aa27320b8cb6d16fe0624599817116be2dd401189910dfe1d7c0d08287035a058c5bc8e991d3a07241298b65045a2e0a0b8cb3316be2d1c0b88b7a839f3d6c6a3418f834244241848a7319ae05cc6b280f1031d06d64d281cf19c506ae1848d07212e342407881aa831f0eb40c78e74835739d4812818f87d20a6a0c5c17317790626599818916d904b62c7812c83130e345bf8b5f144a2d1c510817116f614c40858b791cea2854240848706962df401e84c51f1e37fc0c581fa82e3442437e8de70dee37047bd8b5302e6061c5bc8fa516c905562358f28827712dc13340d988e219a40d59075020e3e2c7f085b101b1019e0338f0903c205c401f41358052427c16a801480ff0e2429284a300fd04960668525071203742358f2920861a1412482391e1a0bfc09a813b02aa062206bc18f1c4606d2062c125018a16e406b40e58ca2198c32e83890a4a410c2a980e507ea09c423e85bd004e083a08bd03d06ba0f8c08b41558bbe38920a7cf2921e20d7434282390732195c264814f0c25035e5ab81e501ad01fe12b820900fd045e7ff85250aaa05541c4904301ba09ec138833f022d0f96238907d0cd2041c7f0855507ea2f1a1f1c38900590c2e1be830b009e1d4428d89a287bb)))) (q (q (ReplayFast.packedGroup 6 0x1f409b80f715f6025200fc00b00e204dc5998bfd17fe0dc404e8bbd02260e0400f814d03022f3204ec00b00e201f4523809981ee02567b78401080601a41c685252086009c16989b516ae15542f0846080b701c41c6807d0a4a410c005810508e205cc02d81db069602740f78449012a045c328866301ca37840cd80d71a3a0e9c21683f504e213242de809904160854589856f060a091204ecbcd16662ff45de8bff0302007c11b407d80e200140058c0116fe04dc03dcd8b06a601ec686404b898a012a02dc3591dde0ae2025c9a907310016038838d001601cc0548023029606844c886ff0dee1cf46e18dc10146001469c846b00fa14c408580c101d60fbc0ec809d01721a140e48573035a016c5be82850b1a012a02dc68500b6275c086833d0f55027601189910dfa379c37b8dc30dfe11540d0858f0c6a3cac142898b08322df457e8317023e2e2a002c00b00e202a4051814b071a02740a880c102ce02e423a80051bda063e1a58396800b052c00580710152028c04e81510182059c05c802313221bdc002807d0a62370c5be8af915fa3dcc0d6804103a234c20b3c02313221bfc22a81a11d2218d4795828509023bec69841518296002c03880a90146027401189910dee370c0d0810508e205cc147807d01721e7c2c7827f16f9052e038800b015201cc5548b5f0146342c6f583530eee0b6c1a183d4818306c45bc40b99b1e372c5c140a980e2002c5e68b331b962ffc051c35902aa04da04ec1bf16f501f65a98dcb19c101c61c4807d013a14c40388d3b19a233d40518d4b16da006c054834b06ba268c37b908304de347a054c1db02aa06a2051c09d00e233d469d803900fa33445b68e351a521bdc6a48dc302ce073a038c09d00fa0e2401180a300e235ac5718adf19ae2dd401780a906ba09bc7c040a983b605540c74071813a02e4051807d0712002c2af80c100e205441a5834f03b605545bc800316f501c60118b7f00e20f641ed87770f0206040be831b063202a44b040c196a6052c67140b99a06028c68681b70139028e04e802300fa002c03981c30342442437f86f70df61bf422a8dc31b8239a46f381c715c62b7456f8ae119ae2dd46e5879f1ad2359c1a18d6501d60fbc05c8fd3129205fc827806507a203041b08d2b0e323c8c05187a708bd02e61a589d7017235ba0e3c09d0386442437b8dc30a6201f401c81c71eb6077c23581638712058a0efc389214e2dea0e3c389214e2d4a0e1c09d00fa33045558aa71a062d7c1a781c31a0e03ac8108255038d070e04e8b5f1a060d3c5ae807d19822aa40118309001601cc1a183d51a121ddc0898a8f063614f414041a99a8a000c6a3418f9ace024c6b2414b869e054208fd04f129102761c4800b013a30045f1811f0a4a2fc45238a49179a268c3778b33003e3b345ff81fd1f0102760058be317e20df4184807d177a291c5248a45071202745fd8531179a047c599801f1b962ffc1e889a302d21bbc3b681ad1fa60c6c18c8dc702fa0ea4382870702961df41118960813b002c5f18bf100720c2403e8bbd148e2914039840706862ff47ad8a8f0e0a1c1c28f85210ede1df408f8b330fd2007c18c831b0b9e097a03ec00b013a05cc0c78d39071201f46b28d3b1ad6359c56e8ae11a0626dc69580f5033a3a446b7827906963d245ba407d813a0e240d48d4b158a2b2403e41a9801605cc0c78d390352077c0a8834f201e26dc5b2819d0385077e005809d02e6063c69c8d85160a2c046be8b7f00e207ac7a441b7857e054204ec00b1a720e240c781b71a76359c56e8ae102e60e046818d65034214c45ba828102d604340d6809d008215e47118d2b03a342a407a82a6836f063c0058d3907120df401c81b71a8e05cc6a283e919ea06842988b6d1c6a05ac37b81ad1b861de42bb8fcb096e0cec02084390146347a0dbc18f001634e41c481730a6206a40d08287035a01040db904103870d2c1a7901121522d947488dc8836f0e245bc900f007506a60c78173001634e46848d0715562a9c15f818716be0bb4677418f8016047c5f88039071214c44d18be300d203dc377876d004e3ac4599418b86963ca2065c17d044502be1a980ae800703ac01c80930006032a0b8c19d0b2228e20a8c3890a4a06da05ec3bf084502e631a8eed1e5501ee0c083da8077435c74b400d86123c6a005c00d0712002c01d80b902623274668807b134a055467a834b0662351481283ef17161bdc0c0830b1a920d6469d40b98076002c00685250712410c5628c9d1a8e01ec6df8cd100fb26dc7c0407b80162f8a01dcb6d001700341c48525017a00bc0058131007601ec235815519120d2c02290a7194a440465681811ab22e2c1d380e11dc2269a03dc03b1751011637b876d077e3a5a01dc00d001604c405e83890a4a00ec4d2901f0dee429c2358155069628545c580cd1a0e35940c091011af500ee006800b026202f41c48155179a2ef401d8bfb060e0fbc0a8818b17fe0d645f8400b817a007c017800d07121494022807b00162a04655807d1952024c63f80dd0802100c64480b9194a0d046568353030205447a4824101ea06b419540b994fe14941c49043069e05bc820818103360dd4656407d808a00342928389017a01ec6558381005e0eec1f28c7f1912325408982f680f72ea4022c0bd001a) (q (ReplayFast.packedGroup 6 0xd644b08d6c814302541a5835506b6028400340b9871214940b740a18142400c05c8d6d15c60e2411240b985ae0e242928205040e268c0b7819b0dee06040f9895e814335a46c683890a4a268c37b8205040e34c40cd80ef12bd02562af809506b60b5a04ac34b000e0e6c04a8d49061e33d204ac383000e3ce4045c0211b72022c38286f90ede3aec80f40078142001c04a8a21144a43bc5c0400781422d940038095004203bc5af819d00b21bdc6e187eb219a3db205bc5890575001e0038b6c8143001c5b682d90129027e0788346813734540c4409999ea2b1c56182a2812b02545bf8b5f143e288c151409596fe01e60018b80800f001c5af404b84661bf46f380ef075a1e4c73a863d0289001e025802100e601e429b899103421bfc37b822708aa1cf43e38369000e2edc0e9408580ee269203ccb7f00962894510831500f201f65b2819d054a2dd41c28f8080f31024129807301b226dc5bc8b530b424092033cd8b1a162bf457c82a280b703bc4a0404b862a00145c040438a7e010c6c985890b2236446c583890016012c1ad81db1af9010e29f8b7f0c6212040218d910b0e3c7c6c587050df2016c6ce8d4a80b73004211901f03360b1404283011df60b044d3404b8a7e120400580431b261ac42c88d8b06b6428c8718325005230041d38caf08d640d41f48d84808711d40058b7f005e0e2485183971b160d2c1aa818109b235ac4b087810dea3a3c600401d83ee00a429a8efb1e12069425584b3093e083c0c685bd1e324172008cd0901263302001c53100160e246ce801d00062ab45128aff029206842c68ec48007002c00181590a620e840088d9d052e131c04a834b06aa0e9c04c801d001636742988003074200440ac809503fe0a5c1aa812708d62d7c6818e9700861bda001c011003a0e24298800315ee2ab451281490702068486940118022002c00e8ddb1b3a00ac29881e515da2aa457d8a171a0216341aa81cd1579000e008800b003a376c6ce838900fa068404d840500b6019c001839d1dea169c02581ad00f2006c678809c80f32dec5a9820105cd000e00e801100163674015897f064e0d2c04f8b7516f6000c5a9406799ba35e41508d2c80b7026c00e807d0022002c6ed8d9d00563a7429a81ad1dea25fc1938067069601e402d809f80360f0c04e409b80fa002c6ed81871f56100420183a7052e0d2c1aa80998016367400e801100f206841c4853101320f0c01d8d688133002c00e8ddb07ce0e242988b7516ca268c31e80f50f2d01f6008800b003a376c1f38b5f1a12341c017801b012633040c38fab19de09341d3863d01ea0bea008c00b003a376c1c4802b0a6205cc844847100fa0684016801115ee28940a4838121a500b650b835503b500466ed83f707ea0e2401684710a6242240b98d9d0056131c76587f30842061404a8169037600440a190f51e850256765802b034a0b7c10881f080fb002c5548aad16be342466087f31b7e322203ccb79078635ea00ec00b1b3a14c45248a47179a2ffc5998181003a01e4235812707420564263829706960d545f8809b180a01ec5ec8043033e08ea03dcecb034a07e477d90a480f3002c599801d17f62f340178d9d17fe06042c68a471492376c015853117fa0e0403c81ad1ba62744382819b033e1c740cb8bd904a618b40c38bbd1dea044c067897f00ce269a03cc00b17fa2ccc00e8bfb179a00bc6ce8bff0b1a291c5248ddb071200ac29885371d3a06645ec809f04a618f403d8bbd0802035403c8ae7016e0f7a03dc38101da031a03ccddb0c5a034c2008297072a27c44c2843913e900765e6800b1b3a2ffc0c08a471492376c2988173211211c43f983f507ee2ef45fe8ba9052e044c1c0801d053d01c61dc832680b72dec5a389e516a5012e298814921720662021c5311b86371c09f81ad1ead007e2929043043d002e0058071000a007c5b68be3008634e4025815519a233d46a4834b019a06043ee8d44808700140058be300e22db400d802f003e2b146a380431a8a024c04c8cd0808700140058071026e35246a3838117c62db400d838d02e6076c67a8cd106960f7200fc00515862b1c038800b00e6352c0518b6d17c63524017801b003e34e4668805b1a8a421407586f70df6370c6e08e6919ea06842c681811db637c402182c9035e028411a8e1e80b7007c002800b158a0d0a00fc0051a96002c5f1807116da006c01780a31a922b0c56380731a8e01e467a400580e20e34005801f1a7211ac0028525009640f4821834b019a016c011807d00f602e403e805b001601c41c6801f1a7200140258525208611ac81e834b029e033403d8d07198203ac5c584fb02f6120410d8555028e04943fc893280f72bec6708d7b01d601ea03ec05b001601c400f800508d6033481e834b071a14948218d3914422de4824807b808a13ea02dc00b00e2007c002804b08d640f41a5838d0a4a410c5238b33179a2ffc0178181041a0116240838a800b01c4002800b18022dfc051807a803f01c4005807d00b604dc00f8095004602740548353008a370c05c80bd9a121e7c66040a996f62d4c0618b78813b2df46c18ce1047e35ea04ac00b00e201f407b801f004602740548353012a02e60c08fd30de21be43b780bc812b2aa404a40a9801601c403e80f71442025204ec00b00e2) (ReplayFast.packedGroup 6 0xd540cd8e9700761bec01e8d691cd23ad2042c06901ee00a40f18215042e0314819404b80821494005838901ba0eec025408186ee091c4ab90708083002c001801b005e00146c28b07195e2c0c0408d7d0126338c02090a302560ec2020c003003636140178005195e02046be809319c6002c6c580851a1a060402040859b1600a45818b0707120d2c1a88327065235ac1dc83c102f23adc05880f28083006c017809319c60e040a68b8b0482043407a81ad008234ca040c00316062c1c00584710fe501e603c8b7f170201be114800a80cf11c4125405f9b3a3632025c2431ea1010e28f85211fe9008625c83511e69003e2d3824e800f0d3c8264005800e00bc010800f00de000c0028d7f21fe341a002c06f0a6e017c0078007005e008407890250dee1bf46e18de700860e0c87f8ba71b7204340d680810d2a012c00283a7008233bc155863d00ce34541788d08808309747978040800b003c02f806f0042001c017804321fe020434a804b000a0252040c00701e20e0c5d3810d004200bc87f8d1105123de4677404b95562a9c29b8073010a012c0d58fb119dd010e81286fd1bce1bfc22a80f100de000c29b805f001e00140398d0f16122c34040808b078a02141d68e75009612242418d35013603e40218964811701bc0018005000e409437f84551a1e02046ca84750dfa379c37b8dc301e2017c00780730116024404ac02b064d02460018b0b161e0e9c8528e0d0bc602441e38b57073e40c40018d8701823454086863d01be097469a408b800a3b9a040c1a10a6e04b479583a7075a1204192808480df003c0378007000a017c6be807315da2bbc04580951aca0e1413c80811b0102566bf8d071e3e1c1c3be8cc7073635ea040cd7f1a0e06cc05b89b71a5901be0378007204a1bdc6e1805f001e0014017807301022bcc57b8d850116361c6ee8d0881170e24005852501ba087c12183248103001c81286fd1bce1bdc6e180f100be003c0028f73035a385c6868f1f1b2242a429880411b263b647534063805e377468881cb0659017e031805f001e01cc02780811a1a3304683800307de409468786f71e7e029c681408180c6017c0078005000e02046718b07160635f46df90251b0a1bdc6e18f1f1b2214c40ac83a1052d02060028007005e008400190ff02aa022a031c05f134a003c003802f0042013c0058095010a0c2480f826b0dfe1bdc37d86fd0e7a370c6e0870f1bce3c7c6c8808b161a35fc67281a1086a0eb473a806306c60fbc20a809f025a020436f8111021e14fc22f80bf02ca3bc204ac05f001e020a044c3531b15020e0058d0d198233d468382b31a1d00460088d0680bf001c017805f0dee370c03780830016022c6ee80bc810700147b6406f800a055202fc9a5001e0014812901f1eda3512007c005000e11c402f80950132016c007810d01821c1437c808300de338a041c00501123db4238808902023fb41d383f9000e0254002805b001e043406087050ede1be40108083016a03bc39d895f033a33d205acd1f1e4234aa044c471066e3fb42ef80fb000e0254002809900b6003c08680c10e0a1be403980891a960f2439d8649014b09746994089812a0264002805b1b22003c08c80fb08e20cdc83d8007021a0304383877d011202d405283851ad6331c6cc8d8a814b2c1c08a829680b711c481e400f8132025402f8471000a001c017805b001e338c03786f71b863774660406f953e2a6c4d2895f033601bc80f8ccb19a2041c33482e880df1cec7b68cd0801f11c4039907b066e03ec7f68ead0cea177c7a68625001e01bc1b383c90652029457b8fbd1b090296312894101de29346998abf1f79016e6728d911b0e040407d8ead0cea34d47a6836700b5026604a8471000a001c039800301320cdc7f686310bbe029437f86f708aa370c05080c1021a19d4007806f07920ca4240854d0186147458740c38cea01bc23883371d5a189483d82968183394c67483831b0d02860d080a103fd029671a824d01432ab403b40998006025402f8007005e008404590ff198102560028f4e80bf008407180530dee001c0178dc31b7e0324002805f1bba3d3c684405f88e2001481e80071e9e022a002c05f000a0d6c04a8d8b0006019c6c64005800a0254042c00b1a9602646a6405f800a02541a58007072a017c1e1830f010a002c6b04085800e0e5402f834b004206047e986f10df24094377830f078602541aa8b07160635f46b58d911fb204f40da8d8480bf001404a8007010a343400180211a0e343c078805e8117022c6c3408589ae025404280e1134a03bc7f6833707f23434677800304b60d7c70c8d111b520914094829d01b5021604a80851a1a000c687408b9b7e3392042c005000e008402fc0530dee1de46638cf5007b0d546814005812a0d2c003804f062a0014050847100be00f40428383011606b40528f9b1a19029607089a501de0ccc75c8d32810b346c55a87cf1f3602140ff403d807a001a02fc315000a017c06083591a1e36440528d6c81830c540028d8c80bf02841a58383011606cc033834b009e0d646868d03154e2aac02f826107ce3eba050c34b142a0c540028d7f0706022c0d98d06812b14dc1a5800700e60254050800b1a9a0c0c68780d91a6a03bc39d8b8b0fa613ec37b818102fa0ebc3bc8d8d1e4e))) (q (q (ReplayFast.packedGroup 6 0x157c002800f16f62d1c0088b7907d200745b68b5f00420a645bf837705ad0086007801f16be00745b68005168e00a42af8b75219a04d4194835709021eec5bf401d801e007c5bd8011003a2dfc5128a2101522d7c4db807c803b008c5118a1f004100465118a1f00222db4011801d16fe008602a8b5e803b00445b6801d0e0a1be4211802d09021294010402d83362f045b2819d16bd00760028b470706007401c8b75070a060c5a9811300c22d7a010c0230df21dbc02982dd063a40241d3838503060be45b2847120f9007602e8f5b021a39c45a94011800a2d1c73b8e7b1ac612041a590cd16fa00447cf8b7e8023273c3bd87bd007200145a3804f0efe0dec65f81ad07e2066c0d18b53032a2d92007c01f0abe00440168037003a003c0108e770902012c6c28d630a3a36f42bf8d82809739ec1a583bd00520e0c00d802f000a3a5c4a486f70df602ec6e18e691b3e3d6c7e98a9d1532413a010c02f1a8e3a5c37b8dc301823d6c0868e7119a1003e01b801f0022006c0178021003a00dc00f8011005a0e0c2af804b1b0a2c0c583805f01ee01a474b816b0dee06b43bc8f750762003c6c58cc71ad5012e00d802f0abe013c87f8e970dee370c060810d00963d6c031806719ba35948658e0680cf14740278d771a05018e74b86f71b860e0c0b581ad005e157c00d90ff155202f4007c135070a0d54881800e8097157c74b86f70dfe11541c1816b035a006c01790ff155235e47f98d890096359c09a838506dd012e57b8779009e3cfc66383ef1b06337c007c00f0761007601b801f003600745788af51b0a0154684401d803e004401b802d003600bc1c18005003a018c6b18e7b21420d2c0338b01160a362c6b58cc70096271a033c01b005e43fc83981a319de3c24249817b15fe271c5714063803600bc010401d806e007c008801b005e0074010cd4b21fe33d200ec01f002200dc016801d0abe367411082cd058a33bc0d18d7d1b1635ac07a8020803b007c0088037005a006c017805f21fe068c6778103003900de1cd801f002200b42af80371a9233d44f3819d04ea347a025c7810dea1c348614037803e157c16b402d800a32746448005003600bc87f8caf03660e0c0b5819d05b23252008c01b005e007c1c18005005a00446558ca90c8a31fc64490ff036632bc0b589b705790046016801b005e007c03180110096006c01783830abe43fc0d9805f02d606742958067006e34b2033c01b0c8a09d46654063803e0e0c2af80631e3e06cc382870702d61be43b78e69203e03840ce819b00d200bc0c880670a5626dc55f8027055e12bc24e84a51d620b848044067859a0b12031c01f009600b41848d0707d2018c68681210e020b341264063954e2aac4db8cef01ea407c7a486f70dfa0d3c1a98dc31bce340c685806308ea440202fc01b1afa1914671402d805a007c025cd09000a32ac00d802f0706157c87f81b31b0a05ac295819d1a5e00de05582731e1100b618a801b005e007c1c18005006e43fc0d9816b033a00b465780d9192900b600f80371e3e1c1437c901f01c20e0c0d9816b033a066c3838e690ede006c01790ff0abe017c0258ea520ca02944db802c80bf3c7c38286f9203e03841c181b302d606740cd801b005e43fc184855f151e146c02f8d3301563e4c784405f8abe11c4043404b9536332c54f8ce3004e01ac88282ae806f00dc0868113007e39c4660403f800a322201bc0051912007c2af80c10e0e39a4382876f07062e9c140803719de1dbc0cd803f155a2aa4184802f1a1a14746f580a1151e0a0c670403f88e241f41d38bc10902023a01bc0e1033609a40748aa9005e3304016c02708e201a47388fed1d62046c08c83a70696023c24081e902c2057404681f5026636d401f8385006d007e0028079005e007c0168cb11b0e35341c0804b00be34d403382f71a1d019e08681131ce2339202fc079003e00b46a6804b1b0e0014658810900be3394089828108e2343c0d080871b21017e03c801f005a35340258005187632c2025cd87003635fc3228ce5009634d400282cd1961012e5868b0901ea407c7a486fd06960d3c6f38d6d03960e1413c8d948083006c84286fb1cd21bdc6e1800506fa0f348278eb2805b01e400f80051962361c1c0802d06d60104672804b1afe381c0868ba701ea03f469a404b9cf60e441714041805a361c0028cb1003619146bf83931cf500b602f8005196200b46c884d7026a35b46948d0e805b361c5858b0f000a32c416783771b1a04d46b68351005a33940c18d7f1ea22abc1dc8d350a5203d406e8f3502762d5a016c0051962006c3228f9f1afd007e00d80050016010400f802d19562bcc66f80671af242141f786f71eda0e24005834b06aa0c2c6b3402d803e01041c4800b003600141c0802d18fe044c3228ca9038a076c6448cad06962faa016c389025e01040058377003e14941c4801b005e00b42038093080a012c86086291dea3d42025ca9b06ee0e24292904306aa0f2c13c903d022a18a4878814119cd00b600580290712012c0168aec809701040058377003e0e2429290430036019c04e840519ba1e7c3838e69009635941aa83cb04f240f408a862921e205046c0404b9d9a341a00fc00b008214941c483bb01ba100404084032086006c02582cf010a007c7f38de10696) (ReplayFast.packedGroup 6 0xfc00f8d2901060d544eb81e6805f015471a86fb0ee21bfc22a8005005e0e9c7708fa90c6240e403180050006048c3b5402f870e0014001899f069639ba010c00500060fcc84781050cba119423683870f72048c227831f18bd004e0d0901d1d09000e1c3846b000a0fcc0978159004205dc001820b042a16b401786110d1a091409489ea8007019c010846b070e0fcc09780030686004c1da810700b201740294059820e038401181ff00b21bfc22a80151e6e0182033c331002d0176038828900b900861c383f301ba146c235812f00060cc4033804100420d0c009806f00f9004e235838707e604bc00181591d260cc4009810703ce02dc1f083b3043a1a32037c06f00d2163c15a808f020e0ed205bc1c1058502d62ae819b0846390437d83730ee2075c2aa40af88de39bc1a58e4080930d340c08f5f076e02ba01bc0150012015401e845b0c6a163c0d0801b1c6a006474286ff0dfa0d9428e84551bce018c0938037014a00fc0758d29016a011e1aa8082806734a404140318d2a002400e803b00aa00f40d0836f003638d401f86fb0b1a34a40c08e691be23b6c041804700920b241aa8033006208d43a690a90ec6018c15582f4816b106469f854e816708647de40b186a600fa057c035041902ae1d1812f1de612a40af400180020772054c00114d1029e0008a5a814b000461940a1800230e204ec0011889026e0008c3e8133000452c40978002309a04ac0011835024e0008c1c8123000460f408f8002313a046c001185d022e0008c2c811300046184087800230d2042c00114b9020e0008c5a8103000452f407d80022e5a03cc001186d01c60008c2080df0004614406b8002308a034c001188d019e0008c7680c7000463440618002313202fc001189501760008c4880ab0004629405380023162027c0011881012e0008c708083000463a403f8002319201ec001167900ee0008a6480730004533402f800229b2010c00114d5007e0008a62803b000453040198002318a00bc00118cd003e32e800e802b0004635400f86da0dac101819b046100260008c3c800b0004630400380120372000c00f0006001400081771805003e0008c01000a00040bb806f180500261eb844d07fa189c06e4005802e11ac1c38001002a2f8c004800f1806300428e8b33179a160c146800507ce0fbc33b85951779005e0008bfd0012003c6018c01002a2f8c1f48b33051a2f3200ac00100123004007801517fa0fa40008c03179a0a645f88d9d0441005600080091802003c6018a47002e2f340158d9d1dce0c9c5ff849f06922fc41658014802f0004004800f180630041a5835b06aa2ffc5f8877f03662f32007c00100063002004c06f0002003c5fe800917fe2924132401186b60552004c001001e2ff41c38a49179a291c00484070a56039c1d08b331e3e09b44f3870717c6066c3be80b3198e156c5f8802112ae266a007c001001e0e6c5ff400f8002003c004801105b22f8a008c001179a09b4599400f8002003c60280011492002a007c009000219e422d800f0b122f6435f87fb1b863c7c599400f80022f32005c52b1c2e10240d382770aea155c32f864b1daa00640ab8010801300046014007869e0c6a002c02f036615aa000c001001e0e1c003855f000a14ac1888009003e31fa004c00f0016006c1c38007070611ac00480eb210a1bdc37c8dc31b823c7c0688aab031e005a004c0090002003c1c380070abe001400f8ca8801700040078387000e157c002801f168d00260008331001d000600580010012003c5548342801700fc000c007070600140d9800b034205ac5a3800b000e1eec24080091cee001c1c181b3034205ac5b680012211002e5bf800b003a001c78f87050df200240078d631606352c19c901e803b0014657400b800a32bc0048007001e002c00e82c513ce362a00ec2fd077a352a005c0071e3e1c143b786f90012003c1f984630112263a004c00f000a002c0048b4716fe2d7c0008d390342412402b40098016001c0078005003600246578d0d1a723c7c5d18ce28013006c017800b001e001c1c18005009e147487f8aa9155a322469c8cc10106421400483ef00521bdc1298f3f1b8600f46818db9064e0b440d683c11da5002e0038b791afa0d146834001800e287c511800116bd001e003800b000600741148b7e803b00e4007846b000e002c01b801d207a0d2c1aa803b1af6341c6b28181017100ee00d800f08d6001c0058037070e00141f9908d191232b404b8ca4803b001c0058003001e00146be908d003900e6003800f0016049c01b8003000a00e4671801d160e2c0c6868d8b01d606045c583510a6205646b583a1052100e600d8007001e002c093846b006e149481e834b06aa00e401d8d6919c2058c7f8403b800e1494005800f070e06041038d03033600ea01cc007171602e40758cd6806f11ac851402186aa00a40388fe6800f2e040078005000e32c40108d3908d642346728d7f01d636746c68d0f001e06040c58b8a800f003c0028b0b1962001c1a18d7e800f003c0028cb11a723394075846b000e343c88080af1b19001e584800f000a32c45868d6d1a72001c67280411afd00b61c3801e8043002c6a6401f84ea0baa00eccb1000632ba00bc01b005e001437887052129004670b8575002e05d40de400f803e)) (q (ReplayFast.packedGroup 6 0x14005803f000e000c000807d007a0124004400d800e0c54001832f06ba001c001832f000201f4007803f069a016c0318015097216144f484d3099a27242d4860d04b1001e0008011000e3e7c02a4007807e001c02a800100fa00f4001820703363d7c0044007807e000c03e803d001a018c7db809a8007000c01f80830002005c29283411edd000e00180070022004c02a40038036000400b852500fa001c01e80030892002400a817100c1001e003806300320154002801b000214941c4904300fa007c04182d3004212bc00e82e1005d0086000801f07121494821838b002100765bb807c8037135c058803c8033011c7b68000802f018c003c007000a157c0064013a142020a003c55f000200440398083070a00dc186400180fa00040038005002e00446b1803f077a004a000c009007a001c00b805500fa01341848005002238d437f86f708aa006c03180010a3a40e400c863106fe3e243a880a507ce03fc7f0401b80aa00f400b800700fa38d437d87711bd600fc0d080050072007c008838900b60d640418e5b004e05ec055400780fa006c02a802300020064004801d002e00840268011007a003471a86f70df61de43b88deb007e028c0418f2106f2001c72d90d91aee0ea406540218342002200dc0170002006400481a1002200f474b86ff0dfa11546f3801b002a3cac1898738803700341c4831521520d2c0184013802200a44bf802d00790046000801300320fa4035801100aa006c056807c802300640108083002600341aa83e900d6009403e9035074e0042009c0130009008600d8021074e0cbc009800500d60fa401e802b002a116c81a807c8057004c00283e900d60e241d390a906de32dc01f807d013e3d4c019402588b240f200dc0130035008603e828b007a0cbc6ce84b1006600fa009c01300420e2401290a306b6007c01c803502720c92012c03f004a00ac01e803300f900d61c4801f00723682019c02d002d00ae01280210712004c000852520863ddc1fa83f7005600cc19180b28067008429280130aaa107c7a8402b871214947bb8eef207a01fc20e8324804b004c1aa8ee7093e00ac4bf80210712440c00f823c80430084238801301060e141aa839680430084031840700da00f47db800880430084009c055001200cc012807d002e00d4000803d00c6006423880230b0614747428631066e38d437b804d06120dfc7c48751012a0f9c0098fe1069e041c044808d070a0a2405780a0806b00cc03e8017004a0004035803509ae0e242af847103b6427401e834b1c6a37cc68e86f709120e9c1d587791fda0074041803b003202941bc8e5b132a1b840be8042806b00f471a86fb0ee237ac01f402580fa0094184800103420b1402580a9012e01dc03c89a507e200d4020901f0dee37047c48e9f0a36075201ac0a900ee269403c80230a62340412989551d3d009618480010132024c04e804f004a01f40ff8077134a022c79e83f11b823a7c1298d010a3614c47c480688067002401e806b00fa008c0268537061200cc01a834f008a3a5c7af8e5b1e7634746f986f702fa01d41d784790dbd011603e819d01b20182019c083070a0364186400f88de003c1cb402d80660022010cd9d007d004e28e801280370014006c0210016018c004807d0a3a00f471a804d06fe1c040068055080e002c03180090b0601f40d0851d007a38d437f84550a92120402686f707d23cfc51a84351b3a088414580850102017c876853500f5002e01e807d002e00b4005801b007e01541a98a15006f09d4035401b802e0b64005c02d007e006c00b803d00fa018c01b80a7001500de0d3852b032606b401b80990015006e00b807d00c600f400d8d370a56069c0c981ad006e344200dc03d00fa0084030845b07d2006c1094037833a3d2a016c39b002d00860008018802300ac4bf40039dde0d2c237865d01690006000801100a900060108001000601aa000c001005a04c405240038006000403e802d08d640f41a58153070e03ac27d801f008900be07580a4805b0084035802d00010086001816d00f90006004807d002e008400880551a720004017806b00060eb40968014805f1b8c031400180460684001855f0a3a160c4d7802f000203c473e863100c20e1c235902f1a720adc18082f2800306841c3846b205e34e4064843500020adc180825120c61b72017c46b07fe0e1c08e84531a72000c172802f03720ac40484021814a00f4008805500fa005c71a86fb0ee239a437b87791b82006c00180eb07de01446f5803f02b6020c01a834f000e3cfc79083cd1d660ea4032817f045d004603e8021007a00dc004805300223edc7af819d05b2023a008c011007d014e04190e7004100de00480030042004401e813108d640f41aa801b014a00fc04190851dd63b32010c01708d600848518003024e014c07590490116021c71a86fd1bce00da029c009007a005c0d080570dfa379c010846b214600fc01bc0171a52020c0108127002e0c54001835513ae005405280370a5d008600b8063007a000c28e80210012160c51a8fb100c100be69b82e504f90086004802106aa068471a86ff08aa373c2408ee68043002404180030a3a006c2c181a11d0a18d471a86f7009a3e6479f83ef010e0bc4050400380fa002401e8021002e0014001802f05e2) (ReplayFast.packedGroup 0 0x20e6c00680010a6e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26926 : (runProg 6 (evenMask 217) (s26926,get4 s26926 0) p26926).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3938 := (m.poolC true [41] [4, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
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
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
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
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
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
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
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
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [24, 58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 46] [58] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h38 h44 h72 h80 h82 h85 h102 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u104 (R u80 (R u72 Z388 72) 80) 104)
  have u70 := (R u104 (R u80 (R u72 Z394 72) 80) 104)
  have u68 := (R u104 (R u80 (R u72 Z397 72) 80) 104)
  have u88 := (R u104 (R u80 (R u72 Z399 72) 80) 104)
  have u16 := (R u80 Z777 80)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s26926 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4052,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z1364 27),(R Z5865 u120 120),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2320 101),(R (R (R Z7019 u44 44) u70 70) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R Z3076 u44 44)⟩,⟨⟨Z481,Z4348,Z481,Z481⟩,⟨Z1512,(R (R Z6207 u44 44) u108 108),Z1512,Z1512⟩,⟨Z2541,Z7182,Z2541,Z2541⟩,Z3240⟩,⟨⟨Z707,Z4644,Z707,Z707⟩,⟨(R u80 Z1648 80),(R (R Z6641 u44 44) u108 108),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2676,(R Z7651 u88 88),Z2676,Z2676⟩,Z3380⟩,⟨⟨Z1008,(R Z5254 u120 120),Z1008,Z1008⟩,⟨(R u37 Z1973 37),(R (R (R Z6867 u44 44) u68 68) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2861,(R (R Z7822 u44 44) u108 108),Z2861,Z2861⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4128,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z1390 91),(R (R (R Z6002 u44 44) u68 68) u108 108),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2362,(R Z7043 u71 71),Z2362,Z2362⟩,(R u121 Z3136 121)⟩,⟨⟨(R u27 Z520 27),Z4432,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1532,(R Z6454 u88 88),Z1532,Z1532⟩,⟨Z2578,Z7253,Z2578,Z2578⟩,Z3270⟩,⟨⟨(R Z776 u71 71),Z4708,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1753,Z6677,Z1753,Z1753⟩,⟨(R u37 Z2708 37),Z7691,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3449⟩,⟨⟨Z1111,(R Z5399 u120 120),Z1111,Z1111⟩,⟨(R u121 Z2102 121),(R (R Z6905 u70 70) u88 88),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2927 57),Z3760⟩⟩,⟨⟨⟨Z161,Z4196,Z161,Z161⟩,⟨(R u91 Z1422 91),(R Z6066 u70 70),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2401,(R (R Z7113 u71 71) u88 88),Z2401,Z2401⟩,Z3180⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4504,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1550,Z6536,Z1550,Z1550⟩,⟨Z2618,(R (R (R Z7336 u44 44) u88 88) u108 108),Z2618,Z2618⟩,Z3291⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5065,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1812,(R (R Z6745 u68 68) u71 71),Z1812,Z1812⟩,⟨Z2766,Z7737,Z2766,Z2766⟩,Z3563⟩,⟨⟨Z1203,(R Z5503 u120 120),Z1203,Z1203⟩,⟨Z2163,(R Z6928 u70 70),Z2163,Z2163⟩,(R u57 Z2947 57),Z3816⟩⟩,⟨⟨⟨(R Z324 u8 8),Z4272,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1483,(R (R (R Z6141 u44 44) u71 71) u108 108),Z1483,Z1483⟩,⟨(R (R (R Z2461 u16 16) u40 40) u44 44),(R (R (R Z7152 u44 44) u71 71) u108 108),(R (R (R Z2461 u16 16) u40 40) u44 44),(R (R (R Z2461 u16 16) u40 40) u44 44)⟩,Z3200⟩,⟨⟨Z671,Z4572,Z671,Z671⟩,⟨(R u91 Z1590 91),(R (R Z6575 u44 44) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2653,(R (R Z7379 u44 44) u108 108),Z2653,Z2653⟩,Z3319⟩,⟨⟨(R u82 (R Z934 u81 81) 82),Z5139,(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨(R u37 Z1880 37),(R (R Z6823 u68 68) u88 88),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2811,Z7766,Z2811,Z2811⟩,Z3613⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),Z5751,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2220 u108 108),(R Z6992 u70 70),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2979 121),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4072,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z1377 27),(R Z5871 u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2336,(R Z7023 u70 70),Z2336,Z2336⟩,Z3093⟩,⟨⟨Z498,Z4364,Z498,Z498⟩,⟨Z1516,Z6220,Z1516,Z1516⟩,⟨Z2558,(R (R (R Z7231 u44 44) u88 88) u108 108),Z2558,Z2558⟩,Z3257⟩,⟨⟨Z716,(R Z4660 u120 120),Z716,Z716⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6645 u44 44) u108 108),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2687,(R (R (R Z7668 u44 44) u88 88) u108 108),Z2687,Z2687⟩,Z3386⟩,⟨⟨(R u82 Z1019 82),(R Z5336 u120 120),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z6874 u68 68),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2868,(R (R Z7826 u44 44) u108 108),Z2868,Z2868⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4148,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1394,(R Z6007 u68 68),Z1394,Z1394⟩,⟨Z2371,(R Z7051 u71 71),Z2371,Z2371⟩,(R u121 Z3143 121)⟩,⟨⟨(R u91 Z544 91),Z4452,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1537,(R (R (R Z6466 u44 44) u88 88) u108 108),Z1537,Z1537⟩,⟨(R u82 Z2582 82),(R (R Z7272 u44 44) u108 108),(R u82 Z2582 82),(R u82 Z2582 82)⟩,Z3274⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4724,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R Z1761 u102 102),(R (R Z6714 u68 68) u70 70),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u101 Z2734 101),Z7696,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3483⟩,⟨⟨(R u85 Z1130 85),Z5409,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z2122,(R (R (R Z6910 u44 44) u70 70) u108 108),Z2122,Z2122⟩,(R u121 Z2932 121),Z3775⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4220,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u91 Z1426 91),(R (R (R Z6076 u44 44) u70 70) u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2421,(R Z7118 u71 71),Z2421,Z2421⟩,Z3184⟩,⟨⟨Z618,Z4520,Z618,Z618⟩,⟨(R u27 Z1558 27),(R (R Z6544 u44 44) u108 108),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2632,Z7343,Z2632,Z2632⟩,Z3297⟩,⟨⟨(R u82 Z921 82),Z5072,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1817,(R Z6758 u68 68),Z1817,Z1817⟩,⟨(R Z2776 u38 38),(R (R Z7750 u44 44) u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3569⟩,⟨⟨Z1212,Z5599,Z1212,Z1212⟩,⟨(R Z2167 u108 108),(R (R Z6972 u70 70) u88 88),(R Z2167 u108 108),(R Z2167 u108 108)⟩,(R u57 Z2951 57),Z3829⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4288,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1500,(R Z6160 u71 71),Z1500,Z1500⟩,⟨(R u104 Z2469 104),(R (R (R Z7156 u44 44) u71 71) u108 108),(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3204⟩,⟨⟨Z679,Z4588,Z679,Z679⟩,⟨(R u91 Z1597 91),Z6587,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2657,Z7388,Z2657,Z2657⟩,Z3337⟩,⟨⟨(R u27 Z945 27),Z5171,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1894 101),(R Z6835 u68 68),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2829,(R (R Z7778 u44 44) u108 108),Z2829,Z2829⟩,Z3619⟩,⟨⟨Z1307,(R Z5779 u120 120),Z1307,Z1307⟩,⟨(R u37 Z2278 37),(R Z6997 u70 70),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 (R u27 Z3003 27) 57),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4088,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z1381 91),(R Z5961 u68 68),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2348,(R Z7028 u70 70),Z2348,Z2348⟩,(R Z3101 u108 108)⟩,⟨⟨Z506,Z4384,Z506,Z506⟩,⟨Z1524,Z6254,Z1524,Z1524⟩,⟨(R Z2565 u18 18),(R Z7235 u88 88),(R Z2565 u18 18),(R Z2565 u18 18)⟩,Z3262⟩,⟨⟨Z738,Z4676,Z738,Z738⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6649 u44 44) u108 108),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2694 u120 120),(R (R (R Z7672 u44 44) u88 88) u108 108),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3432⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5358,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u104 Z2042 104),(R (R (R Z6889 u70 70) u71 71) u88 88),(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨Z2877,(R (R Z7830 u44 44) u108 108),Z2877,Z2877⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4164,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u27 Z1398 27),(R (R Z6030 u70 70) u71 71),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2380 u102 102),(R Z7059 u71 71),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3158⟩,⟨⟨(R u91 Z554 91),Z4468,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1541,(R Z6472 u88 88),Z1541,Z1541⟩,⟨(R u82 Z2586 82),(R (R Z7276 u44 44) u108 108),(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3278⟩,⟨⟨(R u80 Z815 80),Z4947,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1773,(R (R Z6722 u68 68) u70 70),Z1773,Z1773⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7714 u44 44) u108 108),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3512⟩,⟨⟨Z1156,(R Z5414 u120 120),Z1156,Z1156⟩,⟨(R Z2138 u44 44),(R Z6914 u70 70),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u121 Z2937 121),Z3783⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4240 u120 120),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1430 91),(R Z6088 u70 70),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2431,(R Z7128 u71 71),Z2431,Z2431⟩,Z3192⟩,⟨⟨Z643,Z4536,Z643,Z643⟩,⟨(R u27 Z1566 27),Z6554,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2644,(R (R Z7355 u44 44) u108 108),Z2644,Z2644⟩,Z3306⟩,⟨⟨(R u82 Z925 82),Z5085,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1828,(R Z6769 u68 68),Z1828,Z1828⟩,⟨Z2784,Z7755,Z2784,Z2784⟩,Z3575⟩,⟨⟨(R Z1222 u8 8),(R Z5694 u120 120),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2181,(R (R Z6977 u70 70) u88 88),Z2181,Z2181⟩,(R u57 Z2955 57),Z3840⟩⟩,⟨⟨⟨Z455,Z4304,Z455,Z455⟩,⟨Z1504,(R Z6188 u88 88),Z1504,Z1504⟩,⟨(R u104 (R u80 Z2476 80) 104),(R Z7164 u71 71),(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,Z3208⟩,⟨⟨Z689,Z4604,Z689,Z689⟩,⟨(R Z1627 u16 16),(R (R Z6633 u44 44) u108 108),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2661,(R Z7640 u88 88),Z2661,Z2661⟩,Z3352⟩,⟨⟨(R u91 Z970 91),(R Z5183 u120 120),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1899 101),(R Z6843 u68 68),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2852,Z7783,Z2852,Z2852⟩,Z3635⟩,⟨⟨(R u82 Z1344 82),(R Z5833 u120 120),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u37 Z2291 37),(R (R (R Z7002 u44 44) u70 70) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 (R u91 Z3029 91) 121),Z3880⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4108 u120 120),Z35,Z35⟩,⟨(R u91 Z1385 91),(R Z5985 u68 68),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2354 u38 38),(R Z7033 u70 70),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u57 Z3106 57)⟩,⟨⟨Z510,Z4416,Z510,Z510⟩,⟨Z1528,(R (R Z6265 u44 44) u108 108),Z1528,Z1528⟩,⟨(R u82 Z2571 82),Z7244,(R u82 Z2571 82),(R u82 Z2571 82)⟩,Z3266⟩,⟨⟨(R u80 Z751 80),Z4692,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R Z1734 u38 38),Z6657,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2699 u120 120),(R Z7683 u88 88),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3439⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z5376,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u57 Z2067 57),(R (R Z6896 u70 70) u71 71),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2915 57),Z7843,(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4180,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z1402 27),(R Z6038 u70 70),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2389,(R Z7067 u71 71),Z2389,Z2389⟩,Z3174⟩,⟨⟨Z560,Z4484,Z560,Z560⟩,⟨Z1545,Z6496,Z1545,Z1545⟩,⟨Z2600,Z7283,Z2600,Z2600⟩,Z3282⟩,⟨⟨(R u80 Z819 80),(R Z5043 u120 120),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1789,(R (R Z6727 u68 68) u70 70),Z1789,Z1789⟩,⟨Z2754,Z7727,Z2754,Z2754⟩,Z3546⟩,⟨⟨(R u85 Z1187 85),Z5443,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2152,(R Z6922 u70 70),Z2152,Z2152⟩,(R u121 Z2943 121),Z3803⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4256,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1472 u21 21),(R (R Z6124 u71 71) u88 88),(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨Z2435,(R Z7136 u71 71),Z2435,Z2435⟩,Z3196⟩,⟨⟨(R Z666 u69 69),Z4552,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1580 91),Z6560,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2648,Z7366,Z2648,Z2648⟩,(R Z3314 u120 120)⟩,⟨⟨(R u82 (R Z930 u81 81) 82),Z5115,(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨(R u104 Z1850 104),(R Z6776 u68 68),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R Z2803 u102 102) u120 120),Z7760,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,Z3589⟩,⟨⟨Z1254,(R Z5747 u120 120),Z1254,Z1254⟩,⟨Z2207,(R (R (R Z6985 u44 44) u70 70) u108 108),Z2207,Z2207⟩,(R u121 Z2975 121),Z3859⟩⟩,⟨⟨⟨Z471,Z4324,Z471,Z471⟩,⟨Z1508,Z6198,Z1508,Z1508⟩,⟨(R u57 Z2497 57),(R Z7176 u88 88),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3219⟩,⟨⟨(R u80 Z700 80),Z4620,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R Z1631 u16 16),(R (R Z6637 u44 44) u108 108),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2665,(R Z7647 u88 88),Z2665,Z2665⟩,Z3373⟩,⟨⟨(R u91 Z982 91),Z5203,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1969 37),(R (R (R Z6863 u44 44) u68 68) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2856 u120 120),(R (R Z7818 u44 44) u108 108),(R Z2856 u120 120),(R Z2856 u120 120)⟩,Z3642⟩,⟨⟨(R u82 Z1351 82),Z5851,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u101 Z2311 101),(R Z7006 u70 70),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3052,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4060,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z1368 27),Z5866,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u101 Z2322 101),(R (R (R Z7020 u44 44) u70 70) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R Z3077 u44 44)⟩,⟨⟨Z484,Z4352,Z484,Z484⟩,⟨Z1513,(R (R Z6208 u44 44) u108 108),Z1513,Z1513⟩,⟨Z2547,Z7184,Z2547,Z2547⟩,Z3241⟩,⟨⟨(R u80 Z709 80),Z4648,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u80 Z1651 80),(R (R Z6642 u44 44) u108 108),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2681,(R (R (R Z7653 u44 44) u88 88) u108 108),Z2681,Z2681⟩,Z3382⟩,⟨⟨(R Z1011 u18 18),(R Z5299 u120 120),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u37 Z1974 37),(R (R (R Z6868 u44 44) u68 68) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2863,(R (R Z7823 u44 44) u108 108),Z2863,Z2863⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4136,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z1391 91),(R (R (R Z6003 u44 44) u68 68) u108 108),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2365,(R (R (R Z7046 u44 44) u71 71) u108 108),Z2365,Z2365⟩,(R u121 Z3137 121)⟩,⟨⟨(R u27 Z522 27),Z4436,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1533,(R Z6456 u88 88),Z1533,Z1533⟩,⟨Z2579,Z7254,Z2579,Z2579⟩,Z3271⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z4712 u120 120),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1754,Z6678,Z1754,Z1754⟩,⟨(R Z2722 u21 21),Z7693,(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3463⟩,⟨⟨Z1115,(R Z5404 u120 120),Z1115,Z1115⟩,⟨(R u121 Z2106 121),(R Z6906 u70 70),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2929 57),Z3762⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4204,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z1423 91),(R Z6068 u70 70),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2414,(R (R Z7114 u71 71) u88 88),Z2414,Z2414⟩,Z3181⟩,⟨⟨(R u80 Z592 80),Z4508,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1551,(R (R Z6541 u44 44) u108 108),Z1551,Z1551⟩,⟨Z2621,(R Z7337 u88 88),Z2621,Z2621⟩,Z3293⟩,⟨⟨(R u80 Z826 80),Z5066,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1813,(R Z6748 u68 68),Z1813,Z1813⟩,⟨Z2768,Z7738,Z2768,Z2768⟩,Z3564⟩,⟨⟨Z1206,(R Z5505 u120 120),Z1206,Z1206⟩,⟨(R Z2164 u108 108),(R Z6929 u70 70),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u57 Z2948 57),Z3817⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4276,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u85 Z1487 85),(R (R (R Z6142 u44 44) u71 71) u108 108),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u104 Z2463 104),(R (R (R Z7153 u44 44) u71 71) u108 108),(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3201⟩,⟨⟨Z676,(R Z4576 u120 120),Z676,Z676⟩,⟨(R u91 Z1591 91),(R (R Z6576 u44 44) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2654,(R (R Z7380 u44 44) u108 108),Z2654,Z2654⟩,Z3321⟩,⟨⟨Z936,Z5154,Z936,Z936⟩,⟨(R u37 Z1881 37),(R (R Z6825 u68 68) u88 88),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2813,Z7767,Z2813,Z2813⟩,Z3614⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),Z5752,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2221 u108 108),(R (R (R Z6994 u44 44) u70 70) u108 108),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z2980 121),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4076,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z1378 91),Z5872,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2341,(R Z7025 u70 70),Z2341,Z2341⟩,Z3096⟩,⟨⟨Z500,Z4372,Z500,Z500⟩,⟨Z1517,Z6221,Z1517,Z1517⟩,⟨Z2562,(R Z7232 u88 88),Z2562,Z2562⟩,Z3258⟩,⟨⟨(R Z722 u70 70),Z4664,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6646 u44 44) u108 108),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2688,(R (R (R Z7669 u44 44) u88 88) u108 108),Z2688,Z2688⟩,Z3388⟩,⟨⟨(R u82 Z1030 82),Z5347,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u101 Z1995 101),(R Z6875 u68 68),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2870,(R (R Z7827 u44 44) u108 108),Z2870,Z2870⟩,Z3713⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4152,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u27 Z1395 27),(R Z6008 u68 68),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2376 u102 102),(R Z7052 u71 71),(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u91 Z546 91),(R Z4456 u120 120),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1538,(R (R (R Z6467 u44 44) u88 88) u108 108),Z1538,Z1538⟩,⟨(R u82 Z2583 82),(R (R Z7273 u44 44) u108 108),(R u82 Z2583 82),(R u82 Z2583 82)⟩,Z3275⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4728,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1762,(R (R Z6715 u68 68) u70 70),Z1762,Z1762⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7698 u44 44) u108 108),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3508⟩,⟨⟨(R u82 Z1139 82),Z5410,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z2126,(R Z6911 u70 70),Z2126,Z2126⟩,(R u121 Z2933 121),Z3776⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4224,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u91 Z1427 91),(R Z6080 u70 70),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2425,(R Z7119 u71 71),Z2425,Z2425⟩,Z3186⟩,⟨⟨Z621,Z4524,Z621,Z621⟩,⟨(R u27 Z1559 27),Z6548,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2639,(R (R Z7346 u44 44) u108 108),Z2639,Z2639⟩,Z3300⟩,⟨⟨(R u82 Z922 82),Z5082,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1818,(R Z6759 u68 68),Z1818,Z1818⟩,⟨(R Z2777 u38 38),(R (R Z7751 u44 44) u108 108),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3570⟩,⟨⟨Z1214,(R Z5639 u120 120),Z1214,Z1214⟩,⟨Z2168,(R (R Z6973 u70 70) u88 88),Z2168,Z2168⟩,(R u57 Z2952 57),Z3830⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4292,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1501,(R Z6162 u71 71),Z1501,Z1501⟩,⟨(R u104 (R u80 Z2470 80) 104),(R (R (R Z7157 u44 44) u71 71) u108 108),(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,Z3205⟩,⟨⟨Z680,Z4592,Z680,Z680⟩,⟨(R u91 Z1598 91),(R (R Z6629 u44 44) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2658,Z7392,Z2658,Z2658⟩,Z3339⟩,⟨⟨(R u27 Z947 27),Z5177,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u101 Z1895 101),(R Z6836 u68 68),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2830,(R (R Z7779 u44 44) u108 108),Z2830,Z2830⟩,Z3620⟩,⟨⟨(R Z1329 u18 18),Z5780,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u37 Z2281 37),(R Z6998 u70 70),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u57 (R u27 Z3012 27) 57),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4092,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z1382 91),(R Z5964 u68 68),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2350 u38 38),(R Z7029 u70 70),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R Z3102 u108 108)⟩,⟨⟨Z507,Z4404,Z507,Z507⟩,⟨Z1525,Z6256,Z1525,Z1525⟩,⟨(R Z2567 u18 18),Z7238,(R Z2567 u18 18),(R Z2567 u18 18)⟩,Z3263⟩,⟨⟨Z739,(R Z4680 u120 120),Z739,Z739⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6650 u44 44) u108 108),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2695 u120 120),(R Z7674 u88 88),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3433⟩,⟨⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R Z5359 u120 120),(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R u104 (R u72 Z2044 72) 104),(R (R Z6891 u70 70) u71 71),(R u104 (R u72 Z2044 72) 104),(R u104 (R u72 Z2044 72) 104)⟩,⟨Z2881,(R (R Z7831 u44 44) u108 108),Z2881,Z2881⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4168,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u27 Z1399 27),(R (R Z6032 u70 70) u71 71),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2381 u102 102),(R (R (R Z7061 u44 44) u71 71) u108 108),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3160⟩,⟨⟨(R u91 Z555 91),Z4472,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1542,(R Z6480 u88 88),Z1542,Z1542⟩,⟨(R u82 Z2587 82),(R (R Z7277 u44 44) u108 108),(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3279⟩,⟨⟨(R u80 Z816 80),Z4949,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1786,(R (R (R (R Z6724 u44 44) u68 68) u70 70) u108 108),Z1786,Z1786⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7715 u44 44) u108 108),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3515⟩,⟨⟨Z1158,Z5415,Z1158,Z1158⟩,⟨(R Z2140 u44 44),(R Z6916 u70 70),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 Z2939 121),Z3784⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z4244,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1447,(R Z6090 u70 70),Z1447,Z1447⟩,⟨Z2432,(R (R (R Z7130 u44 44) u71 71) u108 108),Z2432,Z2432⟩,Z3193⟩,⟨⟨Z660,(R Z4540 u120 120),Z660,Z660⟩,⟨(R u27 Z1570 27),Z6555,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2645,Z7358,Z2645,Z2645⟩,Z3309⟩,⟨⟨(R u82 Z927 82),Z5089,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1834,(R (R (R Z6772 u44 44) u68 68) u108 108),Z1834,Z1834⟩,⟨Z2797,Z7756,Z2797,Z2797⟩,Z3577⟩,⟨⟨(R Z1224 u8 8),(R Z5734 u120 120),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2188,(R (R Z6978 u70 70) u88 88),Z2188,Z2188⟩,(R u57 Z2956 57),Z3841⟩⟩,⟨⟨⟨Z459,Z4308,Z459,Z459⟩,⟨Z1505,Z6189,Z1505,Z1505⟩,⟨(R u80 Z2477 80),(R Z7167 u71 71),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3209⟩,⟨⟨Z690,(R Z4608 u120 120),Z690,Z690⟩,⟨Z1628,(R (R Z6634 u44 44) u108 108),Z1628,Z1628⟩,⟨Z2662,(R Z7643 u88 88),Z2662,Z2662⟩,Z3353⟩,⟨⟨(R u91 Z971 91),Z5184,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1901 101),(R Z6844 u68 68),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2853 u120 120),Z7786,(R Z2853 u120 120),(R Z2853 u120 120)⟩,Z3637⟩,⟨⟨Z1345,(R Z5847 u120 120),Z1345,Z1345⟩,⟨(R u101 Z2304 101),(R Z7003 u70 70),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 (R u91 Z3038 91) 121),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4112,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z1387 91),(R Z5992 u68 68),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2355 u38 38),(R Z7037 u71 71),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u57 Z3112 57)⟩,⟨⟨Z511,Z4420,Z511,Z511⟩,⟨Z1529,(R (R Z6266 u44 44) u108 108),Z1529,Z1529⟩,⟨Z2573,Z7248,Z2573,Z2573⟩,Z3267⟩,⟨⟨(R u80 Z753 80),(R Z4696 u120 120),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R Z1735 u38 38),Z6658,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2700,(R Z7685 u88 88),Z2700,Z2700⟩,Z3441⟩,⟨⟨Z1095,Z5377,Z1095,Z1095⟩,⟨(R u121 Z2093 121),(R (R Z6897 u70 70) u71 71),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2916 57),Z7849,(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4184,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z1403 27),(R Z6040 u70 70),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2392,(R (R Z7108 u71 71) u88 88),Z2392,Z2392⟩,Z3176⟩,⟨⟨Z565,Z4488,Z565,Z565⟩,⟨Z1546,(R (R Z6505 u44 44) u108 108),Z1546,Z1546⟩,⟨Z2606,Z7287,Z2606,Z2606⟩,Z3283⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z5048,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1791,(R (R Z6738 u68 68) u71 71),Z1791,Z1791⟩,⟨Z2758,(R (R Z7734 u44 44) u108 108),Z2758,Z2758⟩,Z3547⟩,⟨⟨(R u85 Z1189 85),(R Z5490 u120 120),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2160,(R Z6923 u70 70),Z2160,Z2160⟩,(R u121 Z2944 121),Z3810⟩⟩,⟨⟨⟨(R Z321 u8 8),Z4260,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1476,(R Z6128 u71 71),Z1476,Z1476⟩,⟨Z2438,(R (R (R Z7138 u44 44) u71 71) u108 108),Z2438,Z2438⟩,Z3197⟩,⟨⟨(R Z668 u69 69),Z4556,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1584 91),Z6564,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2649,Z7367,Z2649,Z2649⟩,(R Z3315 u120 120)⟩,⟨⟨(R u82 (R Z931 u81 81) 82),Z5116,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨(R u104 Z1856 104),(R (R Z6819 u68 68) u88 88),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2804 u102 102),Z7763,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3591⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R Z5748 u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2214,(R Z6986 u70 70),Z2214,Z2214⟩,(R u121 Z2976 121),Z3860⟩⟩,⟨⟨⟨Z472,Z4328,Z472,Z472⟩,⟨Z1509,Z6200,Z1509,Z1509⟩,⟨(R u57 Z2499 57),Z7177,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3233⟩,⟨⟨(R u80 Z701 80),Z4624,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R Z1632 u16 16),(R (R Z6638 u44 44) u108 108),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2666,(R Z7648 u88 88),Z2666,Z2666⟩,Z3375⟩,⟨⟨Z989,(R Z5204 u120 120),Z989,Z989⟩,⟨(R u37 Z1970 37),(R (R (R Z6864 u44 44) u68 68) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2857 u120 120),(R (R Z7819 u44 44) u108 108),(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z3644⟩,⟨⟨(R u82 Z1353 82),(R Z5857 u120 120),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u101 Z2313 101),(R (R (R Z7016 u44 44) u70 70) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3073 u44 44),Z3887⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4064,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z1371 27),(R Z5869 u120 120),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2325,(R (R (R Z7021 u44 44) u70 70) u108 108),Z2325,Z2325⟩,Z3089⟩,⟨⟨Z489,(R Z4356 u120 120),Z489,Z489⟩,⟨Z1514,Z6218,Z1514,Z1514⟩,⟨Z2552,Z7187,Z2552,Z2552⟩,Z3245⟩,⟨⟨(R u80 Z710 80),Z4652,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R Z1654 u88 88),(R (R Z6643 u44 44) u108 108),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2682,(R Z7656 u88 88),Z2682,Z2682⟩,Z3384⟩,⟨⟨(R Z1013 u18 18),(R Z5308 u120 120),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z6870 u68 68),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2864,(R (R Z7824 u44 44) u108 108),Z2864,Z2864⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4140,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z1392 91),(R (R (R Z6004 u44 44) u68 68) u108 108),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2367,(R Z7049 u71 71),Z2367,Z2367⟩,(R u121 Z3138 121)⟩,⟨⟨(R u27 Z531 27),Z4444,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1534,(R Z6457 u88 88),Z1534,Z1534⟩,⟨(R u82 Z2580 82),(R (R Z7258 u44 44) u108 108),(R u82 Z2580 82),(R u82 Z2580 82)⟩,Z3272⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z4716 u120 120),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R Z1759 u102 102),Z6696,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u101 Z2729 101),Z7694,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3465⟩,⟨⟨(R u85 (R u82 Z1126 82) 85),Z5405,(R u85 (R u82 Z1126 82) 85),(R u85 (R u82 Z1126 82) 85)⟩,⟨Z2112,(R Z6907 u70 70),Z2112,Z2112⟩,(R u121 Z2930 121),Z3763⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4208,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z1424 91),(R (R (R Z6073 u44 44) u70 70) u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2418,(R (R Z7115 u71 71) u88 88),Z2418,Z2418⟩,Z3182⟩,⟨⟨(R u80 Z603 80),Z4512,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1552,(R (R Z6542 u44 44) u108 108),Z1552,Z1552⟩,⟨Z2626,(R Z7339 u88 88),Z2626,Z2626⟩,Z3294⟩,⟨⟨(R (R Z852 u18 18) u21 21),(R Z5069 u120 120),(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨Z1814,(R Z6754 u68 68),Z1814,Z1814⟩,⟨Z2771,(R (R Z7748 u44 44) u108 108),Z2771,Z2771⟩,Z3566⟩,⟨⟨Z1208,Z5507,Z1208,Z1208⟩,⟨(R Z2165 u108 108),(R Z6931 u70 70),(R Z2165 u108 108),(R Z2165 u108 108)⟩,(R u57 Z2949 57),Z3823⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4280,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u85 Z1493 85),(R (R (R Z6143 u44 44) u71 71) u108 108),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2464,(R (R (R Z7154 u44 44) u71 71) u108 108),Z2464,Z2464⟩,Z3202⟩,⟨⟨Z677,Z4580,Z677,Z677⟩,⟨(R u91 Z1592 91),Z6582,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2655,(R (R Z7381 u44 44) u108 108),Z2655,Z2655⟩,Z3322⟩,⟨⟨(R u27 Z938 27),(R Z5161 u120 120),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u37 Z1885 37),(R (R (R Z6832 u44 44) u68 68) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2815,(R (R Z7776 u44 44) u108 108),Z2815,Z2815⟩,Z3615⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R Z5775 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2222,(R Z6995 u70 70),Z2222,Z2222⟩,(R u121 Z2981 121),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4080,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z1379 91),(R Z5874 u68 68),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2342,(R Z7026 u70 70),Z2342,Z2342⟩,(R Z3099 u108 108)⟩,⟨⟨Z501,Z4376,Z501,Z501⟩,⟨Z1518,Z6228,Z1518,Z1518⟩,⟨(R Z2563 u18 18),(R Z7233 u88 88),(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3259⟩,⟨⟨Z724,Z4668,Z724,Z724⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6647 u44 44) u108 108),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2689,(R (R (R Z7670 u44 44) u88 88) u108 108),Z2689,Z2689⟩,Z3390⟩,⟨⟨(R (R Z1040 u68 68) u88 88),(R Z5348 u120 120),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R u101 Z1996 101),(R Z6880 u68 68),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2872,(R (R Z7828 u44 44) u108 108),Z2872,Z2872⟩,Z3715⟩⟩,⟨⟨⟨Z88,Z4156,Z88,Z88⟩,⟨(R u27 Z1396 27),(R Z6009 u68 68),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2377 u102 102),(R (R Z7056 u71 71) u88 88),(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u91 Z548 91),Z4460,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1539,(R (R (R Z6468 u44 44) u88 88) u108 108),Z1539,Z1539⟩,⟨Z2584,(R (R Z7274 u44 44) u108 108),Z2584,Z2584⟩,Z3276⟩,⟨⟨(R u80 Z813 80),Z4732,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1763 u102 102),(R (R (R Z6719 u68 68) u70 70) u88 88),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u101 Z2738 101),(R (R Z7712 u44 44) u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3509⟩,⟨⟨Z1148,(R Z5412 u120 120),Z1148,Z1148⟩,⟨Z2135,(R Z6912 u70 70),Z2135,Z2135⟩,(R u121 Z2934 121),Z3778⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4228,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1428 91),(R Z6082 u70 70),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2429,(R (R (R Z7121 u44 44) u71 71) u108 108),Z2429,Z2429⟩,Z3187⟩,⟨⟨Z640,Z4528,Z640,Z640⟩,⟨(R u27 Z1560 27),Z6552,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2641,Z7347,Z2641,Z2641⟩,Z3302⟩,⟨⟨(R u82 Z923 82),Z5083,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1821,(R Z6760 u68 68),Z1821,Z1821⟩,⟨(R Z2778 u38 38),(R (R Z7752 u44 44) u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3572⟩,⟨⟨Z1216,Z5644,Z1216,Z1216⟩,⟨(R Z2169 u108 108),(R (R (R (R Z6975 u44 44) u70 70) u88 88) u108 108),(R Z2169 u108 108),(R Z2169 u108 108)⟩,(R u57 Z2953 57),Z3833⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4296,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1502,(R Z6166 u71 71),Z1502,Z1502⟩,⟨(R u80 Z2471 80),(R Z7159 u71 71),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3206⟩,⟨⟨Z681,Z4596,Z681,Z681⟩,⟨Z1606,(R (R Z6630 u44 44) u108 108),Z1606,Z1606⟩,⟨Z2659,Z7394,Z2659,Z2659⟩,Z3341⟩,⟨⟨(R u27 Z954 27),(R Z5179 u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1896 101),(R (R (R Z6841 u44 44) u68 68) u108 108),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2847,(R (R Z7780 u44 44) u108 108),Z2847,Z2847⟩,Z3632⟩,⟨⟨Z1330,(R Z5783 u120 120),Z1330,Z1330⟩,⟨(R u37 Z2284 37),(R Z6999 u70 70),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u57 (R u27 Z3014 27) 57),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4096,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z1383 91),(R Z5965 u68 68),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2351 u38 38),(R Z7030 u70 70),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R Z3103 u108 108)⟩,⟨⟨Z508,(R Z4408 u120 120),Z508,Z508⟩,⟨Z1526,Z6257,Z1526,Z1526⟩,⟨Z2568,(R (R Z7241 u44 44) u108 108),Z2568,Z2568⟩,Z3264⟩,⟨⟨Z740,Z4684,Z740,Z740⟩,⟨Z1712,(R (R Z6651 u44 44) u108 108),Z1712,Z1712⟩,⟨(R Z2696 u120 120),(R Z7678 u88 88),(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3434⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),Z5360,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u104 (R u72 Z2055 72) 104),(R (R Z6892 u70 70) u71 71),(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,⟨(R Z2884 u40 40),(R (R Z7832 u44 44) u108 108),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4172,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z1400 27),(R Z6034 u70 70),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2382,(R Z7064 u71 71),Z2382,Z2382⟩,Z3172⟩,⟨⟨(R u91 Z557 91),Z4476,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1543,(R Z6488 u88 88),Z1543,Z1543⟩,⟨Z2588,Z7279,Z2588,Z2588⟩,Z3280⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4980,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1787,(R (R Z6725 u68 68) u70 70),Z1787,Z1787⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7716 u44 44) u108 108),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3536⟩,⟨⟨Z1167,Z5431,Z1167,Z1167⟩,⟨Z2148,(R (R Z6920 u70 70) u88 88),Z2148,Z2148⟩,(R u121 Z2940 121),Z3786⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z4248,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1469 u21 21),(R Z6098 u70 70),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2433,(R Z7133 u71 71),Z2433,Z2433⟩,Z3194⟩,⟨⟨Z663,Z4544,Z663,Z663⟩,⟨(R u27 Z1571 27),Z6556,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2646,Z7359,Z2646,Z2646⟩,(R Z3311 u120 120)⟩,⟨⟨(R u82 Z928 82),Z5090,(R u82 Z928 82),(R u82 Z928 82)⟩,⟨(R u104 Z1845 104),(R Z6773 u68 68),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7758,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3578⟩,⟨⟨(R Z1225 u8 8),Z5735,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2193 u44 44),(R (R Z6979 u70 70) u88 88),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z2973 121),Z3854⟩⟩,⟨⟨⟨Z463,Z4312,Z463,Z463⟩,⟨Z1506,Z6194,Z1506,Z1506⟩,⟨(R u104 (R u80 Z2481 80) 104),(R Z7170 u71 71),(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,Z3210⟩,⟨⟨Z691,Z4612,Z691,Z691⟩,⟨(R Z1629 u16 16),(R (R Z6635 u44 44) u108 108),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2663,(R (R (R Z7645 u44 44) u88 88) u108 108),Z2663,Z2663⟩,Z3359⟩,⟨⟨(R u91 Z979 91),(R Z5187 u120 120),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R (R Z6849 u44 44) u68 68) u108 108),(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨(R Z2854 u120 120),Z7787,(R Z2854 u120 120),(R Z2854 u120 120)⟩,Z3639⟩,⟨⟨(R u82 Z1347 82),(R Z5848 u120 120),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u101 Z2307 101),(R Z7004 u70 70),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 (R u91 Z3040 91) 121),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4116,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z1388 91),(R Z5993 u68 68),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2356,(R (R Z7041 u71 71) u88 88),Z2356,Z2356⟩,(R u57 Z3118 57)⟩,⟨⟨Z512,Z4424,Z512,Z512⟩,⟨Z1530,(R (R Z6267 u44 44) u108 108),Z1530,Z1530⟩,⟨(R u82 Z2574 82),(R (R Z7250 u44 44) u108 108),(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3268⟩,⟨⟨(R u80 Z754 80),Z4700,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R Z1737 u38 38),Z6659,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u37 Z2703 37),Z7688,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3443⟩,⟨⟨Z1109,(R Z5378 u120 120),Z1109,Z1109⟩,⟨(R u121 Z2096 121),(R (R Z6898 u70 70) u71 71),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2923 57),Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4188,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z1404 27),(R (R Z6056 u70 70) u88 88),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2394,(R (R (R (R Z7111 u44 44) u71 71) u88 88) u108 108),Z2394,Z2394⟩,Z3178⟩,⟨⟨Z567,Z4496,Z567,Z567⟩,⟨Z1547,(R (R Z6506 u44 44) u108 108),Z1547,Z1547⟩,⟨Z2613,Z7289,Z2613,Z2613⟩,Z3284⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z5060,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨Z1799,(R (R (R (R Z6741 u44 44) u68 68) u71 71) u108 108),Z1799,Z1799⟩,⟨Z2760,Z7735,Z2760,Z2760⟩,Z3550⟩,⟨⟨(R (R Z1199 u71 71) u88 88),Z5491,(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨Z2161,(R (R (R Z6925 u44 44) u70 70) u108 108),Z2161,Z2161⟩,(R u121 Z2945 121),Z3811⟩⟩,⟨⟨⟨(R Z322 u8 8),Z4264,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1481 85),(R Z6134 u71 71),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R (R Z2458 u16 16) u44 44),(R Z7141 u71 71),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3198⟩,⟨⟨(R Z669 u69 69),Z4564,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1585 91),(R (R Z6573 u44 44) u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2651,(R (R Z7377 u44 44) u108 108),Z2651,Z2651⟩,(R Z3316 u120 120)⟩,⟨⟨(R u82 (R Z932 u81 81) 82),Z5117,(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z6820 u68 68) u88 88),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7764,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3595⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R Z5749 u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2217 u108 108),(R Z6988 u70 70),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2977 121),Z3861⟩⟩,⟨⟨⟨Z475,Z4332,Z475,Z475⟩,⟨Z1510,(R (R Z6205 u44 44) u108 108),Z1510,Z1510⟩,⟨(R u121 Z2516 121),Z7178,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3234⟩,⟨⟨Z703,Z4628,Z703,Z703⟩,⟨(R u80 Z1635 80),(R (R Z6639 u44 44) u108 108),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2667,(R Z7649 u88 88),Z2667,Z2667⟩,Z3376⟩,⟨⟨Z995,Z5205,Z995,Z995⟩,⟨(R u37 Z1971 37),(R (R (R Z6865 u44 44) u68 68) u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2858,(R (R Z7820 u44 44) u108 108),Z2858,Z2858⟩,Z3645⟩,⟨⟨Z1356,(R Z5858 u120 120),Z1356,Z1356⟩,⟨(R u101 Z2316 101),(R (R (R Z7017 u44 44) u70 70) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3074,Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4068,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u27 Z1374 27),(R Z5870 u120 120),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2329,(R Z7022 u70 70),Z2329,Z2329⟩,Z3091⟩,⟨⟨Z495,Z4360,Z495,Z495⟩,⟨Z1515,Z6219,Z1515,Z1515⟩,⟨Z2553,(R Z7228 u88 88),Z2553,Z2553⟩,Z3246⟩,⟨⟨(R u80 Z713 80),Z4656,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1659,(R (R Z6644 u44 44) u108 108),Z1659,Z1659⟩,⟨Z2683,(R (R (R Z7667 u44 44) u88 88) u108 108),Z2683,Z2683⟩,Z3385⟩,⟨⟨Z1014,(R Z5323 u120 120),Z1014,Z1014⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z6871 u68 68),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2866,(R (R Z7825 u44 44) u108 108),Z2866,Z2866⟩,Z3665⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4144,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u91 Z1393 91),(R Z6005 u68 68),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2368,(R Z7050 u71 71),Z2368,Z2368⟩,(R u121 Z3142 121)⟩,⟨⟨(R u91 Z541 91),Z4448,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1536,(R (R (R Z6465 u44 44) u88 88) u108 108),Z1536,Z1536⟩,⟨Z2581,Z7261,Z2581,Z2581⟩,Z3273⟩,⟨⟨(R u80 Z810 80),(R Z4720 u120 120),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R Z1760 u102 102),(R (R (R Z6713 u68 68) u70 70) u71 71),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u101 Z2732 101),Z7695,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3477⟩,⟨⟨(R u85 (R u82 Z1128 82) 85),(R Z5408 u120 120),(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨Z2117,(R Z6908 u70 70),Z2117,Z2117⟩,(R u121 Z2931 121),Z3764⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4212,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z1425 91),(R (R (R Z6074 u44 44) u70 70) u108 108),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2420,(R (R Z7116 u71 71) u88 88),Z2420,Z2420⟩,Z3183⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4516,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u27 Z1554 27),(R (R Z6543 u44 44) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2627,(R Z7340 u88 88),Z2627,Z2627⟩,Z3296⟩,⟨⟨(R u82 Z920 82),Z5071,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1815,(R (R (R Z6757 u44 44) u68 68) u108 108),Z1815,Z1815⟩,⟨(R Z2774 u38 38),(R (R Z7749 u44 44) u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3568⟩,⟨⟨Z1210,Z5587,Z1210,Z1210⟩,⟨(R Z2166 u108 108),(R (R Z6971 u70 70) u88 88),(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u57 Z2950 57),Z3824⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4284,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1496,(R (R (R Z6144 u44 44) u71 71) u108 108),Z1496,Z1496⟩,⟨(R u80 Z2465 80),(R (R (R Z7155 u44 44) u71 71) u108 108),(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3203⟩,⟨⟨Z678,Z4584,Z678,Z678⟩,⟨(R u91 Z1596 91),Z6585,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2656,(R (R Z7382 u44 44) u108 108),Z2656,Z2656⟩,Z3327⟩,⟨⟨(R u27 Z941 27),Z5165,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6833 u68 68),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2824,(R (R Z7777 u44 44) u108 108),Z2824,Z2824⟩,Z3616⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),Z5776,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2276,(R Z6996 u70 70),Z2276,Z2276⟩,(R u121 Z2982 121),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4084,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z1380 91),(R (R Z5926 u44 44) u108 108),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2345,(R Z7027 u70 70),Z2345,Z2345⟩,Z3100⟩,⟨⟨Z504,Z4380,Z504,Z504⟩,⟨Z1519,(R Z6245 u88 88),Z1519,Z1519⟩,⟨(R Z2564 u18 18),(R Z7234 u88 88),(R Z2564 u18 18),(R Z2564 u18 18)⟩,Z3260⟩,⟨⟨Z735,Z4672,Z735,Z735⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6648 u44 44) u108 108),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2693,(R (R (R Z7671 u44 44) u88 88) u108 108),Z2693,Z2693⟩,Z3415⟩,⟨⟨(R u85 Z1070 85),Z5349,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1998 101),(R (R Z6884 u70 70) u71 71),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2874,(R (R Z7829 u44 44) u108 108),Z2874,Z2874⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4160,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z1397 27),(R Z6011 u68 68),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2379 u102 102),(R Z7057 u71 71),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3155⟩,⟨⟨(R u91 Z550 91),Z4464,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1540,(R Z6469 u88 88),Z1540,Z1540⟩,⟨(R u82 Z2585 82),(R (R Z7275 u44 44) u108 108),(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3277⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4910,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨Z1765,(R (R Z6721 u68 68) u70 70),Z1765,Z1765⟩,⟨(R u101 Z2740 101),(R (R Z7713 u44 44) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3510⟩,⟨⟨Z1154,(R Z5413 u120 120),Z1154,Z1154⟩,⟨Z2137,(R Z6913 u70 70),Z2137,Z2137⟩,(R u121 Z2935 121),Z3780⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4232,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1429 91),(R Z6086 u70 70),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2430,(R Z7126 u71 71),Z2430,Z2430⟩,Z3188⟩,⟨⟨Z642,Z4532,Z642,Z642⟩,⟨(R u27 Z1565 27),Z6553,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2642,Z7349,Z2642,Z2642⟩,Z3303⟩,⟨⟨(R u82 Z924 82),(R Z5084 u120 120),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1822,(R Z6761 u68 68),Z1822,Z1822⟩,⟨(R Z2779 u38 38),(R (R Z7753 u44 44) u108 108),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3574⟩,⟨⟨Z1219,(R Z5648 u120 120),Z1219,Z1219⟩,⟨Z2170,(R (R Z6976 u70 70) u88 88),Z2170,Z2170⟩,(R u57 Z2954 57),Z3835⟩⟩,⟨⟨⟨(R u65 Z450 65),(R Z4300 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1503,(R Z6168 u71 71),Z1503,Z1503⟩,⟨(R u104 Z2475 104),(R Z7162 u71 71),(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3207⟩,⟨⟨Z688,Z4600,Z688,Z688⟩,⟨Z1621,(R (R Z6632 u44 44) u108 108),Z1621,Z1621⟩,⟨Z2660,(R (R (R Z7636 u44 44) u88 88) u108 108),Z2660,Z2660⟩,Z3351⟩,⟨⟨(R u91 Z967 91),Z5180,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1898 101),(R Z6842 u68 68),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2850,(R (R Z7781 u44 44) u108 108),Z2850,Z2850⟩,Z3633⟩,⟨⟨(R Z1331 u18 18),(R Z5803 u120 120),(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R u37 Z2285 37),(R Z7000 u70 70),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 (R u27 Z3015 27) 57),Z3879⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4100,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u91 Z1384 91),(R (R Z5981 u68 68) u88 88),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2353 u38 38),(R Z7032 u70 70),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3105⟩,⟨⟨Z509,Z4412,Z509,Z509⟩,⟨Z1527,Z6258,Z1527,Z1527⟩,⟨Z2570,Z7242,Z2570,Z2570⟩,Z3265⟩,⟨⟨(R Z747 u16 16),Z4688,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1726,(R (R Z6652 u44 44) u108 108),Z1726,Z1726⟩,⟨(R Z2698 u120 120),(R Z7679 u88 88),(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3437⟩,⟨⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R Z5369 u120 120),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R (R u104 (R Z2058 u102 102) 104) u120 120),(R (R (R (R Z6894 u44 44) u70 70) u71 71) u108 108),(R (R u104 (R Z2058 u102 102) 104) u120 120),(R (R u104 (R Z2058 u102 102) 104) u120 120)⟩,⟨(R Z2885 u40 40),Z7833,(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4176 u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u27 Z1401 27),(R Z6036 u70 70),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2388,(R Z7065 u71 71),Z2388,Z2388⟩,Z3173⟩,⟨⟨(R u91 Z558 91),Z4480,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1544,Z6494,Z1544,Z1544⟩,⟨Z2594,Z7282,Z2594,Z2594⟩,Z3281⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5003,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1788,(R (R Z6726 u68 68) u70 70),Z1788,Z1788⟩,⟨Z2753,(R (R Z7717 u44 44) u108 108),Z2753,Z2753⟩,Z3545⟩,⟨⟨(R Z1170 u21 21),Z5432,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2150,(R Z6921 u70 70),Z2150,Z2150⟩,(R u121 Z2942 121),Z3789⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z4252,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1470,(R Z6100 u70 70),Z1470,Z1470⟩,⟨Z2434,(R Z7134 u71 71),Z2434,Z2434⟩,Z3195⟩,⟨⟨(R Z665 u69 69),Z4548,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1572 27),Z6558,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2647,(R (R Z7363 u44 44) u108 108),Z2647,Z2647⟩,(R Z3312 u120 120)⟩,⟨⟨(R u82 Z929 82),Z5091,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1847,(R Z6775 u68 68),Z1847,Z1847⟩,⟨(R (R Z2802 u102 102) u120 120),Z7759,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,Z3579⟩,⟨⟨(R Z1227 u8 8),Z5737,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2194 u44 44),(R Z6982 u70 70),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 Z2974 121),Z3858⟩⟩,⟨⟨⟨Z469,Z4320,Z469,Z469⟩,⟨Z1507,Z6196,Z1507,Z1507⟩,⟨(R u57 Z2490 57),(R Z7172 u71 71),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3211⟩,⟨⟨(R u80 Z698 80),Z4616,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R Z1630 u16 16),(R (R Z6636 u44 44) u108 108),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2664,(R Z7646 u88 88),Z2664,Z2664⟩,Z3372⟩,⟨⟨(R u91 Z980 91),Z5190,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1958,(R Z6851 u68 68),Z1958,Z1958⟩,⟨(R Z2855 u120 120),Z7788,(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3641⟩,⟨⟨(R u82 Z1350 82),(R Z5849 u120 120),(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u101 Z2310 101),(R Z7005 u70 70),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 (R u91 Z3041 91) 121),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4124,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z1389 91),(R (R (R Z6001 u44 44) u68 68) u108 108),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2361,(R Z7042 u71 71),Z2361,Z2361⟩,(R u121 Z3132 121)⟩,⟨⟨(R u27 Z518 27),Z4428,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1531,(R (R Z6268 u44 44) u108 108),Z1531,Z1531⟩,⟨(R u82 Z2577 82),Z7251,(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3269⟩,⟨⟨(R u80 Z757 80),Z4704,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1752,Z6660,Z1752,Z1752⟩,⟨(R u37 Z2706 37),(R (R Z7690 u44 44) u108 108),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3446⟩,⟨⟨Z1110,Z5379,Z1110,Z1110⟩,⟨(R u121 Z2100 121),(R Z6901 u70 70),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z2925 57),Z3758⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z4192,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R u91 Z1421 91),(R Z6064 u70 70),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2398,(R (R Z7112 u71 71) u88 88),Z2398,Z2398⟩,Z3179⟩,⟨⟨Z579,(R Z4500 u120 120),Z579,Z579⟩,⟨Z1549,(R (R Z6508 u44 44) u108 108),Z1549,Z1549⟩,⟨Z2616,(R Z7333 u88 88),Z2616,Z2616⟩,Z3288⟩,⟨⟨(R u80 Z822 80),Z5061,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1801,(R (R Z6743 u68 68) u71 71),Z1801,Z1801⟩,⟨Z2764,Z7736,Z2764,Z2764⟩,Z3551⟩,⟨⟨Z1202,Z5493,Z1202,Z1202⟩,⟨Z2162,(R Z6926 u70 70),Z2162,Z2162⟩,Z2946,Z3813⟩⟩,⟨⟨⟨(R Z323 u8 8),Z4268,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1482 85),(R Z6136 u71 71),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u44 44),(R Z7142 u71 71),(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R (R Z2460 u16 16) u40 40) u44 44)⟩,Z3199⟩,⟨⟨(R Z670 u69 69),Z4568,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1586 91),(R (R Z6574 u44 44) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2652,(R (R Z7378 u44 44) u108 108),Z2652,Z2652⟩,Z3317⟩,⟨⟨(R u82 (R Z933 u81 81) 82),Z5127,(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨(R u37 Z1879 37),(R (R (R (R Z6822 u44 44) u68 68) u88 88) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2806,Z7765,Z2806,Z2806⟩,Z3603⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),Z5750,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2219 u108 108),(R Z6989 u70 70),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2978 121),Z3862⟩⟩,⟨⟨⟨Z478,Z4344,Z478,Z478⟩,⟨Z1511,(R (R Z6206 u44 44) u108 108),Z1511,Z1511⟩,⟨(R Z2537 u81 81),(R (R Z7181 u44 44) u108 108),(R Z2537 u81 81),(R Z2537 u81 81)⟩,Z3239⟩,⟨⟨Z704,(R Z4636 u120 120),Z704,Z704⟩,⟨(R u80 Z1642 80),(R (R Z6640 u44 44) u108 108),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2675,(R Z7650 u88 88),Z2675,Z2675⟩,Z3378⟩,⟨⟨Z1006,(R Z5243 u120 120),Z1006,Z1006⟩,⟨(R u37 Z1972 37),(R (R (R Z6866 u44 44) u68 68) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2860,(R (R Z7821 u44 44) u108 108),Z2860,Z2860⟩,Z3649⟩,⟨⟨(R u27 Z1363 27),(R Z5863 u120 120),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2317 101),(R (R (R Z7018 u44 44) u70 70) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R Z3075 u44 44),(R Z3958 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26926 ok26926)
