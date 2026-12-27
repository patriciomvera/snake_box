import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s23947 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326257) (lf 57349) (lf 57349)) (node (lf 122606218043535) (lf 7895918118056491204636) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557073053) (lf 122055723565076) (lf 106115557073053) (lf 106115557073053)) (lf 134706081079461)) (node (node (lf 756688309476966532) (lf 3391859) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 6641602578041397330052) (lf 9298023803242437673012) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6912925767) (lf 103364830920736) (lf 6912925767) (lf 6912925767)) (lf 62129856929839)) (node (node (lf 83418980840616371656237060) (lf 837756401438113822) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 131403384938639) (lf 6493974566855176880140) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 122059750096976) (lf 14430134419) (lf 14430134419)) (lf 16980549845)) (node (node (lf 8043618172539877081226) (lf 1116999922454822970) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362543145) (lf 107761669537806) (lf 4362543145) (lf 4362543145)) (node (lf 139103053717661) (lf 8191345275000580702288) (lf 139103053717661) (lf 139103053717661)) (lf 17114734817))) (node (node (node (lf 1597573) (lf 3375425) (lf 1597573) (lf 1597573)) (node (lf 53330676293657) (lf 7084360458003596869660) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523341871) (lf 96767358402586) (lf 8523341871) (lf 8523341871)) (lf 1071983720075411622)) (node (node (lf 9961448981879698046982) (lf 3359103) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1384489) (lf 103363220307976) (lf 1384489) (lf 1384489)) (node (lf 663561) (lf 130852622024736) (lf 663561) (lf 663561)) (lf 8855513644349823500462)) (node (node (lf 2080579607) (lf 878300894658461736) (lf 2080579607) (lf 2080579607)) (node (lf 62126769446953) (lf 122055186694156) (lf 62126769446953) (lf 62126769446953)) (node (lf 1098999269653364884) (lf 8117450194722365145136) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16980599003)) (node (node (lf 51129505521677) (lf 1080980471888609364) (lf 51129505521677) (lf 51129505521677)) (node (lf 9150449853405299277976) (lf 8191237152325639897102) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 123710025162911) (lf 1144050660901912768))) (node (node (node (lf 2483134469) (lf 3342673) (lf 2483134469) (lf 2483134469)) (node (lf 15101075617) (lf 7084324430306089467934) (lf 15101075617) (lf 15101075617)) (node (lf 35738221944865) (lf 107762474844186) (lf 35738221944865) (lf 35738221944865)) (lf 991273)) (node (node (lf 10805682313) (lf 1008889888743620632) (lf 10805682313) (lf 10805682313)) (node (lf 1417261) (lf 120955406614536) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 107763145932836) (lf 1695823) (lf 1695823)) (lf 132507192107185)) (node (node (lf 18143619751945) (lf 837764098019508268) (lf 18143619751945) (lf 18143619751945)) (node (lf 16174686377) (lf 108861046964236) (lf 16174686377) (lf 16174686377)) (node (lf 6376104027) (lf 8117450201319434911804) (lf 6376104027) (lf 6376104027)) (lf 16980599005)) (node (node (lf 121506840682645) (lf 1035953271707844708) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738222026781) (lf 7674539170375017906196) (lf 35738222026781) (lf 35738222026781)) (lf 53332555735073) (lf 3162383))) (node (node (node (lf 1006706695) (lf 3318163) (lf 1006706695) (lf 1006706695)) (node (lf 88255274414894044227608580) (lf 9298023798844391161900) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 565315) (lf 7231862355198526914592) (lf 565315) (lf 565315)) (lf 13429734148749317144620)) (node (node (lf 1812111379) (lf 864776899690758172) (lf 1812111379) (lf 1812111379)) (node (lf 130303739076749) (lf 5903624713299868942348) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714439) (lf 129754184122416) (lf 16040714439) (lf 16040714439)) (lf 1859795)) (node (node (lf 828750302635278484) (lf 1080959577409585198) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1098981675520925844) (lf 7674512145478718750734) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 68725718605853) (lf 129755526299716) (lf 68725718605853) (lf 68725718605853)) (lf 14093884496544365527102)) (node (node (lf 17044242358287) (lf 1135043458626453624) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570810909) (lf 122055723565076) (lf 68723570810909) (lf 68723570810909)) (lf 15504023779) (lf 3195163)))) (node (node (node (node (lf 548869) (lf 3506485) (lf 548869) (lf 548869)) (node (lf 8191210140627843104910) (lf 8855193845887406506012) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139100905971869) (lf 6051252716781923729434) (lf 139100905971869) (lf 139100905971869)) (lf 1099008066820260004)) (node (node (lf 221195) (lf 3408249) (lf 221195) (lf 221195)) (node (lf 8412526040113556504708) (lf 8855473108646722584676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575865442498) (lf 8117450185926272122912) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 69826438324271)) (node (node (lf 99516339658901) (lf 963877533244899358) (lf 99516339658901) (lf 99516339658901)) (node (lf 1071961176731410574) (lf 8117288045344570212364) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 51132995510293) (lf 1818718) (lf 51132995510293) (lf 51132995510293)) (lf 16443416757)) (node (node (lf 33537319477275) (lf 1026926277485690944) (lf 33537319477275) (lf 33537319477275)) (node (lf 8120639529) (lf 129751902421006) (lf 8120639529) (lf 8120639529)) (node (lf 1135028616763703452) (lf 8781713142954398154832) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 16980582625))) (node (node (node (lf 1597575) (lf 3522881) (lf 1597575) (lf 1597575)) (node (lf 10625756967207516209176) (lf 7084387479601361141788) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953575583) (lf 1261594) (lf 12953575583) (lf 12953575583)) (lf 991335)) (node (node (lf 11745353871) (lf 3506559) (lf 11745353871) (lf 11745353871)) (node (lf 2751766537) (lf 96766150443016) (lf 2751766537) (lf 2751766537)) (node (lf 876635) (lf 108862657576996) (lf 876635) (lf 876635)) (lf 7584211053)) (node (node (lf 5838725143) (lf 963877533915988008) (lf 5838725143) (lf 5838725143)) (node (lf 11216124835161333678120) (lf 7674638245168773726220) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1761367) (lf 114361021104176) (lf 1761367) (lf 1761367)) (lf 16846250171)) (node (node (lf 51131384569877) (lf 1144030866671910996) (lf 51131384569877) (lf 51131384569877)) (node (lf 11585104751533025091610) (lf 8117504219226196017166) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 140202699612319) (lf 3514795))) (node (node (node (lf 4630814725) (lf 3424599) (lf 4630814725) (lf 4630814725)) (node (lf 11208532131) (lf 9150611973642008690728) (lf 11208532131) (lf 11208532131)) (node (lf 11806208975238779502624) (lf 8117459189826991996954) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 7449960547)) (node (node (lf 14027202701) (lf 1080947482781679640) (lf 14027202701) (lf 14027202701)) (node (lf 33538393350157) (lf 5460875833932270125068) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436465167) (lf 8117459195324550135844) (lf 5436465167) (lf 5436465167)) (lf 16175177905)) (node (node (lf 10330428896601853558792) (lf 963864887586111532) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33538661720085) (lf 8117504218126684389388) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107586587) (lf 120958896275516) (lf 6107586587) (lf 6107586587)) (lf 16980549853)) (node (node (lf 121508719730837) (lf 1117018065000661092) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570860085) (lf 6936696429023057936404) (lf 68723570860085) (lf 68723570860085)) (lf 123710025212113) (lf 3293455))) (node (node (node (lf 4764852231) (lf 3539297) (lf 4764852231) (lf 4764852231)) (node (lf 99517413499043) (lf 9298113870836938735660) (lf 99517413499043) (lf 99517413499043)) (node (lf 1614019) (lf 96767761055776) (lf 1614019) (lf 1614019)) (lf 132507057873125)) (node (node (lf 10403094675) (lf 1008892087766876188) (lf 10403094675) (lf 10403094675)) (node (lf 1062952877965025420) (lf 8117234002149041668108) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 16040714383) (lf 120958896275516) (lf 16040714383) (lf 16040714383)) (lf 8121131093)) (node (node (lf 1269787) (lf 878307492533633076) (lf 1269787) (lf 1269787)) (node (lf 466967) (lf 6051252710184853962766) (lf 466967) (lf 466967)) (node (lf 68725718556701) (lf 120959567364166) (lf 68725718556701) (lf 68725718556701)) (lf 17114718399)) (node (node (lf 86441664369572064459407374) (lf 6346436649659320827928) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115557187765) (lf 96766955749396) (lf 106115557187765) (lf 106115557187765)) (lf 15504007331) (lf 3490079)))) (node (node (node (node (lf 548871) (lf 3506487) (lf 548871) (lf 548871)) (node (lf 35736342749213) (lf 7084324429206577840156) (lf 35736342749213) (lf 35736342749213)) (node (lf 9298023808194401632412) (lf 7674566195271317061658) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1099008066820014244)) (node (node (lf 1155085) (lf 3539321) (lf 1155085) (lf 1155085)) (node (lf 3154452519) (lf 7674476113383164837896) (lf 3154452519) (lf 3154452519)) (node (lf 8486466157489704943750) (lf 114359947362336) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 132507192090855)) (node (node (lf 117110136348821) (lf 1026927928028200990) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737416622125) (lf 8191093036038052151308) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510330785941) (lf 129757136912476) (lf 121510330785941) (lf 121510330785941)) (lf 2056315)) (node (node (lf 51129237069845) (lf 1080971125838446656) (lf 51129237069845) (lf 51129237069845)) (node (lf 12416622745) (lf 96766553096206) (lf 12416622745) (lf 12416622745)) (node (lf 53332690001951) (lf 129757271130206) (lf 53332690001951) (lf 53332690001951)) (lf 16712081633))) (node (node (node (lf 1335443) (lf 3162439) (lf 1335443) (lf 1335443)) (node (lf 12953329823) (lf 8265006121918684200988) (lf 12953329823) (lf 12953329823)) (node (lf 17114325179) (lf 130852219371546) (lf 17114325179) (lf 17114325179)) (lf 925797)) (node (node (lf 10805698701) (lf 878287699444989976) (lf 10805698701) (lf 10805698701)) (node (lf 101716705222821) (lf 108860778528776) (lf 101716705222821) (lf 101716705222821)) (node (lf 1925327) (lf 122056797306916) (lf 1925327) (lf 1925327)) (lf 7584210993)) (node (node (lf 14429659287) (lf 1080971124227833896) (lf 14429659287) (lf 14429659287)) (node (lf 106114751783081) (lf 8707655913298387664908) (lf 106114751783081) (lf 106114751783081)) (node (lf 122609976631495) (lf 120958090969136) (lf 122609976631495) (lf 122609976631495)) (lf 68727732019293)) (node (node (lf 121506840682651) (lf 1026943869671735392) (lf 121506840682651) (lf 121506840682651)) (node (lf 104466222637210) (lf 120955809267726) (lf 104466222637210) (lf 104466222637210)) (lf 9371954918371161194654) (lf 3211529))) (node (node (node (lf 13221568645) (lf 3195229) (lf 13221568645) (lf 13221568645)) (node (lf 29140078370853) (lf 6862999537914772619308) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557105825) (lf 8781587012478017601562) (lf 106115557105825) (lf 106115557105825)) (lf 16040943843)) (node (node (lf 14027202721) (lf 756690508633669660) (lf 14027202721) (lf 14027202721)) (node (lf 59926403915789) (lf 7231763265011608305676) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449862223) (lf 122056797306916) (lf 7449862223) (lf 7449862223)) (lf 1007733)) (node (node (lf 84122774184073) (lf 1116987274916986924) (lf 84122774184073) (lf 84122774184073)) (node (lf 103916265447589) (lf 120955675049996) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832853147) (lf 8191345264005464424508) (lf 14832853147) (lf 14832853147)) (lf 139104664527069)) (node (node (lf 8117414157133615939724) (lf 1144039662764933220) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738221977645) (lf 8707583860102396117012) (lf 35738221977645) (lf 35738221977645)) (lf 123710025113761) (lf 3227925))) (node (node (node (lf 13355786375) (lf 3260781) (lf 13355786375) (lf 13355786375)) (node (lf 95119098552453) (lf 8855464070661142249516) (lf 95119098552453) (lf 95119098552453)) (node (lf 1613893) (lf 120957017227296) (lf 1613893) (lf 1613893)) (lf 139104396091565)) (node (node (lf 945840594210685075) (lf 1116978478823964700) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 61026184060943) (lf 6493947545257412608012) (lf 61026184060943) (lf 61026184060943)) (node (lf 16175079633) (lf 120959433146436) (lf 16175079633) (lf 16175079633)) (lf 8389566517)) (node (node (lf 85232590957989897477251082) (lf 1035935128759353396) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1515671) (lf 7674566188674247294990) (lf 1515671) (lf 1515671)) (node (lf 12839492372788973043740) (lf 8191345269503022563398) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 140203773386943)) (node (node (lf 122606352326811) (lf 9150341748868272947224) (lf 122606352326811) (lf 122606352326811)) (node (lf 103916399665309) (lf 8781496937186935144468) (lf 103916399665309) (lf 103916399665309)) (lf 7315693637) (lf 3326241)))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 1106053) (lf 1106053)) (node (lf 53330676293663) (lf 9297933718055750565916) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362592287) (lf 7231862351899992031258) (lf 4362592287) (lf 4362592287)) (lf 131407143297191)) (node (node (lf 9887652997285959254020) (lf 3391869) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15503532199) (lf 84671522357256) (lf 15503532199) (lf 15503532199)) (node (lf 663623) (lf 8781587015776552484896) (lf 663623) (lf 663623)) (lf 140203907735759)) (node (node (lf 7822230218758660702340) (lf 1144001176099864606) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62126769446959) (lf 108861046964236) (lf 62126769446959) (lf 62126769446959)) (node (lf 134705007206549) (lf 130857722298476) (lf 134705007206549) (lf 134705007206549)) (lf 8523833435)) (node (node (lf 18143888187405) (lf 1008922877850550356) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711688377) (lf 103363622961166) (lf 16711688377) (lf 16711688377)) (lf 105785658228184424664186958) (lf 1144052860462170336))) (node (node (node (lf 872488965) (lf 3178833) (lf 872488965) (lf 872488965)) (node (lf 15100813469) (lf 9371909845535072895004) (lf 15100813469) (lf 15100813469)) (node (lf 9371810785588751483038) (lf 7231970438291049119770) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 827433)) (node (node (lf 14026924169) (lf 783709907374686232) (lf 14026924169) (lf 14026924169)) (node (lf 828759099802173604) (lf 8117504215927661133832) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1925339) (lf 96768029491236) (lf 1925339) (lf 1925339)) (lf 62129722499121)) (node (node (lf 14429708439) (lf 1144021519011135528) (lf 14429708439) (lf 14429708439)) (node (lf 11879686313) (lf 7305793435686459179020) (lf 11879686313) (lf 11879686313)) (node (lf 122060220809366) (lf 8191345257408394657840) (lf 122060220809366) (lf 122060220809366)) (lf 14020088513050675216444)) (node (node (lf 103914386186381) (lf 1117015865977405536) (lf 103914386186381) (lf 103914386186381)) (node (lf 137451705688218) (lf 8781650056275731136526) (lf 137451705688218) (lf 137451705688218)) (lf 1843297) (lf 3244301))) (node (node (node (lf 11074183301) (lf 3162463) (lf 11074183301) (lf 11074183301)) (node (lf 88253503491431971867082756) (lf 7084387488397454164012) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953526449) (lf 130852219371546) (lf 12953526449) (lf 12953526449)) (lf 68726792478765)) (node (node (lf 936845490254889100) (lf 810733704162213916) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 130304007577765) (lf 8190993956846249820172) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966989007) (lf 103365904662576) (lf 14966989007) (lf 14966989007)) (lf 2007267)) (node (node (lf 101715094446217) (lf 878300895061114926) (lf 101715094446217) (lf 101715094446217)) (node (lf 134702859460773) (lf 8707854071681992327180) (lf 134702859460773) (lf 134702859460773)) (node (lf 14698569883) (lf 114362363281476) (lf 14698569883) (lf 14698569883)) (lf 69827243663455)) (node (node (lf 18144022454287) (lf 1117024658312331376) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723839311917) (lf 108861583835156) (lf 68723839311917) (lf 68723839311917)) (lf 15101304993) (lf 3424537))) (node (node (node (lf 1122313) (lf 3211631) (lf 1122313) (lf 1122313)) (node (lf 99517413499013) (lf 9298239972726016966702) (lf 99517413499013) (lf 99517413499013)) (node (lf 116561454579844) (lf 7231916398394055458848) (lf 116561454579844) (lf 116561454579844)) (lf 1135039063399415980)) (node (node (lf 46732801187861) (lf 756691608145297438) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318524477583) (lf 7674539165976971395084) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430150867) (lf 120959567364166) (lf 14430150867) (lf 14430150867)) (lf 16712114405)) (node (node (lf 6862900449933387776138) (lf 954870335869190202) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 104465954029718) (lf 7305649321597894688782) (lf 104465954029718) (lf 104465954029718)) (node (lf 139103053766813) (lf 120960238452816) (lf 139103053766813) (lf 139103053766813)) (lf 17114833121)) (node (node (lf 87421577519247) (lf 7822203197156533583896) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100906021021) (lf 114359142055956) (lf 139100906021021) (lf 139100906021021)) (lf 130307497681093) (lf 3440943))))) (node (node (node (node (node (lf 90117) (lf 3375413) (lf 90117) (lf 90117)) (node (lf 7010483411371519295630) (lf 8264852999531353325596) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139101174472877) (lf 129752305074196) (lf 139101174472877) (lf 139101174472877)) (lf 130307497435301)) (node (node (lf 1138699) (lf 3539315) (lf 1138699) (lf 1138699)) (node (lf 8412526040113757855906) (lf 9298023806540972556346) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 6912794631) (lf 8117414157129253093408) (lf 6912794631) (lf 6912794631)) (lf 69826572574823)) (node (node (lf 117108257235091) (lf 878304192522305566) (lf 117108257235091) (lf 117108257235091)) (node (lf 131404458745999) (lf 6936696424625011425292) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698569875) (lf 129756331606096) (lf 14698569875) (lf 14698569875)) (lf 16980549813)) (node (node (lf 1286173) (lf 1135014320964337722) (lf 1286173) (lf 1286173)) (node (lf 4362543129) (lf 114358739402766) (lf 4362543129) (lf 4362543129)) (node (lf 1135030266232520916) (lf 8781641085360360095824) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 17114734785))) (node (node (node (lf 1138823) (lf 3408193) (lf 1138823) (lf 1138823)) (node (lf 10625612834976808796184) (lf 8264952078723155656732) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8523341855) (lf 103364428267546) (lf 8523341855) (lf 8523341855)) (lf 843877)) (node (node (lf 9961593097067773902854) (lf 3383707) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 26940786663433) (lf 114358336749576) (lf 26940786663433) (lf 26940786663433)) (node (lf 745551) (lf 96768029491236) (lf 745551) (lf 745551)) (lf 9372026984762365821102)) (node (node (lf 1677910023) (lf 837761898996252712) (lf 1677910023) (lf 1677910023)) (node (lf 11215908654132681343016) (lf 129751768203276) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1098995421161226388) (lf 8191237171017337569328) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16980598971)) (node (node (lf 51131384602653) (lf 1117009268907638868) (lf 51131384602653) (lf 51131384602653)) (node (lf 1531963) (lf 108861181181966) (lf 1531963) (lf 1531963)) (lf 123710025097375) (lf 1135043461647171776))) (node (node (node (lf 4630618117) (lf 3391829) (lf 4630618117) (lf 4630618117)) (node (lf 8265006124671624773784) (lf 8855301933377975222302) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 96716463925156082222497824) (lf 8191237158922709663770) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 1925227)) (node (node (lf 11879424137) (lf 1008913529116033048) (lf 11879424137) (lf 11879424137)) (node (lf 33538393350181) (lf 122054918258696) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436465223) (lf 8117450188125295378468) (lf 5436465223) (lf 5436465223)) (lf 16175194321)) (node (node (lf 31338296188949) (lf 878304193461829676) (lf 31338296188949) (lf 31338296188949)) (node (lf 16174817457) (lf 8117459182130410602508) (lf 16174817457) (lf 16174817457)) (node (lf 6241869851) (lf 108864268189756) (lf 6241869851) (lf 6241869851)) (lf 139105067180253)) (node (node (lf 121508719763613) (lf 1080989264223535204) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311931) (lf 84672327663636) (lf 68723839311931) (lf 68723839311931)) (lf 1585320401457348640) (lf 3211535))) (node (node (node (lf 4764803079) (lf 3342687) (lf 4764803079) (lf 4764803079)) (node (lf 95119098552483) (lf 9371810775139363586092) (lf 95119098552483) (lf 95119098552483)) (node (lf 581699) (lf 90170691190816) (lf 581699) (lf 581699)) (lf 13429788193594314407980)) (node (node (lf 5570207763) (lf 954848892238331932) (lf 5570207763) (lf 5570207763)) (node (lf 130304812884109) (lf 6936642381429482881036) (lf 130304812884109) (lf 130304812884109)) (node (lf 13893165199) (lf 107764756545596) (lf 13893165199) (lf 13893165199)) (lf 137455329886418)) (node (node (lf 828746454143238280) (lf 1116999921649516590) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1098979476296204436) (lf 7231817309306648477710) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 68725987057749) (lf 130855037943876) (lf 68725987057749) (lf 68725987057749)) (lf 17114816751)) (node (node (lf 34636696870927) (lf 6198808653873847435288) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723570745373) (lf 129752305074196) (lf 68723570745373) (lf 68723570745373)) (lf 15772459235) (lf 3277083)))) (node (node (node (node (lf 90119) (lf 3522869) (lf 90119) (lf 90119)) (node (lf 8191210140627843072142) (lf 9150341751067296202780) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139100905906333) (lf 87971265249306) (lf 139100905906333) (lf 139100905906333)) (lf 1062975421309026468)) (node (node (lf 1155211) (lf 3424633) (lf 1155211) (lf 1155211)) (node (lf 8412526040113757855876) (lf 9150621013826612281444) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 963883583311200390) (lf 8191237162221244547104) (lf 963883583311200390) (lf 963883583311200390)) (lf 110621361578709332567834702)) (node (node (lf 117108525703317) (lf 1008893187278503966) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715618958) (lf 8191075021639542636556) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12544308438262509879316) (lf 1933420) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 9298276040562678857908)) (node (node (lf 51129505521691) (lf 1026927930309902400) (lf 51129505521691) (lf 51129505521691)) (node (lf 8120639513) (lf 130851414065166) (lf 8120639513) (lf 8120639513)) (node (lf 1135030266232471708) (lf 122060555403356) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 16980582593))) (node (node (node (lf 1204363) (lf 3547567) (lf 1204363) (lf 1204363)) (node (lf 10805829789) (lf 8264979100320919928860) (lf 10805829789) (lf 10805829789)) (node (lf 17114341567) (lf 120956614574106) (lf 17114341567) (lf 17114341567)) (lf 8121016361)) (node (node (lf 13892837519) (lf 3539327) (lf 13892837519) (lf 13892837519)) (node (lf 3288670217) (lf 7231970428395444469768) (lf 3288670217) (lf 3288670217)) (node (lf 12175328519692063621130) (lf 114360215797796) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 62129856946257)) (node (node (lf 10268893331) (lf 1026913083346157608) (lf 10268893331) (lf 10268893331)) (node (lf 11216124835161333661736) (lf 96766418878476) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1540282755446358038) (lf 8117504237917893689392) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 16846119099)) (node (node (lf 51131384569869) (lf 1008923977362178134) (lf 51131384569869) (lf 51131384569869)) (node (lf 105016045559963) (lf 8191291195521168441358) (lf 105016045559963) (lf 105016045559963)) (lf 140202699579551) (lf 3547567))) (node (node (node (lf 9463472261) (lf 3490135) (lf 9463472261) (lf 9463472261)) (node (lf 15235063971) (lf 8855473075661373751336) (lf 15235063971) (lf 15235063971)) (node (lf 11806208975238511067168) (lf 114359544709146) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 16040960235)) (node (node (lf 11879587977) (lf 1116999920173121560) (lf 11879587977) (lf 11879587977)) (node (lf 59927477755949) (lf 5682236762817187397644) (lf 59927477755949) (lf 59927477755949)) (node (lf 6375989319) (lf 8707755005684329529380) (lf 6375989319) (lf 6375989319)) (lf 132507057660081)) (node (node (lf 10330428900450345598984) (lf 1008900883859898412) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11363716799950966136868) (lf 8191291194421656813580) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14967087323) (lf 122058407919676) (lf 14967087323) (lf 14967087323)) (lf 16980484317)) (node (node (lf 121508719730829) (lf 1135032459752079460) (lf 121508719730829) (lf 121508719730829)) (node (lf 33539064438813) (lf 7674566191972782178324) (lf 33539064438813) (lf 33539064438813)) (lf 15101321437) (lf 3326223))) (node (node (node (lf 9597689991) (lf 3178861) (lf 9597689991) (lf 9597689991)) (node (lf 125905692565667) (lf 8855401020266358947884) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630403) (lf 103364830920736) (lf 1630403) (lf 1630403)) (lf 139104127639781)) (node (node (lf 14161191059) (lf 1008913529384468508) (lf 14161191059) (lf 14161191059)) (node (lf 1062952877763625100) (lf 5903651734897633214476) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1712209) (lf 129754989428796) (lf 1712209) (lf 1712209)) (lf 8121131061)) (node (node (lf 32437673631771) (lf 954870335466537012) (lf 32437673631771) (lf 32437673631771)) (node (lf 1396149973103722518) (lf 87970459942926) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 12839492374438441861204) (lf 122059079008326) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 17114587327)) (node (node (lf 88521357615255) (lf 8412471985918548705304) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557187757) (lf 103364025614356) (lf 106115557187757) (lf 106115557187757)) (lf 15772442787) (lf 3178785)))) (node (node (node (node (lf 286739) (lf 3522871) (lf 286739) (lf 286739)) (node (lf 53328528793629) (lf 7822194192156302082076) (lf 53328528793629) (lf 53328528793629)) (node (lf 9298023808193998979228) (lf 87971265249306) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1892455)) (node (node (lf 1206980094170578948) (lf 3187075) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 3154436131) (lf 76974940848136) (lf 3154436131) (lf 3154436131)) (node (lf 5436399685) (lf 8117504229121800667168) (lf 5436399685) (lf 5436399685)) (lf 140203907735787)) (node (node (lf 6641530511650192507012) (lf 1080950781316562974) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62125695688749) (lf 8707601870102859120652) (lf 62125695688749) (lf 62125695688749)) (node (lf 117112149942421) (lf 130856648556636) (lf 117112149942421) (lf 117112149942421)) (lf 8523849851)) (node (node (lf 33537051025421) (lf 1116999922857476160) (lf 33537051025421) (lf 33537051025421)) (node (lf 16711622837) (lf 8117360104038119899150) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701855) (lf 130856782774366) (lf 69825498701855) (lf 69825498701855)) (lf 16712081601))) (node (node (node (lf 1597587) (lf 3162443) (lf 1597587) (lf 1597587)) (node (lf 15100813471) (lf 8855301932278463594524) (lf 15100813471) (lf 15100813471)) (node (lf 12819226783) (lf 7674638252865355120666) (lf 12819226783) (lf 12819226783)) (lf 7584129065)) (node (node (lf 14026924173) (lf 711652313336627224) (lf 14026924173) (lf 14026924173)) (node (lf 97318121808009) (lf 8117459179931387346952) (lf 97318121808009) (lf 97318121808009)) (node (lf 1695883) (lf 130852890460196) (lf 1695883) (lf 1695883)) (lf 62129856716849)) (node (node (lf 10671546515) (lf 1116999921246863400) (lf 10671546515) (lf 10671546515)) (node (lf 11879702697) (lf 103363488743436) (lf 11879702697) (lf 11879702697)) (node (lf 118211661586583) (lf 122057602613296) (lf 118211661586583) (lf 118211661586583)) (lf 68727329366109)) (node (node (lf 86322065875085) (lf 1026943873429831776) (lf 86322065875085) (lf 86322065875085)) (node (lf 137451705696443) (lf 122055320911886) (lf 137451705696443) (lf 137451705696443)) (lf 9371954918371161129118) (lf 3227913))) (node (node (node (lf 10000375941) (lf 3277149) (lf 10000375941) (lf 10000375941)) (node (lf 55528357437477) (lf 7084360466799689891884) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953559217) (lf 120956614574106) (lf 12953559217) (lf 12953559217)) (lf 16846282987)) (node (node (lf 792721504878035080) (lf 774704907143184412) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 59927477723149) (lf 7674485122781442850828) (lf 59927477723149) (lf 59927477723149)) (node (lf 6375989263) (lf 129753378816036) (lf 6375989263) (lf 6375989263)) (lf 1007699)) (node (node (lf 88520954929289) (lf 1116999921515298860) (lf 88520954929289) (lf 88520954929289)) (node (lf 101716973625493) (lf 122055186694156) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967070931) (lf 8707854098070271393852) (lf 14967070931) (lf 14967070931)) (lf 139104127525053)) (node (node (lf 8117414155484147122316) (lf 1080990367493259366) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35738221977629) (lf 90169885884436) (lf 35738221977629) (lf 35738221977629)) (lf 15101321377) (lf 3277077))) (node (node (node (lf 13355835527) (lf 3309933) (lf 13355835527) (lf 13355835527)) (node (lf 125905692598437) (lf 9150666019036560490540) (lf 125905692598437) (lf 125905692598437)) (node (lf 6778691653) (lf 122056528871456) (lf 6778691653) (lf 6778691653)) (lf 139104127590573)) (node (node (lf 1220629) (lf 1116999920441557020) (lf 1220629) (lf 1220629)) (node (lf 61026049777679) (lf 6936669403027247153164) (lf 61026049777679) (lf 61026049777679)) (node (lf 131956429430990) (lf 122058944790596) (lf 131956429430990) (lf 131956429430990)) (lf 7852564533)) (node (node (lf 85232590957988797898440714) (lf 1080971125033140276) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564839) (lf 87970459942926) (lf 1564839) (lf 1564839)) (node (lf 12839492374438441811996) (lf 8707854103567829532742) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 1148555359906676926)) (node (node (lf 122606352326807) (lf 8412490000317058220056) (lf 122606352326807) (lf 122606352326807)) (node (lf 139100906021045) (lf 107762072190996) (lf 139100906021045) (lf 139100906021045)) (lf 7315693605) (lf 3195173)))) (node (node (node (node (lf 1138821) (lf 3277117) (lf 1138821) (lf 1138821)) (node (lf 35736342732825) (lf 9371720694350722990108) (lf 35736342732825) (lf 35736342732825)) (node (lf 8523358271) (lf 7305649328194964455450) (lf 8523358271) (lf 8523358271)) (lf 130857387704518)) (node (node (lf 11611119757) (lf 3416479) (lf 11611119757) (lf 11611119757)) (node (lf 15503515811) (lf 87970057289736) (lf 15503515811) (lf 15503515811)) (node (lf 581641) (lf 120957017227296) (lf 581641) (lf 581641)) (lf 140203907735727)) (node (node (lf 7822230220957683957892) (lf 1144021518340046878) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737416605737) (lf 114358605185036) (lf 35737416605737) (lf 35737416605737)) (node (lf 134704470204565) (lf 103365904662576) (lf 134704470204565) (lf 134704470204565)) (lf 8523833403)) (node (node (lf 33537319477269) (lf 1026937272601968724) (lf 33537319477269) (lf 33537319477269)) (node (lf 12416524441) (lf 7305793436785970806798) (lf 12416524441) (lf 12416524441)) (lf 105784551419033653416149022) (lf 1144052860462170304))) (node (node (node (lf 1409359877) (lf 3211601) (lf 1409359877) (lf 1409359877)) (node (lf 12953329817) (lf 8855446047466539712540) (lf 12953329817) (lf 12953329817)) (node (lf 1581121) (lf 103364428267546) (lf 1581121) (lf 1581121)) (lf 991345)) (node (node (lf 11879587983) (lf 878300893584719896) (lf 11879587983) (lf 11879587983)) (node (lf 792726454291169416) (lf 8191291192222633558024) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1794187) (lf 8707655926492527198244) (lf 1794187) (lf 1794187)) (lf 7583965233)) (node (node (lf 14429642887) (lf 783720902490964012) (lf 14429642887) (lf 14429642887)) (node (lf 132503030833321) (lf 107761535320076) (lf 132503030833321) (lf 132503030833321)) (node (lf 118211594469526) (lf 8707854091473201627184) (lf 118211594469526) (lf 118211594469526)) (lf 14020088513050138345532)) (node (node (lf 121506572230797) (lf 1135030260728823904) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548349) (lf 5903651739295679725588) (lf 1548349) (lf 1548349)) (lf 53332690051153) (lf 3260685))) (node (node (node (lf 13221666949) (lf 3211615) (lf 13221666949) (lf 13221666949)) (node (lf 88255274414894044227608610) (lf 8855274919476792344620) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953526433) (lf 8707854079378573721626) (lf 12953526433) (lf 12953526433)) (lf 68727060930661)) (node (node (lf 936845490254889096) (lf 878300893853155356) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 130304812916909) (lf 8707502790911056789516) (lf 130304812916909) (lf 130304812916909)) (node (lf 16040730831) (lf 1441840) (lf 16040730831) (lf 16040730831)) (lf 2007251)) (node (node (lf 101715631349897) (lf 878304193596047406) (lf 101715631349897) (lf 101715631349897)) (node (lf 134702859460757) (lf 8781641047976964751372) (lf 134702859460757) (lf 134702859460757)) (node (lf 16846119067) (lf 8781587035567761784900) (lf 16846119067) (lf 16846119067)) (lf 1720444884832075870)) (node (node (lf 52229017165851) (lf 1117024662070427760) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723839311901) (lf 114359142055956) (lf 68723839311901) (lf 68723839311901)) (lf 15101206689) (lf 3490073))) (node (node (node (lf 2751668233) (lf 3285391) (lf 2751668233) (lf 2751668233)) (node (lf 125906229502117) (lf 7084387492795500675124) (lf 125906229502117) (lf 125906229502117)) (node (lf 125357547602052) (lf 7305703374689027883040) (lf 125357547602052) (lf 125357547602052)) (lf 1135037413930598572)) (node (node (lf 83417800140907063963435012) (lf 774706006654812190) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 131403519221927) (lf 8117261023746805940236) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698586323) (lf 122059079008326) (lf 14698586323) (lf 14698586323)) (lf 16712114389)) (node (node (lf 8043492070650799079562) (lf 1008913531397734458) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362543157) (lf 8191093037137563779086) (lf 4362543157) (lf 4362543157)) (node (lf 139103322218709) (lf 122059750096976) (lf 139103322218709) (lf 139103322218709)) (lf 17114833089)) (node (node (lf 105014032031887) (lf 9150611964845915668504) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557138605) (lf 8117504222524730900500) (lf 106115557138605) (lf 106115557138605)) (lf 130307497681061) (lf 3178801))))) (node (node (node (node (node (lf 155653) (lf 3391797) (lf 155653) (lf 155653)) (node (lf 8191075032088930599054) (lf 9371657643955939688476) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 103915996946589) (lf 130851816718356) (lf 103915996946589) (lf 103915996946589)) (lf 134705543946405)) (node (node (lf 106507) (lf 3252619) (lf 106507) (lf 106507)) (node (lf 8412490009117514285188) (lf 8855446067257749012544) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821735768159698950) (lf 8707709967489032486944) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 69826572574767)) (node (node (lf 99516339626131) (lf 864777999202385950) (lf 99516339626131) (lf 99516339626131)) (node (lf 855780697969049742) (lf 7674566187574735667212) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8043744303020015894674) (lf 130855843250256) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16443547861)) (node (node (lf 18143888236565) (lf 954870336271843392) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120705081) (lf 1163278) (lf 8120705081) (lf 8120705081)) (node (lf 1008927827197329564) (lf 8707863116264642429008) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 17114603713))) (node (node (node (lf 1204359) (lf 3440961) (lf 1204359) (lf 1204359)) (node (lf 10625756950164884652056) (lf 8855247889082935050268) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12953575611) (lf 108861986488346) (lf 12953575611) (lf 12953575611)) (lf 6913040425)) (node (node (lf 9961593105863866925062) (lf 3408255) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 26940786647049) (lf 1114120) (lf 26940786647049) (lf 26940786647049)) (node (lf 876623) (lf 103365099356196) (lf 876623) (lf 876623)) (lf 9372022478413690945710)) (node (node (lf 5838675991) (lf 864783496760524840) (lf 5838675991) (lf 5838675991)) (node (lf 11216124826914795126824) (lf 130851279847436) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 9003002017000365523092) (lf 7674737344151785357360) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114816731)) (node (node (lf 33537050976269) (lf 1135023663659057236) (lf 33537050976269) (lf 33537050976269)) (node (lf 34638710399003) (lf 8191246159524894654478) (lf 34638710399003) (lf 34638710399003)) (lf 140202833862815) (lf 3227907))) (node (node (node (lf 2483200005) (lf 3490133) (lf 2483200005) (lf 2483200005)) (node (lf 1335331) (lf 8855211866882985787432) (lf 1335331) (lf 1335331)) (node (lf 11806208975238779568176) (lf 8781532969282489057306) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7449976939)) (node (node (lf 14026907785) (lf 1026904287253135384) (lf 14026907785) (lf 14026907785)) (node (lf 26941055082509) (lf 129751499767816) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 8191237164420267802660) (lf 6376005711) (lf 6376005711)) (lf 132507191877809)) (node (node (lf 10330320810210796666888) (lf 864785695783780396) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8855301943827497320616) (lf 8707754992490189996044) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6376087635) (lf 8117459208518689669180) (lf 6376087635) (lf 6376087635)) (lf 139105067180221)) (node (node (lf 103914386137229) (lf 1080989267981631588) (lf 103914386137229) (lf 103914386137229)) (node (lf 33539064504365) (lf 8117261028144852451348) (lf 33539064504365) (lf 33539064504365)) (lf 1585320401457250336) (lf 3244303))) (node (node (node (lf 1543626759) (lf 3490145) (lf 1543626759) (lf 1543626759)) (node (lf 99517145063587) (lf 8265096202707324796972) (lf 99517145063587) (lf 99517145063587)) (node (lf 680003) (lf 8117306070738196004896) (lf 680003) (lf 680003)) (lf 13429788191944845590572)) (node (node (lf 1812127763) (lf 954870333855924252) (lf 1812127763) (lf 1812127763)) (node (lf 846773498580074636) (lf 7305577262904345001996) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040845519) (lf 108864268189756) (lf 16040845519) (lf 16040845519)) (lf 2007157)) (node (node (lf 828750302635278472) (lf 1135014320159031342) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1098981675319459988) (lf 7674539167076483022862) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 53332555767837) (lf 8191345268403510935620) (lf 53332555767837) (lf 53332555767837)) (lf 17114816735)) (node (node (lf 52228882915343) (lf 6346382606463792283672) (lf 52228882915343) (lf 52228882915343)) (node (lf 95509714830349899919622172) (lf 130851816718356) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 15369789603) (lf 3326235)))) (node (node (node (node (lf 155655) (lf 3359031) (lf 155655) (lf 155655)) (node (lf 8191210140077751713934) (lf 6641602571436743295004) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9298023808194401697964) (lf 6936696432321592819738) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1099004218327990436)) (node (node (lf 1171595) (lf 3449251) (lf 1171595) (lf 1171595)) (node (lf 1368103) (lf 9150666049822886068324) (lf 1368103) (lf 1368103)) (node (lf 1035941177349128326) (lf 108862389141536) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 110620845065368920025317422)) (node (node (lf 117108257235077) (lf 1008913529518686238) (lf 117108257235077) (lf 117108257235077)) (node (lf 1450033) (lf 6936714439023520940044) (lf 1450033) (lf 1450033)) (node (lf 12544308434414017740820) (lf 1949806) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 206716307144760)) (node (node (lf 15944730714125) (lf 1035935129564659776) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526453) (lf 7231916388498450808846) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 129757136912476) (lf 1826911) (lf 1826911)) (lf 16980517057))) (node (node (node (lf 1335435) (lf 3227973) (lf 1335435) (lf 1335435)) (node (lf 106113677910173) (lf 8855274910680699322396) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819325103) (lf 122056126218266) (lf 12819325103) (lf 12819325103)) (lf 843817)) (node (node (lf 7600842271574514024582) (lf 94567328669740) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318121824421) (lf 103363220307976) (lf 97318121824421) (lf 97318121824421)) (node (lf 1695939) (lf 1343524) (lf 1695939) (lf 1695939)) (lf 62129856946225)) (node (node (lf 10671562903) (lf 1026927928699289640) (lf 10671562903) (lf 10671562903)) (node (lf 11879702701) (lf 8117360102938608271372) (lf 11879702701) (lf 11879702701)) (node (lf 1540282755446259734) (lf 8191291214212866113584) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 9372081034554964132026)) (node (node (lf 88521223397525) (lf 1117010368419266646) (lf 88521223397525) (lf 88521223397525)) (node (lf 138001394393243) (lf 8707800029585975410702) (lf 138001394393243) (lf 138001394393243)) (lf 9371954918371161194702) (lf 3383707))) (node (node (node (lf 10000343173) (lf 3539287) (lf 10000343173) (lf 10000343173)) (node (lf 124255955353763) (lf 9150620980841263448104) (lf 124255955353763) (lf 124255955353763)) (node (lf 11806208974138999439392) (lf 8117504225823265783834) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 15906726115)) (node (node (lf 14027071625) (lf 1134990678310223896) (lf 14027071625) (lf 14027071625)) (node (lf 59926672416781) (lf 78074720927756) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449731143) (lf 8781587017975575740452) (lf 7449731143) (lf 7449731143)) (lf 16174948529)) (node (node (lf 10330428900450345582600) (lf 1026915282369413164) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11363716799950966136852) (lf 8707800028486463782924) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14832853203) (lf 129754989428796) (lf 14832853203) (lf 14832853203)) (lf 16980484285)) (node (node (lf 6936696433977169445004) (lf 1135032463510175844) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723570860077) (lf 87970862596116) (lf 68723570860077) (lf 68723570860077)) (lf 123710025212065) (lf 3178773))) (node (node (node (lf 10134560903) (lf 3195245) (lf 10134560903) (lf 10134560903)) (node (lf 125906229436579) (lf 8855446056262632734764) (lf 125906229436579) (lf 125906229436579)) (node (lf 1728707) (lf 107762877497376) (lf 1728707) (lf 1728707)) (lf 139104396091621)) (node (node (lf 10403111059) (lf 1026906486276390940) (lf 10403111059) (lf 10403111059)) (node (lf 8707709976289488437388) (lf 6051225687487578062860) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7584096337) (lf 114362363281476) (lf 7584096337) (lf 7584096337)) (lf 8389566565)) (node (node (lf 32437673615379) (lf 1008913530995081268) (lf 32437673615379) (lf 32437673615379)) (node (lf 1564857) (lf 6936696425724523053070) (lf 1564857) (lf 1564857)) (node (lf 12839366271999406669852) (lf 129755660517446) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 140204578824415)) (node (node (lf 88521357615247) (lf 8486258962213521129496) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557187741) (lf 8117414150532183326740) (lf 106115557187741) (lf 106115557187741)) (lf 8634112179769926238370) (lf 3211553)))) (node (node (node (node (lf 548883) (lf 3359035) (lf 548883) (lf 548883)) (node (lf 35736342749209) (lf 8264916049926136627228) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592315) (lf 8117288053041151606810) (lf 4362592315) (lf 4362592315)) (lf 7449927751)) (node (node (lf 1206988890263601156) (lf 3219847) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 6912598055) (lf 81372987424776) (lf 6912598055) (lf 6912598055)) (node (lf 581701) (lf 8191291205416773091360) (lf 581701) (lf 581701)) (lf 140203907735783)) (node (node (lf 7822122132367603810436) (lf 1116999920575774750) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737416622121) (lf 96766418878476) (lf 35737416622121) (lf 35737416622121)) (node (lf 134705007206597) (lf 129757271130206) (lf 134705007206597) (lf 134705007206597)) (lf 8389615723)) (node (node (lf 51129237069837) (lf 1135012668542779456) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953526441) (lf 8781442890692871716878) (lf 12953526441) (lf 12953526441)) (node (lf 69825364451359) (lf 130857722298476) (lf 69825364451359) (lf 69825364451359)) (lf 16711950529))) (node (node (node (lf 1597603) (lf 3195211) (lf 1597603) (lf 1597603)) (node (lf 10805813401) (lf 8265096193911231774748) (lf 10805813401) (lf 10805813401)) (node (lf 17114325167) (lf 96767358402586) (lf 17114325167) (lf 17114325167)) (lf 991333)) (node (node (lf 10805698697) (lf 756688309610414104) (lf 10805698697) (lf 10805698697)) (node (lf 101716168319113) (lf 8781541966586139164680) (lf 101716168319113) (lf 101716168319113)) (node (lf 1794243) (lf 6936768495413189017636) (lf 1794243) (lf 1794243)) (lf 7584194641)) (node (node (lf 14429642899) (lf 1134999474403246120) (lf 14429642899) (lf 14429642899)) (node (lf 12953460911) (lf 8117414146134136815628) (lf 12953460911) (lf 12953460911)) (node (lf 122609976533143) (lf 129754184122416) (lf 122609976533143) (lf 122609976533143)) (lf 68726792364093)) (node (node (lf 103914386186389) (lf 1035951072684589152) (lf 103914386186389) (lf 103914386186389)) (node (lf 1126004373065261210) (lf 130851414065166) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 9371954918370892693662) (lf 3178765))) (node (node (node (lf 11074117765) (lf 3293533) (lf 11074117765) (lf 11074117765)) (node (lf 55528894308389) (lf 8855247897879028072492) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953559201) (lf 122056126218266) (lf 12953559201) (lf 12953559201)) (lf 1126030764565946594)) (node (node (lf 936836692953890952) (lf 783712106397941788) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 103915728511141) (lf 78074720927756) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449731087) (lf 130852890460196) (lf 7449731087) (lf 7449731087)) (lf 1666398940121808978)) (node (node (lf 88520954912905) (lf 1135001673426501676) (lf 88520954912905) (lf 88520954912905)) (node (lf 134702591025317) (lf 129751768203276) (lf 134702591025317) (lf 134702591025317)) (node (lf 16846151899) (lf 108864805060676) (lf 16846151899) (lf 16846151899)) (lf 9335178535360133824700)) (node (node (lf 8117414157133615890572) (lf 1117019164512288870) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 68723839311925) (lf 7305649324896429572116) (lf 68723839311925) (lf 68723839311925)) (lf 15101305041) (lf 3375385))) (node (node (node (lf 13355901063) (lf 3342701) (lf 13355901063) (lf 13355901063)) (node (lf 125906229469349) (lf 9298239971626505338924) (lf 125906229469349) (lf 125906229469349)) (node (lf 11953940565910645915652) (lf 129753110380576) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1135039063399416036)) (node (node (lf 29139004497941) (lf 1134992877333479452) (lf 29139004497941) (lf 29139004497941)) (node (lf 61027123585039) (lf 7231817308207136849932) (lf 61027123585039) (lf 61027123585039)) (node (lf 5839167571) (lf 114362497499206) (lf 5839167571) (lf 5839167571)) (lf 7852433461)) (node (node (lf 102815008792731) (lf 1116999922052169780) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564823) (lf 90169483231246) (lf 1564823) (lf 1564823)) (node (lf 123709890978005) (lf 8781641079862801956934) (lf 123709890978005) (lf 123709890978005)) (lf 17114833145)) (node (node (lf 122606352326799) (lf 8855211858086892765208) (lf 122606352326799) (lf 122606352326799)) (node (lf 103916399599773) (lf 108861583835156) (lf 103916399599773) (lf 103916399599773)) (lf 6778560549) (lf 3227941)))) (node (node (node (node (lf 1204357) (lf 3309885) (lf 1204357) (lf 1204357)) (node (lf 53328528777241) (lf 8855220867485170778140) (lf 53328528777241) (lf 53328528777241)) (node (lf 4228341807) (lf 90170288537626) (lf 4228341807) (lf 4228341807)) (lf 130857387704486)) (node (node (lf 774704907278172292) (lf 3441021) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 15503581351) (lf 90169080578056) (lf 15503581351) (lf 15503581351)) (node (lf 663621) (lf 122056528871456) (lf 663621) (lf 663621)) (lf 140203773452463)) (node (node (lf 7822230220957885309060) (lf 774711504212951080) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 62125695672361) (lf 1146892) (lf 62125695672361) (lf 62125695672361)) (node (lf 1098999269653364932) (lf 8707709976285125509168) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 17114833147)) (node (node (lf 51129505521685) (lf 1026937276360065108) (lf 51129505521685) (lf 51129505521685)) (node (lf 16711622825) (lf 107761669537806) (lf 16711622825) (lf 16711622825)) (lf 105785658228184424664121374) (lf 1144052860462039232))) (node (node (node (lf 2483101701) (lf 3260753) (lf 2483101701) (lf 2483101701)) (node (lf 15100813465) (lf 9371954881531346681884) (lf 15100813465) (lf 15100813465)) (node (lf 35738356260913) (lf 8117414153830718210074) (lf 35738356260913) (lf 35738356260913)) (lf 8121098281)) (node (node (lf 14027071631) (lf 864774700667502616) (lf 14027071631) (lf 14027071631)) (node (lf 828759099802173576) (lf 8707800026287440527368) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1925259) (lf 8781442902787499622436) (lf 1925259) (lf 1925259)) (lf 16175194349)) (node (node (lf 7895918115861830975622) (lf 810742500255236140) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953460909) (lf 8117450174931155845132) (lf 12953460909) (lf 12953460909)) (node (lf 122060220711062) (lf 8781650074967428808752) (lf 122060220711062) (lf 122060220711062)) (lf 14020088509751603462204)) (node (node (lf 121508719730843) (lf 1144037463741677664) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738222026805) (lf 84672327663636) (lf 35738222026805) (lf 35738222026805)) (lf 53332690051105) (lf 3293453))) (node (node (node (lf 13221798021) (lf 3277151) (lf 13221798021) (lf 13221798021)) (node (lf 88255274378863047984037892) (lf 9297996777246626889772) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953460897) (lf 8781650062872800903194) (lf 12953460897) (lf 12953460897)) (lf 68727060930605)) (node (node (lf 936845490254872712) (lf 837755301926486044) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 103915460010125) (lf 8781289767206029213708) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448463) (lf 120958090969136) (lf 14027448463) (lf 14027448463)) (lf 2056419)) (node (node (lf 6789122479188201341064) (lf 864786795295408174) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 134702322458773) (lf 8707863078881247084556) (lf 134702322458773) (lf 134702322458773)) (node (lf 9224371956933029675162) (lf 120959433146436) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1720444884832075838)) (node (node (lf 18144022421519) (lf 1135039056821846128) (lf 18144022421519) (lf 18144022421519)) (node (lf 33538661785629) (lf 1212436) (lf 33538661785629) (lf 33538661785629)) (lf 1013431976714698912) (lf 3522841))) (node (node (node (lf 9740061028098481635332) (lf 3309935) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 125905692565637) (lf 8855274923874838855732) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026937276495052932) (lf 96767761055776) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1135039063399366828)) (node (node (lf 83418980732527781374738436) (lf 783713205909569566) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 131404458762415) (lf 6051252709085342334988) (lf 131404458762415) (lf 131404458762415)) (node (lf 14295916691) (lf 1704016) (lf 14295916691) (lf 14295916691)) (lf 16712114357)) (node (node (lf 8043618172539944263818) (lf 1026922978950807610) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 3825639449) (lf 8707601871202370748430) (lf 3825639449) (lf 3825639449)) (node (lf 123709890928797) (lf 129756331606096) (lf 123709890928797) (lf 123709890928797)) (lf 17114800369)) (node (node (lf 122606218076303) (lf 6198817663272125448220) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557138589) (lf 8781587009179482718228) (lf 106115557138589) (lf 106115557138589)) (lf 125909316706469) (lf 3211569))))) (node (node (node (node (node (lf 286725) (lf 3424565) (lf 286725) (lf 286725)) (node (lf 8191210140627843104918) (lf 6346436651858344083484) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139100905971885) (lf 8707854076080038838292) (lf 139100905971885) (lf 139100905971885)) (lf 1099008066820260036)) (node (node (lf 122891) (lf 3375481) (lf 122891) (lf 122891)) (node (lf 8412526037914533249156) (lf 9298239993616737894484) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023044231) (lf 107762877497376) (lf 127008023044231) (lf 127008023044231)) (lf 61030076833839)) (node (node (lf 117108525670547) (lf 954870333990141982) (lf 117108525670547) (lf 117108525670547)) (node (lf 1071953480082833550) (lf 87970325725196) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1744981) (lf 1802332) (lf 1744981) (lf 1744981)) (lf 16443547829)) (node (node (lf 18143888236557) (lf 1008911878976176192) (lf 18143888236557) (lf 18143888236557)) (node (lf 3825541145) (lf 120955809267726) (lf 3825541145) (lf 3825541145)) (node (lf 1135030266232520860) (lf 8781650092559614853200) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 16980582641))) (node (node (node (lf 1335431) (lf 3506497) (lf 1335431) (lf 1335431)) (node (lf 10625756967207516225564) (lf 9297969746852769595420) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953575599) (lf 114359544709146) (lf 12953575599) (lf 12953575599)) (lf 925799)) (node (node (lf 9961593105864873598986) (lf 3441023) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3288670245) (lf 7305703361494888349704) (lf 3288670245) (lf 3288670245)) (node (lf 647179) (lf 107763145932836) (lf 647179) (lf 647179)) (lf 1974385)) (node (node (lf 2080563219) (lf 878307491728326696) (lf 2080563219) (lf 2080563219)) (node (lf 11216124835161333678124) (lf 6936768482219049484300) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1098999269653250196) (lf 108863462883376) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 17114816699)) (node (node (lf 51129237020685) (lf 1135023667417153620) (lf 51129237020685) (lf 51129237020685)) (node (lf 1414197357364871227) (lf 114358739402766) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 122610245099679) (lf 3416479))) (node (node (node (lf 4630683653) (lf 3408215) (lf 4630683653) (lf 4630683653)) (node (lf 2617548835) (lf 8855464068462118993960) (lf 2617548835) (lf 2617548835)) (node (lf 11806208975238779568160) (lf 108861986488346) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 8255283307)) (node (node (lf 14027071629) (lf 1026927927625547800) (lf 14027071629) (lf 14027071629)) (node (lf 59926672416805) (lf 130851011411976) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449747535) (lf 108862657576996) (lf 7449747535) (lf 7449747535)) (lf 16175177937)) (node (node (lf 10330428900450345598996) (lf 954857688331354156) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1482805) (lf 114358605185036) (lf 1482805) (lf 1482805)) (node (lf 6376087579) (lf 114361826410556) (lf 6376087579) (lf 6376087579)) (lf 16980549869)) (node (node (lf 121506572181645) (lf 1117018061242564708) (lf 121506572181645) (lf 121506572181645)) (node (lf 33539064504349) (lf 87970862596116) (lf 33539064504349) (lf 33539064504349)) (lf 1585320401323032608) (lf 3260687))) (node (node (node (lf 2617368583) (lf 3514795) (lf 2617368583) (lf 2617368583)) (node (lf 125905424130211) (lf 8855392013067104190508) (lf 125905424130211) (lf 125905424130211)) (node (lf 811075) (lf 8191093047033168429088) (lf 811075) (lf 811075)) (lf 13429788193594314358828)) (node (node (lf 10134659219) (lf 963856091493089308) (lf 10134659219) (lf 10134659219)) (node (lf 1062946280693858444) (lf 7674512144379207122956) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966972559) (lf 1540156) (lf 14966972559) (lf 14966972559)) (lf 8389599349)) (node (node (lf 828750302635262088) (lf 878304193998700596) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 516153) (lf 84671925010446) (lf 516153) (lf 516153)) (node (lf 68725987057693) (lf 114362497499206) (lf 68725987057693) (lf 68725987057693)) (lf 17114718431)) (node (node (lf 86441664369572614550765582) (lf 8264843990133075312664) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 95509714830349899516968988) (lf 7674638249566820237332) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 15772475619) (lf 3440927)))) (node (node (node (node (lf 286727) (lf 3424567) (lf 286727) (lf 286727)) (node (lf 1318945) (lf 6862963500321660567580) (lf 1318945) (lf 1318945)) (node (lf 9298023808194401697948) (lf 7231844337501482516506) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 9003074083391570215076)) (node (node (lf 1269899) (lf 3506553) (lf 1269899) (lf 1269899)) (node (lf 2751782947) (lf 9150666050922397696102) (lf 2751782947) (lf 2751782947)) (node (lf 1035945575395639430) (lf 8117459193125526880288) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 110621361578709332567638062)) (node (node (lf 117110136316053) (lf 1026907585788018718) (lf 117110136316053) (lf 117110136316053)) (node (lf 26941189365801) (lf 7231862344203410636812) (lf 26941189365801) (lf 26941189365801)) (node (lf 121510330785989) (lf 122060555403356) (lf 121510330785989) (lf 121510330785989)) (lf 16712106168)) (node (node (lf 33537051025429) (lf 1080969473014235200) (lf 33537051025429) (lf 33537051025429)) (node (lf 12416622761) (lf 7674638246268285353998) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701911) (lf 130856648556636) (lf 69825498701911) (lf 69825498701911)) (lf 16980385985))) (node (node (node (lf 1597579) (lf 3342661) (lf 1597579) (lf 1597579)) (node (lf 10805829785) (lf 9297996768450533867548) (lf 10805829785) (lf 10805829785)) (node (lf 12819325087) (lf 129752707727386) (lf 12819325087) (lf 12819325087)) (lf 8121098341)) (node (node (lf 9597722761) (lf 702645114081869848) (lf 9597722761) (lf 9597722761)) (node (lf 92919941079177) (lf 107761266884616) (lf 92919941079177) (lf 92919941079177)) (node (lf 1794255) (lf 120957285662756) (lf 1794255) (lf 1794255)) (lf 7584211025)) (node (node (lf 10268893319) (lf 1035935127954047016) (lf 10268893319) (lf 10268893319)) (node (lf 132503030849709) (lf 8191147079233580695564) (lf 132503030849709) (lf 132503030849709)) (node (lf 12617996332616565440534) (lf 8707800048277673082928) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 2072701)) (node (node (lf 103914654638235) (lf 1144031966183538774) (lf 103914654638235) (lf 103914654638235)) (node (lf 138001528610971) (lf 8781587005880947834894) (lf 138001528610971) (lf 138001528610971)) (lf 8265145767599913156766) (lf 3178761))) (node (node (node (lf 11074084997) (lf 3178845) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 9150666016837537234984) (lf 1351717) (lf 1351717)) (node (lf 12953575585) (lf 8707800036183045177370) (lf 12953575585) (lf 12953575585)) (lf 16846266603)) (node (node (lf 14027202697) (lf 711654512359882780) (lf 14027202697) (lf 14027202697)) (node (lf 33538124849165) (lf 6936615359831718608908) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302181903) (lf 120957285662756) (lf 5302181903) (lf 5302181903)) (lf 1085498367919390896)) (node (node (lf 88520954929301) (lf 1080958477897957420) (lf 88520954929301) (lf 88520954929301)) (node (lf 11363716797751741415444) (lf 8781587004781436207116) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 16846135515) (lf 130854501072956) (lf 16846135515) (lf 16846135515)) (lf 16980353213)) (node (node (lf 8117288054694580748428) (lf 1144039659006836836) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723570860061) (lf 8117288049742616723476) (lf 68723570860061) (lf 68723570860061)) (lf 15101321425) (lf 3195157))) (node (node (node (lf 11208302727) (lf 3244397) (lf 11208302727) (lf 11208302727)) (node (lf 99517413531813) (lf 9298167914032467279916) (lf 99517413531813) (lf 99517413531813)) (node (lf 1859779) (lf 1310752) (lf 1859779) (lf 1859779)) (lf 132507057823917)) (node (node (lf 14161240211) (lf 1080949681804935196) (lf 14161240211) (lf 14161240211)) (node (lf 1433647) (lf 84671790792716) (lf 1433647) (lf 1433647)) (node (lf 1513271053890756686) (lf 1605700) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 8389566549)) (node (node (lf 85232590831888008332066826) (lf 1026919680415924276) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515687) (lf 7231844330904412749838) (lf 1515687) (lf 1515687)) (node (lf 12839492374438441861148) (lf 130855172161606) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 140204578824383)) (node (node (lf 105014166282395) (lf 8855193843688383250456) (lf 105014166282395) (lf 105014166282395)) (node (lf 103916399665325) (lf 8707709960891962720276) (lf 103916399665325) (lf 103916399665325)) (lf 1876069) (lf 3277089)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53328528793625) (lf 8855211860285916020764) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362592303) (lf 90170288537626) (lf 4362592303) (lf 4362592303)) (lf 131407143526599)) (node (node (lf 1206988891270258698) (lf 3375485) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11745435815) (lf 7674539163777948139528) (lf 11745435815) (lf 11745435815)) (node (lf 4765294601) (lf 8707800039481580060704) (lf 4765294601) (lf 4765294601)) (lf 132507192058031)) (node (node (lf 7822230220957885309074) (lf 1134993976845107230) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 62125695688745) (lf 103363488743436) (lf 62125695688745) (lf 62125695688745)) (node (lf 121510330671253) (lf 130856782774366) (lf 121510330671253) (lf 121510330671253)) (lf 8389615675)) (node (node (lf 51131384569883) (lf 1135014321366990912) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953526425) (lf 7231970431693979353102) (lf 12953526425) (lf 12953526425)) (node (lf 69825364418591) (lf 8781713149551467921500) (lf 69825364418591) (lf 69825364418591)) (lf 16175079617))) (node (node (node (lf 7158066364012550996100) (lf 3342667) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12953329821) (lf 8265105201110486532124) (lf 12953329821) (lf 12953329821)) (node (lf 17114325151) (lf 8117360110635189665818) (lf 17114325151) (lf 17114325151)) (lf 8120999977)) (node (node (lf 11879440521) (lf 774702708119928856) (lf 11879440521) (lf 11879440521)) (node (lf 6789194545579406164104) (lf 114358336749576) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1925315) (lf 7231916400593078714404) (lf 1925315) (lf 1925315)) (lf 7584194609)) (node (node (lf 10671546503) (lf 1135014319756378152) (lf 10671546503) (lf 10671546503)) (node (lf 16174686383) (lf 8707709956493916209164) (lf 16174686383) (lf 16174686383)) (node (lf 122060220809414) (lf 130853695766576) (lf 122060220809414) (lf 122060220809414)) (lf 14020088513050675347516)) (node (node (lf 121506572230805) (lf 1080987065200279648) (lf 121506572230805) (lf 121506572230805)) (node (lf 137451571470490) (lf 8707854072781503954958) (lf 137451571470490) (lf 137451571470490)) (lf 9371950412022486253726) (lf 3195149))) (node (node (node (lf 13221601413) (lf 3342685) (lf 13221601413) (lf 13221601413)) (node (lf 55528894341157) (lf 9297969755648862617644) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115288670369) (lf 129752707727386) (lf 106115288670369) (lf 106115288670369)) (lf 1941613)) (node (node (lf 936845489046913160) (lf 878297595318222876) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 97318390243469) (lf 8117206980551277395980) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448519) (lf 8781650068370359042084) (lf 14027448519) (lf 14027448519)) (lf 2056437)) (node (node (lf 101715631349909) (lf 1144008872681259052) (lf 101715631349909) (lf 101715631349909)) (node (lf 103915996881045) (lf 130851279847436) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967070875) (lf 8781541999571487998020) (lf 14967070875) (lf 14967070875)) (lf 2089087)) (node (node (lf 1302559) (lf 1135033563021803622) (lf 1302559) (lf 1302559)) (node (lf 35738221912093) (lf 90169885884436) (lf 35738221912093) (lf 35738221912093)) (lf 123709890896033) (lf 3408153))) (node (node (node (lf 13356032135) (lf 3162479) (lf 13356032135) (lf 13356032135)) (node (lf 125905424130181) (lf 8855446057362144362542) (lf 125905424130181) (lf 125905424130181)) (node (lf 125358554259650) (lf 130852622024736) (lf 125358554259650) (lf 125358554259650)) (lf 1080994218402152620)) (node (node (lf 46732801155093) (lf 1144000076588236828) (lf 46732801155093) (lf 46732801155093)) (node (lf 11142328850567594819598) (lf 7305604284502109274124) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6107619411) (lf 1622086) (lf 6107619411) (lf 6107619411)) (lf 16980582645)) (node (node (lf 102814874558611) (lf 878307492936286266) (lf 102814874558611) (lf 102814874558611)) (node (lf 1368215) (lf 7231862345302922264590) (lf 1368215) (lf 1368215)) (node (lf 121510733455517) (lf 8781650087062056714310) (lf 121510733455517) (lf 121510733455517)) (lf 17114833137)) (node (node (lf 122608365609119) (lf 9297933715856727310360) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100906021037) (lf 8117459186528457113620) (lf 139100906021037) (lf 139100906021037)) (lf 59930162274341) (lf 3309861)))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1335429) (lf 1335429)) (node (lf 53330676293661) (lf 6862999529118679597084) (lf 53330676293661) (lf 53330676293661)) (node (lf 4228243487) (lf 8707601877799440515098) (lf 4228243487) (lf 4228243487)) (lf 127008761233574)) (node (node (lf 1171471) (lf 3539325) (lf 1171471) (lf 1171471)) (node (lf 8486285992611741450374) (lf 90169080578056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 565257) (lf 129753110380576) (lf 565257) (lf 565257)) (lf 9372026984762366017742)) (node (node (lf 1237015) (lf 783718703467708456) (lf 1237015) (lf 1237015)) (node (lf 62126769446957) (lf 120955675049996) (lf 62126769446957) (lf 62126769446957)) (node (lf 990909030104334484) (lf 107763951239216) (lf 990909030104334484) (lf 990909030104334484)) (lf 16980599019)) (node (node (lf 33537319477261) (lf 1035944475614822484) (lf 33537319477261) (lf 33537319477261)) (node (lf 16711622809) (lf 8117450176030667472910) (lf 16711622809) (lf 16711622809)) (lf 123710025195679) (lf 1144052859925168320))) (node (node (node (lf 1409392645) (lf 3293521) (lf 1409392645) (lf 1409392645)) (node (lf 123708011454617) (lf 9150666010240467468316) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738222010417) (lf 8781496940485470027802) (lf 35738222010417) (lf 35738222010417)) (lf 925737)) (node (node (lf 14027202703) (lf 954870333587488792) (lf 14027202703) (lf 14027202703)) (node (lf 828759099802157192) (lf 8781587002582412951560) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1053962173398139018) (lf 8707709969688055742500) (lf 1053962173398139018) (lf 1053962173398139018)) (lf 132507192107217)) (node (node (lf 1253401) (lf 878300894926897196) (lf 1253401) (lf 1253401)) (node (lf 16174686381) (lf 8781532961585907662860) (lf 16174686381) (lf 16174686381)) (node (lf 1794139) (lf 107764756545596) (lf 1794139) (lf 1794139)) (lf 16980599021)) (node (node (lf 103914654638229) (lf 1035953267949748324) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738222026797) (lf 6936669407425293664276) (lf 35738222026797) (lf 35738222026797)) (lf 53332689952801) (lf 3326221))) (node (node (node (lf 1105927) (lf 3293535) (lf 1105927) (lf 1105927)) (node (lf 88255274414894044026257412) (lf 8855301941074556616748) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7121298999747529801888) (lf 90170691190816) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 68726792429613)) (node (node (lf 1204243) (lf 878304192388087836) (lf 1204243) (lf 1204243)) (node (lf 130304812884133) (lf 5682263784414951669772) (lf 130304812884133) (lf 130304812884133)) (node (lf 14966972615) (lf 122057602613296) (lf 14966972615) (lf 14966972615)) (lf 2056403)) (node (node (lf 720660063086346376) (lf 1026916381881040942) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1098981675520925860) (lf 5903624714399380570126) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1810525) (lf 122058944790596) (lf 1810525) (lf 1810525)) (lf 1720444884831944766)) (node (node (lf 52229017165839) (lf 1135039060579942512) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570810925) (lf 120956211920916) (lf 68723570810925) (lf 68723570810925)) (lf 6913040483) (lf 3162395))) (node (node (node (lf 11342651529) (lf 3359091) (lf 11342651529) (lf 11342651529)) (node (lf 125906229436549) (lf 9297996781644673400884) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026937276495052932) (lf 8117360113933724549152) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1957999)) (node (node (lf 83418980840616371454885892) (lf 878297595452440606) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 131403519221903) (lf 87970325725196) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698602707) (lf 120960238452816) (lf 14698602707) (lf 14698602707)) (lf 16980549861)) (node (node (lf 8043618171440365453450) (lf 1026927929907249210) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8120639541) (lf 103363622961166) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218653) (lf 130855843250256) (lf 139103322218653) (lf 139103322218653)) (lf 17114800353)) (node (node (lf 122608365592731) (lf 6346391615862070296604) (lf 122608365592731) (lf 122608365592731)) (node (lf 139101174472885) (lf 120956211920916) (lf 139101174472885) (lf 139101174472885)) (lf 134706081079493) (lf 3309873))))))
set_option maxRecDepth 524288 in
private def p23947 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x160c28a850f1d8117ae2d7853b026204d42f54ec9827214ea2f5c20f0b5e16cc29d87650ed60dc409d86e308be11bc4c384bf0bd600da763c8850fa1212644688489d8b050472582230fbe224c3f54ec3873e0de2730c54b1cc11fc640f87f09d833af425f4ebf8a96172c3b385831c7e16b275ec6530ca21b8a74bc08d1d2d3aee22082269d73006401382e9050921fe74987670b0639042d6484390fe210a75bc5d31d053ad63b885b29d671b6436e87549d631b0c757c7670d453ab637b87549d5710bc754c72307653a9e23786e29d4b0e5c22f4ea3868e0982750c51702293a7e25384a310d621cc44988610fbe1ef40b7800501313a760ac83789c97129c2518e4a9cdf11a47374e9b8a0e15c25a2c2cb05922d123dfc81f0f7d3a362538e8c9d331d9c2a581c70b96161474c85ac8fdf21ec3f747f9912a214217bc80f111a1fe417b480f901e0daa74cc5110a753a5e056806b01b93a4e2a587671d253a562a58e938b9616ca748c08f1d1f03a46fe4e7b807239ea746c19f012d3a2e074855702f53a2601c80949d0f39c441f4e7b894a39ea742c4c71a191f8e15a80808a4f061c73680e11c89079e43d87e2824f05c40b981270a4e079a741c7670b653a0602880809cff01c42464e7d8be633026ebc2a71bad228e45184469cf739d404a4e798e6a0b4c0d586631b5e025a73bc44f08b60de273acdaf0cc539ce6c585c11939375601c82ab1ba91a6e3d1869b0f3939c643087fe9cdf016c28b84789cdb021401f819901251a6601f80991b5e19822dac86110e516c62da84af0b611a4e34c8693097d39ae09a85389cd30fbc1b0835f0762016413480e9006d399e1ce82bc9ccb1c4c342875c9cc7042472ec39106c11f060478e5c8f5f1f0444987ae98ff2c040ca8c7e841b0dc41b6820c9cc317342c34837906e12aa72fc7bf103e210272ec42f0761396e04683308f6722143d94e599cb223741e688d29cb30f3c1f189409caf0c1414e869e9cab12ec25985b3137616b271ec89510d938de047808d1c792656706834c919b23344ca4e2b811602347154e1d896613ca4ddc08f011a10a409c8202930f38744c389bb1181387670e8e37117938761108e1c9ca7022c00d8023011a02040694e51834230da727c08f011a24661b8836d0405240620a841b1202202c48c48a39042228645188a09c9b151c0f2816e9c9703840b74e49905e0252723c2330472233a722c16f1c8736cc3da4e41827238fe27c853a905f1efc40f882e9c7b10cc1828377040538ee42c8893107120a6414882b113d201e44688069c7303dc1a648159146205271bc219116526ee10a8221121523364dd8221119938d614b830506da0ae2719c433060938c604783f31bf138be2198e289c5b0a6430f480584ea19da198c42706611e9e3d3880506990cc614b8331060938a614b830499b30efc66c4e13886a1a823f3c08b1c25149e1b585270fcd388e0d48afa8fb724f43ed480b8862388a3d5c7ab101524f6079808f011624f4047808b1c5138ae27880d89c5306640c2819d15f5389e3818360865f02341978e1a9c4b023c04685a50409388e04787270771388657f8b1f03162bba70fc825111722344454e1d842e241270dc69b060d10960478424871b0e341b04e138ce20ba25dfc187177d08267058888840b08141ba8208927b384c0d3819115d51f6e047808b0fb624f270cc8950fd9385e5df819517d938563d58828927b023c0458e148fb71f6c49e4e158fb62f12709c08f01162c245e7818d18291f6644687d8884b10941d8487f91361f5a3d6c7ad10fe1b52708ce0b0fad383e2f0861e9c1b208c705c89b100920363d6880d06d536f61b58dbd0fa92eee38e86e2927b2eec0d08ade8fb71f6c570818b15d11f6e0ca8187179d1ea63d487da84a71c9c3714251927a094c128896e927b253412a893c9c1302345ba82f11965381e0458ca3994633841688b149c0b0b4c66c4da58e2e0e9a184c7271b490c1e18383730611380e09881629c03092414f47d390f61f4a6ffc4f90a4537f62a8817a9bf707bc0f583789bf31c8c1db4df7826237d627c85389be71be46ef4df1882e112c6f7c36b1b7a2082308c29b0bd21872305c6d70dbe14820b3c60b0db218420afc16706e2057a6f6c74b0f46160c6f5c39d1bd31bec3874de78382145c2c24de58e0a181a6f1c39b057921be437882d910a20b26f0c05708f5149e446880e891b11ac246451f8a3e1b6c29342bf8dae1b7c28e42bb85760dbc15f4ddf873a1c3a6eec39f0e1d376e14e8dd98bc218726ebc041058a375604a8dd3864a1edc44a87fc9ba31eec6e7c87b10a5373632584be8fef21843fb4dcb8aa61b8a6e4c6bf0c9619da6e3c2f1014937162ab84be9b5b01046d68095810a0252052c0870149370e02482a70bea09726e0c5e905360932418c893106136fe35686609b7b228c4064dbb80d202926dcc7b51b6f224c3e04db582a60de26d9c8930fbd36c63f088950f8536be43988610f7936b612e87f58f7222143fa4dab8ac61bbc39c486590ce21926d4c4f50a55369e14c83789b4b10c41dc4da388621c9c1da4da189d202b213bc26704ee00da6cfc4190432112a310c69d053a18826cec2990c39366e04d823503a9095e1bd825707a20d2a6ccc1310a7109c61bd83bd0889098e1318271006d) (q (ReplayFast.packedGroup 6 0x21c05340a1810e0282051c087014509c620a8270812702140494097810a025a04cc0850131207e2728e92903320ac40c47dd90561f72407c88d101d1f9640f87e48f97207c3e544ab912a12aa3f9c8950fe5212e433884a908b219c42242019136080241ac89b1131205e44d8816903b218440e4017910a005a3d2c8930f4920ce44988769023224c42c46d591061b52255c83509551e9641984aa86d720441b540178f4a005a548c08f011a0812542c4cf010e36ea531c05108f5297e2108e64948714047354a41811e37f20bec08f02f905e6047817882ff023c0bf4181811e0602248c46b092112262358488946702346d040ad811a02b20bdc08f02f514162368504813b022c04e42578de6095a247c46b091d122e235848a8bdb11bc2f6447788d211da23ec46908f911fe234847e92031064480487b88d2378242ec87b10b922a6042818d01c2391404c48818c320a7a23fc05d0a2a181423f487f89c212fa439c54f10e50be617c8e0090fb218443e447b88d211ea036c06d00de0de2145c7350add0a0e145801f050507e60fc837890e71534371481386d620ac40948718f3e3ab43d047e1912a1f82428ce1910a111e6234847890db17542c3485390362c0c579818b1669206e40d8187034230f240dcc83032a3032400c2cd162d1ede44a87b68fff11b425f47e9859a33aa3efc46900ba11ea3e8c08f1d151ec62a585848e931cd433144cb8ed20c0c351439988520e6410543b5885e0ed2260c6c309e5129e253819f0312068c57d44a7894e06ac0cb8aea894f2c240c98c1487cb0b24591439986e2117a17bc5190dc63af423784be83eb0e6438741e98fde088a06fc441064d02c667b84c31a8e33dc26784c3174e07a405881e919ee132c26180df03ea3402109c81f1001037e0f480b519ee130c06f84cb094e12941518a9115762af41098e7915710a8e24d8cf68427130474940df811a133426584c3094e12946c48b4f1b0e07d473c8d8301be060c0c981a50e91037e25284c3099a36241658b4f0982132c6c381f5016a2afc01c80950f7a218443986610bde1ee444287d10f6e22543d887b511261f7c3ff8e7b094e39e46c1808d061a037c193832b05de0a8415280ad1d723332093c4f90dc5037e26584cd0986361c2e68063041e133c25384a3087610fc1e1843d07aa037c09381730546038403e8bfd027e070412140df98a206c46fe82430e92037c09f80fa83d333dc0f484c31a8d080644086d483d333dc1f281e9040233dc17b82128eb704b421982028bd716e411342f7899e130c5c180af0596130c25282f70cc621b444a87fd08822a8c155832a85ef1cd417b45b7804e0a1217bc4c31af1084e2f58cf683d3080467b84cb0986129c25281e91b022d2c73c8d8483d3080467b84cf0986129c25281e915a62ea473c8bac83d333dc26184cf040221fc22084cd061a130417b8cf709860804267887f14be110426684a509460b2c0f481d703fa074410987350cc621ac436887110e6224c44a887b10c21f7c3f6881b10a61ef474d8e9e84272d241098c4c83d333dc26184cd0402133c43f8a330596023452f844109960c342608e9706060ba4521876703d228443cb8a1683d307440ea81690aae03a42db818107661b7c388853b023e0dc422f8a4114c6108c3ad81e91152219c3f44a43861a130c266887f1466130474b82e906060b2c52f8441148607442ab8e8294bf067c0d18b48948728444ff8a1508be085c1cb89e49467129c2528d831cf22d3a43fc4a7094a325c6498e7916091d266288e8f17f917ae2618c90840333dc10084cb0986172c6bd43e58986340a17bcb4d05923a343de88610ffe0c9c1778e9703ae07f41098c4e840333dc26182011a05084e0c48441094e128c1648e8d0f7a1ed43db8861112622543ff87df0fda0c9c195816f02e2088c148841d01ca0e1c17b420199ee133426784cb0986130425282cb10fe198c4358871112621ec3ef881b192a022c1008bab175e2dc42a587671d2611042d681d702723a645b0819b1c960f945b283a3037605fc2c3803301de1d2476042019da61294165866310e221ec40d886d112a1ff43f6886b11261f7c26684c3098217ac5e582131d26075c0fe82011d32290c22080af1465290e0c4819b178128ce1118a331782050454b4a339c962f6a109c4410982129c251832b015e2afc1528ccd00aa084c0eb81fd18a20624762816f07ce088c5fe80df068e04fc0e3811284273a543bb877b150a290c52f8213013628ca5e5c4cd0986130464c8e9303ae07f41008c111d322f2c0c78e4a992b1294165887f0cc621cc43087bd19ee133c2618c951ab62b4c7468b70992b132c2618b4b1d1a32526adccf70596129443f866310e621843de8d5b0986130474981d703fa35fc7468b1a9d3f129c2518e8d15f20624725816f07ce088c57380df068e04fc08b4d7f960a30440c98e9e9ab713342618c991d1a2d3a2f5c4cd098613042a58ebf0b0e160c64c8183038e06ec2208bfd18a2152c26684c3061a13040578abf1d8a125c0eb8d5b00ae145428785ea90ff1cbc67b84cd099e132c26184c11afe2eac5d7854b10fd35fe67b872f099a130c6bf8ed38996130c6bd4d7f89823afc6bf4ed18ada3b3e3fc883a9d9b21b444a883a9d7f3a4c1008ebe8f9f22543e74ecb88d2) (ReplayFast.packedGroup 6 0x283c52883d314b129861648e0519c127de5308f9f13ed298652e8e051629297659b8b3094af3e945308a57077a29727d2cfa514b20f245294fa587860f545284cbf9ac235b424b8ac4825f043c65f412b825e04ac01b4fa3808602527d0c1c30e9e162a7cfc2cd166d22366d98db709a622327cec6bd1ec13e6e09a8036997f1c241b14cb585a60b4465a4b37966e34741678cba966f0b241628cbe93ef27dc59b8b1385862c4a586c4c9014d27de16682c705962c324f9c9f713ea196c4f94a4d8c4e18ec31f8a4c9f33064c04b4f9780ea12327cac05902253c6e1938f2f150920ae6d8882a9493016478d8114948f291c7ca863f0c6229227caca47149e18e45464a478c76190431a8a469f2701b404044c189b613027c8c645098e1e927c7c6b909dd325e0308c970f693e3633085ef08f93e2e16686ad0cc516be0eb85ae9f1322140b74f87834e3dcc7c2cdd10ad93e0e2a084c509553e060c382cd012d3dd63db8db71eea024a7bfc0431e9139d673a80989efb06c45204f7b8aae07c42d74c998a8632627bcce5f09dd325664a817a9eef1ef43e480951eeb00040514f73807e069c0494e4b832a1f360218092830b05040c280e101fa1f346db8db31c9538461a78e11029121a63ee88688e43048410b814a8e3f1c7c39084be9ee308bc054820a9edf10843ae4f6d8032009c14446f78f421e7c37b8dde9ed71c6c1d44f698dde15a439c4f678e261d7271cc6ef07060f5471c4f658832111a1dac17507693d8e20c8e1f870a1c3470f84469ec3192c33c4f5f8a96139425f4f5d80820b4404a4f5b8002024a16bc2d701393d66321872f0cf13d5e3d2886b0cc53c167828aea9eab12e433b4f53836215442c24f518b9633327a7c053038e02725d4c51b17513d360d98aea9e9700e47a4c1a1012533362728ccc9e8f06b40f88aea9e8b0b446754f438b063d06327864d0a2a143c3714f3f8f96210279ec1d90145211e423852a9e771d2c2c14f399d52060279bce5f01253cd62a184aa9e6700fc04a4f31864a029c797cdb70ff53cb623585e50bc200dc247848d09be290a795c1590fc53ca62e585869e4f134c0ef80a69e4b137c6fb4f0d88d63c32791c4df09193c866db8f129e3f00940404f1d8aae082a3e8c64b0d4512be0fe87d0815712bc0558aea9e37039c1bc4f1987661ca425f4f178aaa154c77f4f15809217dc23a4f1380d2133c0514f118bc20a6c135824c9e1f166c294848a9e1b13847604f0b85e2029a784c17f1d5605ea6e3c4d51b8d3c1e2c385850e021c7c3714f05885e05fa781c4f90a413b560ef85bd1da93c062ad85591dff17e42ff86e29dfb1f0c71e8dbe9df735fc75c87cb10ad3be63468ef790fa1f22725c0611c953bd60ec8abc9de7013428b8abf022a046c383815906bd36fe3228dbe9de31bfc304498b88e6262a777c07f050d3bb6180830306f13bae2888e829dd3140429d4d7f8b7a35fa773c1b71dcb03a40bf4ee3897e05fc39483b29dc3152c2c1481984da00da36ac8190da93b7e0ed854702dd07ee02e855b0ab22d3c23e41f983f607e276ece83097d3b6e2a181d903ce05ba76cc027050d324e75e8c929daf204c4264b4b88d62d2a76aceb9044a3b4e3f787c69d8b013c04082b301b13afe03b83789d73134c75c4e4b83b2392c0514eb983be028a75bc42f07653ad603484cf03b2061c758c0a31b72024a756c7510a321622751c64b1927023c6494e9f8c06360274dc2e100aa02725a5c64b10fd20be4178b4a9d33024c3e9c7d30f753a5e16280949d1b3a345424265811e03a40898265006d3a4e089870902293a3e2ec85869d1b1f0c745c7b701293a0e327864d0dc539ee08981150e120d7a735c0e1031a20aa732c281050a18041b04e4d8a0e11cc75181169c8b21cc371864f097d386623484be8f5f30343d7807c9bc3134c6f04e0180620a1208ec6030fbd045e08e801d022d37f62ac86e28fff1d443a188730ffe1b8a6c0c64b05b236026f0c1e5014537163a386e29b771d2c33a4db58c06298a6d0c7c30f6e025a6c4c6a70e5e19d26c3c7b50131361602e860308f9360e11580ac8ee710c439387729b031b0433b4c0d89aa30326bfc5410ad9356e0ad8db49a0314d409e4ccd8ece16b264cc0e1032205ba64bcdb70145079e0f387c7014532560f7817f07663aa436f86d70a461622649c4e51b89324623c8c518e0a1822627c04504c203fc60ac5ef0a0e11f2608c84f0ad930360308dc697fb065404b4bcb835a2baa5e0c6a50b62184c2948484975f138c03982ef01592eb612480369757150c0b84ba98a261b8a5b8c05b08f92d963318b61895215ba454c1ad11512d3e2fe86050dc52d362ab88609697142423a4b058ece1e7a57dcdb30a862bec0b741739b66150c0b98afb802a1e92575c0e902f52b4e01c8092957f016c28b847c957b01840514157859a3a220a7c14f02ae0de255dc4e109152ae603080a4952f138c03980ac915303a408a489b8a9a153c2fe86e2913316cc44ac72708620eca449c2f1150922360f2882b110b0034051468f8c8a0bc434745278112149a441c1851d891a66042869890ef00fc454480185962002265c4e90995219e2728eb090c3139475b485989ca3ad2415c0891c9911d62308474890b118c2424173811205ca0b8c08902e105be044816e814f))) (q (ReplayFast.packedGroup 6 0x8dc81883e718de074439781d90bd6160a18bc0990f7a20743f38347097a022c197831708760cf41fd82e504f6339c66d83e71b121cbc17886750d7a343218bc32f04b20c5c16f8cac887b36f40a54317862e23841978259011a0cec4688cad05b2336c18a832111aa23bc35e8306862f0cbc12c8099126a32b4202833b0f6a36dc3de87e701f60d1c046827b05b2339c66d83171b1210fc220843d202231bc1838d0d045622e447e8c0d1b8e0484820c14b00ce36f26c4c81d1ce212f41938d8907cd0c5e3f382f11a1a404449283170d7a263a808c4bb08824044637503b983a22346684935811e1f9c3da8c290cb72234684432f8132022c19782eb05d20cec13d833d067e24d432d49dd811e02341158204926b1ed43f3808f1852339c685888d1a1240ec8208d070e6a24d44e5863313b9410625d808f01164104384835d0b0617340e650418976172c2c187a3022240f61c98360a0771ed43f3808f185222346848d0b0f7a16d4397903b0ece343432286a90cc540ee3818d09207615fc82187a0a07712ec047808b09661d540e8871d1ff708ac11c85b28cb7234481d88ec8247048c7fd432f84b202643f3808b011a0eec81c83fb080a0fbc470903d05ce09bc13d88d1208e238447a88ed0cb623bc46e84150e2e19fc1978761862a336a197c7b5011e235461483a7065e223440b88f7114a1d8232dc65b064234d281ec2d51959096604c87bd0fee1ed43f38347097a023c04584b3049e096412f903d207241041fd840511c223d4822904920960b9c62b8d95065a0cfc44686a30ece3642825c2db054e336a824c08d0cfe342c16d904799b60c1c18a88d4a08b022c32b865b05ce0cfc4775041868e02643de87f704b2097c820863712a2410e1c9870ea0831bf431b8950a07f073c2af8738a07b02641a387bd0fee097c81e824f11a617bc00d903f06ca044423e894708e633ba81fc5ef097a006c384870308fa19ec67785f71a1540f612784bd01160bac04c87bd0fee0d1c12f85ef05ca0cfc33a870306ca096400d903b022211f42fa8ceea07718cc47750398812101c4695037880a0fc44a05023897a1b1c811503584ea19ea7fdc1211ff640ce25180a2867712f4045838f04de0b94175835f06761c1c3818674a0631c24088838ca05f40bc6098195193540be0c381a118a540b60c9819f18250fa61f48424a05740ac0c3818d179940ae5e18199182540a60c68c28a04f12f4812c6c920471d3433c502199020d5c63147e7811a2e1207dc0fb021e006c3f38479203f33f480ec49d19dd1f9e0478c29203a1f9c09680fb02120e44047808d041e080c0b284330852404c0c388d511c2033c03f8cdb062a23423f3c08b163a1f9c80680fb0212406280ec7e718dd406e0468b8503ca34223f3c08d170a034466d813f01f6055406884bb0212043c11e8585201a08ec0458b1d154a341c01c8061032a1f9c04988e10f720c6c805c7b300f9269621683b08fcf0e440ca88e911c2402c4d28703080e1f9c1af88ef04de0c844685019811a31bc5c28c9d830e07644674bb3993a2dcc0ed8bb2993b07940ec8c9ca02f336c80ac2cd1a15404e0458b1c81f7022c07d8b1ca02308ac43040fb811e03ec614500f8ea619e2806c08f185103ee1a3813f01f62f720b1c0cb02c5402e11a88d281f700fc070818d1d3203ea4d2d00b0aca159c4d2500b91c6158c47a50098df63772185c29d06151dae3b581f70b65401e1ba85389fd33fa42cd50058342025a1a8c04f06a20ad41405003864a0e0419350018586037a0e5c1cb05b93ffe0dd809c9ffb0b240d580969d2f010474b4ff98a9613647fc4ffb81ca04840b74ff98b9216ca195c2c306553e9660682f11105088e0c781d9088205041114ed389a63e92441cf2f06490b7602a82dc8447220c1118ed315793fde2e084ee85bb0b7404e42b787360ada7fac377056d3fce26284ef10761edc3f08093000a3b7a795c04f1e553fc61e1822697973b3c2b741dd80ca07740514a4181d22f2c2ac8a411fdf3a4c28e81148b6f00642db4fed804e18442464feb89ae39fa7f4c8630f96028a7f3c2f11ba6025a7f2c0ed03d605ea7f1c35705013f860da84ae9fbf0abc12482809fbb039c0a881189fb706540b74dd19ba2025a7ecc6010bf61b8a7ebcf791ee53f562dd8fd3898a13ba7e8c4c70d5613ba7e7c6010bf621ca7e6c8a70ebd0cae220832a9f97150c0c5816e9f93068c2de854105153f1e0cf80989e1f3b34330405f8a8220446db85bd1d72077c02f8f0e9f8b0b3404a4fc38bf217fc43985829f8304e429c450581de14127dfc5cf0d8e13ca7dec7010a413e16721809286d31d3433e414d9f0a025a094c1291b5105160a6836902893eee1bf870c9d7f01d475f415d80fe0e6c0ae4fb9911a1ed2642c1a5033232127dbc19311193ed602b847c9f67076462b4fb186720ba200fc031003e04627d7c3b302fd21fe235887e9f5b061c3e64fab80e6138c2454ed986ea0db40b2434f80323b62104c209069d3ade0bf8eb702f53ea602c811900620a1a7d3c05108f93e960f28abc9f3f06940494f23859e0262670c6e90e1930be0e5809c821b14ec791853882070434081803687af0f5c1ee83cb14f50f4e1e98a53141a0ef45084a5387a60f041e38a52962b0b647b04a5995de29461698c2e87a7) (q (ReplayFast.packedGroup 6 0x3ec1a3808f01160234123852f1c6210240e88547116e252c1f38c810526085c3bd88fb1caa08121f3c08f011607442a3872f012e1ef440e85eb07cd151e67382d30e96342a297c247024603ec25e86790a5a0eec1fe83f1052631bc4668d0b0cba263c4648221136d0a4e09180fb011e22dc4a5894512820e0c11084151826111c1498825007200fc3ec81448a5b12ec047808b039a07440888582848f048c25e816f0cf2091c1dd83fd07e2110c296808f185231bc6848d0b2036151c1688527065d14b6091808f0116342c168832f01e6172c0e744518e361d7a221c123011e02344aa89451282105438b844311f60814712858d12ae1d7c4528817074d110e4a280fb116e0e0c091808f0242085460984470526209401c803f0fb20522123c4bd024605bc33c87e7011e022c04681d1087e091c47d83a51826172c1b5c1df18a9091e0468247074a0daa21fc08f011a10f62e58204874b172c5d9436b9226245c32e8d0a848f023c5288c3a83c7023c04688b711f625145d98215182505be047808b081205ba0f0c3bf19cd05be2bf81d082971b0458a4123848e052c1a3808f003630a455280390246070c0df8d0717ba3dcc07087b91d8e03fc283850908f233ba091c14b011e30a4123816f0246078407d808b011a2344467901b06d6035c2e881e286d7023c61488cf203611442e98242848f05bc0a5824711a62a9414780d1094233f2123c16f0296048c0f084bd011e08dc1238c29154a339c01c8293051e0b3c1698341195a2014685429381f622dc0418944848f08dc11c891d124a23e425d808f096630a4673901b077e16cc405892282df052c0f080fb011e0b040b7833b11a222d411b892518522a9401c808282df052c09181e101f6022c04683fb080a234412183390bb6035a0a5c123041e03ec00d802300f2020412382c106760eec1f783fb080a237447088af119e10541c1812102961f5440a816e848f03340658079041e1f9c07d808f048e16e412082391c8e0a4c47088af11a604841c1828f02960eec3d4882708860b1418f8c2919fa0cbc80d84c91fae17346834247871e032c03c820f01f6078c11b836b116e0e944a288fb12960e0c39087d50fba1ea44508891104e111c1dd824712820f0c4aa870306c204444a3904319c22542123c08f10160edc4ab8711048d0dae25e828f081206fc148867b202d0a461c7870704ea0d8a147ccdb0592339a0f1c0fb097a090c4698cdb05920b341628ce71a1632b41ff903482470784107822b0246234421e828f00f2032c14881e311a50cd624e8d1e852303ec457838305820cec1dd903907de23d446e8717088e209441087d9102a05141d4803f01050a3e0f0822b11a20a3c137833905750a3e115823311d20784468812311a6078c068834119fa13b447741e3811a336c1888e2f11a9078607d801b00460a8404081e10456078a0f0c0fb0542006c011808103c2078e21f88ae83c30dac1c080fb03c60a3c045808d0542006c011808101ae0cd410787e7047207842258825104e21943ec82911182242c03d812102950a4621f808f119222cc2768c4b03ca17120f0c28f01160234150801b004603ec04080d7066e0dac0f18335041e1f9c21f88b911660a441c0808f0896209440781e118510dae147808b011a0a8400d802301f6020406b836b117a10fe03d8aa486d708dc1a1863f11dd0cd621e812306d608dc19a88cf083e23521b5c43d06d60cdc31f898e887b240420a841b045623dc40588dc874b234c11b822b120225121b5c36b1202105c11588d486d7048c482841f12b90a4e119823912022382147c1e3051b034466d41e38542078c06682ab1549078e18680fb0116006c011808d03c5091e2c9875e83c7020406b416d801e000400b4123845608c447040838fce02643da8db71b66005c007801300ce078c0ec81d7111a12ec046808302460a34123828f052632b40528d0918de09bc26a88d1123e343411c832d10b20c12091c7e7002e02643da8db71b66003c00980670706048c0ec81d7111a12ec637816d09aa196c4308d0c84b31bf4821416f99ce0e9c81c84050e2e23d20b6c0a51be212ec6e38d0d1a1221846374083802e02643da87e7111a36dc6d9800f0026019c0eb81d911a6020c25d808d051a0a3c149891d127634246378333060a0c1c11c88588107234c1c187e701321ed40918db71b66005c007801300ce07646f784470896196c6e390111a19019e819816e802f02643dc8ec70f6a36cc3f380fb068e023c0468259062e22dc469816d20720ff481b8945082a40344468123002e0034030806900ce020c1ab83a5041e076447d836b04090e964a2838308790dae1c188d30976023c04581d7045605bc0e7854906d6252c2c182210a0e03fc5e6436b8b42252476b852e8107048c4468383011e40ec406836b0faa212c0a5852d03b208844a488fb0b42252a00bc8ad0106005c070832f995a0d5c5ee406580ca019c40741239b6636dc091416d862e234c45680fb116e02643dc87b50fce023c0418c2919ce2234684832f128a0e0c21f8941074a0f0c4aa85eb041e08ac47d812102da005c03090408bd7023c0458c6f03a208842bf894a887f023c61484bb0966202c3e085b311f608e40ec8c6e865f339c0478c290f761fbc3de881d0fce0d1c25d808b0876) (ReplayFast.packedGroup 6 0xd32228c30d067211141c0892a85d7102c2bf845082e310ec19d808b0b721e7c20582eb002e05c21e7c9cf065e22ac70a88a5102e1a9c21d83cf11da08e44d8879f081614b21e7c20f082a0f04297433b897a023c1e789c30cea19dc3a68df90e9625f419d89c70f161dd43c48989139e26c420a8451041e14b447683c1065e229445588171c2a14be7b5844702d60e0c487822f11890cbe38d8415011a0cbc3ae895f0cfe0cb4183452d841e023c6fc897d0e36105411a822b118a243c1c185930ebe22ac70a843d088d1076495826f12dd0cee04784bd079e19d43a68df912fa1d2c33b89c3011610744c4838508a2083c19d88ed046a08ac0e988c5121e03cc0908017028e25bc3eb83bd0dd61e9a19dc451041e10541c2808f01160f0422388251042201c40a852d187a2bcc1d481a70da20d344b7863d067624aa296c08b166606546a44451811e022c0e888ed0782214a20ec08f097a0f3c33a874d1bf225f433b808b011a0cf43c7877b083a387406c441d939e26c425d808f096608dc11888ed121e16cc0b5859318a90f3e25d808b0966023436486c70d7a0364183820f12be11444e3852d0a5e25f420e8989048208dc118878d0f0626c4476890f0b66272c4e783cf0b26352a20ec41d0cae151c4e58671129a0c4466c4547870a1b9c1e18717088e20a439b452f938e083c047880b084a1f046fc879d1312243c4e582390dce23b41ed8f628a5b1b2404686bd060e257c107865707761d3422a89cb13121b9c1c28417088e208c41a87370e2e1c4c4be880b139d1146364808d0d7a0c1c4af808b0d8e03641078657097a1e4c3c8877d0f0e26244e789cb0cf6105c3898451077614b46ef8761125514b637286fd0e6e25bc44f837b1c2a111a228c9cb011600b400d82e5088625f41e184512086377c1434451939626c425d86fb1336160c2b18d488887023c1d883b706da1b5c3874389871225bc128843f8dd60d2a21ec3bd002e25ba217c02d00360a2462f440992de022c016801b129a0a241e283ff994a3d1458b43fd92fa0eec4b7808f0116272c20786f10e2e40fa1fdc821114211421fbc3f705a231d21fbc08b15fd0f9e047808d0eb50e960e1816c870f1bac7dd432f8d0a1c6c7b74317811e2692149c42d0771091e0458e0705ce25320f1c42d0d4505c6045802d00360a247d8828682df325c5694123811e0fdc6fc40178116005c58e411f8b9e22ac06c8e15061a1112033c58d08a1005e00b8067201a061c63740fb8fea097a033c017030612ec03385d90b0e1d3c0478ce7032630a2050c2d11a15020e3738e1e80cf023c6148017032a341a00bc08f18520284041806703ae005c68380e18a863f6c7218096802f004c002801680cf019c09190188107020c033812320320b0403387c101c223d472c8ce681c3019c3e088dd024603840f088e081c3023c0468205097612cc4dd878f0ef616b2041c0fb00ce22bc09187e70776020c718903907fe237447080e10e9a023c04682050b1a0e0c20a901518de1114110882111d22284712845111ed038664e8c6e8107019c3f38083193a048c63740838142019c09180fb0976023c00d84b3005602340eb82050106234c07081150a0e341c2a1811f08220e8c405842f02e2080c6d9884f0ada04e42dc85ac823f03cc19782c508a6336a070c06703ae020c0b7808f011a048c102858d01420d1c5ee803f01c2047c47089bb11ce078c2838e9901fd078e07d88af024a006c471847d1b521c1c148884b11a2223c1c38ce1208623c208fc08f011a08142c688f508761044405842f11ee080c1dc841b0e261d7c08f81390c16229c47388e3109236a2041c0a101f6019c457812305820fec4708083000a00fc0f18bcd17fe3f2c721900483c70b0407d8067115e0fec470808300820eec0508123003600ac1ab81152042333c28382210a8605320b7c0fb00ce22bc0b782c107f623840418043007e01045f98357198105be6778067014203ec00d802b02de04544718bdd0a12341a0b7c7cd0f7220b4021806711a623d405081230fce12f401184b30a0e1c2423a851d0bde197c27c867b091631bc75a8d6c8143019c091808f011a02840b788d3097602342a38587074a10fc467416f82de233c10284bb0e9e3ca20b7c4bb011a0e940b6c74f0b0d028603381230976023c04680a1080e161c1d2843d119d028605080fb0036008c19d808081430b0407d8067115e048c045801b00560234069833d11c2020c01c8043007e2a547508aae80cf019c0208cad011e05bc091808b080a07440e68067008609ec55f8cee80cf05bc160816d011e048c045840503a21f9c07d83170132004c3da8db71b66019c0eb81e3067a02842e5898718dd0286047808d1766304c75c8c5480cf12f404780a30142019c26484d309aa0bbc6258c5510ce31620f1c4050676394a0b7c123048e05bc0f1808b011a339c149902720460362149c0fb0116006c011808d202a336c1a086cd010203520f1c3bb05a60a3c3648d0a82df091c09180fb068e023c04588b702de0eec0e881e312820a4c4a283c307ce2552149c78d0f2e14b20f1c0fb0966202c1f487c11d2a078a0b7c1230fce05bc04783f1190230ec3e081d911f505be0b782470246102414983fd0a5910263cb844282df091c0918e3102de1e3414942478246)))) (q (q (ReplayFast.packedGroup 6 0x1f6641d8fd48faf3de404947c189ce02b23d6c0e903011ea636b86dd0c191e9e09c83788f1f1d4c0e18e608a5f1294297452d826a14b23c6c1ad14810df61be8e108efb062c76d426580b209920b9c08902e51dae0448afa81c3065407043d787ae294a347c6ad0d1d1d860428e788eb7174c3b54047808e3e7a390c0391f8d061601d81848e270b4c7cc46f387762982372c2cd19691a261668e048d0b10cc7b8468180ea3402338c04d1fb9197e0278fde8cb713647df462b8bb23e822f5c1f116990e4602b8478825f0e4409745cd896219e22d0c12d041515fe2a881b10b0d15d63a983fc8a931ab434645478a82166a2a2c6890b3914be2a085bb0d021a247ea8e3b0b3914b609885331fdd12f63838606894f01340748155035a032c0408113071e099415c445d809a055445444519c261a7a21fc5e11b3910f62e68584886b01647f1442f808620bc7b9442d8d8e19e220ec057013910260db8e90880f175427944038a9e3bfa200c6b70cc10ff62a881bd0b110eae0d783ab03de05e21fdc1f10aae06bc0bd43f98a823e1a1fbc8570f7e3dca1f7cff71cbe40121f6c4d709150fae26f84be87d3018475c43e78a8215ba1e7c5450f5a225c39c43c188da3a9a1d1c2e10cf50e2603e800f04b90d7e234850f0aea3b0219dc05b08f50cce2ab8f468663134c02f432f80a211e218ec1df09a616f42a08fe8862f134c051431380a60272188c4f90a6d0c3e162809884a303a40bc424788d601dc5d6421d826205820b8c7170e7105ae379834c823f1bb408f4163811e022c091c4a710a5047e32f8717079a1cda07ac4bd0966023472b8306814319946d7809680cf0cec033897d1016273c0508123139603d419e832d067e26244af89c30f36106c52f88ab1c2a11441dd844281eb202c4e7812313961c4c04582e905ce0eec1f583ef049e26244b7841b19b60dec378834b1006382c3d588a11046227c7b384470e6e0cbc35689c28143019c4be833b011e022c4a680a1084a37e418b89891396257c1ec831101ea2c9c7028d1c81eb019c4be80a1084a26244a6831712be0c440478df913960f643e089011016273c07a896f023e0dec1a08445138620844508a5e81eb019c4be808f01420edc36b83b106da2534016801b02c60a141af40a181ea019c4be83f111da0eec40589cf1c62272c389833b01420c342298989083625340b1892b0702111441188351ed2266c38490430c82271a0b1c06712fa38c44e5880b139e0cec25e84b306820ccc4e186a312be19743428d1881eb019c4be880b139e0cec05084531312106c18683bb011e25bc1bd8445104a208440388a1023e0d0419989c312be297c34289cb1ede1c8c1fc874f0da20ee4476834d06ea0db407a893d01e6058c462411f861a262440589cf083625bc1bd8445104a201c047892b04a20e241a589c70de2272c3918787077210b41a240a1929a022c016801b011a0284144824702d624ac18d830f1312257c22a811f01b105ae016801b129a02841448247011602340b5898907da115419888ed0746034c4af807f062623144e1821d0f2e26c20b5c08d062238d44af40a1811a0fa44c48cdb06360c44495895f052e10b41824067802e019c4c4833b0976022c016801b00560234050833d05d20b9c22a840308020a1c06980d911da01fc089886d0fb5028603389890676022c016801b011a253414480a10812114c12380d9023e257c18989c30d86382416282c716a9047e0468e5b060e24ac361831d13850286045845d08aa27da033c33b082a05ac4a683bf002e25bc1bd80a102e22314033820f0472111c47680f507cd019e4b7837b129a0efc20a808b011a0e8c10d821511da243c4ee811f00cd05c6050802d003605ac00b828912de253419d808b047a05c41d1890f163a0f04047808d16ea076460b43c1811e02341688fb31711028619d816b129a0efc00b89b1078210544b7837b041e111c8098821102a209440380a1079e0d2a1f3c821102a2094403834d079f1b441d343c1802e25bc0b5894d06760e8c10c8221121e05c446243a3929a0fdc2174171882a023c0468a910b1a0f9c096895f04060c4421b827107f6273a033c2331c4a2a4403389ce82d7105419d808b02d6270c19f82e905ce0eec0b88825065e111c1bd838108390cbe19f808b005a006c046820f1c56034c4d8821f044223b446284051ddd05c6045833b067e0b9c12782e9077602344038171138e0e1421f896f04de24ac66d831512be18ac1838697137d05c6045833b067e0b9c12782e907761e1c4e58171125609bc1e0417181160cec19f82e705d200b400d82a1050e0d64821416b867605ac21e81711042205420a8825100e0cbc6d289ca865f022c3ba89c7070a0cbc203896f0dd60d2c31e824f12560ce4173432f81160ba419c863d125505c635384150746022c016801b011a114417482e702e20cbc202896f050e09c418c895f086a38a20b8c08b08a20ba4203817112de083c1bd8446878325bc1bd86f106950cbe21d8cdb081e0c84137892a82e3022c04680d909661de4279416b8d4e105404584b3011a273c19788a51156382c40b88351c2a0f3c0b888ed07823dac228816b01b2243c54882eb8b9e13ca0b8c41508760e8c19d808b02e226c417589cb07861144174840507fa25bc079837b0de2) (q (ReplayFast.packedGroup 6 0x3a9e3588dd785e2375a36cc6e10db21482750c05b08f13a6626a8f0a83d307a43e34e958cda3bc259bc4891f2e37d2495c2cd12551aa60d58c10899b1aa430a8645099a1a32372c6e5166d251e2f889469d23347c698850917d1220e44180a49d1f067476a4e8b8aa206dc2c24e79903a068477d88570002396e3df8f4891eb156c47a4e5994c601c47968e1c87fb014407481b70a2e3bcc1f9c3f307f9395e3a58e8e9cab17bc7da4e538c2e3142723c0710bc21232721c05114c611e438286098bc61822258c64f096201c41978e0909f2122a1f5c557011e11ac1f54c2f85c630ba442c7e11b6e2212720c36f0bcd23b62e488ec887b145c21e4e3b803201dc6ec847a9c63191435687489c5f07c47be4e2b8f6e3812582c5d3160923ee2e086b91fee20ec3fc8e3d11f538a61718e258e9a3e7270fc5cf098138765318c51065d385e2e4854b0ea607242c34e138d66131c2774b61807202623e0c1b905b917a603587c085370a6c2f4861e945307647894665812e1ef43dd85b51b9e2d8433243f3839203a41f9881894431bec7814397842a3d9211fc23f072e08721ebc36f0c3901b628f80e902b2023c15f804f00da0f5c087815106f223dc1248287006e1c141e043d78a3e03a415f8e931156147427d8fae87a70f4c1eb8a29143e0efc5104a2987a20f145144e1180b20d5c1444af3966a2b8c0c88af28bdb19342f64e099dfe298a666c54b199a390440f4e078e963e72702c195012538060c982c9013137f6280813501e10b5e02a82d6862f018418b4dfb83ae21826fcc07309c612326f8c64b1ebd0fe62dd83f89bdf13ac06c4dd391121c326dec09f01b136be35d8dd69b53180c1724d899e5e037a6a9c4a90ae135466dc87cc9a3b20ec7ba883884bf011412f4d1990723f42680cf210f6909c61bd83bd132a09c2670c4eb0bb933660b481ce82cb05940894ccb85c6027265ac187189132ce1688f5d194f36bc4be4955893a2aba464c07309c611ac04689551fda232245cc18b117132960048f908017002c0088f90992f061c61c4c858f6a3dfa112c7eb044923d607483ad11e931360d18c4c8bcf179c30e4c838e0e1b8a0fec507072102b60fe80ac98ab17047eb44038a9a100a5e4c8730b96160c3cf850f0eca1b8a2c5cbc90b15313639a8572987b1b6c29c4c1180823c8a4a6c94d0fb9302e24c8cc6981317bc5314c0799c60b3c653425f8692097a07dc1a5069203ec04c4bf39d9a25f25f7c49516812c2e2e085bb16152f460c68c3c900b06844024b4d825a39ea593cb27034e2d325e2ce17032606ac5e24bcf89fe14e2257c1a1095d06f63a981bc979315440e64987893a261a5dfc51101d604525dcc7050a3a1b843064baf9e3a05fa5d6c40502312dd66428bd1033e2fba156c2b1055a0de2442c1d9110a3f2a1f6c07107d92d961bb836f02c12a8655082cf15392d360d28d52964f2fbc0d58c06962f192c6dd4b159bf605ea21ec54b038210f21b4c2db06d1162625c858895f7131c5dc47b18b921ec2575c19518152b4e0ec8fca956f3aa433e43f387e6046a530c73f0dc5297e3a9867a94a70e7c0b04a5188561a8a4fbc0431d150bee17d89f6948306d457549f785fa0de243bc1d910ed27760bf80ef0dc5273e20488191d5622ca17cc073055a186417c49cb8356064c62649c785a232ca4e1c4931add26fe24a8d689377127c24a8ab0936f134c3d249b1819e2a924d2c7071cb9266e038848e931f0b44656456b895215aa4c4c1a50131261e24a8d668cc71914355866292fb1914355866092df1f9c0c0495f974e124c5d1495d9d5222543cf49578baa13024aac073091506f62a881bd0b0d22ae1ab88aa916706dc45949518b923b824a6c1871e6d0f9e2de83e69297127467e4949858a0b3466948a3a006228c19349478bea334a454c1b1115106be22a81af048525160e0858a9283061c7c2893a927b11bc12580369277061c76f49359ba63f12491c4c7124524ae1628cca924b03ac28e49238c8a1a3248fc52903ae151a48ec353022d245e16587350ccd244e39a81970add243e1738412920b13e46cc8112876f1ca41db4901859631aa47ec54b1e5123ee165873503462d921bec12106f9076e0d98ee482b305640ed48f9809a0544073811491ef0ad4157837891eb06d40bf41db86a63e5206fc2cb01bd06260ed818891db07242c248ad809e0ad445648e783ae2eba46ec031050106260c48eba919b0c0c54b474985961d22464ca43006d23062a188c0918b19143568f5687131fdc3d9838881ff004c07f48c1831615b245ec5410b7a06742848c1091733fdc3b58838916f03b40c048b589262d02459c5510b1122b61a98280915703a40da8f94915315440be47ad8aae1eb2453c5f7058e1982452cf07097d225e0578b1c90db10a422f425183660942433cf0f0fb921460d185bd1f92214475d485390661fea40cc5511dcd09fe13f8818909f0074700484b833e06645df4849897219e240dc1ed02f912be0c1819f0332206c6a884af17d920be41781ab034e2f22417cc83034a2f3a416c4f90a3920a65e681a51901209e16d900e903b06846bf48178cea12e42c1480f893e2ada405c5c10b7e343a099c133025a3e52402cc65032a30223fac0e9036a01641ab811a8fcf156c6fe47dd8b7e3f4a3edc4b90cf5) (ReplayFast.packedGroup 6 0x54c028846914c611e4608851509fa152c70c80f10bc606c44524c1180a2298c23c870509fa1482434c1a51821170e0478551169505162e1886902892c26019817b07ea0602574cae91d6d249608b892502251dbe3b787d095d303bc7ec436186de0d8432f484383d622da417c82f1086067c0d1819b15d12c0e26d8aeb853a383c34f43f787ee15c2570c5531fb1203e347880f1ab129fe575847a93b309646f5811880cf019c318863513b124d635682cd00ca0bc40008934932b29fc736495584763a92005c6ad0016198a417c82f10862b840d48b08915b1c8c3aa4885915a00c40ac4843908625544428b34908720bc581450d89f6147227ac99506cd049627a812510861432678c6e70e1905d60ba83b899b3083c66c4cb5882e111214ac54b0b0d006e015801b0225048614a812090db2464436429d8d3e0a743514ae38c0619da442c19d03462b8a30fc041059e025214dc29b0c3e11bc01b45118992221427742f78a220bda506cc0d05e2135477c49b78792283244dcabf1bce11fc44d45898ea6403c4db858882db17640b6420d84861c3c05a820c994f3de474b4ca3865e143c28a8a6300e2014425d854f1e5a1b8a62fcfc51cbe3e3a582c4551609303e0688c2097e7143c452c8731149100e20187da97a33f146dc8dc697670b147704baf8d823d825d6c8730a1e3af470c4b6786e20db410540f981f20d32335c66b097d2bce5d6811487e7016c28b83f295d73c5c51741c5838a0b7256fc37306da0af22d3c5a71f8110a6214820a874b152c1d244ab8ff212ac7ac856e8dfb150437e4a8f81163962435c2cd1b7e21ac43a8db70f7e371c0008fc4951b167417787570d4521c616382a510e102a60548e1a947f28f457f49b789723ab477548a18d620aac7d2407780ee1864246458189d21602438c6ad1f49211635c800a825704ac0b045818afa15dc2c08eca904f192c360882686bf14541af480d94c6178470e48099c12144c19747d58c9617743afc4e50d7a3aba37ec087136d0f861f080f90a1508461088f648437086c041434b8de20f541a5441b8442111a0a3c2210836051c3af88a10fa91bbe37e903c872705d4054820482931bf41c98362827704ec7cd4125824a0522369c4f9021905de27e810702ee03c2285c6ef069a20243d58845113e142c369873887473a6c3018d851e8216041d147198a0e395232ac57d0a39165632284d5106d14f63b3887083fb07f40c243278caa14f2032c2f109aa220a005c4c710d620cc43a82131b6e0bc42fd8dc7014e0c9c801841b0016165403287191f99107e31489c88243107c090880c913317fc44c4a0b951a282c31f8a3e951b190431d8a0888eb010c72484748cd311b423485870a49182633486088fa71f4c58e4a7994f238822c4c589201d2a1e37486e7150d2a2e23c860c94f306845754a6f991e32d45a14a69813a034a532c0b91295040601f8100947b31d41688c5e8acb159c53c439b873628f42b28a6e947b15a42b38a648acb15945344949897612d401b47d39292328a080c1a71ee61f4c08046338c6628f2405c80b19352a266718cf10346065c6074a4d9a3606ac0cb8af0831f063c5268bc5034e2f42526c18f15e5203e347880e8c23266c24584e10c21292e23589868c6f18dc52686290c82292a527c2470c3918de5268a8f0c5a293a0bcc179040518ce31186368c5f17bc3178632831f2a240c78adf032e2ba20c7c18f1c452a260d28bc4947b28f4544863b151528f63148627151918de3188635151d05e65d781788c5f18dc31789308c6724cc4ed8633139128e62b48567133128de0cf8c9a94032804502ca05146e165c51e4a058b26164451c4a01940628042c78a04942719143b0439b942a28642b18a1282bb0e6c0ae807f1fe908960ec888d0449215e32984be8f4b396c42b45af8d2e2a5a051c0871b6e1e94051853f0b5d29fe6dc8eb894f7077c74c46dd8d7e13ca2f2c4c70d5e3fda1b5c08d09d23732130cca7012d096e5d98c1306d62d9a003c261000e096a126c5e504991b5e37086dd0ab9183e36b86dd0c1d14f623584d7097d121e5218037090e04ec29e42e3838a0b8a44cc4691e2e3b720ffc5571e9a076c0ff87c11e311eb62ab87ad14822262519c1f303ee23da517c64b09ca3862513c6a30d3e0a7430f405f89a6068402f4a1f80b63bfc23d473b830e1cea39ecf911a311cee44687b51f591b467358db11da511365f98fd08893172426c84f286271c046ff4303860628ca171c2e306250f8e70281951f710f7e39d86d10e790d9e226836708910f361e683c507be0f7451743cd879a287c1f18a7e879b0f341e58a2687a30f7c1e68a7a877f0efc1ec83d114fd39660288e5899d701445f6c071010125560d0819917d91bce3798cea872f0e0c1cb468f894225522fdc4d50d1d17b62fd85ec9dcf03a478243698d920da2771c6fb10591a160968684826b04d47744bc189ca2f02726c08f1dc501260248e4c9dcb12e47834e2b9c561f0a770c2a500723a5c6d687b9001e402a76fc0e91e0a01b202fc05f063a1ed47ad4edb8e0a1482359c6b31fcd3b5e26980871b6e1e940088eb892471aac4914ed58c8a13442a4414d829a1ef428385b51f1933ae3448cea910b20ec44288388bdb092c30b85ec9d9b0b1c12e4ec18bb61302755c6451f15))) (q (q (ReplayFast.packedGroup 6 0x1ddc701834b069a03cc09085670ac6239424986688243093c5898889106a380c3bb86a708de11a4236873907be1c4438a86570dc6086c28381670e1502a670186a7137223cc4ba821f0ace0dec0908211088e245420b80a912c504861bd88251046201c41a80f9023f0d2c39c83df0e2a086a088c88b0106380c1c08337061a11bc236846b02220d9c4dc897506f6047c4c0872704a610c438289c902ea05ac0ae8219104a2084403834b04ae09542fb895312660f7c1fa82931c5a157c1da896313aa366c48a8121119505d62188727070210640ba4219888e08640bac1751229047e1bd84150e2e106c4e4816b02ba1cdc0b8811f0bee157c4a9834b0136200c705881510460ea466c844682bb0dec44e889f100e38541a584470522093c12a820f11960574499416b86f603cc085816b1196382c411829088371054237846908da1c1437187a9049e0d2c70587ab1046227c14881711196157c085852486cf222c0418e0307020e1438681111116020c701838108de11a423688891122382c41a8e1508961c1412986e30e221ea439c824f0abe0d2c292896d12ce042c20a82911175086e78a886f114d04461c0888b0106044431e821b0eee0d9a1f8c62912e10d9e25a858308d626fa10dc56306ce26e2088ce030eee11a44d1896b070a1c344448e0b106a0d2c12781110436059a1d3c2350101086e23586c7130d0446701846f08da1c2c4ce86e30bee1c4439b408391160e04041821b0222266430789a3070a1b9c38688871122205470a83a708361c9c1f8460f92421ba41c2870d110e22244488815106a38541d38dab08361c441f8c3f1076a241c10c8f64883725e4239897e822311a4236870902210a4670d841a8437020c44583810eee12d42c38291137223cc1ed89811242272410f8567082a268c37681710436227c4658e151c36111a148c44b0107222c1c08777096a18f452e87110eca1c9c14885870c1e0e14373808306ce2c4c44488351b561ce42b388e50437043c6e64083810625ec46188eb082a086a041c6e7070a2c4c44488350e72159c46f88b1082a0884041460f806612d40bf89b911e6260410f8567082a183c4658e1b088e208440a8de68c1f2754479846d08d636644d684810c1e35c4117859112290a461c08a5d0e4e1c44383888b066e235c47f81091cba0a4420289330636254a47fc981082a26e4383846908da232c70d8221088e208c41a8dab0222268a46bca5d0e220e14373870d111220d439b86570979222e3bb89d713c10cde19b8381932618f4314898c8223044429142938e4e225414980a912ed0cde19b83808b8b1b8c249c705089719045534337866e086410f846b1376261c05c80c50d9a2e445958d2700d2133c0218eb0866f0cdc1c0c9b90c7a0d9e31489b4866f1ddc19b8381070a386c1bd893313c2232c4ba83db13021c5c1e18367104620d46d589a3025e09bc13a8953023e27221edc46f08da1c9c1298a5d0e1224da19bc77711160d9c6cf844b0776105c20a833712ca23fc4ad83db0e4e0ed446b43378eee222c1b3844b082a31ec589888f10ca367c34d833709261dcc4c1890307b6237c1158c7c892711ac2c685c50926349a63dc3bb1b612a9e31e8dfe911720944458b130c7a2754235862d092a127424f8933068231ec69280cd154d2c4e3bb8cf113af18a431e89d687831bfc1e0465588d211b43828654926f268c490c4731391231e23988c6805f11bc235802f0c351bae66a8615198d082637582088537248449b402f896e00840178029095a00cc235829d05361a7a52ec46f08da320a1e4c895124e0f22372cd4d0dca2c4c52e4e1d86e20ddc15e437f896a11b4256846b0a6e14ec09c85b284130dfc10483869c370e2c1c189929c071bc437389749bff107c38e863513a9379e4c98981074f1c5c20a83c3074d3336236846b1d912f1633c8606885304b421449af8b2226ba493c3d50786259a138c98104e225d2490c92107aa249a07dc04501f512be10784ae84f3039c13c416d838605b207cc6f501f10e4e11583928b970b6c81243a58b960e92054c33701511846038861087a30f641e848ed8a9623b2537d02917890e7e1cf8e028dbb136c36e45a789fe169a03bc4e100ed03ee16780fa93a3172c66648058abe20124e2c46f08d638b24ccc9c5133107960f28c128c1f11a4010846b1a8a29bc66582dd0c1d273623584f189e2261a4d4c4811add269e4d38473139924464e884731351241e4888473120d271623989b29343271423989a09b9b11a423687090a4912f623784690979294637d851c848309042c34427884e29426dfc701023534662348cee8c7b11bc2358d188c5f18bc31e435988de11a401a802102ce181c1ac82809b6322544c04d599e5e0ca268cc6950c35304631c864113911c76237846b138238b449643c18e3a0f021a5c37b0695107e311841e9613188c4ce498b83be3ac24bbc4b5161125a67bc8096879325a41e48976930b262c4c248578afa042c28f463d938a24b431e89c88d0317042884637981a0b346dc8e888b631bfc303455389ce02342aa885684f30544340426984d209e401b415380a2154c5318edb08f104d611e815502a6014468c84df14c611e460881350a2a13f407881b103e222a473085b104a61dd42f0877700fe18da68cc02b02aa) (ReplayFast.packedGroup 6 0x76e096841c808b011416181da87c306cc1efc0e91dce0d320edc19b03b50f6e44982f11b110f5600e8f1e8793030c5a843c382822ffa1e0c4e506b20ef62728dcb06850ed60448f3487531b0416d87451ec10e660eb82ef178109a64e884788043008413443978042154a1c9c0210cd50e1e01088a48277008409d412b804204aa0ffc02103fd0dae010836a870b0084243438180423a8a1bfc0211be109fe010827e86cf008472243638042129a081c02102050d66010871e869b0084726434b8042324a132c02104c90d1e010869284ef008413b4343804212fa131c02104c500de0108036866f1d9c2ee432190723f5218ec54d0a9e3f643ed43199eaa3c2218ac82b1bc1079e0f38baa800f0f5400342b78f9e1fcc627429f804211fc274808d08f611e42fe858106be2fca14dc54d0a1e141214cc54b1ea10a5e1608e0685273f84609428b83560a2a148c2850506092c38486e284e31c241c7836284bf0a64707425789422a9207fcec701fd09566488a62846334c40648b508443023c2ad8f0c843f13fc2808b4b149d049e38281268437150c293420b838e3d3c04585510259076e1a480ff04bd04de2838fa6825b0084074805303b605ec773820b16ce04b409b8e931cd2044a10ccc4b17f22e9c6bd8e6b168d085632286ad1419084679f8a7a815700840db855101d23c24773840900a639342c380ab0b4608cc5b38b4d041506e64e78753116505ae287858482bb061c6d08a28824304840c38e50824331fc609406f80de0a7a054c4d7091638ec244403588aa1e8a019c19f05a6025a017c645108a1982014c1a11315008668c846908da00d40198a4b024217545288035096e00840b58033138a12b4090877f0d3e292c2ea85cf0bb60844532846b0436268448886831ade364c6508d8f176a1204241831c804300d4108802108da00a42358033149604843bf85cf02d600bc29b80812012085431f89a0806b00d40ae80a9037200cc3c88211096a11bc2358e2d0432160c4c289990442086c10880a9134e292c235849f092a2c242b18ab3019a323a10dc211133e11cc4e042199bd600ca0aec033006a37ac01a846b0422057403f89ba806b00cc108846f006a00842358a4b0d8e1b0c30d8259050e251c496862d1381085625b84ad0d3e11ac4988939125224bc34189a884230084014846b006626ec37c8ddd1bbe0202104c2970d4106e60dc8795006506e6256803314961e4c279417581ee0822054c0a90065047e4ae818082232b1407ccc9f0282300a054ca4b0f1212b43c384f2806711bc23480f9023e00cc37f866d0c0d020e0dc8cca8067047c07c846902ea00cc3378111023e020c25a8021005212b423589cd130e26ec3ce837f0b5a033404080b9085202a20bac11f01060d0c10c4033823e020c23582150422047c07c85ef096e12d42378469004200cc2358797149610b40ba84bd1bca26ec2c1807f018a26fc08c8bef085e2f720bac4b7085a0d62054c0a902e9086623582148423047c041846b04220856278879c8423047c04184b5095a11ac3cb837f0b5a05d40548231010612d4256811f0f2e0dfc2d6846b0732261c05c89ba82eb12546b5411f810600bc08f89db0c4e27520b8c2f100863a320b5c46b137503e6237846b1822107c6ff871d1c5a18d449940a9815226f44d7891a815302a4486858f121102a62c985971355020e04180a901f224dc31d89a082bb231c45f40f981f20572090c4ad024103e607c846b130e11a4010846d0066175428e851f1d2602a4041846b137601fc31740f9810602a42378469004200a4235885713760204716863281530f04237846d01520d1c0ae8785042203e40b589a30e0a094c32a840e82d7020c08fc46f08d61904314863b02d624c207cc08302ba1e1407c89930c76264207cc0830152084408f86f5077611a41bd80f913b60e1c4448e0b106a0d2c1a6824f0a120f7c32b816681f302a4041815d0422047c10d863b06f61bd41dd8215119608644128823100e20d41a680f90a1223cc0b883df13020fd40ba4219843211144b18419122a1694342421586f61bd41a38e3901ee382c28584f504e2208c2b48215043223cc48a89630b4a0e4a10dc0830152084408f846f08d60c3418c8321063e18ec4a989631266188414b827313aa087c465821b1c1a38e210fc07f056d086e28383bb004200cc2358af3119603dc1cb8915199a26b42408bf484330c6465a4211815205743c28219132e08441de8895130508663c283470792084623584951a8505d64ed865d12a505ae71689d282bb12b4041812189e6292a054c083015225cc31d89748153020c23784690e0e02a413d860c823f277c31d89e081531c1c25b846f08d22f12041c7830f020e04445808307aa0f0c054897507b62602054c88b0702020c1ea83c307b20cdc3bb846f08d602a4493893f0526256418a829b1c5a0fc2088c27302cd02a6225846914ba1c9c3d4827b1285020e44583810eee0cdc35380831c0604440548385024223ac4b6811f147205746e984b51c1620d41a5834d0e6e17dc07989b30e0a19a20aeca3908de11b438885c4823f0e141c383e11112382c41a811e82430e0419b888b0106044405483851626223c432812111b6087c2b3849d0b8d04861c083371116020c08880a9070a2c4c4448e0b096a)) (q (ReplayFast.packedGroup 6 0x1f846db8f88800f12742538013000e0c845ce4007894e192c009808b10fe097c0038ca318da192c045887f19460dfc0258c2f0b8614fc0618071157614a468f822719e616fc19688630fe20624671422798860da419688110ff5058e0ef81a31d760cc43f54007802638a412f84a70026058c19080c3000e31046ae82271a3d0da635d8c19088e30e2113c5c10a21001e12f84a70026058c19084c90c96022c43f853f018601c41c08abb0a52001c6a58d65198a348c15386bb06563a1c7fb40078992077c196885b10be218c42e87f90fe639c43f8883d000e1aec7fb8d41088e330a003c5bf196e346c69081a31faa0f9c11386310c7e0f64003432d8992077c2df859a8643022c0258a7f0659058e714808b0096058c53f8c8682c7058c60980c3065a32245448c791916223435d8320865b192c045887f018601c419784fb0b8e2aea0b1c64b011621fc6368f0114c5004e24e81630026187c1968b9c802718bc30f84a702c6170c12f8013104e0ea45c68b6f16ee2d8c5d086bb00822532009c62f0c3e129c0b185c304be18cc1b48b7716c62e845cb84ed0082061c26285bf12820b3c3de87d700261fdc318863f04b918ce5b78b6918262db41978a631cde01040c985070bde03ec5af462f95aa187e24e81630c3e33bc196c4a709c2097c1978a630a2a143c2fc832d0dc518a60068eb08c3f097c0b1861f104e036230fc4a702c618a458e85c306d2187c2768c19030e301c04b461f8f6a187c0c3888d1abd187e2e18c4089db010430f8c9701250da612f84a702c6170c1028e6f0752328c42581cd1696096c467432d81b21d0c3b686c1175e0cb43e84163893a0da4253825f02c618bc5cf83a909d918be1b4862f07522e72317c6330b82129c0b1836904be18bc5ce463386d2097c5b9416386d22e04253825f075217740b14369893a0da2307c04d0ac50da630783a91aba129c314860f075218cc26484e10b8218ec0d08e7f0c2e330402087d70d4e1aec68f845306d21d343b3860d0df21e6a31dc60f07522cea319cd5d09c22cec6af8cc100823d2419887b48c1f129c12f860f0c663574276c64b00a218bc1f585b9024629fc35e84ec8c67129c307862904be17043178cee8c5b0134316462f80e2192c028832f14c60fac2fc8abb024607440938a7f11d203643ea873f065a2eba307c62f094e097c2ee8d5d02c718840b1860e8c5f129c319862904be177431781a10c1e3302319c629094e18bc02084e10342024c3da83311a1118be31485c1094e097c2ee8b3b16a618840ef8a9112150ea6253807104be0cbc53185f91576049c1d480d88c5b37042b1462984be31ba313c071065e298c2fc8abb00ee13e409383a90b89188627080710c9601441978a631c3217fc55d84fb1e0214845218d990a7207441b88e7a8c1f13840388051065e39fc55d80771b820e146fb84f919d613b41a085c489db1384325860703a223bc27688e88c0f155453145118d7614422fbc5691a4d097e0608cfd093a097a2d1c1951f72392a12fc25f19dd129e2b48cf684bf097c02884b70d7a17643a585ff094e11e212fc0cb0b46097a2e3c0770b8b37dc67582b906e214e22d6c5bb0a823b447ea45a394c60cbc0388abb0bf2138409384f900ee0144305815519d60ae41b8838f0a7229fc78b876d1ff6006a12fc25f0ad2359a12fc56919f215a406585ad195201445a0847914c617e43258a7f0046097c2d185c684bf13940288155175202043b6825f0b89171e1c08d27058a29bc0e98a7f05ca234a2e2ce350d4916b606585ad0ad2331c2b48d271d2e1edc41d8d6b0d763f522d6c56916310d9626284c9174903fe1b287090bfe3e9a07dc34910d203ec07f87b8890306c424045a38d7a1d3458245818cfa3d5479c445d8aa20daa036c04f02aa11740d6878d03de01b20c0c58103010c5618a888d000a361a2cbc19715f1164e0608b4683cb077c0f242b7856e1ff22c7c03f131116162c28b7083ef07dc42c458586b22ea21dec4170779160e7028f491825160644a87d08ad7192c35e86768ad3126467e456781d603a42ae4563811e03a401b453d85c214f22aac08f1e020d0a2a9c2a9197503c628180f0872f0e5c1b5445186e6383c228453d8c06372229dc2d319d1142e04780e900ba0b541ab850b127a17f47b64527832a2a620f9c0330f76373c16985c103e514961ab81bf1f2912e6074893d0a15029625c80a48a3b0b647034519819631ba285c8f517521fd2282c8f5175107060aa81c08a03146477544f58a2e0fcc4e744f186d612fe7e784b6897b0b7c52f44b78d7a2c5a25ac543122510be327842e89570b0425544ad8e9617644248f430cf1129e2878eff05331d8c3cc879f08b61c3a0f9c1a10e6a313409b866483830a6440f81c1177e07cc29d4493816a2b52244cf830fb1121e2e081a10fad120e39a8d530ec10e66325875e814b01a46db8831014a0e6478941378bde04da240c551192911be077818088db15042dd8bcb1fa911ae20b853c88d302d45c2431580d20c52225c20f01b5111e153832a888b247452444318e6a15ac3a4441789ca105a217c555068502b627380ac885303a44b7889504a61fd427d8a40883f10dc3e8441b8d3a1e6a20cc0b71761105e2aa865306850e5e1cb8ae0882b39bc60144098186336a1f8ce6f19dd) (ReplayFast.packedGroup 6 0x233402c802701ce03640d4c155010105fe037864b09c207bc466802701ad01be00d800700b2192c1a9802701ea0784073806f02aa3e4a0bec17d1a8d039e137867680df009c06c8007004e006c07a81e106a605fc01880e706f23bb447b861900dd05fe046800700360d4c01384e102fe03d6270864b0bda361419086750a2606a407a86a283c3009c00d800706a6035c0b2c4e10c96001c0b280e706f23bb430c86a082cb02340bf413d9c3a078415e411f80e2016409e401b89c2192c00380270036047c0f781650412055408b80710c962aec03ac0750ce908261b68373057a0d3c18180d682cb192c270811f03de0db41b98375000e009c0b28071060603620f7c43708661a8a0b2c059057a0a1c0188164823f001c013811f0037138432580590bda361453183210cea144c016801b03520a1c14e8de2823f047c00384e10c96016406a8f95022e009401880e7050e053c0f784e1017637d424541ef88b639dc0f0cda7041106a63808bba823f009c08f8a6301b9047e0038059023e056403888f7027b039c2968151026604f20acc02701b9047e270800700b2009c14380310492016408f815901b906060c08b4903522b9a0c0c1ab034a2fea0bec9cb0b2e2d22013c02719f905e6093848a829f3b8c2454139894212745554123879a28644db8a0e81ef13fc24540d580ee053a05dc7670ba61e82013c007004e032c74f868e80eb1c0441640278176001c16c85ed02f204e4300802700ea013c03882b301aa0a044d28ec481ab192c01683bc804f001c09c860102f2009c27080bb02fa0ec40e881230d820b6474f80d503020acc07b4181871a0da42ee8a311456078450a40f7840a074409180f71bba282a07bc079049e0da428f85dd146a279c5118a0301ee1bd41be413982f202ec0038139000e0b64360867d0b6e0a0c3818e5d1d8a03520bcc027000e138405d817d0762074409182d91d3e01640f7818102f2035403882b3110a09e40bf811f05f600b44404179800e0b64270817d03de24640bc837705f107be02c80250062039c156828106a60de417d888083030354442817f06d21774474417f80b2091c08f417d800e0b6417f81398566035208fc3791d7e14b424541138dde0e343cd40278702009a076c3bf14ae0f4454083c51505009e04784e10d82001c16c85ed0226009c09c86ef02fe047c00e803101da0ab41428e650c02115c3f38345072605f411c869a82fb001c2708113004e04e40bf86c1023e03b415682d9003a00c47328457068a023c2f682850c021f9c1c986ef0d36001c16c8113004e04e4270817f023e007401886c101da0ab4142808f0bda18043f383931cca115c377823302fa22543cd417f85b21b041b682ff1c4e09d433e411f8dde1b042f681810c021f9c1c6817f045608e408f417f811e13841c986c102fe05ec44a82330f31060616c83190456160209cc11309c21b0400385ed051207bc30087e70302001c270811303de17b436086010fce0a2409c822b047208dc08f41ef85121b0416c867d1eaa0a0c158818185fa07bc0c042b1855a3aa442142898d820b6400e803101da03bc14082891fb20ac415682fb0edd04e6089800709c2192c36082d90bda0c6430087e715d23f940bf817b112a0ebc14e837908ae08cc4ae402789c21b0400382d90bda03a40d6802706320bf40f7860108521f42089c0bb0d82001c08981d50272107c4d280d500e23b1220fc2d90cfa0c6471382b1109d0c6618c867c8273044c0ea80bb000e0b642f680d5009e0acc32f8281050600c430087e702f62d9c17c411381761b0400382d90bda01d4038811306ba04e47318ec48227138400382d905660bfc038860f011e016407482470226007a17fc6c105fa0bfa089c0071d3e0acc2f682d9050618043f3811300e2042c762401f803e19c474e43bf88760efc52b411381d2016476f811a80eb02ec06a402781d2016416c81390236044c6fb848b004e01d4156828085ff1f44215834485f31384360825f05fa107a12fc7a71d7e2aea09cc0e9011e0d741a987e71dce3c2475f827f0cf902ee36084e101760bfc54b87d1086e0be412f813885f3001c36082ff152e0be416c81f9056211641a243e78e560eca1ecc14100c23a3a1d4c89503c60eca1b4ce730b76202a04ec05303660272196c7e716950c862c28674800f001c67e42078dc614c455d4139840e04e47d5425f8d82138417f836b152e16a43e840078942001c55242278b822c1a0c4c0610051001e67e8007015e097c0038321065a127435d808d031211745a5837f19462c3c60c8cc5098a02d463081870fba16fc1f3418989d2023405a8189044e330a0c4c08d06d202d41d486bb09d20f640c48cc087b30f6440285c1044e30647f98cc487cf1f5c41d80050fc224ea1eccb0f15da0cbc0c4818b0a0e16b458843a98d76318457e8c65065e062440285070b5a319a1b4c4e90c96181c660432d8ad2097c6634321816e32e212fc007015e127458e825f000e129c10784e9011a089c1908e970f6e20ec6d786bb05de1f741cc8d5e844f06241134321816e13a404683210312347a190c20f044e347a12fc49d000e023412f80b50312321a12fc4a7000e13a404680b5190e089e3258e191946189c310418980a229fa003c00719f9004e0c581d909a616f40c487ed0fd6))))) (q (q (q (ReplayFast.packedGroup 6 0x18042f6807f027a074a03fc03100de007c03880070036180c013807f01ba03546f98277157602ec52140dd8a3e023c0c788d311c2238c477831f1d210356084800680ff00c40388007009e006c139808080df13840188071000e013c00d8601004e192c06c808d02b239fc55d80751bba001c2f6806f0e7e087c7ec407580e2013c0408abb04ce04ec47b401f803e00c4003801b004e01d435e84e106a609ec325842708be3d8405a807e80eb1af400f84e1006201c4003801b0c02180c013864b084e255403a82371e56117a03ac04f1249007e35e8007003600c4038801f009e09b403a873f1fb203ac00b803680eb09ec7b0401f8d7a007c0188155000e138400d80750e7e3f64038804f0c02180c0758119105a122a03ac075003e08e40d680d5000e006c301879f1b4603b407a401f800e00c406a865f00ea01c4027801b004e192c0e880d90c1e0564133801f0216020206ac075006201c4003804f003609cc13585630352074203ac6bd003600c401380070c02180c03a865f110a001c08f804f0c960de40ac80d902aa249203ac4e1000e013c300860304d624940aa80d91cfe3eac0468397070901be3d183370f3500c635e8027006201bc11b80dc80df00c427080070036180401385ed01ba035c11c808d00e6360c180806f03a61f9c1c980d50dde01d206ac01b004e035c04684e1000e17b4325806f0c0200c40e987e70726056403980dd1b0608e411580e712ba18043f3896f1086035407b8eec80df009c06b8073011a00c400d800700de041413f406f8c96138401380d7006203740d680f101ce01cc04682350036044c076806e8227001c02c84e10c9618042f6839307820d642b38179023103de1ce87a280df001c00d860300dd039e0188007003618042f6813d03a208dc01880070bda006c300813d03a2074c339827d04d6009c06b8239011a01cc1b58397006e159c392879e81ab007446e4031829e001c00d802701ba035c046807301aa00c4073813904fd039e06a8007004e006c0a780dd01ae00c40c7864b09c203c4039808d01ce0e4c1ac80f71fb1039e0918ce680630234270864b0c0217b43f381ed10360e4c7f2817b112a039c00e803102260a041ce83950f350356325802701ae056400380dd00361804301805902ca03541a98924829f001c2f6801b0c0204f413e826b004e035c0468073006e04e401380d70c96138400d836b000e09ac046827d00e600dc28185ed0c02180c09e83970aba1c9414e815901ba09ec139816501aa11140a7845b074104f6047832c81cf0ea439383af053a0de203fc77b041101d63d18799045a225445b8e7680cf01dc12f401b80ce006c01380070bda138432586bd027a01d43a3873f1cba039c027807100fe0a1c73f8abb0dc600b410f40e780ea1cfc3a384e10c961af400385ed01ba035c11e822f011a01cc54b86e31bba1e8443f869d09fe124203ac4e10d7a07840388e7f00ee2aec098807501cd078627080dd01ae08f41178073152e1e7c3d1869d073e124209ec9550476132c06c40e78f3e1e8c3b48ec280eb04c435e823d047e294c20d87d480cf006c03381d303aa08ac03a80070d7a1d1c39f85ed09c2192c3f386e3075211ba033c6bd03c201d400d8027000e17b4270864b0e8e1cfc0738071056a0abc7138e7f157607bc6fe813d01b2019c3ba878b0f121a8c719824280cf192c270873f000e0ea40388abb055e36d43a385ed00ce098c37185331cee0f4c07a413d856a056437185331b4d039e03a84e10c96078400d8027000e17b406b8adf1c3a01cc75481e301ce2b8c09e838f072a0f4c03740e7811a039c13141e1800e04240f041ef89c2078e32587470e7e1f9c1d489dc83c3009c06b8075011a13841ac864b10fe001c03985ed157613fc6e2417f9bfa00da0acc4e103de233209ccdfd15750426038804f010103d60108d4681e322540f183b080eb1af403a40e781e20daa03ac64b0ce901be09c8d468043127469f401b8d7a001c01084e10c9601bc03881ef0606016401380d902aa039c01080710c96001c6da8abb00ea008403880f51576006c013864b09c201bc0f7830301b208e42278155000e016408c8a430ee21bda07ac027004201c432584e100de07bc18180d902aa001c02c808080df008403880070036192c02c806f0212039e073808080df03d4003802100de02d4013815904f223dc02c828704920c141cc4159803601bc11c8237000e01642708021016a055403880270bda0564157830515761f4452188f713b214cc0bf415980de001c02c802102aa2fb207ac23300df001c02c802100e2006c0e8808f01d2183c123801f01ea07440748db509c2192c2f682bf075201ba07ac01b03a2023c0038059004203a41238071004e036479581f8804313843258027004207bc46680d680df25bc38086748043001c013801b0bda0784037835d06a6041475f80f503a2138400385ed01ae02346c1848b00423bb42998a610cf903d61ae808f12de008455b406f800e009c07a84e10c9601640ac80d504ea09bc733806f1f5109be00d826f02b109d61b78249027a0a1a137c4e1004e035c11b823900e6360c3d0869d1bf108ce115801a84130a7418286a283c3006c115815882ff1e8c3b18dc480df399c1a7814e8037001c00d84e10c9605fc038806f03de) (q (ReplayFast.packedGroup 6 0x592123c2cd1e65090602788f7004d08fe7db87b50e2508462df82108473311c7db8d4284670b9c184841084230844709406d980601b462b402f929600bc677422187760b2c39a8a7114ea3acc2d8420989a606220e4c4991ad9041e0388107021607220e9c5bf193d00be0178d0a81f701c455d8a43029e03ea0c4c039031103ee5918d111fae2f8a035c5bb1b1900be67e8225044201ac6848cfd01f60cbc2878e6f0182022c0578e59039613140178f8f107236dc10481d3170a29ec68641d3865e074c531420994c617bc197890103a6113463b402f94c617bc19786b90b7e2dcc64081d3059600bc65040fb844201ac67e8d09151e13141198f8f107638f43fc8a630bde022c02b832f043e1c1406080af0d7217f42ee8521038a03ec1048ce7059623ec2268d1281f731c407d8c6a846703041b44225893233da001c003001212220fcc49903df16ec6b441a985560a9c54e40fb922e1c64218406b963a03ec1108cfd0d72342426282cd093201ac0d48c6f0b7e1f741f78ca718be20ec6648005007e1f8449d8bd507fa306a0d4ccfd0d720b3403581f91cb20882035ccfd01f6088468481a901b231bc35c87dd10761edc01982cd0fc213142df8c5f000a24ec01f83ef09320144046806b044a1ae43ee883b0f6e00cc3f084c50b7e317c002893b007e12640f78bd8844b2fdc62484b91a8907be62383f31a8506a607d80d9044233f407d8d091f5614a40f7805103520a7c68341ef9bf2184c16680850d7213142dd854107de3f5462f883b107e20e400487b71f0639c440881ef1ffa191c2cc8547044a108c17788a30eb9056615385f31d9903ee6848cfd01f60882092c499168103ee58e86b9098a12640ac812501f6081e6538ca881f7126402885bb198e35a40208a631cde11e42f78bf50a0e03ec1038d42824b13141198f8f1076317c01f86b9059a1edc04b81831c7a014403c8471047e08e40aa8abf0a2e2efc2f781170a6e199c12c827b0e5e299c53989f514d62a1c1c58124847f08cc24c8cf9059a13147c7883b0f6e025c62f803f0472055424c8ffd032a30944558ce4847312645ec423389320b3402886b90b7216ec6b4847f11362fd479987bd0b6a298c23c85ef0a1e199c4be8b4f0e5e0a646b741598d720b340ac81f91cb1056616686b9046608e42ec8158847313147c7883b18be00fc16687b7012e060c41c8db7000202d4038805117ba0554675826504722e1c6f08c2a84730b342628f8f10761edc04b818318be002404285411ffa065439e8c2318620d5c08d8aba84670b3435c85b90b76341c0acc05108f2143c53185fd08fe39bc05a807102b20ba41b0894f041237644cd8a431b320722116c5bf160d08967d5891f152d088612b8cfc83b706cc3f381da843f01c427e84f90c2200da104c6e309c23af43b1835900ce1e7a08dca43120a046a103c455006a1d3c0e18259121d07fe0d58dd1051500d62ec874f006907e6173894e83eb077c42841ef89a22044419859b11ce3b520f6c3770499078e0a08bb281f7069407d41e19be6298a097c12f04e202020e9cb4f00e21c1455d822100e237dc6fe81c984ee33aa0d4c0d900a223220c8c60b024d05e61928853124505d6178892282cb1ab432282f109aa21ac49a86250d1905663a7847f00ba11540b6862b0bb2153c2a688730f462d3c12582591bd60a1a0a9ce990f96035a0a7c1550a49052e7e18816828f17fc33a413d89aa3bd209cc0c316ad048e0d28bda8243048450b8a55078e296a090c12107ba0f2c53e4121945a0f14512411f8932339208cc949006e1094396411387ce0ec4047834281e30edc07840138a86004a084c091024104160c3822481ef152c0a940f589860d92075c383028d039e2af8a7881bb07242c440d7810e165206ac80d1fd502ee04781fe803f17c473e401b8036007a037c1a517b1007e5a18ae503222bda003c007094d006e8148bd8800f006c3a5806f0036001c00f84f11c0e0b8406c401f803e001c00d85ed096e1804439807f846e090200fc01b0e9601fc045808d00de036400d801f0d7a001c25b8e0704e6013c2ec879f0ed2009a03fc0070036192c25f887e80df001c28e801a803f006c00f837f011a022c06b801b003e0dfc01180070bda36040a586010e86081a033c4270411007e03380bb000e36041ba801f05c201fc36d80d480cf001c05d801f05c2006c6c080671c3a01bc2a680d58a723eac06b406f800e0b840374067800e02ec00f801b0c960b846c084e100fe1d4433a80d51d7e019c06b85af0919035636d837106aa14e41a7848a80ff001c170801b0bda01fa00fc0070036192c6c085ed09c219ec3ff808d003d02ee00d80070bda180405d8e07003502ee17082d900ff21cc037c36b01ad006e003801b05be3892013c07100ee356c040401f8116035a00dc01b004e001c04582e1003e3e74270807116960d647ec84ff1575009e00380270c06203a018c36d0e1d009e00d8007003f0b842b5401b8d7a01bc003801b0c0207d4003801b0c06007c018806f004e192c270842712aa01fc28f8601071a02ec0c78237049e01d446c88f111c605d445740bb811e01d203fc06f004e192c270842712aa001c0188071009e1f8c22f406f8d7a00c4003801b0c0201bc03f8ddd047a01dc3d087691ab501fe00f80070036) (ReplayFast.packedGroup 6 0x2812036ccff1a8e002c3538193174e359c115806d1af5064e0038d7c82f306ac48b8c150905059e058824682cb00847fe87b710763f5468a414b818204920a2c4c504cd04d63a58134826f0b243f4413585be0c740b6412181822c7208fcdb91d31045e2368b52822b20043798b2281e33a4c2868114816305943de406d8a82133c03482cd035607fc04b82650f7a1ed42c885b5106212143118916803f12ac3e1400b818233f40a5800b000e407c036801f049501b60368a62803f33f40058007203e052c24c8051023a11ec036801f168101b626f8e7f04e210fc137815519d5007e24c80b50d7635bc6058dd71745002e66d800b19fa052c80f801f16aa072426f8071091614d473f80f7016a07dc3ad830b1fda2e2435d80511b2a0bc46eb896119a600dc47b813507a9007e67e901f0016052c00f812509be03dc73f80b50ba61d6c0fb830b00da02c456b83a514c60cbc38285e11bb2314417483608163137c05a8071091614c435c8e7f06162d5c5a882f104ea298c4b083431cb2060c2fe8ee480db02d456a86b903ee137c0388e7f0c2601445ab82f102ea258443c817f1c7a06bc7188b32803f052c67e800b203e007c2344035816a2e8a00fc22509be39fc3098035003e091a01ac1f717ca3024435401f8f7a21f40fb81751a19002e0a5800b003e10f46988cfd0296007c005803502aa174c22a81bf048601b41254035801634d4005814b19fa007c1998a4d02aa2cac24c8d1b0e6a1a2404b87bd0b6a198c69382371a6d007e005833519f9002e67e814b001600d400f849902aa174c0df8455048610f40368cf8803f05542e981bf08aa090c00f806d0391007e0aa85d3037e115412181d7066602d400f806d80e2137c675848b0b561bda00fc49916821264166801e800b065407080050c5100d667e800b029601b405881c902aa01c402680351b1902c6058815501e201c40268035093a2cf2078c499116a2ce2058c0b102aa01c402680f1006b18ac01a8deb010102c624c80b50162257c5cd40b1859a05542e981bf08aa090c0eb849909923ddc43e8d6903821d3c3cf87570bf6270c6ab406d8296002c67e806d0abe05542e981bf08aa090c05881c880db157c0a581550ba6002c0df8455048633f403680b1024901b62af814b02aa174c00581bf08aa090c03680b180e2137c08b87a10b56122a036c2cd19fa05540a585d3001606fc22a824303ae126419980b5003f311c0ca80e1000a00345d184c91d61002e67e814b003e10f41998155016a1264005806d1a9a35cc62d8b59176e33ac0c982c903ee0a843598d9680db002c67e84990296007c21e8155016a1ae40368b3515ae2d0c16584df1cfe33ac0fb861305422d6c178817880db002c0a5801f00da10f40aa8ceb054202d45d8893503ee363a036c14b003e33f424c800b087a33e2005ccfd003e052c00581550392137c73f8ceb03ee10fc531400b99fa007c0a5806d16660b2c39a8125016a2b540fb800b16ad01b667e814b003e0554010811f19d60a8405a8b99126a07dc6a740218d721cd47fe81ab0ec21ef43dd84a90b6a373c2b88137122d007e67e8021003e33f40a580b116aa1aec164806c81e312746ae40b1829633f435c82cb003e01b62e9815501e61634107807905d229b40a289f4803f33f4010801f19fa052c05a806d032e02c426f80f10d76048424e8d6082430b2c39a849d02422b440058b3e82431d843228d6281e3157c2e98333041a0ba4078812107ca059a090c2cb024102c60a58cfd003e01b424c80b5044235b45a286b90e6a02c413e85430112118413d422189322d142af85d30666139410682e901e204846b6406d8abe0ccc07982210d7601b424e8af514263112110c3330442137c2af85d301e608341748a5901e201b4090c55f0d721cd4090894f14ea0d7420b875484fb2e6c0058d56803f339c00f8cfc82cf1aec50b401f85da059c35d801f0dca29c44a38d6084f723146b742218932311a00fc55f003e08820bfc48b1fda05fa08bc04d02aa096408b86fb124907c64498cf4835f174c1fd81f1026a06ba0fbc5d3046e01dc0aa8d5b01ee07da13ac07100a239fc531830b087e0e9c50e42378ece01c42e98ceb157601dc37b85351ced070602681c0814b0b340528cf484570b342f58d6718962e9c0c980a58ece174c2678265012e075c3da80a510c10836115823710c212ec235414b8182052a0f7c4991ad1052e0178007203e052c086827104dd052e0a5812502962d1a086c1550219052e80f802f03de17643a5820d029612b20f7ccfd005e407c0f7827504f309bc1254275805e407c0038155021a33f42fb81ef893207bc13a826f1ad509d624c800702aa043467d41ef8932131413a826f03de1aec277883b0f6e35a47b98bf484eb12640038155021a33da138cca30bb21d2c72b807f046a37b4675414b82963d046d48dba84df01441978a6300e217fc29084f9043e12cc245426d80820c3a086c32f14c633ac6da80710a2617e46ce848f021a09ae1bb85c484cf132457d42659a02025a0edc08b03b5098e0d085bf098a0fbc3eb846d0cb2000a017c02f19b5083631580350df611543a781c30bb215fc804820c84bf16ec2628fd717d1095663e8aa902822fa2126ca6300a2396412a84b31c8d092e24c8d2684931cd4236416590fa))) (q (q (ReplayFast.packedGroup 6 0x20ec41f87b70ff221f40b98f33012e03b46388bdf095e3e047f08c2a81db3ccc35c825700a203b41f78bfd18d60a4c5e3417384ae040c26f8e7f0c2601c458f8aff164a1914226868d0bde0bbc7d380ad02db141c4608aee820701c426f848b0a6239fc045887b07221c1421f85211d02042c0818f11083905ae02d810b08f1059629c85a702d5056e6fc817f1bb602b20aac5570685053e18687d305ce0aac15d8a4482973d3c7ff8dfc826f05045ee411f9f5a076408f40ab83763a6c05541358aa206dc1ef40e18b820382099cd11000e344a092c2a91971048e0a08bd6824306ec47e41198d5e2b7208bcd0f07d231c2089c22d16a504362018586820f079418b40ff83a6364207dc5c118f903ae6db81df01d600d207bc1d9043503d604286ab098e1cf400487d681d714bc58640c18bfe0302072c3b30e52044a070cfd11d9e3132060ce830aa902d627580a5800e342a04cc50b0b0501fe2ab83e080d719142a184c71fa21cf441d883908ce11943fc81730ade369439987310da900d62a08ed6805719143558760804f0d5c4428a411dce197c099837880431ab471882f110ea084c06f401b89be39fc038862c80171ab41ed4005824233f4010901f0036001404c824a800b002c80f802700360014367827919f9009e00d901f001600143678cfd01fe092a00dc00b00420014367901f19fa1a9c24c8027026a02646b7801b0069009e00580050d9e407c0868cfd00160014367901f023a02d424c86a7174635bc00dcdd7198d001667e800b203e00843538005004e006c0158071157601fc521814f1a62097c699402ba03e00840028027003617da013c62b02da153c287806e803733f400280070016407c01080c10d4e129c0388abb00fe290c0a7801b004e3644262806b01f5009e6838d09059a13142dd8fd51fae20ec3db8bfd1779006e0388abb148601440a58026800b407c01080c1000e006c12680050bed006e22a802a800b02d467e8499000e24ac010800b08aa407c06086a7014a16342e985eb0ece35a4002801b012e1ed46d98bf5188e03dc6fd8c98800b126449580f302aa06fc12181d7000a3a5c3da8db305ce30940ca80e11756279450d8a151422039438d80ea800b12645bc8c1b09920012052c0f51a1207e424c82068133328c0b6407f820e0262013c3ab004d00ae0e1874f0bb215fc052802a80df2d3c3ef402b84660b9c3ce81490825008605a80211a3600ac03f901f0056002c03786cf021b09bc07fca630bf205546758123021901be005901f0056030401086a7000e01bc08b824d0132046407f8b2a823301c455d8a4300ee052c675815b1bee08d40fd8b14822f01dc06080711a361a9c1b1824d020e03fc5968b31165e293412440ff9a3603fc5c98d3b186e08fc69c40ff8de6293404b87b710763f5466f406f800e407c06080211a36014400586a71a5634bc59487350d1206ac0378be7007e163c73a87bd0f7612a42da8dcf0cce30542b8406f8042346c80f802b01822ca40038d2f171e01dc0388363186608fc09b8d2c805700841258d290043407c010807100560464010802b01fe01bc80f80c100161a9c00381251732093404c811715a904960928137820e0932092c0c11732124c08bc165176100ae80f80711946298c015832f022e143c6da8e570bf208d47408d9d1cfe266c36984df04d503fe80f802100e203fc08cc125022f1b3c005411580e2266c369832e81ff01bc80f802100161a9c00384e11cfe1a5434b8ce7018203fc126811501320ba408c8b5516a21cd409b814b031e045a0a5c0711576290c047827714c504de0388abb00a233ac013823d047608d41178df71b3210e41cd86db11590466264805102323644593806b12d104660768d0681ff0304038807706c609340838b1d02ca03fc688410780e205547408abb00ee174c519853510c239dc25d8a63065e041c12140ff9a1e08fc615406f8042351c03f806e81db06ac16480970f7a1eec2da8dcf02f101fe80f80710016328c7378a63065e1454287802b0d9e17646da874b1cae19bc2fc80ff00fe08d40768e8104a607843ce402ba03e0cbc2878515194601c4028800b09c239fc2ec86910c2e1a5478686e3005600b43a0872d0232110c3ce406fa03e0084038806f000e04961378a6302aa04342fc8e810247137c6ce8e7e80df002c3678d47203e030400586a7024635f40378b46813301c455d84e10a6a03dc3ad824080df0b2c0378098824700846818071203e030403b836302fa002c6a386a716360b2c04cc051012e1ef43dd85b51b9e05e467f406d85860a9c1a482b706490086005901f00421b3c03680991746126403640998d4e030409284991ade375c08e8cc680db407c00580210d9e351c03680c10e9617642bf80a517f22e9c5a38cf5059200fc81480990f6a36dc4498d04814b145c4a2406d974e00842c98d791a8e0b240d580970f6a36dc0f88d04804300840a5806c80df03040c0406d8b2600860058007203e04dc0368499004239bc0e48d4309321a9c03785d90932014404b87bd0f6a2e8c2da8a6308f217bc4e886670e5e15fc11c8d6a8043126467284991ada12640108cf880db002c80f806d1cde001c6be8d47000e04dc0918b83012e1ed46d98db70bb2024405282191ace35ec047855103623d4c78983470622) (ReplayFast.packedGroup 6 0x95c53185ff0bf217bc19785071b6a00dc015806b00a213ac06c808b0112087c3718045010603d40c580ec81eb1a9c35d8cbd1a7a2e546bf8efb0c7e2154000873f0fee173400782c104b9020e0a282570b820144277883b107e1fe473888c101da16b469e8cd718ba0a9c041832b1a9503b60c1819d0346332c61f81db17e1011635785c104ae0cbc283806b028a00dc01584ef10761fe44608a6300a213ac06c808901ce17bc6da80ed0cde10740c185ad008a0274616404599be30b40418be110761fcc3e78d4b008a32c2076c30714ee03b40c181a31996346c1788b7e81db15cc51d872f01361732073c06b006e338204cc06b00560602044c39110f601c473f848b087e05d2035c037000602246c68089006e000c64f8037000602246ca8037000600ac12b8103011201ac26384df1cfe3fb43578c5507de0b043e986f317c6384421f843480d701ac044c25700e2137c2458531006e040c01584eb04de287c06c808d085d01ae01b82570206000c591402b806e0224638802b0112095c05b806b028a00dc00184eb013203b4073813281db106412b40e79a1e077c07386af0fb9039e12b8d1d0332067c0c38bdf19d2039c6154099811200dc0018d10805700ac044c06b006e022404c8c7704ae02dc1978507171639e468b40eb9cf20386283832e813302240358037013203843578257065e141c63983f90b5a06540d58c1318d62f1c073c8f51011038604c80ad806e000c63a40998112095c05b806b028a02641978db50a0e02b435781a1090e16b40208b7a815b1abc12b832f0a0e39e46da8487008232c204cc257016e01ac01b80031712095c05b81450d5e3fdc41c80eb1a29022612b80c316ae095c061803715fe01ac12b80c3006e02dc0018089065e141c53185f901322b6408c85ad033a062c0d18ac91596141456740998bca20e40758b528113095c05b8b5d15b603ac41c85e480d7343401b806b18e201ac015825700e2137c24585310a6a39fc05b803700063444258826f143e181c531842f087e3764740837302d6080c5d88c9d185501ae01b825700d6000c6da8d0a80d701ac044825700e2137c24585311cfe00dc0018c9f09620cbc1378a1f0c0e298c2178c13087e0654740810b2012234432088f0811301ac26386af0b82068412b807109be122c29a8e7f016e00dc00184ef07de121c42082c100821fc4531843f1d0204fc114843b1fda37646ed836f068a058430786c916fa1a0460f406b84ae030c01b806b160d02161b7812a80d700dc12b80c302e6137c00186af098e095c277883b0ff22c8c258832f0c0e05b201bc25709d6032c0024003806e195c275817d0006344c0018257018600dc056807109d601ac762813f14c617bc58f8c710d56191468785bf0fba219c41d853b0f6e2e1c736810517be142c615406b80d6000c12b8a630bde32cc657406b800600ae1e48256800700dc0018c770056345c35a8262805704e412b4003815a00dc0a2806b010a0224076808900561aac3228fd11fae20ec3db8c6b18e62f1c0018098811300ac35581a104c6170462a80f51a96150c616850b17c1021612b8037015a030c57f8b0b1fa2022441c406b84ae030c01b806b01c2195c51e808481c31aac13180af05a232c2035c03701c2195c12b80e700d603b62dd8c7281cf030c51f40e1815a00dc0a286ab1fee20e412b80c301132c840758acc80d7042412b4037806e363c0738257020602b427580d9006e3284056806b0582038404440e7806e32840448037138e038635a80afa00a1edc41d85c109de128c252814c8113095c0818b57006f022401b80ad01da337405782c105a201ac65740af81da02b401b808919ba095c08180e11fa220ec3db8f5d012e32bc51b806b05aa339a044c03704ae040c58f4037811200dc0578257020602b432b8085058201ac51e4085810a03847e8883b10721edc71e8097012a198c2b08ca481c31aac263817881131aac01b80af098e095c03884df1cfe02b40d085c118aa121c1f780f500820b042a1806b1b82305c3078bd2806f02bc12b8103015a195c0bb82c100d628fc05680af02ee0b0401b806b84ae01c426f848b0a6a39fc081805109d60acc762806b0bc23fb430e828106de0584087832e80d701c426f848b0a6201447d382910506043c3054037898e1914355825709be39fc309810302e63f4441f887d0d161a3421080371fa220ec3fc80e715de022425a806a806f095c26f8e7f1b8205dc08180af00e2122c298853500a2023c307803701c23e9c21f85e11d020f5c09540e18582195c12b85071f7a04bc07083ff08a603ea0bbc257020605cc084cc09089903ee2068177082502be12b81031bde02b632b825709d602dc0be80ed015a131c0c740ad84ae02dc076819319ba1aac32282571bf2184c05b80af00e203ec7e8883f107221f434682ef0bd202b40eb819702121dac6104197960222e4578419381da063e12b80b71a6d0606275817d805e13ac36741759bee3a02076c0ed09d60c3432b86cf005d03b674280ec829b095c028900503420532076c2570206137c73f86130d7201c407682cd163e2bfc5928ff70c8a20fc43e81750d1a2b3417785e9015a075c45c8aee81db095c08186b9061a13ac0bc80ed01b105e60b98d0707de31ba0b9c227163d03b62c686b91f1e)) (q (ReplayFast.packedGroup 6 0x136c1af8390813b136c2a881b701d22064773834d075a175404e40ab8ca619445d4847c813b154404782f71d15006602d8ea108f6146c289834b1ca60062017c4d700e200ba03fc09d01560b8c06280e509b201fa072c0e90366014c07280f11db21684098407f85c601fa05dc4d9017504ce26c8154826306cc074817b07ce0942096c6cd05d501d623c807508f5040e1da87c31e79036606c8102825719142a440e583660392093c07904a90486118803681570b8c05541198a7a001a05ac0b50fa1045636e800682171afc00341058a2a2eb2072c08f0259036e02e829e81b3017405484790fbe14c4302852081970a9403084d505e20b1444186a709e5030e2ff851b16e102d626d8006800303ec0008b1c815f11041618322808b21c4685403d8192336a007c03d00c20a943d74003801e2e1402280330006072c064804b155e347c69f8c0d05560bc435884411ab1020e10584d9026901160198003101d00ce062806a801707a474c40038006072c107867f00160c3406d8083008a0e8c01940458d620bc460682ab0f9239c4194849b0882350a019cac500ca2ac2005c003041e19fc00580c901060422005c03300060b5c0dd81c70195000e33f820f008a072c20480c5000602d400583a301c9003e5c28001820a003c000806d99de012e24f8aa4801f041403680c50002012c617800309aa00cc05780c305e21ac415382c32002220c3fe800f0fe6370a036c10502150006107867f00ae01b400080db010630bc06c810905e21ac408a88a109360b0c6a14115955a2ac422082c31e35036654f849b198d0006036820f0cfe112c04180d902120004089cac5021f126c6b641099552126c69340d98cfe32e454f8cd30dd60852036c0c500ae042c617810909aa000c0198e6f05e21ac415382c301b2220c0cd800d00d9042e08480c5006600040724109818a02ba065c0d9019607f40424105819201aa00cc4d7091a2cdc00c84788207135c3ef805d015211e42fe84f90a720ddc30e8f9680cb0bc44498ef7099900ae366840680030a9c35882c700560004032402b854e0bc435882c7005503fe2e4829481f731bc07acb1d01db031c03540e78afe3d4c3a8852309fa1202001c0031a8d03960018d7c81b3000c5fc40cb8006309a061c00319d902de0018d04816b000c6b340af800632aa056ca9b093e321a041c4d7011621ec02b80a908f21c147f6850f027614e42e48083089218242f181cb169e3b943b2874103763fe448c886d0e1e1e7204ccb3b093e2a4a022c0710096022c53180450bfa09cc13b8d9d0296266a042c003154500ae0328325001e00ac3fe408389be152c1a140758db20642035c00319f900de0018d788067000c694402f9fda183a002c5510009009e0da802680571fcc0ac40058376161a001d01d000a13ac0528002800b01ac12b802b09d600140178033006e31ba019c02b19b500be12b8225000613ac01780070066341a035c257112e00ba019c051053e0932017c257044a00cc275802b000a000c06c84e11cfe185c0388abb00a2022c43d8391024e087c20b8df7200e01d2016c0051b7900ae00180b504ae02dc5c28257019631bc035802f005600b426486b50d0231545ee850b185100b612b80b7044a01c4035809109d6000c065802f1d8a00ac16a8d0700e22aec09884e11cfe185c737847f065e05845d6802d06a100be0198224805700ac12b806b0196339c01782568057095c0158071000602dc275806b0122032c0198ec51a0e01c455d813109c239fc30b8e6f1946298c23f832f02c2049c5d68df706da393c329876d01ca16cc2bd872c8067095c00184eb000e0932017c1f318dd00ae24c802b19ca01ac12b81f30a3100ae0f7849904ae02dc5d1806b005631bc26482570932000c02886b500661edc41d84ef04d200ba019c4990066350a035c25701862c72001c0031a190116737832f14c633ac2fe804480071264001402f8b7e35aa001c02f19ee095c001805109d601c4737832f14c636d40448f410a1e17e4704874300d6001406c8099008a33ac21f899b04d60452035ca630bf20cbc065804519d60d0419c8678808b01440358045043a04c41b7861d02290116038899b091637642598084805f011467b84eb04ae0014001805100e239bc1978a630a1e020c5a786cf0112036401780998116137c1ac812102fd022604684e302b62322041c24d04ad011667b825709d602dc001805100e239bc1978a63018617bc0658083049a0acc762806b008a269414082c118ea2c1c41482608107095c001832f14c6032c2f7850f0a2a01c40618e6f09d602dc2638051049a0acc76285fd169e01ac02289a505020b0419f833d011202645ba80970f6e20ec35784ef010603fa04cc2610332067c5f54089811211345aa40898226020e3a08bc8808b0b54022406b9fda3c943084045808a12cc26f8df70c220d44095404580e2122c7f68351043900de35c82cd015d00ae06582568007089412b805100d6232401b804518e200dc2758045000604cc03580450056343c1088b86805700ac698804580d6095c02888c9008a00dc63b86af04ae01140568037005613ac06c8a6301ce020c0c1841d0cde19cc1838c690112159453b408985e22daa041c04504ae00dc197806b0a0e16b4639404580d6095c02880991192) (ReplayFast.packedGroup 6 0x31bc021832f0a0e00146838e7900b101fe6988e791a6501de0028091007a027c0698c6f008601ac197850f14c617bc737847f007a136c0028cdb17ba3af416686b70332019c34c8c29095221da01ec06b000a033c01e8c6f1a0e2a9402fc20900b3387c684403d800a01ac0678091013e31bc55280610072006600c80a71a11006602184d303be26547588bdd030e13d4614400581ea00f432b804300d62c746378cad000a341c06480c519b62a9416382a505761adc3618a45013628240ce818b17ba30a400c82a2800b32b4045804309b6031455280c919b603c415282bb0d6e17cc7378aa518de010c0af8bdd03fa050461489ef13d6019c02c8004807b03d402f806b163a387c01e80c518de2a9468481f507b2339c0e28bdc80bf01ac260806b163a341c04580f1008501663288e948097012416d856a8093192c2aa404399de007e02180a50026007c2e881150261007e02180a50026033403f8059003e127c5618a990b462b0200fc49f010a007c02180a5002604c40d680d100b20334554804b03522a7c74b85f5058a1ef423a87f7022a08f402440598086029400980cd018e0262025c08f169615642ad80e90216192c02c85ed1fb21f9c33a87031b7d004e02180a51c3e012c05680430026012c03f804d0216127c00f84e115860584560404d993e2b146c882091b19012e00980910086029400f8085013e01341f68feb0c2e012c186805f00fe046c03b820504b640bc0e888cf0a5a2f3c5a540778216192c521807700e2023c5a585590fce14e46cc874706e2020433a8277057101fe021819080bf007c02180a507da14a400984e1010a327c6c8873b00be315c04e8d8c8097007c02180a507da14a400984e10096033c63e8d330e76017c61a85c31a61012e05280cf1a69004e021801300fe012a098c0431a1501fe05280c502a22d52009c043014a021404f815b026202640b1807f05c6052c056849f15862a6455680131581058e24f8ac48263029400f84e1010a03145aa8b0716a604542dc814b16a2058c599811b8262046a0adc043014a007c042809f02b605ac5958d3518fa2aa4699808b00fe0b8c0a581df00c20fa42698b4b186a339c09087c30f8e14fc0c581e70b7a1fe43f78ff10add05ae021815b014a032404c415b82d60292021c06b00860334025404380d6387c0ad804303123f143da806b003e13840428c6f1a1205f404e83311a0d062666d806b019e012a0becc6f18521cec684415b82b6012a0b5c0cf02d5007e6778cf70312007c0bbc0cd00d5037675a8c28803f01ac70f801f191a1254643401f8326063c04f817d04b605dc78987c30f6e037481787cd003d037604f825b1e261f0c3db808501ba35846af8c41030e0a5c18a40dd9f5a1f347d18c57205a0b0408580dd187505f60c9818f00d6136c042809d02fa35546b68d6b1ad2042c0b0417d892a007e6b08d5f1aba05f400f419398de027c0c9825b031e06540bbc1771aa9065678987c30f6e33bc7d68c28832731bc042806b013a063c0c982cd032e06540ef8d08832f01ac26d8d551ad635a43618160832b099478981a10f8627dc6ae4193810a01ac04e818f09b6341c0c98d551ad6349c36281608327133c0348cef1a12010c01440838cb6342a029c053018a020a0c8c14b1a15063e67b8cef163a01ac0628189892e2a920c0c0c916390586230816082fb042c6b0401f8b7a068403484cf08c6021c0ef85411d72007c1324161990a20446db86fd0c860582097c4db025d05ee6b583d91ad100c62a085bd006105e62dc811482ef35ac39d8c46810b33bc24f808482eb027c0694085954a02145ee416189a6077c2de8541151a3c9a042c161010a05ce0668c6e810b021467b815b02c2387c034816d932a34220b0c085094d056e0b6806a810b2a946778085019a1384042815b1c3e31bc684816117b9056e4ab8d06810b05cc0ad8085005b0244016417380d62a940b6c0c5163905ae0628b2a82c30cc445e415b936201aa097c6c70bb613ca082c08f1ea6019c328810480af2ea475040078c96136c0458e1900ae042c43d847914fe1554003812e818736d4197826f0a26387c0a640b59f6e361a053c4490d8a034a033c08f0aa20d0a018c0a70f69001e00384db0c96022c1a1810b1cde1b5c0188a270ec62ea41c840318c96001c26d810b1cde030c045834301923a8403b85130aba1d8c39f80b5060a00c4033879a82b3192c00384db02162bac3b68a1e82ab001c26d810b0c96167c2d283431c6e02d209cc10b0c9615ac20586748263001c085864b07da3fac30b874d085a19d420282df177219c461e860c82370134003810b0c960fb47f58a43023604c46fa861706b60d5c3a68a8b0ce904be27d813880a3192c00384db01160d0c085857901363d82011c00709b6042c325826f026a033c0288a631b6a0cbc36f8aeb08a2045427d87850ef20d0c7b082e50772008c097840e82a3196c003414d865e033c2e383ec8297255c003414788921b2c069414589a62ad40c48d748183016c26b8ea108f6144c060413f9aee39e46ba413b8aa2023c1a18501037104e67de81470a41029e269810b1b6e2044053859d05de1d5c05a413594c60cbc2ff852081cb192c00384db0c0d020e04181b301ca29a2098c04d02a223e4749882c81ff1ec418980fe81e3)))) (q (q (ReplayFast.packedGroup 6 0x39bc02640178122027c069864b0082010c26d801d011e0d0c29f8091002e042c74f804b007a339c02486750e5e008c3da87bb1b6e373c08b81ab02f215ba011c2cf0d521c8464d401d813e010c04880170c96096c10280771d3e00f415485cb205e024467381d1059e27f419c89fe802f027c01840138026008c01a806102d9004e00b801d0122027c069801300d6135c0964035802e2a92018c08501a5005e009806b01e60fb400b803100860354197826f022a13e42e4814c8063005c03580cf1a1a32b47538cda802f013c009806b07da03cc00b804312ae01d200bcd0d002601ac079801d006a024401181990062033c7f584d7013e19fc183804f00e200fc1f5817f002e336c17888d5039e073416f84bd0cbe376201fc64d0bce36745b28080806b01ac0678cdb02ce342a018c0231cda1ed46db806b019e00ae66d8a7b1a1100a601489fb0c7227c2014c6350c8227aa009c01300470074637401380d6008c014801300d200d2014c061002705b4009802300d6136401540139a0e00a4018801319ee126c2c6803f1e921ed46db8a8505ea0bcc41884d500d23c4c0ee87bb1b9e066402c8143042e204c4268615090a14ac09484f70ad9016602c8507065e2a9202cc58d007e3d243da883109aa01a404384631b6e2a140ee87bb0fde1ee476387bf00d613640cc810101fa038c02c809d106e1c5437886490d0e0804423848480b336dc54282f505e620c426a806908c607742c684a90c2a1214294852b014621342dc881306f608a201ac0cf156100a6018803f005201647a487b51ad620446db84d5006901666b48029806201a401489951b1500a601f806909aa00a46844031804600fc02c806f00ce133c03480311b1e00a46c9403180d60074067807f093600c2033c06f00b2004c011806b003a019c067807f02f600c2037c059004601bc6b780051ada35a41c080f7188d01be035803f1d6a01bc00280cf0936026a037c06b093601e202cc01300460664035801d012201640378099014a126c56340a5813e029a04dcac507022a6204cc0f302be152c5588d6f028200146b68a2f104e0e040e688ae80df01640118199003a02140378d77156a134c0ef816e80df00740428069132a364a02cc0590045004e0098cee80cf35dc09f80e10289008e03780051a16019c00e80f3012202640e78043004605d204cc09f00d6010c26d8091003a192c079808f0686156409a80d280cf01ac03784db0132192c0338cf7007e037204cc06f01270014685406f9a1a01bc66d4013802633dc24b806b1362336a03cc0cf158d004e037801d08e2004c686406f9cda1ed46db889319ed00d62de854103be00d42a28f26808f02dc020c0050149007600e806a804b2f4466d401d803a341c04c8f730f6a36dc0688ec1004a010469b402581323dcc3da8db70049010603080e8804b3034686401d8132175c04980f1004a010400e81d701fe1f0c3db806f008e315a037c09901e2024c0128041003a075c07f87c30f6e175c03781bd00f2047467381a501362d8203cc5d700de06f407980e680df175c2bf8f530e021544047809901260094020807901e601bc29186df0dc20c9c65f406f81e2009404980411b2a00740f581b10bae15fc047809902ca0a6c03784d7021d01be1ac80d100de34d40658cd28083175c26d8043022a041462b401d804a03c404985d701320184020801d18ae011c3da8db71b8e303a023d02916c20b0402387cd187631040e187530219011e02388691882047460e401d8bae03cc2bf81b11ea622a47be87010ee61c8c00e80ef1486148c23d80b51dfe364205ac7231402069405a81bd1a1502d677f8d4c808331646ca8d93037a06c44548f7d1a9e1dcc5218040804b03c42eb809901e6001405a857f1ea61c0406880f50f6a36dc07f81d71efa03bc2918f7d003a11ec2f780ef004a175c2bf88a90e4600147a98701011e01e43718f2d021221ac68640ff957a0c5c26a8d9281eb055c66d40b5800a03c4049809900c200fc05a8bd1181d03c6049809900c200fc07980d101e230d407a8c57000a2f4462c40f581a230d42eb811501ea228462c40f189b2175c2a5808f0afe06c47a98f7b1c5e03fc7f287010a1e38fc00e8025070e3cb423d4093807e0634078809281eb1e3c14740f181321ed46db80f101ea041e0028d0c81eb02643da8db701e2175c68581151a1903c60308dc7051903a66e38cda816b364c3688c58815b0aac092409d834e0fda04cc1771549022e6a8889280830694500403d807a333a018c005009a2a7c5618a9b158201040ef80311e910216042807f000a029406784db0116192c413806719ce40b404c809b16c21ed46db81071a11026e1678cac81332a7c5618a991542010405a408b800a010c6c88ac519a6327c03080391d721f143d982a900fa39bc0884085800a0604052407f800a010c74f8d0a807b33446318209153d006603f8c7c800b01ac76080050032024404f8c6f01a6001401e8cad0032336c74b87b51b6e010c03580910cae1f4c06a8cf700d2057475c8c291a12023c7218132803301ac00c805f81a231ba00cc00500b22a9400c8d0700be01aa00cc03d000a024404f805900d632b455280d10082018400c8c6e80b3033c035403d807a3b04035403d807a01640028077812205d202cc07700d6) (q (ReplayFast.packedGroup 6 0x200dc0bd000100660468000802f023426e8342802b00040598b1c8027000403580bf19b5004603580bf0001003e155855280171374000400980e6017404487de800f139c21740058f4a2072001c03b002500065c28011002a000c01b802b002a00440018019000200146c780071a92006c5608061181a21c43e28ccf0f66071416e87c117fe060c629803b028207640fe818500fa002c6ae84730636005a003c0030032000400280111b1e0bc435684d5006e005406f87fb1b6e2ae40074003800e000c00a4007820e000600f8007003a093c004809f0002343200fc191000f001c00a80210022003e0628ac0800f342c00a8021013e003c0038042801f008c00e8011004a007c5ff8141005a003c698401f8046009c1f487c91ce200946858015003a004400482e302423524178801e805b00540648020804f00440138d8a80570324698402781060082012c0111b1d008e0118015018e0082011c0111935008600e8011006e010405b809f049e0024000401d80d6007400a8d0b0042004468340219d36031417080c700aa03240e58f4f1ffe01440018ca1158e353c6028c59044634da001c009013e000c07d401d99a600840a5801c80430044667401d8022002404f8ccf00023352009c14101f900460088d0d002a01ac049855f0086027c00340118022336c03580c9002900460098011003a0114656401f854a02ba00ec015003a01aa009c06b002a004c00ec0c51549004e00982f100320054606800f054a1f240a08e71015e2f741718ce6802732b4008c01b00da004c00a806b0032007408e80110cfe001401a8c5703fa031456240118abe01ac00a80190026007408e80c901b20314089801f0022311c0328c34803f006400a8c05158e07f462c401d823a005403581c501920072009c021002600543e08cef003e001408c8d0a803f01ac00a80c90abe007c06c8db519ee126c552402180d600543e080c903663a6c00ecd0b000a007a009c06b002a0064107809f08e20074009401f8032342c6868ce70042336a009c4710abe147c00f801500d6032400c820f013e0314686830717ba336c552815f05e2004a00ec7c1019202ec029401b8066005200ccc6f01da005200bcefd181900560048b1c8023005c00884d5002a005e2a1864509aa040c06b800d0fca2b4a00ac0150ef9004e0a0850913f10026035801317ba0094614801b003a002400b80d1004600e403084d90032135463781a11d62075c2e787ac804b006c00e80d102d2008c01c80190056381200dc01b1a0d007601180390036006400480170026341c5ee8cdb181a1f0c3db8f4b1c0a31bc1998c28803700245528009002e136400d8013007200743e187b7004a2f7466d8e170276339c7008c28804b006c00480170122027c0688146803b002400b84d9003600640098c0d17ba336c09d80d1004d006e004801d158a006c24f8d608037007400d801308290076035801d0032191400d8009002e009455f85170bde25443d888ed0e5e060c67382d301410096004806c803701ac00d80d10036002400b8013005e009454a8ac5155200b419982cd0a4e025a012c02f0012006c00c8017002600e40128c031a6a0ccc6068e2b18ad009601c8061004a0062017c01900122b046c686371a6100b600c800901622aa200dc0090122027c00d80d280571ed46db8027985204f4637402380122a9200dc009002e136409640198012005c0238e1f1a19002603580cf00d6336c0048471003e343400e800902e6047c00c8cad058a3a5c0b887b51b6e30a467b801b005500660048173023e0074238801f003200bc61440198012047c6148cf7011605c40d082c1051e341c2a880268013006402380cd0026002400c802d0122298c1978705004617e40188c0518022f34085864b022a03941de815508922f0c0e78c9c8063298c1978e6f0a26343401880c302b100c626d810b0c96298c2fc8db5029a3bfc3b18a26805b010c6b14023820e365470f8d908033336c00c8cef1b6a3a9c656401999de298c2f7886b1a150026009858d005a002468f8be9065e39bc28380cd00310026016858d001233bc01180cd006100d66028005180500c6531832f0e0a004c5e68ca10a26001426d8ebd193e042c6da8a1f029a1d8c575402399de298c2f7800910d6008c64f8db51d4e318a011c0cd00590026016858d0026027c10780090062001402184db0046298c1978db50216192c08a85f90a0e39e40728205006a2ffc5e1835f0afa327201ac32f14c6144c5d4814d0ec62c0a018c0131ac630141978e6f0a0e39e46c740238026358407580308013008c80a8a7b0f9221f473887c31c7a1edc17881df09a6004c80280310d5a21ac7e28eab01be17ec09580090dda1d642ef83cf02a500c66018d611cde3632011c01314f61f0c3db8031200a00d41538023007900d63588034807b2f5c6608e6f199d00d617881df09a63cc4018c2c5195a008e6da8cee802f2a940118031002e342c74487b51b6e01846848eb900722f44035805f19b5008e684849f003a0fc424f8cef002e00c400e803900c2008c01a8d0b17a20b4c673850b19b500d64c78d0a806300c424f8cee8063342400e8e6f004601ac06082a2804700e468383e3185100760098bdc802f2a946868017012604bc02040178086001400980171806) (ReplayFast.packedGroup 4 0x3c2f781990282078c03e800d00c6000c283847900ba005c6634011804a09b2004c011003d00060048000800f006400380008063036c000402f80322262016c019070900ae6fc800080533eac000402780320d9a012c7bd07121ee2011c3c31766333a00dc01b18dd005e0008fab0072003c2f786b7012a1ef46ea85b505de100454b86430b4e005a007c001017a31bc00a800f08f6016c5ee400f8046298c552802501e605040008011017a298c0af800f0fbe11dc15d86d913d600a43118a2113da02a430d402380462afc5ee40238022298c0128aa5033205040118001003202f45318abf02be003c26e89eb13c611dc2bb80290c460d0c6f48e4113d900960088a63154a1f7c05640218a0e0012007c4c1000202cc19d8001017a0084007857d08ed003e0088a63001e008e3ef82ba801f00840ea81390d86298c01182590f1200941fa828300221f4c0af8aa5004e27cc00789e8804f0044552812701f21adc0a74025802207543ca82590f1210343ef82e680471b0c523402188ee008c010805b01550086011864b0d8600442ed8a6302be175455287df05ce1f4c15d8021105e291c3ca81490f12104a011c001002217543618a63002e13ec3ef847b00b6148437d82bb148d0086503807b13c9001601c8004803f180c15d401d8172))) (q (q (ReplayFast.packedGroup 3 0x3a84289802f0a7207b40164005801a001400786030036007455285ef0045001600c801d154a006c0d0800f001a00243018091041e002c002812302be278c0e786c713de01243588cd4800b003c30185f9003600745528ea100ae141c003800519a1006600e8aa50036005c014802b001a003c2f7800b058a078c6d6824517ba016c750802d0a2600ba00bc01d154a126c6b4801700b6003400d801d154a196c23c80211ad5005e006801d154a126c5fa801b003a2a9400786030bde078c663400d9a16007455282cd0936005c67b40038006007455282cd0936005c5fa4003803a2a940ab87b91d8e1ecc166801b0072) (ReplayFast.packedGroup 2 0x17bc60181e319a600c40008112801b17e40134009803600740038005154a024400785ef0012180c0068575026e083c8158cad00720b14008400d8036083c2ea8f3b0e96162a004c0070006006c00e800f0bde002402e847880132a9466981e31805001e7378005801e002c0068603002e00ac014800500b6)) (q (ReplayFast.packedGroup 1 0x127c001400180d600046774003954a00740354001802a007455280010556004a000c013000a003c005800700060024382850f001a006c00e8aa5001e) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23947 : (runProg 6 (evenMask 217) (s23947,get4 s23947 0) p23947).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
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
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h72 h85 h102 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have u52 := (R (R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108) u116 116)
  have good : Claims4 f s23947 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3551,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z768,Z5065,Z768,Z768⟩,⟨Z1540,(R (R Z7273 u44 44) u108 108),Z1540,Z1540⟩,Z2585⟩,⟨⟨(R Z191 u100 100),Z3835,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z930,Z5606,Z930,Z930⟩,⟨(R u36 Z1773 36),(R (R Z7437 u44 44) u108 108),(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2810⟩,⟨⟨Z485,Z4206,Z485,Z485⟩,⟨Z1193,Z6934,Z1193,Z1193⟩,⟨(R u121 Z2106 121),(R (R Z7607 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2978 121)⟩,⟨⟨Z670,Z4504,Z670,Z670⟩,⟨(R u27 Z1399 27),(R (R Z7097 u21 21) u85 85),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2374,Z7803,Z2374,Z2374⟩,(R u128 Z3298 128)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3614,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z796,Z5116,Z796,Z796⟩,⟨(R u27 Z1571 27),(R (R Z7320 u21 21) u85 85),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R Z2646 u123 123)⟩,⟨⟨(R Z321 u8 8),Z3880,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z989,(R (R Z6807 u21 21) u85 85),Z989,Z989⟩,⟨(R u52 (R u36 Z1837 36) 52),(R (R Z7472 u44 44) u108 108),(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,Z2855⟩,⟨⟨(R u27 Z518 27),Z4264,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1219,(R (R Z6966 u21 21) u85 85),Z1219,Z1219⟩,⟨(R Z2166 u108 108),Z7646,(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z686,Z4608,Z686,Z686⟩,⟨Z1446,Z7132,Z1446,Z1446⟩,Z2415,(R u128 Z3315 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3696,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u72 Z823 72),Z5211,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1620,(R (R Z7355 u44 44) u108 108),Z1620,Z1620⟩,(R u52 (R u36 Z2667 36) 52)⟩,⟨⟨(R u72 Z390 72),Z4094,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1095,(R (R Z6863 u44 44) u108 108),Z1095,Z1095⟩,⟨Z1958,(R (R Z7524 u44 44) u108 108),Z1958,Z1958⟩,Z2889⟩,⟨⟨Z576,Z4322,Z576,Z576⟩,⟨(R u72 Z1246 72),(R (R Z7002 u44 44) u108 108),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u37 Z2278 37),Z7691,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u128 Z3187 128)⟩,⟨⟨Z710,Z4676,Z710,Z710⟩,⟨Z1503,Z7180,Z1503,Z1503⟩,Z2450,Z3382⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z909,Z5462,Z909,Z909⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7401,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R Z2776 u38 38)⟩,⟨⟨(R u1 Z411 1),Z4146,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1140,Z6902,Z1140,Z1140⟩,⟨(R u101 Z1996 101),(R (R Z7575 u21 21) u85 85),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z614 u108 108),Z4406,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1356 u89 89),Z7045,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2339,(R (R Z7751 u44 44) u108 108),Z2339,Z2339⟩,(R Z3237 u59 59)⟩,⟨⟨Z735,Z4724,Z735,Z735⟩,⟨Z1519,(R (R Z7222 u21 21) u85 85),Z1519,Z1519⟩,(R u121 Z2516 121),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3569,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z774,Z5084,Z774,Z774⟩,⟨Z1545,Z7293,Z1545,Z1545⟩,(R Z2589 u116 116)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3859,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z934,Z5853,Z934,Z934⟩,⟨(R Z1812 u100 100),Z7447,(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2821⟩,⟨⟨Z497,Z4224,Z497,Z497⟩,⟨(R Z1198 u85 85),Z6940,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2135,(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),Z2135,Z2135⟩,(R u121 Z2982 121)⟩,⟨⟨Z674,Z4530,Z674,Z674⟩,⟨(R u27 Z1403 27),(R (R Z7104 u21 21) u85 85),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2380 u102 102),Z7815,(R Z2380 u102 102),(R Z2380 u102 102)⟩,(R u128 Z3302 128)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3619,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z803 u8 8),Z5127,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1585 91),(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u52 (R u36 Z2655 36) 52)⟩,⟨⟨(R u72 Z334 72),Z3885,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u52 Z1005 52),(R (R Z6822 u44 44) u108 108),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u37 Z1885 37),(R (R Z7492 u21 21) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u52 Z2860 52)⟩,⟨⟨(R u27 Z531 27),Z4284,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1226 u8 8),Z6974,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2170,(R (R Z7660 u44 44) u108 108),Z2170,Z2170⟩,(R u121 Z3149 121)⟩,⟨⟨Z690,Z4620,Z690,Z690⟩,⟨(R Z1470 u25 25),Z7146,(R Z1470 u25 25),(R Z1470 u25 25)⟩,Z2424,Z3337⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z859 65),Z5405,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1630 u64 64),Z7364,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u37 Z2712 37)⟩,⟨⟨(R u72 Z395 72),Z4106,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1109,Z6884,Z1109,Z1109⟩,⟨(R u37 Z1962 37),Z7533,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u128 Z2900 128)⟩,⟨⟨(R Z589 u44 44),Z4338,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1324,Z7010,Z1324,Z1324⟩,⟨(R u37 Z2294 37),(R (R Z7712 u44 44) u108 108),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u128 Z3196 128)⟩,⟨⟨Z716,Z4684,Z716,Z716⟩,⟨Z1507,Z7191,Z1507,Z1507⟩,Z2463,Z3388⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3764,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z914,Z5479,Z914,Z914⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7411 u21 21) u85 85),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2780⟩,⟨⟨(R u65 Z437 65),Z4162,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1145 u85 85),Z6911,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z2000 101),(R (R Z7582 u21 21) u85 85),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 Z2949 57)⟩,⟨⟨Z618,Z4428,Z618,Z618⟩,⟨(R u27 Z1365 27),Z7068,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2348,(R (R Z7776 u44 44) u108 108),Z2348,Z2348⟩,(R u128 Z3246 128)⟩,⟨⟨Z750,Z4937,Z750,Z750⟩,⟨Z1527,(R (R Z7231 u44 44) u108 108),Z1527,Z1527⟩,(R u121 Z2529 121),Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3578,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z780,Z5091,Z780,Z780⟩,⟨Z1550,Z7299,Z1550,Z1550⟩,(R Z2593 u116 116)⟩,⟨⟨Z247,Z3864,Z247,Z247⟩,⟨(R u27 Z941 27),Z6723,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1817,(R (R Z7461 u44 44) u108 108),Z1817,Z1817⟩,Z2833⟩,⟨⟨Z504,Z4232,Z504,Z504⟩,⟨Z1203,Z6954,Z1203,Z1203⟩,⟨Z2150,(R (R Z7620 u21 21) u85 85),Z2150,Z2150⟩,Z3105⟩,⟨⟨Z678,Z4540,Z678,Z678⟩,⟨(R u91 Z1423 91),(R (R Z7111 u44 44) u108 108),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2389,(R (R Z7824 u44 44) u108 108),Z2389,Z2389⟩,(R u128 Z3307 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u72 Z811 72),Z5141,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u91 Z1592 91),(R (R Z7330 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u52 (R u36 Z2659 36) 52)⟩,⟨⟨(R u72 Z381 72),Z4052,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1026,(R (R Z6849 u44 44) u108 108),Z1026,Z1026⟩,⟨(R u101 Z1896 101),(R (R Z7496 u21 21) u85 85),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u52 Z2866 52)⟩,⟨⟨(R u91 Z548 91),Z4300,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1232,Z6979,Z1232,Z1232⟩,⟨Z2207,(R (R Z7667 u44 44) u108 108),Z2207,Z2207⟩,Z3166⟩,⟨⟨Z701,Z4650,Z701,Z701⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z7152 u44 44) u108 108),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,Z2431,Z3352⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3743,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z894,Z5431,Z894,Z894⟩,⟨Z1646,Z7375,Z1646,Z1646⟩,(R u101 Z2738 101)⟩,⟨⟨(R u72 Z399 72),Z4126,(R u72 Z399 72),(R u72 Z399 72)⟩,⟨Z1114,Z6891,Z1114,Z1114⟩,⟨(R u37 Z1972 37),(R (R Z7547 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2915 57)⟩,⟨⟨Z593,Z4358,Z593,Z593⟩,⟨Z1344,(R (R Z7016 u44 44) u108 108),Z1344,Z1344⟩,⟨(R u101 Z2311 101),Z7718,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3201⟩,⟨⟨Z721,Z4692,Z721,Z721⟩,⟨Z1511,Z7199,Z1511,Z1511⟩,Z2470,Z3415⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3814,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z921,Z5495,Z921,Z921⟩,⟨Z1712,(R (R Z7417 u21 21) u85 85),Z1712,Z1712⟩,Z2794⟩,⟨⟨(R Z455 u89 89),Z4178,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1158,Z6920,Z1158,Z1158⟩,⟨(R u72 Z2057 72),(R (R Z7591 u21 21) u85 85),(R u72 Z2057 72),(R u72 Z2057 72)⟩,(R u57 Z2953 57)⟩,⟨⟨Z642,Z4452,Z642,Z642⟩,⟨(R u91 Z1381 91),Z7074,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2354 u38 38),Z7782,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3257⟩,⟨⟨Z754,Z4949,Z754,Z754⟩,⟨Z1532,Z7246,Z1532,Z1532⟩,(R u52 Z2553 52),Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z787,Z5100,Z787,Z787⟩,⟨(R u27 Z1559 27),Z7310,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2639⟩,⟨⟨(R Z272 u38 38),Z3874,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u91 Z971 91),(R (R Z6772 u44 44) u108 108),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u52 (R u36 Z1824 36) 52),Z7466,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,Z2840⟩,⟨⟨Z509,Z4250,Z509,Z509⟩,⟨Z1210,(R (R Z6962 u21 21) u85 85),Z1210,Z1210⟩,⟨Z2162,(R (R Z7630 u21 21) u85 85),Z2162,Z2162⟩,(R u57 Z3117 57)⟩,⟨⟨Z682,Z4596,Z682,Z682⟩,⟨(R u91 Z1427 91),(R (R Z7121 u44 44) u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2403,(R u128 Z3311 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3689,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u72 Z818 72),Z5171,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1603,Z7343,Z1603,Z1603⟩,(R u52 (R u36 Z2663 36) 52)⟩,⟨⟨(R u72 Z386 72),Z4066,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1037 u116 116),Z6857,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1901 101),(R (R Z7505 u44 44) u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2875⟩,⟨⟨(R u91 Z557 91),Z4312,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u72 Z1239 72),Z6992,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R (R Z2219 u108 108) u123 123),Z7673,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R Z3181 u64 64)⟩,⟨⟨Z705,Z4664,Z705,Z705⟩,⟨(R (R Z1499 u85 85) u89 89),Z7165,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,Z2435,Z3375⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3750,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z904,Z5443,Z904,Z904⟩,⟨(R u128 Z1650 128),(R (R Z7381 u44 44) u108 108),(R u128 Z1650 128),(R u128 Z1650 128)⟩,Z2762⟩,⟨⟨(R u72 Z403 72),Z4138,(R u72 Z403 72),(R u72 Z403 72)⟩,⟨Z1134,Z6896,Z1134,Z1134⟩,⟨(R u101 Z1986 101),(R (R Z7567 u21 21) u85 85),(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u121 Z2932 121)⟩,⟨⟨Z605,Z4372,Z605,Z605⟩,⟨Z1351,Z7024,Z1351,Z1351⟩,⟨(R u101 Z2320 101),(R (R Z7741 u44 44) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3225⟩,⟨⟨Z726,Z4710,Z726,Z726⟩,⟨Z1515,(R (R Z7218 u21 21) u85 85),Z1515,Z1515⟩,(R u128 Z2477 128),Z3434⟩⟩,⟨⟨⟨Z141,Z3820,Z141,Z141⟩,⟨Z926,Z5582,Z926,Z926⟩,⟨(R (R Z1760 u100 100) u102 102),Z7424,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R Z2803 u102 102)⟩,⟨⟨Z478,Z4190,Z478,Z478⟩,⟨Z1180,Z6924,Z1180,Z1180⟩,⟨(R u121 Z2093 121),(R (R Z7599 u21 21) u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2974 121)⟩,⟨⟨Z665,Z4480,Z665,Z665⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z7086,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2365,(R (R Z7797 u44 44) u108 108),Z2365,Z2365⟩,(R u128 Z3293 128)⟩,⟨⟨Z761,Z4970,Z761,Z761⟩,⟨Z1536,(R (R Z7265 u44 44) u108 108),Z1536,Z1536⟩,Z2573,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3563,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z771,Z5066,Z771,Z771⟩,⟨Z1541,(R (R Z7275 u44 44) u108 108),Z1541,Z1541⟩,Z2586⟩,⟨⟨Z194,Z3841,Z194,Z194⟩,⟨Z931,Z5661,Z931,Z931⟩,⟨(R u36 Z1775 36),Z7438,(R u36 Z1775 36),(R u36 Z1775 36)⟩,Z2811⟩,⟨⟨Z489,Z4208,Z489,Z489⟩,⟨Z1194,Z6935,Z1194,Z1194⟩,⟨(R u121 Z2109 121),(R (R Z7609 u21 21) u85 85),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2979 121)⟩,⟨⟨Z671,Z4508,Z671,Z671⟩,⟨(R u27 Z1400 27),(R (R Z7099 u21 21) u85 85),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2376 u102 102),Z7806,(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R u128 Z3299 128)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3615,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z798 u8 8),Z5120,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1572 27),(R (R Z7321 u21 21) u85 85),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u52 (R u36 Z2650 36) 52)⟩,⟨⟨(R Z322 u8 8),Z3881,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z995,(R (R Z6810 u21 21) u85 85),Z995,Z995⟩,⟨(R u37 Z1879 37),(R (R Z7489 u21 21) u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2856⟩,⟨⟨(R u27 Z520 27),Z4266,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R Z1222 u8 8),(R (R Z6968 u21 21) u85 85),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2167 u108 108),Z7647,(R Z2167 u108 108),(R Z2167 u108 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z687,Z4612,Z687,Z687⟩,⟨Z1447,(R (R Z7138 u44 44) u108 108),Z1447,Z1447⟩,Z2417,(R u128 Z3316 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z826,Z5264,Z826,Z826⟩,⟨Z1627,Z7357,Z1627,Z1627⟩,Z2700⟩,⟨⟨(R u72 Z391 72),Z4096,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1106,(R (R Z6864 u44 44) u108 108),Z1106,Z1106⟩,⟨(R u37 Z1959 37),Z7525,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u128 Z2893 128)⟩,⟨⟨Z577,Z4324,Z577,Z577⟩,⟨(R u72 Z1247 72),Z7003,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u37 Z2285 37),(R (R Z7698 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3192⟩,⟨⟨Z713,Z4678,Z713,Z713⟩,⟨Z1504,(R (R Z7181 u44 44) u108 108),Z1504,Z1504⟩,(R (R Z2458 u44 44) u64 64),Z3384⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3757,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z910,Z5463,Z910,Z910⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7404 u44 44) u108 108),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R Z2777 u38 38)⟩,⟨⟨(R u1 Z415 1),Z4154,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1141,Z6906,Z1141,Z1141⟩,⟨(R u101 Z1997 101),(R (R Z7578 u21 21) u85 85),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R Z615 u108 108),Z4412,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1357 u89 89),Z7058,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2341,(R (R Z7752 u44 44) u108 108),Z2341,Z2341⟩,(R u128 Z3239 128)⟩,⟨⟨Z738,Z4905,Z738,Z738⟩,⟨Z1520,(R (R Z7224 u21 21) u85 85),Z1520,Z1520⟩,(R u121 Z2519 121),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3570,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z775,Z5085,Z775,Z775⟩,⟨Z1546,(R (R Z7294 u21 21) u85 85),Z1546,Z1546⟩,(R Z2590 u116 116)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3860,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z935,Z5854,Z935,Z935⟩,⟨(R Z1813 u100 100),Z7448,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2827⟩,⟨⟨Z498,Z4226,Z498,Z498⟩,⟨Z1199,Z6941,Z1199,Z1199⟩,⟨(R Z2140 u44 44),(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z2998⟩,⟨⟨Z675,Z4532,Z675,Z675⟩,⟨(R u27 Z1404 27),(R (R Z7105 u21 21) u85 85),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2381 u102 102),(R (R Z7818 u44 44) u108 108),(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R u128 Z3303 128)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3620,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u72 Z805 72),Z5131,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R u91 Z1586 91),(R (R Z7326 u21 21) u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u52 Z2656 52)⟩,⟨⟨(R u72 Z335 72),Z3886,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u52 Z1008 52),Z6829,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7493 u21 21) u85 85),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2862⟩,⟨⟨(R u91 Z541 91),Z4290,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1227 u8 8),(R (R Z6975 u44 44) u108 108),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R (R Z2193 u44 44) u59 59),Z7661,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R u121 Z3150 121)⟩,⟨⟨Z691,Z4624,Z691,Z691⟩,⟨Z1476,Z7147,Z1476,Z1476⟩,Z2427,Z3339⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z866 65),Z5408,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1631 u64 64),(R (R Z7370 u44 44) u108 108),(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R u101 Z2729 101)⟩,⟨⟨(R u72 Z396 72),Z4112,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨Z1110,Z6885,Z1110,Z1110⟩,⟨(R u37 Z1969 37),Z7536,(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2901⟩,⟨⟨(R Z590 u44 44),Z4342,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1329 u25 25),Z7011,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u101 Z2304 101),(R (R Z7713 u44 44) u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u128 Z3198 128)⟩,⟨⟨Z717,Z4686,Z717,Z717⟩,⟨Z1508,Z7194,Z1508,Z1508⟩,(R u128 Z2464 128),Z3390⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3810,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z916,Z5484,Z916,Z916⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7412 u21 21) u85 85),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2784⟩,⟨⟨(R u65 Z441 65),Z4164,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1146 u85 85),Z6917,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2011,(R (R Z7585 u21 21) u85 85),Z2011,Z2011⟩,(R u57 Z2950 57)⟩,⟨⟨Z621,Z4436,Z621,Z621⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z7069 u21 21) u85 85),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R Z2350 u38 38),(R (R Z7777 u44 44) u108 108),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u128 Z3247 128)⟩,⟨⟨Z751,Z4946,Z751,Z751⟩,⟨Z1528,(R (R Z7241 u44 44) u108 108),Z1528,Z1528⟩,(R u121 Z2532 121),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3579,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z781,Z5093,Z781,Z781⟩,⟨Z1552,(R (R Z7300 u44 44) u108 108),Z1552,Z1552⟩,Z2594⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3866,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u27 Z947 27),(R (R Z6724 u44 44) u108 108),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u36 Z1819 36),Z7462,(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2834⟩,⟨⟨Z506,Z4238,Z506,Z506⟩,⟨Z1205,Z6956,Z1205,Z1205⟩,⟨Z2152,(R (R Z7621 u21 21) u85 85),Z2152,Z2152⟩,(R u57 Z3106 57)⟩,⟨⟨Z679,Z4544,Z679,Z679⟩,⟨(R u91 Z1424 91),Z7112,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2392,(R (R Z7825 u44 44) u108 108),Z2392,Z2392⟩,(R u128 Z3308 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3661,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u72 Z812 72),Z5144,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u91 Z1596 91),Z7335,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u52 Z2660 52)⟩,⟨⟨(R u72 Z383 72),Z4054,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1027,Z6850,Z1027,Z1027⟩,⟨(R u101 Z1897 101),(R (R Z7499 u21 21) u85 85),(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z2869⟩,⟨⟨(R u91 Z550 91),Z4304,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u72 Z1233 72),(R (R Z6985 u44 44) u108 108),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2211,(R (R Z7668 u44 44) u108 108),Z2211,Z2211⟩,Z3175⟩,⟨⟨Z702,Z4652,Z702,Z702⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z7153 u44 44) u108 108),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,Z2432,Z3353⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3746,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z896,Z5432,Z896,Z896⟩,⟨(R u128 Z1647 128),(R (R Z7377 u44 44) u108 108),(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R u101 Z2740 101)⟩,⟨⟨(R u72 Z400 72),Z4130,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨Z1115,Z6893,Z1115,Z1115⟩,⟨(R u37 Z1973 37),(R (R Z7549 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2924 57)⟩,⟨⟨Z596,Z4360,Z596,Z596⟩,⟨Z1347,(R (R Z7017 u44 44) u108 108),Z1347,Z1347⟩,⟨(R u101 Z2313 101),Z7720,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3204⟩,⟨⟨Z722,Z4696,Z722,Z722⟩,⟨Z1512,(R (R Z7202 u21 21) u85 85),Z1512,Z1512⟩,(R u128 Z2471 128),Z3417⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z922,Z5503,Z922,Z922⟩,⟨(R u36 Z1726 36),(R (R Z7418 u21 21) u85 85),(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2797⟩,⟨⟨Z459,Z4180,Z459,Z459⟩,⟨Z1167,Z6921,Z1167,Z1167⟩,⟨(R (R Z2058 u100 100) u102 102),(R (R Z7592 u21 21) u85 85),(R (R Z2058 u100 100) u102 102),(R (R Z2058 u100 100) u102 102)⟩,(R u57 Z2955 57)⟩,⟨⟨Z643,Z4456,Z643,Z643⟩,⟨(R u91 Z1387 91),(R (R Z7075 u44 44) u108 108),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2355 u38 38),Z7784,(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R Z3263 u123 123)⟩,⟨⟨Z757,Z4960,Z757,Z757⟩,⟨Z1533,(R (R Z7250 u44 44) u108 108),Z1533,Z1533⟩,(R u52 Z2554 52),Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3602,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z789,Z5101,Z789,Z789⟩,⟨(R u27 Z1560 27),Z7311,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R u72 Z287 72),Z3875,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u91 Z977 91),(R (R Z6786 u44 44) u108 108),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u52 (R u36 Z1828 36) 52),(R (R Z7468 u44 44) u108 108),(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,Z2841⟩,⟨⟨Z510,Z4252,Z510,Z510⟩,⟨Z1212,(R (R Z6963 u21 21) u85 85),Z1212,Z1212⟩,⟨Z2163,(R (R Z7636 u44 44) u108 108),Z2163,Z2163⟩,(R u57 Z3118 57)⟩,⟨⟨Z683,Z4598,Z683,Z683⟩,⟨(R u91 Z1428 91),Z7128,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2404,(R u128 Z3312 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3690,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u72 Z820 72),Z5174,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1606,(R (R Z7346 u44 44) u108 108),Z1606,Z1606⟩,(R u52 (R u36 Z2664 36) 52)⟩,⟨⟨(R u72 Z387 72),Z4072,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨(R Z1038 u116 116),Z6858,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 Z1902 101),Z7509,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u52 Z2878 52)⟩,⟨⟨(R u91 Z558 91),Z4314,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1240,(R (R Z6994 u44 44) u108 108),Z1240,Z1240⟩,⟨(R (R Z2220 u108 108) u123 123),Z7675,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R Z3182 u64 64)⟩,⟨⟨Z706,Z4666,Z706,Z706⟩,⟨Z1500,Z7173,Z1500,Z1500⟩,Z2437,Z3376⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3752,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z905,Z5450,Z905,Z905⟩,⟨(R u128 Z1651 128),Z7385,(R u128 Z1651 128),(R u128 Z1651 128)⟩,Z2764⟩,⟨⟨(R u72 Z404 72),Z4140,(R u72 Z404 72),(R u72 Z404 72)⟩,⟨Z1136,Z6898,Z1136,Z1136⟩,⟨(R u101 Z1987 101),(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u121 Z2933 121)⟩,⟨⟨Z608,Z4376,Z608,Z608⟩,⟨Z1352,Z7025,Z1352,Z1352⟩,⟨(R u101 Z2322 101),Z7746,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z728,Z4712,Z728,Z728⟩,⟨Z1516,(R (R Z7219 u21 21) u85 85),Z1516,Z1516⟩,(R u128 Z2481 128),Z3437⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3823,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z927,Z5587,Z927,Z927⟩,⟨(R (R Z1761 u100 100) u102 102),Z7425,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R Z2804 u102 102)⟩,⟨⟨Z480,Z4194,Z480,Z480⟩,⟨Z1181,Z6926,Z1181,Z1181⟩,⟨(R u121 Z2096 121),(R (R Z7600 u21 21) u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2975 121)⟩,⟨⟨Z666,Z4488,Z666,Z666⟩,⟨(R u27 Z1395 27),Z7090,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2367,(R (R Z7798 u44 44) u108 108),Z2367,Z2367⟩,(R u128 Z3294 128)⟩,⟨⟨Z764,Z5044,Z764,Z764⟩,⟨Z1537,Z7266,Z1537,Z1537⟩,Z2574,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3564,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z772,Z5072,Z772,Z772⟩,⟨Z1543,(R (R Z7276 u44 44) u108 108),Z1543,Z1543⟩,Z2587⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3854,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z932,Z5734,Z932,Z932⟩,⟨Z1791,Z7441,Z1791,Z1791⟩,Z2815⟩,⟨⟨Z491,Z4210,Z491,Z491⟩,⟨(R Z1195 u85 85),Z6938,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2112,(R (R Z7610 u21 21) u85 85),Z2112,Z2112⟩,(R u121 Z2980 121)⟩,⟨⟨Z672,Z4520,Z672,Z672⟩,⟨(R u27 Z1401 27),(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2377 u102 102),Z7809,(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3616,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z799 u8 8),Z5123,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1580 91),(R (R Z7323 u21 21) u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u52 Z2651 52)⟩,⟨⟨(R Z323 u8 8),Z3882,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1001,(R (R (R (R Z6811 u21 21) u44 44) u85 85) u108 108),Z1001,Z1001⟩,⟨(R u37 Z1880 37),(R (R Z7490 u21 21) u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2858⟩,⟨⟨(R u27 Z522 27),Z4270,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1224 u8 8),(R (R Z6969 u21 21) u85 85),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2168,Z7652,Z2168,Z2168⟩,(R u121 Z3143 121)⟩,⟨⟨Z688,Z4614,Z688,Z688⟩,⟨Z1450,Z7140,Z1450,Z1450⟩,Z2418,Z3321⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3713,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z830,Z5323,Z830,Z830⟩,⟨(R Z1628 u64 64),Z7360,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u37 Z2703 37)⟩,⟨⟨(R u72 Z392 72),Z4098,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1107,(R (R Z6866 u44 44) u108 108),Z1107,Z1107⟩,⟨(R u37 Z1960 37),Z7526,(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2895⟩,⟨⟨(R Z587 u44 44),Z4326,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1249,Z7006,Z1249,Z1249⟩,⟨(R u37 Z2287 37),Z7699,(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3193⟩,⟨⟨Z714,Z4680,Z714,Z714⟩,⟨Z1505,Z7182,Z1505,Z1505⟩,(R (R Z2460 u44 44) u64 64),Z3385⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3762,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z911,Z5474,Z911,Z911⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7405,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R Z2778 u38 38)⟩,⟨⟨(R u1 Z417 1),Z4156,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1142 u85 85),Z6908,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1998 101),(R (R Z7579 u21 21) u85 85),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2946⟩,⟨⟨(R Z616 u108 108),Z4416,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1358 u89 89),Z7060,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2342,Z7754,Z2342,Z2342⟩,(R u128 Z3240 128)⟩,⟨⟨Z739,Z4906,Z739,Z739⟩,⟨Z1524,(R (R Z7225 u21 21) u85 85),Z1524,Z1524⟩,(R u121 Z2523 121),Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3572,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z776,Z5089,Z776,Z776⟩,⟨Z1548,Z7296,Z1548,Z1548⟩,(R Z2591 u116 116)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3861,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z936,Z5857,Z936,Z936⟩,⟨(R Z1814 u100 100),(R (R Z7454 u44 44) u108 108),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2829⟩,⟨⟨Z500,Z4228,Z500,Z500⟩,⟨Z1201,Z6948,Z1201,Z1201⟩,⟨(R Z2141 u44 44),(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R (R (R Z3075 u44 44) u59 59) u64 64)⟩,⟨⟨Z676,Z4536,Z676,Z676⟩,⟨(R u91 Z1421 91),Z7108,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2382,(R (R Z7820 u44 44) u108 108),Z2382,Z2382⟩,(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z806,Z5134,Z806,Z806⟩,⟨(R u91 Z1590 91),(R (R Z7327 u21 21) u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u52 (R u36 Z2657 36) 52)⟩,⟨⟨Z352,Z3915,Z352,Z352⟩,⟨Z1016,(R (R Z6832 u44 44) u108 108),Z1016,Z1016⟩,⟨(R u101 Z1894 101),(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2863⟩,⟨⟨(R u91 Z544 91),Z4292,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u72 Z1230 72),Z6976,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R (R Z2195 u44 44) u59 59),Z7662,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,Z3155⟩,⟨⟨Z698,Z4640,Z698,Z698⟩,⟨Z1483,Z7149,Z1483,Z1483⟩,Z2429,Z3341⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3724,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z878 u85 85) u89 89),Z5409,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R Z1632 u64 64),Z7371,(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R u101 Z2732 101)⟩,⟨⟨(R u72 Z397 72),Z4114,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1111,(R (R Z6888 u21 21) u85 85),Z1111,Z1111⟩,⟨(R u37 Z1970 37),Z7544,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u128 Z2905 128)⟩,⟨⟨(R Z591 u44 44),Z4346,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1330 u25 25),Z7013,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u101 Z2307 101),(R (R Z7715 u44 44) u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u128 Z3199 128)⟩,⟨⟨Z718,Z4688,Z718,Z718⟩,⟨Z1509,(R (R Z7195 u44 44) u108 108),Z1509,Z1509⟩,Z2465,Z3412⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3811,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z918,Z5490,Z918,Z918⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7413 u21 21) u85 85),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2790⟩,⟨⟨(R u65 Z443 65),Z4166,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1147,Z6918,Z1147,Z1147⟩,⟨(R u36 Z2028 36),(R (R Z7589 u21 21) u85 85),(R u36 Z2028 36),(R u36 Z2028 36)⟩,(R u57 Z2951 57)⟩,⟨⟨Z630,Z4444,Z630,Z630⟩,⟨(R u91 Z1379 91),Z7071,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2351 u38 38),(R (R Z7779 u44 44) u108 108),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3251⟩,⟨⟨Z752,Z4947,Z752,Z752⟩,⟨Z1529,Z7242,Z1529,Z1529⟩,Z2537,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3589,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z783,Z5095,Z783,Z783⟩,⟨(R u27 Z1554 27),Z7301,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u52 Z2600 52)⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3868,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u27 Z954 27),(R (R Z6757 u44 44) u108 108),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u52 (R u36 Z1821 36) 52),Z7463,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,Z2837⟩,⟨⟨Z507,Z4244,Z507,Z507⟩,⟨Z1206,(R (R Z6959 u21 21) u85 85),Z1206,Z1206⟩,⟨Z2160,(R (R Z7624 u21 21) u85 85),Z2160,Z2160⟩,(R u57 Z3110 57)⟩,⟨⟨Z680,Z4546,Z680,Z680⟩,⟨(R u91 Z1425 91),Z7116,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2398,(R (R Z7830 u44 44) u108 108),Z2398,Z2398⟩,(R u128 Z3309 128)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3663,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u72 Z814 72),Z5158,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u91 Z1597 91),(R (R Z7336 u44 44) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u52 (R u36 Z2661 36) 52)⟩,⟨⟨(R u72 Z384 72),Z4058,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1029,Z6854,Z1029,Z1029⟩,⟨(R u101 Z1898 101),Z7501,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u52 Z2871 52)⟩,⟨⟨(R u91 Z554 91),Z4306,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u72 Z1235 72),Z6986,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2214,(R (R Z7670 u44 44) u108 108),Z2214,Z2214⟩,Z3178⟩,⟨⟨Z703,Z4656,Z703,Z703⟩,⟨(R Z1496 u89 89),(R (R Z7156 u44 44) u108 108),(R Z1496 u89 89),(R Z1496 u89 89)⟩,Z2433,Z3372⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3747,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z898,Z5439,Z898,Z898⟩,⟨(R u128 Z1648 128),(R (R Z7378 u44 44) u108 108),(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R Z2748 u85 85)⟩,⟨⟨(R u72 Z401 72),Z4134,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1132,(R (R Z6894 u44 44) u108 108),Z1132,Z1132⟩,⟨(R u37 Z1974 37),(R (R Z7550 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨Z602,Z4362,Z602,Z602⟩,⟨Z1348,(R (R Z7019 u44 44) u108 108),Z1348,Z1348⟩,⟨(R u101 Z2316 101),(R (R Z7734 u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3209⟩,⟨⟨Z723,Z4700,Z723,Z723⟩,⟨Z1513,Z7206,Z1513,Z1513⟩,(R u128 Z2475 128),Z3432⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3817,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z924,Z5504,Z924,Z924⟩,⟨(R Z1737 u38 38),(R (R Z7420 u21 21) u85 85),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R Z2800 u102 102)⟩,⟨⟨Z471,Z4182,Z471,Z471⟩,⟨Z1168,Z6922,Z1168,Z1168⟩,⟨(R u57 Z2067 57),(R (R Z7597 u21 21) u85 85),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2956 57)⟩,⟨⟨Z647,Z4460,Z647,Z647⟩,⟨(R u91 Z1388 91),(R (R Z7082 u21 21) u85 85),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2356,Z7785,Z2356,Z2356⟩,(R u128 Z3291 128)⟩,⟨⟨Z759,Z4962,Z759,Z759⟩,⟨Z1534,(R (R Z7258 u44 44) u108 108),Z1534,Z1534⟩,(R u52 Z2557 52),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3603,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z790,Z5111,Z790,Z790⟩,⟨(R u27 Z1564 27),(R (R Z7313 u44 44) u108 108),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R Z298 u102 102),Z3876,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u91 Z980 91),(R (R Z6793 u21 21) u85 85),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u52 (R u36 Z1830 36) 52),(R (R Z7469 u44 44) u108 108),(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,Z2850⟩,⟨⟨Z511,Z4254,Z511,Z511⟩,⟨Z1214,(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),Z1214,Z1214⟩,⟨(R Z2164 u108 108),Z7640,(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z684,Z4600,Z684,Z684⟩,⟨(R u91 Z1429 91),(R (R Z7130 u44 44) u108 108),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2406,(R u128 Z3313 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3692,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u72 Z821 72),Z5177,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1608,Z7347,Z1608,Z1608⟩,(R u52 Z2665 52)⟩,⟨⟨(R u72 Z388 72),Z4078,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R Z1040 u116 116),Z6860,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1903 101),Z7510,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u128 Z2887 128)⟩,⟨⟨Z560,Z4318,Z560,Z560⟩,⟨(R u72 Z1241 72),Z6995,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R (R Z2221 u108 108) u123 123),Z7680,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R Z3184 u64 64)⟩,⟨⟨Z707,Z4672,Z707,Z707⟩,⟨Z1501,(R (R Z7175 u21 21) u85 85),Z1501,Z1501⟩,Z2439,Z3378⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3754,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z906,Z5452,Z906,Z906⟩,⟨(R u128 Z1652 128),Z7390,(R u128 Z1652 128),(R u128 Z1652 128)⟩,Z2768⟩,⟨⟨(R u72 Z405 72),Z4142,(R u72 Z405 72),(R u72 Z405 72)⟩,⟨Z1138,Z6899,Z1138,Z1138⟩,⟨(R u101 Z1988 101),(R (R Z7572 u21 21) u85 85),(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u121 Z2939 121)⟩,⟨⟨Z612,Z4378,Z612,Z612⟩,⟨Z1353,Z7028,Z1353,Z1353⟩,⟨Z2325,(R (R Z7748 u44 44) u108 108),Z2325,Z2325⟩,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z729,Z4714,Z729,Z729⟩,⟨Z1517,(R (R (R (R Z7220 u21 21) u44 44) u85 85) u108 108),Z1517,Z1517⟩,(R Z2483 u108 108),Z3439⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3824,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z928,Z5594,Z928,Z928⟩,⟨(R Z1762 u100 100),(R (R Z7427 u44 44) u108 108),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R Z2805 u102 102)⟩,⟨⟨Z481,Z4198,Z481,Z481⟩,⟨Z1183,Z6932,Z1183,Z1183⟩,⟨(R u121 Z2100 121),(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2976 121)⟩,⟨⟨Z668,Z4490,Z668,Z668⟩,⟨(R u27 Z1397 27),Z7092,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2368,(R (R Z7800 u44 44) u108 108),Z2368,Z2368⟩,(R u128 Z3295 128)⟩,⟨⟨Z765,Z5057,Z765,Z765⟩,⟨Z1538,Z7270,Z1538,Z1538⟩,Z2577,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3566,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z773,Z5073,Z773,Z773⟩,⟨Z1544,Z7280,Z1544,Z1544⟩,(R Z2588 u116 116)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3858,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z933,Z5812,Z933,Z933⟩,⟨Z1811,(R (R Z7446 u44 44) u108 108),Z1811,Z1811⟩,Z2819⟩,⟨⟨Z492,Z4220,Z492,Z492⟩,⟨(R Z1197 u85 85),(R (R Z6939 u44 44) u108 108),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2117,(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),Z2117,Z2117⟩,(R u121 Z2981 121)⟩,⟨⟨Z673,Z4526,Z673,Z673⟩,⟨(R u27 Z1402 27),(R (R Z7101 u21 21) u85 85),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2379 u102 102),Z7810,(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R u128 Z3301 128)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3618,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z801 u8 8),Z5125,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1584 91),(R (R Z7324 u21 21) u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u52 (R u36 Z2653 36) 52)⟩,⟨⟨(R Z324 u8 8),Z3883,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u52 Z1002 52),Z6820,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u37 Z1881 37),(R (R Z7491 u21 21) u85 85),(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z2859⟩,⟨⟨(R u27 Z524 27),Z4272,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R Z1225 u8 8),Z6971,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2169 u108 108),(R (R Z7653 u44 44) u108 108),(R Z2169 u108 108),(R Z2169 u108 108)⟩,(R u121 Z3144 121)⟩,⟨⟨Z689,Z4616,Z689,Z689⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R Z7145 u44 44) u108 108),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,Z2421,Z3331⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3718,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z833 1),Z5404,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R Z1629 u64 64),(R (R Z7363 u44 44) u108 108),(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u37 Z2708 37)⟩,⟨⟨(R u72 Z394 72),Z4100,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1108,(R (R Z6867 u44 44) u108 108),Z1108,Z1108⟩,⟨(R u37 Z1961 37),(R (R Z7532 u44 44) u108 108),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u128 Z2899 128)⟩,⟨⟨(R Z588 u44 44),Z4334,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1307,(R (R Z7009 u44 44) u108 108),Z1307,Z1307⟩,⟨(R u37 Z2291 37),(R (R Z7705 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u128 Z3195 128)⟩,⟨⟨Z715,Z4682,Z715,Z715⟩,⟨Z1506,(R (R Z7189 u21 21) u85 85),Z1506,Z1506⟩,(R (R Z2461 u44 44) u64 64),Z3386⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3763,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z913,Z5477,Z913,Z913⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7406,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R Z2779 u38 38)⟩,⟨⟨(R u65 Z434 65),Z4158,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1144 u85 85),Z6909,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1999 101),(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z617 u108 108),Z4424,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u27 Z1363 27),(R (R Z7061 u44 44) u108 108),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2345,(R (R Z7769 u44 44) u108 108),Z2345,Z2345⟩,(R u128 Z3245 128)⟩,⟨⟨Z749,Z4914,Z749,Z749⟩,⟨Z1526,Z7230,Z1526,Z1526⟩,(R u121 Z2525 121),Z3463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3575,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z777,Z5090,Z777,Z777⟩,⟨Z1549,Z7297,Z1549,Z1549⟩,Z2592⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3863,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z938 27),Z5863,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R Z1815 u100 100),Z7455,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2830⟩,⟨⟨Z501,Z4230,Z501,Z501⟩,⟨Z1202,Z6949,Z1202,Z1202⟩,⟨Z2148,(R (R Z7618 u21 21) u85 85),Z2148,Z2148⟩,(R (R (R Z3102 u108 108) u116 116) u123 123)⟩,⟨⟨Z677,Z4538,Z677,Z677⟩,⟨(R u91 Z1422 91),Z7110,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2388,(R (R Z7821 u44 44) u108 108),Z2388,Z2388⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u72 Z808 72),Z5136,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u91 Z1591 91),(R (R Z7329 u21 21) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u52 Z2658 52)⟩,⟨⟨(R u72 Z380 72),Z4050,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1018,(R (R Z6841 u44 44) u108 108),Z1018,Z1018⟩,⟨(R u101 Z1895 101),(R (R Z7495 u21 21) u85 85),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u52 Z2865 52)⟩,⟨⟨(R u91 Z546 91),Z4296,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1231,Z6977,Z1231,Z1231⟩,⟨(R Z2196 u59 59),Z7664,(R Z2196 u59 59),(R Z2196 u59 59)⟩,Z3158⟩,⟨⟨Z700,Z4648,Z700,Z700⟩,⟨Z1489,Z7150,Z1489,Z1489⟩,Z2430,Z3351⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3742,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z883,Z5412,Z883,Z883⟩,⟨(R u128 Z1642 128),Z7374,(R u128 Z1642 128),(R u128 Z1642 128)⟩,(R u101 Z2734 101)⟩,⟨⟨(R u72 Z398 72),Z4122,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1112,Z6890,Z1112,Z1112⟩,⟨(R u37 Z1971 37),(R (R Z7546 u44 44) u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R Z2908 u116 116)⟩,⟨⟨Z592,Z4354,Z592,Z592⟩,⟨(R Z1331 u25 25),Z7014,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R u101 Z2310 101),(R (R Z7716 u44 44) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u128 Z3200 128)⟩,⟨⟨Z719,Z4690,Z719,Z719⟩,⟨Z1510,Z7196,Z1510,Z1510⟩,(R u128 Z2469 128),Z3413⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z920,Z5492,Z920,Z920⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R (R (R Z7416 u21 21) u44 44) u85 85) u108 108),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2792⟩,⟨⟨(R u65 Z450 65),Z4174,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1148,(R (R Z6919 u21 21) u85 85),Z1148,Z1148⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R (R (R Z7590 u21 21) u44 44) u85 85) u108 108),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u57 Z2952 57)⟩,⟨⟨Z640,Z4446,Z640,Z640⟩,⟨(R u91 Z1380 91),Z7072,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2353 u38 38),(R (R Z7780 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3252⟩,⟨⟨Z753,Z4948,Z753,Z753⟩,⟨Z1531,Z7245,Z1531,Z1531⟩,Z2541,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z784,Z5098,Z784,Z784⟩,⟨(R u27 Z1558 27),(R (R Z7307 u21 21) u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2632⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3873,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z967 91),Z6771,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u36 Z1822 36),Z7465,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2839⟩,⟨⟨Z508,Z4246,Z508,Z508⟩,⟨Z1208,(R (R Z6960 u21 21) u85 85),Z1208,Z1208⟩,⟨Z2161,(R (R Z7625 u21 21) u85 85),Z2161,Z2161⟩,(R u57 Z3112 57)⟩,⟨⟨Z681,Z4548,Z681,Z681⟩,⟨(R u91 Z1426 91),Z7118,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2401,Z7840,Z2401,Z2401⟩,(R u128 Z3310 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3670,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u72 Z817 72),Z5165,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R u91 Z1598 91),Z7337,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u52 Z2662 52)⟩,⟨⟨(R u72 Z385 72),Z4062,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1036,(R (R Z6856 u44 44) u108 108),Z1036,Z1036⟩,⟨(R u101 Z1899 101),Z7502,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u52 Z2872 52)⟩,⟨⟨(R u91 Z555 91),Z4308,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u72 Z1237 72),Z6989,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z7671 u44 44) u108 108),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R Z3180 u64 64)⟩,⟨⟨Z704,Z4658,Z704,Z704⟩,⟨(R (R Z1498 u85 85) u89 89),Z7160,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,Z2434,Z3373⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3749,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z901,Z5441,Z901,Z901⟩,⟨Z1649,(R (R Z7380 u44 44) u108 108),Z1649,Z1649⟩,Z2753⟩,⟨⟨(R u72 Z402 72),Z4136,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1133,Z6895,Z1133,Z1133⟩,⟨(R u101 Z1985 101),Z7559,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u121 Z2931 121)⟩,⟨⟨Z603,Z4366,Z603,Z603⟩,⟨Z1350,(R (R Z7020 u44 44) u108 108),Z1350,Z1350⟩,⟨(R u101 Z2317 101),Z7739,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3211⟩,⟨⟨Z724,Z4704,Z724,Z724⟩,⟨Z1514,(R (R Z7208 u44 44) u108 108),Z1514,Z1514⟩,Z2476,Z3433⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3818,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z925,Z5568,Z925,Z925⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z7421 u21 21) u85 85),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R Z2802 u102 102)⟩,⟨⟨Z475,Z4186,Z475,Z475⟩,⟨(R Z1174 u21 21),Z6923,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u57 Z2076 57),(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 Z2973 121)⟩,⟨⟨Z650,Z4472,Z650,Z650⟩,⟨(R u91 Z1390 91),Z7085,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2362,Z7789,Z2362,Z2362⟩,(R u128 Z3292 128)⟩,⟨⟨Z760,Z4964,Z760,Z760⟩,⟨Z1535,Z7259,Z1535,Z1535⟩,Z2560,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z793,Z5115,Z793,Z793⟩,⟨(R u27 Z1570 27),Z7317,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z300,Z3879,Z300,Z300⟩,⟨Z985,(R (R Z6799 u44 44) u108 108),Z985,Z985⟩,⟨(R u52 (R u36 Z1834 36) 52),(R (R Z7471 u44 44) u108 108),(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,Z2853⟩,⟨⟨Z512,Z4258,Z512,Z512⟩,⟨Z1216,(R (R Z6965 u21 21) u85 85),Z1216,Z1216⟩,⟨(R Z2165 u108 108),(R (R Z7645 u44 44) u108 108),(R Z2165 u108 108),(R Z2165 u108 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z685,Z4604,Z685,Z685⟩,⟨(R u91 Z1430 91),Z7131,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2412,(R u128 Z3314 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3694,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z822,Z5187,Z822,Z822⟩,⟨Z1617,Z7351,Z1617,Z1617⟩,(R u52 (R u36 Z2666 36) 52)⟩,⟨⟨(R u72 Z389 72),Z4088,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R Z1041 u116 116),Z6861,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R u101 Z1904 101) u102 102),Z7519,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,Z2888⟩,⟨⟨Z565,Z4320,Z565,Z565⟩,⟨(R u72 Z1243 72),Z6999,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2276,(R (R Z7690 u44 44) u108 108),Z2276,Z2276⟩,(R u128 Z3186 128)⟩,⟨⟨Z709,Z4674,Z709,Z709⟩,⟨Z1502,Z7177,Z1502,Z1502⟩,Z2444,Z3380⟩⟩,⟨⟨⟨Z88,Z3755,Z88,Z88⟩,⟨Z908,Z5460,Z908,Z908⟩,⟨Z1653,(R (R Z7398 u21 21) u85 85),Z1653,Z1653⟩,Z2771⟩,⟨⟨Z406,Z4144,Z406,Z406⟩,⟨Z1139,Z6901,Z1139,Z1139⟩,⟨(R u101 Z1995 101),(R (R Z7573 u21 21) u85 85),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z613 u108 108),Z4398,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1355 u89 89),Z7038,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2329,(R (R Z7749 u44 44) u108 108),Z2329,Z2329⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z733,Z4716,Z733,Z733⟩,⟨Z1518,(R (R Z7221 u21 21) u85 85),Z1518,Z1518⟩,(R u57 Z2490 57),Z3441⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3833,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z929,Z5596,Z929,Z929⟩,⟨(R Z1763 u102 102),Z7428,(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2806⟩,⟨⟨Z484,Z4200,Z484,Z484⟩,⟨Z1184,(R (R Z6933 u21 21) u85 85),Z1184,Z1184⟩,⟨(R u121 Z2102 121),(R (R Z7606 u21 21) u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2977 121)⟩,⟨⟨Z669,Z4492,Z669,Z669⟩,⟨(R u27 Z1398 27),(R (R Z7096 u21 21) u85 85),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2371,(R (R Z7801 u44 44) u108 108),Z2371,Z2371⟩,(R u128 Z3296 128)⟩,⟨⟨Z766,Z5058,Z766,Z766⟩,⟨Z1539,(R (R Z7272 u44 44) u108 108),Z1539,Z1539⟩,Z2584,Z3550⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23947 ok23947)
