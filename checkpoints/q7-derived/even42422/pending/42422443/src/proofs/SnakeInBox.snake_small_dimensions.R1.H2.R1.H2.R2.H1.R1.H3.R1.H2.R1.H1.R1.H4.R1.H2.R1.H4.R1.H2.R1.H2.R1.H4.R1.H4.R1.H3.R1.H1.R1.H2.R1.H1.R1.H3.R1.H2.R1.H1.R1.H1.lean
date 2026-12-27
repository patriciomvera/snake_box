import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s33331 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9482770506747171569856) (lf 140753461313646) (lf 57349)) (node (lf 99517413499013) (lf 107212987826206) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819226783) (lf 138553498501216) (lf 12819226783) (lf 12819226783)) (node (lf 1099008067021611172) (lf 1135017065582559304) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 900803497552822404) (lf 3375413) (lf 8560181050895361425440) (lf 900803497552822404)) (node (lf 10994520702001000833058) (lf 1135014320964337722) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 128107668906121) (lf 6862963500321660567580) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943787) (lf 16577790056) (lf 16040943787) (lf 16040943787))) (node (node (lf 14429642887) (lf 3342703) (lf 14429642887) (lf 14429642887)) (node (lf 35737416605737) (lf 1135032463510175844) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526963769429) (lf 756691606333358110) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389566549) (lf 8560027915313891016712) (lf 8389566549) (lf 8389566549))) (node (node (lf 999903581619609750) (lf 16912572540) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 8120705081) (lf 105564391079976) (lf 8120705081) (lf 8120705081)) (node (lf 1576329145255452702) (lf 900814490990870572) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 1711436586065756220) (lf 93469494558756) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 1204363) (lf 3293449) (lf 1062977064938569742) (lf 1204363)) (node (lf 11342766215) (lf 1144006673658003496) (lf 11342766215) (lf 11342766215)) (node (lf 106115288670369) (lf 7822122132363240767512) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870068535266164902) (lf 9150621013826612281444) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 783713206178758790) (lf 3440961) (lf 1071950177185005610) (lf 783713206178758790)) (node (lf 1417261) (lf 954873081494143048) (lf 1417261) (lf 1417261)) (node (lf 15034097864) (lf 9297969746852769595420) (lf 15034097864) (lf 15034097864)) (node (lf 69826572574767) (lf 972875936540852256) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 119307280507017) (lf 3375485) (lf 119307280507017) (lf 119307280507017)) (node (lf 97318457409704) (lf 1135043454868357240) (lf 97318457409704) (lf 97318457409704)) (node (lf 123709622509769) (lf 9371954882630858309662) (lf 123709622509769) (lf 123709622509769)) (node (lf 991351) (lf 9529671694) (lf 991351) (lf 991351))) (node (node (lf 10625756967207516225564) (lf 1026904287253135384) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 33539064422427) (lf 11543642156) (lf 33539064422427) (lf 33539064422427)) (node (lf 70925010329633) (lf 8412616113201252728878) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304358985967) (lf 127554758180906) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 11074183301) (lf 3490073) (lf 936857584076898324) (lf 11074183301)) (node (lf 31338833158153) (lf 95666840666158) (lf 31338833158153) (lf 31338833158153)) (node (lf 56630687899719) (lf 9150485864056349065240) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500738633) (lf 98415417982984) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 83418980840614172431630340) (lf 3391829) (lf 1044953874765250648) (lf 83418980840614172431630340)) (node (lf 61026184060971) (lf 116561319690324) (lf 61026184060971) (lf 61026184060971)) (node (lf 1098997070630109332) (lf 9371810766343270563868) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 70926084153393) (lf 1112516665805701208) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 7969822190145161560200) (lf 10470121500) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 93091568007182266614972436) (lf 139648178307096) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9150593986187843240136) (lf 8486403086197690269736) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 141303956283609) (lf 96766955749396) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1008911880453079196) (lf 837755301926486044) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 33539064438813) (lf 123157785346106) (lf 33539064438813) (lf 33539064438813)) (node (lf 17248821465) (lf 864793390553235514) (lf 17248821465) (lf 17248821465)) (node (lf 70927023841393) (lf 14898937916) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 22541666164743) (lf 3260709) (lf 114361020842010) (lf 22541666164743)) (node (lf 128104984289445) (lf 1116991672963498036) (lf 128104984289445) (lf 128104984289445)) (node (lf 57730333745223) (lf 8264852999531353325596) (lf 57730333745223) (lf 57730333745223)) (node (lf 136904835899593) (lf 1466428) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7822230218758660702340) (lf 3375461) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 131404458746027) (lf 1144031962425442390) (lf 131404458746027) (lf 131404458746027)) (node (lf 9076798002144061571270) (lf 8486529180390187106332) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023651) (lf 13959757832) (lf 2023651) (lf 2023651))) (node (node (lf 1302559) (lf 13422911560) (lf 1302559) (lf 1302559)) (node (lf 1466535) (lf 138548935098396) (lf 1466535) (lf 1466535)) (node (lf 16980386005) (lf 1116985074618597416) (lf 16980386005) (lf 16980386005)) (node (lf 8523833403) (lf 14898937882) (lf 8523833403) (lf 8523833403))) (node (node (lf 88253503491431971867082756) (lf 1116978478823964700) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 95509714830349899516968988) (lf 117661166649416) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15504007331) (lf 9150620994035402981440) (lf 15504007331) (lf 15504007331)) (node (lf 70926621089857) (lf 15973613678) (lf 70926621089857) (lf 70926621089857))))) (node (node (node (node (lf 286727) (lf 3162371) (lf 8781316789903305113614) (lf 286727)) (node (lf 6641602578041397330052) (lf 810740301231980584) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738222010417) (lf 136354743648356) (lf 35738222010417) (lf 35738222010417)) (node (lf 108203214782563847118798886) (lf 9150593983432754987092) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 900812294652502148) (lf 3506485) (lf 1153035864554602528) (lf 900812294652502148)) (node (lf 1342104577880973346) (lf 954868683447631936) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 1044953874296258696) (lf 8412490002516081475612) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 139104127639781) (lf 16577839214) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 18143619751945) (lf 3359091) (lf 18143619751945) (lf 18143619751945)) (node (lf 11215908654132681343016) (lf 126456924340326) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 66526426865689) (lf 7084387480700872769566) (lf 66526426865689) (lf 66526426865689)) (node (lf 7852433461) (lf 7969885227341442498568) (lf 7852433461) (lf 7852433461))) (node (node (lf 1318945) (lf 711652313336627224) (lf 1318945) (lf 1318945)) (node (lf 12953526453) (lf 11275206696) (lf 12953526453) (lf 12953526453)) (node (lf 123710025162911) (lf 9150539918246993887276) (lf 123710025162911) (lf 123710025162911)) (node (lf 16980599021) (lf 118758262374436) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 1597587) (lf 3244303) (lf 1044916484389945364) (lf 1597587)) (node (lf 11745419399) (lf 864785695783780396) (lf 11745419399) (lf 11745419399)) (node (lf 869299194036617376) (lf 8264898033328603856920) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 66527500755045) (lf 1144039658134306916) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5570256915) (lf 3195205) (lf 8781541988576371720240) (lf 5570256915)) (node (lf 33538393350181) (lf 1035937874786959432) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430134419) (lf 8264979100320919928860) (lf 14430134419) (lf 14430134419)) (node (lf 1648386740367253550) (lf 1112519961656279088) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 101715094446217) (lf 3539325) (lf 101715094446217) (lf 101715094446217)) (node (lf 434227) (lf 1144052856904466556) (lf 434227) (lf 434227)) (node (lf 119311441666201) (lf 7822194198753371848744) (lf 119311441666201) (lf 119311441666201)) (node (lf 2040055) (lf 96766553096206) (lf 2040055) (lf 2040055))) (node (node (lf 106113677910173) (lf 1116976279800709144) (lf 106113677910173) (lf 106113677910173)) (node (lf 104466155454634) (lf 102266258800686) (lf 104466155454634) (lf 104466155454634)) (node (lf 1585337444088872992) (lf 7084387492795500675124) (lf 1585337444088872992) (lf 1585337444088872992)) (node (lf 141304358887615) (lf 11811651632) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4764852231) (lf 3244315) (lf 8560289130689348747284) (lf 4764852231)) (node (lf 89464347790445215167578120) (lf 837768496066019380) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 127008023060679) (lf 8265105198911463276568) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642281) (lf 12013649934) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 99516071190675) (lf 3211609) (lf 1071978771064406110) (lf 99516071190675)) (node (lf 97318524510375) (lf 1144030862913814612) (lf 97318524510375) (lf 97318524510375)) (node (lf 48934106488855) (lf 9298059818845317169180) (lf 48934106488855) (lf 48934106488855)) (node (lf 1657395039200673840) (lf 1112516666208354398) (lf 1657395039200673840) (lf 1657395039200673840))) (node (node (lf 1270031589472165906) (lf 11275427880) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 828761849185206420) (lf 95667980976156) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9150593986187708924056) (lf 8265105207707556298792) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 136905641107641) (lf 122055723565076) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 2885984291) (lf 954848892238331932) (lf 2885984291) (lf 2885984291)) (node (lf 35738221977629) (lf 139650460008506) (lf 35738221977629) (lf 35738221977629)) (node (lf 17248821409) (lf 9150485882748046737466) (lf 17248821409) (lf 17248821409)) (node (lf 70927023808609) (lf 17180917820) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 9740205152082650513412) (lf 3457321) (lf 140751448047642) (lf 9740205152082650513412)) (node (lf 101716705222793) (lf 1144021519816441908) (lf 101716705222793) (lf 101716705222793)) (node (lf 5973286921) (lf 6346436651858344083484) (lf 5973286921) (lf 5973286921)) (node (lf 1117020816129425608) (lf 1704115) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 2080579607) (lf 3408231) (lf 2080579607) (lf 2080579607)) (node (lf 7010555477762724118670) (lf 123158389456992) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9076798001593970114710) (lf 9371972895929856196636) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056403) (lf 15838806024) (lf 2056403) (lf 2056403))) (node (node (lf 52229017165847) (lf 14362435670) (lf 52229017165847) (lf 52229017165847)) (node (lf 2023615) (lf 95668115193886) (lf 2023615) (lf 2023615)) (node (lf 138553499271380) (lf 6862999537914772619308) (lf 138553499271380) (lf 138553499271380)) (node (lf 16980598971) (lf 90170691190816) (lf 16980598971) (lf 16980598971))) (node (node (lf 88255274414894044227608580) (lf 1144000076588236828) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4362592287) (lf 13422690376) (lf 4362592287) (lf 4362592287)) (node (lf 13134604255219359170596) (lf 9298276011418640646208) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 141304359002361) (lf 15839461464) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 720654009731645454) (lf 1138821)) (node (lf 8412526040113556504708) (lf 963862688562855976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 70922862469153) (lf 16643981424) (lf 70922862469153) (lf 70922862469153)) (node (lf 131407277777063) (lf 1035945569556414550) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 148436083138566) (lf 3506487) (lf 129753378422820) (lf 148436083138566)) (node (lf 102815948431523) (lf 1026926277485690944) (lf 102815948431523) (lf 102815948431523)) (node (lf 1925339) (lf 6862972507520915324956) (lf 1925339) (lf 1925339)) (node (lf 138554371817700) (lf 114361222938638) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 84628054252200188107210772) (lf 3408249) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11216124835161333678120) (lf 1144040758518464614) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 66526426767385) (lf 8265006123018195828766) (lf 66526426767385) (lf 66526426767385)) (node (lf 16712114357) (lf 1044949471886901256) (lf 16712114357) (lf 16712114357))) (node (node (lf 35736342749209) (lf 837753102903230488) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953526441) (lf 98967589650476) (lf 12953526441) (lf 12953526441)) (node (lf 1144037465621479638) (lf 8486529189186280128556) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 16980549869) (lf 130852890460196) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1409359877) (lf 3178773) (lf 7969732111551181389844) (lf 1409359877)) (node (lf 1384489) (lf 1135001673426501676) (lf 1384489) (lf 1384489)) (node (lf 9445602264933327044768) (lf 7822194189957278826520) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 62129454243913) (lf 1135043453861691504) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1220629) (lf 3342661) (lf 8781623053369664536624) (lf 1220629)) (node (lf 130304007577765) (lf 1135017070347386952) (lf 130304007577765) (lf 130304007577765)) (node (lf 12544308436063486623764) (lf 9297996768450533867548) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 139654017663206) (lf 1153030368271532102) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 119307817394313) (lf 3441023) (lf 119307817394313) (lf 119307817394313)) (node (lf 1466531) (lf 95667712540696) (lf 1466531) (lf 1466531)) (node (lf 123709622493337) (lf 774711502401011752) (lf 123709622493337) (lf 123709622493337)) (node (lf 2039929) (lf 118756785979406) (lf 2039929) (lf 2039929))) (node (node (lf 123708011454623) (lf 1143997877564981272) (lf 123708011454623) (lf 123708011454623)) (node (lf 1126004372998078634) (lf 136351119769646) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101321377) (lf 864790092018352180) (lf 15101321377) (lf 15101321377)) (node (lf 140203773386943) (lf 122057602613296) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 13355786375) (lf 3490077) (lf 792721498568917018) (lf 13355786375)) (node (lf 97318121824421) (lf 900818890849321012) (lf 97318121824421) (lf 97318121824421)) (node (lf 1035945575462789314) (lf 9150611964845915668504) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 108807751456828358694338600) (lf 2023450) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 117108525703317) (lf 3211615) (lf 1153052360450244718) (lf 117108525703317)) (node (lf 97318524477583) (lf 1026938372113596502) (lf 97318524477583) (lf 97318524477583)) (node (lf 122610110882003) (lf 9298113862040845713436) (lf 122610110882003) (lf 122610110882003)) (node (lf 1007715) (lf 81372987424776) (lf 1007715) (lf 1007715))) (node (node (lf 1286173) (lf 11678081070) (lf 1286173) (lf 1286173)) (node (lf 466983) (lf 109961632350236) (lf 466983) (lf 466983)) (node (lf 14967070931) (lf 9150593959243499175976) (lf 14967070931) (lf 14967070931)) (node (lf 9445854497302812360920) (lf 140747421515796) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 11476983971) (lf 1008892087766876188) (lf 11476983971) (lf 11476983971)) (node (lf 68723839311901) (lf 123158187999296) (lf 68723839311901) (lf 68723839311901)) (node (lf 141302345375905) (lf 9150611983537613340730) (lf 141302345375905) (lf 141302345375905)) (node (lf 70927023611969) (lf 127556637229126) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 92919001325703) (lf 3260715) (lf 140753327095834) (lf 92919001325703)) (node (lf 6789194545579406164104) (lf 954865384912748602) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107132035271) (lf 8264898035527627112476) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117020816129196200) (lf 14496981080) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 10268893331) (lf 3309929) (lf 10268893331) (lf 10268893331)) (node (lf 8781505959783715618958) (lf 1135030264486920288) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48934106603545) (lf 1134992876326748188) (lf 48934106603545) (lf 48934106603545)) (node (lf 1728691) (lf 666607513386516488) (lf 1728691) (lf 1728691))) (node (node (lf 88521357582479) (lf 15301959780) (lf 88521357582479) (lf 88521357582479)) (node (lf 9076653869361316282518) (lf 123155906297886) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 138553499222172) (lf 7084387488397454164012) (lf 138553499222172) (lf 138553499222172)) (node (lf 16846250171) (lf 108862389141536) (lf 16846250171) (lf 16846250171))) (node (node (lf 99517413499043) (lf 837756401438113822) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523341855) (lf 123159530176596) (lf 8523341855) (lf 8523341855)) (node (lf 134706081112293) (lf 963880278936961096) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304358969537) (lf 15839510622) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 1138823) (lf 3178761) (lf 7969786151448175050766) (lf 1138823)) (node (lf 6912548903) (lf 107213658914856) (lf 6912548903) (lf 6912548903)) (node (lf 96718788228421268019740704) (lf 139654620758136) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 131407143297191) (lf 1144031961552912470) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 96217938911367) (lf 3195197) (lf 1153051257985826852) (lf 96217938911367)) (node (lf 8633859947400709554314) (lf 1116999922857476160) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15034097864) (lf 6862999529118679597084) (lf 15034097864) (lf 15034097864)) (node (lf 138554371768492) (lf 13960110106) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 88520954929301) (lf 3506553) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751783081) (lf 138547794247792) (lf 106114751783081) (lf 106114751783081)) (node (lf 123709622509781) (lf 9371810767442782191646) (lf 123709622509781) (lf 123709622509781)) (node (lf 16443547861) (lf 8781695088973470040072) (lf 16443547861) (lf 16443547861))) (node (node (lf 53330676293657) (lf 963853892469833752) (lf 53330676293657) (lf 53330676293657)) (node (lf 16711622825) (lf 117659287601196) (lf 16711622825) (lf 16711622825)) (node (lf 1144036915530088606) (lf 1144008871808729132) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70927023726655) (lf 108863060230186) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 172037) (lf 3293461) (lf 8560054943508725055508) (lf 172037)) (node (lf 57727112241161) (lf 963865987097739310) (lf 57727112241161) (lf 57727112241161)) (node (lf 1859779) (lf 7084360455804573614104) (lf 1859779) (lf 1859779)) (node (lf 57731273269289) (lf 16577003528) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 46732801187861) (lf 3260743) (lf 1044949476047650886) (lf 46732801187861)) (node (lf 129753983303844) (lf 1008922874092453972) (lf 129753983303844) (lf 129753983303844)) (node (lf 16443449557) (lf 8265006121918684200988) (lf 16443449557) (lf 16443449557)) (node (lf 1144045712696983726) (lf 130855843815534) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7969714099905612644488) (lf 3178881) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 33538661720085) (lf 126454038577176) (lf 33538661720085) (lf 33538661720085)) (node (lf 136904298930377) (lf 9297996775047603634216) (lf 136904298930377) (lf 136904298930377)) (node (lf 113643749955258445950812216) (lf 130851414065166) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 123708011454617) (lf 774704907143184412) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723839311931) (lf 12080513076) (lf 68723839311931) (lf 68723839311931)) (node (lf 141302345490641) (lf 9371900851529957670964) (lf 141302345490641) (lf 141302345490641)) (node (lf 9445881518900173848766) (lf 140749300564016) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13355901063) (lf 3277089) (lf 1044923081459761178) (lf 13355901063)) (node (lf 128104984289447) (lf 1026919680415924276) (lf 128104984289447) (lf 128104984289447)) (node (lf 1646665) (lf 6862900449926877265948) (lf 1646665) (lf 1646665)) (node (lf 128108608659625) (lf 12013879338) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 117110136348821) (lf 3318163) (lf 1062977070307278942) (lf 117110136348821)) (node (lf 131403519221903) (lf 1117010364661170262) (lf 131403519221903) (lf 131403519221903)) (node (lf 119311441649815) (lf 1008892085954936860) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007267) (lf 93467615510536) (lf 2007267) (lf 2007267))) (node (node (lf 33537319477269) (lf 12483387450) (lf 33537319477269) (lf 33537319477269)) (node (lf 1515687) (lf 125354795368476) (lf 1515687) (lf 1515687)) (node (lf 15101288605) (lf 1035920280788975656) (lf 15101288605) (lf 15101288605)) (node (lf 9445854497302006923448) (lf 11811553306) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 29140078370853) (lf 1035913685531148316) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723570745373) (lf 136352327729216) (lf 68723570745373) (lf 68723570745373)) (node (lf 15504023779) (lf 9372080998813587701818) (lf 15504023779) (lf 15504023779)) (node (lf 70926889525345) (lf 14497218648) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 110511187370117) (lf 3211569) (lf 936845490254118944) (lf 110511187370117)) (node (lf 8560118009301034123400) (lf 107214866874426) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128106595147913) (lf 9150341751067296202780) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846266603) (lf 14899634270) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671546515) (lf 3244399) (lf 10671546515) (lf 10671546515)) (node (lf 62125695688749) (lf 125353654616164) (lf 62125695688749) (lf 62125695688749)) (node (lf 66526426882121) (lf 9372080982320913285148) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121131109) (lf 8191020976244990836744) (lf 8121131109) (lf 8121131109))) (node (node (lf 122608365609119) (lf 1138800) (lf 122608365609119) (lf 122608365609119)) (node (lf 3825639449) (lf 139648580960286) (lf 3825639449) (lf 3825639449)) (node (lf 69825498701855) (lf 8265006130714777223212) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889607229) (lf 127554087092256) (lf 70926889607229) (lf 70926889607229))) (node (node (lf 125905692598437) (lf 963857191004717086) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114341567) (lf 139652339056726) (lf 17114341567) (lf 17114341567)) (node (lf 1099008067021611234) (lf 1026930673720262728) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 141304224555201) (lf 130857453863016) (lf 141304224555201) (lf 141304224555201)))))) (node (node (node (node (node (lf 155653) (lf 1157564759124213952) (lf 666610811921399822) (lf 155653)) (node (lf 125906229502117) (lf 1116979578335592478) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325167) (lf 139653010145376) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 1144024264971518024) (lf 1892455) (lf 1892455))) (node (node (lf 900812293645844612) (lf 3391797) (lf 999913477223727136) (lf 900812293645844612)) (node (lf 1342097980676988962) (lf 1144016569262653498) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 1044953874766045382) (lf 7084324429206577840156) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 15772442795) (lf 1933491) (lf 15772442795) (lf 15772442795))) (node (node (lf 7895918115861830975622) (lf 3441009) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 62125695672361) (lf 1144039659006836836) (lf 62125695672361) (lf 62125695672361)) (node (lf 53332287332377) (lf 9371720695450234617886) (lf 53332287332377) (lf 53332287332377)) (node (lf 8389566517) (lf 936842190108573704) (lf 8389566517) (lf 8389566517))) (node (node (lf 999903581619609742) (lf 16913031292) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 3825541145) (lf 109962437656616) (lf 3825541145) (lf 3825541145)) (node (lf 12913288357932668993566) (lf 9150485875051465343020) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 1711438235534524476) (lf 96768029491236) (lf 1711438235534524476) (lf 1711438235534524476)))) (node (node (node (lf 1335435) (lf 3326217) (lf 720657306387431444) (lf 1335435)) (node (lf 15503532199) (lf 1144021519011135528) (lf 15503532199) (lf 15503532199)) (node (lf 141300197695665) (lf 6862900447727854010392) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076870067985174806694) (lf 9298194966416557129828) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1204243) (lf 3522881) (lf 1153035865225691178) (lf 1204243)) (node (lf 26941055131685) (lf 963880280748900424) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 7084387479601361141788) (lf 5839167571) (lf 5839167571)) (node (lf 69826438291503) (lf 1112507865954451488) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 88520954912905) (lf 3391869) (lf 88520954912905) (lf 88520954912905)) (node (lf 105564995961004) (lf 1135043458626453624) (lf 105564995961004) (lf 105564995961004)) (node (lf 136904298930391) (lf 9372080983420424912926) (lf 136904298930391) (lf 136904298930391)) (node (lf 1040503) (lf 87970459942926) (lf 1040503) (lf 1040503))) (node (node (lf 10625756967207516225560) (lf 1035911486507892760) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 67623924883483) (lf 136350985551916) (lf 67623924883483) (lf 67623924883483)) (node (lf 70925010280481) (lf 900815590502498350) (lf 70925010280481) (lf 70925010280481)) (node (lf 141304358985951) (lf 15839084586) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 90169886703749) (lf 3522841) (lf 8781541973183208931348) (lf 90169886703749)) (node (lf 57727112224777) (lf 107214061568046) (lf 57727112224777) (lf 57727112224777)) (node (lf 1468229559387750471) (lf 7896161310237346398232) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 66527500738601) (lf 114361222889480) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 83418980840616371454885892) (lf 3359063) (lf 129756869296216) (lf 83418980840616371454885892)) (node (lf 61026184060943) (lf 1117009265149542484) (lf 61026184060943) (lf 61026184060943)) (node (lf 1761367) (lf 8412616103305648078876) (lf 1761367) (lf 1761367)) (node (lf 1657395039200723048) (lf 1071975465952673843) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 17044376608787) (lf 13087506460) (lf 17044376608787) (lf 17044376608787)) (node (lf 101716973625493) (lf 86871887822876) (lf 101716973625493) (lf 101716973625493)) (node (lf 8265118743802991411352) (lf 900812291967615016) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 141303956283577) (lf 108861583835156) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1008911880453079192) (lf 864776899690758172) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 68723570860077) (lf 12483166266) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101272225) (lf 9298023806540972556346) (lf 15101272225) (lf 15101272225)) (node (lf 70927023841377) (lf 15570108476) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 40134926082057) (lf 3309861) (lf 999895880608120858) (lf 40134926082057)) (node (lf 101716168319113) (lf 1135006071473012788) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933166964745) (lf 8412426952121298173980) (lf 48933166964745) (lf 48933166964745)) (node (lf 136904835899561) (lf 13289021510) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7822230220957683957892) (lf 3391845) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 131403384971407) (lf 1026943869671735392) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076798002144061571222) (lf 1026906484464451612) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023635) (lf 118756383326216) (lf 2023635) (lf 2023635))) (node (node (lf 18144022454287) (lf 13423370312) (lf 18144022454287) (lf 18144022454287)) (node (lf 1466519) (lf 139648446742556) (lf 1466519) (lf 1466519)) (node (lf 15101239453) (lf 1144006672785473576) (lf 15101239453) (lf 15101239453)) (node (lf 17114833147) (lf 15570108442) (lf 17114833147) (lf 17114833147))) (node (node (lf 88255274414894044227608610) (lf 1116999920441557020) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1564735) (lf 123158724870216) (lf 1564735) (lf 1564735)) (node (lf 8634112179769926238370) (lf 1116998268758130752) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926620958785) (lf 17181573248) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 286739) (lf 3227907) (lf 720654007852548110) (lf 286739)) (node (lf 8412526040113757855906) (lf 864783496760524840) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 35738221944865) (lf 138553766936676) (lf 35738221944865) (lf 35738221944865)) (node (lf 131407277777123) (lf 9150621005030519259220) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1171595) (lf 3522869) (lf 765702100633337892) (lf 1171595)) (node (lf 96218878664867) (lf 963875882702389312) (lf 96218878664867) (lf 96218878664867)) (node (lf 1044953874766045320) (lf 774704905331245084) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 130307900350637) (lf 17181335680) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 48930482233365) (lf 3391859) (lf 48930482233365) (lf 48930482233365)) (node (lf 91882494649641645491191848) (lf 1117019160754192486) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 66526963769417) (lf 8264979101420431556638) (lf 66526963769417) (lf 66526963769417)) (node (lf 16980582645) (lf 8560181037701221892104) (lf 16980582645) (lf 16980582645))) (node (node (lf 18144022470681) (lf 774702708119928856) (lf 18144022470681) (lf 18144022470681)) (node (lf 12416622761) (lf 136350717116456) (lf 12416622761) (lf 12416622761)) (node (lf 140202833862815) (lf 9150548925446248644652) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224719085) (lf 122056797306916) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1597603) (lf 3260687) (lf 1071938082556821524) (lf 1597603)) (node (lf 15503581351) (lf 1008900883859898412) (lf 15503581351) (lf 15503581351)) (node (lf 1153027620231119024) (lf 8412471985918548705304) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 57731273498697) (lf 9298276031209849946212) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10134659219) (lf 3227973) (lf 1044949474571255856) (lf 10134659219)) (node (lf 97318390292645) (lf 109960491827272) (lf 97318390292645) (lf 97318390292645)) (node (lf 8043744303020015894674) (lf 8412553052910864777244) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13503584177088541540398) (lf 135805256138812) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 119307280490633) (lf 3359103) (lf 119307280490633) (lf 119307280490633)) (node (lf 483379) (lf 85772107743256) (lf 483379) (lf 483379)) (node (lf 136903762043033) (lf 8264916056523206393896) (lf 136903762043033) (lf 136903762043033)) (node (lf 2089207) (lf 9529950222) (lf 2089207) (lf 2089207))) (node (node (lf 123705863954589) (lf 1116999920173121560) (lf 123705863954589) (lf 123705863954589)) (node (lf 1126004372998078634) (lf 105564793733166) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101321433) (lf 7379535397975390371892) (lf 15101321433) (lf 15101321433)) (node (lf 141304358756543) (lf 108863462883376) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 9597689991) (lf 3277083) (lf 8781650059574266019860) (lf 9597689991)) (node (lf 89464347826474012186542088) (lf 878304193998700596) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 118210990497927) (lf 963853890657894424) (lf 118210990497927) (lf 118210990497927)) (node (lf 62129453998121) (lf 16577052686) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 117108257235091) (lf 3277145) (lf 1153043564357222494) (lf 117108257235091)) (node (lf 105015240155307) (lf 1144030866671910996) (lf 105015240155307) (lf 105015240155307)) (node (lf 103367511432038939215151174) (lf 8265096193911231774748) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1007733) (lf 1112519964743286878) (lf 1007733) (lf 1007733))) (node (node (lf 1270046982769180699) (lf 13087604776) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1098979476296319140) (lf 98966515908636) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1827035) (lf 8486466136592473571368) (lf 1827035) (lf 1827035)) (node (lf 141303956185305) (lf 127553281785876) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 11208532131) (lf 954870333855924252) (lf 11208532131) (lf 11208532131)) (node (lf 68723839311925) (lf 109964048269376) (lf 68723839311925) (lf 68723839311925)) (node (lf 141302345441489) (lf 9298059835337991585850) (lf 141302345441489) (lf 141302345441489)) (node (lf 70927023808577) (lf 13960265798) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 79791760605869319544422404) (lf 3162411) (lf 1044957166320730138) (lf 79791760605869319544422404)) (node (lf 128105521225897) (lf 864793392365174842) (lf 128105521225897) (lf 128105521225897)) (node (lf 7047028745) (lf 6862945485923151052828) (lf 7047028745) (lf 7047028745)) (node (lf 1117020816129425576) (lf 1704055) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 5838675991) (lf 3424615) (lf 5838675991) (lf 5838675991)) (node (lf 8781505959783715651750) (lf 1117015862219309152) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1777753) (lf 1035913683719208988) (lf 1777753) (lf 1777753)) (node (lf 2056371) (lf 130851011411976) (lf 2056371) (lf 2056371))) (node (node (lf 52229017165839) (lf 14362894422) (lf 52229017165839) (lf 52229017165839)) (node (lf 1368215) (lf 98966650126366) (lf 1368215) (lf 1368215)) (node (lf 123159933780124) (lf 7084360466799689891884) (lf 123159933780124) (lf 123159933780124)) (node (lf 17114816747) (lf 93469226123296) (lf 17114816747) (lf 17114816747))) (node (node (lf 95119098552483) (lf 756691608145297438) (lf 95119098552483) (lf 95119098552483)) (node (lf 8523358271) (lf 136352864600136) (lf 8523358271) (lf 8523358271)) (node (lf 130307766132963) (lf 9372081002112122585152) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304359002337) (lf 130856380121176) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 936836692953006094) (lf 1204357)) (node (lf 8412526040113757855876) (lf 1026927928699289640) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 96716463925156082222497824) (lf 16912449648) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 128108608413863) (lf 9150621006130030886998) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 148437156880390) (lf 3359035) (lf 999913477492162596) (lf 148437156880390)) (node (lf 129205167038635) (lf 105562445316160) (lf 129205167038635) (lf 129205167038635)) (node (lf 1794187) (lf 7379481341585722294300) (lf 1794187) (lf 1794187)) (node (lf 130307833233580) (lf 999897533097164814) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 84628054252196339615170568) (lf 3424633) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11216124835161333661736) (lf 1144040762276560998) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 103971162662587912732344344) (lf 864777997390446622) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16980549861) (lf 1071971069651173384) (lf 16980549861) (lf 16980549861))) (node (node (lf 53328528793625) (lf 864774700667502616) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953526425) (lf 102266124582956) (lf 12953526425) (lf 12953526425)) (node (lf 1008928926708973726) (lf 9150611975841031946284) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 1153060609606975724) (lf 140748495257636) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 2483101701) (lf 3195157) (lf 8560027921910960783380) (lf 2483101701)) (node (lf 26940786663461) (lf 1144008872681259052) (lf 26940786663461) (lf 26940786663461)) (node (lf 1153027619828400288) (lf 7895981166252251250712) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 62129454243881) (lf 1144050653250650224) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 29139004497941) (lf 3162439) (lf 8781695110963702595632) (lf 29139004497941)) (node (lf 96768634470564) (lf 1144024265844047944) (lf 96768634470564) (lf 96768634470564)) (node (lf 14564368595) (lf 9371783744745506291740) (lf 14564368595) (lf 14564368595)) (node (lf 131407344877742) (lf 122059750793310) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 119309428072601) (lf 3473791) (lf 119309428072601) (lf 119309428072601)) (node (lf 1466515) (lf 98966247473176) (lf 1466515) (lf 1466515)) (node (lf 136903762026697) (lf 9150359772062875484200) (lf 136903762026697) (lf 136903762026697)) (node (lf 70926621024345) (lf 122055320911886) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 106113677893785) (lf 711654512359882780) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738222026805) (lf 102266661453876) (lf 35738222026805) (lf 35738222026805)) (node (lf 123710025179345) (lf 9298023803242437673012) (lf 123710025179345) (lf 123710025179345)) (node (lf 9445881521099734106334) (lf 127555160834096) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 10134610055) (lf 3178785) (lf 87964957016090) (lf 10134610055)) (node (lf 92919941079177) (lf 954862086377865268) (lf 92919941079177) (lf 92919941079177)) (node (lf 963880284776317062) (lf 1143997876692451352) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 108807751488355205353373736) (lf 12013797408) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 99516071190661) (lf 3244383) (lf 1062977069904625752) (lf 99516071190661)) (node (lf 131403519221927) (lf 1035945571368353878) (lf 131403519221927) (lf 131403519221927)) (node (lf 119311441748167) (lf 8265105201110486532124) (lf 119311441748167) (lf 119311441748167)) (node (lf 111830139851395718072385586) (lf 9127018504) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18143888236565) (lf 13087653934) (lf 18143888236565) (lf 18143888236565)) (node (lf 93696104730989123072213014) (lf 116558702215196) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846151899) (lf 8486529186987256873000) (lf 16846151899) (lf 16846151899)) (node (lf 9445854497302812360888) (lf 10737680410) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15235113123) (lf 1008913529384468508) (lf 15235113123) (lf 15235113123)) (node (lf 33538661785629) (lf 125357211287616) (lf 33538661785629) (lf 33538661785629)) (node (lf 9445746397715736690848) (lf 9298194943326812946490) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 70926889590897) (lf 15839313990) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 110511187370119) (lf 3309867) (lf 936838893184253984) (lf 110511187370119)) (node (lf 8560118009301034123428) (lf 963872584167505978) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912455614601) (lf 8412471988117571960860) (lf 114912455614601) (lf 114912455614601)) (node (lf 1117020815994978472) (lf 14496489560) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 10671562903) (lf 3342697) (lf 10671562903) (lf 10671562903)) (node (lf 8781505959233624260750) (lf 1144037459983581280) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332287348809) (lf 1144000075715706908) (lf 53332287348809) (lf 53332287348809)) (node (lf 9224480056518695862450) (lf 6051198663690790535176) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 122606352326807) (lf 15302418532) (lf 122606352326807) (lf 122606352326807)) (node (lf 1515577) (lf 125354929586206) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 7379535393577343860780) (lf 1826911) (lf 1826911)) (node (lf 16846119099) (lf 13959954464) (lf 16846119099) (lf 16846119099))) (node (node (lf 125906229436579) (lf 864777999202385950) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953575611) (lf 14227996756) (lf 12953575611) (lf 12953575611)) (node (lf 130307766132901) (lf 9150548940839411433544) (lf 130307766132901) (lf 130307766132901)) (node (lf 141304358772929) (lf 130856782774366) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1204359) (lf 3211529) (lf 8191147080333092323342) (lf 1204359)) (node (lf 6912598055) (lf 1116985075893731368) (lf 6912598055) (lf 6912598055)) (node (lf 106115691323553) (lf 139654889193596) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870068535266394310) (lf 1117015860944175200) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 86871016292486) (lf 3277117) (lf 936845490925207594) (lf 86871016292486)) (node (lf 8633913991695816810634) (lf 1135012668542779456) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 15034097864) (lf 7084360458003596869660) (lf 15034097864) (lf 15034097864)) (node (lf 1957999) (lf 122057803939866) (lf 1957999) (lf 1957999))) (node (node (lf 84122774184073) (lf 3539321) (lf 84122774184073) (lf 84122774184073)) (node (lf 106114751766697) (lf 138551552344176) (lf 106114751766697) (lf 106114751766697)) (node (lf 119311441764553) (lf 8412616104405159706654) (lf 119311441764553) (lf 119311441764553)) (node (lf 16443547829) (lf 9445777875628221857800) (lf 16443547829) (lf 16443547829))) (node (node (lf 10625612834976808796184) (lf 963877532842246168) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 16711622809) (lf 123156845821996) (lf 16711622809) (lf 16711622809)) (node (lf 1843297) (lf 837765195719196718) (lf 1843297) (lf 1843297)) (node (lf 115457138711704186634747966) (lf 13960036394) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 303109) (lf 3326229) (lf 936845489448812564) (lf 303109)) (node (lf 31339370061861) (lf 1008901983371526190) (lf 31339370061861) (lf 31339370061861)) (node (lf 6778691657) (lf 7822284261949826400280) (lf 6778691657) (lf 6778691657)) (node (lf 66528037642341) (lf 666607519627640840) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 83417800140907063963435012) (lf 3293511) (lf 8560262136579375169606) (lf 83417800140907063963435012)) (node (lf 129754184655012) (lf 1026937272601968724) (lf 129754184655012) (lf 129754184655012)) (node (lf 14564368533) (lf 864776897878818844) (lf 14564368533) (lf 14564368533)) (node (lf 70926084202601) (lf 135805659644014) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 7969822190145161576596) (lf 3309953) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 64325524299813) (lf 10201464856) (lf 64325524299813) (lf 64325524299813)) (node (lf 123709622395033) (lf 8265006128515753967656) (lf 123709622395033) (lf 123709622395033)) (node (lf 113643491687329514818043960) (lf 140747018862606) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 864779649745649816) (lf 878296495806578716) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 33539064504365) (lf 138550545711156) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025113761) (lf 9371954894725486215220) (lf 123710025113761) (lf 123710025113761)) (node (lf 9408965512754617893054) (lf 13288128572) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13356032135) (lf 3178789) (lf 114360215437338) (lf 13356032135)) (node (lf 128104447402121) (lf 1035926879670681652) (lf 128104447402121) (lf 128104447402121)) (node (lf 5973286983) (lf 7084261378811794538524) (lf 5973286983) (lf 5973286983)) (node (lf 136904835915977) (lf 16577282090) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 6641530511650192507012) (lf 3342687) (lf 9445804944504986124382) (lf 6641530511650192507012)) (node (lf 96218744414351) (lf 1117010368419266646) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609976631495) (lf 9150593952646429409308) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007251) (lf 96766150443016) (lf 2007251) (lf 2007251))) (node (node (lf 10478020867438799962132) (lf 13087752250) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1515671) (lf 126454307012636) (lf 1515671) (lf 1515671)) (node (lf 16980336853) (lf 9150620980841263448104) (lf 16980336853) (lf 16980336853)) (node (lf 2056315) (lf 13288128538) (lf 2056315) (lf 2056315))) (node (node (lf 55528357437477) (lf 1035935127148740636) (lf 55528357437477) (lf 55528357437477)) (node (lf 95507501207548606221221916) (lf 138551351017536) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15772459235) (lf 900825486107148352) (lf 15772459235) (lf 15772459235)) (node (lf 70926889525313) (lf 14899871838) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 110512261111941) (lf 3244337) (lf 7969786161343779700768) (lf 110512261111941)) (node (lf 8560118009301034107016) (lf 1116994971498381370) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107668971721) (lf 9297915703657241051164) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906726059) (lf 14899142750) (lf 15906726059) (lf 15906726059))) (node (node (lf 14429642899) (lf 3260783) (lf 14429642899) (lf 14429642899)) (node (lf 35737416622121) (lf 125357412712548) (lf 35737416622121) (lf 35737416622121)) (node (lf 48934106505241) (lf 6420223629252828135454) (lf 48934106505241) (lf 48934106505241)) (node (lf 8121131093) (lf 8559955857719852957704) (lf 8121131093) (lf 8121131093))) (node (node (lf 122608365592719) (lf 1597552) (lf 122608365592719) (lf 122608365592719)) (node (lf 8120639541) (lf 94569274638376) (lf 8120639541) (lf 8120639541)) (node (lf 69825364418591) (lf 9298023798844391161900) (lf 69825364418591) (lf 69825364418591)) (node (lf 1711438235534573684) (lf 15839002656) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 99517145063557) (lf 1008893187278503966) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819325103) (lf 125359358771296) (lf 12819325103) (lf 12819325103)) (node (lf 1062977070778040484) (lf 9150611991234194735176) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 141303956119745) (lf 140753058660456) (lf 141303956119745) (lf 141303956119745)))))) (node (node (node (node (node (lf 286725) (lf 1157564758855778496) (lf 5903624714399380570126) (lf 286725)) (node (lf 125905692565637) (lf 1134993976845107230) (lf 125905692565637) (lf 125905692565637)) (node (lf 17114325151) (lf 126459138850916) (lf 17114325151) (lf 17114325151)) (node (lf 61029942616135) (lf 8265105231896812109908) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7379454317793297612932) (lf 3424565) (lf 1044949473497514016) (lf 7379454317793297612932)) (node (lf 1342104577880981547) (lf 1144021520219095098) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 972891882211819656) (lf 7379472334386467536924) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16846250155) (lf 2023660) (lf 16846250155) (lf 16846250155))) (node (node (lf 1253401) (lf 3457393) (lf 1253401) (lf 1253401)) (node (lf 62126769446957) (lf 1144039662764933220) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426865737) (lf 7084333437505344225310) (lf 66526426865737) (lf 66526426865737)) (node (lf 7852564565) (lf 936845488643506184) (lf 7852564565) (lf 7852564565))) (node (node (lf 8191210140627843072142) (lf 17046790270) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8120639529) (lf 125355600674856) (lf 8120639529) (lf 8120639529)) (node (lf 123710025195679) (lf 7896161321232462676012) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304224768237) (lf 108862657576996) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1597579) (lf 3162383) (lf 114359141613588) (lf 1597579)) (node (lf 11745419427) (lf 810742500255236140) (lf 11745419427) (lf 11745419427)) (node (lf 141300197695649) (lf 711652311524687896) (lf 141300197695649) (lf 141300197695649)) (node (lf 1908841) (lf 9371981942711529554020) (lf 1908841) (lf 1908841))) (node (node (lf 1812111379) (lf 3547567) (lf 9445777894319919530026) (lf 1812111379)) (node (lf 33538393350187) (lf 1008916277022687304) (lf 33538393350187) (lf 33538393350187)) (node (lf 14430150867) (lf 7379535384781250838556) (lf 14430150867) (lf 14430150867)) (node (lf 1648386740367253606) (lf 1153019921635999776) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 101715631349909) (lf 3416479) (lf 101715631349909) (lf 101715631349909)) (node (lf 105564995961000) (lf 1144050654123114616) (lf 105564995961000) (lf 105564995961000)) (node (lf 123709622509721) (lf 6862963506918730334248) (lf 123709622509721) (lf 123709622509721)) (node (lf 974951) (lf 90169483231246) (lf 974951) (lf 974951))) (node (node (lf 10625756967207516209176) (lf 83572212760600) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 94905178124558541550665770) (lf 138550008840236) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12987084341976450662432) (lf 9150485876150976970798) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 141304358985919) (lf 130853293113386) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 1006706695) (lf 3162395) (lf 972891878654148628) (lf 1006706695)) (node (lf 57727649128457) (lf 1116988374428614702) (lf 57727649128457) (lf 57727649128457)) (node (lf 1468220762355195910) (lf 8265096191712208519192) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 57731139051561) (lf 1153019920025387016) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 83418980840616371656237060) (lf 3408215) (lf 1071975472529522776) (lf 83418980840616371656237060)) (node (lf 25841409253391) (lf 1135023663659057236) (lf 25841409253391) (lf 25841409253391)) (node (lf 48934106587207) (lf 8486403079600620503068) (lf 48934106587207) (lf 48934106587207)) (node (lf 13577380161132323209264) (lf 1153040260453302323) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 32437673631771) (lf 10604339230) (lf 32437673631771) (lf 32437673631771)) (node (lf 134702591025317) (lf 92369446043676) (lf 134702591025317) (lf 134702591025317)) (node (lf 9150593986187843240088) (lf 9150485872852442087464) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 136905641238745) (lf 13959856148) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1008911880453062808) (lf 900805696709787676) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 68723570860061) (lf 136351925076026) (lf 68723570860061) (lf 68723570860061)) (node (lf 17248821457) (lf 9371810782835944980538) (lf 17248821457) (lf 17248821457)) (node (lf 70927023841345) (lf 1933372) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 9740061028098481635332) (lf 3326245) (lf 1044943972181000218) (lf 9740061028098481635332)) (node (lf 128105521160357) (lf 1135014320561684532) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259986953) (lf 9150296715071022415900) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108474212521) (lf 16577511494) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7822230220957885309060) (lf 3457381) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 131403384938639) (lf 1035951068926492768) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076770979996205891734) (lf 9150611967044938924060) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023603) (lf 122054918258696) (lf 2023603) (lf 2023603))) (node (node (lf 34636831121435) (lf 14228217940) (lf 34636831121435) (lf 34636831121435)) (node (lf 1564839) (lf 92369580261406) (lf 1564839) (lf 1564839)) (node (lf 16980385949) (lf 6862972516317008347180) (lf 16980385949) (lf 16980385949)) (node (lf 16980599019) (lf 1933338) (lf 16980599019) (lf 16980599019))) (node (node (lf 88255274378863047984037892) (lf 1134992877333479452) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592315) (lf 125357748158536) (lf 4362592315) (lf 4362592315)) (node (lf 1876069) (lf 1135012667536048192) (lf 1876069) (lf 1876069)) (node (lf 70926084087873) (lf 122060286967896) (lf 70926084087873) (lf 70926084087873))))) (node (node (node (node (lf 1161947396767268868) (lf 3260675) (lf 792711602964217870) (lf 1161947396767268868)) (node (lf 8412490009117514285188) (lf 900812293779554344) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 70922862567473) (lf 15435956326) (lf 70922862567473) (lf 70922862567473)) (node (lf 128108608643271) (lf 9150593984532266614870) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1400971) (lf 3359031) (lf 936842191987621924) (lf 1400971)) (node (lf 102816082665643) (lf 1008911878976176192) (lf 102816082665643) (lf 102816082665643)) (node (lf 1794243) (lf 9150359765465805717532) (lf 1794243) (lf 1794243)) (node (lf 139104127639725) (lf 17181892736) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 48929945329673) (lf 3252619) (lf 48929945329673) (lf 48929945329673)) (node (lf 11216124826914795126824) (lf 1117019164512288870) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 53332287234073) (lf 9371783745845017919518) (lf 53332287234073) (lf 53332287234073)) (node (lf 16712114405) (lf 8781541966586139164680) (lf 16712114405) (lf 16712114405))) (node (node (lf 35736342749213) (lf 783709907374686232) (lf 35736342749213) (lf 35736342749213)) (node (lf 12416622745) (lf 138549740404776) (lf 12416622745) (lf 12416622745)) (node (lf 122610245099679) (lf 1008900882047959084) (lf 122610245099679) (lf 122610245099679)) (node (lf 17249050869) (lf 127554355527716) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 7158066364012550996100) (lf 3293455) (lf 936836693355659284) (lf 7158066364012550996100)) (node (lf 15503515783) (lf 94567329038380) (lf 15503515783) (lf 15503515783)) (node (lf 1153027620231119008) (lf 9150341748868272947224) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 57731273498665) (lf 1117019159479058534) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14161191059) (lf 3260741) (lf 129756332163120) (lf 14161191059)) (node (lf 130304007577771) (lf 109964249923656) (lf 130304007577771) (lf 130304007577771)) (node (lf 1744981) (lf 837755300114546716) (lf 1744981) (lf 1744981)) (node (lf 131407411994799) (lf 114362498310214) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 119309428007061) (lf 3383707) (lf 119309428007061) (lf 119309428007061)) (node (lf 1482931) (lf 92369177608216) (lf 1482931) (lf 1482931)) (node (lf 123709622493385) (lf 8412490009113151242280) (lf 123709622493385) (lf 123709622493385)) (node (lf 2023655) (lf 108861181181966) (lf 2023655) (lf 2023655))) (node (node (lf 106113677910169) (lf 1134990678310223896) (lf 106113677910169) (lf 106113677910169)) (node (lf 137451705688242) (lf 109962840309806) (lf 137451705688242) (lf 137451705688242)) (node (lf 15101321425) (lf 9297996781644673400884) (lf 15101321425) (lf 15101321425)) (node (lf 140204578824415) (lf 13960085552) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 10134560903) (lf 3293467) (lf 1062977065341222932) (lf 10134560903)) (node (lf 89464347826477860678582280) (lf 864790093830291508) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 127007083520135) (lf 9150548914451132366872) (lf 127007083520135) (lf 127007083520135)) (node (lf 66527500509225) (lf 12013699092) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 86321931657349) (lf 3342681) (lf 129757943038056) (lf 86321931657349)) (node (lf 97318524510351) (lf 1008923973604081750) (lf 97318524510351) (lf 97318524510351)) (node (lf 103367511432038939215151126) (lf 8412670146501176623132) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958563) (lf 1112519965414375528) (lf 958563) (lf 958563))) (node (node (lf 1270046982634954770) (lf 11543863340) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 1098979476296319124) (lf 102265050841116) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1794259) (lf 9150548923247225389096) (lf 1794259) (lf 1794259)) (node (lf 141303956054201) (lf 15838904340) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 11476967587) (lf 963856091493089308) (lf 11476967587) (lf 11476967587)) (node (lf 35738221912093) (lf 116561118134336) (lf 35738221912093) (lf 35738221912093)) (node (lf 123709622460577) (lf 9371954898024021098554) (lf 123709622460577) (lf 123709622460577)) (node (lf 70927023743073) (lf 118760544075846) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 9740205152083657170950) (lf 3195179) (lf 129757942186010) (lf 9740205152083657170950)) (node (lf 128104984289417) (lf 878307492936286266) (lf 128104984289417) (lf 128104984289417)) (node (lf 57730333745161) (lf 7379454319987958022172) (lf 57730333745161) (lf 57730333745161)) (node (lf 1049465172316979368) (lf 2023632) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5838659603) (lf 3178857) (lf 5838659603) (lf 5838659603)) (node (lf 8781442908838841073806) (lf 1117015865977405536) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53332287348821) (lf 9150620974244193681436) (lf 53332287348821) (lf 53332287348821)) (node (lf 1859795) (lf 140746616209416) (lf 1859795) (lf 1859795))) (node (node (lf 52228882915351) (lf 15033524320) (lf 52228882915351) (lf 52228882915351)) (node (lf 2023591) (lf 105563719991326) (lf 2023591) (lf 2023591)) (node (lf 138553499271324) (lf 8264952087519248678956) (lf 138553499271324) (lf 138553499271324)) (node (lf 17114816731) (lf 96767761055776) (lf 17114816731) (lf 17114816731))) (node (node (lf 99517145063587) (lf 783713205909569566) (lf 99517145063587) (lf 99517145063587)) (node (lf 8523341883) (lf 138551887888456) (lf 8523341883) (lf 8523341883)) (node (lf 128108474425509) (lf 954873079682203720) (lf 128108474425509) (lf 128108474425509)) (node (lf 141304359002305) (lf 140751984918616) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 936842190511226894) (lf 1335429)) (node (lf 1368103) (lf 1035935127954047016) (lf 1368103) (lf 1368103)) (node (lf 96718788228421268288241712) (lf 17046683760) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 131407143526599) (lf 9371981935014948159574) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 148437157003279) (lf 3522875) (lf 1153035864823037988) (lf 148437157003279)) (node (lf 129204361715875) (lf 107215269527616) (lf 129204361715875) (lf 129204361715875)) (node (lf 1925259) (lf 9150368772665060474908) (lf 1925259) (lf 1925259)) (node (lf 138554371817644) (lf 806232304161914900) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 84628054252200188107210760) (lf 3449251) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 97318524526761) (lf 136348770959472) (lf 97318524526761) (lf 97318524526761)) (node (lf 103972048137830297584074776) (lf 9150449838557864919070) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16980549845) (lf 1153035862943989768) (lf 16980549845) (lf 16980549845))) (node (node (lf 53330676293663) (lf 900803497686532120) (lf 53330676293663) (lf 53330676293663)) (node (lf 16711688377) (lf 105564659515436) (lf 16711688377) (lf 16711688377)) (node (lf 1144037465621479582) (lf 1035922479812231212) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 2089087) (lf 96768432144426) (lf 2089087) (lf 2089087)))) (node (node (node (lf 73733) (lf 3227925) (lf 8781388850795878055956) (lf 73733)) (node (lf 22542605918217) (lf 900815592314437678) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630403) (lf 8264916047727113371672) (lf 1630403) (lf 1630403)) (node (lf 66527500755017) (lf 1144052852273938544) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 46731190542357) (lf 3211591) (lf 129757942186044) (lf 46731190542357)) (node (lf 1062946280693907620) (lf 1144024269602144328) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311307530389) (lf 7379562406379015110684) (lf 119311307530389) (lf 119311307530389)) (node (lf 139654017663150) (lf 127557308932200) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 119309428007049) (lf 3506559) (lf 119309428007049) (lf 119309428007049)) (node (lf 1482805) (lf 105563317338136) (lf 1482805) (lf 1482805)) (node (lf 119311307448473) (lf 7379481348182792060968) (lf 119311307448473) (lf 119311307448473)) (node (lf 113643749955258445950943320) (lf 127552879132686) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 123705863938201) (lf 756690508633669660) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738222026797) (lf 105565196386356) (lf 35738222026797) (lf 35738222026797)) (node (lf 141302345490649) (lf 9298059832039456702516) (lf 141302345490649) (lf 141302345490649)) (node (lf 9445881521099734106302) (lf 15839133744) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 11208351879) (lf 3211553) (lf 114359946969114) (lf 11208351879)) (node (lf 128104447402149) (lf 963869285632622644) (lf 128104447402149) (lf 128104447402149)) (node (lf 1035937878814244998) (lf 9372062965723380514840) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136904835916005) (lf 16577200160) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 117108257235077) (lf 3277151) (lf 1153051261475487832) (lf 117108257235077)) (node (lf 105015240155279) (lf 117657073221718) (lf 105015240155279) (lf 105015240155279)) (node (lf 122610110881991) (lf 9150548916650155622428) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023669) (lf 87970057289736) (lf 2023669) (lf 2023669))) (node (node (lf 33537319477275) (lf 12080734260) (lf 33537319477275) (lf 33537319477275)) (node (lf 1515699) (lf 117658213859356) (lf 1515699) (lf 1515699)) (node (lf 15101288661) (lf 1026913081534218280) (lf 15101288661) (lf 15101288661)) (node (lf 9445854497302812229816) (lf 11006148634) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8338730055520019054755) (lf 1026906486276390940) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 68723570810925) (lf 126456722931776) (lf 68723570810925) (lf 68723570810925)) (node (lf 1859683) (lf 1144016568390123578) (lf 1859683) (lf 1859683)) (node (lf 70926889590881) (lf 130855172161606) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 110512261111943) (lf 3326251) (lf 8191120068630932701216) (lf 110512261111943)) (node (lf 8560081976655523119240) (lf 1008908580441292858) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107668906183) (lf 8486258964412544385052) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040960235) (lf 16577658968) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268893319) (lf 3162479) (lf 10268893319) (lf 10268893319)) (node (lf 1450033) (lf 1035953267949748324) (lf 1450033) (lf 1450033)) (node (lf 66526963769431) (lf 9298275991627431346204) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007157) (lf 7305577260705321746440) (lf 2007157) (lf 2007157))) (node (node (lf 105014166282383) (lf 15436177510) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362543157) (lf 10604118046) (lf 4362543157) (lf 4362543157)) (node (lf 69825498701911) (lf 8264979109117012951084) (lf 69825498701911) (lf 69825498701911)) (node (lf 9372081034554964132026) (lf 118757993938976) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 99517413531813) (lf 900806796221415454) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575599) (lf 123159664394326) (lf 12953575599) (lf 12953575599)) (node (lf 134705812644005) (lf 9150593976835685220424) (lf 134705812644005) (lf 134705812644005)) (node (lf 141304224751841) (lf 140752387571806) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 1335431) (lf 3227913) (lf 8560081961807954444302) (lf 1335431)) (node (lf 11342766243) (lf 1116999921246863400) (lf 11342766243) (lf 11342766243)) (node (lf 141300197744817) (lf 5829873772398985314328) (lf 141300197744817) (lf 141300197744817)) (node (lf 9076870068535266394278) (lf 1144037459111051360) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 95667109314694) (lf 3350935) (lf 7969786166841337839658) (lf 95667109314694)) (node (lf 8633913990596238000266) (lf 1135014321366990912) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1712328) (lf 7379508363183486566428) (lf 1712328) (lf 1712328)) (node (lf 69826572574823) (lf 114361223086112) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 88520954929289) (lf 3187075) (lf 88520954929289) (lf 88520954929289)) (node (lf 864788446912544936) (lf 139647305891952) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 136903762043093) (lf 9150485867354883948574) (lf 136903762043093) (lf 136903762043093)) (node (lf 16443416757) (lf 9445804897225986129928) (lf 16443416757) (lf 16443416757))) (node (node (lf 10625756950164884652056) (lf 1008889888743620632) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1531963) (lf 125355869110316) (lf 1531963) (lf 1531963)) (node (lf 70925010329689) (lf 7379562416274619760686) (lf 70925010329689) (lf 70925010329689)) (node (lf 115457138711704186634616894) (lf 118758665027626) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 10000343173) (lf 3375385) (lf 891794094777925652) (lf 10000343173)) (node (lf 26940786647049) (lf 1035923581135798318) (lf 26940786647049) (lf 26940786647049)) (node (lf 1459221260487163908) (lf 7896107267041817853976) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 62129454227529) (lf 98415417704456) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 83418980732527781374738436) (lf 3342663) (lf 9445777909713082318918) (lf 83418980732527781374738436)) (node (lf 1433647) (lf 1035944471856726100) (lf 1433647) (lf 1433647)) (node (lf 134704738771093) (lf 9150449837458353291292) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856913457) (lf 999917870841004083) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7969822186296669536392) (lf 10201686040) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 93091568025198314593337380) (lf 136349643374616) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 136904298930329) (lf 9371810772940340330536) (lf 136904298930329) (lf 136904298930329)) (node (lf 113643749955258445145505848) (lf 90169885884436) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1008894837821505688) (lf 783712106397941788) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 33539064504349) (lf 105565599039546) (lf 33539064504349) (lf 33539064504349)) (node (lf 141302345490593) (lf 1144013269855240244) (lf 141302345490593) (lf 141302345490593)) (node (lf 2105473) (lf 1703996) (lf 2105473) (lf 2105473)))) (node (node (node (lf 7305658333200028598407) (lf 3195173) (lf 93462515236890) (lf 7305658333200028598407)) (node (lf 101716705222821) (lf 98965375549492) (lf 101716705222821) (lf 101716705222821)) (node (lf 7047028807) (lf 7822131141761518780444) (lf 7047028807) (lf 7047028807)) (node (lf 136904835915945) (lf 12013928496) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7822122132367603810436) (lf 3490145) (lf 1153051262549229672) (lf 7822122132367603810436)) (node (lf 131403384971431) (lf 1135024763170685014) (lf 131403384971431) (lf 131403384971431)) (node (lf 118211661586583) (lf 9298167905236374257692) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007219) (lf 9127297032) (lf 2007219) (lf 2007219))) (node (node (lf 10805813397) (lf 12886040640) (lf 10805813397) (lf 10805813397)) (node (lf 2023609) (lf 10469900316) (lf 2023609) (lf 2023609)) (node (lf 14698586269) (lf 9298194933431208296488) (lf 14698586269) (lf 14698586269)) (node (lf 8523849851) (lf 1703962) (lf 8523849851) (lf 8523849851))) (node (node (lf 55528894308389) (lf 85771236016156) (lf 55528894308389) (lf 55528894308389)) (node (lf 95509714830349899919687708) (lf 139650862661696) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 15369789603) (lf 1008911877164236864) (lf 15369789603) (lf 15369789603)) (node (lf 70926889394241) (lf 15570960488) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 110512261243017) (lf 3309873) (lf 8191147090228696973344) (lf 110512261243017)) (node (lf 1400875) (lf 1116999922454822970) (lf 1400875) (lf 1400875)) (node (lf 119311039013001) (lf 6420241642551826022428) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040943843) (lf 16577708126) (lf 16040943843) (lf 16040943843))) (node (node (lf 10671546503) (lf 3285391) (lf 10671546503) (lf 10671546503)) (node (lf 62125695688745) (lf 1117018061242564708) (lf 62125695688745) (lf 62125695688745)) (node (lf 66526426882073) (lf 7084306415907579953182) (lf 66526426882073) (lf 66526426882073)) (node (lf 8121131061) (lf 114358336307208) (lf 8121131061) (lf 8121131061))) (node (node (lf 855771900802154638) (lf 16644137080) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 4362543145) (lf 95668786282536) (lf 4362543145) (lf 4362543145)) (node (lf 1576329145255452758) (lf 9371810775139363586092) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 14020102025499227619388) (lf 130852622024736) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 125906229469349) (lf 1035914785042776094) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819325087) (lf 15033303136) (lf 12819325087) (lf 12819325087)) (node (lf 1099005867797004452) (lf 9150620998433449492552) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 1157564759124410592) (lf 15973843054) (lf 1157564759124410592) (lf 1157564759124410592)))))) (node (node (node (node (node (lf 155655) (lf 1157563659344150720) (lf 8559955861018387841038) (lf 155655)) (node (lf 125906229436549) (lf 1144001176099864606) (lf 125906229436549) (lf 125906229436549)) (node (lf 1581121) (lf 15301738596) (lf 1581121) (lf 1581121)) (node (lf 61029808365639) (lf 9150548947436481200212) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 900812294652502150) (lf 3473717) (lf 129756332032032) (lf 900812294652502150)) (node (lf 1342104577746755618) (lf 900825487919087680) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 1044949476249747592) (lf 7822194192156302082076) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9224444023324234498218) (lf 15973376110) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 48929945346057) (lf 3482023) (lf 48929945346057) (lf 48929945346057)) (node (lf 62126769446953) (lf 126453166243942) (lf 62126769446953) (lf 62126769446953)) (node (lf 48933972287513) (lf 783713204097630238) (lf 48933972287513) (lf 48933972287513)) (node (lf 7852564533) (lf 936857583271591944) (lf 7852564533) (lf 7852564533))) (node (node (lf 999903581552427150) (lf 17047249022) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8120639513) (lf 126455112319016) (lf 8120639513) (lf 8120639513)) (node (lf 140202833862871) (lf 8265096202707324796972) (lf 140202833862871) (lf 140202833862871)) (node (lf 17249050875) (lf 13959987236) (lf 17249050875) (lf 17249050875)))) (node (node (node (lf 1335443) (lf 3211535) (lf 999880487445151764) (lf 1335443)) (node (lf 15503515811) (lf 837764098019508268) (lf 15503515811) (lf 15503515811)) (node (lf 141300197630113) (lf 7379454317788934766616) (lf 141300197630113) (lf 141300197630113)) (node (lf 62129454243941) (lf 1117018059967430756) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1812127763) (lf 3178821) (lf 936857585955946544) (lf 1812127763)) (node (lf 33538124898341) (lf 1026930675532202056) (lf 33538124898341) (lf 33538124898341)) (node (lf 14698602707) (lf 7822257242551085383708) (lf 14698602707) (lf 14698602707)) (node (lf 1648379043718676526) (lf 114361223168042) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 119307817394325) (lf 3441021) (lf 119307817394325) (lf 119307817394325)) (node (lf 105564995944616) (lf 1144052853146370172) (lf 105564995944616) (lf 105564995944616)) (node (lf 136903762043081) (lf 7084324435803647606824) (lf 136903762043081) (lf 136903762043081)) (node (lf 974935) (lf 93468018163726) (lf 974935) (lf 974935))) (node (node (lf 88521357631641) (lf 107212585173016) (lf 88521357631641) (lf 88521357631641)) (node (lf 94905178124557991190806554) (lf 139649520484396) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12987084341976450662432) (lf 1144009971320356910) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 141304358887647) (lf 140748897910826) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 4764803079) (lf 3195163) (lf 999913476418420756) (lf 4764803079)) (node (lf 89464347826477860678582308) (lf 1144009972192886830) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1468229558448218118) (lf 9150539907251877609496) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 66528037642313) (lf 1153057303420731400) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 86321931657363) (lf 3490135) (lf 1153040265822339160) (lf 86321931657363)) (node (lf 61026049810447) (lf 1135023667417153620) (lf 61026049810447) (lf 61026049810447)) (node (lf 52232775721031) (lf 900805694897848348) (lf 52232775721031) (lf 52232775721031)) (node (lf 13577380161132323209264) (lf 1153040263876182104) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 10404224882845128286226) (lf 13087522846) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 134702322458773) (lf 94568469331996) (lf 134702322458773) (lf 134702322458773)) (node (lf 9150593986187843141784) (lf 9150539916047970631720) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136905641238713) (lf 118757188632596) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1335331) (lf 900827138327379996) (lf 1335331) (lf 1335331)) (node (lf 35738221977645) (lf 138550948364346) (lf 35738221977645) (lf 35738221977645)) (node (lf 15101206689) (lf 900822187572265018) (lf 15101206689) (lf 15101206689)) (node (lf 70927023808625) (lf 15972810812) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 9740205143286557491204) (lf 3408169) (lf 122059750096922) (lf 9740205143286557491204)) (node (lf 128104447385737) (lf 1144013270727770164) (lf 128104447385737) (lf 128104447385737)) (node (lf 7047159881) (lf 9371657643955939688476) (lf 7047159881) (lf 7047159881)) (node (lf 136904835670185) (lf 1703987) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1237015) (lf 3359079) (lf 1237015) (lf 1237015)) (node (lf 131404458745999) (lf 123154631360608) (lf 131404458745999) (lf 131404458745999)) (node (lf 9076798002144061472918) (lf 9298185919634883772444) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056419) (lf 127552476479496) (lf 2056419) (lf 2056419))) (node (node (lf 52229017165851) (lf 14228676692) (lf 52229017165851) (lf 52229017165851)) (node (lf 1564823) (lf 94568603549726) (lf 1564823) (lf 1564823)) (node (lf 16980287645) (lf 783720900679024684) (lf 16980287645) (lf 16980287645)) (node (lf 16980599003) (lf 15972810778) (lf 16980599003) (lf 16980599003))) (node (node (lf 88255274414894044026257412) (lf 1135014318951071772) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592303) (lf 126457259802696) (lf 4362592303) (lf 4362592303)) (node (lf 7047258149) (lf 1144019866925006912) (lf 7047258149) (lf 7047258149)) (node (lf 116061638510494949099438144) (lf 127557845188696) (lf 116061638510494949099438144) (lf 116061638510494949099438144))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 6272613639069771235342) (lf 1106053)) (node (lf 8412526037914533249156) (lf 954855489308098600) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 70922862567457) (lf 136354877866086) (lf 70922862567457) (lf 70922862567457)) (node (lf 131407277777095) (lf 9150611998930776129622) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1171471) (lf 3408183) (lf 936845490522554404) (lf 1171471)) (node (lf 129204361732267) (lf 1008913531800387648) (lf 129204361732267) (lf 129204361732267)) (node (lf 1925315) (lf 9297933718055750565916) (lf 1925315) (lf 1925315)) (node (lf 139104127590573) (lf 98415820357646) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 48930482233353) (lf 3375481) (lf 48930482233353) (lf 48930482233353)) (node (lf 11216124835161333678124) (lf 1135033563021803622) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 66526963769369) (lf 7379562407478526738462) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712114389) (lf 972891877848842248) (lf 16712114389) (lf 16712114389))) (node (node (lf 53328528793629) (lf 810731505138958360) (lf 53328528793629) (lf 53328528793629)) (node (lf 16711622837) (lf 95669054717996) (lf 16711622837) (lf 16711622837)) (node (lf 140202699579551) (lf 9150593961442522431532) (lf 140202699579551) (lf 140202699579551)) (node (lf 17249050861) (lf 15839035428) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 1089541) (lf 3326223) (lf 8191075026037589147668) (lf 1089541)) (node (lf 8486285992611741450374) (lf 1116987274916986924) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1153027620231053472) (lf 6641602569237720039448) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 66528037642343) (lf 1144040757645934694) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 945853788350218387) (lf 3293509) (lf 1071971072335527984) (lf 945853788350218387)) (node (lf 130303739125925) (lf 1117002668079775816) (lf 130303739125925) (lf 130303739125925)) (node (lf 5973385237) (lf 9150422815860589019164) (lf 5973385237) (lf 5973385237)) (node (lf 140203773452463) (lf 135803646296134) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 101715631349897) (lf 3408255) (lf 101715631349897) (lf 101715631349897)) (node (lf 1532083) (lf 94568200896536) (lf 1532083) (lf 1532083)) (node (lf 136904298930389) (lf 8486276985408123666472) (lf 136904298930389) (lf 136904298930389)) (node (lf 2023639) (lf 13959806990) (lf 2023639) (lf 2023639))) (node (node (lf 123705863954585) (lf 1135014318682636312) (lf 123705863954585) (lf 123705863954585)) (node (lf 137451504287914) (lf 11677859886) (lf 137451504287914) (lf 137451504287914)) (node (lf 17248821471) (lf 7822284277342989189172) (lf 17248821471) (lf 17248821471)) (node (lf 140204578824383) (lf 118759067680816) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 11208302727) (lf 3326235) (lf 1153051256912085012) (lf 11208302727)) (node (lf 89464347826477860678565896) (lf 878307492533633076) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 127008023044231) (lf 9150593950447406153752) (lf 127008023044231) (lf 127008023044231)) (node (lf 108807456308923179341512744) (lf 1466394) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 99516339658901) (lf 3162463) (lf 1153049061915361384) (lf 99516339658901)) (node (lf 131403519221931) (lf 1008923977362178134) (lf 131403519221931) (lf 131403519221931)) (node (lf 103367511405016791359471638) (lf 9150539909450900865052) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 958547) (lf 78074452492296) (lf 958547) (lf 958547))) (node (node (lf 1270046982769172498) (lf 13087637548) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 1098977826827436180) (lf 105563585773596) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2056411) (lf 1008898683024703528) (lf 2056411) (lf 2056411)) (node (lf 136904835801273) (lf 130851816718356) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15235063971) (lf 963877533110681628) (lf 15235063971) (lf 15235063971)) (node (lf 68723839311917) (lf 117660629778496) (lf 68723839311917) (lf 68723839311917)) (node (lf 141302345441441) (lf 8486529196882861523002) (lf 141302345441441) (lf 141302345441441)) (node (lf 70927023743041) (lf 122059079008326) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 9740205152083657170948) (lf 3244331) (lf 1153049056546455578) (lf 9740205152083657170948)) (node (lf 128105521160329) (lf 900822189384204346) (lf 128105521160329) (lf 128105521160329)) (node (lf 119311039013063) (lf 7822176177757792567324) (lf 119311039013063) (lf 119311039013063)) (node (lf 9150634525732254580904) (lf 14496235571) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5838725143) (lf 3211625) (lf 5838725143) (lf 5838725143)) (node (lf 8781505959783715651726) (lf 1135030260728823904) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 66526426882133) (lf 1116978477548830748) (lf 66526426882133) (lf 66526426882133)) (node (lf 1859763) (lf 5460875831733246869512) (lf 1859763) (lf 1859763))) (node (node (lf 52228882915343) (lf 15033983072) (lf 52228882915343) (lf 52228882915343)) (node (lf 2023575) (lf 117658348077086) (lf 2023575) (lf 2023575)) (node (lf 138553096568988) (lf 9297969755648862617644) (lf 138553096568988) (lf 138553096568988)) (node (lf 17114816699) (lf 10737909792) (lf 17114816699) (lf 17114816699))) (node (node (lf 125905424130211) (lf 810734803673841694) (lf 125905424130211) (lf 125905424130211)) (node (lf 8523341871) (lf 139651399532616) (lf 8523341871) (lf 8523341871)) (node (lf 130307497681061) (lf 8265105225299742343240) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304358969569) (lf 127558247841886) (lf 141304358969569) (lf 141304358969569))))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 936845489046159374) (lf 1597573)) (node (lf 3154452519) (lf 92368305782824) (lf 3154452519) (lf 3154452519)) (node (lf 96718788228421268288241696) (lf 138555109113976) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 131407143526567) (lf 1117010363386036310) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1215997190170861574) (lf 3178813) (lf 8781623046772594769956) (lf 1215997190170861574)) (node (lf 6862972516324592599178) (lf 1116998270033264704) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 128657491771530) (lf 9297942725255005323292) (lf 128657491771530) (lf 128657491771530)) (node (lf 1135037413930598572) (lf 972875935735545876) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 84628054252200188107194376) (lf 3473785) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 106114751783085) (lf 136352529055856) (lf 106114751783085) (lf 106114751783085)) (node (lf 103972048137830297449857048) (lf 9298023791147809767454) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16980549813) (lf 8560262102494514708488) (lf 16980549813) (lf 16980549813))) (node (node (lf 53330676293661) (lf 954846693215076376) (lf 53330676293661) (lf 53330676293661)) (node (lf 12416524441) (lf 109962706092076) (lf 12416524441) (lf 12416524441)) (node (lf 1144037465621446814) (lf 9150620983040286703660) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 70927023726687) (lf 11408998442) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 2483200005) (lf 3277077) (lf 765693304540315668) (lf 2483200005)) (node (lf 26940786663433) (lf 954858787842981934) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728707) (lf 9150359763266782461976) (lf 1728707) (lf 1728707)) (node (lf 66527500754985) (lf 12013600776) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 46732801155093) (lf 3227975) (lf 972891882009591878) (lf 46732801155093)) (node (lf 129754184655018) (lf 963886877818667092) (lf 129754184655018) (lf 129754184655018)) (node (lf 14295916693) (lf 7822284264148849655836) (lf 14295916693) (lf 14295916693)) (node (lf 139654017630382) (lf 15839396019) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 6789122479188201341064) (lf 3539327) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538930286629) (lf 123155503644696) (lf 33538930286629) (lf 33538930286629)) (node (lf 136903762026649) (lf 810740299420041256) (lf 136903762026649) (lf 136903762026649)) (node (lf 113643749955258445950943288) (lf 15838855182) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 123708011454621) (lf 878294296783290396) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738222026781) (lf 109963242962996) (lf 35738222026781) (lf 35738222026781)) (node (lf 123710025179297) (lf 8412670159695316156468) (lf 123710025179297) (lf 123710025179297)) (node (lf 9445881521099733975230) (lf 130853695766576) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13355835527) (lf 3244321) (lf 999887084514967578) (lf 13355835527)) (node (lf 97318121824393) (lf 1008905281906409524) (lf 97318121824393) (lf 97318121824393)) (node (lf 1035945575395639430) (lf 6641539521041959993372) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108608659657) (lf 12013830180) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 117110136316053) (lf 3293535) (lf 9445804941206451241048) (lf 117110136316053)) (node (lf 131404458762415) (lf 117660831318102) (lf 131404458762415) (lf 131404458762415)) (node (lf 122610110881943) (lf 9371909845535072895004) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056437) (lf 90169080578056) (lf 2056437) (lf 2056437))) (node (node (lf 33537051025429) (lf 13087703092) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564857) (lf 123155772080156) (lf 1564857) (lf 1564857)) (node (lf 16980386011) (lf 9150611973642008690728) (lf 16980386011) (lf 16980386011)) (node (lf 9187586568371679461560) (lf 11408850970) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1351717) (lf 1026927927893983260) (lf 1351717) (lf 1351717)) (node (lf 68723570810909) (lf 12885819456) (lf 68723570810909) (lf 68723570810909)) (node (lf 6913040483) (lf 9372062984415078187066) (lf 6913040483) (lf 6913040483)) (node (lf 70926889590849) (lf 140750776959046) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 92919001325701) (lf 3178801) (lf 7305703374689027883040) (lf 92919001325701)) (node (lf 8560118005452542083208) (lf 102263910432826) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119310502125705) (lf 756690506821730332) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726115) (lf 14898937907) (lf 15906726115) (lf 15906726115))) (node (node (lf 14429659287) (lf 3211631) (lf 14429659287) (lf 14429659287)) (node (lf 26941189365801) (lf 1035953271707844708) (lf 26941189365801) (lf 26941189365801)) (node (lf 53332287348761) (lf 9372062967922403770396) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389599349) (lf 936830095480487944) (lf 8389599349) (lf 8389599349))) (node (node (lf 122606352326799) (lf 15436636262) (lf 122606352326799) (lf 122606352326799)) (node (lf 3825639465) (lf 136350046027806) (lf 3825639465) (lf 3825639465)) (node (lf 53332690001951) (lf 9297996777246626889772) (lf 53332690001951) (lf 53332690001951)) (node (lf 2072701) (lf 122056528871456) (lf 2072701) (lf 2072701))) (node (node (lf 95119098552453) (lf 954849991749959710) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575583) (lf 136353804124246) (lf 12953575583) (lf 12953575583)) (node (lf 134706081079461) (lf 8486529204579442917448) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304224751809) (lf 15839592552) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 1597575) (lf 3260681) (lf 8560181040999756775438) (lf 1597575)) (node (lf 11745435815) (lf 1135014319756378152) (lf 11745435815) (lf 11745435815)) (node (lf 141300197744801) (lf 7084252369413516525592) (lf 141300197744801) (lf 141300197744801)) (node (lf 9076843046387410583718) (lf 1035953266137808996) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 95668115988618) (lf 3375425) (lf 8560081977201117233194) (lf 95668115988618)) (node (lf 8633913991695749628042) (lf 1144019867797536832) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1835217) (lf 8264952078723155656732) (lf 1835217) (lf 1835217)) (node (lf 62129856897071) (lf 972865486348247072) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 119307817394327) (lf 3219847) (lf 119307817394327) (lf 119307817394327)) (node (lf 864788446912544936) (lf 139651063988336) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 119311441764505) (lf 9371846796239801221150) (lf 119311441764505) (lf 119311441764505)) (node (lf 9298276040562678857908) (lf 81373390077966) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 87046201075363972919820312) (lf 1008913529116033048) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 34638710399003) (lf 126455380754476) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332690018337) (lf 864786793483468846) (lf 53332690018337) (lf 53332690018337)) (node (lf 115457138711701987074490430) (lf 122057199960106) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 11074084997) (lf 3408153) (lf 999880487445430292) (lf 11074084997)) (node (lf 57727649128485) (lf 1035935128356700206) (lf 57727649128485) (lf 57727649128485)) (node (lf 1630279) (lf 8265042148516679974936) (lf 1630279) (lf 1630279)) (node (lf 62129454227497) (lf 806237800914829320) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 83418980840616371656237074) (lf 3375445) (lf 9445804931310846591046) (lf 83418980840616371656237074)) (node (lf 26941189349391) (lf 116557561593940) (lf 26941189349391) (lf 26941189349391)) (node (lf 16443416725) (lf 9298023790048298139676) (lf 16443416725) (lf 16443416725)) (node (lf 70926084202545) (lf 1112511168247480408) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 7969822190145161576584) (lf 13087473688) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 93091568025198314593337364) (lf 138548666662936) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 136903761928345) (lf 8412616109902717845544) (lf 136903761928345) (lf 136903761928345)) (node (lf 141303956283625) (lf 93468420816916) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8265006124671624773784) (lf 878297595318222876) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 68723570860085) (lf 109963645616186) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101272273) (lf 7379562422871689527354) (lf 15101272273) (lf 15101272273)) (node (lf 70927023841401) (lf 14496235580) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1122313) (lf 3227941) (lf 114360618139674) (lf 1122313)) (node (lf 97318121808009) (lf 107214464221236) (lf 97318121808009) (lf 97318121808009)) (node (lf 4899528713) (lf 7895918118056491204636) (lf 4899528713) (lf 4899528713)) (node (lf 128108608430249) (lf 16577331248) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7822230220957885309074) (lf 3514795) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105015105904783) (lf 1135024766928781398) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609976533143) (lf 9371954881531346681884) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056439) (lf 108860778528776) (lf 2056439) (lf 2056439))) (node (node (lf 10738704532) (lf 13087801408) (lf 10738704532) (lf 10738704532)) (node (lf 1564851) (lf 136349911810076) (lf 1564851) (lf 1564851)) (node (lf 16980336797) (lf 9371981909726180720680) (lf 16980336797) (lf 16980336797)) (node (lf 8389615675) (lf 14496235546) (lf 8389615675) (lf 8389615675))) (node (node (lf 55528894341157) (lf 107212853608476) (lf 55528894341157) (lf 55528894341157)) (node (lf 95509714830349899919622172) (lf 116561655005256) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15772475619) (lf 9371954901322555981888) (lf 15772475619) (lf 15772475619)) (node (lf 70926621089889) (lf 1933520) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 756688309476966532) (lf 3326257) (lf 999887084515196960) (lf 756688309476966532)) (node (lf 32438747504683) (lf 1135009370007896122) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107132035209) (lf 6641602571436743295004) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846282987) (lf 15570722920) (lf 16846282987) (lf 16846282987))) (node (node (lf 14429708439) (lf 3309935) (lf 14429708439) (lf 14429708439)) (node (lf 62126769446959) (lf 1117018065000661092) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332287332425) (lf 8264898036627138740254) (lf 53332287332425) (lf 53332287332425)) (node (lf 8389566565) (lf 936836692550352904) (lf 8389566565) (lf 8389566565))) (node (node (lf 999887088878010510) (lf 16644595832) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 4362543129) (lf 102265856147496) (lf 4362543129) (lf 4362543129)) (node (lf 1576312652513853470) (lf 8412616112101741101100) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 14020102025499227619388) (lf 140748226822176) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 125905424130181) (lf 86870747643934) (lf 125905424130181) (lf 125905424130181)) (node (lf 17114325179) (lf 136354475212896) (lf 17114325179) (lf 17114325179)) (node (lf 1099008066820260004) (lf 1117002666804641864) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 1157564759124410560) (lf 17181802624) (lf 1157564759124410560) (lf 1157564759124410560)))))))
set_option maxRecDepth 524288 in
private def p33331 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x84008838f073603841ca835706aa023410c905d0c02262c4fec35706aa023453983b10ede1da457087c515b9268e00c801113462b4c4fe80b70a4e0214554910d80c63bba4c8c02100220e3c1cd80e1003226444d18ad3016e149c26a808515523bd60318efb135b117477a4991804200441c7839b01c20e541ab8355011a086482e8601221a262e291898b132226b48d4c7690761262e05b898aa21b0d6c1ab8355092602340458a7307621dbc2c885990b6e05f24c5c39b06ae0d5404680190022149c291808513162a9453787d107621dbc559505d87360e5400c80111516264c29380b7010a2a1c4c5c0630c723bea300c70906520e6c3a4839506e60f941d98353111a205c440833f067a02dc0eb81d903ba26644c589a10a4626b434786009df30d4c886883c9de31c2c3a944d789ae2522482c90712093ab61fc876323221eda26bc97909ae25f4756853d130a1f344b64eada31a3ab2519c08d13d2281c5238a3320ba2a0a756c93d130a1f343e0896d130214bc29c896100c615944b2893d004200444a080dd2351135e77883f909ae25f43a7842a89af135c8d58ef91de23ab44be505d828a0f0413f905c9d5b0fe43a7865b0a66149c21683f90926008400c8ead233606a42c98103236d466e249856a9d5b1cac24a802300321acc11787b90f6a46d4590c6eb06e1135e8d58ef91de2469c4bc8b2112da1f6426b87631301135e3a7918d07f21cac3db87b51d5a12543598019004a45848cd842b05a60dc426b893d12c2018c7838975088225a28dac0210032135c8da519ba336390a756c019004a1cac1fc87b722c21ed43a2874f231a182c308842d2372390c756845f12c146e601080190de60dc426891b582e6040a590d18d0e562bac2a389a90a9219c43398aaf0fb21c6425285d900c62c8472187630de5463600c8011231946ae7788ef907f21cac4bc897d0a5646443db876312da1f644c04ae5959a2b942208aa4a323124c0458025004600640088593188e06b40be4ef9a36a0064008918d1de23be41fc897d0e9e10b277cc5b7036206dc4be8021002214bc29c80dd127a25844b289451282018c05a8eee8827227c2094ef1a322170c8d54eef81163bbc77c816f1de146de39584030f6e1ee437582d306e146d629e897ca36304c404251aba36225e28cccab915c610ec552519192f246c48cc91a712f246448da874f0a7a148c2d584030e561edc37591aaa36b100c3958979152e1f6c5908763236716ac3db5199a34e25e419291b1232325f429e91910a7225744b0830723323c128d8c95d0fca25b28d7d1af0fca1f6454d51af951a1f6c57751ad952e1f9457551ab8116008400c84030f72060c169810306e146a605a8ed0a087110482151a788f612728d2c7dd15cd468e4098840a343163c0c3519f865e1cac3b786f2a33b0cb41a55191803200448c849ad933a26b43ee8992a33725848ccc0631279465e568843b156d46560958084874b0cac1d251938fba2c828c8c4810105463e0318960a31b1204042518b925a230a177c7630f690bb6176836505dd462633d9182a30f170c093918582ba07128c1c08d039a0a628c0cc370a0230c28bfc1cb045d45f6456883791fa20da8bdc4a5098145e619783ab0dbe0dc21a4c32d069145de1978769075d45d639780f7094a138a8b9c7290e1a452a8b8c32f075145161f3841906a6443444f45fb8e524512219c72d044e178430e41418bf61b64300413982820d6c09c442f88660d5c217516f8f1e201c2b483990e1e1d5a8b6c397027e0dac13b516b86ae0d9413b4e319bc638c43e28e32a2d31fcc1fc87b6a2cf0e5c13c5165872606b409f5163884610741b8516189aa114a478c8af0c9e203e40788f091572434455515f872209e48aec3650855456e1ca8758a2ab35443949154a2b3145c8abc8a9123e23228aacc29228e354222ac43508a9454e394915187321d628a7cb2515d61f4454b514d87220e5c0e1427b8446188213ac27506b209ea8a5c3990ead311e07980f10b26124c0164c45988a311c62684ed189d452606b84c0a28f0e6c3ac514587361d5a622cc43189213bc6224c4389ea14046215143811602728a0c22b0bb2187289fc70d0ea144f6045809b013a020c04080ff08020e5c87b511d88ca447289dc91d10d544e60b191378092024289ac033048601a2439c80f10e544ce33a8496a263048c06d512f915e218e46c8862a25b1544379512b8f221bca894c6750d25449e87e828290db247c4365125808a024a891c04922430b0c04950fda1fa21b288fc03b047a117c88ec04700d1446e1608282a2331c2c3aa5117807608fc2f381e4a22b007400a911384da020a888c925121522ce48e88b2a21f0d4c440910d925a2232885c25f010544260248092a20f099c04150f9880a1d8c87c510585621a4a881c91d1049440608e8370908b247442250ff908e43f648f882690bf243442f48dd91be237287dc4a3099943e6395858b0fd61eda066c0c7019a00b287bc72d04460dc287ac3ff0ede0eb2879c72b0d5e43c61158622a1df43bc716863f1ab543be313862d1ac118ae313862b1bfd43b6111861ca1d714a487350e98c4e175c2f450e781ee138a12cc26b04b20dc2872c05908ad438e1ba83b3082943862eb8608a1bf125424781eb03ee00b239ac7210e69) (ReplayFast.packedGroup 6 0x17642fc44d787e60ea21d1c08b01fe46821b9c97d09ae1ca41d185d506e61c3c29787530c02295a1b9c4d707460dcc4a4898b0baa295c39489970ea618061ca86011499265e3858a630fb229724c5c5d514a6130c0128019002214f429c808508a6263c528806315a2296c446843b14b12236394870d15a60d643a945d58e521c441c7875287470dcc26187291292135c012802300420064008833507461d4c386870f041e175429e853901c202142298997111a26844c58aa6911b077421d8995016e40cc31f8aaa8bab135c39483a30ea61c2c3878a38874725241bb833506e61c9c261872909ae124c0458021002213ac1aa835706b60e543a4839b133214e429980e1111a0e8c5448a8d13261c2405b80eb0baa29ac4d68a9f14721d8c3db85730b2643ec0be88c30312205c41e8110935b1c9c26184930f2a15d41f68591047241222eac08d07621da43b78a9b0f862a7a1d1c4c3004a008424984ab00220cd4070835b06ae0d543938a7301d626b455c84a30e1202dc1d186e70baa29d43b4919f15de1f1457945d58e120ddc194872701160f941d98239067e401c8148881102e230c87d857302de061c4fd43a386ee0ca404683b10de629d42ea83e5076608e419f9039205222041d18909902e242436949ad86b20d5c1aa8377098602340cc87e50fa226b44fe83b1157e066407587270e1202dc088905d107a1edc40b8573118643ea4fec0eb0e4e1b9c4fe861f094602dc21f8111099e29568c5883c93fb27f43b18ac8935b009400c845700be268e24f8486911b0dcc2618025133214cc29c839b072a25241bb872909ae006427589a308ae2c64539835906ae0d541bb83290e4e02340758b07157226b452a89fd0fa20454564883d0ec6205c1d8888d14e20f941a94b199512264c583c4a30e1202dc0758113107e2b364088aa5918212c24d1c9990a6614e41cd8749072a25241bb833506520dcc26b8023002213ac4d1820f154a2a244c98a910e1202dc07581dd02260d04554883e954b0084008833501c229cc0758aa515722b9c57180b70c7e07748194aa586ee0ca40cc87e5022a2afc57c883f0e1202dc0ee881111060d024d1c023002217642fe85f904121a3c8d78b19234a2a4a4ccc39b072a0dcc26187291292135c01280190022021422989990a5e2b34552806315a2018c00c802508a60d644d14ad38bb2187a4d1c4991346192c78849a3866a008c0088b070c3e17641078af903ba268a568c63908823c2a552ca87154a1f945554acd94e6264a4ccc37309860064008839b010a0e544a483350e52135c01080e10a86266449e4aa9924a220a4ccc02509860064229835906ae0ddc194872709d603ac4cc8aa11512018c4d68a55022a20f440b888d06a60fac1f283e9159229c44fb858b15471dbc3db4a5586b60d5c0458189032205f44fb49ad8432085c55e8a370c421abc55f87cf159126662618019004a114c05b8ef512c108e61bb8329048608e488783409323205c446835286e71ca44a484d7004a008400c801113221d4c1cd838f06e614bc291853901c22adc52a899908a62a8c042898b816e3bd21b9c4d70e5226443a9839506e6149c4c5437389ae1ca44c8875306e60e6c1ca89490032004404289ad0a3a262a4d6c7290ea60e3c1cd835b06ae022c010801101c2150c5548a571572267455280b701d2018c77d89ad13f52aa639487530736150c1c7839506b60d5c0458a39155229344c787d101d2299c8d089ee9553004401087290ea60e3c1cd80e1072a0d6c1ab808b15522a244c98a87016e03a40318ad113e526b64d681869553004401087290ea60e3c1cd80e106b60d5c04587e50fa22aa40748acd13ee468456448e7925a239a566c08b01d202dc5668ab3140e018c568c1871df626b626a89ac959b1d8c3db858f13fd28e6249856893fb2b143ee8a889323124c385870f0e2226444fe8a5493231c3c3858493132227f62918568932f265c55d8aa103ba018c4d1c6451e012646385894915ba264456687d915a926463868ad103ba1c3c55b80230e2200441078021003214f429c80e11332021455180b700c63bca1b9c39506e61474297898b95162b343f28ad486e7262c1ca8373156e2a242918ab90fca2afa4c5c38f072a293452a852314ae18063f28a5c86e70084008838f073603841ca8949003213ac3848601155202dc1b98527010a463c71d437386520dcc1ad835701162a2c4fe83b3067e220c408883f022206240c8817d13f118061ca835906ae252426b808d0116262c4c88a8b13fa180410b8a3905e61abc56a87cf15c1264626b8949155202dc0108011071e0e6c07083950032149c0428991150e018c77d864b1525264600880190736149c042852309ae25244c58aa9016e1c24010838f01c20dcc1ad835906ae1ca4045802509d62b4c373861f22c2061c4d187e50fba26443b18b1893472a9488689fa93231f743e8905d0ed22c9a4c5c98b004200441c7839b01c20d6c1ab808b1322061c4d14ad386ae0d5404683b10a462aa405b870906e613ac569905d15e646663e78ae6a0bb0ca43e88199150604441d98841067e204c4444ad386ae0d5404683b10a4e148c3a487291292135c3da87b70d5e134437985d923321f9453b8a41042e1802554c39b072a264c4cc852314e726743f289a49317)) (q (ReplayFast.packedGroup 6 0x23063b1881592da26143e68978822b1c54046917701ce125404580250046045440a87630f2612cc4be888b8e560e643a9865d0cc6178c34986f306be0d843da86b3062a0ba240ac0e7092600840088815229e1ca41cc85330a6e14743a980db0b2219744b288c123322a3240ac0e70926009400c83911116205439485330a6e14743a984530b2219744b288c114ea295c4e8899d15ca0ef4059903c92cb006401284531506299c4f48ae1156626c458883bd0166110481e48c18f9a269456a8a5d13ba29dc0598575077a40fa445c0210022036c29b881595d62c943e68b14822b00840088a73102a036c28f8114902b20543b18b1c902b1c54539808d22ee1e4c58e80e70722125401280190e560fe43db87b508560c6418d86b30d26088c32c8ad322c214d471d88150fbe25b240ac08d1482269453b89dd145a09fc05983bd206d204e06b856a8a631c8437d90fb0e76132e81988c287e303bc87d437395de2bca0c5ca6701722b2208ac9ad1639039e553811506e6039c0da818b02bd08e61ff8f00831706d404585ab02fe149429d853109d602c4067818b0df61bf4529418b83161c8411c8a0f141a28444f584a301de2a9440888c51222133c22e873a8473062c11c85650e420fc425184b11182204448890570e750fc656e87d315a908e62b28ac4835f2054445418b870a0dec504411786520cfa073c1150a4a14ec29883730e4213ac1f889b5139227144e683850df6193439d890f102e230c07385730b6e43ec40980ef1365039e08b84eb0316045429883f1139214944e683730df626d41c287210a762714326873b121e205c461896501ce049c11c8efa81cf14944e685311392039c0d7411786e60fc44da8385022a14c44e486fb0e4213ac29d89c50c9a1cec4878817118614944e68133072608e408b40e789d6039c08f80f321f626cc4f79004835f14ec4e285250032009422984cb035d259608a853b0032004404141af826e3bbc0d789b28997017c22f81370b9a41021f8c11506e60fc40dc902312b90fc60c581150a4a14ec298837309d62764265849d07e122fe39587630f650fc64fb896912ca1c8404586fb094612c445f88171186404c1f8905493ef06344ae44cb822a0dcc298853b0a4a27dc09584eb13f216cc4ff89450b16282c2658a8b0f962b82505cac90f962a224ffc9eb1416162c3e58a20899715cc4a2858b09962acc3e58a8689970e1425186fb0e42193439d890f102e230c265845f1dc127e6045817f13fd27de390808b09d616ac0bf8949070a285c4fb89f50df6193439d8911124a27e42518aa4942f40147a489ef811605ac0b3900293b304541c9842d07f20dcc82e89789083124c2b7483f924a23020c5c18b128108e62518721047211044ec872d102626cc07790fb0ae615ec4f4876322d2270c3f089dc9027022c0bf80f30b1605f44f483f70f96270a1f8c0ef02de43ea11cc08b099e132c077857302fe26ca0c5c5c30b7e062c0a98f72831716fc7ae411793ca1f5c4e14115957e26141b981150f7e260208ac93d154e41242b28abf06e61c842758387022a045c8c7818b031206c44aa86fd129225044c2894501660fc4074823902222c1c39d418ba092045c8c78aa70aca022c4a085ab02fe255405991a11289045e08a8abf154e0dcc01080110aca0374296907500c62aaa08ac373070e41245538021002213ac40981170aca045405880db01ba044c1c48519085a0fdc77a4115954e41242758373070e204c08b918f022a044c045801900223b442d5808502fe148477a4115954e41242758373070e204c08b8565011604542d5817e822b0e1c2758941016627bc074818b0229045e0c481b70362045c08a80b101d2463c4d980b313dd204e1b9838720922afc553872109d620fc42088111026230448c910d0df61cec8d18a16a34b0e844f84a17895a0084008856501ba463c50b51a38f8e19245104a178df613ac50b8a5d20ae02dc29084b109462b528d0c18b200944368248aa7221a15940108019002203744e4918f14a602cc03f8ed0a31f0cb41c48717069944362b08aa6a0eb2afc1b98a210f8e285a82ec7c713092aae55987c71555415e324864d155541264ae8abf06e640e63e589849de7008400880dd011605fc4e18a89132640bc4f94abf954e0dcc01080110e563bcc3b185c30b5615942b0900722d203744ff8abf13862a244c9902f831640ba55fc021002203743f089a513ba2afc0c8902f816a4012811c7e112f127fe4f987e113fd40160459005205e05bc8115033925a243a126c3850e420932814c9810fae2572434c90710d12b1656287d3157d401e045858b02fd3c0604683b1865e1dbc1d84efb93ca1f4c4ee4ef39de60dca77ac0eb01d227e2779c9810fa625e2579ca9f0fc62bca756c8a1122724544894e3b94ae1f7c52e4b2787f22c764b687df0f922c7258cc19313e52c1e8d18918869f0cb41a74aa7954e0dca577c7c90f962a32568c08d09af0cbc26b4aa7954e25b2126c24d0e762ae64348907122d2a9e3ef897895370cb41c4834c94e729cc54687e115cd29ce3ef8a718fc62a4a531c73b067a296e554891093fb27f457787d7151927f63ea87e31535060e25d80e282ff05fc1b38182935b1cac75643a3880a0e8a4ccd057074241d24cbc8151145262e2df856a8c03) (ReplayFast.packedGroup 6 0x27540cc81971f7220040bf8a61127a25042c880f30a56295c09d4a4d94c629344ae4a6394c6299e0c4842e94c7298c4a285af14a1298e5268189092a0234045900702fe162453185b5130a25a44ae83f70ff605f44bc897d06d603cc174893d12a21ad427e86a12161298e0c48a4d14222572530c08b14bb0d6c1ab817c9423022c50848a39146229452cc9290ef9295e04580f302fa0f8c0bf8573130a2884391875d0f3a227c496c92d1255293652685af1f721f6c4bc4a4d949a294e4a28a5181162944831816320352946045816702d64032526c1890116401c0bf85af1f721f144c24a4793fa2a5a519c72907321d4a517c16f029128b61b38430945706dc2174a21811603cc067817d12aa0ff41fb895921c62572454c91f115128461fb843106b605f2507c66722a127de20082e906d605f24f5c8b7121a20a24f4c8a3114a24a22c7c189004a008c0088019011627540bf858f080a05f4623896d033224f24eac945032a25b24d8c945032224f24d0c12b0101221648a8884932b02dc08b4893925a224a4c4c1951311263e0c8819913f5220e2b28817928227dc4a2481181163ddc7a9816f1e4514b6046917687e3128c566434b92ba40e44be433f8446187a08ac11512f1062e0108011024e037208ac1150ac20fc408a818b0e561d8c2d591688317039c1f88391022a159424a808d004a008400c8011067e28340c5832d0e2e463c28c9177069603740fa853b0a4a06e43498453085e10b43c9831904a20da41fb86e70c3e28cc3e38a1083171594296808b0042004407185c30b5605fc40887c70316285c5034811811605fc5618a61140602e450b433f81ce0cfc331905d12f914b64f087c713d114663898391065a07f41a5433f8c4a039c1f881150aca13ac28c87c715922c0c19f853b08762aaa19fcac90df627a4390808d0042004406e89b1231e0e1c05a8a670e760ca4488881111060cfc1de9177150514662b284950926023404580210022205c0b089950d6227ac28c80dd231e268433385230b3227544c78abb15922a842968ab693ab1254358856513aa27144f4852d1399263e4c78a170b9a411c812816f141d263e05a80b9131d283e0458f1e9343008400880dd01162c9456189e1135216ac50780b5205640240b7904a932b197432f8ac315fa10ec55748178116205c32e8994902f1254046808b0d6214644f589a1148e2b245818b110d3e10ec40b49a18aca008400889eb01ba463c00c8a0f102e116422a86690a46465c2968a5915ea2aec4d080b72085283e350869d147927ae29e853b0cd1205e2b2808b0042004406e918f102e14e44caca030b5606c40bf48178042004406e8a511542265405b8f4e8a5b009400c84c308ae14b4220869d1fa914b621d8abc8a330c6417643f187e2146408a80e7102e2a5c333852f0cc62a1c2968a88902f0fc428c811501ce1f1c54f85610b56205a461c5eb0de5205e54489eb0cb2197c5108a908a5b10ec54843f18a32045407384eb141a2a5c39087c7153e1cac3b190f913e614b436c86f50e2a1c5c3898a89149a2a441bd863b0e76243c40b88c307e21edc4f583650c3e10fc5078a8b0a42288621d8a86941f03bc25184ce87e315cc2c383f1151514b63b1872b0a5a2a1c2d587b713d60d7c1b28a2d1522158421d8a888a5b16ac296853b0b8615947794a0d8e52288228cc11501ce1f84506872b0ec6283c51085190a5a14ec2d587b7080a280c3958a2113522b0c01080110b8615944f080dd205d14663958a0f144228ac11185c30a3128b601280190bb22b4c37984d308a514665158aaf047229ec3b1872b004a008400c8011200e280c516916108a61edc45f85190a4a134c1af8615158626a437981910e2e298407080b7200928b65698afd0c7a15944f0818d028a4162515c9eb0b6e161c2c58a1094430e647784a11803211540458aaf16162b645018631088242048328163203d283e50786591421283e507865f142316ac4f5c7630e5612544f54a0f892a124c01280230042283c32e8aaf0ac22bf421d8ac2941f1d8c39585e30cd21c2c297852309561bcc1af91b2941b1f3c3f0811501ce2c9439483990e161d4c333852f14162acc564843b1605282e39486630ea5282623d849893ff1ca477849f988fa126a4f7c4d50b2526b625986f291831c841bd8a629117006400888158262020208ac0e7022a0cb41c58717069607f40fa84950d2623043c94115811a039c24a8493011600940118021022a26b440a83990e161ca43a9865d0ec61e4c44584ab09a227ae3db88bf13b3100c35949ad92fa27ac0738965072204540118011163a27641fc842b063608444d649eb81ce25941c881150046004458a8b1d07f210ac18d89ad13d608424b2c96515ce29c458a4965a35a25943ef8a8c935b0454046917701ce26b44f5897d13b3039c24a8493163a25943ef872b0ec6276454649eb81ce12542498ae7162a1f8c58e8a930e561d8c4ecc56b07220fe43da842b085a0c640d986b30a921514111865908922b4a4d6c9d9135a1f7c3f189eb15260e44593842a935b12543498a7b14c22bf44d68a2e93d7276404689650fbe297453b8af9152628b40ef83190776422c13f8a4093b312543498a7514ae2b8c51589ad83be0eec84849658fc21f8c573437386e6453a08ac5670229))) (q (q (ReplayFast.packedGroup 6 0x1ca43a947518e521d423dcc72b0f7102be19980ae8eab1ca43aa434d865a0d3230fc72d0c3d42c639690f08c471cb4311461b8e5a186a854c72d21d91876396861c8c431cb43104453886a114a2f1c4390bc5075619881d4813f022c04f409b8116026a851c72f21d52bbe39790e689c31cbc27044e98e5e13a2271c72f09c5139e39784e6954b023457746e58dca2a9208ac7bd0229039e3de80e6a13f147c8ba509d855e4622848c66322e523ee354858111f6235647e88d4a1170aac8c150818f2e38ca81fc54f207d41d601f81cd005941a6168837091ff236447f50658f2e1aa2824c1232091418e2109054a0bb010410650599036209c0338091020a05840de5055809a415282bc41b05ae0c9282ac04f06e1412682480dc95670234559504b806204340335049803601fa411c89d1045410e098808984da021e043800f011141062e2849ea03f011c80f46d386a61b4c888888e842709941b8420b84260054105409d81160154172809ca07f1534379503da1ea40bc8b883af0cfe401281cc481010109be13783709ddf3bbc7b9503790e62132819c74b0a91211e48f8846a05f0b8c77d4aef8d062bba815c6730ce217643115029848a01b2812c1f904e9408e21b8496a03f043c2318066a03b0cbc87a501b8eda1eda16fc2df06e140660259013807a01fa802c7a905ce1ad20c2c3f7200a06121d6c32f07fa0eb2806c10f00cd40265ee8bd10f922f62803c32f075940161ad8428931f10044c744e58e5e139248ac40b061d23ae48a88ea90ff227443f5003894a1bca780c2452239242e48586d29df71a0435a4ef5a0d20e848514ef3803a0832778c01d04112bf6171868115f93bbe0aa8f5c9067206c037c91f106501b6037800100d938ee1b38428988f10143db4b2781e64592592c0c3106b243441a4b1d839a083a58cc6850d061bca588c74b0ff92c2e02591429373152c4dc4b078cfe19f43794b038816068257ec29f003a028257cc0a501752bd60ae856a95e7171c24d4aef83a60a7a54fc5bd153d2b9e3d8859495cb1e9c35a4ae38abe125a570c49715bb10e43794ad58d02125a566c1cd0411226648f889890d70e4c21443df87be21ac48e88969593174424f4ac5824602022dcc5b9093d226e47e889a958700748a1485991fa216255fc86b123a21da55ec54b0b292aee2a587a70b5e165255bc08b0096026a559c681053d2aae397872b0b312a9e397872b0b212a961b086ef0c392a8e13180848e8f1d1c379484b91fa212a550c1cd05752a7e3d3859495271d2c4034a91883e10941b84a8d86660cc4016487d91b221f2545c67b092d2a0e0b8817506e129ce10c90e094e30e5c09f4a538922164a528c0fb09c5293639583ff15451ede39587b6948f0e6413c4a218eba1c8c3e086a10f35284619680cf071a0d32503c08d07530cbc1d442c5858a4512502c09100ce2096412891d103127f652389fd23262baa4fdc08b13ef0d6c1ab818693ab40a44be49b98b6215b21d4c3fd075126761fc842a92eb1ca429c8a0e92d301a440ec90d10391d6639487589107220c4e083c31371220e1e283d9144d064e174822b0d6103460688981032606242178883032606243f6819714a5220e06889811106064c0c487f914222512441c193031229444418941031e25b42d7842e910729440c980d1110606240cb89810fda10ba441c0d10aca26020cbc4930b2a264c2c8419381a2260444181890326275424a81970d6a25d20cbc95d032e13ac0c98189110629844b4899d1f72022c249817f0b2203fc0be83fd07c615cc312874b130a25644be87230ec20e043ce873d125740cc495497592ba0624045888302fe124c0c989690b22065c26a80ff02fa0d9439789d50c4225d44fb895092eb0624045888302fe124c0c989690b22065c26a89d513f626144a88975127a1a8c29490a908ba25824fdc19912d927de046808b1499065e0c98189110629844b4899d0312022c249817f0b2203fc0be83fd07c615cc530896d12ba26144ac819703321c8c3b08941127a1e7409d8937132e28824cec7bd06e60454501496981a226044fb88830312022c0bf858913aa29840c9849513f628147dc87f50d6a25f449e896912a213f44ce4a058f7a0d2c501c729223127de0c4808b110605fc068898113ee27ee2da81151f7127de0c988830312022c079817d01a226041b4817f13ee16bc7dc49f78f7a298c1a549d5811a022c4fb48838326220c4ea895d1f72034424989fb14a216644c287cb0e5e26c44be89810a4a298a4fdca07140a1f2c08a8a030e52298c4d849d591063ee40c984930b2a29444fd89f30fa2281a441c193092627542d78a52832703440c48193200e220c4c04a638736446252bc3f71005293684f901d058e42ca4cec08d011626724eac59514a5267684e9019058e42c24c9c08b07ee263e07f817c931311c424c458f8b1e2a344c7899c8b1f163c4c489928b1f066458c41938b1e2572068ca4d031225b44ea80d1127a064c4a28a6107ee10a2068ca5313aa29343bb849301a228e428f85689473124c8c883f90b2103465298a6313aa29340c480d11471294e0c4808b02fe294a068c39314ae034409d4a63949a1ddc249856c94af00940118011003203dc6234a39949a1ddc51c49d5949a022c0c4896d0eee124c4ae87dd0b1e) (ReplayFast.packedGroup 6 0x17242b692bb89221a4295cc78f0ad14ade0e481e4a56b440c43b4aa382522a8a959c5af0ad94ac600d8084a55f19d435a52ad808a00d450252a18e364a82909c681242540e60959038a5571da480351ab88c646aa954c47701014a9e26c8452a54b120404352a3905e4932950c20323394a7e16180949277014422a893b08a54586028843508ee458294ec00b05054a6e1bd8736a5330b1c8845297904e211c0a45295814a00e49258831108a0522947d28f01794a4e2b6856b0e2a1d94379529188ea310a947c00700cd4a3605284b0a5170b1c8935289808e00c42329169239248f2943c163012a4a16353928391fe20b2940c163229149e6025906915fa49e293fc60b23f949f62d58568a4f70cd40f0527982524062137c0ff09cd096e12d826ea4ef04d4090837095c31e249148ae0a3eb0b348fa526b809649ac9365069813641a48a15275871a0d32172c2e505ce0dc2939c4b7245149c60e682af041949be0958482a4db012c8a842df85b60b7a0cec4f1033949ae04d91430252046c834c40120d149a601f804b2215499e25484e4a357407c02384c7235549962a58568a4c7136c25548c583e600b241fc357030112c60b3814887ff128c26684b1107e23121d8c3ff076146ee8dd8148a4c304a482a525f803a083a92ed0fd01294036234900ca4b710d4899525982d6167c926819d24af216441552559032440c926524b895e492a8cac03d2329494e02d8370a4a3058c048524f814a02f2926c16b0121492e08580bca49313442555247839a0aac10652458f2212fc2b7524383a6178a906d20d0de54906121911ca47f043c0228066a47b0424033523b843e0baa91cc2bf012548de33d8692a46b1c441c78754a38f00fc8e35233898e110a918c16f012948be0bb8ab6a45b02745418ab6a45717242b644438c0a110a914c679244f19dc37950818e664202912c0db01ba488e38e919ca4431c6c1a7521f83a617f290ec209041a17dc1a640c1866a030290dc447057a180c3595219898e11128c8c1c9232144ae24b856d0cf244aa90bd03f0de619e424b52158116482e33a85f32415484e171829ea423134c255514b8cea452a907c82500c9483605684aaa0bb009c10640e5a0ba0d3206fc0e50026037a905d13f23f9482633d82ad053147e62fb85ef23f1481e3c486f2a40b1a2424b5203a27a0b6404e817502e22a0c12c842106494806171909ca3ff23a446c85e8a3fb1a448fdc79120471e2481f90230de547e681f856d0ad61e244d651058cea44128fbc16f012147d6156826d064147ce0048446a3e32bf403f51ef8f161bca8f6c78f0d21415e1589056a3d7157c2a5854f0ab247a63dd8802a3cf151432d8542a3cb201c40287630f751dbe1ff876f0f75230e2f888c2a3c7176430e51e1857e44228efc05723bb0b348a151db8136014c1b85147859a427282bc03f04be0c8482b832705a6451c880c12f2201476626f8102a3af22cc45351d58be61a4a8e9c1cd053947461fd9006a39f15fc8e6c8d51171472e0e986f2a39322cc40c51c784ce01fa8e2c7a70b2140ce2e79032a3871dcc1d651c186e246fe07c80fd005946f68818090a377212c4158090a37302940a45127a24e025a8dac1c9050546ce3078450a35f014401651ad871a46728d5c819116611128d4c131010d468e82a807ea3430114890513f839e44fa8ccc5cf0a8d465e21381c2a32709b41925191858e0a0a8c4c1cb005924de2138324912b225449b51758f4e200a8b9c44d00590536052814ca2d318142235165888e456e35388ff1175454601f825f00fd418e20d9062a027048c809514f85b2450a8a5c60f0d6545260228090a28f418c03f5145823204941b851418c2219aa89fc5ed0c16178a89ec2d9013d43ee02b80a0a1c718441174aa18d022acc550829aa1c3099c04250438b622af2621c60f08a92bf612b826906e12a2e02b809a94e7440c0494a09811a014421a90749277012c89e48c18dfa2302298c4ef0a61249624090429247172c504491f811a2bf248ec08d151524363928a7292171c748a449078a1e310a47ec72521c118263928608874f0cac1d344cd8e4e133246fc72721f51ce639087388e7b1c8439e47378e421cda39dc7210e75133e39384ce8f3b1c8c3ce479f8e461e7a3cdc7230f3518ae314862a867b0ca419e434186520d02452c3e521c5227619791a8912b229444a4843914a210a43ac89d10e9219644e8864909f2274427483b913a20ea417c89d105d217648f885c918f237c463485191be2142472c90711c923d6492890a91c7249449148d9924a238a467c8d91275232e47e88ca9017243440548b7921a22da404c91d1011224648e88f4911f2474467435391220d4a406c88f06a50036406800c9017202c00648099012003288cc08b02fd298e3948a62a22317344fc4a0f8e52283a510c3ef14410cfe396833e94a312a452842ef8e560bba505c3991415223632a888c95a71cb4569510d8e5645a287ac729228d43c6394913ea1db1ca48ad50eb8e52452a873c72d228109ee396827a853b023414e4297811a0a5a22bc43508ad114621a84508143022c05050e5886a43923d9c72b0f650ebe19783ae8f771cac3dd47b58e561ed21d5c32f07550a6e046829a853f023414f4299811a0a62255c43709551d5e39487568ea7)) (q (ReplayFast.packedGroup 6 0x74c81f491f839a00fc10744fb89f638123c1c54f075b0eb498081c28cdf0b8c8a1801d15660cbc81e40fd8a9e03f417184fb227a247c3c792bb238630fc70245118c2a115a27dc4910e5a1cac35c420585c61244561829881fb06f48e180fd040a152c0de89f709221ef414e829b004e005419881cd03a2074c15e82cf05c209cc0c3922506de0d2481f878d0e7e4bb427d8ba5168e2cbc5c88ba306f602cc3c144fb9eb23f14148c2a91f1d0a2e5cd8b9909ea2e8a07ec1bd23860a2c07e878d0cde0712145c54b037a08148e189f7002a07dc2888ab3030e0b74167836306de09cc15d878f257617ac61f903e840b06f42a5848d0926081427d828b07fa0a448df81868d2f03e4016428b89f608140de80fd0f1a1a5c2b840fd8a96123424990b5030e0dbc07e80f91c0a0a2c0164697837a081427d855b0cde1c3c403466f8a961234249841f084e061c1b780fd01f200b40e6828b0576381461f92ba89f7081483681bd0a9612448e1829d0536007419881d305c2061c1b780ff207e1e3461f85710d2e1c3c25c8c4521ca2b2403f848509e619bc8694205837a124400a820523860a72102c015037a081416792e4840b081461e81bd0a960054288818701fe0dbc1b1906d0922470c55992bd0d5e0aec8729243007e40fc3c685710e1e12e4335848909f508160de854b002a14440c3836f06c612441028c3f207e176462485eb0d660b3c15d4c49a0da2b247ee4c3d8a9606f400a8511030e0dbc1b18491187a30fc81f85d90d6130fe3c687190ae130f60de854b002a14440c380ff06de0d8c83684910d624af461e855b0f1a40fc30581c50fee151448390d2987b124435a82bd257a1ac42a589f70ae21ff4387903f0c161d5c25d90208a2310041fe8ab289f7434c279c4f309f6144461f84f51881144627e84f71be913ee2798def187a143c6f944f389e613ec624850b189913ee288850d1c1913ce27984f909f6313a836c54b037a27dc248848d0926189483685710f1a470c99690b5030e0d8c1b5836f01fa03e481f8e0503a64bbc167802d053a43649a18625268a1fdc0e253458a8a2b2424153438c4a12442a18757038a1fb435885d91a8543660fb8272a16b0da42008e04a0db071483681bd0a9e152c248848d0926107c980932d030e0d8c1b780fd01f240fc70281d3053a00b42a5841f030e0dbc1b1903f25de00bc15e836b1592109c212855b095a18940b0854d0922436485a803f057609cc34880870bca11647e59343114e10f29a1d1031e5e4cbe0248096a16b109c212862504f242d2977c61521c942d65648625090e151c85a85d925de4ca6235845d1e0d4bbe5c18be90c7e2f926e5c3d7077a372a86ccac90c4a1d5c2608c45007a010487282750916436494dcb8321fe2fa2836c55b037a152c25c87190e1e4aec8e18807084a107c2138ac9030e2a8462280ff06d61894872848320da09cc13c803f265141b604392ee9a874cbc6a15021a04241b2494c6fd25351e0e38183d7022e1e0c0d78928a683244c481533f8c6e33aa87fc6490c6637f26adc6310c8e192c6ad4f599eb23ca47a080a521fd4cf622e8fcaa677124499cc72d0e561ac2977d0d925dd4cde0228068a66b016422a50ff9f623d0487f8fa8a1b3436423084651e1d436685b846d1e0d42d624887f10d6141360528e08a043413486c90b520424cce05290ff82ae38269188e07a1fe28ba702cab3154a0cc481f4c458d5e1ff2483cc45120e381427b84f11c11381670385031c19241e284890709fa3812998c65715a54cbe99793310c9618f46ab5331a65e35843228e26a65f191c32686411aa94156305903e9bff41540424d439a864cbc6fc86431bfd4cbe31f86491bf5350e6a18d450c7634fa996c72f0a9603fc0c391c306be1004552903ea27b153c24682e3227a247c8e18aa0923f06fc980891ea65701242234ad5811a2b52943c2c3250d4ca607e80f301014c9e3cb8580a64b131c991c04908894c8688091f0a63f19ec14e531d88e6126a092c1250842071298dc123007a106c210922520aa02ac8f85319808e1112295c477010a14ac22953178df21cd298ac45f1e1d4c4e115861ca6231d8c2c3910ca61f00b4546822506e1147e252851f09c91d963b28767092d4c361cd852b027d4c2e007801d04214c261738175013d4c1e1608284a60b11e40288c42a1d72014401870b21d5422e340908aa607171c24f530187e6401a97fc1b708594bf602b9142a5f71d743cd52f98e2e1da4803917706ae0fec84e919ca5ef1f141f58416a5eb1b5c36d858709c60d9c3db52f38a021ce2978c71714214bbe9778d451a8218a469f52efa5de190c31b8df6a5df37f43168dfaa5db19d434a52eb8ec61eda974c54b092d46ee02491baa5cf1814971513d859a0234340914f227a125c00e92e5a3862aca971c64f101e22ea970c76905394b7e15581cd0922153c8c1829d05970b2c80352dd880a1eea96dc4ab244d4b662e092b8a5af294c2c884050f694b5633a8690a5a721a444352d182ee070a967c54b0b252366248869290cf43a446c8866a59b12442b552cb8e6e3ab420a51c58b5e471291ec03124794b2625984b9245104ce099811f06e146f68de8818a58f1ca433552278d321a4c3b29226a58b0984961c2b1064d4b061ab889ca57f05dc04d52bd8f1e) (q (ReplayFast.packedGroup 6 0x4dc602b802ca6df136430c8370a6db0724143536ba56a0c329b4c6f3160e10e4974515b8c0a0b048ad489191221a9a8dcc15323714d9e3148b8aa6cb0e341a44aa3807e2a8a354c6a9012536be26a8daea6c70144041536187420a1a9afc04922d14d76247802ca6b70b6497e53598256021a9abc53d21e94d563cb8beea6a71e5c47d4ef3801e3bca354c82d11fe1aa29a8c01d08661152352c8bb11fe1a92920c0332481456e8ad8446a69f168c5ff534d807e491a43ac6a710ea24029a5c4732693014422a53478bb2186a419c06b106602ea9a2d1c900d54d0e0238465223a47248b4532d809609a412b8a8301414bbe1c58348a577094c0e58208a54702ac08d80e0a4a7097c193521b8bee17bc37948fb8136450c0b082bd11f506ae0d58a8aa3a705ac30b51bd8262070a8ccc2af23a5451633a92e92036125a89ec049220622cc90d8092a1ff4c9402492a3117911162318047098e473c22250d98b7e434e237849a888f011c22350b58b5a126a83ac4110b46069214bc1cd052d41b604d81c300a60154548504d8be61a6281ec177151540862a585af2571401e2a5891c91bf03bc46f4f5986f61ce275bc74b2331381602c92529ae30e846b84df581e6164a6dbc3391b6136be2a585909b0711f409585489873011c22f8066983f009c00a80e097e3091c39dcab90e752c7615b8b1d057502d61fb818106b610b2059cbf1183e02d40598dae983f30e460f4c3b886a125a61ccc39017230ea6c0c05708a535ee07783fe9aef0e4c2164d6f81ee13926b4c36706ae04fa6a0c04724310f860ed81dd07c12d565af8b5309de2d52641c00f24bd32060b18146988b009c1074c3da4be01fa5fdc3b517692fc660f8c9b016e32da5f1c16f22912d465a88b5308762d625f0cbe317e210ec5fd4b6b8b7e126a531c53d14c52a962c5891f880a1ee21e9c3cd07a60f046d44425884a230463f83b31905230621283b7077a35aa3a0d0ff1a8a18bc6a0466f85624bb230bc045237a01a227dcd811afe18ec6c14183865a0ccc0c14425990235a41e48d70840b08146bd8d6f076635da102c2051ae20efc6b5420587720f2c6b440fd88be42da065c4910e8219bc3c68205019644fc61e40cb959208140eb866f0f1a36dc2af855b0e82032c07e854f09222a9427d8425083e1fb4980933b0d621ad481f86170bb2185448f8783228a459c24380f7069a350c5ef8beb17c22d445db8bbf09de0ca41de88c089f703f4337878d09f6157c0e04aa581fa19bc3c684fb0abe2dac0e044fb8a96470c85a84fb05c62a925b5c459093219bc3c6874101fa124421287ed26761ac435a903f0c2a247c3c1811f267a0b865b58f10840b19bc3c68db70f1e153c2a58491057608141708b9b06de0da40c38c449b6f1244167893709f53116337878f0abe0aec62281c085c30b8414c4c458f1a153c248930126762e6c14e4b6b88d24302552c0f3030d19be6fa8aa501961d0407e854f2042201c20f8b6b25da0abc337933b0e3238145cd82dd123e1e0c6db914500852dae07e80cb16d6153c81088071592107c2a58aa5213e1d042a68aa105ba311499d891f1522451408f90e50982121438c866922ce350c7ee4df5819603f41c988069b6f12342498c4d81ea03c40164c3da67640fa170c2cf05c20aec803829c954b032c07e85710366201a3a0cac91cd10eb60528e090353055c7de40d5970a192460340cb81fa15342a58491091a124c394839b03522e6c1d6815d0246049c08c875715de1d042b880d5019600b45528c3d00ba183c8d986b30cc211c43c192bb1d6d30f624882e3200a38141978370954b124430882dd0d651d0624887f70fd240bc35a82e1030e07021d6c729035203f41cd8491075a047c3a0903f0f062a9449bd01d0d691e0e16e82e106e11d060d483ad065e03f429b854b023e0d7c27d82e3030e0af43a085710fee07023a0c54b02a230f239fc5f9055e17f21d6c1a901fa0e6c3ab8729173612441d686550d661ac4167901d053a1d04171873f207d1d0689f85eb05751cfe24886550d621fa435982bd0cc212642a684c10ae205446fa8e48875b0d345cd8491075a40fc199832f06c613ec14e813d059e1e0c15d866f8f1e4aea1d6c60b248506a607e839b0a9a153c2a5878d0e1e1cfc388870d0e8215c495d815102ba19bc0d483ad023a02bc3c18db6923f0b7417091008f073d64038891e875b04f41b3900715420af462641a981fa1e34387857103661cfc36e839b0e52124416792df126e200c35982230f52440413b40fd95921e0c17a81a90a9e03f40ae866f02a2152c62682bd075a2a827acc48d092641d23c1c1a90f0603f40ae855d207a3d6439f87110e823eb496f8db79f1e3d347e283391b6d3d660d4854f01fa0574337855f0a963d6281ec1a90f06153c07e815d0cde157c2a5870d1eb32dac8108aa1057a3d62810d01d260220025b5c427100d06a63c180fd0cde157c95d871b0e1a17dc40381a902ba152c5b54e0d847e0ce40f44b6b9e5e3ef47c38fdb1eba3d140b7833916d536de7c78ff71fd212bc2f38db68f0703f433787831c1a13ea726c85f109138360ae815115920af47978df58a963f6c7ae904d1e8937ce2f5903e9bdf01140248ede989b3cdc7a68ff1209a3d92624c0fb005930f67278e4d1cf241347244b9b8662) (ReplayFast.packedGroup 6 0x3f72a25d4490f1a40faa24c56d0ae212e481f5447881e0682a22c08b009600fc54648c58096015c2444207840e2312a21c20b231e0c9a82ec01320b9510685884710c3950fe6028c070c5e3022a1ec435090e258aa1dc4910d2950e602a9068a86f015c545817120d150d6396872f00ae115aa15c2b10be60984963820b065a50aaa19c477026250baa18c2d502ea0282a17c697010d50aea1582d105aa476ca16c42104d60c9aa15d143013e0c84029817504b150a60919018a84f19ec1568692a84b1a5c97e82d505a22a2c21a804b011600f49ea9019151a04a493c940328471cb422b4697a5fa0b5454593b5009609b4134869700f6115422986e501fe43da34bc26904da4bf416a82d1151610d49da804b01162a3449d940308ae1cb42198696a4df012c01e901924de020aa10c691092215a2a0fc12b24d9507602393fca837059c0a554198cf60b3414d5113809600f4889541782c21e542c05415839a4742a09c26300fd50462e58498a81f012c56251d1853a474414c540d89a61bcaa05c177013d502602a9142a80f1c6c8ce54058dae1b9c2fe51db9506476aa01c72f01fe0dc2963c72d258d500633d829d2332487a9ffc6050d761e5c71746978096022c57e807b0d2d4f5608d9018a73f1aec3cb8c14a597012c8ee48a38f8a228a706c0371c193b0e18392ca91830b1c76144178fae105a1e9c3d31181492e01c924aa01b00d4806529582a64a52295c2b10a554e2623f911294b70dec52d537da1e24e2298ac5bd26f94bfe3e9939e81fb11a407e4d5b88b64c523a0cd5b0e81032e2e480caa5e70e2497f51d98df64bca02cc05923b14ebe15891d4a7570abc9ea511588fe44529cec3f7275d4c3627693aa91fb189c47e52a3807a4a8a95dc37b27393af601f92ba87db0fb475e524981ee4c32921c55124912436316890ca33319ec8cc4a638fea298a341c6832485147e07b851ea27f19f489f4a518e5e2942505c70d1415306e60c8bdd0fae306a072c0e504154ff622e9168a7f70144239910aa7f311c424e452b84da00fc2f9820b220a08340e581cf0d321e3c9fc801d0a554fe623c84810c4648d4335452b810a19b4339839b0c4614ac50145bb8b76127a9fbc47309394fd61fa82f0a5ef00fc13385f30932021433985ad0b8a4bdc1cd86db0ea94fce33d8694a7e30af484e53ef84ce021a9f6c88f0b014fae3db86b4a7d31c6c2fc49d993b21ac29c9c03f27254f9e2398af2a7cb176432c90a8a7c716c42b553e188ee4652006c83700194f7e42d913b050d49f62a5927ca7bb167c263857ea7b716b424f4ac5807a2b129ecc12322a1442e01f910aa07300f40259038a7af100417553d5807e099c0e685f3041920560258814a7a704c424153d1807a41229e7c0a51c130b0c70453cd90be21ba82cc04520b14f2e064802ca793155c24b53c789aa11d48d9529180ae4a4228ac4c30a294f16022924c95bb10dc56e5255808a4954806528d82a64a329e1c6810535493e0a9924ea7831c3c3a853bfa27a20629dec00903c919fe35986b7080a19fc2c587b6a77719ec14c53b9847a011401980691032440c91c53b7894a13829dac04b229d4ece0e4928aa76311fc24e53af835a35da97bc52515dd225614683fb11390e961f68761074a22543cd4a5ba73a296c4945189886a016c8c4508b859e422a451c75d11464bda9d6c08d1331414e829816f20fd1df637f875f0ef94eae2bb88dea7531c7406b9274836b033c0da48fd84361a7c47e41978926065c0d68594a74f0e1439b53a5a31624829d1c4bb0ad1064e24a808d0116064c176411181d604429d0c3070fc23ee2965c37d0c921bf43f092caa73f1bdc3248736882f0e0437b83b90ebe228c20b539d8dfa0cf29cdc38927331c5c8ce53978fee0e5450153958e663fda807c0cf02bd402e046808b201e40441d0900a9eb31bf47ac539384be08329c8c70b0ea14e3e20187b88f3b1d743ce538d87f60eaa9c5c3fb0d694e260118011246a454c1074a5989de15fa0d7c1af14b129265248a6aa70f05bc4f64a4994920f2c53f525d8be61a4277cd13b05093b1613083268eff1dfc488c8e312213b0e92e9190858b022c798808d1f3a3d7c1628fbe9d7b1d843ce4e9f88e2310a4d9c71113652a7e1fb842c8b1f062488c858e940f0e3c1a649b3871e1d5a4d8c38f0e2246724c2cef90225254624a893d85621a52296c7b70d610dfe24a808d071607d415c919d0e361c5c34842c59366124c04683a112b208e4568852d140e45c41fd898512ba26044d8894512a21c8c16287c502de0b1c7618e9f1d8a2a7c75e42c5927a0dfc04683b912b208e4503917107f626144d8894512a21f1407482bf0589036638e80d9153526ce7ec9387019e035c4d993891ee926ce4d9808b03124e1c06780d702fe124c2d6856a93674e1c067808b1ebe4e2c7988163136605547df538b9eea4e1c06b80cf2713124c2e3856aa70f3d7c0468f9d1e8e0e341a68fbf0dae0e840ab83af138206d60af81b5019e124c1c6834d25e21c742b45385886a10dc6b7538392de25b401653818fd2280a4cec3950fe226724d0c03d13414dfe11582f0a6fb1eac0bc8594a6f7448c02489eb22d14de641788daa6ef283c87a807ea56b025495a830e922b0aa448a53758392446a9b9c51d22f5029e05380e90291))))) (q (q (q (ReplayFast.packedGroup 6 0x41a28efd51d056249a4241944325f92c869da9543059a477c8fa82ad241210cc7ee8fe11f9618145cf48cd807212bc2638b21087920ee01c810b095e131c2cf80c50a2620ec46655439f0e012c04d816116160af47ae8f731e8a3e6c8dc9037236950be23b942eaa834d94043553f9f8605547bc54c7956e2c2c16a93db298e127ca9b803d203209a418a92252a7e158c070553da4da097c15880f32a5a0c9a95cc04b286249b401f94f1220147ae2a2854d09d1479621385cf038a47948f585332571510e12f953d288600fc93682d1090650d454580f329f14a8e134804b097654fc951809b030204ac01e854b0b5612ec55394bb15f954fea0393990d3154f6158803f29e249b416a82d124de4f5409485f3258e0dc2a9dc5c10f1e200aa9cc4bb25b154de0798180aa6b17f438d8719183d54ce02580a1035a0c72a98c315172d2c8645388b308851b7e36f8b20aa5f057c2b8552d872604eaa95c4b7015a0372a94c43301c94cae313932aa7c301449f05527808a48f2a71c25f1de6082c8a8833529c527be2a589eeaa4b09741288370931712ec4c5552380a211cc22949f98b7e27e2a90c36b06b204eaa8fd13b236954761589442aa37001c90c406183c2001c03080baa88709842f994432099546618f950d86b25432a8bc05108e62b12a8ac05108ee02145198548a5c34b848e8547f82c651fa8d6c0210022038c8d680dcaa2730ec2444d8f8a12140c6c755118d321a4c8948327064219dc9cb950fa16219aaa86c35705e54836922856f0f124832a85d227015a4b6aa84c36d05e54d860e49360a7c7152c0ae93e2aa0f1e3c2e48802a63712442b750638246418c98d5049807a4122a82d33929ed540e2f29426a5b7236496d550188f2114aa7fc7850de547268e48446a9fb05bc99354fb8f2e15f2930c03d0106498404354f9a9e20c8419383f522c635daa7bc37105a60c94a77c3f90d694d66240935885a70b4ca7754bb866652eaa7ac47d221553ce39687290ce149bea12926ea9e30cb41988208a6c711cc9b154ef85ae0dc2a76d1090d3e4caaa75c243256d53a624e849f0b7e1222a57c32d295d4f4e1678ab2a66b043c5024efb859e3bea968c5af22e9476e3fa92348fa31e5480487cb0fa22ffa85dc46b1e293c5e03f93d301053c2ea0582d50b6e05dca5492bf00aa3c2a5f8c38517e13c2e09991db08424b42784d0bb1e16119c22e8f089e1742ec78b845b1e1542ee235846908be42ea8d9c60f23664cd435889d909c61ba43db54e78e3649d2341c60d0d054d3612f934ca9cb381426f8456a9c704140625063a0c64542502c0451409538639586b6a9234a0c832536f824e057425d9491298541260ae9048a183048c04450b98dd21302483c449120d184e309866aa16f42e4233845d216d42e6860845b21712016394872b10091d3640388030e9a1ea4702845326de1152a6fc70f0a6e17eaa6ec3cb172117462e884a0a9b711fc25054d9905222dc99254d788f24d8a8c2c123230917d62fa87170415535616b87a90d6d311e114930e897b10d461d86b525d2153c623412d825a12f42a454d38ad226b625c89aca74716fc9d154d18b8a1262932c5ad24c9533e332848aa93b012ca4c803f245e10d4a1a94452939519e2cf9466833b13b40ce4b07892212ac58354cd87423be2a65c04b293248b249dc477127553261fd828d05d5531e0558180a98b17042a454c38b8612ec2b854c182ba15c20dfc1270b8605742b881bf2736037aa5fc0ab09d1528e09384bb29454d0e1229342a97b10e40e7802ca9770cb407054b985c60282a5bc22b0c4146561189194a96b24ac3cd54b3825612ec2a454b182ba037a342c685053152be1c48370a20f00fc88342e185c2119c2358f0ea95b015c22a94aba5fa08ac9944815807e2052573c5b10a962b9a983c3a1260d1abe357866aa9531cbc3958596a94f07d406f417588aa2a2c309817502e2096c8808086a94b463c10754a382ba0372a50c7ed05dd527e9d4834d0e2e15c2a4ec08b086a4bf4545817515064c3c115949b94a2115aa4cc03f025e504aa4bc3f5085552563948546a9271ca42a25491a732037a57cc15502120ce457c548f881a4222822c10f02124112927c4af249d515e0859456a91b17042b6548587f21ee225ac4b529094da63c3878d26d11dc63b883aea917059c2c054898c32115aa43c1550742506aa42c0ad2485520e3a5866aa903073c2f1547f8742052aa3ec40b28ed513e160944ea8f712ec2e0944b0ad54ace2a592b2a8f31eb43ba547785820a9418751ff8bae47fc30450e1807e1204870547582ce4a52a39c36706d60baaa38c32d0662083a29ac53b0a6a15a2a37c32d06621b7437785f9041d51b601e811b01560372a35c3650301098e131825306e146562409194a8d30b8c8a15467898e4312a32c0f306e10b7e01680ab05bd518e08d80ab02052c0e0b38b02a89f0a94a275455807e098ca2a5461804e0822581c1551605517e17390faa8bb0b8c5854f0794a200b207ec0fd1ab63c1aa2dc00b0185516620885a10341084e12a8212a8af05640d2545586860822a29cfbd28a30a940aa83a1260e40dca0d50c582ce15fa789cf1308d24312a27c40b07420c3c77c8876a89b1e5c6f353d78b825122994ca8b27ae4bf2788d3292172117c788533da67a) (ReplayFast.packedGroup 6 0x35ce0908f731dc23d146b992891fb935ce006843f0d3635cc7ef4e65871a527a6dfc5ab09a24b5a6b9c261056217cc826820b0d261c5c8c7834d0cee0c7c1c7950e801b3e1c736800c91eb1e3ca1048bb854e3b6244cc5c10f1e50849648690901b1e3c34c465182ce49ac94643dd82ce111219bc4c71a821e5c45c88d50af909ae05283a1101621bc9b641e7aa3e216a0f2c2a726c1003600680a91a5d03b622f85e70c0a090c971941c81533f7c7b9845f007610fc09080a9090e3f742f38605048650747e388bb020a043c4078fd90c9e194425d86bb0e6253147f140a99f7a117c21f812104d63e6c95180a91eba3bbc1d0936d10de21c445b884b2632052ca0d84c302c23f6c967854b0b56166424283b11ae502a67de826b1f3607249518e691cd6399c023845f00760f742f285eb0be240fc7ae8eef07424db4437887110be22ac45b880b1096079c0f2843d088e4c6405180ed0152052c19d8337046a12b430384c302ca203425588f50eb61bca1eed2a31f363ef421f81211eba3bbc1d0936d10de21c445b884b088e4c640a5941b0c06130c0b08fdb259e152c2d585af0b3212147f183b10cda103c18d8dbe801b34bc7ef8f731f7a011c01d83dd03923d14084800d014a3d72006c00d15050f767de804708be3d147cd815906723994156867b073a1a543bb878f247a3f8c40d840f11320f72697c1211dc109ae1668e65055a19ec19183f306421a541358d2ea033002c1444fc788ca011c121934522d1091e1c282469f4b1c5c1a748f98d4e23dc47c886d116e47cc1414f3f909e4a32744c7970b3a131c2c14e65855a5062432c64f10ca23ca72dd0370299395e3998e1a909f431442788da964b11845924e518d761a9a727c461246521d643a91b49b2b18fc0f04b25898e4f748e68442950700dc0ac833901750b5607b84e685a30ce40f3412185aa0b4412f803d02422c94a378e8515052c96168926908fe3652585c59f1c252a0e16a804b20324f54094906885a34ed454182d5284a4ed4025803d1b2a4e2458582d10c4204840a08f8f1fa62c947fb4e13898e059c862815511a2234c42388b72a36052216ac04b1c2650c409082d524da2c2c1688e831d0a4402709cd950242012c16a94f5156e05847a68f7b1fd24a547b242d585aa04847c74e11a06e051a6cac1211fbd301624f80f30b5a0602592c6050bce3012541c1211ff90b560908fdf1e9a41044fc8fff1fd24c0c2578b0b05aa0b4401d81211ef64ec408585a31fee2a0c2f3873322b210f2562cac51fa2119c7e64ac588ba116c7f34a8382423a0c7428ff708ce11747f48fd324ee50ba090c12115062b147c38e6d24da097c15892b905a254ca562d30302412a0e090930303ae012c0908a83284a2b14a14826904da4dbc2414a839b2a095c1348121164a04c47368e690b864cb45418319038536560258121286248bc9da8b0b05a22c94a198925026246a431091e50f723f844928fc6964b2c2c15e92cb00763d147cd8fd91eba4a8c7de84af014a46d419c8157164a21ba6a5ce511c9e0dc2590c2cd24111a5e72d8e5906e104d63cb8e18824304d434b8d9516160b449da8135284a1a5c9d88621093a11f472b82d50096026c09082a120324f5459081291d1249e488994030e5239d473286051a96131c9ed8e7c9a97352c70886491c251a5e72b90390d2d395e09a81d7298e510a34bd1f5026b1a5c025809b02c2395c09a849d08fa3cf47b48f89252a3d5272bc69720721a5c58582d505a204841508b211f0e39b4936927723bd2c8672b88d7807e53c234bc69727b6510a41dcf99054e3eea34bd41f00964ed4a989353093a116446b93b50096507ca989353093a127c4ba847d0b362c2c34b827b0136058415e92cb1076048246bd2cb0242235c22c849d2545235ea0f804b0136058458582d1057a4b2c09082a1276a54c49a9849f093a11f4193859b08e643b4310883b9f4a20ec7e78fe51fde3fd430287330d7638b241dcb2111ae23fc83282a71ed63cfc7ce8f990672056441d53539ee63f847ee8fdb1fc6168435d9352aa634b2c09090412545510e96592a3024141967e48fc30d7641927e3cfdd1fb63f2c9ff8fe29f4b3e941538fc6a83f4b2c09093b125473e6c937c2a71f7949ae42388d10b0140e612f8f869a5f1e3c2164121824240e46978d9584be531a697d03916160b449da8121284a4ec4310901927aa04a488994c727aa3a2401e9425056253c493587291cca18146cb8d2f0c923652889c04b1cfe3a04834503982422c2c16a91132072507c93783152545444e5859113284a510c93784832a61510e13691f5a7aa47d2744cb0b05aa4ed47448e8724f147d658582d51cda39a493c5113a84a1164889933c919b00ec7c34121919a116424e8120a2af20dc4304f9188b63f2a466d3b502422c2c55b93b1093a0af416682d105aa05842398621026a127c2cd849d08fa11cc82093db0f7223347f58f911efa3d3c7f98fd51ff2042c25784c70076179c2899157087923364668f8d1f0a3e4c9ff8f8a919b233479f8f49236a2c8446a8870919b47d48da8f9d1f323e7c7d085e7119947d601d886f10e222ac46a8b211fca3fbc25785e708792c862c087971fda3dfc9ee8fd6826b127423e953d156d04860258b2124da00fc12f82b129e2477c09081351cda)) (q (ReplayFast.packedGroup 6 0x15e42bb8cd698bf318462f857518cd5666a6095978ed24c02871c22f21c6186478b5595889213922d2c90f1232462c46e88df0b4a2dc2ac9c3850a6156460d981b91cc9563e1c6834d026e1c6c9c95179839607348bc558d840e501aa0cc38d065a0dc457e9419044208749e5c0d3279555d61109574ab171d2c33852a582624a92954c05102624aa2ac4c6bb0e6638caac3c45b21fd56160b593b2ab0712ec9f155818cf60abc0e6957fa5c21a52abec675013a0b648f99331013e1ad487c8690aaf71d44878870b0d2155e60b5929e8d6f293435b53c3859e4f0a97cc76925f21e4aabbc1f52aa1044627e8110aaeb0874016554b8bba00b286dc6f90c761cda3cfc7f72a96436c5b187cd16b9169e48c88dd0b4d0fbe35087c707de1cdc495879eaae733342828ce4aae31dac3d9535984ce4d62178c21f05e144ce0459132aadf1724ab6c78f0ae155ae3d584010b291dfe545809b00a6139a37ec6fd0efe24a214dc67b053553fea7f92290f1617c434c54ff8d261a542f885eb29fd07a6019806483c707a400281e2a3a31dcc8e850d38b96434a9b0d487109a21cc9b05569886a1222ab1c63f2ac553ae1ca8756a21b00cca7550eba21a127a835d0eb0649414e3198d569aab05ac0b1906a9aa7354c8298d550c523562829c6430c6e387a6a9c6490c5e18ec6a95011a0a64042ab3c65d067d24ce34e8932a14b2944016844f0202139a499c79b0d8e2414499506f9f9241bc1d090a4aacb089c2f081d4aac707747c64f0d88823c32ab0c36506ae09c287ec2bf24720a8c87e555f82de185a8adc6bd22b505e60b9817904c555766b49536aab717542a4555987ee10aa8ebd1d70879555e052815701794c9622d9324aaab12e493e54158cf65052173c2e7014127a647589028efb1f6c1dc841513d21df2aa9c6e70dd213a41b58622aaa30e2c9cc554f865a0e2c1b8554d8cae478aaa5c7e9117d36a61ea83c31b513ab620a8ead125136b61da83cf078e36b2965c23d048a3e326f4c7951bd124ee965893a801b0624006412d8e9204b20dfc4bb037d51061159440a86f50d4a1b441787ca105a9bac2a326e954c62f7953099471c246514ae782f22b9aa61c15d2985518e0269462aa930ac482652ff870a4bfa97bc47f25ed45be402916e906700c4419528f80624a3a949c4912525551e3b584968b6716cc24f4d4188c63502aa2c46126f5550e0b19294934311dc4d045cd8b9a434aa9ec051220d4fbe24093eeaa6700cc11e8068a0cb17ac8325531839e1854a0f551f8f1e50ec9154abf8d7a2afaa8dc6b113b2406a9dfd11f08be4efaa88c4111f9140a68d0882520514b9604594690d020b8c00e801f092e4b9404f550f848a185a814c46b205153c61838b7aa85f007400a80829c630fd420081c29bd337a471894f1285d37a63e387cf0f8237a2a85c6ed15dd53d620082f0a9e31f843e587d71c69364e1b186f109c536467fb85e71f1d35fe6c88d7f0c6a364a8a6c9f722994dae9b58092a98f05ac502491f8b421e5c5b8891f18055316356822b1be548ae3c7922aa91b1e3ca46549fa30e05749a9939b29854c8ea028690a39f21f418751758e1e1d5a77cc5bd22e9225e2c2849e9113012c05043db87423be444b83da90a3089c2f0861e85bf022c0e682de82b7131c8e79322822f045c0ad8851111141fe0b084c30b2e15dc83f52678a7a48d207bc52901ee112409f92670c3e01cc03c82270059510e1ca870d28671fec3aa4cd9837235dc21783f50641328e1bc80b7068110961b4835f244d0f4e6798cef0f92336207ac42507a603d464c83b5193503d61e383bb194503ce07980f5013550be3df8bdaa84b1f44601541f8cee178aa0cc36b06b204f228ec51d0a66114aa01d1430802026a92fc03f24be02129eec78f25d903ee25480fb015d4f562df849ea7a72e245c082ff16f94ed61fc937187e61dd29b6c05708a94d4e0ae8127268b12ec06f50fda1fa46d2898c03d22614cb615882610be6082a98fc4c10ad14b8e0049116a597022c1988333086a4dc2964c67525d1446e4ac8955076625725c3c62f0c922e1a030c00900c12afe88d82c1157e0c3295cc7bb0ff94a8e1b0835f06aa0d8c34b82a51cc14a762a5856ea5130cc4197931ea4f3102c4af526d865e0cb4935cbb5177a0efc5ed526990be078291ec1c905a300dc168523386620cbc9e948d78562235a8fac331065e0ab498f48d784be235a8f9c2d90cea1aca8d7c331066610d48d751e5997e0efc65151df8a7604ea8acc53b027d451e06e838d01c5444e91387910d3141a68e190faa0cb17c490b5039863e0d641b2842c9e0f015c21a808b091636049a88f068a2b180c31b851508ad3f1e07f84e29ccf4a7405e4df38bbe18726b9c00d1ee534be44c953915c317c46f9400d801a34ba352c27b268e10cc10645f5854e46d2054c605283a1aec3cb86a4801b00340548fdf228e3e6a054c5f51ae639b405445f59f7a399c01a845f008e35cc21f812101163f7c7368e691eba3bbc1d085f51fb62b842428fd9021e019c40c88b3283a111c7ee860304c217cc33645f59cd239b47ef845f2836212445b941d263235047ee84c31fb2098482685f30bea12eca854e6b84c217cca884ae18a9612ec25a927d0f222b82733cd731fbe39b415880a981523e1a135c1c904d5) (q (ReplayFast.packedGroup 6 0x6e42508cdc884b0e348ce8425198a04fc66f8671249214f42a0467184c219cc33882031b2d15061c6919d27522844966857104c253cc09f8b6b065a15043a5939d1aee1e4c1b283f907ea153ca7b85910f3e2fd67778fbc96e3300c5fa857b16e11e7e2a08c5f16ba2d8c5a48b570d421e7a14bc2ab052d337e1c68cc5027e2dac66ec0d51fb933161c6834d1422467406a93a919be1494662838d069a28448ce93a919be109412f8cdd071a467412f834d0192034c2fc86e1297a0c8411494f899bf0e340958d5904be337c3388d9797160c826acc755272e1fec2b84cdf84be53cc196820324c219cc20e8754884b0e341a68685019228448ce93a9065a0ac42128cdf027d1496a9f8f62884b356434c88d90f1e15ac6bb8525095610926acc5ef1ab235dc1b4903f23f214949064d59a8f61e3c2e08ceb8e521cac3fe4cdf871a46748cc82b10242097c190910b07ea08a46bb93dd05e53376a179392998f17cc3394cc584062d4263bccc5078632bc6488c7718d533166348c7d191a31de10b917898eb33c467a87c719f10f4e1e98c750fb21f0466f4c7599ea1f7c66e4b07960e1ad23a0c3a102c6316206ad3a90c4a03544d987110baa14f4508864b8fee15c2318c631198e31b44e386332b323312318c63113be31dcacc863919d518c63258631136e566463a464d999232941e18c848c5718ac94d87410c6a19346ac4c0f8c3219d40c786b4981330246078c750c5e31da607c649267d302663c8cef0c6633b25d8c3f702f929fe2cb8c5f1fe9220e0938123091519164418a3114fe0f044f2427ba952317c73e427780e62fda128c4ab0eea1bca0c7c72b07f252ba06ac64504ee0944190818f0406035413d4b87819252f49e584350c3d191613d8251171619143248637181919165c38b8884f7094413d8b8b0c8a354a5c5c3f50e5a08aca57464584f60944312838d065a19145c58c110c66303a322c72d05a6439a315d29b0e8238b431c8d6084f71a145e2827b0c562e8c322827f1761191613d864516bd2fde0dc91588c8b1a1413b827b0c560a5c1e08f968c5709440c782770c4a0e3419681f104060ac44b88aff19ca350c6a9872d0c5656649e5844d0c3e188433e94f68c57063c3428dd1231e38ac1e28fc484f7063c508871b181109460c7827703fa302413b825f04a207f40f6818f04f6301c1c6813712e21894323897317ca4f2c2268d5e84f709dc0fe818f287d094613b81fd031e0e34196841b21ee50fa0c7c277071a0cb4322825f04a2063c0dc841b21ee553c31586d5069a049c3128b84831f191418d8685063209dc0f6825103f6097c1c68137027e0324067827b25fa365c29d852917ee553c395817d031d2fde1fb83f9031f374c5af8ba317fe2fdc5bb8bc5031e0f0483f4dd3886a18a431d897922e630326cbcd970c8218ec5f44d9797d618f4608427b871a0c64312832d1abe18ac87b827b067e0fe433e86b49abf0e3409f853b134519163228d5f0bca09dc6e981f1062e354c3968df91b2e4f2cacc8073089a52bc02e83f7013d37e62f2930121dd365e6cb838d069a1b6431285e51ba6354c09d8645026e11dc30f83651abe37e26e9cd9704ee374c00a80412b1d374e13b85e5041a072c6cb8dd31aee0da4a7c4e1f9f8a3d940aa8f7a9bf740fc2b54dd38bca0cb48b1872d1aa519163228dd29bf309dc1c681f10402354c39694af045a56646e7802c9bef0e34196834d027a1b5488081cb2725191632286411715374e5f586431705373e1a686db015d365e2f28d43036606e43128d391cc9357e2f28277275200440118493036a08341588d431aa6357c8c7856e9abf1cb40da8495092609dc31293a9071a0cb41a38d390ad615bc3fc8d770f260d9437394f70c3934e60dc8ce1824e048c5c2c49f091509de9d4939b04ee4d94067884089f7278432189b484ef0e348ce86d90daa4d94067939b1362501c3128685065a374ca57916307f213ec1508277170a187c30e8435278655949e5844d1a852e1669c8b851b9e33847108e231c4a0f046aec7bf1f912e165c28c089a7334e47e48d5d0c5a4d9a6aecc0f0c8635743df8d5e84ef0e348ce86d926ca26c4a03862504ee567403e8d7f8c5635fc6cb8e1f0c8e38826cbc6350c62389a6bfcdfb1bee18bc6fc462b8c562f9c31e86411c5913ee1fc838d233a1b644d8940726ca1894ad0831b04ee01f427d959d1afe18ac3208d96ab3b0e3413b80712152187c77d84352b3956869b283f9071a467436c89b1280e18946a9861f0c3a10d46a18efb089a5676ab293ca9ba70e349b280cf0192034c9cd89b1280e4ea4ace95752b32354a654cca9195e1f246594d399a720f0c1ec8c6b0c8632ba69ccd39078231ec3218cf49a73374c3168d38970b18dc5c2559f88ae121a644cce719560f0c6445599844e5662acec48d0add4c06321863b143143be50e8b170c7e2bfa829c2b90641354e6a990ef1c4e414c71046858d0a0e348ce86d72601566e1c6832d086a38149e554c183725302accc22d279545e612386f722f1564637f86a323fd45e655c873499af0e141f746df939e26dc4e589e713c61c04277824c8d0b0fcc8b886df071a0fcc66b842922f20aac164868526011b7e1c683f30dbe4c0266bd3a903725664ac84cd3898e25aa62fcc5f19ae334c2bd8cde99af) (ReplayFast.packedGroup 6 0x311c1e192c71d55028627589cb270a273c27784ed13c650cc4e9409983ae01e466f837f036a035417a93a9026604dc29d812b093e026421a813d04c2121a04cc0a1273a01e409b812701922ec40da853b093e022c04c812b0a520e341968cdd279656340f681cb22c64b1c24340a1813201e409b8127036a14a429d81330e62075c0648cdf06fe035417a868527520cb4050813d0a820a5c23d8fbd040e26f49e581cb031e317c2cb8f611f3e39f41d0916319523fd2103cb8b0cd62504103429780f202649d482f501aa0dfc66f81d702661a1409b8127014204f41f882968a8302340e693ca87e30fd403c80c901a6337c1bf80d5071a15041fa836d12824c3a14bd3a905ea03541bf8cdf03ae04cc34281b500f204dc0938099014204f4294853b0e6226f49e581cb031e317c2cb8fee81430c6413082970142356204cc079026e04ac0938cdf06fe06d406a868501320c6413082971ef2357c02b8bb10e823f0a04cc1330e62075c66f837f01aa0bd49d480990bda3bca13dd2c71d91026603c8137024e06d4294853b01a6337c1bf838d25420fc411494f9031e09ec04c8bb087e34ea406a837f19be075c099873105ea2d4209bc1330e62075c03c80c901a6337c1bf81b501aa0bd49d4838d058a04dc0f992a103fa04f4016827700e604fc593841b16a20b1406480d30452311c0c7872f2952317c75f413d936e272c30986fb17162fc410c89da826f0b14099873103ae01e40698cdf06fe06d406a82f527520e3419683f1027a1b3409b83f516a11b36130807d03da55a49e5413d80e63bcc09f841b02790fc6162873103ae032406982f5071a0c6c18b81f107e2184c0168073027e1b3420d94ae8d9b032406991892b3219ac2444613937e26dc39d89ca826701e41a380d3036a0e34196813307fe1ca44d986610cce1d5432d842722c604fc0e5867100e608be18b822e87ff337c1bf8b5e87e34b1c760413d84c23b04a9241378ce239d4a57413380f2337c1bf81b501aa1a149d4838d0a7614a4093853f19b633546678caf0266063c67b8575026e1b343828ce5254207f46468c79027a35dca5787bd0e5a0fb46778ced12621a7410c88eb0c1104f666d8cd519ee15d465783f707ea165c14b8c9504fe3e7a09bccdf06fe06d429f853b19b614a466a8133031e33dc2ba93a9199e02c409b83f71af6319209bc37f0d0a337c0da853f195e04cc0c78cf70a76336c2948cd50aea4ea46678127016235dc3de83ed07e224ba099c37f0d0a337c0da853f195e278c4f093a9199e14a466a853b19b6049c0588365039635dc9e587bd00aa2ec463280ef261a15dc463893507da33dc3f68cf50e020ffa03cccdf06fe06d406a82f50d0a4ea41c6832d26ca0d348c781d70daa1bd4388807917ee04dc09e841b035a109c27585290266549410a8613139a31bc67a8c6519aa323466d8caf0ebe4c341e193a50f0131be5f88c6b18f631a463883c30faa3f224e6cccb199e31bc66887d522f126f64e489e1136a1cec4de4079871a0d3436d80af0e361c4436a81b519be463c9b2837f01aa0bd434293a9065a017c03e807900e64d346b9841b026237dc880831703e208548bf95950dbe00b44e489e1139a13bc1624d73824204ec5d884811ab33f0c3a08f7899bf06cc8074cdd865a50d402b8cdd08ad184e0eb82f50bdb0c5c5a8437f8bda184c1bf81b501aa14940dc841b19be034c0648123024e55a47408c47871a52bca0c8c470641337e0a88e6491070e3473281b923bd19c60e5820c8bdb0e344418671280e17b42f98e8499b312342b545ed871a220c338871b069a501c2f681f30c260dfc0a893a9065a40fc19083f5295e08a49e58add0ad615bc3c38cd8910705440da93a9071a0984aa8826d17ee15c2338c613036a0e3419692c70ce219ac38889b10a7e039491a81cb22c519c66cb861382a206d49d4838d063619c40dc841b25424c0c73285711106049c0919397258e121430994ae8ce305449d486710ade1234338831b06fe05440da80d527520e3419685710a9614ec5fb827702764f2c064852503e24454ac692c71362174c66e866a8ce305441c6939903e2080433882b10406463c38b831b06fe03549d4832d0a4a4b1c2b592cd091a1d9c81f87930bc63376acc91628ce3463c1bf81b501aa0e3429d8bf704ee1fe49e5939d1aee12349c283f90b3214949c485d286ff05440da80d527520e3404580190022124c338837f19ba06e429d8bf7176214949c4856f0e2e4e6453187f904060ac46bb85d30cd61e4c1fc85990dd2565266ec49302a24ea42b54671892605449d4856f071a4ea40da84930ce22fdc3fc807d19b119c60a8856a884b3bf41d08f02836b10949d481b5092615ac06a8425275206d44a08493071a06e4292856f2732298c3384cc597460f045e24ca7842e2fc25a8cb4516a62d245af873b842e091c1c286fb0e75237e7be8d731ee11d0679a8f630e823e822a0ce81295d109606a93a9071a109438b87110e3615049b280cf11be2d42643cb47169a0f0c5b04b6b990e329c1e18cd0922324443bd48df8ae206e4292867304da04fc5b58bf487b30f645e383c117490f661ec83c517251e7e2bd88de8a83109438d83470e224ea406a86710a8239940dc852516a115060d9815e884b0e348ce8425069a049c21392350ce2)))) (q (q (ReplayFast.packedGroup 6 0x1e434293a9071a0f8c0dc853b04ee03da1a3c4fb12e103de1a380d3071a0cb412894bd005610cc07b8b0687c71ff4670842e83e74ea403c827b19be01cc1c69399231e14a4103871702da07cc069862503da459c038807d025635fc04c8b8683e7081c117827b19be01cc38b838d273201e4294816d07c60fdc0c783ed16bd05b631281fd18122b4c2ec861d181e1802039c38d00f201cc38b918f03e605b41f1ccdf04f64ea4164cb530df62d7a0f9c7f703e505b603c80730a520f8c66f827b045e0fdc0c7868527522d5c1648b4d02da2d4a294c1b90ff210ba1f1c27b19be2d7a1d3cb4d05922d4c5af816d858a2d8a039c07319be15020b4c94104a101ce0398cdf04f608bc1fb8207031e01e434281b9085e1ef43fd8b49071a4ea41f192a10a5205b46558c6319d233346718ce5144213b44988169122631cc39a81f52ae6558403e8cc282db15dc5ae41698ebe0cac3908217070a4e9c4878893125a26443ce92fb02d205b482882c1074d15de1c693a907c64a8429485e119661d742bb45e18ebe2d8c2bbc6ff144224bc471877a8a5332c467c8c9719a2339c6788cf50ec21c14350879b1262244c98b93a709d6141463d813f00fa3322039c07900e6179429486991f6914a6342820704f6337c03985770a52178417c85ec858b14043e482c48bdb33c41e18cac8bc309ec66f8b468aef179434c8fc483e710bc093875480e7337c13d8073071a2d64a038fc50be63f0a039ccdf04f61a149d4838d19121c6c1a694c1071a501c38d834d03fa07cc66f8079085e01cc3fd8541a75215c224dc53f0cc226ca039c079085e075c9d4868504f6337c5b58645045e0da4103818f071a13b424d84eb027e09442a080730a0a19322a0ccaf19ea0f0c646449b8a52150467a8c7b0936323a2a0c7bd18ee150463482fd191515061e182f718d514a66488c97078631f2276c6fb0e0233d224dc2f7194d0ffe1c291d887e319249d343ed96922d8c1648b5d168a2d6431d8cd687a72d645af864316890dfe7e28fb5054a3e8a164cb57168615e45b142c58e6a24ac1f6427b871a4ea403c827b037210bc3fc81512636387c8f682b9a5421a5213dc15100f24ea413d842f0ae21e3c70f4251868e0324069832d279652f4246848f270a094213dc1511cca01e4103822f06d20fdc20f827a852f2dc414b8b790aea2dba13dc15127520e3419685710e2e4e6413d81cf1bf509ee9d4809f024e048c13d8af4852f15dc2bc8bf884f70e340a893a90ae24e640eb871719b24b3491a832d09261d9c2a6903f27961e4c90d85e300ba1134306849b04f2350c1708be1175a2fa45c18bdf17d60bf4280873a845f0e3403c8429295e06cc0dc842b275215c43c78e84840f063c03c868527520e341fa8b8b085206e40d9820705d64b34358420787ea52bc36a919d085246640ead3031fbd06d604d82e8827b0e349b2919d27961b640ea41378bc210cc23a862282670fdc0c040d587ea08a4a5740a1871a03246e7409993c204dc1624079871a02648ce86db0daa01e49d49407273626c406480d319be0dfc0da80d505ea1a1419680a1084e458c10a8133027e017c090807d00e62ec4103813d29ae19ac6b78b8b044e1b7c82993cb092a1a42103c08d059207449ae829e827b04846ac4133871a02648ce86d5065a02848b1841d0dae01e49cd89b1036a14ec294812b0ffa04cc09e87bb032e43ac243419780b6522209ec079071a02648ce86d50db2028420e832d22c604cc9cd89b1036a14ec3fe87a70a5228e409e812b032e566c4d14197803a127cacf413d844e566c30d4133814202649cd89b1036a14ec3fe852909d60e348ce86d5065a458c20e86d7280e01e466f837f01aa0bd434293a904b2520c5c582270c221eec51c9599091e275c4f1813d136e1a4414f81db057226ea050c07901324e6c4d88cdf06fe06d49ce80a10a7614a40938d7707f20f4c53f40a1a73a0e3404c919d0db601e49d4939b1362034c66f837f036a035405082070266065c20d8d6900fa3fec23f94d71ade29fc94e85d2832f0dfc66f809913624e6c05081b5040e04cc9ce838d233a1b6c36a8079280e03240698d77295e06e40918a7f270a56548518197170a55d43354207871a02648ce86d70daa01e4a0389b1036a0cb41fc818f0f6a35dc69c8259228104ce63a87d30f7e33ca050c09913620ffa04cc37f19be02642758133246a081c0508b5e840f337c1bf93a916a5028604c850101420dfc66f8b56814302642758133246a0e349d4837f19be01e41a380a1036a06e45fb827700fa250413d93ca82670e349d4837f19be01e41a38099014213ac0eb80c901a606d406a82f5084e04fc02f807d00e6081c099822f0ff209ec01689b513ba27941c292ff1572093a13dc0d3275207c40e594f90e5e2d52117c079013204cc1c693a906fe337c1a380a1036a13ac213813f00e603240908bb100fa03541968137279656340e5818f22c61cbca548c5f04f504de4e4850113a104ce0da80d309d60e34213813f00fa01cc10393a906fe337c1a380a1026604da103c32d0e5226cc33091630cb6072c1178670826f0e341a380a1065a333c4f08cdb279613b40e58cd50e5e458a099c1b5071a109c09f807300fa107406480d319be0dfc06a86850ff61fe44f08caf19ea4f2cac681f1191a) (ReplayFast.packedGroup 6 0x21aa443c391063610a20efc63b03be296a421c38908511b1e34f88fd13d21b1a41ec28d07511b3e44388e50bd113362a5856c82230e1c3e480eb022213f441e88432316246c26686cf0e71274e702845693a31c3c2e849cf8042004406d4119823201c24e6c6b104561ad24e5cddb1c020ee46e349c990a2187c21c802c938f19d435849bf8f1e0ac444c8695287617dc91484b325b126f601d92b6937700ec3cf49b78e5e52524dac67526722b7481f9132934723e4899492b8ade4c6c246892a8b2f087c2cb493588ee18549a4492fa4562b8495e492b91f21a4208bc72f0e5a114205cc0b9022d2466a5d903f2a56481c2b748f98a9a124c83248e3887e18149a38e2c91bb0e241c8820e8f171e143c58adc85b7074416d93ba91271c5c1a6464d85461932441c23d00661902412c36506ae09e23f4c5a129f91e7e2f392b68b1b16347e3479d842e0bf41234781881a0aa418747418cea55ea2ffd3f90bfd1cee0288479010909c61c8821f04e11c865f1816f014a4a5a322c645266d1c1624d94628dbf136c22b46d5904e1b36423814a8aa3154424b46ab894e486a350c24516f91a5ea0182ea8d0b0b0c3cb86aa8ce3500c0c0461980b6186422a46518c0a193616088748c970b0447c4645904a024a320c045266e18d641291208c631e5c35f8e028c27014423b910a8c03127c24e82d925fa55f22ffc2b11cd50b7e02082de8bdb0ca41f4910f0aed17863f492ea89971bec277879f09961ce22e8c3950ea516a61ca87fb07a5169620091c08b2f1004a3245778e060f2c19e45338a664f0229bc70f073614dc3aa4541807a0202294c7ed085513ee07080410bf909461cd825089db1c44503449b820231221ffc7f708550fb6626807087c7239444343d38e1e14bc3aa411381d6128c05b84cf14aa044a1d3c70f26e50cdeab888bf0d290cc6312869b0f7a1aec3cb88bf1c0638bc31a86391c6628cc6b1422f8b3a0cc2110c221260639a2110c22100ea39741b0835f06aa0d8c09f822f1d06394c73891f5021e39641d38d4b066e0e8473043a7a7b639a219bc35506be0d8c1b08d4b1ca60cbc0c08e7902ce308a117c0751c6d088673491a7093a11bc03a94e883f718ec5f540759cd2397403a91f51d0501d619b869b27621b9437786dd03f617f403a82211afe39fa110c6dd06aa1d4ca08875680eb0e9c1af83370d360d8472e812105e64ec4372934b06aa0d8c03a807b1c9239fc34b82c7045e08821d3c3370d364ec437286ef0dba07ec2fe8355093a11f43ab8d531cfd0cde73493db066d07ee9d881fa868f116424e4337866e398c734805108e6114c4fc8d9283f7397446b825f03f50cde7438e69093a39741b1843f0dde0d841aa847f0c3e3a0c33a86b10d6641048db433188c60cda164c2c902d6059c74742c99d26058c74d428b82c62d0a13dc7970ca109de317897a84ab16c40bb8abc84a314f43aa422f8c0a398a110ca3d147e2a3210ec32d066644c2103c2c326d507ee01f946e83e7364c22b41ed86620cbc15e8ab31d220afc75341ad97760ecc5e341938eea2b720c7c36504e505b638d85fe82d30fe43db40f7a20620c206ac3f707ea2222069c49526b903267d7845b1f5502661fa930e80f31534057407786da50e2039cedb1f66090c7c1407180f20e340388365085206e40d9854100e201cc10e8221071a01e49d49399231e094c12a81fb01920d942148127036606e40b48435093e3c24a1e4073871a01e40388365085206cc0d681b908561a149d4832d00e602649cc918f0fda072c06980c9024e01dc9f18fb1052e05b49c2805b02d101de1b28429024e06b40d981cb08561fdc3f687bd037206241b680d5027a05a4702816d00ee03dc2cb407780ee049c16a8fc107823f9414592cd0f1e0a7c15b416d8ae60b5414b4169a33600b209ec97b12a60bf44a540d586ca0db4114819327064c3c9c2896712fe252c4b582970a0216941ff4099871a01e40388365085206cc0dc854080ef2dfc5e182fd175101ce1c6807900e20d9421481b327522d4c1c6807900e20d9421481b3037202643bb807700e610ac3de818909da2d5c5af85010e6a246446e85a8813301dc039807900e21a141c68365085206b421581b303724ea45b087ed16ae0b241d3407780e60e3403c807106ca10ac21481b3042a0db434293a90e2226c44ce87f7069a075c0e58123024e26cc04c813d2b36094406a807709362d845a48b6316b256445ad40778cda174495080fd00ed04f61b28019032645fa04cc12703960db4116816880e70e3403c807106ca10a431280730e2226cc093834c80e701cc1c6807900e20d9421481b307a501ce312838d00f201c41b28429036606e49d4871b069a048c09389b3013201ca07bc4e50aa21652039c625136618c460495692b3101c69d48cdf00e6189403885d50ff6192a038c07319be028413d807900e203da03bcc6d0c9a324c64282f71f5101c6312838d04e6459c03b807100fa07f40f6813d02da19044f189e1005905b64eb8971005904f64e289c7005903de0398cdf04f6081c1c680f70e3605b4a0340f784f6337c0398c0903e61894103818f00f21a141c68d43068e03dc9b2919d07c61b6413b861d0c3e10d46078aa1027903de13d8cdf00e60d1c6a18c09110607cc0398625014208bc1b48207031e)) (q (ReplayFast.packedGroup 6 0x123c540c3f529dd29f653e87d315012f7e24f853909392eee31b8976942737e45094a779e2e29da5d8c1b300fd0d461fa82ea849f0e54247848d133a4dc42154249849e0d441244bad953219845564b8b8056005c2f9820e970f10141774b858fae25fa5c1c35922b92c36291858709c12bde586863b15ed2dee313862d14312de6395876315b915de1ba857696e31efc4bf46378c6e252a5b7c70d0bf914fe29f807e96d7123c2468395276a10b254cca9916362c5c3eb8a9496b72d6c4bd4b2396462bb457887d315d12c8e5b58b1b0fbe2c8a5b5c7d90faa2c5a594cb6b0f9e1f6c5944b6b963e1f1458d4b618f9e261a54ccb61153a1f4c54c4b618fc21f6c5914b5b92fe1f4c4c1406980d2123c21c80251d163a347ff91fb0d292a3e2df94d2943b0cfc4bb43e387220f8a50ac4eb086e10d44bf850f09ea24fc6b7896a8c6f18dc4bf406996c225ec7f18a8f091e005c00f8069271212747fd847d145a2d6c5b586b3142a0c54317863314392dae21c8017003e10d419f861f00fe0d941158d770649285624786b3161a0c543248a1496b7007c7f1801716c201a49c4897b093a11f45168b5b02423cec0248ffb054210e421a90010c364ff43028fff116a2c3415682b110ba192431d8fa7137a3e4a034cb6112f63f8c21c801f086a3bb40348f3b2286026c8a7849f21622a945ab900080d32d6c023845f12f63f8c5b5881900d12dae2479103116644f4a76900080d3127c24e8a8f1efe00d491f80691fda11ec29c8ffb0c9225fa5b0cfc9151e3ee421792791efd2d6e21a8fd696b3088c3114b5792ee1a744c34b538e2e083a5a8c5f305652d369508690969320748064a6d8e3a0d3a527ca4f077e29b2509cafb1426192457f436d8e5a0da41b6872b05d21ae25a3c9570766256a5a2c95f13060f2c4ab4b078bce426255ec6250906258a547d3031fc529ee21a8a779e2250f253ac2450c8128b600b801f26ed080638985f883e307c4100802c93830d6c516484f80a254022a8d1e507660f2c65844fb8b6246121a3c5f3068e12ae9818fdc868f17cc1a38689095617bc2fb87891f863d2c7bc81591d0239fc81195811f423d8c0af83af074227021a3c5f31fba17cc7e184ab1e963de401c85e509f6166c2df85c51fce3fec257840f068e10f4456885928ad13ee2f98e810bde17dc73f903f0956057c2b644ab8be63a0473f85ef0bee13ec7f3903f109e3f445628a751ec612ac2b6815d1f863de42a88b0b1fdd154625585f31d0217dc73f85ef207e29d42b484b7245224f490d856d02ba13ec2a887a30e7e2af41d487748aa33de47e18fb308163f9c7fd90f1085e168c4fe8a8f092d12ae2f98e7f1d022c1c53a8f6309f6213c5628fd10bde17dc81f8fe70d1e1a243c787891ff63f0c56e921b096e2bd47bc85a31c263fbc2a890b5200e12aa53ac5f31ec617cc4278fd1160e16b47f785c71ef2166c27d8ac51fce384c7e1484f8be63a042f785f71cfe40fc58384fb086a24747d0884f24b630ec90292171ff21a2c25b856924ca3f0c2e28fef066e3d8c3b883a11ff643c43cb8dd71baa1f4c6ec484f960e17cc27d8fe701163cd47b1884f08b211cc773803514ea16b42e38fef1ef205bc99a4a75893e2c1a255c495004217cc73f869509563e847b18fc30742125434a878f22ee3fec53b8a7b0fbe29d2427c0190be63a042f785f71cfe40fc5838435123a3e8422984c31f8612647b1859b0b5a171c7f78f79109e521a583c5f31fb913ee2f98fdd168e17cc5838f7909f63b9c01a8b450116124c79a8f6302c6185c11884bb25b2039c7fd4b458be63a0473f85ef0bee2d143449022968b17cc7408e7f0bde17dc5a2473f8bde17dc2f9873f27e52d1e2f984fb1dce3f7422f90d91fa12d1681f93a2960f17cc2fb85ef1d02010448cc1270976057448c44fb8bde17dc2f984fb1d0239fc81f93a31fb913ee2f98e7f1d0204ac2fb80410bde12ec48c903f2a721e242b2921b015a13ec2ea8d831fb92b8e1ac834d1d791aae4e68ad30d61150e3fb85d0894300fc2f986ab160e12645a282e10d562c1c0ff8543094218ac24c872d0d122b8c73491f895c7005c0088ae2968b1aac0ff854309421d9e5c1876717d12c9e4d6924289432c1c35585f30941150e58386ab0f121e3c01f81ff0bde17cc344872913fe55ec1aa83590736486c4d6854309a6187c59384a189423f72593c4a11e222f9c5c1863317d12c1e00b80110d124f223b3c64917d51aae389868f0d1217cc0088017007e1d9c00785ef092e4f2424f86ab207e508c2434ab9848a474a559d4f1174112ae3c4878f0bde17cc34487130e5214ccabd921b207e149c2554a9f97422dec17e8b8e8ecf1e3c197835506be4a2411082f50ece4a8c2158e411c8a38fc71e840d1ae11d9e02f82f506aa0d8494482791cfe09149518d310d7a1b0474393dd1d151aae39787670d5529fe21991e3041d295621c954a947f187c31085df0f621ad251ec5fd056217e251cc2b3140f19ec34849f994ba2a7a2cbc3970b2d27a6203830727a527968c085030a1e36224eec35706b20d541ae835b26410fa632b934687070fdc1fa809e81d303a41f4899084970e0c12592d319450f8e1fa8319086109c618c8270867b0cf41f190e893b71f6c183841487fb0ff495549d787220c6c21548e58366) (q (ReplayFast.packedGroup 6 0x1f42c5858702051656163909a8a1f10d424f88070cce120a27bc35b06d609e227ac4f509ee2b3c2878ada89eb267c4d584f5133513962468437086a138427280ff0b291b1e21b843501fe13a227bc4fd09ee2bb2362c21f228517b617683fb233106660158017003e00a44af9383033224fa29fc21f29e9092624784390bda1c340fc86950bf1085621a86cf0911076610a81d905ea260c083826d049208643a584eb0f7a18944bf86f70e6a245c48286c912f5108e312897b020e1ef421c84350cd2188c126c69b0d890926312810712f61ef417a849d0cca199c32f897312fe25dc36386c912a6240c18c891312be0e0486d42159306041c21a82150dea29ea10ac4350872076419f897712f6097c10a862f0c4e25fc2f68972842b076421a8439067e123c10a83150d2a3fda10ac97712f6123c4a986b30d3e3fe20ecc2f51296260c0ec8215048f25fc4bd92ff122e24143248722842b041c3de82f5042a18944bd82170432127c24e87fb0fde196c4af89870e0225da10cc435090a03f44b142178c4a252c00b801f00be020c330865b12e625dc37f821703ba255c0eb89b0842f219c1244215802e007c21a821514f6120c04142159366255c4a5802b002e007c21a897b093a122403f85fb0e1a25cc107956283b31c940ec821512fd076e00b801f03b507664c1872503b213ac083894b05ea1cc437b897b100e1ffc32485cb0e4e29ec02f824c83b313ac4a5821512fe0764324897a842b005c00f8bdf14f6076e29f808283b3041c21187bd12960bd437b93a7121e245c496886903b20c5c4bd8953042e2884126898700be1fcc24f8a7a83b3252c0158017086a253c0ec8f8d048e083410a821915a625da0ecc1d703b2076c4ab940712e51c9e21c8435042e08644a990f312ed1c964c181070e96252c4bd897f25fe245c482862505ea1c8e08387bd0d911c461e583b914951c261be83e50772276a380c75d07d624ca37ac49f093a172c24446cf890e18e62e5849e8bdb10e45b744cf8a9a133a2f4c49125ad087610e906289470d8c251411387f2044a2eec0351871175e15293068b1b19243ce454387f214a21ffc38f07fd14f6232915a86830f3c6d440f182160d02050c0f1014104de11381368a6f16ac4f7452f8e16150a253c4a70b1914861fc94a0820f1ddc08345158c721452030c8050e990006000806084d70a9c13544cf8dd236fa251c35b29c91106a79902a88771774a9a437780662be21a0c039249d0cf61548e0c8653235c82b424b887210d4ab3410780d22d6c19480eb01d20e54394824b020e10e421a8b6b085a0d7c1b283f907e62f8456e834114d22a1431186f50e1a0efc2f68975163e288c5898b0514d20ddc0ee833c882725cc4b1843b12cd0de60b78f52849703a4125848d065203ac1a9c1b70add0cae0838986865301a40158017003e00a44bd87d9270503a6074895e849725fc03487d312f5086e10d895283270a348b84107820e260c5b880688227123c246836907e6064a083c79500d200ac00b832b082603ac125834106522994384811321da510c3128b010876041c5584113886a13ac29185390a7a2b7c55889af08760de45808a0b111a287c0898b0e868303ac1968352865301a43e0841301d6092c21a8a5f065213ac29185390a7a2b5c55689a717f20de4505888d14322c24089c0630882044a194c069082603ac12587010f820cac015801721da510c3128bf9155a041e4ba865b041e041a125cac70f822b02083c795091e1ac4034810716022c6c5328a1f161e0ddc0ee869d121a425c47484af15520d02083c795091e1ac439187c10eba297c57d8a1916120ca40ee85d70432041c9c28ad70946242447085e8820f297c1bb8329095a1c8c00b802901c2269c05b8ca3049640d481888810f32041c4c8441388261f043e18ae888272c6c3e68af086a71ca4247848d002e00a4933871115ba1dd41f992f301ba13b2195c0e900d22a743e08a9484a310dc21a85870a421382074c0e9130503ae00b8437005214dc38783d30a5e158c1c78be281d301a45f880e915322e1420980eb00d21f6c21c843516522b0457d8bf921e61c045568b0912ea14e45bd85d7143248d452f81dd0d9e15da075c0690fb6101c21c8437086a282c386888d04a22ca45608a19134e2c24586919f0e020df4392821915ae29e425180eb09e20cac1f283b913220d4c44088c7132a133c52f8441175a1752074ca99170a01a40748c0908262ca403487db091e10d455289df0e4e223435949df945a196c33f472797f22ab22f6cab5160a10ec56540e980d22fc454c80e88827158c4f140e9970a01a43ed8439086e277c5948a431402158c58683e715822b5c39380ef0bda2bec505870d143209448cf837d042e0bec4d38a7903220cac1dc80e9082517b603487db08762ab44ba8539143248d41be821714be07742f64a9980d2101c5fb8a9902a2005c0148c0f0a6e038c9338c08981f054403480170052036c06e92350a5e2fc2604cbf100d12fe657d843b158128b629c8a2d2ad12fde0a88069080e2a6424684370ada15bc387852f09812fc65f88b1b0fca2bc25f8c7db0fba2ba25c2cb8500d12c3621b84351619278e034848d002e10dc014856d13ce15bc3eb89e30a5e14dc91a870f17c7036c2604b538056005c3898b5297c3) (ReplayFast.packedGroup 6 0x18c4b341b580fa018c2b38966831b01f40348f590fee25fa077c439086a14c430d406380fa10e40158017086e007c01481b500d2018c395876307f203bc9c1897b03b61f7c379870b12fd03be03e806321f2251c988896b01de0fe40da92eb0ae61d8c395818d046210e421b81db0de61c4c3858a132b2625fa0edc35504420bd42154063836a01a40c68231095a01f42478435130e08544b7897b0f8e25fc9cb852f14c6076c29c8523127e104c4b1896b00c61954358897716ae3c3210ac06903b31f344bd41b5831a08c403e84390056005c21b801f00521fb43fc87f712f6261c9c1897f0c920e1437d80d907de0b144a9895b065e1da40da878b0de61c4c38b8b5303ba3e3a0dac987005600a400b801f270603644bd848f091a2a9c99c8439086a42c40c9cb571d95036606c8578831b12b403e894b031a1484125898712f6064c3fc849f00fa14845ab8ebb1d721e2c7ef419380fa01a43e3897f141a199c3318412831b252c256848f032614c40c686b083272f840c983910a5201f20c9c48f087210d418c86b3067e063632c865f082504f63b4824e820f0d7c21440e988be3c1206cc5730aea1b1c4b5407d80fa036409e80e90f7a094408384eb031a252c4c1897b12be29ec1be86250e961ffc403897f0b6a1cf448b891b120a265c384895b049a1dba0c6c107027a03a403e8017003e020c03f81db0a75041e0c681071366094406c807d130625ec10b8218831b0364123416d840605b209ec1070712143c24782b90d21036603e894b1306041c03e827107120764247848d12f604f418183f5129e210c950869103263f144ad83c5128603640db8568820f01f44a5818d12fe0cac4c18957042a189408387bd036a25ec181894f027a18e408387bd0d86261c3ae86fc836b0cac03e894b12f60c0c4a78271027a0fd44ab898303b2123c00f83bf12b61b0c146883d013606d44e682ec86570634123c07d1296091c4c14215831a01f410a8a130056005c10785951f1908564c18107065601f41388017003e085403f83930846076421483f50279108e00b801f086a2b2453b432b831a07647d484f900d2041c1958423163629944f383bd203a29f227cc1d91f52162c27c898312ae0f5c4a1453b8a76201a27cc1d91f52063403e8439086a13e45dd861f06ca23945a244f983b23ea421a8b4511ca0d945f090b315a623941fc84f88b1701f400b801f00fe085610a849d14f5108e03480e914562c8a127c3f3075506362c5818d00fa1b240ec8271133a0cac3fd849f084629ea0c6c07d0b161b24386872903b210e421b8e5d0de60634a0285f903ae189a0c6c1d90b161c343948439086e3974379824f00fa1b24330874b0319093e12780e88d931c3400b801f010601fc0ed86610bf5189e2c58627093a2f7c33095688c4f29ec03e81d91716423a2cac07d03b9162e03e8017091e1a440ec8b1d0b1507764a5895703ba25ca2bcc579128d162e03e802b002e083c247869103b2162a298c48f002e009400f8029086a27344e486b084e3252c4bd830712bd063624e821882db10e40b6407d891e14c4348869500fa0e2c950407d80fa123c29886951306041c1388691031a1ffc36186270b291b0e14683b08b2b09447de45318a6207642ca46278e22293a138c07d043e0764298839104e609c44c18107091e165434886650c4d18e637e875f12b5189e1fa8017003e0204246842911ca48aa2cac2bb0b17253c148cfc505223ed2298c983020e1ef421c843503ae14c40c681f903fa25ec4bf894f12ae0f5452d86250c5e28722c3c7290e561ffa298c48f0d22143e1288fde89f32d5c4bd44238e96086220cc419162e1064584862915f5106657b86270c5e2bfa128c9832082041a124c761022752d4494407d891e01f435a824b03b2260c4c3895312f625dc08387c1144224c4475891311fa25cc0c687ff0ffa25fc37b862f0e6e24a41c38957127e0cb438d81b90226210a0c6c663049101f603e83f901d21eac12887ef130606344af42518e5601f41af8439086e0fe407487a50de610644c1407d9306041c03e87f30fe209421f3c3e705860b0480a43e78b2a405a128c01f0056005c014895312f64e0c4bf8a1507ce1bdc4bd81070f7a123c21c84350d361acc111861f0c4a09421f3c6f7020e1ef412589770d3e18bc128c735122e2414361424b887210d45ac407d9306041c0ec848f12be254c4bd82ff04a201f40c6824b0fde1acc4bb849f09f106364a9897b05fe0f9c08387bd091e10e421a897f0dee0e040c686b30446187c312865f0cb21cdc9a08422831b0e0437b81070f7a1dbc4ad83b90efa10544b988a127ca244c4bb862f0e6d01f60ec895f12f60bfc72e81070e5610e421b85730f461bcc20c87ef0b16161c2da897f128e25ac03e8381031a03bc4b189430ac6191c298896684a307644a9895f12f60bfc72e8983020e1cac21c8437086a09443d186f3083216f42da907700fa41ec22d89628833041c24688070e1e15a2128c95312be25ec17f83e7020e0764247825115921064403824b0d6625dc27cc69f215d106608387bd086e10d42e787ef09c225fc4b586f70702106445089130e721cdc27c8abc84a3076421a907720fa143c24f849d0c720944669907a8a1f076483c407d8b721cac00f8029086a120c242850f04b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e3c67588988a73102ca2b44e589ca3ee42078fa88a631f1460a4529806e09aa291c7912aa9133e2679228816316ac3c790210e9633ac3fe84b301622262290c389069103a601b82a901d1146e02490fc81d30564074450f80264ac2265c387099513e601991aa89eb182ca0f44e588165442265d339225a0cfa24dc2ad0d290c66a5c9417205d07c60248318802f005c0f84497802e4812247c0172791123600b91be8873005c2d243ed802e0fb221bc0170935026600b8098886b005caba4423802e4f2a20cc0172265105600b90a48827005c96442df802e0b7a1ffc01720c90ff600b944487e7005c90b43ef802e401a1f5c01722890f9600b8ad4877b005c5464387802e1d921c0c01725d10df600b912a867f005c24b40cd802e0332016c01700590cae240958a86330b1c8b24315854a192a16ec5d71ea50b4684e8f6a858b005c02581cd055e4274a2a82de85730a9c8c8429da5de5502106c0170cea44cc10688f911b21b6430585e317360aca14ccd9524790a1e70391f6829f0afc0a74277a7ae512c3c389ad0ad5053e1d0816f2462209c423886d04ee053a140c017213a0734a2a82dd0f061694382427780160a02138d1d1053909467088286849b1dcc1d7424b8bae0e8472d4249906a000a123c67b2afd08b639694e0844f19d48f993390c16083210dc2a7247908662a591c4842f10341894215829a40dc2eb420d802e19d404589a323f9077e3c291ee83bb083410581cf0e3a1bca0dac2230cb22b4a0d7c017123906660cc8cfd1a0a0bf46894199833233ec17f8d0083330bec1838d0683231c6480140e98672516c16840c581d2429a05fc57302d6247a001c0c5000602fa0c7cbc316ba0ef45dc418d871607f4a03416d8cba28ca089c017044e08b401641118c56439c6a140ef802e406caa387b681d705bc2ce815a804b0f2c01240d98532460c90f40b78116023417640b18f46230a03ec21f0d6501a61ad8e3a80c705640aa902680570d5411082f5085100a61ae83690855003646f8fe1001a3f2a012c703035e15da00fc391110e07e40c74017805601a400f802500fa005c01480b112be25ec4ab80630fc243e44bf894701d61c2c531896716f224fc070835506be02dc0c8938125d616dc74a40b180fa0cb438b8b7900c700ac034802512be2d844bd402b803e009403e848f087210dc3de87f50fd6036401586030d62018c1c080ef065a1c5c088818d12f6261c5ab83eb022610540cc878b0de61d6c3b4879b12b624c41da8913129e02c40b6419986ba3aa4766939904c23b14101866a831b180c21c86250c6e10640fe85fc8227227c49688a1122603641f58063070200ac03e801f0f7a1cdc36586fb0f361a7410b411181de036403e8025031903be00f807d0fd6261c031802b0c06036400f807d0fd61ef41f580ef022206d43b0897b12ae2d5c317811281df018c01587bd01de255c0cc8931122609dc494419981b20fac03183810056180c00f807d0fd61ef44bd8b5712b618bc3cd89291d5a1b4448783c711ce253c3048895043503be06c83eb00c600ac301801f00fa1fd43de8957070210e41d988a51d5a22843128419110a1c4c2fe81d72575018e00f807d0fea25fa015c01f00fa1fd44bf897b00c600ac4bb872d01de066406c801f00fa1fac3de8439086e261c4ab894b07d624a47618917078e2d1c434894f065e1da444a86f312a61c4c0ee858c833303bc0cc80d9003e01f43f587bd091e092c32c86b5042a255c4b9894f078e077a10ac0d900fa225418a8b471f51066606c801f00fa1fac3de802504e2044412581b5130e255c34d83e5049106361389577022103be03e872d0e2e10e421b832d042900ae00f807d0fd600aa031c01f00fa1fac312802b81de25da00fc02512be01f40158017003e00a49c1806300d21e3c03e818d0ace259c21c843700d21e343c3819912ae0dd47e283b312b60cbc1fe919f0de6251c4c3872f0e5225ac265897e831b01f44a1818d00d21e3c0cc895707923f120edc72f2925066603e87870f1a009421c8437065a1bcc397835d0e52224c0ed819909ea08642b384bb038a3a8a10cc7290e5e13d466c854502ba3a8a0edc48d25e2204a0b6c16d12e506d603e895b12f6225417f8952832741841d0909a831b018c4b74111929e0c144bd40d9804a257a058c6f90c521cda031c02512be1f944bd40258326018c03e802b002e007c014896703b6062401293a9231e0e242a1893f0162261c0c683ff085625fc3de87f9070e25ec9c180d9142a04444b584e50a36258c32385a70e79063603e802500c6259c9d481db036a0fdc2b081bc804b01f40318967036a250c00b848f087200ac012801f0052255c2b09383031a08641b4835f07e647ec4ad83bd1f8906360158029002e007c03e806312ce076c2b0938312ae06243de87ed0fee261c50a80d90b4e063210cc07d00c6259c38a819300d210ac1aa839516f225fc3e4898683b701f403189670e2a064c21c8437085e1e1c0ec86f3020f0d5408341d986ba0da42144193802e018c03e848f091a10e40158437003e00a417a81d90fda1fe411089672706261c4bd871501b21e1c379872d26722a9c0c941d983b6086403481d912dd076e17a822100fa076c38a8b79130d0866031807d0ac2259a10bc561158108563c386f283b7) (ReplayFast.packedGroup 6 0x201c0c3870d0bf6465a0efc6752672014401e812302ba404c4ee8257244a008401380ab0871018608b86190b9e2a440ef80608c130ab49e18a4d1df5169e0a58fca883b0b5c3d4841d20d515d645e882f012d08ae2de867515ca1e9c4e3822b1c620ba22b7c70f1dcd10e6091803d043a06ec21c85a723e10a660e482a7067200dc14c450f806e0ce419e8435a2ae030a15fc43504e5089e7978f871eba3f747ed8f450bce055c052833d1c9a28ba0dac0190046471c93a820e834312b42f2843c81d73d747f180eb1fb1052e0a582f5044210fc33a81b505620684797808b05b24abc11393dd07d61c2488241a1829606d4158843f0cea06847ec845b0ade3f7424193dd1fc61ccc3b08381057d06860a581b51cda0ac421f86750ade4cf49ee866f1f7a3f8c08a83811fb6143c7b9840f227a05ac2d0885317ea0682287d10505ea088419485c30a1e1c848fc456f836a052c265c675275d079e2d09446836b3d740f38675036a0e04045854b035e052c99c8fbd1f363cbc1d084cb1dde3dcc0b186d52271132e21f84fb2b062b9c2428d5b22e229ba0f3c675036a0e04045854b035e079a0dacfbd02960bd4110843f036a132c35b8f871fb63e6c7b99487054e212c393882b024244e479744cb9f7a06d40a582f50442132c1138fdb1e5e3e6c7b98745290d132e91982cf0ee606ba0dac14b05ea10fc11081b50d6e132c7ae81e70bc63cbc7ed8fdd0da23f62265c08b05b247cc04e9309255e2b4c2bc83ea836b052c17a8221044e06d42f18f2f057f3d747ed8fd9042f116c3a641b59eba052c17a8221044e10fc33a821722524bb49ee85f10bd606d40f3c1e71e5d06d69e184cb059e565c0da831e842f052c17a8221044e3cbc15681e79f7a01247c38f450a523e6a0a5cf5d02963eb40f3867507020fbc0458f9b1e5e478415f882710da3ef414082a50509052e7ed821703ce3d747b981671cd23eb47de8bf50502052c42588451056214c89c94591e5e1d947f14281873a0e848cc8f9a842f0a0477081e71fb615bc7348e6d087e117c01a82171e5e143c7ec874d1eb9143e0ae84bb0ebe062c90542819fb615bc7348fad1cda079c14094cb1f363cbc8f08829116e39a473694cb1e5e048c0208fdb087e4c947ec850f0c1115be7a285751dc200c42b782179cd23eb473681e70ed248043b28fdd1f363f8c1228f01104221f47de82a5042d15d67a28e691cda079ca65856f9e5e1bec7ae451b88b62c2a232c34f0e3a1e442b741e79f5a146c0f38f2f1f0e3b847348033041a3f742328f01103222cc22386030aea3e6c15187268aeb19d417186b283cf146c7978f871cd208347ee803b047e012ca2e91431f360af415181e70f3d146e7d685751f0e3f647ae845b0e9a3f6c1f7851b1f3515d62ba878507de3e6c7c38fdd054600ec31e47859fb601242ba878506f244dc41588590f0e0a849ee8fbd0552416c839909502aa51623c3c0490aea1e141bc9137104e21744238f871eba2fd47b98fdd222e002c2584785811e3e1c7ed8f5d1fba47dc2f3882710ba3ef42f1833d1e891df61548f868aeb15d43be8fdb1f0e3b847ae8033047a117caaf472182a23b847ae87211e8915d633a838107de3e1c7348f9b0aea0a8c8f08fe3104e039c08a885d04621a442f289bc8efb1df43c3808f21063acc833857502c61e123c3c08f0efa0de43c2878f0aea1704549802b86be00aa3c2c17f0e4a10bc5b64783a8b23f8a1bcc16b06f11df624086291fb63d747a286fb82de029437d8fbc8da311843a6460982ba528c30486d08eeb30fc2a684c08e9b01243a64773a676023433a83e50d662b8493f4769a42a08323b2c4190a9e15e42f785f713691d869be8aae8ebf121c3a7c5c329864d4c09384bb0f1e556a3a6d4d923ed1d16425882b22711cf623090fe8c37186c91c470f8e1e08fc76b4737929225e4183895c8e6b1fac975463d847e012491c82bf104e20a442e88b7256e4dac31e932a8e6342747cd472b8d66276417442178d82085a393cee11fba3e6c7c382432482206c42e89ba8e4b3ef4272948f20f11c8e35594050e121eda38ac07900591c4615282a921191c3e96580728e130d9456989d88e0b19e44d641138226188a380c1232092021c25d84828d2f1a5c8a146ff82c63d9237ec4bf24e51bee0ab91ba8a1f04c401f85f304ce1204663850f24be1d3c3a294a306991b462e194c326a612ec3c7879106861d4c2a24281807e023415782808d9f442433588290c0622dc22346cb802631122dac6790b691b2633b94808d8f17242fc81a7156d1b0e77581211e711ade33a82cf055a509c9dd92ed27ba1c4c42881d30995198e2e0956c8997023416793c309961ada32ed3dd1f91196605281570185192e2a7833e8c731f1c5f74637a3964b8227dc15d043a13ea166cb21059a2b0a116c2d9045a480a314d40f0bc5189e33a8ae48c3720b415f91ce8c173bcc78b428780920a1a304d52b297d17e63c78ceb125d178eac181bf13ee4dba2dbc123294e4f422dac553067d169e20292ae8b4b0dbc1b4817d1555083633a8227267208322cad42715c206ba29dc5c10a7516360f28f208b1716ac2a58aa7067e133e29180b1099d15e633a91ec8aeb1e3c2e08ceb0ae915de44c8ae125b115d644c8b110bd62b843d089ad25b1150e423928c8a77)) (q (ReplayFast.packedGroup 6 0x1f8e02c85f72a6219d417a866f04421e248fd903f243626b401092108fc3061c0e147df8baa454c105437586ea228a3eecc351b1e361a3ebc05108ee46c23e9c4df1be9047608e80711d7a4402180cddd1b1a0c046a747b18c92296a2ccc3d50f6216623c1c7830fa61f6c3f08c168fa72f643e98bda8fab1e6c7dc47a3806a00e476846198c32045c3d147d1a0121f44a1287e318311f062ea8a3304151ae685d90ce8607209427b827921ee087c35c42f985f22a7a17bd3d3153e0bdc1818bae85f30be45c482f7175d1eae22c86190f81032e3d580ca8f97304460a87bf18251f0622c87a305c11eb65e88bfd0f9e300a3d5c7a9182a1f0c60947a98fbe1f3460c47a39c0a4a9c1b842f986060be45be40cb819630023d0c03f085221aca09463da2ee18f23cfca29004a28c23cec2811eb91c5604580570e2a10621ecc3d9190d040e26e810287732f5c5e183b918251e6e4ae894d060a25e23ccc95912aa0efc4c0453197ae14c4609478d8026518203ec825072201f23c5c3a31f921b443c546098c121e343f087cf18311e3660887cb18291e2e5ca94dd17491e1e1d181ad1f911e165239153032e149c30c4783982630443eb8bd68ee71f8c3ea8bda8ec32f045e883b918011d7e034952c866b0f1c19a41fb97d207ec5f2474d9b8236c41df8de48e8f35d46b683b31af11d1607d802c8e73330465f87bf1979190e3218dcb1b560f146da472b87aa517a1d8c3b1271645c2393c7e50f9a37aa321ccc9194a0efc64e45518aa2326465083b91935113e71881c3080a0e8c35c844d089e13cc2a490c6870b3ee41c28b8d18162f1c321906e870b1bdc39383850e72243c473872b17a624345ea472b85f60ee45d4472796fe105c5c04721978a305c1dc8bd8838b06f4aac81c48e1f101407746d19f721b447e446fb8aa651e235ac1ad0d691b565f587bf17dd1b461528fa68d6f1cbca1146b58ce23f221b6d43506d919c63e88c1a8c7b18f47de83c7878e0eec5fd43c797660f1c5de463d866a3ef2314d11b1f79186e5f487cf17dd18265eb8bd90f8e2f722fdc9cd05d21ad22bfcfbd035b49ac0d683b907962eca27ac8070f4247ba108c1cd055e084220fc2e112c101f627b807d04f1107620f949707f24aba1eac40508021ad203ed0f700f90d0601182088647307462e850918c9089e02c82b1044d08161918205068236cc1dd8dc2874737a460d423985ae08e2191c4071b5a0812172cb97176e0f541dd8bed113a2efa11cd2af07f20c7a113c2d7255e0fe4191420da076055c830414f854a053a0f9c3b127160eaa0a5c7dd07723f2202dc05b0e5500064318835000104b6206861a80b33e1c0a58fcb00b219d4113860f138e27647348ee103e63cbc1728f5d011a006401182391f36310c22b845907464ee47d6812d1f7a3f6c1d0841c83e7089c307808b00ae0834948841303e50cd65c88b9307662e52113c0591dc23f747ae822704ea3b847ee8f5d044e3eb419a8ee11eba11ac121803b09ea3cbc30b894902de104c7ed44f59dc2015c27a94691f3513d62f3910d10b644ec8da82bd25f9089e1218fbd044e3e6c25ec2a70979089e1f78226897b00ec0e4879f07424f7a20ec16f13e10b9e003809685cb19d499c833f07d62b842bc42598de62c9c26d848b08a504b633a93392296183c16b89c70946115c3d6825905a6136c461866b09ea1d1a065cbfd0fa62ffa02cc5a700b2022c20982e7031250d498281211cd23e1c7d68f5d05ca3d140968bf51fb63f647ee80cb066b0aa47de412da4b615349828477126a4f84095861907e609cc1c5812d0ab24d12065c1670bce00ec233859f066a0524005911710b62184431888f10b222bc06543358b3e212442288471156214c46880cb819610f2172cf5d0116104c7ed816724b604847d68e690a9a0624a1a804b02a646e44248845106a214c0788fd908ee24d4229861907e61364172878285cf3dcc2d380591cd2022c92d854f286a012c090945d156e48b4097841d06690b9625c8675200a17040c0804b013e0b9c17292770e92152221cc67101350cd692d84a70669107623b89350b86021c4d683990a910cd633a851123f60acc97641df9fba3f643998fe280b3077c2d3930500b20cd41f78f8708263f747978f5d1f36179c0b18971280a104c7de83af07420a9c51389f10d1e29849508a49132608644fc43359f0e3cbc2d393051fba01642d381df02fe4c142f383351f7a3d747d68163047e0aa42058b7316ca2d9c00f8b6c866b077c1138fbd1eba3f6c134cf9b04af0a9c9b042278c120ab49ee41df80b23dca0cec051134105ce2058fbc819706742bf406190763e1202cc5a7260a01648b084770c5201847de82271f59018617a822100c101662d393051f7a01640658f871fba3eb47ec8fe30076179c23382a9047e1ccc360865311de2174454833d03c610f47a28335095a048ca5840599f7a169c98282f50442077c02c82570c123e1c7ee8fd91e8a3e6c01d85e708ce12bc153843d225e48f2030c47700a2114c269893509b2018408b85c30cea46a4445826915fa0b4c20d84bd2379032e9ee82b3019606ba02cc0510cea104c57380210022008c20e811d02e6016220ec9dd26722bf4a8282d321c5095e2bc85c90f1e109c12b880706b61c343ab42578af217243c78427083a) (ReplayFast.packedGroup 6 0x17cc8a5953125d61cd42f087ed0d5e13d4132821309ba274a03cc0170cea497402c40179cd201e4209801722c20164050878f26fa0fbc8bb87890f220084045854b00a21adca9886f309b6498c2b084b70b26040c52e89f90385040e33a8079002e014435b80a10f121e4402c95310de6136c2a584130042498c2b085990b26065c01f910102f201fa050c0790826022c0508103157608644c78626820701e420980590cde028421781f48143016433780790826022c00b83ef00a226e4a4c80a10456069c55d40a195ce0164337842b020d01e602c8017007e01e4050833306c60d7c1b0807507fa46bc7598e991d2207b4504818705d24e1a050c0a100f2005c02880590cea040c54087a08207028400b80510d6e016401f9531020615e49ee85f703f240fc5d8922a8207016400b8051014201e4a4c841c814301e4050808b011a040c3c79177029644644ae8959128a1394805901106f226620a5c01700a2040c02c80a1011a45dc3c78079007e19d4954949926fa052c34981f70aca15842db88930c5107de8c281c392ca224c88d8fc882971e3c02c8017007e4aa49be808d22ee008c028868f029607f43ea89650aca03d43cd8fa88207040c02c857927ba080c33a80a1011a0ec47de879d1491040e05084930cea070c0818690838701e40e1410380b217dc050808d00f2005ca98867502061d440fb8203076227547e48ef5149107de02c85f70ea2008c03c801700a2052c0fe81f7040a27547e441f7811a40743c5414ba93200fc809921c8207023402886b7007e075c2e181310fae545428e89fd03fa07e44d686d1144a1d6c3cf40a1802e014435b80592a6219d48fd8c3b00fb153c2a6921b0d2101e600b80510d6e016401f95310cea0ac4090825f11ae0ca4882866f0142089c3f193dd063e05fc2fb878923f64bac2e9957b0de60084011837300f20b4c90e811b020501e601f802304120e342c78f7e802f005c20983ef011601f403c835506be0d841108e4303da09e417486a11d6901e60a58017082601f400c86b70046004401080592a6219d403c8ad10df609642fb857911ba10bc573842a829701f400b8413029601e4968801707de104c03e814b00f2041c0fac72512b9041e20985b115ce25b48b8810712b1052e1aa8361044209e439b410792ba260477c814a80f3005c20980190d6e008402c95310f2201e203ec0170826006435b802100b254c417a91050cde08842fb80798f12096200bc059002e01e4050810700b2005c03c80a12a62075c33a81f50f7a15e49ee878f26722a0403e873f0bee080c81f91710852496c1ca897912fa25243cc87b112a907d602c801700f210bc050c6750562441499c8a8127ba17dc216825d068101e600b807901420d8c1aa835f06c208847218eb31d323a740c082791d6a09140b38b64814301e402c95310cea02842bc93dd0f1e161c39f85f703f2080c20f40a180f2005c02c95310cea1fac05091fb0116023488c9177128a25744ac84e520163d4c808816f2759028600b80790cea028434841c3a4b644644ae894509ca2042050c0590fd654c42fb903f24b6106488c894513022574272901107960f3c4aa8203129901e602c95310cea0bd484582b1220a19bc110933907624f7411385f70f1247ec3f187b70ea20d2c193894d0cba07f41e3401780b20db42bc9105002e01e41aa835f085501e600b805906da44a415786750fd644142bc953103861e248fd816901162a042fd401780b20db43f591050af201e41af8825002e070c3c880a083870db496a401780b20db48828079104a0d7c1b39129055e19d43f58579031254c434d84eb0b860d3436d86d70f2212e41d794c3289215a40578493038613b400b844f034e07d40fb844b089a0a5c2018fbd0ec21c843b98384852f19c414b90ca83eb3ef435c87610ee61c820e1c05906da44a4882807906be20941a68791055e1b5c1d7857e80f339a402c836d225219d43f591050af20624a988079038607d427b8785068a124c2a6903f203647ec271871f0606122c2aa8d8122990d1602c82af22e2496c4be895912ba255420b83b313023f249758608838701e402c836d22520abc8b887eb220a15e40c480a10f22122c0e187ab0eb207de5df8bcb17da105c5f541c38db60d6c1a284e31906114a050c0592a6240fc3a8925b12fa25244ae93a112f101e602c836d225244142bc86750b8601e40fa84f703ee07ac9a98715229a061c181861903864bac80d853480f3170c1b6805922520abc8b887eb069a1e4425c94c30ad20ed470284930afe005c03c80a101f2070a1dac749068a1c7a1a6c5c300b21faca98903f24b600440118919041e0d3493a89fb03850db602c95310cea17dc3f5836d055e080c3478e69076240fc92d87991f790db69ee836d00b217dc1da915f0682107620e842a868354c41aa8389207e496c0088340876b0db402c867505ea106c210866f0fc60884702878925d6122c90d89cd08a613741b8436d80b217dca988675076a0ac415781f904061a3c734836d083f0ec481f925b0f321cdc7d443b580b217dca9883b506d20d7c81f925b0fde122c20f47ef86d20164a9885f706be40fc92d802300220d5c3f18919104a48721dac3b50fd719d499c43b59cd201642fb9531207e496c0d79171129a25644ae83b51f79))) (q (q (ReplayFast.packedGroup 6 0x71208ed1870c1201c41328a02822b1e440f591870ea21822062cfe3004a039c00b88bf018a04748c7813d022a4e5c1a58565036e05b47de80cb031d05b61068fa8822b04f43468017022a3eb47de80cb067e157c0c7411d83220094073801705da22fc30480d300e209947de8a03081a170c5eb821317a1034e0738fac818b06442f980250f22039c00b88bf0386463c09e8029222603141a585651f7a06dc662818f0f8e2e9c1e08bc8818b04f410582030cce05b408e8fbd01a603140c98bbe83871824276863c83230094073801705da22fc0c8868d1fc6005c45f81c303d714bc1a585c305c2122c18d41c38c1227fcabd835b06ae0e6c2e187e0832306447dc86d105f22e845c7915f05fe2e520c8c79103221f04304918f22be082a0c8c789002e45dc0c8852f170600a48af91e303de0be431590aa8323182450685d505ee0cd47d440d385da034a08ec4d308a1040e0ae952b015a12dc08c80e281cf0ac401280e70be6098499692c722264b148c7815d00820464a9540e78562009400b87890f22040c0e187c10d2619dc0c884210836047435c8ffb03da3a3485481f70916121c70280e683230ac434986770f221f043c4801724a63fec0c88e8d2152444c6bf848b090e26b426980e700364b6a0e1c0250d12070c04692df067d070e01284a102061e241588017038614bc0f586b91ff63a340f7876727ca07da0f7d21b0bde122c24385c3135a47e426981b30a89070e012917702063f2415892c3031a0cd2081d581004a1e441588017117e040c29781ef0d26047424a867703f242a41a581c30b863f7424581fa83f314bc21081ed1fb907be01281030a5e106c1588017117e12840f58fbd03de14641a585c309160b8417241ef83f23f740f7876683f30d2c2e182e083d7106c12f81eb2a120c820f7c48b0b860d2a081c0250562005c45f81030c11070e22c8f11022e114417084d307e506460c88fdc823b097c08e81c283db082c6a987172a5107ae20d842103fd06de5af8b5d0f8e2d8a0c8c31f2626354a081ca0d2a3227fa073c6b7281a115a012cfe3002e00942f986912ae219e4248904d055e552417680e704ce3ef47d680cb00e2093c952810281cf039c0f78fad0196304c60a87bf0f8630442d48bfc8207304c60a83bf0f7e48d460840e785da1e0c29883410f5a170c7d680710d7e199c789822681a73f8435f83e7175d032e35f8fe080e34f4c03889e9045501c65eb82fb175d009600b8025290a06dc5c180711fc61884181802900fa07bc4e880cb01a6039c3488679135a120c85b810281cf00fc0fc868b1e2e006419f40d3804a06dc014807d03de274400b805903da3f8a03ec49100f901c601281b7002e521412e80e700e2032c7f140719706014401f92a9293210ac1b380d300fe06cc0dc80710ae229fc84f845681a707e40f5869101a637cca4d40cb8196170c24582e10205039e5c1801727ea016434c943b0d2a17bc8f186790ee207bc0c8845700a2457c07382f91f7107be1a98568836f005c01280590562108420d86990bee17440db83b5268e07bc78881f71fb907be158803f04be50bc380921c836f0ac434a8679004a50ec34c85ef083610844a88017036e047424581ef0b8615a474689ac823b106c02891510d6e04720f7c0170562009434c85f70ba201640f6c6950ee2521407341b7822e38140f7837281cf06dc1ec8fbc80b319ec1578694804b3f8c3c181d7002e1ca42ea836d069a560402c80e70d2219e433b802503da170c4d6942081cf1ca42f785f703f21a2c878903f01ce0cfa02cc6990d2a17dc3b88058869b0f2c15785d5069a1a447de877103590d362ea85f7069a1d4a1e5c69928761a542f785f7092a19e439485d5068a28cc1f9878d135a48421e3cef129310efe5e18c13077e2ee21dac483090e04c412f9151064208a417941ff84be07fa1d8c6bb0d8242ba012cf11090e00921c2c5ed05e1016602c8fbc86e71154989832084bb43b42ea85d10db217dc34c82b106e62e0c8af861d190609721b9c373070a454c51984770db242a49a443858baa00fc028820f0fae10cc3a8875908ae1b6c1ad84e286e700fc0fc87d721e10db63dc87b306ae1b5c3a9434d86ae45c42bf425d88ae149c22a41b7836e032a0ffc11d234507be0f7825d215254940ff843713a50d2e1a587a918221f2460a434b98062ffc3e38bfc86372fa431c8bea85a71dc41d841118c4a0442162c3fd0589007e18d801e852f1bc4169410785460a5a009c013020d0d1687887de86831f6439341918e5e0642138c49104e10cc602591c680ef0d8403b43298e2e4be2181c5ef0d910bf634d88e285d315cc19842d38dc62c9a14bc6bd0ca109661b28a3e84a71afc342407786d601da115c2fd1755089e30d8bca84271f943e68bdc830f12340c34203a46a280c132820a83fb00fc2ea89ff19060e6c03f41f797d22fac3178be683eb320ca4c41ed8baa120c8a990f524bd070e01f860a82f300fc1b5835904a63af403891a2829710343a64017802e169a083c4a900f100965f68bb717de2f2c3ae87c50049040e36a8bec81431c2407786aa80f310dc27440598baa1744102401780b2005c03c8e690c1e271c3b1867513b24ce42f9953101424f1c25187a7042619ac91a870b19061b7c37940a18cea183c4ec89c72672) (ReplayFast.packedGroup 6 0x2940ab8131029a3e1c2f3850e82633f647ee84671fb6120c7e58ded098e4edc6f8412f9fb23f7423380171fc21af47ed8f2f05861e3c7ae816f01fa3d14257812f1f0e01647cd82ed1f7a0e8468383a91b3504be01c85e7087a229c881929e81fb1e3c2e480171fc21af47ec8e6d1fb639a401e815d24564af461f849300fa40fc2f28f870bb208fc09e8fcb00a2115c5288a54810f012c23c943502e901e63638330805f3f8c01784771fbe005c03c80fd0e9604c42e789b70f1e1ff40b687bb0dd6096c0434079805e3f7c7d680171fb63f8423b8fbd0f1e1d3c03c8f451eba3cbc05281571c1101e623b92fd102a4db487380d4805f3f7c7f18131002e173c3c78ceb29863ef40db874b090201e475b903302da1ff406a84a5095a1eec2f285eb09d21bacaa98193020253fc195815101020a84118802f1eba3d140978f86836f3eb47de85cf0f1e530c6758017267a39a47f08fcb1fba3d1444c86050d7a179418a8f9b2b023e1c19e823f10c906d60b692b8836322f4417932e835700d492a41938b8209da0c8c59f0a7102461bc8090831f167c581418d84ce1cea02ec36306c201741de404d8b924614026901280f3099c01f81310e964384240918d003a152403c854682db201c1fc87fc80f3129403c414d951605c401f893b2939052e137877e828b4b2c2b740db94a2036c071413da5ce393a097c339014a10d40f140dba13e036a08fc66916b219ca027c10b208a3c3a026c04f009a2a42009c02700250476149828d20d20cfa07ec475023e136475b40d594721a6205acfdb016a035400087bd002e03143cb8fbd085e139407e8fad0f7a1afc6f387b90ede55c409740fd8f7a005c19b8de70d7e3eb205ac0d500023ef405a82b1055a3d741348f86816b2fd400b8fbd1fc21e5c20785a10f7a0cdc08e8f5d02ce160407e88d1016a211c6608d7d283615941e18dea823b005c19b8ddf016a34840b38f5c81fb0cdc6818c670aca1a54691867b0ee20f0c68640eb82d64f1492b81e681cf11d46c040d580023dca05cc71301b20b2ca004025aae21ecc3b6833e80033f6c3de8017018a1e5c00086bf1f7a103405c8f9b2b0204743de8025018a1e5c00086bf1f7a103400b80b91f3656046f3813d19e63d747c3815705523d14073949f1fb2167470e80fd01aa03aa09ecfbd02ba3e1c7a283390a4236f208ec7b90ede52143d988bf06ae047206ac0d513ae50a2097c8bf06ae2d340a540b985ea0b0405c938f1bce2e0c17a827d05820d446d3411d8dae46740a540019f5a047411080c50f2e00943de8017059a04847de812f027a1894000412f8f7a015ca1b92fd286210849c7812e827b121c7888e030ede521445f89ca825f379c7de917101fa37543e883b3071e36f208ec0c5004a1aec08e8fad00033ef416681211dc23f747e58f9b1eba00d4a158f87045e00047ec949f1e89047635d82210f2e3eb402b8fbd01161ef400b82cd286e50c42108f5d1fba3e6c3dc9171074250b46e287db0fca37646e6868d091d04667ce93751f1103f60d592fd151633cc0d88de7079a0f441db8d991c6a22546ea40eb81fa121470140e7866e3662000c339054e09ac1d08157029a21340008848804b00947ed40b99b4e52146cf40259e5e031405c80250d7e0b0c7de840d05524ad4069c16f1eb900963de8f871cd2009205cc0b91f59031600b8fe081731ef417a8221004a005c7c38fe11fb639b43cb80c501a6178c05c81df1fba039c2f386bb1c5243c471940d3818a3f6c00b8fe10f2e3cbc3de82f5044200947c38fbd1e8a0ce408c892501a63f6408e845908f203ac7e5411d895e16743de8089053a04bc09e8dbb1b720f4c0dc83a282333ef47c38f4506723f6c00b8fe10f2e1ef47ee80e70bce1aec71492211b7903167ed80171fc239b479787bd05ea08840128ee1008a046408e85e31fb2167406285951f35031616380c51eb904763de82f50442009408c8f2f1dc201147368f870b2a047209ec59d095e36ec2b08db8823b3d147de8f9b0a523d7208ccee11fb6005c7f087971f0e3ef43de8fdd01ce179c35d824308d638a46b18e03031a533c9a98dbd022b0ce47a240b984da048c0ae821d2026464c19381bb0452100405c40e7aae21ecc45f932281a752149c79192818b05bca7e9379012d02e615682f2805327943ee4025804a005c07380c5007e00a48cc82af213a0fec1788329159900a67f180c5007e039c00b8025117e045405c81230f121e440ae952b00521bcc90d81cf222616dc2b0918511ba0712014c0290c1102e601280c5022a00fc00b88bf0f22047405c82670cd64b1ca6b80d30d1a046424791fd0fa2073ca52411984ce00fc0da40b9823a0094062811501ce005c45f8119231e04f40c48017069615842b281b1036e032c6088bb91786301c5f9818f16ea1be41bd8145017104760128791018a0454073801705da22fc2f9868f0bde45dc0658ae30c3a18248c78ba1182a2ebc5dc8c0d17861a8c13f83bb2141046601280c5022a005c45f8608822b045408c8267254a280c91a81f4823328340fe4115807e17cc3478a0b13fe17541e340d395c61a4c33b862281970ec47ee40c5ab023f8c062804102ba00943c8878901ce005c17688bf01a604542f9811d027a040c01492290de6073c06588dd1f7a25e40c7848f0232)) (q (ReplayFast.packedGroup 6 0x55e0178f4502923e1ca8e8fde829312bc7ef8039005e3ef419c8149107220dc43988ad057210f4a818f9a829319647ae40c18182055c7bc8f7508ce3de479181f11daa07b40a48f6c83db3c8c7bc81f11daa3dec0f781ed1ed107be02291351032440c04982c703de0b820fec08d07de10520f8d3f71ef23c8c7b8935f117a20bc89b837927b63dda0dec46708d63b8a0d3c3a11da505be1768bae82af4c0c06040d390320b1c53940c19ee603047978fd91fba034c7d6802f1dc211b40a4c245006a1902069cfdd1fb2057406981491dc211b42458fdf0562547c0ef834517d505260d3825f0e01034e7c3816f1e5d03067a28f2f1fb23f740f880c11f5a00bc770824508da06f2060cf2f1fba3f647a280d31fbe0304770804508da412c40c910301260af4163873081a73cbc7ee8fd91e8a3e1c01b8fdf01823b840a4846d021a3f6c0698a0481833d147978fdf1cd23f747ec805102ae3f6c257846701823d720f8cfdd1fb23cbc7e595451f5a3f7c0f88fca83db3dd47bc869b20824f6c1588f7f066e3ddc0d9c34503531aec84041a780a24f620b7cfd91fba119c0ae803b0bce3f7c0b7951f1fc6077c35d81a71dc20114121865311de23b447988a9111e208c21e806b095a13c428193e329f63f6a0d3cfdd1fb2119c7ef815d02de547c7f18e6d09f602d20b7c5e700760a841568fbd1f360b1c2fa886f10be22ac4dd910d087a08c477084ad209105267ee8fd91dc211b40868f2f008a1a6c2a585b107de3ef47cd8f5d058e0e840f68f87056207f41a2848b03be2abc6d28dc90b6a4e32060c039014a05bc0a48849106a22ac21e85e50bce3e1c12f82b122a2082c08280c0829302940d4814882af39b40288fdd1e5e3d1434d854b0b620fbc7de8f9b1eba055c16b8f87007e097c158915103fa069c0978e6503be26e44f084970415069e12f82b122a206cc0d382db22020c74201904286372e1c2c8430f895e00e47c285e7087a22bc431833d1f750bfe2f3823f11e210f20f8c4ab260607c217ccfe50d360be217dd35f1c9e3cca0f8c605158a1a6c7978f451fb2120c9af84af007222d4454843d0bca179c7c382b1101a3f8c0ef83450d7637f40f88433296e48247cd42f984ba509c1568fed07d20cdc9ff42f7a6be00ec25791d685e3022c2c542e5811a07342118acc85a30af416382d085c33dac1f78f76835b13b40d642d78bce086a12cc2d704b2535216dc1cb2726539c75e42cb84be00fc9a682ab29ce2b3214ec6cd10a90a6e7c28fab1fa209ac7cc429380c23e147e88f431f763cb47cc828d006e0ce4163821b039221d4437862d24d10a361468f2c84370ae49e6821a851b3eec7c282b91f310a067d58fbb05862452135c23f04d509fe79082c71ead09dea62833e84d707241518abe823b023408e41bd806219020c5c2f5259609d45c441878b8605748c384bb024e527c020818b01ba06f401383f7030d089e151822684230abc8cc909d24e2084416d83fb2a9d09461d081630d9a209c128925084d3152c2d285af04322aec3d384df09b605f49b48a5684a30024003825084cb209c423886d04c740640a3425d8f1e078a12dc67b0a9605749f19245137212dc127c7890c6d092e95f825528160fbc02a840305d508ae19f854d09821b6438c91fc83ff152c0ff85372a7212ec115424980824274108834305bd08ee3c7880d0b821a54a1d8ceb0ad2176c382422b970e49f2114c243097904de02b8a8b038610e42298457026e1232113c163118108563cb8eec8177029401b833902ae28bc42488350186141c05d41ed848607b2109c339185d08363ca81ff8b5636ba0fec2b10f1e109c406880722de0c7c2fb950d0ead07ee92393e9159907e61b5946a83ef1e442b441f5840a3f120f7c379229107b60528157067220ca0f5c76f0359078e33d849a838b092443741c380ae136426a843883730ab414d411982323faa0dbc1570495065e01f826300fd064e9d58fde829b065c528918881f700f4091873a805f3eb40a680511fbe00bc00086b7245e005c3de81930d7e16c42a583ef1f7a0bb41f3840d1482367c2da833f0cee17a426d81b7007e46bc1be921b02ba06cc88980fb21be01fa0dbcfbd05661c446b34193818a3f7a0a6c14d1f5905d6256927c829b00bc7ef8001245e3cbc0178fdf1f7a10340a680c50d7e3f2c1618049224620b4414887d116e0c3ca3b82a11f3648dc9fe8346829b00bc7ef8fbd018a1afc161814d10ee440c8918fca829b1e047c34131a72a3fa2097d0f5246a454c8788c3c81fb17b49bf40bd88a64d443a2402f9f5a3f7c0178fe3017a05442a5922a817b00bc7f18fdf0f1e3d742a5922b02ba3d140529021095a3ef400b8fe1245e3cbc161803901fa3f640978fcb07de4c541768f9b22e20a941d08d9b1aca533435e82b310623f7401f80bd020a0632097c0a51f7a005c7f0845b025e3e1c1408059042a3e6a07ed021095a005c7f08e6922c214ec0588fcb267a17947ee91d726bd021e204823b061101e63408937154100be7d680fd005e3f7c00b8e691fc63f6c7f08e6d1fb224bc3c7815102ba3d147de8f5d095e02949e78f2f010e3f2c22d812f00f23e1a097c03903ae0ce406a80c30bca20dc456843c81fb3eb40178fdf002e3f747f18fe11fb21af4233812f01fa3d147de8f5d095e) (q (ReplayFast.packedGroup 6 0x179ca91843d098622b446585130b364c720d8c0d91fa64d2c23986031fee050434d8fb50d7a0b0c0d0823f08ce364469f8da10dfe14fc68d41a1a50e3d5206cc45b034202247c68fb3224603ec4138fef10da152c06c41a19fee05ceaa28fb4811343fcaa280891f620fbc7ca40d9835e4dd47d040618132000403093b11e623cd49fb8f2d08c24f6c05fcf3305f602e645c88d528ce3c82030c099000202fc9d8806101b23f9c0e28f9d01723fa2030c69b02e63f4c9ed8fcf1f0a02e47dd8f9900c24d847ad41938b5a13320b9c03d2a464d2c028847326c6150485a950b215104a6a91934b08e64d4485a841481b303649ed8049017205cc0c98fc31fde04a47d0419388b6068445a886d21fe3f0415c8f9e82e73e347c08f8b03420b1c0b581b081730ab4a13867b03c6501405c4147854e4eca06cd3db0dfe3fdc5928ff0818343fc7c540bf81324ec404c8001032603040b993f7028e4f6c7e7869b011a097433d81e31fae123c05f40c1800202640c980c1028e4f6c21f82ad284e19ec0f1879101b20af48848829116e06847f78ac521fd0686230935e8183000404c80c103273f9c0c98f9d03420716163860527b63f940b5932f105a410447f8e511fd9064e0c981a1a7ee3f320c9cfe70d3610fc7f493db04ba509c0f182f91fca3fb49a3879105d105ce9fb8fd2828f0264000814727ee3f4414682931f0a3d0c7dd8f9910de217c14c4147a7b605cc0c98f4b1f863e8408584af028d064e01d845b26be179c45a88a921fe10f42578f4882e73e347c5816b164904a615395848183116c6c88ff71e9a0bdc7c7409980023cbc7ec80c11f5a02647708045023703dc8d0409982523cbc7d6809903263e6c161811a82533eb47ec8f2f1f0e04a477080452342043c019823d241d04a67c38fad01323f6479781c502524a7c413882b1fbe21b442c93751f3606847e5847900a20fbc2a08fdb020a167c0b981a2834304a47ef929f104e21b49ba8f9b0cf620a445b882d10fa22a401d82c308b64c947ed81a1122a3ef20d0c6bf1fc647b40d09020838b3e1c7978fad05863f6434d81c51f360bb415182b3171d07167c38f4502163cbc7d684af1fbe3ef40ac8339000620c4881957907de3f6a060c0011e5e3f640608ee1008a04a407b9148832f0b1c04980f7969220a2060c001018202642958fde81e3058c07880f7012903060008f2f1f0e3f7c09480c11f3649bc460416f816a3f8a0a3c1590672071415c40c184ba3f8c1f780b481333cbc7348fd91cda1a6c7ee80c108ce051c04c8fad0d7a0b0c9bd8fcb03be3f7c0b78051007e28248cc909d055e02ac1fd838505ca065a0efcfd91e5e3d14aa18f5c828f3f747ec84671e5e3b8401a810f140a04a60b18f5c82373ef40c48f5d17ea058c1d080ad84ca025204cc0c11e5e07b47ef82b100a200fc12f8e691fb239b48a8810503be046c09482e51f360b1c04c8fe30b463ef420781891eba3bbc0b183a1033e2154429884722060b9c0a3409985621e3c406895106420c9c2fb85ef07e602b404c41df9e8a00e47ec84af00a2454408282b1007e097c7ee84670d363ef416581591f360b1c0f7843d0bca4e4c406820b29c610cc7f181df025e4ea403785a31c16351c464851483df056425788af115a21cc41b924b0006002c14183bb051107b67ee8fd908ce3cbc7e5935f009222f44178fdf0112024c9f88f9a81833f747978fd91f0e119c2f3803b01823eb435e823f04d63f7c7cd83ef1fb605acabc859f104e20b441588a9101e235421e8a590ca503067ef8f871e5e3ef40c480c11f360ae4438884b1eba3bbca3f40c19fba3f6412e83ef1fc6077c7ed86bb0b46103c0b587970fce4fb449c4089a6be27ac94c4001818200047b993f901123dd422d8f708113022424e8f7281133c8c7ba8f7308e23dc47bd80891eda4f6c07d8f7681133dcc2388f7108fe3b5404482d10be6552413082b10f1e080c36740899ee611c47b88f691ca639542ca8f6b2532209c43682b91edd0006000845901822bcc04441c183763b8c22f8fcc837711a422d8ede82af3b942318fce82933b5c2318f848287116c7e9412588b63e1205dc45b1f9d02267978fd9011211a477040899fb2116401790c101123d14082845b007212bc7e5953d1f0e3d747ef8fbd0176555c7ed883907de21cc0f28f9a80034c0c00041238636164a07dd4d92245019e7d888831f1501367d788831f1100060608067009a3f7c0ae8e691cda24bc000404d82ba3cbc0268ee10b6200d407d8fad20b2220c4368f871eba39a47368fbd0bae3e6c7ef82af04b503ee2a58e691cda03ec7ef804102ba0ac42f992c5248a040c91340fb9f0e16c40ae8ee1006a3d742a580451cd239b47de80fb020a3f7c57a92450ada12b425b87770f12230ca1392271f360a840e482b9251621bc4388161103a22ac405889b038201ac21e8143080e0f8207dc5b102ba04942a58e691cda3f7c57a86fd2446273c1c040679e5e03040268ee1008a3f647a2810d006203ec03388192206024c1638f9b021a00c4033881b115212bc21e95031fbd00060008fe281f73cbc0228fad0c6a019a026c04d08fe2bca026cfd9005e3cbc136804d08f254f407d8f8702923d12026c02f04da39a47368fcb02ae057409184fb009a08740dd8fdb1fc6058499291cd1d11) (ReplayFast.packedGroup 6 0x3f40fe8f27058228d405340879e6a3cc42338f2d017e181423386bd07de3c9c18a8f2a80cf01340338faf1fce1af40438fe71f9a2b149bd4087a696180c9438f5e80cf013401f81890d36019c0439523269610cc07e808d082a034488c82c3016f27b404bc16b02490236239811700a24d2ca9181890d3616b426d808d01a2025c16180b71475021e033804d158a4f6c0438fab1fa23f3c35e95790b3e20b44678bfd0b8a3f5c044c4110e661e5c3f3408781125514043408981123eca033d3f700cd02de27f850d0a1628dc4c694df1489029e219802d082a12a404640978d36034405b82c3146902362d6854b08661b9419f8df30bbe0d641b28223252637fc066952080cf01340338ff6810f03ec7f7406782e63f4a026c03f0d36097c9fd93b1009a0ac49ed832706421a9482090ed290a0af4043811108b202340338f2d1e664ffc79d408d9f9a3f949ff8fec810f0ac412f8321064e0fd417a80751d020d1c0bc942705e5019e6a980671f9e06a47eb406780924d7c45e882f012e05ac7fa86bb0e660bf2026cf3727623fa49fd93db158a4fec02680671fa23fbc7d0804902d64864163857480cf3f4c0249169117a20bc7d186ff058e025a026c2f500ea097c01f808d055607340fd8acd064e0c84370838907da0fd48d1403b8132000401d8087009a3cc47928ecf00ce4fe49ed8f2d09f23cca033cecf1e523cd435e818a809b021c0338ee3009a07040de93f91fcd019e0438107021e03a49fc93db014e00cc0e0806681d3021c0748107021e09d4094803327b611a4033d4c700cd04a634d8f8d1f06065c12282c307de0bb45be41079db6041c9fc93db1dbe3b940e080fa820f3b6c76b82751dce08fc35e8b8881d3021c79b8ee91f1e127422c88831f69021e0c4869b010e03a47988f251d9e04a4796810708e242d4a688f331e761e5c2348f2102fe059c4fa80251a3d041e07480871e623c94767810f03123cd409e810704ba3c9c79582291e41041e7998f251d9e3cd41218f310d363cec35d87330f2e041c8b690f51ac104f67678f3108da090c1f78f2700da206c42e89bb054e3caa094c12901733ccc05c8d40825300cc1f78f27203e206c436858d1e5503a604381291dc639c473a8f89008a04f40748fe708e2165485a8f9d1fca07240b5928b054e3efa074cee30066090c0a180e91fc9050e02283ef216a3e7422c82c70c8904f67718f891f9a050c7f293c5104e21b40d0813d1f3906869e2882b11aa05ac12e8fed0b424c9a0a1c3ef1f3a4a64413886d027b0ae47df4129827a043c0438143032e00cc2348128832f06ac7c54143821e01141f790b508b2050c0198149a47e281440c8163220609fc0494143808a065c7c0413d810e38dc71c8ed702863b940b5813d0b2a068209eced7028606240a481b104ba04f20d8cee71dca1a6c77686bb0e661e5c0838d6921ea1ee471941499dae050c772816b020a042c768814903433b6446088bb1db90526156942703c619ec21d92e082870fbc09eced91dba3b4c153815504a104a6a638a05024b058c7b04087810e3cda08ccee903563fc2083c9a5004a314a074c1bd23a50306625826f1849029e0a480c11f09021e7f48ee908d23e3c019810f00c31bfc502403b81320004030803b08fe021c7248e4b1e523c9405380d926965344301860d1e76032435f864d1e4d036679890b51e661a6c796845b29a23cec20886bf0f2e376ca428e02814f3cdc043c03b08fe041c85a8095010e548c9a594d1022e364c301860d014e032406c9579104e20b443688ff26ea094c7d340d99fea3e7c35f864c8193023409240a79f2604a47c540878076041c04a82c308fe42d402f869b019239c473a8e731cde3e247e68fe5221205ac413882d105601bc423885d10da21f442c81190cf63efc20582a9122a021c18486bf04663fb42e2878f23da179457085690ada12b40a880e903363d7ca0d80a7073e2612064d0b529a2032435f813c819303640648fcf2af220b443e8280827b3f5c7fa845b01f503261619109105a20a443e88b7122a4c947e0409588fe42d472e8faf1cbe03447d8816b0b3e0324a91934b29a2130c3068fb90f2e160c46d882f012a0b1c7ca81258cf606bc57091fc819342d47d88faf1f56032487f410780763ed409281071fd1049623f934b29a2180c7c78fff0d7e0492094d5792506094a092c2c30d4e240443f89151f89041e7da803b08fe03c685a8fd3028603ec7f840d99f0a049407d8f8a80771a6c06c8f311e523c9479a86bd1e6e03c4a91934b08e64d44301846700760bfc2578f1f0c9a00f40fe8f2681e33cd411f86bd1e623cb423081071e4e179c09e83ef1e65036634d80d91fce3ebc7c486bd047e09ac7ce8fe901e23f34a91934b08e60fbc9a88fe503fa55e47af803d104e150c7a340f18092081c1548fbe81b31a6c06c81b101e200f409481a11f1a3f44a91934b08e64d440fe8f63044e3e820d0c69b01b206c40788129007a1af40e29523269611cc9a8860303fa068413592871ead071634d80d9036203c409486bd053606241f78fcf02fe05ac5ba4129807a03440948faa81e307147a58fb3058603c47b141c5838a1af416181df047e07b49a5860308ce179c327889111d907b67a18ac5061d077e79e80f11ea907167a08f831f56042c01b84af08ce))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc05c8817067e123c06686910c224cc2021c4eb022e19d400b806302be04640578129011e05fc9d7804302fa1e243c8805d012205a68948817024b05a418b92ae8123045c3c48675002e13ac094815f011e05fc031868f031602ec092859b0121062e33a86650cae08e4296405da6720cfc02e9055019905f603181170cea02bc00b93af008613ac0af81190252023c0bf86910be205f442084c10dd202dc32b881702d21ac20bec67526720cfc02e8ae0825311c48d940af89d6045c031815f0232023c0bf8139002e19d4057842f09ca02dc05c94e9102e0cfc0668555089204a2057c11700c6005c05794e8827719d449e87230d2102be08b84eb00c6057c08c8741027202bc3c4879102760044011818b02d24abc18b817d2251062e0af808f02fe205a0bec67502d22a6c95786b107c6185410485fc827719d419f848f019a156c48380ba815f045c0af867509d64bb434880af0032210438c917b0a2228f2057c1170cea24f4348940500c6488402181e305a613ac0af81190e820cfc2a680cd2aca02dc226802d015e0d6c1b3842d015b1edc3c34063822e005c9ed8063022e19d400b9339011213ac047817f02be05f408c842f09ca02b419f854d0a9e03340c294db091e155497686910be60ffc32a82b3065e0d8c1aa835f059209f409d87b71a120c8c68c8d1707460f141d241858a9e19d403a86910aae02e203ac0750d55046600b85790f1e171408c417d82be023c0bf8675002e4ce4982952308e64d2c98e8d9329a218543a0842f09ca02b419f848f045647f42a6807d207e488457792f501660e8c7a840ad938602b44f94125938a02b44fa41198ada1dd42b840758f6e03341b28ad280c7045c00b84eb011e0bd49d893f7208201d49ed815f0e8205fc0be812502160464031828b204d049633a933909d604940ac8b2b12820b541158b54824b04947a1417d9f823f0c7e4816b0e662dda0bcc0891dd606ac7f9417381123f820abc0891fe6561c7ea41498112550c7b340d385ea034a0a1d0f52782038209ed5871f7504d627082d52a5504be7b095871eb504a659a8bcf09e22f32069c2b701a62e52092cf490e7a3d2a08dc5ad29b50466ac38f42822f3f7c9ed8117023103060dd80970182043c95641179fbe12749ed93f708b23f147f88fd316163d92088c219157603fc0be83d504b2125413440c19dca43fc76f4091812e044427581391bde055c04892591056216446a81a301823d6c0a98f428183055c2758463098e3bb42c187cf01810446085810f1da1041e23f94d081fb1bf419f4089811e022207dc8711096521a07bc05f031503c601f812e81d317242fc40d9855e5052069c2f506fd03462b980b4819b1244a8d40778dd20a5a010c35900ed004e0108012817f180400b40bb8932005a05cc49f002d02de24e8016815b285c40881531ec2022c0b58f20814f200435a4099a8e20772049c02527fd023677684c70d7e04d2044c4eb0001021e156824680cf4f9c017404fa08a013c77b4061806a11ac53a404d8c9e23bc476885d11664b8c8b4403b8216084a000c001013200ec026806100ce3cc4767808701123cd49fc93db01723cb2044cecf1e520624798810f08da09140368821119e0234799808920823cea046cecf1e6211b4794824500da2064459941d1e5a1a6c2a585ad07de3c9c17682c116622df43e98a70810f01840c4869b0562024c03082b100ce3cc434d8f35010e3ccc0538f3b066e06ca043c0671e6a01347678f3100c211a4158810f0b5a021c79d83450b461aec72b40878b5a00d47258e490f1e40844068695099a12b42f286fd02a210f478f88ad116220dc411928e80cf018402681890d3602349ed80671dc63ebc7f282c3234205ac416882910fa20740438fe7068e4fe40e080351f7e549c8e9840b1e8e08c4020927105da02565b481851755021e35e8245062210448208fec80cf013404693db012a4fe40338def0382021a04ac04d011a4f6c04a810f03563ec48148fee812b3b9c76d8ee52af220b4467808920823bb2044c59f0d7a0222046c06103121a6c158808d012709842f99549275e20341018677198e19ac2388094811b023403082b1009a1a6c053833701263fb47f3939f1fc9024e1588093008a56040d5900d01a63e7a053c2b10b8a1e3c12e880d0d2a17dc33c81b521221d5c1ca951881273b94773869b066e0d140d48eec811b018402683ef216a11640468092812b510481c862281273b8c7ce8045058e024c413884710da3efc7af816307420554131408d87de0234022810f006a0522046c3ef1db20b1c76c8edd1da6058c1d081550159018679b8fe9011a043c234803500c102360268ee8810f021c87f8fb101ee448a043cedb01f63b92033cdef1dbe046c7d5404d809a019c23f80871e52023404a80d8811b3cdc043c067010e023404ad52300a24bda046c189009a019c23f808704ce023404a90b50d364eac17680a71f3a3f947df94511ebd029e16180a7216a062405d816b02fe0662053cda31a6a0c1c6ce408da9a210ba043c067011a4d2c306803f031a548c23f804d03121a6c04382c3216a29445778a090dd215341768687067e446405b408d9fd2019c23f80f1010f01347da4067809a00fc0c4869b00ce3cc47258f291e6a3cdc23380872a464d2c02884730866) (ReplayFast.packedGroup 6 0x39a47b987e9251a3f8c7a28d2f1f7a3f7435e8914804f023c7f180b500863f6404a816100ba3dcc0eb81bf1e8a3ef419c80450a4600dc7368e691eba02942948f9b010e009c0e381d3101201dc37988310f1205d432c4095811e02247f0816f1f7a01140a3804987de3e6a022c0431fb20114024814e811f01747b980431fb239b40448fe11cd209743c788991f36530c2f28fbd04363d1202ec0951fc602d402e8f9b0cf602c404a8fe31eba058c0c480431fb239b473485230a963ef4207808f097612d4127927c811f2fd47de81d7011e3d140af84650672326c4fc8c5680bb3d740b1805d1f9601240448fe103ae0724163912702523ef2058cf5d02c601747e5804901123f8415082ad27663e6a04acf5d02c601747e5804900863f640448fe11cd2097411d8f9b05424eca02ecfbd0312010c7ec80891fc23d745fa809507de45840ff805d1e8902560218fd901123f847348fdb012a3f8c12e823b1f3603ec0a240959fb602247f080431fb203ac09e8ee1033a3d12037c42f1935017602e882700de21b415c809480bb041c16382b9224a21c477e84251096017204acf0306ee417a030c16b02e63f7cac08fbd011e02240c582ed1f363f8416380431fb201847ed8095030e3d149998f5c812b3f6c7d6808f012a3dca030cf9b03163eb415280431fb202247f08e690a4601847ee834701623f8c0a48ee1008a04b20a4c48104ce4d6488393ef24ea320a030c0431fb202247f080610d7a3b840ab814883173e6c0218fd91cda022473482b104763f8c0c6818b1fb906369d784cf0169062e73482b100863f6411d8fe301123f8416386bb02ae3f2c3098ee1008a44943549491041a3f6a0b9c043011e4f540008172825b1afc096416b83163e1a04ac16b081602520c5c043011e4f540008089212d06162f4859102fb154c3b5833e82af18140ab41798d7e51320b9c0891fd505a67d682c323424a7c9188efd005e0de20adc3df0509055e16392852531054e0448fe11f5a4684891814f9dc205268b08fca828b0ac41568f8705723e6a09ec5a104f504ee2919228825f19ec15791d481fb05740bb854b04aa26e4555922b05de0d7c045854b01fa4f8a094c2a71f0d0496610875f196d046e086902c823301bc4368e66800b091408c8005157d046616086bd048a0c3455f887b001225a2019c23d0066207442f93bd2a65045e020824900a60842083cf032502417a044c0430112045c98181250232022408d810700863dd47718fe51fce00d40de8ab8820f010c044811727ee041a08dc04301123ebc0218089020e04a47f48f751dc63f9408d93c482534fdc08b41198086022408b93f9020f04649818107024b02240218fe90112010c04780751fda3dd47af816308260fbc7df82d31f3a0e8420789f113f229aa083c125023202240218fe51eea3f347d78fe902d644dc4158859104e217433a808900863d7c0948f9d1f7e56040aa8f8928b20a1c9df82a91fda002c7718107222e3f9a094c04301123d7c0a78fbe824b02240218fe51eea3f347f480490112010c926811b904e211c7af8fbf02aa521ca0d8f9d073a0b3c0dc41198112010c08bc01721850316888802e80e7051403940898112031206dc5a108223442062d3d51fbd03069ed80168113005c2df80b880bb02940a98c808087010c04480c500b902b630a80cc812f1dc4126833e8123353c8a98e1a80bb3f7c021d3030085016e307805b1d3d010e04480431efa010c7b993db0122017433a80431ea63dcc275809713121714094409180863dcc9ed80431ef2024476a8469006a3ddc1bc80ad2a1e3db2056c04301223b547a9805d1eee0de404b808f02fe3de433a8469006a394c72a8f6f0c2e090c7b4866f2b0254c48bb8f6b234a47ea048c0431ea60244056811b260a025a057c7331a3902b604880431ef24f6c021846700ba02447bb837900864fdc05c8f710b36056a04bc0431eee085c7b840918086005c843405d9ef6010e021805d27b605ca02ec05d008605e202ec08900863f849fb81568087045c05c8043022e16b400b4043808601740604043822e005c9fc81170172023c0bf805d022e010c2758091015a10bc272809716d902b633a80ad0d2244143c885650ac246b424740ad8e82023c0bf80ad0ab215941f2925b25da19bc1698019280a04944ea8fc90f321c6c9508a3d06b61bb42718510815b19d40568817150210b46bb8389139d02b63a08675067e123c2a78555019a4bb40f181f3024a185451e871b01be35a40564091822e171400b405d822e005c9ed8117002e19d4047817f00ba024405794db0ab215941f292ed16a21a42057c117011e05fc02e8091015e19d4097816301b6061421784e513e60cfa06dc1172082005a057c01709d64c14239931d29a228ac2ac85630e82139492d8a89150e141454b409189d6010c08b8017011e05fc02e8091015e058c5a18155027a3f02057c4eb0086045c00b808f02fe01740978091811e05fc01e93052a4611cc06d94d1136610bc27280910a4a025c6878d150c8e344a048ccbd197632d462d86471aa9017600b8675276241049fb813b01721e242b2848f00ba05a2021c043011205247a740758b72005a031c0750d210176355870925d5010e08b801727b6045c00b867509d6023c0bf815f023202bc0948043085e)) (q (ReplayFast.packedGroup 6 0x7a011d04100c1007e2758107000204ac122805f0196002c03081250d82167439980910b8e0524087897916762e240a691668033032c005804100c20004845930327f6039c0a490d90252051c0bf80fb02ce043c2cf814505a60e840aa89f11846342c62c8d69018e17142b280cf01de04940a18d77074500060058085000204b4051800b010a0004096913f00c20064118808f01d6038490586750be61a44097878f0f121e44008802300b6083c09286f3003e48d42e3896502062a6a042d1a700c1006600c81292762018200cc0612606018400c847b08e204f402380fb08b200d40a4810f00d620644598d410109028e26580e080331274030400b8032002a03ac6bd01d9007e030813d01f605240a393db00ea032a005c14900c2007c07d8147001602169ed80ca8017002c09e80758a36051200fd3d500c1002e0058019a6060182005c061012a0004096800b08e2534474f860f216a0064066925b01c1002e005812900c204ac00f8107208203dc3608124803f028c09585e7001604a41218095000204b40a480fb021e021403a812501621ccc2d18a0f22d645b462889a9189e0504209925b01de155ca1d8c55003e37a203ac001025a052407d810f08d201b440d884701c201d412e8147028a032ca4380e681630254000812d014604ac2f3800b0252090c0a480fb021e049439985a322aa02c46168d57143635a40a0925b07d635dc2ab83a281634d5c8788c2a810b028c00581290256090c04a814901f6043c234806129a212640928733010a4d5c8a98c26812b436403040859a8a45b4620400ba7ee0182001cfbd1dc2000c7ef8f87007e0184005808b0096005c084809508b202c42f98267010a4ea410786cb039e331c33683a71b02044a058c459002e0184045804b017a4cf204ac09500c20484ac08064812b5604084800b095a3d1401c8159002e3f847368095081601841fe804b02423e6c16080b1092219dc33c89ad1fb2042c08c81ef10aa21e447b843d02ae3f74a2b90750336166c2cf8fe302c23f6c4448a532ad60bac25282250229055e35e86a70c5a0c2a058c0171fc20254030803b0161045601f85f304ce083c9d4871d21c21302084ce6d0016005c04a806107fa1bf4162803b1f363f84058c0b11fb501bea1a8eae80cb3eb41528f9a800701947708189000602542058eef00c206240058fdf02423f6425b84bf0096022c01e83bd1cda48a401d8fdb0b3e0cfc2ae85551eba32e40b380690266318201dc08b0701000e03081211f5a01bc0eb8061024200ec15d83ef1fb2002c2568f4502b20ce40858003106a215c0c88fda8077075c0058a6d00c2048401d406f83ae002c536806102420acc01dc06f03123d147d68fd9067200ec205875f1ad5019603284bb00163b82032c18902be019477b833902b2075c5a58ef702b226c47d28349069e0e2453683570dae15c42d585c11e2a1edc207873880cb01940ac8f4480cb06240af806103123f7c0eb800b14da012c090810905660fbc08a80650ab6155464f8157193615440ca91c318ad055e0c4806908710426030812100de075c0058a6d022a31fa037c2a91f590196a46872500dd00de25b84bf1631002619c8159006e0aa411e810902ae000c0f088370012207c032415782122184431883710422a0c00381e882a7015c47d4027804e1b0a0a7c0271e3d05260138f22828f009c7904145804e3caa09ec0271e5904b60138f388257009c79a4129804e3b3a092c0271e75041e0138f2881f7009c79840eb804e392a073c0271e4d03860138f368197009c79940a3804e3c92047c0271c91002e044800a805b0184090802f1ee5002e0308121005e3dcc7ae8fe1012a3ef404780cb01d63f7c0308121005e057c016804b011600f41de840b02a2002c43b88531cda3f6c1628167031e3e1c0f38fd91fc615dc7ee823f0d7a0c4a016c06105523e1c73682c48017223c459884500c2012c0458121005e032c0af803d077a02540758fdf011e3ef40a88e6d1fb60b140b384b1119a3e1c051800b005a03ec7ec812b01c226c4073886110b22c0c0f3859b1fc652cc2a2857708b211dc2618fdd08863f2a073c12b00c2012c88b80e7232a3f7207dc59f031e519c86288551f96130c42e884f222e3f72075c08f07de3f7a047c08f1f35039e0e3927b183d032e0658fdf011e3e6c1f7866302dd032e0308121005e3dcc04a8fbd0816032c7a281591fb2042c257812481970184090802f1ee601847ef8121005e023c06580a31f360fbc7ed8f5d01ce21144298fbd17ea059c04a818f03ce3f643318fe281cf2fd425840cb811e3e6c7368061007a012c045802d03a2451c1de946d28060dc204ac06102423eb2047c06102423eb403081211fc23f7c0178f73012a40840478fda816351447ae40959fc23d747f186bf00c204840178f73289e3ef2047d4531eb9022600b8fde810f021c6198d8b0a123612043c087186213f46c4408789e213bc61b40778196005c86686c1215901860138f2e80bb3e4421e40498386039a022c185067d010e9ea8000804f05cc0308fdf008a02247f080271f5a010c7ec8153104e21b49ba8048808b02247f080271f5a0b0c0218fd903ae3f6c7ae8045293e0eb47a2404581123f847ed802702d220ac46a882d10fa209c4238f5d1f5a0b0c0218fd91cda) (q (ReplayFast.packedGroup 6 0x10e2042c0192a9a37cc04240cba7aa0032054c00d01524f547f540a98152000400691a7093e3fa47af82cd0bfe3e747c485c71eea095c7df40a9801a02a49ea8fe681530004090843f001a1bd400680a927aa3fb2054c001024202a401340a180024c2417a8221045a018424f8ac90141031e05f865f0cfd02fe05f800081833df47f5859f000204840138f671efa3f541ee8fea817f450c192809f00a604ca022c35b107d00367ef8001001a018400b80b51fc6109ca8380670f4a00ee00c87bb0ed6192a006c00105ea39b411080451fc6003401d878f20424acc05ec6fd02bd003600682f51fb601147f18f731eba39b4110825d137e3e6c7de82571f0d00360008f731eba3f6c0b380451fc6005c00681211fb209743c78f9b252a3d147de82571f0e0104aa48f06808b02d400c87bd002e003405e84d50a9616ac02240bd800202f40b08f731eba04840138fd907de043c2d18f9b17ea3ef41d0840f053a067a05ec001002e2a2c006c00d000102de00c858b0169013e027811a815f2a2c00040a1800200849ad82d9013e19fc30f86e70cfa4faa04acb0721b9024e9d8802680eb3da47be8f7900ea3dc2045cb3b166a0c1c59640899eda09147bc4079856e01e40004085891e1a42039c473004d01361d189d501dd00be1ac83910881009e77480271db25604026402781123b540019041010a009c158804c804f3bb40138ed70252022476a8003010a127c2d68073005e022c2ff83451dd63b8c77287972b123b9a045c0891daa4f54001408581123b540018085004e3b5c0448ed50006171471b878f19d63b7403e80891daa000c3c785c50ad212b42b6815119d602dc0468edb054a00047758ee7017a0b0435e86790cee1bf454787a31da251f4771810b023221e2044d3031dc1013676b80279dc2009c026808d05ea088404481290116410424f849d260600ec19f8025091e15642aa8691125619841ae83691c8e10b41d14027825219dc026808d004202249fc8623234e127c2d6814b208200bc2cd867b004e3b647718edf1dda3b943cb84c71c32385434f857d11a221b42fa8edc8113005c0398128809b3b74000804d1dc101ce05f80b6809b022c0eb8ee701123b940498edb016e09d403982a91dd61af40268edf012a3b8c0508ac91daa167c2e28d4e81433bac7728eed004a1e5c6b14095816e3bac772808b0b9a434c76a842f09ca3bb401280ae809b1af42f3860508ba0132049c0891dca3b9c045849f017e008424e859b1dd6025423785cb1dbe18840498eec812b3bac462914323ba026c15e8ed9117605848da887111aa410410a85808113025476d849f017e0084044849c812b075c17a827500c202842058ee7047e0aa41f78ed90566069c04a40898b660222042c08526063b52042c0b701823c7476d808d1e361af45338084818302dc0468edb26063b5420880c71e321b0406040c79db64c0c76a84110d7e03062178bd6816f4f540609303016e04a420c8ed50cea4ce40468ee31c6e3b942cf85c529a24f742bc8765091223148128ed300e6059c67f84a72aba14446a48c29207e13f43868d50816f04a404687410832022c33a80b701721224462872b0872123c2a787b713820e8c776408da7f2469c04640bd81160cfa046cedb02523b8c76f8e391c6e1da49ed90411dd600bc0a5808d1dc90226244808b00ae2a2c2c4858508ae37cca89406180c20002028c54b00a214cc29381230ad1018605e8089011609540be8060817b2b247ef80bd0196033c06d80c70112092a06dc08901fa45ea067c0cb017a40f428f81770b7a52a436e906c819740847ef40c785ea088478540bd82ee16f496740898b76022205dcf5102b23dfa058cf1500060044844407985c601e2057c7971a79028e31094b7281102869ed8efe80c31ed40bd8060805f022c0124011802200ba04ecff11dd23ffc7fe8fd3045e3fa204acd2509ae349a048c6330c923782047c40301dd010e33a8419013a03342478042810b13945eb4067a5ba1eec030c403013d016e22b8589093d010e99886908047015c01140318d2e014c0c082eb013d008ea558456803f4b2c1808d2b060a34ea00cc08b000100460908060800b11ac002400b820a1772000c0610002010c096400180c2002c000801129d1002e00f8107002204f400c805b0196131c2758061000204ac00590412606049407881490e661b042088e171bc62704273401f802204f400c805b0196131c2758061000204ac005904104be04940788733003e385c56c8d4d0c7e038470786750141007e16a84e70202454200cc06101f611f42df80bb01c1004602d80cb00460494030800b002204a49fd806702921684a9184c30032053c79f814680230004095809501f611b400c814f021a008c092873300b6032c2ce80310016023c07584af0a2e2324454843d01c2179433a9531220a47f4008801e80b74f6c0304051a7224f049324019800204ac04780610032436407d80512606052485a8111024a1ccc2d1805b0a664e44932405b80c216b4575841301c1014607d80010256041c011812501c21b0439984130e822c5200cc061000204ac00580cb0032041c02d81292a2e11cc028814929a22a8c0a3817f024a059c04280fb0eb2119c05740858b7e10bc06d405b80c2016c86c80fa80b70064011800b0082) (ReplayFast.packedGroup 6 0x13e005805f009d012603480c721b201ac063811100d24fe402885ad260601249fc80af03f20212024c0c7022201a49fc93030cea031c034849f00b6015c0a080af008a41040aa81470202012202dc05b015e225c0a6405b823602bc02b86ad00b501be00d80ab02f901ae24f80c680d3031c03493db01b501a6063806f019e01ac8d380c100d2051c11780ca80df01ac086822102f60442035c05f29d2031a034d041018d01263ac804c805b0154073402189222b8424f81550d21004e085814f0cf6063a008c1570291002e0058fcb1cd2004c05780211fbe005c005806f002204a401181f9094e062c2c484db0dfa07dc91440119fbe0044005806f0cf606bc57086830229008600980490021004e7ef8061016a39a40ae8011001601bc4978fe28023031c0058fcb00220624001805f00263f7c00b806b03fe008402080eb00ae06240be8fbd00d2102c5c0402183fe04da009c011000609147ee40118022002c7e5401180223dcc25d8fdf002e07fc0ae956f02dd0046016806a8017031c0058fdf1ee60044001911f1032223c40d886d002e00d47368e691fc24d0c9ba8fdd1f360fbc7ed91ab1fb212ec2bb8fe300423d72008cf8700163f7c00b8f73000600d47368e691fc24d0c1a381171fbe005c7f08f9b0582002c7b98003006a4d0c7ee8e69008e3d747de806528a253347ed881902e240347ec400b82ba035c7ef800b032a55ba005c0d702ba002c0208011004e018421f8fdf006a03847ec84bb0b86049ca6194a303064b340ed81630026479c18140d782ba002c0208011004e018421f84eb08c604d424280d71fbe005c06c819681c3005c008802700c202d40a390d12686433a06cc5c9096e12fc275815d24561e3c2a78fbd01b20ebc32183431216067427940d782ba3f7cab7819880170044013843f02ba03847ec819f1a8222d445e88a91046035c0cd84ad0016037a0cdc43f1fbe005c0088027006a01747348f87032e179c0748fdc81af3f7c21f80e11fb20044242806102ba0cb40cd93b701ae06642e480e9136613ca0cfc0611fb5067619689b301d21d520cdc43f1fbe03840ae956f1fb206667ef8017032f004401380611fb63f841178fe281c3057403084bb0b86049c9a981bf0ad603844d891ea832b12ec7ec41918bb60802047c157072a041203cc78f2a5d0036006837e8063003403c4001801a00c4000406780ce0002011c00d00460002037c06f0001006600c808e831f003434b800080cb0034032408d801a02320c6c0190b69010e00080190085052e0a58000818b00340624117822e000204bc019012d062e00c8380823b047400041378002006409b41878032003415f4025803200920c2d2130001035600680d4830300343684077801a01da0bfc00d0e4905f621c800082f71da400041778eca00020bac00d09c905ce18c800082e30bc400040ef803203ba034c00d00d105ae00681d882d3003491d4167a97200020b2c00d1705058e00c91fa82c300344e0415b8032125a0acc00d2991055e1c1800082ab00642474153803212320a7c4190001053600c8c3a829300344354147801a3ee20a2d2e5000103ce079800082874db40004141a806000209ec2df000104ce6c0800082630034a568000825b51a4000412b801a51ca094c00d26520002092c8c50001048687d800082374bf4000411980320e1a08ac01923f9044e900800080ab01540004111801a3ed2086c00d1cbd042e00c833e82130034175410785c60002082c00d0851040e006842e8203003421840ff801a0ada07ec00d056503ee00682ba81ef003415a40f1801a09ca076c00d04f1012e025800081d7003413a409f813e000204dc09b0001039e8a1800081c305c400040db801a3ec2067c00d1f6d032e0068faa818f00347d640c1801a3eba02bc0570001022600680888147028c00040bf801a0a42029c001001a0dac02986968153000402a86c4814334b4699863b1a61027600c80010e1e023c04f40879aa6021c7f3406b8916014600080191b024db497e8a8b094e09da024c049000100863cb85a129150036000800d00420b6404f80a126b6048424e849f27b6410406394e8804302a4275800d004241047ff806b0262027403085ad216a01449a78f7a813b0004010800d20823ffc7fe806b1fee1aec05484eb02423fc404e87970b3a054a035c001001a410401080a909d604849ed93f90139008600693db0002003424e849f015213ac01081210b8e01ac24480858002015c5458439010a03fc872406b8002003424f85c7059a02a427593f90bfe01ac7e78f5b1f323e147b882571f7501ae00080a909d600349fc9041093e171c2cd8121004e011c0358d41018222f441180bf201a3d4a05fcd411172235426390c5045e3dfa035c0010242009c023800d015213ac2ff849f0b8e127422c8f611fe63e2c7bb8035021e032c40d8855116a01ac98c84470462090411a84c50992181c05f82bd019e05547e040cf80020484013800d093e171c7bb810f20823fd41668f9f1cf639dc7b0859b1f82103c15383a107b6067c0ad833b02ca1de436940cb80020b347cf8f6110da07947e040a9801a02a424f80cb0b7e3f92065d3db001902a600680a901963fa486c8fd2819700040548573001a008424f849d01963f3402b93f91516021422b80ff2606)))) (q (q (ReplayFast.packedGroup 6 0x155c2b2801b00023f2400f8fe32606042c0d7815b02061a3400a91db14064b0407a401f9f9216fc06785c3020605fc05d8b4e8003006c00085bf016900062ab81af0036155c0a7878f003e4c0c085815b02061a3400a8a0306b20d5c000401f816a006e2d58010802b1e443c78013225248dc012801f002a15942b387d10036060401480ed00aa082c50880228053007c009805301cd008e0148fec802b004c00f80530f1e44a491b86930f221e24011804f01ce03b40958014809f0094027801a802b017c02a820b01ca417444980150396042406e952b06d2026202ac21f0189014e02a804b26163bcc1c580c480474c0c0058fbd22ee03d4449838b01da3bcc073401f8f1e44a401292370d261e44009801f2606002c7de8fd9069e008c8bb80f480474c0c7de80d9018e15942b3877100361d1c04092cb0235007e3c79129004a48dc009802300a61f4400d81471f92007c965805b0ace019424f80d680cb028408d8fe680b71e3c7e4923711b21a4c2b5917701ea0cb49cc8fa506ba1bf2029c0130f1e44a491b804f8ba6127401dc053005f04940be40238102012c08b401b8fa2127c05840138026127400d40218eba244200dc01700421e3c00d80230b9205b401d87fc8047006c010878f1f7a002c00b801300461a5434885f30bd6488407e802f02d600ac064402f9f7a07ac3ff40238cf619e433b813100ce047c3ff85f324421a2c01781570209006e010878f001601842d7801a80433ef400b801302de01840c583ef020605fc33b806502622e54345811e8027004c00b8021004600b6030816e804705fc08180c717ae3f8435f8fe28043004c7de800b002e008c01085c90b823f6408880eb009e2ce459d80c71fc23dcc34e840b02521fcc5a040218f1e004c005801702da1ff401d80610037057c2664013a082022c0168471234e4c0c011849f0b5a052c01087910aae15840aa81af02b61a3433580a90026006c96d836900010086045802d0b5a00949818103011a469c1d1805b035e3a34010405b8b5a4c0c081802507463fd40a5809702060e8c7e4859b0772016c0ba805680b72f545ee8bcf0d3a15ec86b8445217d00b60a7933b02f5008e396805b0046022c238817b0059008e02d8657002e01a48f6867b00d61124011406b802e00b6858802d0c4501a600b805b00d6188c03483650f6a06343dc406b889205bc00b83ef004501a600b862306c205947f180b71f7a031c2068fe1002205e47ed405b8cae1cb4377867723da016c7f1867703161cb437780b500b7008408540578b8a3dfa023c5d50eb20e549c8835701fe45c40fa4035a08203ba019d3db00923ddc0198f7108be011c01a8f7d1ef6016c02b8083243222d445e886d104601a4a998f6880d30124ac08f6b05ba3dba02dcf7d1ee23de403480cb2b023daa02bcf7d1eee11ec49180250c623dfa01acf7b00663dc4023845f1caa4f6c7bb8035011601ac7b58057010648640bd88bd00b63de2035c675008e012408981071ed21acca9986032391015e02b91a71ef1015e0198f71006a0124045806b00da038440d885d00ae26ec0bb8f6880db053c9ed80331ee2117c01a80cd0c06111c45e805b90460382019d3db00663dac9fc8f791ef6016c0a786751caa022c03691ed015a0452036cf7b1ea6053c2a6854f1caa486c7b482291edd016e0198f6b00923df49fc8f79000a015e1528f6e806739540458f7b006611c40a1860d019100ce9ed8f771ef211ac0198f7d00ae11bc869802526aa3dfa02bc0331ef6015c04d81af094e016c219806d21ce127c2ab8a0680db19ec9dd811d053d00ce7bc846b01123dec0d7867b00ae4f6c7bb80350092059c089810723863da49578f6f07aa06142f380ef0552071c86991170066020c43188d3104222bc0b9806d0a0610f2045c49f26060d8c2d6808b009605f2045c35506be4c0c2e281010dba4f543aa85ad04420d8c196833300be022c7508ec7082201342b2856101be02cc74b408ba7aa4c0c2e2835f0b5a1bac3db835502021b743aa808b0c123a92045d3d5260617141af85ad0dd61edc01a835506c6017c08086dd0eaa364c110810f0c123fd48d58eb1026611c409a808a81bf037c071805f007904d605480c48253000c0c4800b01d602bc59a4127a082040a08bc0a9031d041608283ab04090046041811727b6018400580c71ee63ef4777804f02be004208dcd330a0234a2084c2950211045e03093db0223000c7b9401188160042086c39300bd00460308b2b00222d3a076c35906ae0422060c04b01cd020e7ec849f1fb216b42e2809d01063fb40608e711cea3fa40a7817b0e82155c7f386c10f95020e7ec85c51fda16b47f28feb0f2e030435f80251829009e025803d0136039c0418597004d0146039805080bf017c09f40eb80be04e2062c05f01d9020602f80ea804f020401340838106009a03fc07f004d01ee03d8026817311fc0134075818a009a01ec03d004d00fe01f80268097012c0134043808602e2034c07500d101363de804c816f005c05b402f872a00ba002c00500910386035911c809f13ac02740db8d12064206cc77d018d035e38880c6819f262c00540cb8a7a0122057c00b2089020602580808107012c041407f809601fa046d3b1011902ae0059046810b002c7a2406b848a012202dc05708ad) (ReplayFast.packedGroup 5 0x22c0258027007a04f405c818700fd00260008f7a800b00047ef4003800216fc7ef4001800200540c4801b0016031c7de80030816007c01087bd0046001405780eb167e2cec00487fb0fe6004c59e8b410dee1d743bd89271242244c49683f114422cb4598839100a900260c48003001603ac0578fd9166e167c7ed4005802a0624011816b0042006c06380031f7a002c00b80010b8201e425684b3097200ac29d92290d2a0a847f0808500123e1c02c8347000a3e6a011c021000200540c4801b018e3ef4205800b003e005c094953b0b821dbc0d688068043000400a81890036031c7de840b020604a49368bd71fc602dc03b401f80162fd40af92b302062d3a00dc01503120004045801b0b5a062c2a5926503262a9c05e401b893e007c00a904102ea0624081801b000216fc3ac80251fea1274092809d01ce050401080730296010ca5b8023170202a40b4805901e1008e5eb8091179e3f9c26390bc804304d45ec8bd717ba2f6c5c086f700424bfa00fc0150312006c1ad849f093a16fc017401b811a469c0098625002a0624000849d2082027404780490cc2196c3338175246a03545c08bd717ba2ed45e98bd503ae08dc383869d23fd00560008015003e006c011930327aa4f6c820809d02063fd487883a28037005400d800125aa281c00f9303093a4f549ed803a803f007c011c0150037067c7b940158036005400fc08d260600ca00ac01f00364c0c00a85c5020616fc2b980010045009602683a3080a100c01287af024219d4031814e8047127404e81250746039c3a087592af619ec076401f803600549818056803700542b980b51ee617247f1401580020054009849f01a23ef400b80c71fc639a47f080851ee61d2c07480391fb205447ae84af036e02947cd8059140e3e1c2f286610caa0ce40a180c322fa017200ac49f002a15cc000800b018e005c7de80d11fc202147b986bd1eba06dc7cd8059140e48847c3823f067234dc0408075002e00047f1801b003e1b5c2fb81b511ea1d0c8ba401f802e002c00f802329d606d2011c6e90a9e4c7a00fcceb002e002c40388030eae0d541ab807d0f7642e42b4401b802e0354a0281b50e1a1d5c1ab839523d1005624f8fdc8003000424f878f1fc6005400080d1002e1e3c7348e6d1fb6062c2a5812309a204ea00ac78f002a006c01681028037005400b8fbd00021e3c3c4801b002648d4501801f01da0fbc0978fe3002e031c068840d219202ac84986bf1b6d007e3c78015002e1e24000801b0026280c1cc8071018d006e7ec8fbd27223f8c063840d00ee1f446ee8de30f66168c39980612109005624f80018f1e)) (q (ReplayFast.packedGroup 4 0x4c001800b000a03cc02f839b071a0d5c1ac80eb021a000407f80fb27b60514020953700de00d404f9147051e0564085855b0aaa029a009c015000600140058012802b0014000801502320064599871720821e4a00ccb2b000a002c00c83c9024e2cd200cc0011f89005600a8b2b000a2cfc0c9801916660f5c820800b013a2d0400d870306e900660028193167e2cac005801700320f4400dc1031669006604e92351682357459e40158016005400bd0410009005608181751669004e041810f0065000e001800b80020752001c1110126000c0258141180a026a001c04b02820304000800b093e000c2d685c500a2052c0098169014601fc00a803f01ed004e24f80c10b5a171400c800300a2012c04d80010016003400986ab0d6205f4022885102c21d640a98609007e025407b8b9c8027127c00180510b5a052c2e280c1001653140098015800200345d08b2f173e2e640238ba30c5e13f47f34013800200c2005c111093e00142e285ad009605f40b0809b008a0504a9b801300161274025809b000616b40a58141025a171406080010172028c3ac804d02aa158406d828f052a054c01f807b017e021a009c00327f20142005c009000a17142d6800300023fd40258141013605f4a9b804506de03e400590d520e251d4827400b8182) (q (ReplayFast.packedGroup 2 0x4400680090006005c087801102ea00140a88001034a215442b8847103a40340038ff109623d92004c00b001100362cf80011fe1001600580030002012400980f3021a017c1cb8015000a003455980d2800b002c001801301d600149ed806f002a03cc02f835d011605f4007801d228e09c401b810a802b) (ReplayFast.packedGroup 0 0x23f7c9ea80830012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33331 : (runProg 6 (evenMask 217) (s33331,get4 s33331 0) p33331).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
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
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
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
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h34 h38 h70 h72 h77 h94 h98 h103 h110 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u40 := (R u38 (R u37 (R u34 Z1906 34) 37) 38)
  have u46 := (R u38 (R u37 (R u34 Z1910 34) 37) 38)
  have u54 := (R u38 (R u37 (R u34 Z1911 34) 37) 38)
  have u6 := (R u38 (R u37 (R u34 Z1912 34) 37) 38)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33331 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3313,(R (R Z7036 u6 6) u70 70),(R u1 Z3 1)⟩,⟨Z926,(R Z4240 u120 120),Z926,Z926⟩,⟨(R u91 Z1596 91),(R (R Z4887 u8 8) u72 72),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2593 u98 98),(R Z5784 u120 120),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R Z189 u72 72),Z3563,Z7457,(R Z189 u72 72)⟩,⟨(R Z1063 u5 5),Z4508,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨Z1864,Z5090,Z1864,Z1864⟩,⟨(R u101 Z2742 101),(R (R Z6088 u6 6) u70 70),(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨(R u91 Z558 91),Z3825,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1212,Z4688,Z1212,Z1212⟩,⟨Z2235,(R Z5204 u120 120),Z2235,Z2235⟩,⟨(R u57 Z2952 57),Z6802,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z773 u77 77),(R (R Z4042 u8 8) u72 72),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u27 Z1401 27),(R (R Z4788 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R Z2406 u39 39) u45 45),(R Z5469 u120 120),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨(R (R Z3183 u46 46) u54 54),(R (R Z6946 u6 6) u70 70),(R (R Z3183 u46 46) u54 54),(R (R Z3183 u46 46) u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3357,(R Z7167 u54 54),(R u65 Z28 65)⟩,⟨(R u91 Z970 91),Z4310,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1649,Z4912,Z1649,Z1649⟩,⟨Z2645,Z5854,Z2645,Z2645⟩⟩,⟨⟨(R Z352 u103 103),Z3616,(R Z7586 u94 94),(R Z352 u103 103)⟩,⟨Z1095,Z4554,Z1095,Z1095⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),Z5125,(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,⟨Z2815,Z6322,Z2815,Z2815⟩⟩,⟨⟨Z600,Z3873,Z600,Z600⟩,⟨(R (R Z1250 u72 72) u120 120),Z4722,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2254,Z5297,Z2254,Z2254⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z6885 u6 6) u70 70) u77 77),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z801 u8 8),Z4098,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1455,(R (R (R Z4809 u8 8) u72 72) u120 120),Z1455,Z1455⟩,⟨Z2445,Z5545,Z2445,Z2445⟩,⟨Z3239,(R (R Z6967 u6 6) u70 70),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3437,(R Z7257 u40 40),(R u65 Z69 65)⟩,⟨Z1003,(R Z4406 u120 120),Z1003,Z1003⟩,⟨Z1773,Z5018,Z1773,Z1773⟩,⟨Z2661,(R Z5986 u94 94),Z2661,Z2661⟩⟩,⟨⟨Z483,Z3708,(R Z7799 u40 40),Z483⟩,⟨Z1152,(R Z4608 u120 120),Z1152,Z1152⟩,⟨(R Z2167 u98 98),Z5147,(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨Z2877,Z6640,Z2877,Z2877⟩⟩,⟨⟨Z617,(R (R Z3978 u8 8) u72 72),Z617,Z617⟩,⟨Z1331,(R (R Z4750 u8 8) u72 72),Z1331,Z1331⟩,⟨Z2270,Z5377,Z2270,Z2270⟩,⟨Z3090,(R (R Z6905 u6 6) u70 70),Z3090,Z3090⟩⟩,⟨⟨(R Z827 u72 72),Z4142,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1508,(R (R Z4842 u8 8) u72 72),Z1508,Z1508⟩,⟨(R u110 Z2473 110),(R Z5659 u120 120),(R u110 Z2473 110),(R u110 Z2473 110)⟩,⟨Z3266,(R (R (R Z6987 u6 6) u70 70) u94 94),Z3266,Z3266⟩⟩⟩,⟨⟨⟨Z149,Z3493,(R (R Z7335 u40 40) u77 77),Z149⟩,⟨Z1028,Z4458,Z1028,Z1028⟩,⟨Z1826,Z5066,Z1826,Z1826⟩,⟨Z2687,(R (R (R Z6058 u6 6) u70 70) u94 94),Z2687,Z2687⟩⟩,⟨⟨Z509,Z3775,Z509,Z509⟩,⟨Z1189,Z4646,Z1189,Z1189⟩,⟨Z2217,Z5178,Z2217,Z2217⟩,⟨(R u121 Z2936 121),(R (R (R Z6723 u6 6) u40 40) u70 70),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z724,(R (R Z4010 u8 8) u72 72),Z724,Z724⟩,⟨(R u91 Z1384 91),(R (R Z4766 u8 8) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u110 Z2367 110),(R Z5412 u120 120),(R u110 Z2367 110),(R u110 Z2367 110)⟩,⟨(R u57 Z3118 57),(R (R (R Z6927 u6 6) u70 70) u77 77),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z904,Z4178,Z904,Z904⟩,⟨Z1526,(R (R Z4860 u8 8) u72 72),Z1526,Z1526⟩,⟨(R u121 Z2529 121),Z5744,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3282,(R (R (R Z7014 u6 6) u40 40) u70 70),Z3282,Z3282⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3317,Z7051,(R u1 Z10 1)⟩,⟨Z930,Z4262,Z930,Z930⟩,⟨Z1617,(R (R Z4891 u8 8) u72 72),Z1617,Z1617⟩,⟨Z2616,Z5799,Z2616,Z2616⟩⟩,⟨⟨(R Z193 u72 72),Z3569,(R Z7467 u40 40),(R Z193 u72 72)⟩,⟨(R (R Z1068 u5 5) u53 53),Z4518,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨(R Z1868 u98 98),Z5096,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2784,(R (R Z6096 u6 6) u70 70),Z2784,Z2784⟩⟩,⟨⟨Z576,Z3833,Z576,Z576⟩,⟨(R Z1222 u8 8),(R Z4696 u120 120),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2239,Z5247,Z2239,Z2239⟩,⟨(R u57 Z2956 57),Z6849,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z777,Z4054,Z777,Z777⟩,⟨(R u91 Z1421 91),(R (R (R Z4795 u8 8) u72 72) u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2415,Z5478,Z2415,Z2415⟩,⟨(R u110 Z3192 110),(R (R Z6952 u6 6) u70 70),(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3385,(R Z7184 u77 77),(R u65 Z32 65)⟩,⟨(R u91 Z979 91),Z4326,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1653 u94 94),Z4945,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2649,(R Z5859 u120 120),Z2649,Z2649⟩⟩,⟨⟨(R u1 Z424 1),Z3633,Z7658,(R u1 Z424 1)⟩,⟨Z1106,Z4570,Z1106,Z1106⟩,⟨(R u121 Z2106 121),Z5131,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R Z2830 u39 39) u53 53),Z6488,(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z605,Z3879,Z605,Z605⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4732,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2258,Z5318,Z2258,Z2258⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6889 u6 6) u70 70),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z806,Z4110,Z806,Z806⟩,⟨(R (R Z1494 u77 77) u94 94),(R (R Z4814 u8 8) u72 72),(R (R Z1494 u77 77) u94 94),(R (R Z1494 u77 77) u94 94)⟩,⟨(R (R Z2461 u40 40) u46 46),Z5587,(R (R Z2461 u40 40) u46 46),(R (R Z2461 u40 40) u46 46)⟩,⟨Z3246,(R (R (R Z6971 u6 6) u70 70) u94 94),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3445,Z7283,(R u1 Z101 1)⟩,⟨Z1012,Z4422,Z1012,Z1012⟩,⟨Z1799,Z5029,Z1799,Z1799⟩,⟨Z2665,(R (R Z6030 u6 6) u70 70),Z2665,Z2665⟩⟩,⟨⟨Z488,Z3726,(R Z7810 u40 40),Z488⟩,⟨Z1175,Z4618,Z1175,Z1175⟩,⟨Z2179,Z5155,Z2179,Z2179⟩,⟨(R (R Z2885 u40 40) u54 54),Z6676,(R (R Z2885 u40 40) u54 54),(R (R Z2885 u40 40) u54 54)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R (R Z3986 u8 8) u72 72),(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R Z1354 u94 94),(R (R Z4754 u8 8) u72 72),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2275,Z5390,Z2275,Z2275⟩,⟨Z3094,(R (R Z6912 u6 6) u70 70),Z3094,Z3094⟩⟩,⟨⟨(R u1 Z836 1),Z4154,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1512,(R (R Z4848 u8 8) u72 72),Z1512,Z1512⟩,⟨(R u110 Z2477 110),Z5669,(R u110 Z2477 110),(R u110 Z2477 110)⟩,⟨Z3270,(R (R (R Z6991 u6 6) u70 70) u94 94),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3512,(R (R Z7376 u40 40) u77 77),(R Z164 u8 8)⟩,⟨Z1032,Z4468,Z1032,Z1032⟩,⟨(R u34 Z1833 34),Z5073,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R Z2694 u120 120),(R (R (R Z6070 u6 6) u40 40) u70 70),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3786,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1195,(R Z4660 u120 120),Z1195,Z1195⟩,⟨Z2222,Z5182,Z2222,Z2222⟩,⟨(R u121 Z2940 121),(R (R (R Z6728 u6 6) u54 54) u70 70),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z731,(R (R Z4018 u8 8) u72 72),Z731,Z731⟩,⟨(R u91 Z1389 91),(R (R Z4770 u8 8) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u110 (R Z2376 u102 102) 110),Z5431,(R u110 (R Z2376 u102 102) 110),(R u110 (R Z2376 u102 102) 110)⟩,⟨(R u121 Z3138 121),(R (R Z6932 u6 6) u70 70),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z909,Z4186,Z909,Z909⟩,⟨(R u27 Z1559 27),(R (R (R Z4864 u8 8) u72 72) u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2563 u54 54),Z5750,(R Z2563 u54 54),(R Z2563 u54 54)⟩,⟨Z3291,(R (R (R Z7019 u6 6) u54 54) u70 70),Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3331,(R Z7071 u94 94),(R u65 Z20 65)⟩,⟨Z934,Z4282,Z934,Z934⟩,⟨Z1626,(R (R (R Z4898 u8 8) u72 72) u120 120),Z1626,Z1626⟩,⟨Z2627,(R Z5828 u120 120),Z2627,Z2627⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3578,(R (R Z7519 u54 54) u94 94),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1073,Z4530,Z1073,Z1073⟩,⟨(R u101 Z1901 101),Z5103,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6138 u40 40),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z588,Z3859,Z588,Z588⟩,⟨(R Z1226 u8 8),Z4706,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2243,Z5261,Z2243,Z2243⟩,⟨(R u121 Z2976 121),(R Z6859 u40 40),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z783,Z4074,Z783,Z783⟩,⟨(R u91 Z1425 91),(R (R Z4800 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2429 u103 103),Z5494,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R u110 Z3201 110),(R (R Z6957 u6 6) u70 70),(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3412,Z7208,(R u1 Z37 1)⟩,⟨Z989,Z4362,Z989,Z989⟩,⟨Z1657,Z4957,Z1657,Z1657⟩,⟨Z2653,(R Z5869 u120 120),Z2653,Z2653⟩⟩,⟨⟨Z459,Z3641,Z7671,Z459⟩,⟨Z1134,Z4584,Z1134,Z1134⟩,⟨(R Z2140 u46 46),Z5136,(R Z2140 u46 46),(R Z2140 u46 46)⟩,⟨(R (R Z2853 u103 103) u120 120),Z6598,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z609,Z3883,Z609,Z609⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4737 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2262,(R Z5323 u120 120),Z2262,Z2262⟩,⟨Z3052,(R (R Z6894 u6 6) u70 70),Z3052,Z3052⟩⟩,⟨⟨Z813,Z4118,Z813,Z813⟩,⟨(R Z1499 u77 77),(R (R Z4823 u8 8) u72 72),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R u110 Z2465 110),(R Z5604 u120 120),(R u110 Z2465 110),(R u110 Z2465 110)⟩,⟨Z3257,(R (R Z6977 u6 6) u70 70),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3456,(R Z7295 u77 77),(R u65 Z118 65)⟩,⟨Z1016,Z4430,Z1016,Z1016⟩,⟨(R Z1812 u103 103),Z5044,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2671,(R (R (R Z6040 u6 6) u70 70) u77 77),Z2671,Z2671⟩⟩,⟨⟨Z498,Z3752,(R Z7817 u40 40),Z498⟩,⟨Z1180,Z4626,Z1180,Z1180⟩,⟨Z2197,Z5163,Z2197,Z2197⟩,⟨(R u57 Z2923 57),(R (R Z6714 u6 6) u70 70),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z671,(R (R Z3994 u8 8) u72 72),Z671,Z671⟩,⟨(R u27 Z1364 27),(R (R Z4758 u8 8) u72 72),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2313 101),Z5400,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3099,(R (R Z6916 u6 6) u70 70),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z868 65),Z4162,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨Z1516,(R (R Z4852 u8 8) u72 72),Z1516,Z1516⟩,⟨Z2481,Z5695,Z2481,Z2481⟩,⟨Z3274,(R (R Z7005 u6 6) u70 70),Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z175,Z3522,(R (R Z7396 u54 54) u77 77),Z175⟩,⟨Z1036,Z4478,Z1036,Z1036⟩,⟨Z1850,Z5081,Z1850,Z1850⟩,⟨(R Z2698 u120 120),(R (R Z6074 u6 6) u70 70),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u91 Z541 91),Z3799,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1199,Z4668,Z1199,Z1199⟩,⟨Z2227,(R Z5188 u120 120),Z2227,Z2227⟩,⟨(R u121 Z2944 121),(R Z6748 u77 77),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z755,(R (R Z4026 u8 8) u72 72),Z755,Z755⟩,⟨(R u91 Z1393 91),(R (R Z4777 u8 8) u72 72),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u110 (R Z2381 u102 102) 110),Z5443,(R u110 (R Z2381 u102 102) 110),(R u110 (R Z2381 u102 102) 110)⟩,⟨(R u121 Z3149 121),(R (R Z6937 u6 6) u70 70),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z914,Z4206,Z914,Z914⟩,⟨(R u27 Z1572 27),(R (R Z4869 u8 8) u72 72),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2578,(R Z5764 u120 120),Z2578,Z2578⟩,⟨Z3297,(R (R (R Z7028 u6 6) u54 54) u70 70),Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3351,Z7111,(R u65 Z24 65)⟩,⟨(R u27 Z945 27),(R Z4300 u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1631,(R (R Z4902 u8 8) u72 72),Z1631,Z1631⟩,⟨Z2639,(R Z5834 u120 120),Z2639,Z2639⟩⟩,⟨⟨Z343,Z3599,(R Z7565 u54 54),Z343⟩,⟨Z1091,Z4544,Z1091,Z1091⟩,⟨(R (R (R Z2058 u102 102) u103 103) u120 120),Z5115,(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120)⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R Z6262 u40 40) u77 77),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z592,Z3863,Z592,Z592⟩,⟨Z1232,(R Z4714 u120 120),Z1232,Z1232⟩,⟨Z2250,Z5267,Z2250,Z2250⟩,⟨(R u121 Z2980 121),Z6879,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z796,Z4090,Z796,Z796⟩,⟨(R u91 Z1429 91),(R (R Z4805 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2434 u103 103),(R Z5505 u120 120),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3220,(R (R Z6962 u6 6) u70 70),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3418,Z7223,(R u34 (R u1 Z44 1) 34)⟩,⟨Z999,Z4390,Z999,Z999⟩,⟨(R u101 (R u65 Z1704 65) 101),Z4980,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2657,(R (R Z5956 u6 6) u70 70),Z2657,Z2657⟩⟩,⟨⟨Z478,Z3647,(R Z7772 u40 40),Z478⟩,⟨(R (R Z1146 u70 70) u94 94),Z4594,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨(R u110 Z2155 110),Z5141,(R u110 Z2155 110),(R u110 Z2155 110)⟩,⟨(R Z2858 u103 103),(R Z6622 u40 40),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z613,Z3887,Z613,Z613⟩,⟨Z1324,(R (R Z4746 u8 8) u72 72),Z1324,Z1324⟩,⟨Z2266,Z5361,Z2266,Z2266⟩,⟨Z3075,(R (R Z6899 u6 6) u70 70),Z3075,Z3075⟩⟩,⟨⟨Z822,Z4130,Z822,Z822⟩,⟨Z1504,(R (R (R Z4834 u8 8) u72 72) u120 120),Z1504,Z1504⟩,⟨Z2469,Z5624,Z2469,Z2469⟩,⟨Z3262,(R (R Z6981 u6 6) u70 70),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3472,(R Z7303 u77 77),(R u65 Z129 65)⟩,⟨Z1022,Z4446,Z1022,Z1022⟩,⟨Z1818,Z5061,Z1818,Z1818⟩,⟨Z2677,(R (R Z6050 u6 6) u70 70),Z2677,Z2677⟩⟩,⟨⟨Z504,Z3756,(R Z7843 u54 54),Z504⟩,⟨Z1184,Z4638,Z1184,Z1184⟩,⟨Z2205,(R Z5174 u120 120),Z2205,Z2205⟩,⟨(R u121 Z2932 121),(R (R Z6718 u6 6) u70 70),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z683,(R (R Z4002 u8 8) u72 72),Z683,Z683⟩,⟨(R u91 Z1380 91),(R (R Z4762 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u110 Z2359 110),(R Z5408 u120 120),(R u110 Z2359 110),(R u110 Z2359 110)⟩,⟨Z3103,(R (R (R Z6920 u6 6) u70 70) u77 77),Z3103,Z3103⟩⟩,⟨⟨Z894,Z4170,Z894,Z894⟩,⟨Z1520,(R (R Z4856 u8 8) u72 72),Z1520,Z1520⟩,⟨(R u121 Z2516 121),Z5707,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3278,(R (R (R Z7009 u6 6) u40 40) u70 70),Z3278,Z3278⟩⟩⟩,⟨⟨⟨Z182,Z3546,(R Z7426 u40 40),Z182⟩,⟨Z1040,(R Z4500 u120 120),Z1040,Z1040⟩,⟨Z1854,Z5085,Z1854,Z1854⟩,⟨(R u101 Z2734 101),(R (R Z6082 u6 6) u70 70),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z550 91),Z3821,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1205,(R Z4678 u120 120),Z1205,Z1205⟩,⟨Z2231,Z5192,Z2231,Z2231⟩,⟨(R u57 Z2948 57),Z6759,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z760,(R (R (R Z4034 u8 8) u72 72) u120 120),Z760,Z760⟩,⟨(R u27 Z1397 27),(R (R Z4783 u8 8) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2392,Z5457,Z2392,Z2392⟩,⟨Z3162,(R (R Z6942 u6 6) u70 70),Z3162,Z3162⟩⟩,⟨⟨Z922,Z4222,Z922,Z922⟩,⟨(R u91 Z1586 91),(R (R Z4882 u8 8) u72 72),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2588 u98 98),(R Z5775 u120 120),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3306,(R (R Z7032 u6 6) u70 70),Z3306,Z3306⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3314 u120 120),(R Z7037 u77 77),(R u1 Z5 1)⟩,⟨Z927,Z4242,Z927,Z927⟩,⟨(R u91 Z1597 91),(R (R Z4888 u8 8) u72 72),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2594,(R Z5785 u120 120),Z2594,Z2594⟩⟩,⟨⟨(R Z190 u72 72),Z3564,(R Z7463 u40 40),(R Z190 u72 72)⟩,⟨(R (R Z1065 u5 5) u53 53),Z4510,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R Z1865 u98 98),Z5091,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u101 Z2745 101),(R (R (R Z6090 u6 6) u54 54) u70 70),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨Z560,Z3828,Z560,Z560⟩,⟨Z1214,Z4690,Z1214,Z1214⟩,⟨Z2236,Z5221,Z2236,Z2236⟩,⟨(R u57 Z2953 57),(R Z6810 u40 40),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z774 u77 77),(R (R Z4044 u8 8) u72 72),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u27 Z1402 27),(R (R Z4789 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2407 u39 39),Z5470,(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨(R (R Z3184 u46 46) u54 54),(R (R Z6947 u6 6) u70 70),(R (R Z3184 u46 46) u54 54),(R (R Z3184 u46 46) u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3359,(R Z7173 u77 77),(R u65 Z29 65)⟩,⟨(R u91 Z971 91),Z4312,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1650,Z4925,Z1650,Z1650⟩,⟨Z2646,Z5855,Z2646,Z2646⟩⟩,⟨⟨Z406,Z3619,(R Z7611 u40 40),Z406⟩,⟨Z1096,Z4558,Z1096,Z1096⟩,⟨(R u57 Z2067 57),Z5127,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2824,Z6324,Z2824,Z2824⟩⟩,⟨⟨Z602,Z3874,Z602,Z602⟩,⟨(R (R Z1251 u72 72) u120 120),Z4724,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2255,Z5312,Z2255,Z2255⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6886 u6 6) u70 70),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z802 u8 8),Z4102,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1467,(R (R Z4810 u8 8) u72 72),Z1467,Z1467⟩,⟨Z2454,(R Z5547 u120 120),Z2454,Z2454⟩,⟨Z3240,(R (R (R Z6968 u6 6) u54 54) u70 70),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z3439,Z7263,(R (R Z87 u70 70) u98 98)⟩,⟨Z1005,(R Z4408 u120 120),Z1005,Z1005⟩,⟨(R (R Z1786 u33 33) u39 39),Z5021,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2662,(R Z5998 u40 40),Z2662,Z2662⟩⟩,⟨⟨Z484,Z3716,(R (R Z7800 u40 40) u54 54),Z484⟩,⟨Z1158,Z4610,Z1158,Z1158⟩,⟨Z2170,Z5151,Z2170,Z2170⟩,⟨(R (R Z2880 u40 40) u54 54),Z6645,(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩⟩,⟨⟨Z619,(R (R Z3980 u8 8) u72 72),Z619,Z619⟩,⟨Z1347,(R (R Z4751 u8 8) u72 72),Z1347,Z1347⟩,⟨Z2271,(R Z5378 u120 120),Z2271,Z2271⟩,⟨Z3091,(R (R Z6908 u6 6) u70 70),Z3091,Z3091⟩⟩,⟨⟨(R Z828 u72 72),Z4146,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1509,(R (R (R Z4845 u8 8) u72 72) u120 120),Z1509,Z1509⟩,⟨(R u110 Z2474 110),Z5661,(R u110 Z2474 110),(R u110 Z2474 110)⟩,⟨Z3267,(R (R (R Z6988 u6 6) u70 70) u94 94),Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z161,Z3495,(R Z7338 u77 77),Z161⟩,⟨Z1029,Z4462,Z1029,Z1029⟩,⟨Z1827,Z5067,Z1827,Z1827⟩,⟨Z2688,(R (R Z6066 u6 6) u70 70),Z2688,Z2688⟩⟩,⟨⟨Z510,Z3776,Z510,Z510⟩,⟨Z1190,Z4650,Z1190,Z1190⟩,⟨Z2219,(R Z5179 u120 120),Z2219,Z2219⟩,⟨(R u121 Z2937 121),(R (R Z6724 u6 6) u70 70),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z726,(R (R Z4012 u8 8) u72 72),Z726,Z726⟩,⟨(R u91 Z1385 91),(R (R Z4767 u8 8) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u110 Z2368 110),(R Z5414 u120 120),(R u110 Z2368 110),(R u110 Z2368 110)⟩,⟨(R u121 Z3132 121),(R (R (R Z6928 u6 6) u70 70) u77 77),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z905,Z4180,Z905,Z905⟩,⟨Z1553,(R (R Z4861 u8 8) u72 72),Z1553,Z1553⟩,⟨Z2537,(R Z5747 u120 120),Z2537,Z2537⟩,⟨Z3283,(R (R (R Z7015 u6 6) u40 40) u70 70),Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3321,(R Z7053 u77 77),(R u1 Z15 1)⟩,⟨Z931,Z4270,Z931,Z931⟩,⟨Z1620,(R (R Z4892 u8 8) u72 72),Z1620,Z1620⟩,⟨Z2621,Z5808,Z2621,Z2621⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3570,(R Z7490 u94 94),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1069,Z4522,Z1069,Z1069⟩,⟨(R Z1870 u98 98),(R Z5098 u120 120),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2786,(R (R Z6098 u6 6) u70 70),Z2786,Z2786⟩⟩,⟨⟨Z578,Z3835,Z578,Z578⟩,⟨Z1223,Z4698,Z1223,Z1223⟩,⟨Z2240,Z5251,Z2240,Z2240⟩,⟨(R u121 Z2973 121),Z6852,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z778,Z4062,Z778,Z778⟩,⟨(R u91 Z1422 91),(R (R Z4796 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2418,Z5485,Z2418,Z2418⟩,⟨Z3195,(R (R Z6954 u6 6) u70 70),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3386,(R Z7186 u77 77),(R u65 Z33 65)⟩,⟨(R u91 Z980 91),Z4342,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1654 u94 94),Z4946,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2650,Z5860,Z2650,Z2650⟩⟩,⟨⟨(R u65 Z434 65),Z3635,(R Z7663 u40 40),(R u65 Z434 65)⟩,⟨Z1122,(R Z4574 u120 120),Z1122,Z1122⟩,⟨Z2112,Z5132,Z2112,Z2112⟩,⟨(R Z2831 u39 39),(R Z6520 u94 94),(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨Z606,Z3880,Z606,Z606⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4733 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2259,Z5320,Z2259,Z2259⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z6890 u6 6) u70 70) u94 94),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z807,Z4112,Z807,Z807⟩,⟨(R Z1495 u94 94),(R (R Z4815 u8 8) u72 72),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u110 Z2462 110),Z5588,(R u110 Z2462 110),(R u110 Z2462 110)⟩,⟨Z3247,(R (R Z6973 u6 6) u70 70),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3446,Z7285,(R u65 Z115 65)⟩,⟨Z1013,Z4424,Z1013,Z1013⟩,⟨Z1800,(R Z5032 u120 120),Z1800,Z1800⟩,⟨Z2666,(R (R Z6032 u6 6) u70 70),Z2666,Z2666⟩⟩,⟨⟨Z489,Z3729,(R Z7811 u40 40),Z489⟩,⟨Z1176,Z4620,Z1176,Z1176⟩,⟨Z2191,Z5158,Z2191,Z2191⟩,⟨(R u57 Z2915 57),Z6684,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),(R (R Z3988 u8 8) u72 72),(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R Z1355 u94 94),(R (R Z4755 u8 8) u72 72),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u110 (R u101 Z2304 101) 110),Z5392,(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨Z3095,(R (R Z6913 u6 6) u70 70),Z3095,Z3095⟩⟩,⟨⟨(R u65 Z859 65),Z4156,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1513,(R (R Z4849 u8 8) u72 72),Z1513,Z1513⟩,⟨Z2478,Z5670,Z2478,Z2478⟩,⟨Z3271,(R (R (R Z7001 u6 6) u40 40) u70 70),Z3271,Z3271⟩⟩⟩,⟨⟨⟨Z165,Z3517,(R Z7388 u77 77),Z165⟩,⟨Z1033,Z4470,Z1033,Z1033⟩,⟨(R u34 Z1834 34),Z5076,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R Z2695 u120 120),(R (R (R Z6071 u6 6) u40 40) u70 70),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3787,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1196,Z4662,Z1196,Z1196⟩,⟨Z2223,(R Z5183 u120 120),Z2223,Z2223⟩,⟨(R u121 Z2941 121),(R (R Z6729 u6 6) u70 70),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z733,(R (R Z4020 u8 8) u72 72),Z733,Z733⟩,⟨(R u91 Z1390 91),(R (R Z4771 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u110 (R Z2377 u102 102) 110),Z5432,(R u110 (R Z2377 u102 102) 110),(R u110 (R Z2377 u102 102) 110)⟩,⟨(R u121 Z3142 121),(R (R Z6933 u6 6) u70 70),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z910,Z4190,Z910,Z910⟩,⟨(R u27 Z1560 27),(R (R Z4865 u8 8) u72 72),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2568,Z5752,Z2568,Z2568⟩,⟨Z3293,(R (R Z7020 u6 6) u70 70),Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3337,(R Z7074 u40 40),(R u65 Z21 65)⟩,⟨Z935,Z4292,Z935,Z935⟩,⟨Z1627,(R (R (R Z4899 u8 8) u72 72) u120 120),Z1627,Z1627⟩,⟨Z2630,Z5829,Z2630,Z2630⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3589,(R Z7541 u40 40),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1077,(R Z4538 u120 120),Z1077,Z1077⟩,⟨(R u101 Z1902 101),Z5105,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R (R Z2802 u102 102) u120 120),Z6150,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z589,Z3860,Z589,Z589⟩,⟨(R Z1227 u8 8),Z4708,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2245,(R Z5264 u120 120),Z2245,Z2245⟩,⟨(R u121 Z2977 121),(R Z6861 u40 40),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z784,Z4078,Z784,Z784⟩,⟨(R u91 Z1426 91),(R (R Z4801 u8 8) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2430 u103 103),Z5496,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R Z3206 u94 94),(R (R Z6958 u6 6) u70 70),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3413,Z7211,(R u1 Z38 1)⟩,⟨Z990,Z4366,Z990,Z990⟩,⟨(R Z1658 u94 94),Z4958,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2654,(R Z5870 u120 120),Z2654,Z2654⟩⟩,⟨⟨Z471,Z3642,Z7683,Z471⟩,⟨(R (R Z1142 u70 70) u94 94),Z4586,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨(R u110 Z2144 110),Z5137,(R u110 Z2144 110),(R u110 Z2144 110)⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z6610 u40 40),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z610,Z3884,Z610,Z610⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4738 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2263,Z5324,Z2263,Z2263⟩,⟨Z3069,(R (R Z6896 u6 6) u70 70),Z3069,Z3069⟩⟩,⟨⟨Z815,Z4122,Z815,Z815⟩,⟨Z1501,(R (R Z4826 u8 8) u72 72),Z1501,Z1501⟩,⟨Z2466,Z5606,Z2466,Z2466⟩,⟨Z3258,(R (R Z6978 u6 6) u70 70),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3469,(R (R Z7296 u77 77) u94 94),(R u65 Z125 65)⟩,⟨Z1018,Z4434,Z1018,Z1018⟩,⟨(R Z1813 u103 103),(R Z5053 u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2673,(R (R Z6042 u6 6) u70 70),Z2673,Z2673⟩⟩,⟨⟨Z499,Z3753,(R Z7827 u54 54),Z499⟩,⟨Z1181,Z4630,Z1181,Z1181⟩,⟨Z2198,Z5165,Z2198,Z2198⟩,⟨(R u57 Z2929 57),(R (R (R Z6715 u6 6) u70 70) u77 77),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z672,(R (R Z3996 u8 8) u72 72),Z672,Z672⟩,⟨(R u27 Z1377 27),(R (R Z4759 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2316 101),Z5403,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3100,(R (R (R Z6917 u6 6) u70 70) u77 77),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z875 65),Z4164,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨Z1517,(R (R Z4853 u8 8) u72 72),Z1517,Z1517⟩,⟨Z2486,Z5700,Z2486,Z2486⟩,⟨Z3275,(R (R (R Z7006 u6 6) u54 54) u70 70),Z3275,Z3275⟩⟩⟩,⟨⟨⟨Z176,Z3524,(R Z7403 u40 40),Z176⟩,⟨Z1037,Z4482,Z1037,Z1037⟩,⟨Z1851,Z5082,Z1851,Z1851⟩,⟨(R Z2699 u120 120),(R (R Z6075 u6 6) u70 70),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u91 Z544 91),Z3800,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1200,Z4670,Z1200,Z1200⟩,⟨Z2228,(R Z5189 u120 120),Z2228,Z2228⟩,⟨(R u121 Z2945 121),Z6750,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z757,(R (R Z4028 u8 8) u72 72),Z757,Z757⟩,⟨Z1394,(R (R Z4778 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2382,Z5444,Z2382,Z2382⟩,⟨(R u121 Z3150 121),(R (R (R Z6938 u6 6) u40 40) u70 70),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z918,Z4210,Z918,Z918⟩,⟨(R u91 Z1580 91),(R (R (R Z4872 u8 8) u72 72) u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2580,Z5765,Z2580,Z2580⟩,⟨Z3300,(R (R Z7029 u6 6) u70 70),Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3352,Z7113,(R u65 Z25 65)⟩,⟨(R u27 Z954 27),Z4302,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1640,(R (R Z4903 u8 8) u72 72),Z1640,Z1640⟩,⟨Z2641,(R Z5847 u120 120),Z2641,Z2641⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3602,(R Z7570 u40 40),(R (R Z348 u72 72) u103 103)⟩,⟨Z1092,Z4546,Z1092,Z1092⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z5116,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨Z2806,(R Z6274 u77 77),Z2806,Z2806⟩⟩,⟨⟨Z593,Z3864,Z593,Z593⟩,⟨Z1238,(R Z4716 u120 120),Z1238,Z1238⟩,⟨Z2251,Z5271,Z2251,Z2251⟩,⟨(R u121 Z2981 121),Z6880,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z798 u8 8),Z4092,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1430 91),(R (R Z4806 u8 8) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2435,(R Z5528 u120 120),Z2435,Z2435⟩,⟨Z3233,(R (R (R Z6963 u6 6) u40 40) u70 70),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3420,(R Z7230 u40 40),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1000,Z4394,Z1000,Z1000⟩,⟨(R u34 Z1726 34),Z5003,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨Z2658,Z5963,Z2658,Z2658⟩⟩,⟨⟨Z480,Z3649,Z7778,Z480⟩,⟨(R (R Z1147 u70 70) u94 94),Z4598,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R u110 Z2156 110),(R Z5144 u120 120),(R u110 Z2156 110),(R u110 Z2156 110)⟩,⟨Z2864,(R Z6624 u40 40),Z2864,Z2864⟩⟩,⟨⟨Z614,Z3891,Z614,Z614⟩,⟨Z1325,(R (R (R Z4747 u8 8) u72 72) u120 120),Z1325,Z1325⟩,⟨Z2267,Z5366,Z2267,Z2267⟩,⟨Z3076,(R (R Z6900 u6 6) u70 70),Z3076,Z3076⟩⟩,⟨⟨(R Z824 u72 72),Z4132,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1505,(R (R Z4836 u8 8) u72 72),Z1505,Z1505⟩,⟨Z2470,Z5637,Z2470,Z2470⟩,⟨Z3263,(R (R (R Z6983 u6 6) u70 70) u94 94),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3488,(R (R Z7312 u40 40) u77 77),(R u65 Z130 65)⟩,⟨Z1025,Z4450,Z1025,Z1025⟩,⟨(R u34 Z1820 34),Z5062,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨Z2681,(R (R Z6052 u6 6) u70 70),Z2681,Z2681⟩⟩,⟨⟨Z506,Z3757,Z7848,Z506⟩,⟨Z1186,Z4640,Z1186,Z1186⟩,⟨Z2207,Z5175,Z2207,Z2207⟩,⟨(R u121 Z2933 121),(R (R Z6719 u6 6) u70 70),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z694 u46 46),(R (R Z4004 u8 8) u72 72),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u91 Z1381 91),(R (R Z4763 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u110 Z2361 110),Z5409,(R u110 Z2361 110),(R u110 Z2361 110)⟩,⟨Z3105,(R (R (R Z6923 u6 6) u70 70) u77 77),Z3105,Z3105⟩⟩,⟨⟨Z896,Z4172,Z896,Z896⟩,⟨Z1521,(R (R Z4857 u8 8) u72 72),Z1521,Z1521⟩,⟨(R u121 Z2519 121),(R Z5713 u120 120),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3279,(R (R (R Z7011 u6 6) u40 40) u70 70),Z3279,Z3279⟩⟩⟩,⟨⟨⟨Z183,Z3547,Z7427,Z183⟩,⟨Z1041,Z4502,Z1041,Z1041⟩,⟨Z1861,Z5086,Z1861,Z1861⟩,⟨(R u101 Z2736 101),(R (R Z6083 u6 6) u70 70),(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨(R u91 Z554 91),Z3822,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1206,(R Z4680 u120 120),Z1206,Z1206⟩,⟨Z2232,Z5194,Z2232,Z2232⟩,⟨(R u57 Z2949 57),Z6760,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z770,(R (R (R Z4036 u8 8) u72 72) u120 120),Z770,Z770⟩,⟨(R u27 Z1398 27),(R (R Z4784 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2401,Z5462,Z2401,Z2401⟩,⟨(R (R Z3179 u46 46) u54 54),(R (R (R Z6943 u6 6) u54 54) u70 70),(R (R Z3179 u46 46) u54 54),(R (R Z3179 u46 46) u54 54)⟩⟩,⟨⟨Z923,Z4226,Z923,Z923⟩,⟨(R u91 Z1590 91),(R (R Z4883 u8 8) u72 72),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2590 u98 98),Z5776,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3309,(R (R Z7033 u6 6) u70 70),Z3309,Z3309⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3315 u120 120),Z7038,(R u1 Z6 1)⟩,⟨Z928,Z4246,Z928,Z928⟩,⟨(R u91 Z1598 91),(R (R Z4889 u8 8) u72 72),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2600,Z5789,Z2600,Z2600⟩⟩,⟨⟨Z191,Z3566,(R Z7464 u40 40),Z191⟩,⟨(R (R Z1066 u5 5) u53 53),Z4512,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R Z1866 u98 98),Z5092,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u101 Z2746 101),(R (R (R Z6092 u6 6) u54 54) u70 70),(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨Z565,Z3829,Z565,Z565⟩,⟨Z1216,Z4692,Z1216,Z1216⟩,⟨Z2237,Z5224,Z2237,Z2237⟩,⟨(R u57 Z2954 57),(R Z6821 u40 40),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z775,(R (R Z4046 u8 8) u72 72),Z775,Z775⟩,⟨(R u27 Z1403 27),(R (R Z4793 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2412,Z5473,Z2412,Z2412⟩,⟨Z3186,(R (R Z6950 u6 6) u70 70),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3382,(R (R Z7180 u40 40) u77 77),(R u65 Z30 65)⟩,⟨(R u91 Z973 91),Z4318,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1651,(R Z4933 u120 120),Z1651,Z1651⟩,⟨Z2647,Z5856,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z411 1),Z3620,Z7629,(R u1 Z411 1)⟩,⟨Z1097,Z4562,Z1097,Z1097⟩,⟨(R u121 Z2093 121),Z5128,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R Z2827 u39 39) u53 53),Z6346,(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨Z603,Z3875,Z603,Z603⟩,⟨(R (R Z1252 u72 72) u120 120),Z4726,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2256,Z5315,Z2256,Z2256⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6887 u6 6) u70 70),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z803 u8 8),(R Z4106 u120 120),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1469,(R (R Z4811 u8 8) u72 72),Z1469,Z1469⟩,⟨(R Z2458 u46 46),Z5548,(R Z2458 u46 46),(R Z2458 u46 46)⟩,⟨Z3241,(R (R Z6969 u6 6) u70 70),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3441,(R Z7265 u40 40),(R u1 Z89 1)⟩,⟨Z1008,Z4410,Z1008,Z1008⟩,⟨(R (R Z1787 u33 33) u39 39),Z5022,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2663,Z6026,Z2663,Z2663⟩⟩,⟨⟨Z485,Z3718,(R Z7801 u40 40),Z485⟩,⟨Z1160,Z4614,Z1160,Z1160⟩,⟨Z2172,Z5152,Z2172,Z2172⟩,⟨(R Z2881 u54 54),Z6649,(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨Z621,(R (R Z3982 u8 8) u72 72),Z621,Z621⟩,⟨Z1348,(R (R Z4752 u8 8) u72 72),Z1348,Z1348⟩,⟨Z2272,Z5379,Z2272,Z2272⟩,⟨Z3092,(R (R (R Z6909 u6 6) u40 40) u70 70),Z3092,Z3092⟩⟩,⟨⟨(R Z829 u72 72),Z4150,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1510,(R (R Z4846 u8 8) u72 72),Z1510,Z1510⟩,⟨(R u110 Z2475 110),Z5662,(R u110 Z2475 110),(R u110 Z2475 110)⟩,⟨Z3268,(R (R (R (R Z6989 u6 6) u54 54) u70 70) u94 94),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3496,(R Z7366 u77 77),(R Z162 u8 8)⟩,⟨Z1030,Z4464,Z1030,Z1030⟩,⟨Z1828,Z5070,Z1828,Z1828⟩,⟨Z2689,(R (R Z6068 u6 6) u70 70),Z2689,Z2689⟩⟩,⟨⟨Z511,Z3780,Z511,Z511⟩,⟨Z1193,Z4654,Z1193,Z1193⟩,⟨Z2220,Z5180,Z2220,Z2220⟩,⟨(R u121 Z2938 121),(R (R Z6726 u6 6) u70 70),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z727,(R (R Z4014 u8 8) u72 72),Z727,Z727⟩,⟨(R u91 Z1387 91),(R (R Z4768 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u110 Z2371 110),Z5419,(R u110 Z2371 110),(R u110 Z2371 110)⟩,⟨(R u121 Z3136 121),(R (R (R (R Z6929 u6 6) u54 54) u70 70) u77 77),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z906,Z4182,Z906,Z906⟩,⟨(R u27 Z1554 27),(R (R Z4862 u8 8) u72 72),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2541,(R Z5748 u120 120),Z2541,Z2541⟩,⟨Z3284,(R (R Z7017 u6 6) u70 70),Z3284,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3323,(R Z7056 u77 77),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z932,Z4274,Z932,Z932⟩,⟨Z1621,(R (R (R Z4894 u8 8) u72 72) u120 120),Z1621,Z1621⟩,⟨Z2623,Z5820,Z2623,Z2623⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z3572,(R Z7493 u40 40),(R u101 (R u65 Z239 65) 101)⟩,⟨Z1070,Z4526,Z1070,Z1070⟩,⟨(R u101 Z1898 101),Z5099,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2788,(R (R Z6100 u6 6) u70 70),Z2788,Z2788⟩⟩,⟨⟨Z580,Z3854,Z580,Z580⟩,⟨(R Z1224 u8 8),Z4700,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2241,Z5257,Z2241,Z2241⟩,⟨(R u121 Z2974 121),Z6854,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z780,Z4066,Z780,Z780⟩,⟨(R u91 Z1423 91),(R (R Z4797 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2421,(R Z5490 u120 120),Z2421,Z2421⟩,⟨(R u110 Z3196 110),(R (R Z6955 u6 6) u70 70),(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3388,(R Z7194 u40 40),(R u65 Z34 65)⟩,⟨(R u91 Z982 91),(R Z4354 u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1655 u94 94),Z4949,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2651,(R Z5863 u120 120),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z441 65),Z3637,(R (R Z7664 u40 40) u54 54),(R u65 Z441 65)⟩,⟨Z1125,(R Z4576 u120 120),Z1125,Z1125⟩,⟨Z2117,(R Z5134 u120 120),Z2117,Z2117⟩,⟨Z2845,(R Z6570 u40 40),Z2845,Z2845⟩⟩,⟨⟨Z607,Z3881,Z607,Z607⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4735 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2260,Z5321,Z2260,Z2260⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6892 u6 6) u70 70),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z809,Z4114,Z809,Z809⟩,⟨(R (R Z1496 u77 77) u94 94),(R (R Z4816 u8 8) u72 72),(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨(R u110 Z2463 110),Z5596,(R u110 Z2463 110),(R u110 Z2463 110)⟩,⟨Z3251,(R (R (R Z6974 u6 6) u40 40) u70 70),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3447,(R Z7287 u54 54),(R u65 Z116 65)⟩,⟨Z1014,Z4426,Z1014,Z1014⟩,⟨Z1801,Z5033,Z1801,Z1801⟩,⟨Z2667,(R (R Z6034 u6 6) u70 70),Z2667,Z2667⟩⟩,⟨⟨Z496,Z3732,(R (R Z7812 u40 40) u54 54),Z496⟩,⟨Z1177,Z4622,Z1177,Z1177⟩,⟨Z2193,Z5159,Z2193,Z2193⟩,⟨(R u57 Z2916 57),Z6696,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),(R (R Z3990 u8 8) u72 72),(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R Z1356 u94 94),(R (R Z4756 u8 8) u72 72),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u110 (R u101 Z2307 101) 110),Z5394,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨Z3097,(R (R (R Z6914 u6 6) u54 54) u70 70),Z3097,Z3097⟩⟩,⟨⟨(R u65 Z862 65),Z4158,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1514,(R (R Z4850 u8 8) u72 72),Z1514,Z1514⟩,⟨Z2479,Z5692,Z2479,Z2479⟩,⟨Z3272,(R (R Z7002 u6 6) u70 70),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3519,(R (R Z7392 u54 54) u77 77),(R Z166 u8 8)⟩,⟨Z1034,Z4472,Z1034,Z1034⟩,⟨Z1838,Z5078,Z1838,Z1838⟩,⟨(R Z2696 u120 120),(R (R (R Z6072 u6 6) u40 40) u70 70),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u27 Z528 27),Z3793,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1197,Z4664,Z1197,Z1197⟩,⟨Z2224,Z5184,Z2224,Z2224⟩,⟨(R u121 Z2942 121),(R (R Z6730 u6 6) u70 70),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z737,(R (R Z4022 u8 8) u72 72),Z737,Z737⟩,⟨(R u91 Z1391 91),(R (R Z4773 u8 8) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u110 (R Z2379 u102 102) 110),Z5436,(R u110 (R Z2379 u102 102) 110),(R u110 (R Z2379 u102 102) 110)⟩,⟨(R u121 Z3143 121),(R (R Z6934 u6 6) u70 70),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z911,Z4198,Z911,Z911⟩,⟨(R u27 Z1566 27),(R (R Z4866 u8 8) u72 72),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2571,(R Z5757 u120 120),Z2571,Z2571⟩,⟨Z3294,(R (R Z7021 u6 6) u70 70),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3339,(R Z7099 u40 40),(R u65 Z22 65)⟩,⟨Z936,Z4296,Z936,Z936⟩,⟨Z1628,(R (R (R Z4900 u8 8) u72 72) u120 120),Z1628,Z1628⟩,⟨Z2632,Z5831,Z2632,Z2632⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3596,(R Z7545 u40 40),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1081,(R Z4540 u120 120),Z1081,Z1081⟩,⟨(R u101 Z1903 101),Z5112,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z2803 u102 102) u120 120),Z6174,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z590,Z3861,Z590,Z590⟩,⟨Z1228,(R Z4710 u120 120),Z1228,Z1228⟩,⟨Z2248,Z5265,Z2248,Z2248⟩,⟨(R u121 Z2978 121),(R Z6862 u40 40),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z787,Z4082,Z787,Z787⟩,⟨(R u91 Z1427 91),(R (R Z4802 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2432 u103 103),(R Z5499 u120 120),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3211,(R (R Z6959 u6 6) u70 70),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3415,Z7213,(R u34 (R u1 Z39 1) 34)⟩,⟨Z992,Z4382,Z992,Z992⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4959,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2655,(R Z5871 u120 120),Z2655,Z2655⟩⟩,⟨⟨Z472,Z3644,(R (R Z7727 u54 54) u94 94),Z472⟩,⟨(R Z1144 u70 70),Z4588,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z2147,Z5138,Z2147,Z2147⟩,⟨(R (R Z2856 u103 103) u120 120),(R Z6614 u40 40),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨Z611,Z3885,Z611,Z611⟩,⟨Z1307,(R (R Z4740 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2264,Z5330,Z2264,Z2264⟩,⟨Z3073,(R (R Z6897 u6 6) u70 70),Z3073,Z3073⟩⟩,⟨⟨Z816,Z4126,Z816,Z816⟩,⟨Z1502,(R (R Z4827 u8 8) u72 72),Z1502,Z1502⟩,⟨Z2467,Z5615,Z2467,Z2467⟩,⟨Z3259,(R (R (R Z6979 u6 6) u54 54) u70 70),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3470,(R (R Z7299 u40 40) u77 77),(R u65 Z126 65)⟩,⟨Z1019,Z4438,Z1019,Z1019⟩,⟨(R Z1814 u103 103),Z5055,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2675,(R (R Z6044 u6 6) u70 70),Z2675,Z2675⟩⟩,⟨⟨Z500,Z3754,(R Z7831 u54 54),Z500⟩,⟨Z1182,(R Z4634 u120 120),Z1182,Z1182⟩,⟨Z2201,Z5169,Z2201,Z2201⟩,⟨(R u121 Z2930 121),(R (R Z6716 u6 6) u70 70),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z674,(R (R Z3998 u8 8) u72 72),Z674,Z674⟩,⟨(R u91 Z1378 91),(R (R Z4760 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u110 Z2356 110),(R Z5404 u120 120),(R u110 Z2356 110),(R u110 Z2356 110)⟩,⟨Z3101,(R (R (R Z6918 u6 6) u70 70) u77 77),Z3101,Z3101⟩⟩,⟨⟨Z878,Z4166,Z878,Z878⟩,⟨Z1518,(R (R Z4854 u8 8) u72 72),Z1518,Z1518⟩,⟨Z2488,(R Z5704 u120 120),Z2488,Z2488⟩,⟨Z3276,(R (R Z7007 u6 6) u70 70),Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z177,Z3525,Z7418,Z177⟩,⟨Z1038,Z4486,Z1038,Z1038⟩,⟨Z1852,Z5083,Z1852,Z1852⟩,⟨(R u101 Z2729 101),(R (R Z6076 u6 6) u70 70),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z546 91),Z3818,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1201,Z4674,Z1201,Z1201⟩,⟨Z2229,Z5190,Z2229,Z2229⟩,⟨Z2946,Z6755,Z2946,Z2946⟩⟩,⟨⟨Z758,(R (R Z4030 u8 8) u72 72),Z758,Z758⟩,⟨(R u27 Z1395 27),(R (R (R Z4780 u8 8) u72 72) u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2388,Z5447,Z2388,Z2388⟩,⟨Z3155,(R (R Z6939 u6 6) u70 70),Z3155,Z3155⟩⟩,⟨⟨Z920,Z4214,Z920,Z920⟩,⟨(R u91 Z1584 91),(R (R Z4876 u8 8) u72 72),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2582,Z5771,Z2582,Z2582⟩,⟨Z3302,(R (R Z7030 u6 6) u70 70),Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3353,Z7114,(R u65 Z26 65)⟩,⟨(R u91 Z964 91),Z4304,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1641,Z4904,Z1641,Z1641⟩,⟨Z2642,(R Z5849 u120 120),Z2642,Z2642⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3613,Z7571,(R (R Z349 u72 72) u103 103)⟩,⟨Z1093,Z4548,Z1093,Z1093⟩,⟨(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),Z5117,(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120)⟩,⟨Z2811,(R Z6318 u40 40),Z2811,Z2811⟩⟩,⟨⟨Z596,Z3866,Z596,Z596⟩,⟨(R Z1248 u72 72),(R Z4718 u120 120),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2252,Z5274,Z2252,Z2252⟩,⟨(R u121 Z2982 121),Z6883,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4094,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1447,(R (R Z4807 u8 8) u72 72),Z1447,Z1447⟩,⟨Z2441,Z5532,Z2441,Z2441⟩,⟨Z3234,(R (R Z6964 u6 6) u70 70),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3432,(R Z7239 u94 94),(R u65 Z63 65)⟩,⟨Z1001,Z4402,Z1001,Z1001⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5013,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨Z2659,(R Z5966 u77 77),Z2659,Z2659⟩⟩,⟨⟨Z481,Z3651,Z7793,Z481⟩,⟨Z1148,Z4602,Z1148,Z1148⟩,⟨Z2159,Z5145,Z2159,Z2159⟩,⟨Z2866,Z6633,Z2866,Z2866⟩⟩,⟨⟨Z615,(R (R Z3974 u8 8) u72 72),Z615,Z615⟩,⟨Z1329,(R (R Z4748 u8 8) u72 72),Z1329,Z1329⟩,⟨Z2268,Z5372,Z2268,Z2268⟩,⟨Z3077,(R (R Z6903 u6 6) u70 70),Z3077,Z3077⟩⟩,⟨⟨(R Z825 u72 72),Z4134,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1506,(R (R Z4838 u8 8) u72 72),Z1506,Z1506⟩,⟨Z2471,(R Z5649 u120 120),Z2471,Z2471⟩,⟨Z3264,(R (R (R (R Z6984 u6 6) u40 40) u70 70) u94 94),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z139,Z3489,(R (R Z7321 u77 77) u94 94),Z139⟩,⟨Z1026,(R Z4454 u120 120),Z1026,Z1026⟩,⟨(R u34 Z1821 34),Z5064,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2682,(R (R Z6054 u6 6) u70 70),Z2682,Z2682⟩⟩,⟨⟨Z507,Z3762,(R Z7850 u54 54),Z507⟩,⟨Z1187,Z4642,Z1187,Z1187⟩,⟨Z2211,Z5176,Z2211,Z2211⟩,⟨(R u121 Z2934 121),(R (R (R Z6720 u6 6) u70 70) u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u110 Z710 110),(R (R Z4006 u8 8) u72 72),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u91 Z1382 91),(R (R (R Z4764 u8 8) u72 72) u120 120),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u110 Z2362 110),Z5410,(R u110 Z2362 110),(R u110 Z2362 110)⟩,⟨(R u57 Z3106 57),(R (R (R (R Z6924 u6 6) u40 40) u70 70) u77 77),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z898,(R Z4174 u120 120),Z898,Z898⟩,⟨Z1523,(R (R Z4858 u8 8) u72 72),Z1523,Z1523⟩,⟨(R u121 Z2523 121),(R Z5734 u120 120),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3280,(R (R (R Z7012 u6 6) u40 40) u70 70),Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z187,Z3550,Z7429,Z187⟩,⟨Z1042,Z4504,Z1042,Z1042⟩,⟨Z1862,Z5088,Z1862,Z1862⟩,⟨(R u101 Z2738 101),(R (R Z6084 u6 6) u70 70),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z555 91),Z3823,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1208,Z4682,Z1208,Z1208⟩,⟨Z2233,Z5197,Z2233,Z2233⟩,⟨(R u57 Z2950 57),(R (R Z6771 u40 40) u77 77),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z771 u77 77),(R (R Z4038 u8 8) u72 72),(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u27 Z1399 27),(R (R Z4785 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2403 u39 39) u45 45),Z5463,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨(R Z3180 u54 54),(R (R Z6944 u6 6) u70 70),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z924,Z4234,Z924,Z924⟩,⟨(R u91 Z1591 91),(R (R (R Z4885 u8 8) u72 72) u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2591 u98 98),Z5780,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨(R Z3311 u120 120),(R (R (R Z7034 u6 6) u54 54) u70 70),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3316 u120 120),Z7049,(R u1 Z9 1)⟩,⟨Z929,Z4250,Z929,Z929⟩,⟨Z1606,(R (R (R Z4890 u8 8) u72 72) u120 120),Z1606,Z1606⟩,⟨Z2606,Z5793,Z2606,Z2606⟩⟩,⟨⟨(R Z192 u72 72),Z3568,(R (R Z7465 u40 40) u54 54),(R Z192 u72 72)⟩,⟨(R (R Z1067 u5 5) u53 53),Z4514,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R Z1867 u98 98),Z5093,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2748,(R (R Z6094 u6 6) u70 70),Z2748,Z2748⟩⟩,⟨⟨Z574,Z3830,Z574,Z574⟩,⟨Z1219,(R Z4694 u120 120),Z1219,Z1219⟩,⟨Z2238,(R Z5231 u120 120),Z2238,Z2238⟩,⟨(R u57 Z2955 57),(R Z6848 u40 40),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z776 u77 77),(R (R Z4048 u8 8) u72 72),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u27 Z1404 27),(R (R Z4794 u8 8) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2414,Z5474,Z2414,Z2414⟩,⟨(R u110 Z3187 110),(R (R (R Z6951 u6 6) u40 40) u70 70),(R u110 Z3187 110),(R u110 Z3187 110)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3384,(R Z7183 u77 77),(R u65 Z31 65)⟩,⟨(R u91 Z977 91),Z4322,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1652,Z4942,Z1652,Z1652⟩,⟨Z2648,(R Z5857 u120 120),Z2648,Z2648⟩⟩,⟨⟨(R u1 Z417 1),Z3632,(R Z7652 u40 40),(R u1 Z417 1)⟩,⟨Z1100,Z4566,Z1100,Z1100⟩,⟨(R u121 Z2102 121),Z5129,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R Z2829 u39 39) u53 53),(R Z6418 u40 40),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z604,Z3876,Z604,Z604⟩,⟨(R (R Z1253 u72 72) u120 120),Z4730,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2257,Z5316,Z2257,Z2257⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6888 u6 6) u70 70),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z804,(R Z4108 u120 120),Z804,Z804⟩,⟨Z1473,(R (R Z4812 u8 8) u72 72),Z1473,Z1473⟩,⟨(R Z2460 u40 40),(R Z5583 u120 120),(R Z2460 u40 40),(R Z2460 u40 40)⟩,⟨Z3245,(R (R Z6970 u6 6) u70 70),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3443,(R Z7267 u40 40),(R u1 Z92 1)⟩,⟨Z1011,Z4418,Z1011,Z1011⟩,⟨(R (R Z1788 u33 33) u39 39),Z5026,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2664,Z6028,Z2664,Z2664⟩⟩,⟨⟨Z486,Z3722,(R Z7802 u40 40),Z486⟩,⟨Z1164,Z4616,Z1164,Z1164⟩,⟨Z2175,(R Z5153 u120 120),Z2175,Z2175⟩,⟨(R Z2884 u40 40),Z6650,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z3984 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1353,(R (R Z4753 u8 8) u72 72),Z1353,Z1353⟩,⟨Z2274,Z5387,Z2274,Z2274⟩,⟨Z3093,(R (R Z6910 u6 6) u70 70),Z3093,Z3093⟩⟩,⟨⟨Z830,Z4152,Z830,Z830⟩,⟨Z1511,(R (R Z4847 u8 8) u72 72),Z1511,Z1511⟩,⟨(R u110 Z2476 110),(R Z5668 u120 120),(R u110 Z2476 110),(R u110 Z2476 110)⟩,⟨Z3269,(R (R (R Z6990 u6 6) u70 70) u94 94),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3509,(R (R Z7372 u40 40) u77 77),(R Z163 u8 8)⟩,⟨Z1031,Z4466,Z1031,Z1031⟩,⟨(R u34 Z1832 34),Z5072,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨Z2693,(R (R (R Z6069 u6 6) u40 40) u70 70),Z2693,Z2693⟩⟩,⟨⟨Z512,Z3784,Z512,Z512⟩,⟨Z1194,(R Z4658 u120 120),Z1194,Z1194⟩,⟨Z2221,Z5181,Z2221,Z2221⟩,⟨(R u121 Z2939 121),(R (R Z6727 u6 6) u70 70),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z728,(R (R Z4016 u8 8) u72 72),Z728,Z728⟩,⟨(R u91 Z1388 91),(R (R Z4769 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u110 Z2374 110),(R Z5427 u120 120),(R u110 Z2374 110),(R u110 Z2374 110)⟩,⟨(R u121 Z3137 121),(R (R (R Z6930 u6 6) u70 70) u77 77),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z908,Z4184,Z908,Z908⟩,⟨(R u27 Z1558 27),(R (R Z4863 u8 8) u72 72),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u34 Z2557 34),(R Z5749 u120 120),(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3289,(R (R Z7018 u6 6) u70 70),Z3289,Z3289⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3326,Z7069,(R u65 Z19 65)⟩,⟨Z933,Z4278,Z933,Z933⟩,⟨Z1622,(R (R Z4895 u8 8) u72 72),Z1622,Z1622⟩,⟨Z2626,Z5825,Z2626,Z2626⟩⟩,⟨⟨Z300,Z3574,(R Z7504 u40 40),Z300⟩,⟨Z1072,Z4528,Z1072,Z1072⟩,⟨(R u101 Z1899 101),Z5100,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2797,(R Z6106 u77 77),Z2797,Z2797⟩⟩,⟨⟨Z583,Z3858,Z583,Z583⟩,⟨(R Z1225 u8 8),Z4704,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2242,Z5258,Z2242,Z2242⟩,⟨(R u121 Z2975 121),(R Z6856 u40 40),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z781,Z4070,Z781,Z781⟩,⟨(R u91 Z1424 91),(R (R Z4799 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2427,Z5491,Z2427,Z2427⟩,⟨(R u110 Z3198 110),(R (R (R Z6956 u6 6) u54 54) u70 70),(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩⟩,⟨⟨⟨Z35,Z3390,Z7197,Z35⟩,⟨Z985,Z4358,Z985,Z985⟩,⟨(R Z1656 u94 94),Z4953,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2652,(R Z5865 u120 120),Z2652,Z2652⟩⟩,⟨⟨(R Z455 u77 77),Z3639,(R Z7665 u40 40),(R Z455 u77 77)⟩,⟨Z1128,Z4578,Z1128,Z1128⟩,⟨(R u34 Z2132 34),Z5135,(R u34 Z2132 34),(R u34 Z2132 34)⟩,⟨Z2850,(R Z6572 u40 40),Z2850,Z2850⟩⟩,⟨⟨Z608,Z3882,Z608,Z608⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4736 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2261,Z5322,Z2261,Z2261⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z6893 u6 6) u40 40) u70 70),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z810,Z4116,Z810,Z810⟩,⟨(R (R Z1498 u77 77) u94 94),(R (R (R Z4822 u8 8) u72 72) u120 120),(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨(R u110 Z2464 110),Z5599,(R u110 Z2464 110),(R u110 Z2464 110)⟩,⟨Z3252,(R (R Z6975 u6 6) u70 70),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3449,(R Z7291 u54 54),(R u65 Z117 65)⟩,⟨Z1015,Z4428,Z1015,Z1015⟩,⟨Z1811,Z5039,Z1811,Z1811⟩,⟨Z2670,(R (R (R Z6038 u6 6) u70 70) u77 77),Z2670,Z2670⟩⟩,⟨⟨Z497,Z3750,(R Z7814 u40 40),Z497⟩,⟨Z1178,Z4624,Z1178,Z1178⟩,⟨Z2194,Z5162,Z2194,Z2194⟩,⟨(R u57 Z2917 57),(R (R Z6713 u6 6) u70 70),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),(R (R Z3992 u8 8) u72 72),(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R Z1358 u94 94),(R (R Z4757 u8 8) u72 72),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u110 (R u101 Z2310 101) 110),(R Z5399 u120 120),(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨Z3098,(R (R Z6915 u6 6) u70 70),Z3098,Z3098⟩⟩,⟨⟨(R u65 Z866 65),Z4160,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1515,(R (R Z4851 u8 8) u72 72),Z1515,Z1515⟩,⟨Z2480,Z5693,Z2480,Z2480⟩,⟨Z3273,(R (R Z7004 u6 6) u70 70),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3521,(R Z7394 u77 77),(R Z167 u8 8)⟩,⟨Z1035,Z4474,Z1035,Z1035⟩,⟨Z1849,Z5079,Z1849,Z1849⟩,⟨Z2697,(R (R Z6073 u6 6) u70 70),Z2697,Z2697⟩⟩,⟨⟨(R u27 Z531 27),Z3794,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1198,Z4666,Z1198,Z1198⟩,⟨Z2226,(R Z5187 u120 120),Z2226,Z2226⟩,⟨(R u121 Z2943 121),Z6731,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z739,(R (R Z4024 u8 8) u72 72),Z739,Z739⟩,⟨(R u91 Z1392 91),(R (R Z4776 u8 8) u72 72),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u110 (R Z2380 u102 102) 110),Z5441,(R u110 (R Z2380 u102 102) 110),(R u110 (R Z2380 u102 102) 110)⟩,⟨(R u121 Z3144 121),(R (R (R Z6935 u6 6) u70 70) u94 94),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z913,Z4202,Z913,Z913⟩,⟨(R u27 Z1571 27),(R (R Z4867 u8 8) u72 72),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2574,Z5761,Z2574,Z2574⟩,⟨Z3296,(R (R Z7027 u6 6) u70 70),Z3296,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3341,(R Z7110 u40 40),(R u65 Z23 65)⟩,⟨(R u27 Z941 27),(R Z4298 u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1629,(R (R Z4901 u8 8) u72 72),Z1629,Z1629⟩,⟨Z2633,(R Z5832 u120 120),Z2633,Z2633⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3598,Z7550,(R (R Z326 u5 5) u39 39)⟩,⟨Z1089,Z4542,Z1089,Z1089⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z5113,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R Z2804 u102 102),Z6206,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z591,Z3862,Z591,Z591⟩,⟨Z1229,(R Z4712 u120 120),Z1229,Z1229⟩,⟨Z2249,Z5266,Z2249,Z2249⟩,⟨(R u121 Z2979 121),Z6865,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z793,Z4086,Z793,Z793⟩,⟨(R u91 Z1428 91),(R (R Z4803 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2433 u103 103),Z5500,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3219,(R (R (R Z6960 u6 6) u70 70) u94 94),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3417,(R Z7216 u94 94),(R u1 Z43 1)⟩,⟨Z995,Z4386,Z995,Z995⟩,⟨(R u101 (R u65 Z1703 65) 101),Z4963,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2656,(R (R Z5954 u6 6) u70 70),Z2656,Z2656⟩⟩,⟨⟨Z475,Z3645,(R Z7769 u40 40),Z475⟩,⟨(R (R Z1145 u70 70) u94 94),Z4590,(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨(R u110 Z2150 110),Z5139,(R u110 Z2150 110),(R u110 Z2150 110)⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z6618 u40 40) u54 54),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z612,Z3886,Z612,Z612⟩,⟨Z1318,(R (R Z4744 u8 8) u72 72),Z1318,Z1318⟩,⟨Z2265,(R Z5348 u120 120),Z2265,Z2265⟩,⟨Z3074,(R (R (R Z6898 u6 6) u54 54) u70 70),Z3074,Z3074⟩⟩,⟨⟨Z819,Z4128,Z819,Z819⟩,⟨Z1503,(R (R Z4828 u8 8) u72 72),Z1503,Z1503⟩,⟨Z2468,Z5619,Z2468,Z2468⟩,⟨Z3260,(R (R Z6980 u6 6) u70 70),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3471,(R Z7302 u77 77),(R u65 Z127 65)⟩,⟨Z1021,Z4442,Z1021,Z1021⟩,⟨(R Z1817 u103 103),Z5060,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2676,(R (R Z6046 u6 6) u70 70),Z2676,Z2676⟩⟩,⟨⟨Z501,Z3755,Z7832,Z501⟩,⟨Z1183,(R Z4636 u120 120),Z1183,Z1183⟩,⟨Z2203,Z5171,Z2203,Z2203⟩,⟨(R u121 Z2931 121),(R (R Z6717 u6 6) u70 70),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z677,(R (R Z4000 u8 8) u72 72),Z677,Z677⟩,⟨(R u91 Z1379 91),(R (R Z4761 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u110 Z2358 110),Z5405,(R u110 Z2358 110),(R u110 Z2358 110)⟩,⟨Z3102,(R (R (R Z6919 u6 6) u70 70) u77 77),Z3102,Z3102⟩⟩,⟨⟨Z883,Z4168,Z883,Z883⟩,⟨Z1519,(R (R (R Z4855 u8 8) u72 72) u120 120),Z1519,Z1519⟩,⟨(R u57 Z2490 57),Z5706,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3277,(R (R Z7008 u6 6) u70 70),Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z181,Z3545,Z7425,Z181⟩,⟨Z1039,(R Z4498 u120 120),Z1039,Z1039⟩,⟨Z1853,(R Z5084 u120 120),Z1853,Z1853⟩,⟨(R u101 Z2732 101),(R (R Z6081 u6 6) u70 70),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z548 91),Z3820,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1202,Z4676,Z1202,Z1202⟩,⟨Z2230,Z5191,Z2230,Z2230⟩,⟨(R u57 Z2947 57),(R Z6756 u40 40),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z759,(R (R Z4032 u8 8) u72 72),Z759,Z759⟩,⟨(R u27 Z1396 27),(R (R Z4781 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2389,Z5452,Z2389,Z2389⟩,⟨Z3158,(R (R Z6941 u6 6) u70 70),Z3158,Z3158⟩⟩,⟨⟨Z921,Z4218,Z921,Z921⟩,⟨(R u91 Z1585 91),(R (R Z4880 u8 8) u72 72),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2585,Z5774,Z2585,Z2585⟩,⟨Z3303,(R (R (R Z7031 u6 6) u54 54) u70 70),Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3355,Z7141,(R u65 Z27 65)⟩,⟨(R u91 Z967 91),Z4308,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1642,Z4910,Z1642,Z1642⟩,⟨Z2644,(R Z5853 u120 120),Z2644,Z2644⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3614,Z7574,(R (R Z350 u72 72) u103 103)⟩,⟨Z1094,Z4550,Z1094,Z1094⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),Z5120,(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,⟨Z2813,Z6321,Z2813,Z2813⟩⟩,⟨⟨Z598,Z3868,Z598,Z598⟩,⟨(R Z1249 u120 120),(R Z4720 u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2253,Z5276,Z2253,Z2253⟩,⟨Z2998,(R (R Z6884 u6 6) u70 70),Z2998,Z2998⟩⟩,⟨⟨Z800,Z4096,Z800,Z800⟩,⟨Z1450,(R (R Z4808 u8 8) u72 72),Z1450,Z1450⟩,⟨Z2442,(R Z5538 u120 120),Z2442,Z2442⟩,⟨Z3236,(R (R Z6966 u6 6) u70 70),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3433,(R Z7243 u94 94),(R u65 Z64 65)⟩,⟨Z1002,Z4404,Z1002,Z1002⟩,⟨Z1765,Z5014,Z1765,Z1765⟩,⟨Z2660,Z5978,Z2660,Z2660⟩⟩,⟨⟨Z482,Z3707,Z7796,Z482⟩,⟨Z1151,(R Z4606 u120 120),Z1151,Z1151⟩,⟨(R u110 Z2162 110),Z5146,(R u110 Z2162 110),(R u110 Z2162 110)⟩,⟨Z2868,Z6636,Z2868,Z2868⟩⟩,⟨⟨Z616,(R (R Z3976 u8 8) u72 72),Z616,Z616⟩,⟨Z1330,(R (R Z4749 u8 8) u72 72),Z1330,Z1330⟩,⟨Z2269,Z5376,Z2269,Z2269⟩,⟨Z3089,(R (R Z6904 u6 6) u70 70),Z3089,Z3089⟩⟩,⟨⟨Z826,Z4136,Z826,Z826⟩,⟨Z1507,(R (R Z4839 u8 8) u72 72),Z1507,Z1507⟩,⟨(R u110 Z2472 110),Z5653,(R u110 Z2472 110),(R u110 Z2472 110)⟩,⟨Z3265,(R (R (R Z6985 u6 6) u70 70) u94 94),Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z141,Z3491,(R (R Z7324 u40 40) u77 77),Z141⟩,⟨Z1027,(R Z4456 u120 120),Z1027,Z1027⟩,⟨(R u34 Z1822 34),Z5065,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2683,(R (R Z6056 u6 6) u70 70),Z2683,Z2683⟩⟩,⟨⟨Z508,Z3763,Z508,Z508⟩,⟨Z1188,Z4644,Z1188,Z1188⟩,⟨Z2214,Z5177,Z2214,Z2214⟩,⟨(R u121 Z2935 121),(R (R Z6722 u6 6) u70 70),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R (R Z718 u70 70) u77 77) u94 94),(R (R Z4008 u8 8) u72 72),(R (R (R Z718 u70 70) u77 77) u94 94),(R (R (R Z718 u70 70) u77 77) u94 94)⟩,⟨(R u91 Z1383 91),(R (R Z4765 u8 8) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u110 Z2365 110),Z5411,(R u110 Z2365 110),(R u110 Z2365 110)⟩,⟨(R u57 Z3112 57),(R (R (R Z6925 u6 6) u70 70) u77 77),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z901,(R Z4176 u120 120),Z901,Z901⟩,⟨Z1524,(R (R Z4859 u8 8) u72 72),Z1524,Z1524⟩,⟨(R u121 Z2525 121),Z5737,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3281,(R (R (R (R Z7013 u6 6) u40 40) u54 54) u70 70),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3551,(R Z7439 u94 94),(R Z188 u72 72)⟩,⟨Z1044,Z4506,Z1044,Z1044⟩,⟨Z1863,Z5089,Z1863,Z1863⟩,⟨(R u101 Z2740 101),(R (R Z6086 u6 6) u70 70),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z557 91),Z3824,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1210,Z4684,Z1210,Z1210⟩,⟨Z2234,Z5201,Z2234,Z2234⟩,⟨(R u57 Z2951 57),(R Z6785 u40 40),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z772 u77 77),(R (R Z4040 u8 8) u72 72),(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u27 Z1400 27),(R (R Z4787 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R Z2404 u39 39) u45 45),Z5467,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨(R Z3181 u46 46),(R (R Z6945 u6 6) u70 70),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z925,(R Z4238 u120 120),Z925,Z925⟩,⟨(R u91 Z1592 91),(R (R Z4886 u8 8) u72 72),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2592 u98 98),(R Z5783 u120 120),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨(R Z3312 u120 120),(R (R (R Z7035 u6 6) u54 54) u70 70),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33331 ok33331)
