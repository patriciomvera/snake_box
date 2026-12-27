import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s40113 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358904001) (lf 8781415872393642328084) (lf 57349)) (node (lf 15235113123) (lf 1080966174479351866) (lf 9445732868219250393148) (lf 15235113123)) (node (lf 106115557138589) (lf 8855220876281263800364) (lf 106115557138589) (lf 106115557138589)) (node (lf 7449927751) (lf 1062952878165819452) (lf 7449927751) (lf 7449927751))) (node (node (lf 1543675923) (lf 3244321) (lf 891797393312710682) (lf 1543675923)) (node (lf 1342104577746755618) (lf 8412471985918548705304) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 15302557828) (lf 9298059838636526469184) (lf 15302557828) (lf 15302557828)) (node (lf 1135037413930598572) (lf 693631314334793740) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 101165808427156) (lf 3342687) (lf 8191246169420499304480) (lf 101165808427156)) (node (lf 26941189365801) (lf 6641602571436743295004) (lf 26941189365801) (lf 26941189365801)) (node (lf 52232775721031) (lf 135799081664524) (lf 52232775721031) (lf 52232775721031)) (node (lf 1728691) (lf 9445723834631716569100) (lf 1728691) (lf 1728691))) (node (node (lf 8117414157133615939724) (lf 1035913685531148316) (lf 8781496949281563050026) (lf 8117414157133615939724)) (node (lf 3825541145) (lf 9371846796239801221150) (lf 3825541145) (lf 3825541145)) (node (lf 69825498701911) (lf 1112519960179884058) (lf 69825498701911) (lf 69825498701911)) (node (lf 139105067049149) (lf 120952453464078) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1335443) (lf 3187075) (lf 891794095985967124) (lf 1335443)) (node (lf 125905692565667) (lf 1144024265844047944) (lf 9445795924111591833670) (lf 125905692565667)) (node (lf 4362592315) (lf 8855337969871575646252) (lf 4362592315) (lf 4362592315)) (node (lf 7584145481) (lf 129750358917208) (lf 7584145481) (lf 7584145481))) (node (node (lf 83418980732527781374738436) (lf 3178801) (lf 8707755000186771390490) (lf 83418980732527781374738436)) (node (lf 59926672416811) (lf 8855274908481676066840) (lf 59926672416811) (lf 59926672416811)) (node (lf 5973286983) (lf 8855401035659521736776) (lf 5973286983) (lf 5973286983)) (node (lf 131407411994799) (lf 6272631652368769122316) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 6862900449933387776138) (lf 3342703) (lf 9445804910420125663264) (lf 6862900449933387776138)) (node (lf 483379) (lf 9297996768450533867548) (lf 483379) (lf 483379)) (node (lf 66526426882121) (lf 1112519959240359948) (lf 66526426882121) (lf 66526426882121)) (node (lf 16980549813) (lf 999880487445102606) (lf 16980549813) (lf 16980549813))) (node (node (lf 122608365592731) (lf 1080950781316562974) (lf 8781650071668893925418) (lf 122608365592731)) (node (lf 67623924883483) (lf 6862972514117985091624) (lf 67623924883483) (lf 67623924883483)) (node (lf 140202699579551) (lf 1112519960582537248) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445872510601273245884) (lf 1071965570347876366) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 122887) (lf 3326217) (lf 8781650059574266019860) (lf 122887)) (node (lf 2751782947) (lf 1144039659006836836) (lf 8781713150650979549278) (lf 2751782947)) (node (lf 17114325167) (lf 9372080991117006307372) (lf 17114325167) (lf 17114325167)) (node (lf 13282196221107966115880) (lf 666609712007069708) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 7822230220957683957892) (lf 3440955) (lf 6272631663363885400096) (lf 7822230220957683957892)) (node (lf 59927477723149) (lf 8265105198911463276568) (lf 59927477723149) (lf 59927477723149)) (node (lf 1958095) (lf 9298276015816687157320) (lf 1958095) (lf 1958095)) (node (lf 7584194609) (lf 8707628891700623392780) (lf 7584194609) (lf 7584194609))) (node (node (lf 18143888187405) (lf 3539325) (lf 8191201135623248773156) (lf 18143888187405)) (node (lf 101716973625493) (lf 9371909845535072895004) (lf 101716973625493) (lf 101716973625493)) (node (lf 103972048137830297449857048) (lf 12013207566) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1153058410315284664) (lf 738678302235164686) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 53330676293657) (lf 783720902490964012) (lf 1153030364848504880) (lf 53330676293657)) (node (lf 35738222026797) (lf 9298023796645367906344) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010313249) (lf 1112518861741981738) (lf 70925010313249) (lf 70925010313249)) (node (lf 9445881518900173848766) (lf 1153052355081388046) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1269899) (lf 3293461) (lf 738675004505620506) (lf 1269899)) (node (lf 3288670245) (lf 8855139800492854706200) (lf 3288670245) (lf 3288670245)) (node (lf 106115557171361) (lf 7084387492795500675124) (lf 106115557171361) (lf 106115557171361)) (node (lf 68727060930605) (lf 6051198665889813790732) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1253401) (lf 3342663) (lf 8781415878990712094752) (lf 1253401)) (node (lf 1062952877763625100) (lf 7084261378811794538524) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14698602707) (lf 9150621013826612281444) (lf 14698602707) (lf 14698602707)) (node (lf 679987) (lf 8781496932788888633356) (lf 679987) (lf 679987))) (node (node (lf 121506572230805) (lf 1008889888743620632) (lf 8707863092075386617892) (lf 121506572230805)) (node (lf 1564851) (lf 6641584558137745408030) (lf 1564851) (lf 1564851)) (node (lf 12839492374438441811996) (lf 135799618863124) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16846119099) (lf 990882084149297166) (lf 16846119099) (lf 16846119099))) (node (node (lf 123705863938201) (lf 864786795295408174) (lf 891816086218522684) (lf 123705863938201)) (node (lf 68723570810909) (lf 8412724196293774934056) (lf 68723570810909) (lf 68723570810909)) (node (lf 15369789603) (lf 135804584968240) (lf 15369789603) (lf 15369789603)) (node (lf 70926889525313) (lf 720657310145576980) (lf 70926889525313) (lf 70926889525313))))) (node (node (node (node (lf 286727) (lf 141304224686273) (lf 990873288056373268) (lf 286727)) (node (lf 29140078370853) (lf 1008911878976176192) (lf 990900775847395398) (lf 29140078370853)) (node (lf 139101174472861) (lf 7084360466799689891884) (lf 139101174472861) (lf 139101174472861)) (node (lf 131407143526567) (lf 108863664357446) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10134659219) (lf 3195173) (lf 1062934181702926362) (lf 10134659219)) (node (lf 102815948431523) (lf 6862963498122637312024) (lf 102815948431523) (lf 102815948431523)) (node (lf 1468229558448218118) (lf 9150593972437638709312) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 69826572574767) (lf 8781343810401557757964) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 32437673615379) (lf 3539303) (lf 999887084515426336) (lf 32437673615379)) (node (lf 62125695688745) (lf 7084333436405832597532) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108007568553951430) (lf 76971719942156) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121131109) (lf 8781713105571002810380) (lf 8121131109) (lf 8121131109))) (node (node (lf 52229017165851) (lf 1144000076588236828) (lf 8707755008982864412714) (lf 52229017165851)) (node (lf 12416622745) (lf 6641602578033813061672) (lf 12416622745) (lf 12416622745)) (node (lf 1576329145255452758) (lf 1112482577186635808) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 141304224653533) (lf 140746078683150) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 172037) (lf 3252619) (lf 8781541973183208931348) (lf 172037)) (node (lf 125905692598437) (lf 1135023663659057236) (lf 1153042459476590680) (lf 125905692598437)) (node (lf 4228341791) (lf 9150539918246993887276) (lf 4228341791) (lf 4228341791)) (node (lf 6912811049) (lf 135805658841176) (lf 6912811049) (lf 6912811049))) (node (node (lf 117108257235091) (lf 3309873) (lf 1062934181703254042) (lf 117108257235091)) (node (lf 33538124898317) (lf 9150449835259330035736) (lf 33538124898317) (lf 33538124898317)) (node (lf 1794255) (lf 9298167929425630068808) (lf 1794255) (lf 1794255)) (node (lf 9372026984762366017710) (lf 738667310608580620) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 8043618172539877081226) (lf 3252619) (lf 8707628904894762926116) (lf 8043618172539877081226)) (node (lf 1532083) (lf 8265006121918684200988) (lf 1532083) (lf 1532083)) (node (lf 66526963769429) (lf 98417028366350) (lf 66526963769429) (lf 66526963769429)) (node (lf 991351) (lf 720660604922314766) (lf 991351) (lf 991351))) (node (node (lf 999903581619609750) (lf 774711504212951080) (lf 891816085010481200) (lf 999903581619609750)) (node (lf 105016045559979) (lf 8412499016312405999656) (lf 105016045559979) (lf 105016045559979)) (node (lf 9371954918371161129118) (lf 90165859475492) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 115457138711704186634616894) (lf 129749620555790) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4764852231) (lf 3260685) (lf 9445804903823055896596) (lf 4764852231)) (node (lf 11342766243) (lf 1135043454868357240) (lf 11342766243) (lf 11342766243)) (node (lf 35738221944865) (lf 9150449847353957941294) (lf 35738221944865) (lf 35738221944865)) (node (lf 15906726115) (lf 765688905285615628) (lf 15906726115) (lf 15906726115))) (node (node (lf 5838675991) (lf 3309885) (lf 738678305724858400) (lf 5838675991)) (node (lf 130303739125925) (lf 8855446045267516456984) (lf 130303739125925) (lf 130303739125925)) (node (lf 15101190345) (lf 9150548947436481200212) (lf 15101190345) (lf 15101190345)) (node (lf 141303419363565) (lf 891789696731316236) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 51129505521677) (lf 3441023) (lf 891802892078989348) (lf 51129505521677)) (node (lf 6936804533563976614036) (lf 9371954881531346681884) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832853147) (lf 122057803939854) (lf 14832853147) (lf 14832853147)) (node (lf 2056315) (lf 891800691847462926) (lf 2056315) (lf 2056315))) (node (node (lf 10625756967207516225560) (lf 900814492802809900) (lf 130849266401328) (lf 10625756967207516225560)) (node (lf 33539064504349) (lf 8486403086197690269736) (lf 33539064504349) (lf 33539064504349)) (node (lf 141302345490653) (lf 135802302988336) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023841393) (lf 6936669407425293664276) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 10537246853) (lf 3490073) (lf 8191093043734633545754) (lf 10537246853)) (node (lf 101166412513444) (lf 6641539518842936737816) (lf 101166412513444) (lf 101166412513444)) (node (lf 1153027620231151800) (lf 9298023803242437673012) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 139104396091627) (lf 7305577262904345001996) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 48930482233365) (lf 3211609) (lf 990879885126139936) (lf 48930482233365)) (node (lf 26941189316623) (lf 9371657643955939688476) (lf 26941189316623) (lf 26941189316623)) (node (lf 1744981) (lf 9372063014101892137072) (lf 1744981) (lf 1744981)) (node (lf 2007267) (lf 8191246158425383026700) (lf 2007267) (lf 2007267))) (node (node (lf 103914654638229) (lf 711654512359882780) (lf 846770192460939306) (lf 103914654638229)) (node (lf 1564823) (lf 8264898036627138740254) (lf 1564823) (lf 1564823)) (node (lf 121510733455517) (lf 1153019920830693396) (lf 121510733455517) (lf 121510733455517)) (node (lf 70926889492573) (lf 93461709930510) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12953329817) (lf 1080959577409585198) (lf 9445624781828193304636) (lf 12953329817)) (node (lf 95509714830349899516968988) (lf 9371954888128416448552) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1053968771944571042) (lf 135805658841136) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 70926620958785) (lf 8781370836397368541204) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 1138821) (lf 141303956119745) (lf 1153002877057630228) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 1135012668542779456) (lf 1153030364848652358) (lf 88253503491431971867082756)) (node (lf 139100905906333) (lf 9297996777246626889772) (lf 139100905906333) (lf 139100905906333)) (node (lf 1108016365720846502) (lf 1112519963132674118) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 14161207443) (lf 3309863) (lf 846761398247063578) (lf 14161207443)) (node (lf 8633859947400709554314) (lf 8264916047727113371672) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127008023044231) (lf 9298239982621621616704) (lf 127008023044231) (lf 127008023044231)) (node (lf 1648386740367253550) (lf 720652909414711308) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 1270046982634954770) (lf 3244397) (lf 8191345248612301635616) (lf 1270046982634954770)) (node (lf 62126769446957) (lf 7084360458003596869660) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798001593970114710) (lf 990890333708189708) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566517) (lf 720657306387382286) (lf 8389566517) (lf 8389566517))) (node (node (lf 52228882915343) (lf 810734803673841694) (lf 1062942977796276266) (lf 52228882915343)) (node (lf 16711688377) (lf 7822194198753371848744) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862875) (lf 1112492472791433248) (lf 140202833862875) (lf 140202833862875)) (node (lf 139104664527037) (lf 999902477677985806) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 1062930883168370708) (lf 2483200005)) (node (lf 125906229436549) (lf 1080987065200279648) (lf 1153051255569743960) (lf 125906229436549)) (node (lf 12953575611) (lf 9150593961442522431532) (lf 12953575611) (lf 12953575611)) (node (lf 8121000009) (lf 1062970470351863900) (lf 8121000009) (lf 8121000009))) (node (node (lf 117108257235077) (lf 3522869) (lf 8707854079378573721626) (lf 117108257235077)) (node (lf 26941055082509) (lf 8855337958876459368472) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794187) (lf 9150611991234194735176) (lf 1794187) (lf 1794187)) (node (lf 9372022478413690945710) (lf 8781388846397831544844) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 33537319477275) (lf 3449251) (lf 90165859450916) (lf 33537319477275)) (node (lf 33538661720085) (lf 8265042150715703230492) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526426865689) (lf 98417699536910) (lf 66526426865689) (lf 66526426865689)) (node (lf 2040055) (lf 846761396367736846) (lf 2040055) (lf 2040055))) (node (node (lf 35736342749213) (lf 900812293779554344) (lf 1062952873400696880) (lf 35736342749213)) (node (lf 138001260044443) (lf 9371729708147047514152) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332690051161) (lf 1062947929356861476) (lf 53332690051161) (lf 53332690051161)) (node (lf 141304358887647) (lf 1062970465587003406) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 2751668231) (lf 3244303) (lf 6936696432321592819738) (lf 2751668231)) (node (lf 11745419427) (lf 6198808653873847435288) (lf 11745419427) (lf 11745419427)) (node (lf 96716463925156082222497824) (lf 8855337970971087274030) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16846282987) (lf 76971719639052) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268893319) (lf 3440961) (lf 8781388857392947822624) (lf 10268893319)) (node (lf 103915460010125) (lf 8855473066865280729112) (lf 103915460010125) (lf 103915460010125)) (node (lf 16175079625) (lf 9298239994716249522262) (lf 16175079625) (lf 16175079625)) (node (lf 140753663541484) (lf 1062926485121531916) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 51131384569877) (lf 702645114081869848) (lf 990882084149723172) (lf 51131384569877)) (node (lf 9002857884217955877012) (lf 9150620974244193681436) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698569883) (lf 135805658841102) (lf 14698569883) (lf 14698569883)) (node (lf 17114833147) (lf 1062937480237678606) (lf 17114833147) (lf 17114833147))) (node (node (lf 106113677910173) (lf 1026915282369413164) (lf 1071977664975962160) (lf 106113677910173)) (node (lf 68723570860061) (lf 9371846801737359360040) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345490593) (lf 12013207600) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023808609) (lf 8707556838504631844884) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1215997190170861574) (lf 3277083) (lf 6936741468317866606618) (lf 1215997190170861574)) (node (lf 12349415588) (lf 8855148807692109463576) (lf 12349415588) (lf 12349415588)) (node (lf 1153027620096901280) (lf 7379562422871689527354) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 139104127639725) (lf 8707529812508821061644) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 84628054252200188107210772) (lf 3178845) (lf 1153009474127396896) (lf 84628054252200188107210772)) (node (lf 61026049810447) (lf 7379454319987958022172) (lf 61026049810447) (lf 61026049810447)) (node (lf 121510330785941) (lf 135799081385996) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023651) (lf 990868890010189836) (lf 2023651) (lf 2023651))) (node (node (lf 121508719763613) (lf 810733704162213916) (lf 999892582073237546) (lf 121508719763613)) (node (lf 2023575) (lf 7084324430306089467934) (lf 2023575) (lf 2023575)) (node (lf 139103322218653) (lf 135800021188634) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672658419772) (lf 990885382684229646) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1335331) (lf 837768496066019380) (lf 1071960072789884988) (lf 1335331)) (node (lf 139101174472891) (lf 8855473075661373751336) (lf 139101174472891) (lf 139101174472891)) (node (lf 130307497681061) (lf 140754065293360) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304359002361) (lf 8117306064141126238228) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 1204359) (lf 9482770506746634698944) (lf 8191201126827155750932) (lf 1204359)) (node (lf 88255274414894044227608580) (lf 1026930675532202056) (lf 9445723866517553774662) (lf 88255274414894044227608580)) (node (lf 9298023808194401632412) (lf 9298023798844391161900) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8121016421) (lf 122053777408088) (lf 8121016421) (lf 8121016421))) (node (node (lf 29138736029715) (lf 3260715) (lf 8781496940485470027802) (lf 29138736029715)) (node (lf 1417261) (lf 9297933715856727310360) (lf 1417261) (lf 1417261)) (node (lf 1035945575462789254) (lf 9372081002112122585152) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 140203907735783) (lf 8117288045344570212364) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 120407060603027) (lf 3211631) (lf 8707863089876363362336) (lf 120407060603027)) (node (lf 11216124835161333678124) (lf 7379535384781250838556) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 48934106603545) (lf 1062926485121556492) (lf 48934106603545) (lf 48934106603545)) (node (lf 16712114389) (lf 846758097832804366) (lf 16712114389) (lf 16712114389))) (node (node (lf 105014166282395) (lf 954849991749959710) (lf 8707854088174666743850) (lf 105014166282395)) (node (lf 9150449853405299277976) (lf 8855211866882985787432) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202833862815) (lf 990890335050367008) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872513900345131196) (lf 108857557303310) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11074183301) (lf 3211529) (lf 8707854076080038838292) (lf 11074183301)) (node (lf 8412526037914533249156) (lf 1035953267949748324) (lf 9445732885811436437596) (lf 8412526037914533249156)) (node (lf 12819325103) (lf 9150666019036560490540) (lf 12819325103) (lf 12819325103)) (node (lf 8121098281) (lf 1112519964743286878) (lf 8121098281) (lf 8121098281))) (node (node (lf 6641530511650192507012) (lf 3473719) (lf 8781650062872800903194) (lf 6641530511650192507012)) (node (lf 59926672416781) (lf 7896161310237346398232) (lf 59926672416781) (lf 59926672416781)) (node (lf 761869) (lf 9298194951023394340936) (lf 761869) (lf 761869)) (node (lf 8657969263) (lf 7305676342096147333132) (lf 8657969263) (lf 8657969263))) (node (node (lf 51129237069845) (lf 3219847) (lf 1071946878650023972) (lf 51129237069845)) (node (lf 93091568025198314593337364) (lf 9298059818845317169180) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526426767385) (lf 103366105989134) (lf 66526426767385) (lf 66526426767385)) (node (lf 2039929) (lf 999883785980035086) (lf 2039929) (lf 2039929))) (node (node (lf 53330676293663) (lf 1035920282600914984) (lf 990900775847247920) (lf 53330676293663)) (node (lf 9224218816401005428890) (lf 7379535391378320605224) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690018337) (lf 846775147645337642) (lf 53332690018337) (lf 53332690018337)) (node (lf 140203773386943) (lf 1071978764487606286) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 9740205152083657146372) (lf 3178773) (lf 8707583863400931000346) (lf 9740205152083657146372)) (node (lf 15503515783) (lf 7379400274593406222360) (lf 15503515783) (lf 15503515783)) (node (lf 96718788228421268019740704) (lf 9150611976940543574062) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9224444023324234498218) (lf 1071933684510212108) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 10671546503) (lf 3162439) (lf 765699903489130528) (lf 10671546503)) (node (lf 846771849111306380) (lf 6198817663272125448220) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 131956429406408) (lf 9298276029010826690656) (lf 131956429406408) (lf 131956429406408)) (node (lf 958515) (lf 846753701665669132) (lf 958515) (lf 958515))) (node (node (lf 103914654638235) (lf 783709907374686232) (lf 1153011673150980132) (lf 103914654638235)) (node (lf 1564857) (lf 9372062967922403770396) (lf 1564857) (lf 1564857)) (node (lf 68725987057749) (lf 135799618535444) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114816747) (lf 90163174998030) (lf 17114816747) (lf 17114816747))) (node (node (lf 12953329823) (lf 1135001673426501676) (lf 1153043558988234800) (lf 12953329823)) (node (lf 35738221912093) (lf 8265105207707556298792) (lf 35738221912093) (lf 35738221912093)) (node (lf 17248821409) (lf 120958292295728) (lf 17248821409) (lf 17248821409)) (node (lf 70927023611969) (lf 6272613642368306118676) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1215997190170861574) (lf 3440927) (lf 8707628899397204787226) (lf 1215997190170861574)) (node (lf 32438747488291) (lf 7084306412609045069848) (lf 32438747488291) (lf 32438747488291)) (node (lf 15369674885) (lf 9371846811632964010042) (lf 15369674885) (lf 15369674885)) (node (lf 139104127590573) (lf 6272586616372495335436) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 87971199107220) (lf 3211615) (lf 8707709967489032486944) (lf 87971199107220)) (node (lf 1071961176664260774) (lf 8486258964412544385052) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134705007206549) (lf 1112482575844458508) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056403) (lf 1152998479011446796) (lf 2056403) (lf 2056403))) (node (node (lf 121508719730829) (lf 954848892238331932) (lf 846770194340085802) (lf 121508719730829)) (node (lf 8120639541) (lf 8264925058224903012382) (lf 8120639541) (lf 8120639541)) (node (lf 1135030266232520860) (lf 98416626171930) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224768237) (lf 1153014971685486606) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 11208532131) (lf 864793392365174842) (lf 8781641074365243818044) (lf 11208532131)) (node (lf 103916399599773) (lf 7084333445201925619756) (lf 103916399599773) (lf 103916399599773)) (node (lf 15906676901) (lf 990895284127760444) (lf 15906676901) (lf 15906676901)) (node (lf 141304358969585) (lf 6936741465019331723284) (lf 141304358969585) (lf 141304358969585)))))) (node (node (node (node (node (lf 155653) (lf 141304224751857) (lf 846758097833033748) (lf 155653)) (node (lf 8338730055520019054755) (lf 1116994971498381370) (lf 8781713131959281877052) (lf 8338730055520019054755)) (node (lf 139101174472885) (lf 9150368781461153497132) (lf 139101174472885) (lf 139101174472885)) (node (lf 7449927719) (lf 1112518862949941308) (lf 7449927719) (lf 7449927719))) (node (node (lf 1812111379) (lf 3277089) (lf 84668301312026) (lf 1812111379)) (node (lf 96218878664867) (lf 8855193843688383250456) (lf 96218878664867) (lf 96218878664867)) (node (lf 1630279) (lf 9371846814931498893376) (lf 1630279) (lf 1630279)) (node (lf 1135039063399366828) (lf 8117261023746805940236) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1269787) (lf 3490145) (lf 8707755003485306273824) (lf 1269787)) (node (lf 35737416622125) (lf 6862963500321660567580) (lf 35737416622125) (lf 35737416622125)) (node (lf 103367511432038939215151126) (lf 846775145632071692) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9224480056518695862450) (lf 8707863078881247084556) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8117414155484147122316) (lf 1080949681804935196) (lf 9445579735936314867754) (lf 8117414155484147122316)) (node (lf 8120639513) (lf 8855446048566051340318) (lf 8120639513) (lf 8120639513)) (node (lf 53332690001951) (lf 806234503990509600) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224719085) (lf 122052099309582) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 729663413244969092) (lf 3195139) (lf 8117459186528457113620) (lf 729663413244969092)) (node (lf 125906229436579) (lf 1008922874092453972) (lf 999920069864292440) (lf 125906229436579)) (node (lf 4362592303) (lf 9150485875051465343020) (lf 4362592303) (lf 4362592303)) (node (lf 7584145449) (lf 135805524607064) (lf 7584145449) (lf 7584145449))) (node (node (lf 83418980840616371656237074) (lf 3211569) (lf 8781541976481743814682) (lf 83418980840616371656237074)) (node (lf 33538124898341) (lf 7379562404179991855128) (lf 33538124898341) (lf 33538124898341)) (node (lf 598087) (lf 9150548940839411433544) (lf 598087) (lf 598087)) (node (lf 140203773485231) (lf 738667307924226060) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 8043492070650799079562) (lf 3408241) (lf 765702099828031524) (lf 8043492070650799079562)) (node (lf 417827) (lf 9371783744745506291740) (lf 417827) (lf 417827)) (node (lf 48934106505241) (lf 135799618306062) (lf 48934106505241) (lf 48934106505241)) (node (lf 16443547861) (lf 1062930883167813646) (lf 16443547861) (lf 16443547861))) (node (node (lf 855771900802187414) (lf 1116979578335592478) (lf 8781713122063677227050) (lf 855771900802187414)) (node (lf 94902964506261946789871642) (lf 7084333443002902364200) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9371954918371161194702) (lf 1153019921635999776) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 2089087) (lf 1153030364848504846) (lf 2089087) (lf 2089087)))) (node (node (node (lf 581639) (lf 3178765) (lf 9445732846229017837588) (lf 581639)) (node (lf 3154452519) (lf 1117024658312331376) (lf 9445795937305731367006) (lf 3154452519)) (node (lf 17114325151) (lf 7379562416274619760686) (lf 17114325151) (lf 17114325151)) (node (lf 13282196226605658472488) (lf 693631310173945868) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 7822230220957885309060) (lf 3522875) (lf 738678303040503840) (lf 7822230220957885309060)) (node (lf 90673421238057828838834188) (lf 8855401009271242670104) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14966972615) (lf 9372062992111659581512) (lf 14966972615) (lf 14966972615)) (node (lf 70926084186161) (lf 8781415867995595816972) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 33537319477269) (lf 3359103) (lf 8707709969688055742500) (lf 33537319477269)) (node (lf 103915996881045) (lf 8855446047466539712540) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967087323) (lf 16576610318) (lf 14967087323) (lf 14967087323)) (node (lf 1153058410315284664) (lf 765699900402040846) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10625612834976808796184) (lf 810742500255236140) (lf 120952453791792) (lf 10625612834976808796184)) (node (lf 35738222026781) (lf 7822320299542938452008) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010280481) (lf 1071955129014272042) (lf 70925010280481) (lf 70925010280481)) (node (lf 9408965512754617893054) (lf 5903651739295679725588) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1400971) (lf 3375385) (lf 6936714446720102334490) (lf 1400971)) (node (lf 335909) (lf 9150287705672744402968) (lf 335909) (lf 335909)) (node (lf 141300197728417) (lf 7379535397975390371892) (lf 141300197728417) (lf 141300197728417)) (node (lf 68726792429613) (lf 6272559594774731063308) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1677910037) (lf 3391829) (lf 846764694902800416) (lf 1677910037)) (node (lf 1433647) (lf 7895918118056491204636) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 9150666049822886068324) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395718072385586) (lf 9445579719443640451084) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 103914386186381) (lf 1026904287253135384) (lf 8781650068370359042084) (lf 103914386186381)) (node (lf 1466535) (lf 6862945487022662680606) (lf 1466535) (lf 1466535)) (node (lf 123709890978005) (lf 990890334245060628) (lf 123709890978005) (lf 123709890978005)) (node (lf 9372081034554964132026) (lf 999889283538255886) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 12953329821) (lf 963865987097739310) (lf 8191246184813662093372) (lf 12953329821)) (node (lf 95507501207548606221221916) (lf 8855446054063609479208) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15772475619) (lf 129754385449008) (lf 15772475619) (lf 15772475619)) (node (lf 70926889394241) (lf 8117288049742616723476) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 286739) (lf 141304224555201) (lf 999880487445331988) (lf 286739)) (node (lf 55528357437477) (lf 1026926277485690944) (lf 999907975236354118) (lf 55528357437477)) (node (lf 103915996946589) (lf 7084387488397454164012) (lf 103915996946589) (lf 103915996946589)) (node (lf 127008828350631) (lf 135802974306374) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10403094675) (lf 3227941) (lf 1071941381091885082) (lf 10403094675)) (node (lf 129205167038635) (lf 7084324427007554584600) (lf 129205167038635) (lf 129205167038635)) (node (lf 12027736550504451858438) (lf 9298167925027583557696) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 69826438291503) (lf 9445426597056309575692) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10404224882845128286226) (lf 3309929) (lf 1062937480238137376) (lf 10404224882845128286226)) (node (lf 62126769446959) (lf 8264925057125391384604) (lf 62126769446959) (lf 62126769446959)) (node (lf 1108007568553951382) (lf 98415686647820) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131093) (lf 9445795892225754628108) (lf 8121131093) (lf 8121131093))) (node (node (lf 52229017165839) (lf 756691608145297438) (lf 8781541985277836836906) (lf 52229017165839)) (node (lf 16711622837) (lf 6862963506918730334248) (lf 16711622837) (lf 16711622837)) (node (lf 1576312652513853470) (lf 98417028497440) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 141304224653501) (lf 891816085010481166) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 303109) (lf 3293443) (lf 9445624759837960749076) (lf 303109)) (node (lf 125906229469349) (lf 1026938372113596502) (lf 1062971565098647640) (lf 125906229469349)) (node (lf 8523341883) (lf 8265105209906579554348) (lf 8523341883) (lf 8523341883)) (node (lf 8121098341) (lf 140749501890648) (lf 8121098341) (lf 8121098341))) (node (node (lf 117110136283283) (lf 3375413) (lf 1071941381092212762) (lf 117110136283283)) (node (lf 59927477723179) (lf 7896107267041817853976) (lf 59927477723179) (lf 59927477723179)) (node (lf 1925327) (lf 9371954905720602493000) (lf 1925327) (lf 1925327)) (node (lf 8855513644349823500462) (lf 8117306059743079727116) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1286173) (lf 3375481) (lf 8781415881189735350308) (lf 1286173)) (node (lf 1466531) (lf 8855301932278463594524) (lf 1466531) (lf 1466531)) (node (lf 53332287332377) (lf 135800423710734) (lf 53332287332377) (lf 53332287332377)) (node (lf 1040503) (lf 738675003700232206) (lf 1040503) (lf 1040503))) (node (node (lf 999903581552459926) (lf 783718703467708456) (lf 103359999082544) (lf 999903581552459926)) (node (lf 103916399583387) (lf 8486285992607378423848) (lf 103916399583387) (lf 103916399583387)) (node (lf 9371954918370892693662) (lf 98417297260580) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 115457101795695841518534718) (lf 130849266401294) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13355901063) (lf 3293453) (lf 6051252716781923729434) (lf 13355901063)) (node (lf 11745435815) (lf 1144050654123114616) (lf 11745435815) (lf 11745435815)) (node (lf 70922862567473) (lf 8265042160611307880494) (lf 70922862567473) (lf 70922862567473)) (node (lf 16846266603) (lf 76969035284492) (lf 16846266603) (lf 16846266603))) (node (node (lf 5838725143) (lf 3350935) (lf 8117306070738196004896) (lf 5838725143)) (node (lf 103915460059277) (lf 9150593950447406153752) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695945) (lf 9150593983432754987092) (lf 1695945) (lf 1695945)) (node (lf 16175194349) (lf 76971719917580) (lf 16175194349) (lf 16175194349))) (node (node (lf 51131384602653) (lf 3539327) (lf 8117459195324550135844) (lf 51131384602653)) (node (lf 9002857885867424759972) (lf 8855464061865049227292) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967070931) (lf 135804584968206) (lf 14967070931) (lf 14967070931)) (node (lf 8523849851) (lf 87966836064270) (lf 8523849851) (lf 8523849851))) (node (node (lf 10625756967207516209176) (lf 954857688331354156) (lf 140746079010864) (lf 10625756967207516209176)) (node (lf 68723570860085) (lf 8855337967672552390696) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025212065) (lf 108863664209968) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023841377) (lf 693635712381304852) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 11610988677) (lf 3162395) (lf 8707601877799440515098) (lf 11610988677)) (node (lf 11342758052) (lf 6862900447727854010392) (lf 11342758052) (lf 11342758052)) (node (lf 9445602264933595545760) (lf 9298059832039456702516) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 132507057873069) (lf 666609716570521612) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5972893717) (lf 3227993) (lf 999887084515098656) (lf 5972893717)) (node (lf 61026184060943) (lf 6420223628153316507676) (lf 61026184060943) (lf 61026184060943)) (node (lf 51133264076821) (lf 9372081028500401651824) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007251) (lf 8707754992490189996044) (lf 2007251) (lf 2007251))) (node (node (lf 121506840682645) (lf 756690508633669660) (lf 891806189405732906) (lf 121506840682645)) (node (lf 2023615) (lf 8855193846986918133790) (lf 2023615) (lf 2023615)) (node (lf 139103053766813) (lf 806232304564568090) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926889492541) (lf 846770192460890126) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 15100813465) (lf 1116988374428614702) (lf 990895278289256508) (lf 15100813465)) (node (lf 106115557187765) (lf 8486529186987256873000) (lf 106115557187765) (lf 106115557187765)) (node (lf 1876069) (lf 140746078707760) (lf 1876069) (lf 1876069)) (node (lf 70926084087873) (lf 738671705970737172) (lf 70926084087873) (lf 70926084087873))))) (node (node (node (node (lf 1204357) (lf 9482770506747171700960) (lf 7305757411287486660628) (lf 1204357)) (node (lf 88255274414894044227608610) (lf 1144019867797536832) (lf 8191345269503022563398) (lf 88255274414894044227608610)) (node (lf 7084401006900703232156) (lf 7379562415175108132908) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1108012517094375590) (lf 120958292295768) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14161240211) (lf 3162411) (lf 8117414153830718210074) (lf 14161240211)) (node (lf 8633913991695816810634) (lf 8412490000317058220056) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1035945575865450695) (lf 9372026958916594040896) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 132507192090855) (lf 6936696424625011425292) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1270046982769172498) (lf 3309933) (lf 8707854082677108604960) (lf 1270046982769172498)) (node (lf 62126769446953) (lf 7379508363183486566428) (lf 62126769446953) (lf 62126769446953)) (node (lf 53332287348821) (lf 1112510063635562508) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852433461) (lf 738671705165299726) (lf 7852433461) (lf 7852433461))) (node (node (lf 52231030431759) (lf 837756401438113822) (lf 1071950177185234986) (lf 52231030431759)) (node (lf 12416524441) (lf 8264916056523206393896) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862871) (lf 98417028825120) (lf 140202833862871) (lf 140202833862871)) (node (lf 139104664395965) (lf 1062952873400696846) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 1071938082557329428) (lf 10000375941)) (node (lf 6641602578041397330052) (lf 1117015862219309152) (lf 1153052355081388120) (lf 6641602578041397330052)) (node (lf 12953575599) (lf 9371954890327439704108) (lf 12953575599) (lf 12953575599)) (node (lf 8120999977) (lf 1071977669606621276) (lf 8120999977) (lf 8120999977))) (node (node (lf 117110136316053) (lf 3359031) (lf 8781641055673546145818) (lf 117110136316053)) (node (lf 59926672416805) (lf 9150485864056349065240) (lf 59926672416805) (lf 59926672416805)) (node (lf 1925259) (lf 9371972920119112007752) (lf 1925259) (lf 1925259)) (node (lf 1974385) (lf 9445471633052583362572) (lf 1974385) (lf 1974385))) (node (node (lf 51129505521691) (lf 3506553) (lf 990882084149395492) (lf 51129505521691)) (node (lf 64324987297813) (lf 8486403079600620503068) (lf 64324987297813) (lf 64324987297813)) (node (lf 66526963769417) (lf 135801094881294) (lf 66526963769417) (lf 66526963769417)) (node (lf 2089207) (lf 891797393312530446) (lf 2089207) (lf 2089207))) (node (node (lf 53328528793629) (lf 954855489308098600) (lf 1071960072789655600) (lf 53328528793629)) (node (lf 7010609527555859234970) (lf 7084360464600666636328) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 70925010329693) (lf 1071955128611618852) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358887615) (lf 1071977664975962126) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1188972293469028356) (lf 3260687) (lf 7305631313796454940698) (lf 1188972293469028356)) (node (lf 15503515811) (lf 6420169582758764707864) (lf 15503515811) (lf 15503515811)) (node (lf 96718788228421268288241712) (lf 9150485876150976970798) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16040943787) (lf 990868890009583628) (lf 16040943787) (lf 16040943787))) (node (node (lf 14429659287) (lf 3506497) (lf 765699900804775968) (lf 14429659287)) (node (lf 130304812884133) (lf 9150666008041444212760) (lf 130304812884133) (lf 130304812884133)) (node (lf 1843401) (lf 9150666047623862812768) (lf 1843401) (lf 1843401)) (node (lf 974965) (lf 1071933684510490636) (lf 974965) (lf 974965))) (node (node (lf 51131384569869) (lf 711652313336627224) (lf 999889283538681892) (lf 51131384569869)) (node (lf 516153) (lf 9150666010240467468316) (lf 516153) (lf 516153)) (node (lf 16846119067) (lf 140749501890574) (lf 16846119067) (lf 16846119067)) (node (lf 16980599019) (lf 1071944679626637326) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805829785) (lf 1035922481624170540) (lf 1153042459476590640) (lf 10805829785)) (node (lf 35738221977645) (lf 7896161319033439420456) (lf 35738221977645) (lf 35738221977645)) (node (lf 17248821469) (lf 7986675760) (lf 17248821469) (lf 17248821469)) (node (lf 70927023808577) (lf 8781343814799604269076) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 148436083138566) (lf 3293467) (lf 7305676349792728727578) (lf 148436083138566)) (node (lf 1400875) (lf 9297870665461944008728) (lf 1400875) (lf 1400875)) (node (lf 15369674953) (lf 8265006138411358617658) (lf 15369674953) (lf 15369674953)) (node (lf 139104396091621) (lf 8781316788803793485836) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 88520954929301) (lf 3195229) (lf 846764696781946912) (lf 88520954929301)) (node (lf 131403384971431) (lf 7895963154052764991516) (lf 131403384971431) (lf 131403384971431)) (node (lf 14295916693) (lf 1112470481216372748) (lf 14295916693) (lf 14295916693)) (node (lf 2023635) (lf 999876089399148556) (lf 2023635) (lf 2023635))) (node (node (lf 103914386137229) (lf 837755301926486044) (lf 1062942977795948586) (lf 103914386137229)) (node (lf 9076653869361316282518) (lf 7895981169550786134046) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103053717661) (lf 846775146571595802) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852675792889672658288700) (lf 999892582073188366) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 2885984291) (lf 1026919680415924276) (lf 1153024867290513468) (lf 2885984291)) (node (lf 103916399665325) (lf 9150620980841263448104) (lf 103916399665325) (lf 103916399665325)) (node (lf 15369789605) (lf 103366106218556) (lf 15369789605) (lf 15369789605)) (node (lf 141304359002353) (lf 8707601874500905631764) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 1335431) (lf 9482770504547611443392) (lf 8707709960891962720276) (lf 1335431)) (node (lf 95119098552483) (lf 1035937874786959432) (lf 8707863110767084290118) (lf 95119098552483)) (node (lf 9298010295745849426076) (lf 9371810775139363586092) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6913040457) (lf 135804584968280) (lf 6913040457) (lf 6913040457))) (node (node (lf 29139004497941) (lf 3309867) (lf 9445579727140221845530) (lf 29139004497941)) (node (lf 26941055131685) (lf 7084333434206809341976) (lf 26941055131685) (lf 26941055131685)) (node (lf 1035945575865442438) (lf 9150539933640156676168) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 132507192058031) (lf 8191075021639542636556) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 120409073885339) (lf 3244399) (lf 8781650066171335786528) (lf 120409073885339)) (node (lf 11216124835161333678120) (lf 8264979100320919928860) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 53332287348809) (lf 1062947927746248716) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712114357) (lf 891794094777597966) (lf 16712114357) (lf 16712114357))) (node (node (lf 122606352326811) (lf 963857191004717086) (lf 8781641064469639168042) (lf 122606352326811)) (node (lf 1531963) (lf 9150359772062875484200) (lf 1531963) (lf 1531963)) (node (lf 140202699612375) (lf 1062947929088426016) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445872513900345000124) (lf 990900775847247886) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1220741) (lf 3227913) (lf 8781641052375011262484) (lf 1220741)) (node (lf 8412526040113556504708) (lf 1080989264223535204) (lf 8781713149551467921500) (lf 8412526040113556504708)) (node (lf 12819325087) (lf 9372026947921477763116) (lf 12819325087) (lf 12819325087)) (node (lf 7583899689) (lf 1071986465699643500) (lf 7583899689) (lf 7583899689))) (node (node (lf 7822122132367603810436) (lf 3522871) (lf 8781713113267584204826) (lf 7822122132367603810436)) (node (lf 33538124849165) (lf 8265096191712208519192) (lf 33538124849165) (lf 33538124849165)) (node (lf 892941) (lf 9371981927318366765128) (lf 892941) (lf 892941)) (node (lf 7584210993) (lf 765688908372852748) (lf 7584210993) (lf 7584210993))) (node (node (lf 33537051025421) (lf 3391869) (lf 1153011673150652452) (lf 33537051025421)) (node (lf 93091568007182266614972436) (lf 9371846795140289593372) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 103971162662587912732344344) (lf 135802302988302) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8658034777) (lf 1062934181702746126) (lf 8658034777) (lf 8658034777))) (node (node (lf 35736342732825) (lf 1080956278874701864) (lf 999907975236206640) (lf 35736342732825)) (node (lf 9224227823600260169882) (lf 7379562412976084877352) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 70925010329633) (lf 98417699913770) (lf 70925010329633) (lf 70925010329633)) (node (lf 9445881521099734106334) (lf 1153043558988234766) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1188989886728962054) (lf 3195157) (lf 8781370839695903424538) (lf 1188989886728962054)) (node (lf 1384489) (lf 7822122132363240767512) (lf 1384489) (lf 1384489)) (node (lf 96718788228420168508112928) (lf 8855473078959908634670) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 1941613) (lf 1152998479010840588) (lf 1941613) (lf 1941613))) (node (node (lf 14429708439) (lf 3227975) (lf 8117333092335960277024) (lf 14429708439)) (node (lf 1062952877763674276) (lf 6420178592157042720796) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14430150867) (lf 9372063005305799114848) (lf 14430150867) (lf 14430150867)) (node (lf 974931) (lf 8117414146134136815628) (lf 974931) (lf 974931))) (node (node (lf 121506840682651) (lf 837753102903230488) (lf 8191345250811324891172) (lf 121506840682651)) (node (lf 1515687) (lf 9372080982320913285148) (lf 1515687) (lf 1515687)) (node (lf 53332555767837) (lf 846775146168942612) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114816731) (lf 846766893925957646) (lf 17114816731) (lf 17114816731))) (node (node (lf 15100813471) (lf 1144008872681259052) (lf 1071986461069115440) (lf 15100813471)) (node (lf 68723839311917) (lf 8855401018067335692328) (lf 68723839311917) (lf 68723839311917)) (node (lf 1153045214564941984) (lf 120954265763888) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70926889590897) (lf 720657307461222420) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1319053) (lf 3490079) (lf 8781415875692177211418) (lf 1319053)) (node (lf 10994520702001000833058) (lf 7379454317788934766616) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 15302557896) (lf 8855401027962940342330) (lf 15302557896) (lf 15302557896)) (node (lf 1135039063399416036) (lf 693631311650439180) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 828750302635278484) (lf 3244383) (lf 9445579730438756728864) (lf 828750302635278484)) (node (lf 130853629149350) (lf 8855193845887406506012) (lf 130853629149350) (lf 130853629149350)) (node (lf 16443416725) (lf 76969236889612) (lf 16443416725) (lf 16443416725)) (node (lf 2056371) (lf 8191345237617185357836) (lf 2056371) (lf 2056371))) (node (node (lf 6936696433977169445004) (lf 963856091493089308) (lf 8117414162626811232298) (lf 6936696433977169445004)) (node (lf 4362543145) (lf 8486285987109820284958) (lf 4362543145) (lf 4362543145)) (node (lf 1135028616763703452) (lf 84670382014490) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304224768221) (lf 103358119936014) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 11476967587) (lf 900822189384204346) (lf 9445723861019995635772) (lf 11476967587)) (node (lf 139100906021037) (lf 7379481350381815316524) (lf 139100906021037) (lf 139100906021037)) (node (lf 16443547813) (lf 1112510066856788028) (lf 16443547813) (lf 16443547813)) (node (lf 141304358969569) (lf 765693306419363860) (lf 141304358969569) (lf 141304358969569)))))) (node (node (node (node (node (lf 286725) (lf 141304224751841) (lf 891794094777827348) (lf 286725)) (node (lf 1351717) (lf 1135009370007896122) (lf 9445795918614033694780) (lf 1351717)) (node (lf 106115557073053) (lf 9297942734051098345516) (lf 106115557073053) (lf 106115557073053)) (node (lf 108203214782563297027211302) (lf 1153024870713393212) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1812127763) (lf 3293473) (lf 990876586591256602) (lf 1812127763)) (node (lf 102816082665643) (lf 6420241640352802766872) (lf 102816082665643) (lf 102816082665643)) (node (lf 1468229559387750471) (lf 8855401031261475225664) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1957999) (lf 8191048000041778364428) (lf 1957999) (lf 1957999))) (node (node (lf 17044376608787) (lf 3514795) (lf 8781541979780278698016) (lf 17044376608787)) (node (lf 62125695688749) (lf 7084324429206577840156) (lf 62125695688749) (lf 62125695688749)) (node (lf 122609976631495) (lf 891811141905858572) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007157) (lf 8781650055176219508748) (lf 2007157) (lf 2007157))) (node (node (lf 1302559) (lf 1116978478823964700) (lf 891806190613872682) (lf 1302559)) (node (lf 12953526453) (lf 9298239963929923944478) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701855) (lf 1112479278651703328) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224719069) (lf 129749620228110) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1089541) (lf 3219847) (lf 8191246162823429537812) (lf 1089541)) (node (lf 99517413531813) (lf 1026937272601968724) (lf 1062970465587003480) (lf 99517413531813)) (node (lf 4362592287) (lf 9371846803936382615596) (lf 4362592287) (lf 4362592287)) (node (lf 8121016393) (lf 130853897093208) (lf 8121016393) (lf 8121016393))) (node (node (lf 83418980840616371454885892) (lf 3244337) (lf 990876586591584282) (lf 83418980840616371454885892)) (node (lf 24741897609229) (lf 8265006119719660945432) (lf 24741897609229) (lf 24741897609229)) (node (lf 729161) (lf 9371909869724328706120) (lf 729161) (lf 729161)) (node (lf 140203773452463) (lf 6936714439023520940044) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 8043618172539944263818) (lf 3482023) (lf 765702102512386084) (lf 8043618172539944263818)) (node (lf 417811) (lf 7379562406379015110684) (lf 417811) (lf 417811)) (node (lf 66526426882073) (lf 98416625664014) (lf 66526426882073) (lf 66526426882073)) (node (lf 16443547829) (lf 1071938082556772366) (lf 16443547829) (lf 16443547829))) (node (node (lf 999887088878043286) (lf 1134993976845107230) (lf 9445795908718429044778) (lf 999887088878043286)) (node (lf 94905178124558541550665770) (lf 7379481348182792060968) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8265145767599913156766) (lf 806237802793877540) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023726687) (lf 120952453791758) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1543626759) (lf 3195149) (lf 8781713109969049321492) (lf 1543626759)) (node (lf 3154436131) (lf 1135039056821846128) (lf 9445804944504986124382) (lf 3154436131)) (node (lf 1581121) (lf 8265006131814288850990) (lf 1581121) (lf 1581121)) (node (lf 13282196226605524254760) (lf 720652908340822028) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 1237015) (lf 3178813) (lf 6936714450018637217824) (lf 1237015)) (node (lf 103915460059301) (lf 9150548914451132366872) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040714439) (lf 9372081006510169096264) (lf 16040714439) (lf 16040714439)) (node (lf 8657969201) (lf 9445498654650347634700) (lf 8657969201) (lf 8657969201))) (node (node (lf 51129505521685) (lf 3383707) (lf 8781496945983028166692) (lf 51129505521685)) (node (lf 134702859460773) (lf 9150593952646429409308) (lf 134702859460773) (lf 134702859460773)) (node (lf 14832853203) (lf 120958292295694) (lf 14832853203) (lf 14832853203)) (node (lf 136905708437688) (lf 87964151709710) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10625756950164884652056) (lf 837764098019508268) (lf 122052099637296) (lf 10625756950164884652056)) (node (lf 68723839311931) (lf 8265042157312772997160) (lf 68723839311931) (lf 68723839311931)) (node (lf 12987084341976316444704) (lf 1153014971685560362) (lf 12987084341976316444704) (lf 12987084341976316444704)) (node (lf 2105473) (lf 6272586620770541846548) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1155085) (lf 3408153) (lf 7305649328194964455450) (lf 1155085)) (node (lf 401449) (lf 6198817661073102192664) (lf 401449) (lf 401449)) (node (lf 141300197695649) (lf 8264979113515059462196) (lf 141300197695649) (lf 141300197695649)) (node (lf 13429788193594314358828) (lf 666609713886167052) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 5972893719) (lf 3424599) (lf 891800691847594016) (lf 5972893719)) (node (lf 26941189349391) (lf 8264852999531353325596) (lf 26941189349391) (lf 26941189349391)) (node (lf 14698569875) (lf 9150666050922397696102) (lf 14698569875) (lf 14698569875)) (node (lf 2023669) (lf 891789697939456012) (lf 2023669) (lf 2023669))) (node (node (lf 121506572230797) (lf 1116976279800709144) (lf 8781713118765142343716) (lf 121506572230797)) (node (lf 1466519) (lf 7084306415907579953182) (lf 1466519) (lf 1466519)) (node (lf 139103322218715) (lf 1062947928283119636) (lf 139103322218715) (lf 139103322218715)) (node (lf 2072701) (lf 1062939679260966926) (lf 2072701) (lf 2072701))) (node (node (lf 15100813469) (lf 1008901983371526190) (lf 8707755018878469062716) (lf 15100813469)) (node (lf 95509714830349899919687724) (lf 9150593959243499175976) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 15504007331) (lf 135805524607024) (lf 15504007331) (lf 15504007331)) (node (lf 70926621089889) (lf 8191075026037589147668) (lf 70926621089889) (lf 70926621089889))))) (node (node (node (node (lf 1161947396767268868) (lf 141303956250849) (lf 1062930883168043028) (lf 1161947396767268868)) (node (lf 55528894308389) (lf 1080969473014235200) (lf 1062958370959065158) (lf 55528894308389)) (node (lf 139100905971885) (lf 8264979109117012951084) (lf 139100905971885) (lf 139100905971885)) (node (lf 131407143297191) (lf 1112518863621029958) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161191059) (lf 3260709) (lf 1153006175592513562) (lf 14161191059)) (node (lf 129205167022243) (lf 7379472332187444281368) (lf 129205167022243) (lf 129205167022243)) (node (lf 1468229559387742214) (lf 9371954901322555981888) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 1648386740367253606) (lf 6051252709085342334988) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 1270031589472165906) (lf 3178861) (lf 1071944679627096096) (lf 1270031589472165906)) (node (lf 35737416605737) (lf 8855220867485170778140) (lf 35737416605737) (lf 35737416605737)) (node (lf 1108003719927611542) (lf 76973800620044) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121131061) (lf 9445804899425009385484) (lf 8121131061) (lf 8121131061))) (node (node (lf 17044242358287) (lf 774706006654812190) (lf 990885382684606506) (lf 17044242358287)) (node (lf 12953526441) (lf 7084324435803647606824) (lf 12953526441) (lf 12953526441)) (node (lf 1576329145255452702) (lf 135800423841824) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 141304224522429) (lf 103359999082510) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 990873288056700948) (lf 1409392645)) (node (lf 125906229502117) (lf 1117010364661170262) (lf 1071978764487606360) (lf 125906229502117)) (node (lf 4228243487) (lf 9371909854331165917228) (lf 4228243487) (lf 4228243487)) (node (lf 7584129097) (lf 140746079264856) (lf 7584129097) (lf 7584129097))) (node (node (lf 99516339658901) (lf 3391797) (lf 1153006175592841242) (lf 99516339658901)) (node (lf 59926403964941) (lf 8265042148516679974936) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695883) (lf 8486529204579442917448) (lf 1695883) (lf 1695883)) (node (lf 9372026984762365821102) (lf 8191093036038052151308) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 18143888236565) (lf 3408249) (lf 846766893926055972) (lf 18143888236565)) (node (lf 1466515) (lf 9150449837458353291292) (lf 1466515) (lf 1466515)) (node (lf 66526426865737) (lf 98417296834574) (lf 66526426865737) (lf 66526426865737)) (node (lf 974951) (lf 765696601867108366) (lf 974951) (lf 974951))) (node (node (lf 1318945) (lf 837761898996252712) (lf 990895278289027120) (lf 1318945)) (node (lf 138001394393259) (lf 8855220874082240544808) (lf 138001394393259) (lf 138001394393259)) (node (lf 9371950412022486253726) (lf 90167940153380) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304358985967) (lf 140746079010830) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 13356032135) (lf 3162383) (lf 6272613645666841002010) (lf 13356032135)) (node (lf 11342766215) (lf 1144052853146370172) (lf 11342766215) (lf 11342766215)) (node (lf 70922862567457) (lf 8412616113201252728878) (lf 70922862567457) (lf 70922862567457)) (node (lf 15906726059) (lf 846753699786244108) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268893331) (lf 3375425) (lf 8191093047033168429088) (lf 10268893331)) (node (lf 130304812884139) (lf 9298167903037351002136) (lf 130304812884139) (lf 130304812884139)) (node (lf 1843407) (lf 9150593984532266614870) (lf 1843407) (lf 1843407)) (node (lf 17248952559) (lf 990868890009862156) (lf 17248952559) (lf 17248952559))) (node (node (lf 33537050976269) (lf 3178881) (lf 8707755005684329529380) (lf 33537050976269)) (node (lf 9002857885867424759956) (lf 9150611967044938924060) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16846151899) (lf 129754385448974) (lf 16846151899) (lf 16846151899)) (node (lf 8389615675) (lf 990879885126008846) (lf 8389615675) (lf 8389615675))) (node (node (lf 88521357631641) (lf 963864887586111532) (lf 999920069864292400) (lf 88521357631641)) (node (lf 33539064438813) (lf 9150485872852442087464) (lf 33539064438813) (lf 33539064438813)) (node (lf 17248821471) (lf 135802974158896) (lf 17248821471) (lf 17248821471)) (node (lf 70927023841345) (lf 8117261028144852451348) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 11611119757) (lf 3195163) (lf 8781388854094412939290) (lf 11611119757)) (node (lf 101166412513444) (lf 7084261376612771282968) (lf 101166412513444) (lf 101166412513444)) (node (lf 1153027620231151776) (lf 9371846808334429126708) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 139104127639781) (lf 8117234002149041668108) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 5972959257) (lf 3277145) (lf 1062937480237809696) (lf 5972959257)) (node (lf 25841409253391) (lf 6862945485923151052828) (lf 25841409253391) (lf 25841409253391)) (node (lf 102762974726248130400632852) (lf 9372081032898448162936) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007219) (lf 8781541968785162420236) (lf 2007219) (lf 2007219))) (node (node (lf 103914654638221) (lf 774704907143184412) (lf 93464394334250) (lf 103914654638221)) (node (lf 1368215) (lf 9150341752166807830558) (lf 1368215) (lf 1368215)) (node (lf 139103322218709) (lf 1112477079225761818) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889361469) (lf 891806189405683726) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 15101075617) (lf 1135002772938129454) (lf 999902477678215228) (lf 15101075617)) (node (lf 106115557187757) (lf 8855464068462118993960) (lf 106115557187757) (lf 106115557187757)) (node (lf 7315693605) (lf 140749501890608) (lf 7315693605) (lf 7315693605)) (node (lf 116061638510497148122693696) (lf 7305649324896429572116) (lf 116061638510497148122693696) (lf 116061638510497148122693696))))) (node (node (node (node (lf 1335429) (lf 9482770506747171700928) (lf 846758099712180244) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 963880280748900424) (lf 8707854103567829532742) (lf 88255274378863047984037892)) (node (lf 9298023808194401697964) (lf 8855301941074556616748) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1108016365720617126) (lf 135804450734168) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7748434236364146507923) (lf 3195179) (lf 8191201130125690634266) (lf 7748434236364146507923)) (node (lf 8633913990596238000266) (lf 8855211858086892765208) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 963883583378350214) (lf 9298276011418640646208) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 140203907735787) (lf 7305631306099873546252) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 102815008792731) (lf 3342701) (lf 8781641058972081029152) (lf 102815008792731)) (node (lf 11215908654132681343016) (lf 9297969746852769595420) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 48934106603593) (lf 999897532962947084) (lf 48934106603593) (lf 48934106603593)) (node (lf 16980582645) (lf 765693303332175886) (lf 16980582645) (lf 16980582645))) (node (node (lf 86441664369572064459407374) (lf 864777999202385950) (lf 1153014971685863466) (lf 86441664369572064459407374)) (node (lf 16711622825) (lf 8412490009113151242280) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862863) (lf 87968916897824) (lf 140202833862863) (lf 140202833862863)) (node (lf 139104127525053) (lf 1071960072789655566) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 11074117765) (lf 3383707) (lf 1153002877057957908) (lf 11074117765)) (node (lf 8412526040113757855906) (lf 1135030260728823904) (lf 8707863122861712195676) (lf 8412526040113757855906)) (node (lf 12953575583) (lf 8855473077860397006892) (lf 12953575583) (lf 12953575583)) (node (lf 6778593321) (lf 1112519964609069148) (lf 6778593321) (lf 6778593321))) (node (node (lf 117110136348821) (lf 3408183) (lf 9445723842328297963546) (lf 117110136348821)) (node (lf 33538393350157) (lf 9298059816646293913624) (lf 33538393350157) (lf 33538393350157)) (node (lf 128657491869834) (lf 8855473093253559795784) (lf 128657491869834) (lf 128657491869834)) (node (lf 7584211053) (lf 765688905688498188) (lf 7584211053) (lf 7584211053))) (node (node (lf 15944730714125) (lf 3539321) (lf 999889283538354212) (lf 15944730714125)) (node (lf 93089501971846011145191444) (lf 8855337961075482624028) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53332287234073) (lf 12012879886) (lf 53332287234073) (lf 53332287234073)) (node (lf 2023655) (lf 84668301131790) (lf 2023655) (lf 2023655))) (node (node (lf 35736342749209) (lf 1008898684836642856) (lf 1153024867290284080) (lf 35736342749209)) (node (lf 9224227824150620029098) (lf 7379508369780556333096) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690051105) (lf 1153019921904435236) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304358756543) (lf 1153042459476590606) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1188989885655072772) (lf 3293455) (lf 720660608680460314) (lf 1188989885655072772)) (node (lf 11745419399) (lf 6641530511643681980440) (lf 11745419399) (lf 11745419399)) (node (lf 96718788228421268288241696) (lf 9371846805035894243374) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15772442795) (lf 999876089398542348) (lf 15772442795) (lf 15772442795))) (node (node (lf 10671546515) (lf 3522881) (lf 6936741471616401489952) (lf 10671546515)) (node (lf 130303739076749) (lf 9298239960631389061144) (lf 130303739076749) (lf 130303739076749)) (node (lf 1974473) (lf 9298240000213807661152) (lf 1974473) (lf 1974473)) (node (lf 1007733) (lf 1152998479011119116) (lf 1007733) (lf 1007733))) (node (node (lf 85837127663781805736230924) (lf 756688309610414104) (lf 1062939679261392932) (lf 85837127663781805736230924)) (node (lf 93696104730989123072213014) (lf 9298239962830412316700) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9224371956933029675162) (lf 140754065293326) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599003) (lf 1153009474127265806) (lf 16980599003) (lf 16980599003))) (node (node (lf 106113677910169) (lf 1080958477897957420) (lf 1062971565098647600) (lf 106113677910169)) (node (lf 35738221977629) (lf 8265096200508301541416) (lf 35738221977629) (lf 35738221977629)) (node (lf 15101304993) (lf 16576610352) (lf 15101304993) (lf 15101304993)) (node (lf 70927023743073) (lf 9445426601454356086804) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 148437156880390) (lf 3326235) (lf 765696604954247194) (lf 148437156880390)) (node (lf 25841543503907) (lf 6346436649659320827928) (lf 25841543503907) (lf 25841543503907)) (node (lf 14295834757) (lf 9298023806540972556346) (lf 14295834757) (lf 14295834757)) (node (lf 132507057823917) (lf 9445399575458545303564) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 101715631349909) (lf 3244381) (lf 8117414157129253093408) (lf 101715631349909)) (node (lf 131404458746027) (lf 8264898035527627112476) (lf 131404458746027) (lf 131404458746027)) (node (lf 16443482325) (lf 806234502648332300) (lf 16443482325) (lf 16443482325)) (node (lf 2023603) (lf 1062926485121859596) (lf 2023603) (lf 2023603))) (node (node (lf 121506572181645) (lf 864776899690758172) (lf 1153014971685535786) (lf 121506572181645)) (node (lf 4362543157) (lf 8264916051025648255006) (lf 4362543157) (lf 4362543157)) (node (lf 1135030266232520916) (lf 891811142845382682) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 114852675792889672121417788) (lf 1062942977795899406) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 2886000675) (lf 1080962875944468532) (lf 8191345264005464424508) (lf 2886000675)) (node (lf 103916399665309) (lf 9150666016837537234984) (lf 103916399665309) (lf 103916399665309)) (node (lf 16443613413) (lf 103362079686716) (lf 16443613413) (lf 16443613413)) (node (lf 141304359002337) (lf 8781388850795878055956) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1204363) (lf 9482761497348356702400) (lf 8781496937186935144468) (lf 1204363)) (node (lf 125905424130211) (lf 1117002668079775816) (lf 8781650087062056714310) (lf 125905424130211)) (node (lf 9298023808193998979228) (lf 7896107278036934131756) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6913040425) (lf 129749620555827) (lf 6913040425) (lf 6913040425))) (node (node (lf 46732801155093) (lf 3326251) (lf 8117459189826991996954) (lf 46732801155093)) (node (lf 33538393350187) (lf 7379481339386699038744) (lf 33538393350187) (lf 33538393350187)) (node (lf 1646665) (lf 9371900862525073948744) (lf 1646665) (lf 1646665)) (node (lf 140203907735727) (lf 8707583855704349605900) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 120409073901723) (lf 3285391) (lf 8781713116566119088160) (lf 120409073901723)) (node (lf 11216124835161333661736) (lf 8855274910680699322396) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 66526963769431) (lf 1062926485860220940) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980549861) (lf 81369766199310) (lf 16980549861) (lf 16980549861))) (node (node (lf 122606352326807) (lf 1008893187278503966) (lf 9445723851124390985770) (lf 122606352326807)) (node (lf 33539064422427) (lf 9297933724652820332584) (lf 33539064422427) (lf 33539064422427)) (node (lf 122610245099679) (lf 1112518861070893088) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445872513899808129212) (lf 999907975236206606) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1351813) (lf 3260681) (lf 9445723839029763080212) (lf 1351813)) (node (lf 8412526040113757855876) (lf 1117018061242564708) (lf 9445795936206219739228) (lf 8412526040113757855876)) (node (lf 17114325179) (lf 9298276000423524368428) (lf 17114325179) (lf 17114325179)) (node (lf 8120770601) (lf 1112519965682810988) (lf 8120770601) (lf 8120770601))) (node (node (lf 7822230220957885309074) (lf 3359035) (lf 9445795899922336022554) (lf 7822230220957885309074)) (node (lf 59927477723173) (lf 8855392002071987912728) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695943) (lf 9150666034429723279432) (lf 1695943) (lf 1695943)) (node (lf 70926084202545) (lf 8117333081340843999244) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 51129237069837) (lf 3416479) (lf 846766895805202468) (lf 51129237069837)) (node (lf 103916265447589) (lf 8855392004271011168284) (lf 103916265447589) (lf 103916265447589)) (node (lf 103972048106303450790821912) (lf 108863664209934) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 113643749955258445950812216) (lf 1071941381091704846) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 53328528777241) (lf 1116985075893731368) (lf 1062958370958917680) (lf 53328528777241)) (node (lf 1548349) (lf 8265006128515753967656) (lf 1548349) (lf 1548349)) (node (lf 70925010313305) (lf 93466475036714) (lf 70925010313305) (lf 70925010313305)) (node (lf 9445881521099734106302) (lf 1071986461069115406) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1188989886728962052) (lf 3227925) (lf 9445453626350655242266) (lf 1188989886728962052)) (node (lf 335911) (lf 7895909108658213191704) (lf 335911) (lf 335911)) (node (lf 106115691421857) (lf 9150620984139798331438) (lf 106115691421857) (lf 106115691421857)) (node (lf 68727060930661) (lf 5682263784414951669772) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14429642887) (lf 3260743) (lf 8191120068630932701216) (lf 14429642887)) (node (lf 1062944631225090188) (lf 6641539521041959993372) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698586323) (lf 9372081019704308629600) (lf 14698586323) (lf 14698586323)) (node (lf 1007699) (lf 8191201122429109239820) (lf 1007699) (lf 1007699))) (node (node (lf 86322065875085) (lf 864774700667502616) (lf 8707854084876131860516) (lf 86322065875085)) (node (lf 1515671) (lf 6346436652957855711262) (lf 1515671) (lf 1515671)) (node (lf 68725987057693) (lf 1112497969544347668) (lf 68725987057693) (lf 68725987057693)) (node (lf 17114816699) (lf 891802890870751246) (lf 17114816699) (lf 17114816699))) (node (node (lf 10805813401) (lf 810743599766863918) (lf 1153051255569743920) (lf 10805813401)) (node (lf 68723839311901) (lf 9150548923247225389096) (lf 68723839311901) (lf 68723839311901)) (node (lf 15504023779) (lf 135804450734128) (lf 15504023779) (lf 15504023779)) (node (lf 70926889590881) (lf 6936696429023057936404) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1310860) (lf 3178785) (lf 9445498662346929029146) (lf 1310860)) (node (lf 1342097980676988962) (lf 7895963151853741735960) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 14228717700) (lf 8265042170506912530496) (lf 14228717700) (lf 14228717700)) (node (lf 1080994218402152620) (lf 6936669403027247153164) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 101165338640532) (lf 3277151) (lf 891800693055733792) (lf 101165338640532)) (node (lf 130854635823274) (lf 9150341751067296202780) (lf 130854635823274) (lf 130854635823274)) (node (lf 1098999269653364884) (lf 98415686320140) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1859795) (lf 8707854071681992327180) (lf 1859795) (lf 1859795))) (node (node (lf 8117288054694580748428) (lf 1008892087766876188) (lf 8191201138921783656490) (lf 8117288054694580748428)) (node (lf 4362543129) (lf 8265006123018195828766) (lf 4362543129) (lf 4362543129)) (node (lf 1135030266232471708) (lf 135800021516314) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139105067180253) (lf 108856349163534) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 15235063971) (lf 1008908580441292858) (lf 8707863105269526151228) (lf 15235063971)) (node (lf 139100906021021) (lf 8264925065921484406828) (lf 139100906021021) (lf 139100906021021)) (node (lf 1099008066820260004) (lf 999902483382517820) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141304358969537) (lf 8117333085738890510356) (lf 141304358969537) (lf 141304358969537)))))) (node (node (node (node (node (lf 155655) (lf 141304224751809) (lf 81369766428692) (lf 155655)) (node (lf 55528894275619) (lf 900825487919087680) (lf 9445804925813288452156) (lf 55528894275619)) (node (lf 139101174472877) (lf 6862999537914772619308) (lf 139101174472877) (lf 139101174472877)) (node (lf 131407143526599) (lf 1153057306910392380) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5570256915) (lf 3178789) (lf 999883785980215322) (lf 5570256915)) (node (lf 129204361732267) (lf 6641602569237720039448) (lf 129204361732267) (lf 129204361732267)) (node (lf 1468220762355195910) (lf 8855446067257749012544) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 62129856897071) (lf 8707556834106585333772) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 32437673631771) (lf 3457383) (lf 990879885126467616) (lf 32437673631771)) (node (lf 35737416622121) (lf 6862972507520915324956) (lf 35737416622121) (lf 35737416622121)) (node (lf 122609976631447) (lf 1112497969007476748) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389599349) (lf 9445732841830971326476) (lf 8389599349) (lf 8389599349))) (node (node (lf 18144022454287) (lf 1134992877333479452) (lf 8117459198623085019178) (lf 18144022454287)) (node (lf 12416622761) (lf 6420241649148895789096) (lf 12416622761) (lf 12416622761)) (node (lf 69825364418591) (lf 806237802525442080) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224719037) (lf 130849266073614) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 106501) (lf 3227907) (lf 8707754996888236507156) (lf 106501)) (node (lf 95119098552453) (lf 1117009265149542484) (lf 1071977664975962200) (lf 95119098552453)) (node (lf 8523358271) (lf 8265096202707324796972) (lf 8523358271) (lf 8523358271)) (node (lf 8121016361) (lf 130849870561368) (lf 8121016361) (lf 8121016361))) (node (node (lf 83418980840616371656237060) (lf 3260721) (lf 999883785980543002) (lf 83418980840616371656237060)) (node (lf 59926403964965) (lf 8855301930079440338968) (lf 59926403964965) (lf 59926403964965)) (node (lf 1646791) (lf 9150593976835685220424) (lf 1646791) (lf 1646791)) (node (lf 9372026984762366017742) (lf 7305649320498383061004) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 8043618171440365453450) (lf 3391859) (lf 8117333094534983532580) (lf 8043618171440365453450)) (node (lf 1482931) (lf 7822284264148849655836) (lf 1482931) (lf 1482931)) (node (lf 53332287332425) (lf 135800021008398) (lf 53332287332425) (lf 53332287332425)) (node (lf 16443416757) (lf 1153002877057400846) (lf 16443416757) (lf 16443416757))) (node (node (lf 999903581619609754) (lf 1144001176099864606) (lf 9445804915917683802154) (lf 999903581619609754)) (node (lf 94905178124558541550665754) (lf 8264925063722461151272) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9371954918371161194654) (lf 98417296932900) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 115457138711704186634747966) (lf 122052099637262) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 2617368583) (lf 3244301) (lf 9445795896623801139220) (lf 2617368583)) (node (lf 88859811084653856798556166) (lf 1144046256076603504) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738356260913) (lf 8855301942174068244526) (lf 35738356260913) (lf 35738356260913)) (node (lf 16040960235) (lf 738667307118739468) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080579607) (lf 3277117) (lf 7305649331493499338784) (lf 2080579607)) (node (lf 95119232770189) (lf 8412724187497681911832) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 8265105231896812109908) (lf 16040845519) (lf 16040845519)) (node (lf 13577380161132323242032) (lf 846753699786522636) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 33537319477261) (lf 3408255) (lf 9445579732637779984420) (lf 33537319477261)) (node (lf 134702859460757) (lf 9298167905236374257692) (lf 134702859460757) (lf 134702859460757)) (node (lf 16846135515) (lf 135804450734094) (lf 16846135515) (lf 16846135515)) (node (lf 140754200477880) (lf 846764694902669326) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10625756967207516225564) (lf 864785695783780396) (lf 129749620555824) (lf 10625756967207516225564)) (node (lf 33539064504365) (lf 8412616109902717845544) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101321437) (lf 103366105989168) (lf 15101321437) (lf 15101321437)) (node (lf 70927023841401) (lf 693635709696950292) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1206988891270258692) (lf 3424537) (lf 738675007189975066) (lf 1206988891270258692)) (node (lf 101166412513444) (lf 6346391613663047041048) (lf 101166412513444) (lf 101166412513444)) (node (lf 869299194305118368) (lf 8265006135112823734324) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 132507057873125) (lf 6936642381429482881036) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 2214797333) (lf 3178841) (lf 87966836195360) (lf 2214797333)) (node (lf 61026184060971) (lf 8855148809891132719132) (lf 61026184060971) (lf 61026184060971)) (node (lf 981902380739747986) (lf 9298276037806919712880) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2056437) (lf 8117459182130410602508) (lf 2056437) (lf 2056437))) (node (node (lf 121508719730843) (lf 1134990678310223896) (lf 9445804912619148918820) (lf 121508719730843)) (node (lf 1564839) (lf 7379454321087469649950) (lf 1564839) (lf 1564839)) (node (lf 139103053766869) (lf 1112518860265586708) (lf 139103053766869) (lf 139103053766869)) (node (lf 70926889558109) (lf 1071946878649925646) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 123708011454621) (lf 1026916381881040942) (lf 8781541995173441486908) (lf 123708011454621)) (node (lf 95509714816837451367415836) (lf 9298167911833444024360) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15772442787) (lf 130853897093168) (lf 15772442787) (lf 15772442787)) (node (lf 70926621089857) (lf 8707583860102396117012) (lf 70926621089857) (lf 70926621089857))))) (node (node (node (node (lf 1106053) (lf 141303956250817) (lf 1071938082557001748) (lf 1106053)) (node (lf 55528894341157) (lf 1116998270033264704) (lf 1071965570348023878) (lf 55528894341157)) (node (lf 139100905971869) (lf 8855274919476792344620) (lf 139100905971869) (lf 139100905971869)) (node (lf 1108016365720846534) (lf 1071965574978715718) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 10403111059) (lf 3309861) (lf 7305757414586021543962) (lf 10403111059)) (node (lf 6862972516324592599178) (lf 7822194189957278826520) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 127008023060679) (lf 9150666030031676768320) (lf 127008023060679) (lf 127008023060679)) (node (lf 1648379043718676526) (lf 6272613637970259607564) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 1270046982769180699) (lf 3195245) (lf 1153009474127724576) (lf 1270046982769180699)) (node (lf 62125695672361) (lf 6862999529118679597084) (lf 62125695672361) (lf 62125695672361)) (node (lf 1108007568553853078) (lf 135799081992204) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389566549) (lf 693635708220506126) (lf 8389566549) (lf 8389566549))) (node (node (lf 34636696870927) (lf 783713205909569566) (lf 999892582073565226) (lf 34636696870927)) (node (lf 12953526425) (lf 7379472340983537303592) (lf 12953526425) (lf 12953526425)) (node (lf 123710025195735) (lf 846775146974248992) (lf 123710025195735) (lf 123710025195735)) (node (lf 139104664527069) (lf 990895278289027086) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 999880487445659668) (lf 2483134469)) (node (lf 125905692565637) (lf 1026943869671735392) (lf 1071986461069115480) (lf 125905692565637)) (node (lf 8523341871) (lf 8855446056262632734764) (lf 8523341871) (lf 8523341871)) (node (lf 7584129065) (lf 140754065293400) (lf 7584129065) (lf 7584129065))) (node (node (lf 117108525703317) (lf 3424565) (lf 8191345245313766752282) (lf 117108525703317)) (node (lf 33538393350181) (lf 8412616101106624823320) (lf 33538393350181) (lf 33538393350181)) (node (lf 1925339) (lf 8855464086054305038408) (lf 1925339) (lf 1925339)) (node (lf 9372026984762097385646) (lf 8707601870102859120652) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 18143888236557) (lf 3424633) (lf 891802890870849572) (lf 18143888236557)) (node (lf 1482805) (lf 9298023790048298139676) (lf 1482805) (lf 1482805)) (node (lf 48933972287513) (lf 135800692178958) (lf 48933972287513) (lf 48933972287513)) (node (lf 974935) (lf 84665616777230) (lf 974935) (lf 974935))) (node (node (lf 18144022470681) (lf 864783496760524840) (lf 999902477677985840) (lf 18144022470681)) (node (lf 138001394393243) (lf 9150368779262130241576) (lf 138001394393243) (lf 138001394393243)) (node (lf 1843297) (lf 135800692604964) (lf 1843297) (lf 1843297)) (node (lf 141304358985951) (lf 999920069864292366) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 108862792450183) (lf 3211535) (lf 720660605996105754) (lf 108862792450183)) (node (lf 15503532199) (lf 5829873772398985314328) (lf 15503532199) (lf 15503532199)) (node (lf 70922862469153) (lf 8486403089496225153070) (lf 70922862469153) (lf 70922862469153)) (node (lf 16040943843) (lf 891789696731037708) (lf 16040943843) (lf 16040943843))) (node (node (lf 10671562903) (lf 3408193) (lf 8707601881097975398432) (lf 10671562903)) (node (lf 130303739125901) (lf 8855464059666025971736) (lf 130303739125901) (lf 130303739125901)) (node (lf 1974479) (lf 9150666042126304673878) (lf 1974479) (lf 1974479)) (node (lf 17248952557) (lf 999876089398820876) (lf 17248952557) (lf 17248952557))) (node (node (lf 51129237020685) (lf 3277185) (lf 8781541981979301953572) (lf 51129237020685)) (node (lf 9002839869819446395028) (lf 8855473069064303984668) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967070875) (lf 130853897093134) (lf 14967070875) (lf 14967070875)) (node (lf 8523833403) (lf 999887084514967566) (lf 8523833403) (lf 8523833403))) (node (node (lf 10805829789) (lf 1008900883859898412) (lf 1062970465587003440) (lf 10805829789)) (node (lf 68723570860077) (lf 9298059825442386935848) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101321377) (lf 5905997872) (lf 15101321377) (lf 15101321377)) (node (lf 70927023808625) (lf 8191048004439824875540) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 774704907278172292) (lf 3244315) (lf 765696602269892634) (lf 774704907278172292)) (node (lf 12349415590) (lf 8264852997332330070040) (lf 12349415590) (lf 12349415590)) (node (lf 1153027620231119008) (lf 8855401024664405458996) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 130307900350637) (lf 8191020978444014092300) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 5973155865) (lf 3342681) (lf 1071944679626768416) (lf 5973155865)) (node (lf 34637770743823) (lf 7084306414808068325404) (lf 34637770743823) (lf 34637770743823)) (node (lf 14832804051) (lf 98415686041612) (lf 14832804051) (lf 14832804051)) (node (lf 2056439) (lf 9445624755439914237964) (lf 2056439) (lf 2056439))) (node (node (lf 121506840682637) (lf 783712106397941788) (lf 990885382684278826) (lf 121506840682637)) (node (lf 2023591) (lf 6420241643651337650206) (lf 2023591) (lf 2023591)) (node (lf 123709890928797) (lf 98416625844250) (lf 123709890928797) (lf 123709890928797)) (node (lf 68726792364093) (lf 93464394285070) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8265006124671624773784) (lf 1144009972192886830) (lf 1062952873400926268) (lf 8265006124671624773784)) (node (lf 106115557187741) (lf 9150611973642008690728) (lf 106115557187741) (lf 106115557187741)) (node (lf 15906676963) (lf 140746079264816) (lf 15906676963) (lf 15906676963)) (node (lf 116061638501487749844697152) (lf 738671708655091732) (lf 116061638501487749844697152) (lf 116061638501487749844697152))))) (node (node (node (node (lf 1138823) (lf 9482770506747171569856) (lf 8117414150532183326740) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 1008916277022687304) (lf 8781641079862801956934) (lf 88255274414894044026257412)) (node (lf 9298023808194401697948) (lf 9150449846254446313516) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7584145509) (lf 122057803939928) (lf 7584145509) (lf 7584145509))) (node (node (lf 1220629) (lf 3244331) (lf 8707709964190497603610) (lf 1220629)) (node (lf 8633913991695749628042) (lf 9150359763266782461976) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1035941177416278150) (lf 9372062987713613070400) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 132507192090799) (lf 720652912099065868) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 120407194837147) (lf 3162479) (lf 9445723845626832846880) (lf 120407194837147)) (node (lf 11216124826914795126824) (lf 7084387479601361141788) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 66526426882133) (lf 1112511163147206668) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712114405) (lf 81367081844750) (lf 16712114405) (lf 16712114405))) (node (node (lf 88521357615255) (lf 900806796221415454) (lf 8191345254109859774506) (lf 88521357615255)) (node (lf 16711622809) (lf 8486276985408123666472) (lf 16711622809) (lf 16711622809)) (node (lf 123710025097375) (lf 135800424169504) (lf 123710025097375) (lf 123710025097375)) (node (lf 9445872513900345131228) (lf 1153024867290284046) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1155205) (lf 3178761) (lf 8191345242015231868948) (lf 1155205)) (node (lf 8412490009117514285188) (lf 1144037459983581280) (lf 8781650099156684619868) (lf 8412490009117514285188)) (node (lf 17114341567) (lf 9371981911925203976236) (lf 17114341567) (lf 17114341567)) (node (lf 8121098313) (lf 1062971569863491678) (lf 8121098313) (lf 8121098313))) (node (node (lf 117110136283269) (lf 3424567) (lf 8707863086577828479002) (lf 117110136283269)) (node (lf 59927477755949) (lf 9371846792941266337816) (lf 59927477755949) (lf 59927477755949)) (node (lf 893021) (lf 9150620998433449492552) (lf 893021) (lf 893021)) (node (lf 62129856946225) (lf 6936741460621285212172) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 33537051025429) (lf 3187075) (lf 1062939679261065252) (lf 33537051025429)) (node (lf 93091568025198314593337380) (lf 9150485866255372320796) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526963769369) (lf 16576282638) (lf 66526963769369) (lf 66526963769369)) (node (lf 2023639) (lf 990876586591076366) (lf 2023639) (lf 2023639))) (node (node (lf 53328528793625) (lf 1026913083346157608) (lf 108857557303344) (lf 53328528793625)) (node (lf 9224227824150620029082) (lf 7084387486198430908456) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 70925010329689) (lf 98417699586090) (lf 70925010329689) (lf 70925010329689)) (node (lf 140204578824415) (lf 1062971565098647566) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1188989886728814596) (lf 3326223) (lf 8117288053041151606810) (lf 1188989886728814596)) (node (lf 15503581351) (lf 7084252369413516525592) (lf 15503581351) (lf 15503581351)) (node (lf 96718788228421268288176160) (lf 8486529190285791756334) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16846250155) (lf 1062926485121253388) (lf 16846250155) (lf 16846250155))) (node (node (lf 14429642899) (lf 3547567) (lf 7305676353091263610912) (lf 14429642899)) (node (lf 130304812884109) (lf 9372026936926361485336) (lf 130304812884109) (lf 130304812884109)) (node (lf 1974497) (lf 9372026976508780085344) (lf 1974497) (lf 1974497)) (node (lf 958547) (lf 7305757406889440149516) (lf 958547) (lf 958547))) (node (node (lf 88521223397525) (lf 774702708119928856) (lf 1071946878650351652) (lf 88521223397525)) (node (lf 1515699) (lf 9298275991627431346204) (lf 1515699) (lf 1515699)) (node (lf 1810525) (lf 98416223191060) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 765702099425329166) (lf 16980598971) (lf 16980598971))) (node (node (lf 123705863954585) (lf 1116987274916986924) (lf 1071978764487606320) (lf 123705863954585)) (node (lf 68723839311925) (lf 9150539916047970631720) (lf 68723839311925) (lf 68723839311925)) (node (lf 141302345474209) (lf 120952453488688) (lf 141302345474209) (lf 141302345474209)) (node (lf 70927023743041) (lf 6051252713483388846100) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 148437157003279) (lf 3391773) (lf 8191120065332397817882) (lf 148437157003279)) (node (lf 32438747504683) (lf 6420223625954293252120) (lf 32438747504683) (lf 32438747504683)) (node (lf 15369576581) (lf 9298059835337991585850) (lf 15369576581) (lf 15369576581)) (node (lf 139104396091565) (lf 5903651734897633214476) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 828750302635278484) (lf 3162463) (lf 8191201133424225517600) (lf 828750302635278484)) (node (lf 104465350082726) (lf 8412471988117571960860) (lf 104465350082726) (lf 104465350082726)) (node (lf 14832803989) (lf 806237801183264780) (lf 14832803989) (lf 14832803989)) (node (lf 2056419) (lf 1071933684510818316) (lf 2056419) (lf 2056419))) (node (node (lf 121508719730837) (lf 900805696709787676) (lf 7305757423382114566186) (lf 121508719730837)) (node (lf 3825639449) (lf 9371720695450234617886) (lf 3825639449) (lf 3825639449)) (node (lf 1008927827197329564) (lf 1112497969947000858) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 114852675792886373586534460) (lf 1071950177184858126) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6644129827) (lf 1135006071473012788) (lf 8707854098070271393852) (lf 6644129827)) (node (lf 139100906021045) (lf 9372026945722454507560) (lf 139100906021045) (lf 139100906021045)) (node (lf 134706081079461) (lf 135802303217724) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304359002305) (lf 765693303735009300) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1335435) (lf 3162371) (lf 9445579723841686962196) (lf 1335435)) (node (lf 99517413499043) (lf 1135017066589290568) (lf 8781713137456840015942) (lf 99517413499043)) (node (lf 1564735) (lf 8486403088396713525292) (lf 1564735) (lf 1564735)) (node (lf 8121098343) (lf 129754385449048) (lf 8121098343) (lf 8121098343))) (node (node (lf 83417800140907063963435012) (lf 3375405) (lf 8191246166121964421146) (lf 83417800140907063963435012)) (node (lf 26941055131661) (lf 8264925054926368129048) (lf 26941055131661) (lf 26941055131661)) (node (lf 5973286983) (lf 8265105225299742343240) (lf 5973286983) (lf 5973286983)) (node (lf 140203773485287) (lf 8781370831999322030092) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 120409073868947) (lf 3309935) (lf 9445795903220870905888) (lf 120409073868947)) (node (lf 434227) (lf 9150422815860589019164) (lf 434227) (lf 434227)) (node (lf 53332287348761) (lf 1071955127001006092) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980549845) (lf 990873288056143886) (lf 16980549845) (lf 16980549845))) (node (node (lf 122608365609119) (lf 1026907585788018718) (lf 8707863095373921501226) (lf 122608365609119)) (node (lf 34638576050203) (lf 6641611585233067819048) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202699612319) (lf 1071955128343183392) (lf 140202699612319) (lf 140202699612319)) (node (lf 9335178535360133824700) (lf 1062958370958917646) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1105927) (lf 3293449) (lf 8707863083279293595668) (lf 1105927)) (node (lf 1368103) (lf 1135032459752079460) (lf 9445804943405474496604) (lf 1368103)) (node (lf 12819226783) (lf 9372062976718496792620) (lf 12819226783) (lf 12819226783)) (node (lf 13282160192310947151912) (lf 1153051258992459884) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 7822230218758660702340) (lf 3391803) (lf 9445804907121590779930) (lf 7822230218758660702340)) (node (lf 59926403915789) (lf 9150539907251877609496) (lf 59926403915789) (lf 59926403915789)) (node (lf 1827023) (lf 9372026963314640552008) (lf 1827023) (lf 1827023)) (node (lf 8657969261) (lf 8191120057635816423436) (lf 8657969261) (lf 8657969261))) (node (node (lf 51131384569883) (lf 3441021) (lf 8117414159328276348964) (lf 51131384569883)) (node (lf 103916265447573) (lf 8265105201110486532124) (lf 103916265447573) (lf 103916265447573)) (node (lf 103972048137830297584074776) (lf 135802974158862) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 140754200477940) (lf 1153006175592333326) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 53330676293661) (lf 1134999474403246120) (lf 1071965570347876400) (lf 53330676293661)) (node (lf 35738222026805) (lf 8855301938875533361192) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332555800609) (lf 1062947929759514666) (lf 53332555800609) (lf 53332555800609)) (node (lf 9445881521099733975230) (lf 1153051255569743886) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1155211) (lf 3277077) (lf 6272631660065350516762) (lf 1155211)) (node (lf 3288670245) (lf 8264843990133075312664) (lf 3288670245) (lf 3288670245)) (node (lf 141300197744801) (lf 9150666020136072118318) (lf 141300197744801) (lf 141300197744801)) (node (lf 62129722662957) (lf 5903624713299868942348) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 7895918115861830975622) (lf 3293511) (lf 8707628902695739670560) (lf 7895918115861830975622)) (node (lf 1062952877763674252) (lf 6862900449926877265948) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14295916691) (lf 8855473108646722584676) (lf 14295916691) (lf 14295916691)) (node (lf 811091) (lf 8707709956493916209164) (lf 811091) (lf 811091))) (node (node (lf 103914386186389) (lf 954846693215076376) (lf 8781641061171104284708) (lf 103914386186389)) (node (lf 2023609) (lf 6420223629252828135454) (lf 2023609) (lf 2023609)) (node (lf 68725718556701) (lf 98416223518740) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846250171) (lf 90165859352590) (lf 16846250171) (lf 16846250171))) (node (node (lf 106113677893785) (lf 837765197531136046) (lf 1153052355081388080) (lf 106113677893785)) (node (lf 33538661785629) (lf 9298122875837170237480) (lf 33538661785629) (lf 33538661785629)) (node (lf 15772459235) (lf 122057803939888) (lf 15772459235) (lf 15772459235)) (node (lf 70926889590849) (lf 7305631310497920057364) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1204243) (lf 3211553) (lf 846761396367917082) (lf 1204243)) (node (lf 1342104577880981547) (lf 8264898033328603856920) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 15302459524) (lf 9150485886046581620800) (lf 15302459524) (lf 15302459524)) (node (lf 1135039063399415980) (lf 7305604284502109274124) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 101165808427158) (lf 3318163) (lf 8117459193125526880288) (lf 101165808427158)) (node (lf 130854635823270) (lf 9371702679952213475356) (lf 130854635823270) (lf 130854635823270)) (node (lf 1761367) (lf 76973800292364) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 8781641047976964751372) (lf 1859763) (lf 1859763))) (node (node (lf 8117414157133615939732) (lf 1026906486276390940) (lf 8707709972986590625834) (lf 8117414157133615939732)) (node (lf 8120705081) (lf 8855337962174994251806) (lf 8120705081) (lf 8120705081)) (node (lf 1826911) (lf 1112511164086730778) (lf 1826911) (lf 1826911)) (node (lf 139105067180221) (lf 5905973262) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 11476983971) (lf 1026922978950807610) (lf 8781650081564498575420) (lf 11476983971)) (node (lf 106115557138605) (lf 8486285994806401679404) (lf 106115557138605) (lf 106115557138605)) (node (lf 1892455) (lf 1112511166368432188) (lf 1892455) (lf 1892455)) (node (lf 141304358904033) (lf 8707628896098669903892) (lf 141304358904033) (lf 141304358904033)))))))
set_option maxRecDepth 524288 in
private def p40113 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6aa106c20d041608244f9420d93a208344e152d5864e0d2a1a7c327069d4b4e031805f003e004411c8237081a0b7a4dfc9bf135e1f8c4da52d192c2259c3f1895ca58b018c02f92c5259f4b348b982bf1d694b3615282a71da14b2e5248a4b0f9a283a964c2c122d14b1e3a683a586420e92962c06300be4b0e89b8ea3055a448a960c7e314914afe3a887bc85fb004423f42fb85f60d9c17e4bb78c9a2a5e03181fb05212a3e54b8529151d197e5488ac90cbe2b1a42fc91d10bd1e862a4812286930c9c1a4479d8f421b9c3ce4bb395de2ecc1e48bb6a57b0ca43ab83b8a5771cdc06984db0a154ae6398871725294ade37b85fca56b0ca41d952ad8e624ab2959c71f0f3d26ce4da89bd0a5226ca958c42308b24abe1aa927711994986398926088e31cd412985e50c21040637386f909f903e6080835d01f111b6238835908d94ab61ca87190e89335e6468cd70fce336a955c36d04d9339e6478ce70f9a33a2954c16b09ee15da953c39304dd242e07f819f06e520b6416890aa54b0e443a352a397ca1cc453f926f17c94a8601b847ea53f1cc41ca8746a53b292c51987d9141d4a5e94b83690f814a6e06980fea5331ec42e686ad095e168a94bc7330a161be43dd4271849e1852135c26b06b609c294ac3950e894a3e06780cd0b4a491e2588022957f491c55f8ac50a262b2a941c7190e7d49be1cb8746a4c30e5c3a24bd797a62f745f2851317ad2f4e5e98bd90a2e2f525e9c51d0a522f4a923cab91582145c55d4ab98a3a14a455c49b98c4a18f44dc521184ae17743084a1b8e2e1cfa46cc9b10c4e286a414c8451272228a412c4a32505208649b8892843b472c41081fb22b200ac10e849d04be23644448825107249bc9419210904320a4918926103e2465492382e304fa224c41088a1239620a491892610d82099418b526f894e0872923d24723964654414923124c2087426a8fad0d820b946004895904a225413e5247905248c48e586c124de007c010801b248e46541329295251e2eb294ac4d504394a4e0c39291809201ca937c1f1232a20a4918926122b249bc410889304fa472c947c2e51f5949be44388d9905248c493081f1005617b413182149053087400a8e2b1c5e129c41492330d961304323925f11b249bc94786e90dee17840fe85e5090219f433d91590d4e1aac2b3826308821efc914879b0a9e0b5c20890ad1df209ac09e8af915ee185c57d528f8c8e49bc00a82030c2617e435384810cf61d6c38f928d89ba1c0a937c25304a21aaa46cc64703fe080430986a70d561d6c22082830f7e19f433f854b0e3a1c0a414c21d094e4844021849d0c02122446d882910a2236441088371f5a4a348ca926f24e14a3610e84a72422010c24e81fb22b24a2e015826300ad4a26416889aa4bf007c26086470969223e47f888e986b1b2c323867c843b30d48ac821d24be48c2939c939112908769448c3522b24984939821d0442472c360826517314a2661a915903fa007c00a8e2b1c5e4a2491884b7245211f493985fb09de1c0c2a384cf096a19443685289986a497c8ac5267808201d292fc5f924e530d60f8801f002a38ac7178c3523964a2c365923304c2499c77c802f24be12e4914847d24e617bc2fa84ef0bd6199c38182150a8e221c25a8821097a21349445267a39630d4945927324ce0984365923303e217ac7d6802b00820bac10a926b00e94a2e1028015246212dc914847f08fa13d42f085fca51348447d692878092316e1758074986b00547158e2f186a12ac26084bd2466484493985e108fa1c8c9438ef9097212ec914923109de1c0c307877d0c0219fc7d6923323960bac13086bb17e2316c124828305f54a1e61a84c124663eb425e921124e617ac0f89267239600ac12f82eb042a49c4935d26d110d498e03a8c37a4c6225261ad273040a00549458e2b0bc24a24101825104a60d9c935921109b2007c00a8e2f0bfa11f461a9287096930d62f08e2b1c5e192c33786470e061ef491984ef0c0248a425c8ef924ce30dc61a868917fd4a262f080211c5638bc946928f095e195c3268703251248c427384b709de48a2947d28d0bc2136400f80151c5638bc25a847d250f13742b187032452153425c92870bb54a3600a928aa4d7178400d80151c5638bc24a849704a6080c935928925171c8c23e52898bc2005438184db08f949ae00f8657096a151c914926b09724a1e03d8ef8a50b153c25a52838086015a940c2e704f949fe38a8742a4fb0e4c1344927927a249a93dc93711b149e64448939107149de4a288b2a4eb039c0e25273802a11fa938c04900e949be1788faca4b7110c3a8925aa4db24dc426526b803e006c25e84d9096a12542c785daa4cf0a6400f801500de01ec09591cb221e3eb40209267232a07ec8ac82af0056097c8f9817302c640d485680e70106061c029810d106e49a649b886aa4cf04ac14e82e523e605cc0b19035215a020c0c3810d00e2499643692639272213a930d1cb05660a848ac81fb2329222e494888aa4bf0ac48e54903920a240a92ec421064209dc1e083a4a4b71ccc2cc87f50f7d496621e875d076d495e1c9925581a603f2929c42503721162928c38f03d203fa927d24f19ca18bc5f9524f8c2e18745fa524d849e1842925c0d30a1549261ba83bf08a5491e10d82270045) (ReplayFast.packedGroup 6 0x273a4fbd36508c6145422e846103da12c40f1857903b207a40308011095a018c00e832911620eec1f585a926161bbc37380b927164e3451a898712ce27dc2d9809b20154e3628a93050aba1d0c519538b80c2017c7c08ecd210a47348048191026a25a29c4c39d027625ca9c3c135026e3b1a98cd31912a54dde9bb898e915b018c456538580ae4e0e494883aa7034c844c252a58e624a929bfc2fb131d4df636582faa6f741fc73d815321094de617b82570d4d4dde4c6827713254d0625884ad0b524d042d1490f9272243a9b1c06100c64d8a9bad16d055a471a93fc39724fd4d0e031916d1efe0bc48e4534180c210d406d81a2a60b25f43e5898894134c14504934112c14c16982934312b94c160e09304a6e710dc400846ea51f007c0088017095a034c94753718bf21a02988c06308664c421d3c321074d1d1e3988746a6df01849b4c35d06b2068a3ffc06126dd1fee9b387c500be018c45887ff0ff6264c4d089a30e9a0f141bf870708a6235446b89410ee218e4315865b0cc2262c4cf898d04520b729b3c421084e264c45889a6a6bb23349acc94512854d5e0d69364a5071cc49415353a5ea283a9a8c191021937ae1b4846e93371d0c51b499983c611b244dc7eb0fc6280433b8a048a2b12c4030805f095a018c76a908d22ea3e2428a935326ca266c0c891d90b5222c49ac9369133204ac0ee81e302e237ac8da82a9073a019c42588ff113609fa4ccc51526b212c4030908d00be3b542bc9351027626629a8c51509624d4c2568061211a3e244cd819123b24d642d485791162018c8ba805f1daa25cc1ce89989337017c76a934f26a214549b29353133605c44b453518a2a4d749a9806322ea01848468ded236a0e744c984390765266e28a8061211a017c76a813b26a226669b391b48a2b0184846805f1daa4d5c8e98515025e1754878451580c242347c4935723a64dc46f893730b8e134c0d291cb132e25a42b789990a5e145429689531336268c92583970dd61d0a9b9c1db03ca25a29b8c187032243c42e591d89bdf1e542bc4deb9f120184846818d035a37bc031917500be3b546f582ed26e20e748da8171269d4dc64ad89f906fa4ac29aed35326e2018c8ba8f89131e0bc48ef849d1f1212cc25684d5094e010435591c10bfe4d729b8d353133a00444cb847d08fe1c8c6f891cb0a6614d44d18953072e1d0a9b7c43508de0d740d1536d81b64dae26d850ca6cf1e549a6535380c645d4030908d00be3b546f88011003a4d4c9b3812b027604bc09a813d236a43c480891d30f2a1e4c0e980b923ba103419f91cb055a1d0c4e789d70a6e255a9b3d353030a3e246f78deb26ca06b40ec81cf03a625444ba837d26ce24e4427807300ee011c02292b0a6d3017c76a84b1005a4aa4808536780c645d4030908d00be3b54422886d26ce000c086536780ce0ab415484b923ba46d43ca91d2a6cb017c03e5363887e0bdc9b0c36d03454d7e024935d891201cc9adc8db125221429acd1d326af017c25c8ed4a6a30184846805f1daa12c40959350a6ab01cc003810ca6a7017c9a981cf00f94d4e02f8ed5096215e49a753518af204f48e9534f8972474a9a6c4bb23b94d2e79f82e520f94c060319300a693235446b8940a68f24c44575345813a0ce245ec94511794d0e0dc8952a68306d40e0899ca67f108421189dea67b092c17b933b86b209a299cc43f05ed4cc699889da9d37018402f8e9b1cee0644722533780c601841fb92bca66b1c3419c5333887e4c92998c9c70fa6275a997c24f0c2511464678450915b10cc992482f905e22b419c532d8fca26123a0c7310e814cae398927e9497290c52587d514654ca638e86730f2d4c9e21a846ea64b092c17b52fd88821aaa96cd2d91462290c3f48a0ca5b34b6497e87e514114bf63f387e914614be638e92f8a53b018c02f92fc946f28dc94e5307a60e1f943e88a46a6071c841a74a37a60628da991c1511d054c864be87dd130d4c7e3ef89eca61f1f6c4ea48b1887a4c3a419c83311610ce618f8338a63b1ccc3a887baa62b018402f9315263a39bc0978fcea63b01840c581891e1d238e49e88e2a63725d43f38982a633026c4c85317864e100c1c2872106994c560308f111fca06447e15313a6261f7c3ed8a0ca62729143f38a10a5c34b84078531188de0d6c17b459980c216640d2530f80c60184194875d077528de50987e9146d4c36468892f926224ba985d30b146e1f1c51a530b8fba1f4452653098e3a1e6a983ca310f9e28da982c1b713290d461938350a6071f443e98a08a6031a7417d49c380c6018419489c2a5ff1d443cc52fb864e0e141a652f3a5f64bca97ec67705bd4bee3f287d10fd2284c4e38a0d0ea219dc3cc52f98ce61e6297bc403081a271c3f489cea5eb4bcc51a87df14114bce3ee87e91421069e4e787dd13b106960d28369034d249622189249f933f2409e9016a5e320cc46a48679262219a4e1c4310765249603080db1385241e4928906a5df1cc438d92ed87161d02975c79902e215da974c5dd0c254b9e46792e5927a22b2971c75d0f7d20d641a88b306a949de078835524ee218a970c8671262234296fc1491f854b763a88702a5b71c941a752d9941e1fac51952d7a5ae1f843e48a12a5af28443eb8a4c90d304f40978fe2906320c443449c38b42)) (q (ReplayFast.packedGroup 6 0x16a29d9c6e90dee1e7a9d8c6cd275f1ec435653ad8e2a1e7a9d5c05f006a0b1c03753a98eae0ed29d3c653274b0b1c54b53a383f608ca9d0c38f08cd4e7e27b80baa73b0e34234539b806a4e5e0fd82c70465231e48e88c6a72b24744414893912624dc45048f3927223ca9c6c65309694e1e2a185a8a6f7150c3d8937aa6ff150c9bdc5c90b514c863298a96a6331c7c3cc531380c2022c3d052e38ca60a5a96bc7370e6616b2965c7370e66168a6edc3630dfe18426ebc02700ad21c648e887099f707ec1704a4d8f6216a2509c2c513ef07ec11b49a7865a0cac011499d84ca2f2a4cdc81d0d3a205a454c8ff1151264e00e801300dd264601d84f708f9244e32684b48b5723fc48945a78b5612a42d34945895612bc2d2494381ae142a46ac733087a4b8a3dfc7330f7d0ece1fd87570f310d2e19483f3069a0d2c1d98039043e22ce0458022915f0e54137484d864e02b41c4834c8ff701840318745865227da3a1c17102d213f2230c05f00220074095846126321d0c19f80b901ea01f23a1c461077a10a49ab806313361d0c3e288af0e8a26544d293671346115c46689451286213440687fb1342269c395874b0f4e1a14344937e909b10a44cd874526ae2694459812b0962017c2bc899d271a15740f78ecd1f02470c0708027008201cc4268937106e129402a4745915e1d0c4cd9319116611840958429096212b40838a4d0af21d142d48a128e8b1ccc458841714060d1c3a248af8e86266c45984290e7226444578995020e293446a89f893231d0c4cd88b3085226940838a4d140a23564588816915f1d0c3e28461077a4d5c1bf845b11aa235c4a088d1126222bc39c899b2632025c45984290e0e0ce44c988b1102e29344c889a706860fcc3a5898d0ee2196c9624a4da6ae017c5268f45271a06442e490ea949b17442eb8a13942604f47c081912399284e02f8e4b03223b3a4c9c7430f8a266c98c88b308c20ef4095842926ae017c0318419082e0d0c16e865b0eee1dc42ab813d0aba1d349c68e4b13fa264c0c885d11d9d1d0e4cd88b3085214543a1937b020e284445889f9140a1f7c5014a11a596293450887c714251d0e98c84610256004400e87310e860d1c38c80c09337118498c84290256017c9ab88b326424e349ca939719f6110c1b5834713361d1421481db102d266e2148461025633ec98c805f26ae22cc990938d272a4e5c221836b068e06144cd4a4d8fa61f7c5264cfb88c24c64214812b00be4d5c4599321271a4e549cb8347030a33ec28a874125e929269898a0f14921f845214cff89e61c0a67dc06308c24c64214812b00be4d5c4599321271a4e549cb834319f6106416e806103561b3c1b883470e8a176440e4cfb80c64e5403081ab06da0bdc02f935711664c849c6931901e60314230842902564e5c1a184b3095a22c41f98cfb0d5a19fc96289db13aa270434492d71bae3b4a67dc4290256118498c805f26ae22cc990938d272a4e5c03088b103560dc41a3818519f6266e28a8741270e266a67dc4290256118498c805f26ae22cc990938d272a4e5c031806107e606ac079836d05ee03141a187c51bae33fc67d8e4b1d6a4e6c36792c49baf4d5c031813d1f02376c8b78dd722660a949cdc9c712ae27041be939985da4ac29cbc0610022007420b80b9087603cc0d5539580be4d5c4599321271a4c64230812b08520184031819f272a1bb437383470776105a9cac05f26ae22cc990938d2632118409584290022018c00e81d303b602e41a193932582145440e88171162106436782dca7271cc43a2539180e64e3e02a9353909a24dc41b52f5a70e4b069a992f5258228ca9c6ce91027a43a2990c12b096215e42e384b1025615e403081db03494c66459812b08524d5c258805f26423a446808e4b1cca04e476685790af6172c2eb8ecf0a2a064498c9386a7170d741ac81aaa633018438c874306ba0d641c581ab072e4c629c3c1db26f726544d287df13454c86459812b26ae12c409e813520124bb47ed53058b9615e2459c12b00c2017c73d88b309724212459c06126ae413c25892ec88c304ac9ab84b100c2118482788b325db17542bc4461a6ae017c2308e910276438a4fbc43b0765118602f89f7025612c42bc85cb270e10a40ed84610276392c7678191132a0f744d24461896215e40f581db0bae14542e5857b0852004400e8f7b1b9246bc8018191017213e44ca89a50fbe4bb44d144298962017c9b281ed03c615e42308429116627de4fb813f027a3b1a4fbcecd027646b2459c06100be4dea214c46113864d940ec81e903c607b4031897d130e25444b48973018e0c8421489f70a2a117c23293050ffa26143948707070614dc39e892b128a22cc1aa823f05ee25bc121826f12d54c164b4897d0962018425680630b5226242c291af210e0e748b849f7930e1f149c09305072225c621b846888c34d940f684b103c615e40f48011003a118c230851513ee25f44c3932112a226143a087190e3602ec4bc89710ab2027480449f793ee4d94231851503da12c40f1857903b207a4030938b271a16f42ae89a5140a041c841538d80c2017c0088063003a3b34842916f026a402405c834307fe44cc15289c5020e26329c5c06100be0044031801d133a27f4083906f1cf642140a78fc701720d0c1ff9061054a) (q (ReplayFast.packedGroup 6 0x111418e54bf854a5102a5ec0610a9212d2a5dc8a9062d52e62808486a88307cca2040c381860842a5bd41d0e06192c25a54b586d24afaa59d44526a6014aa58c08d09cd52be2fc9410a95b12249ad927081870cbc05ec0c3002602f2a55c5ef0bea11cca0e857b295319b425a54a78aa21c0aa52c13528b9528e0c88072a94349b4a444861a5122182a4fc47f08fa12d42f785f509ba15343815475859251d2a4ec0090911526e3c4867aa9330e1c1a65497870e1c9c1a654958d661d9433d5493807a17e42405491903a206ca47c7510f85523621e875d0f85522e2ee8610a9130b9493854878fe21e6aa42c2f124cd520e26d850aa8eb00f42fc84810c9a07eca3b823b046e0e1ca3a548183f60a52a3fc439280151f62c5947b91fa2372a3cc11b0aa2154c14a82010e0551de2fa86810e3e1202a3ac0b5069951ce34094718e3e1e6aa37c543098624daa36d27b106d51ae01980c0a8d31ec42d154678ec20edaa32c37328c7035406c8022a8c349b4039545f90e2214c039545d81060432a2dc1f304f9516613c8074a8af07c497154558bda18faa29c4c72509514639185fca89f00c410c80a50bd651362748480a8970254011544981761c94116838925a9511e41b927b090d51160208c5aa88712bc353544185e209f2a1fc8bf119d123635885a70bfe13fc24641f983f2008a461c8c3129550f601d8480a52f055c94b543b8be617ec381543980160852a1bc7b1103150c601c9430a86b020c08853cd8c0212229dac48927631a3c9d4c91f11bd4dee0458122a5ff00ec27b8480a5e7010403952cd81e603d41b95299898a1252103c207103d4a5e04580baa49315142a385f30e0533ee32992e319f60a4a55cc2e504fd29360c89351000e01ca03cc00900f126e6020884324da01d24a7c4c725fd242e067890a927b1f14979493b8f8a1d0249cc4c7253124de03189129263131c9d84929898e293248ec4c72769236614d92cc90d304d443447a98e664a5a397c53715711cb64dc88d88c0b1cb430243a386420e8a281c72f0a051cf6394873c8e571cac3d447ab8e561eaa3d3c72b0f4d0cd618f8334866f0c7c19b433b863e0cea48bc421249123fe19493a891af018c9e648cb898e4dea461c8d71185208e4988822913b232c44e4875919621d242bc8cb10ad003649c800c911324e444448f7927a24ea45fc93d117d21de49e8876848f23fc12348c991fe2322476c91d129d23ae48e88ec904f24a441348db925223aa45cc92911b5207e49b881e916f24dc48b4891926e23da1aac8b906a9208e45b8354848f2244123400d90460032415c82b0019209e413800c903f207c00653b780c2069293fc73124fd4cbe39a932e9287138c4a152bf8e664afa974c73525d11e8603087a0a4df1cc49374a1b8e62286a94ac7312529484639a921084e31cd4138412580c20492090c0610241049e030812682530184094429580c60a52147c063051d1eee39987ba87770ca41dd43b986520ee23e1c7330f851ef639987bc876b0ca41da429380c60a4a14bc063052d0a46031829082470184091406f80be01ba39fc7310e7d1f0639987c0812b0cb404a434d864e0d32309c7350c25183e39a860ea49b1cd492646118e6a184230ac7350c29080e1958202a4971cdc92545098e6e1422288c7370a21142e39b850a8a1f1cdc2874ddb80c64eda37ac6f51bb54d9e2129366976f0b245db48fd923a23f2a19c06100420a24093543186e603d41a080b8a85f00f427a942d8bf61202a15c4c5096950762a3941ca85312a42bb491f91fe247aa13c7a50d214b8e03192e2a84b00a407580549083232c42054238e76329aa10c71d0f31504e01e847c924f010c6eb48b581da16fc0e546e38086504a11ec3550dc6249c45a4235847a005411a541f89ba1552a0ec5450e054f96944887291770d5446b88baa75b20649d6881a90db24e44364883a7ca220aa0dc38d08cd4ede32a93b6a8334264096901c9d2750647498e7d02663b6aa0cd419025e05248495419a1ea04f4828541784ca016aa0ac839108b24e44224229845209aaa09c0ed09420152a08c03d08fd503e01393eca4b30ca492c540d8a8615da9c6c0632719502ea058efb027e3a12a05c13b02a642baa04c75b0f7d501e39d8ef2a7fb10d49fe81a8982701b460943b7865210ec1db5405873a303aa01c0ed00a94dae39b936aa8030ca41db53ff873a437a9fec35d08cd4fee3b5876f1f69143639b850ca22f1dac3b79116a7f34e540e1486b90d6028449b8858a7ef112418c53f580be0b1c0fd8294a7e7136c38153f18dd61e629f7c5eb0c894fb61328824a7d700cc0ae808b01814fa6067843f03454f9e12f831c920b16bc0e3487b920a21ea9f2c91d10794f8e076805aa7c3028442dc839107724e442d405d925220ec02dc05d0002016a9efd251071e4f761b48466a7b70c749ecc83b125222929ebc49d09b14f4e9e98574a7ab13d427793c0a7a713d49e8c4ef27854db639b936ca79f168c39b80db0a192176494885c91cb24c447253cd8caa12d29e5c6570caa1c0a9e4c20100454f1e0e193c590d624dc43e4adf873a2b7a982c54326094f0e25a93c18ca2193c38153bf981601b458b53bd8892071a9ddc083013d4bfe2a1937b25fe16a29dcc06109694ede1008296949b174452653b58f72) (ReplayFast.packedGroup 6 0x1cd439986a681bf1b3406f561d8082015a663c4af00de005414a422f8096125a06fc1ef198e587465885490a8e118caef845f08ca12bc25488130d561ccc179822f01be0a54b1196250bd25074193803d04de08e2b13c03901715896b12857c8113022405c562588e65852b11c1ef08c601ec170562189620d94b0fc04f134d08beb0e88130e6615242a384632bbe15142a184af09625884288836501ba035ca0e8201052a17a4011822f2c3d5886b0e88130e6615f42a28543095e12a4285836501ba507424b820108e617a2b0fc06b05c1587625784a90ffa203c3534cc783de118c23285490a8e577c658873519924e4c663561b810604dc9a85619863256449385351a9aa332e932935099934b8c6ed832b2839331e352869b102532c60f785490a8e118caef8543095e12a43c485670f0a201c3fb88090d4e1cd4b0c8cb10c0e507419380bd157e387c6f98dd11c2e35e46a08d5f0d82064409b8ae6957f2afc3978519998e147c28c8cca998f33242958ccc8e5f14c43978525198d037e25880210036005406f95eaaafb00e405e80bb064e55f2316d61b2c3a18ec3168beeac3b586c5fa863519c5586e31b863d0c622fb2658c1ef0ace118c3c48785101212bc25487f70d4e1ab4179845f08ca4ba40f785490a8e577cb0c87350c261bfc1b9961b090132beb0e8cb1195e18cc65e4cb18c5e18e4658561d97962f343158bc6ac37004c00780deac331cd42a28543095e12c4285836501ba035ca0e8201052a008c0359617807a0b82b0ac4c10d9a1362b09c1850b49584623181eeac1f112418a560d8092122203cc2a105ca0c6445188a124e649b403c9558ac1712bc08e8296995b1d5c6565609824e56e409156078f4a1632b02c15b0f41580e28096018092121aaffc4bf2bfb153c0cd85a4abf700dc23e55f98c9a0a52afbc12700420a52afac043090d57ce073812d0106028442c926d2a6957c604583ab024d57be3e087bb06b21b9c3a055ed8a9e0492af5c023134e09441b947558ea61d5425a55e983a606a2217c42f0f4d579e173827eabcb05bc2bb55e39036206438a9294abc31d3c1d355df88625002aeec1e7080211aaaedc74b0f4d4d16387837d07ae4d1234ec7f308821a7495f55d98e421d5ca0092bd06b210e45db92d4abaf109c22a55d5884a1152426c40f1099574e294873caba31c844264cad822a0eda30ec61d179a2f2430c8bc68c3b187431986271959187665b861d1961573e212930d8fbe0dfc39e930d08a95736323867eab971d443df55c98a86571e26384b4ab8b1804ae1c63f105a237aae0c757052956fe22187c2ab7b12acaa5c9450b46110c3de537baa964deaaddc123024e15ecadcc43b11fd56de3d8881aab6b12bc33e55b382b656c62a48576ab5f0b8c93855ad895e15daad5c5c928d156a6019817500dd539e01494e6ab4f13ec67f55a58a9e568e0ae937aa8d3131ca3455a1a8c220daacfc15703364deaa66c6830cfa1d4ca66559d8f12175c2bc84af0cf5566e325864909ea56662778702ab2f1e242ba559583e60852ac9c31700ee564693688a0893317842ee80230932125c2618942ab1f22a418e558d8b9215e2ac5c4c3092d56262a781a8ab0f08b405e5585a51221540385521aa4212d2ac1c6470d59560623e84952aff13bc2855449806e5122ab1c7252ac55526aa48124aaeb098caba557d81120dcaabdc3b50ebe12d2abcc93f0ee155de3ab9400aaeb00ac2f694ed2ae749e410a54478942511aab8c5eb254155be2ee8702aadb153432b84b4aad715342a59540aad3153425a55678b72062c02485010b162404ab2c85729f5512604593eb289201baab1c22d25a954ce0769532aac3162c27f8494aabf13149e1555d85d601daaadc2e504f55566150827caaaf194ca29555585ca09f2aa9c2f124e15546427886d02195536aa680a0aa9f15e42bb871f0ea61c0aaa6c00700a9546604195188ebb1d7421e87bcaa9710ec093526385e2498ca205549830a4bcaaa3c8830389541e0c585b52a0d551625a95438aa61544aa0c5ef0bea1c0aa9fc0430052128c9e6946d29cd54f6347953b923e2152a9cc0290082539c41b926d29fd54de2938513090d54d60c392f2aa670104a84553181b6143aa97c71d0bf954b61c4834caa5713c4a67552983f60b2411b552789c61432a92c1612a47022c09354478dc6010c2809446aa43049c3af83b4aa3f150c2ba45078a0e139aa8ec08d0a0a139aa8dc543096954660c4810caa2f533c25a5515887a1d741da5513830e04349e281c4aa23061ca2f810caa1f4f04a2954f989d653e2a86cc3700ed542e0c28072aa13062c2dc9507a9f654160e29503a72a214aa80c04d06e553fe0c38072a9fb020c05054fb831601caa7cc0e9014153de323945380c2514aa7ac18700e153ce03084c3096953c610085e8a9df17e497f54ed84c62092a75c0ed29d3010402a54e781ce0152a72c291052a092ca71c43905fd538601b806ea9bf0b9403a54dda51220aa04cc1f30536084404c8826a9b70b5401a806ea9b3191ca154207840e0292a6bc38b0e8112162808484a9ab064403b54d381721c9c05d54d18bae15e2242c6010909533e32594cd8c921c0aa65c0b901761c9c96a54c98e4a0d42a63c083026a4d42a62c233046e17dc1a654c389120b8c2ff86aaa983)))) (q (q (ReplayFast.packedGroup 6 0xeac09256c183e60a02b39c2af2ce55afe252805aad7b511417596b8ad6f04dc0c3844901ce5adab5dc2e529be5ae6ac88316ad6300d4b5856b783865ad6a8192f2ad670b9418b56b185a201ba93ac14524e94ec630082e727615abe125826ea8bb04b4a2e56ad87120d22b55c17300dd22560f98317112a228ab50d6a100e95aa60098126ad4f0e7414056a580924f32b51c0eb14f531fe3ec8c7ead43215448f8690ad3f006c23884968d1b128c300848911be247c346569d805653b29d8d3b109115a6e30786150dee376c46b83670a9e5002490c68f113a2482b4cc5dd0c1d5a5e480885700e55a56a368058ad27061c087458d90a623f42c656918086128c412946d27995a3e9448280ad1b0e7409f8110ad17023c0cb8122ad130e1c1a4568782964ef2b42c34304655a0e1628a96ad030b4c326966aacff17dc2f88702acfb0de419d567b83164b22b3cc3ab052559de3ca85d502e21a042bc85f70be25072b3ac2c92901530e024926d24f6530c03a567388920c72ab2d6030092559447056718942010c280947d090d59be099810cacdb051c0335561894e11ea448c89124da16d4a7d818b007e5582b09d27b24da0124b00807309fe584ab35c1fb07560a52244c043091159a60c38078accf19cc2f785f5283a15d2b32c1fb051d598e253847cacc3024c273565f8b9a1b3c26c565d894a2e3ab2dc71f09f9565e2a185c92b2d59662a18936ac8f0de439e550180965402b22d6472c8956c60b295b0acaf0e4c07b5655873a302ab26c1d30b492c9e593964d1651594e0ee80f896030cc41578b00aca305340a090f8ac9f150c26185a2ac9b14a4596564b806e1202b24c1fb04752c962368b24ac8f113422590ecac8b43e422791b0ac870104a124a5581ce11ae1988a54871f0e3c235564181a61432b1fc36906b203fab1ec043297158de14384b4ac6706449795617829a0aec03355a182ee02f2ac5c56d0e3e1e5aa52c17900dd32de286958b0a1531862858abe980f50ec1efc03d09010f361ec83df079a3182582cc0718122c041df8b049813301c1e183c918112f2665b8bcd0c3e2f22964c0412b42015a7fcd01b055a3fe2603cb03180e0f546054cc985520ad45629172995f0ca419396169947328c144d6330511328e6518ac51d8e0aac75a4ca3883a3b42562c2ad25910e5e1328bd683bf02cc56240df83be037c23a961481bf077c27b84f50ace0e5c06f8ca31336119407e83712c5e5672651d63703be13d41cb856709ee150c06f92bb0a8a151c2a484af096212a46518cc92c5e5074a52959d08c603f404a881d102e0d6c011869929e211cc249804e83bf32bc2be816f03bd32be03d8caeac77098c5eb559d8962033606880cd004532beb1b87850f1258d42a285470a9212bc254959d090232bca1d86cd2c5156763c485470a9212bc00a803d2b3a0b84148559d85ea5672657c5fd04021774b1d86a724b232bab1dc7f305c21ac414a82f52801077eb1a839701be151c2a4857d294a077c40e899b0d9233eab1bd63701bd58e60b584f700760302b1bc36306ae0d94b0a84a701fa00ecb10538f80824e3c03a546b864e0cb4a35563582e258b63c6857cac2f05c4231878d082d0e5e1cb926101bd0e5e06f83970f0a1c6438b857d2c5a05c40b5816f2c2d58ce15c841cac2f151c2a484af285e120400a80fd06d25676a008caf85c20a5206fc549095e037c2b481710ad605bc65786cd03c6207440c871724b258b4a1782e1052a00542404a4da4d249b452654a5a4b2577c40b4d618d925732657c54901be05c40b5816f0ad2150c6b094a50ad615142a381e3195d4e2e19882610431358639b8731157e35f46a18df71baa343c6b08e1b03220ad4016938aa94b5294ace80df02de05c4257962f052a0b84b0b85470ad615140f1899b18ee50eab18c0d70045585ea52959d01be05bc0b884af2c5e0a54170856b02d6585c2b49631007a08e2b18c227090158be19582012839585e97d834d0716266aacecca3199152962a4854701be05c42b592592802577c40b93c986b24e4a9c5d4a5026a21c44248066994712bc2548c9f8e6a1ccc3584ac58e4e0d3a160c2c1057e44b220ec41d23620aec89b441d856a0ac48a1428995323b7c1578eae81bf037c2a4854309622b1420e8c9f08760a24a3181aa993f107456280df193e15242a184b12c5e06ac1b880d901aa33241418022883b2b1406f85490a8612bc20e9467052a0a4c195820105ea06ac1b8941d193f1e1427a857c883b15242a184b108c61e3420e84190afa0c9c393843b03560dc406c80d527925072562c5430a92037c9c584af002a2b1414a8c9f28cd2b1606f85430a924e2c5628c9f88c61e342be86cd103a1c649c94ac5806e2b14366959d2c2d2b1623b961480e30104038451b8a362b1464f8aad0a3a2aca64fc5250a3e329a562c51b193e2aac29b8ca28a37146cb188ac10a662b12b18c5390a6a333228dc51b0a42148c565562f86d610fc6644cb1860e090c9584caf895e1b2433d9629103a550463bc35727250f861f083c918ed037e658857d09ea037a316c62d195d2a6615c82b3056e3a92549ca99152a1974549562d895e1b2433d40df9962037c25786c92c4a19ea5a7c627169d58ae9ec8314996f18e43118cb68c43188431b863b17e558a625784a92c47) (q (ReplayFast.packedGroup 6 0x85c4b697170bd60814008838b2e1a0d3ab8bc71b0c66275ab84c067065e212c44782172e1208144b685eb00225c5cb868350ae2f17ac008872709015c561c5871b25a95c2610280632def017c16c423d8082209c042808704795a3e2b680baa89b0e74033968f109502960308f3500ee004400e80a5025604d409e8f1d273e3e92052d7091ebe00bc0318f6f03e65bdc19780671096211c44782170bd6029478e92ff09723e92052c5eb10ba018479a832f0022020ca2680a4ae27103c206896cae2310342bd570f88160fd44e2570d816a1202b84d6f700c63dbc0308f350966009c7bf97092e1a1d94b878f8d02760e74033884b2512579c7d586cb0cfe08b433d570f89660cf41a282d32e1619fc7d6874109ae069e0d389d6ae1b5c2401396f700c63dbc0308f35065e231c7c6834305a63c744ec8135081e25b2b85c4b30d9e0d1a463c13b073a019c1f388c710915c2625d8fa8adef018cb7b8f6eae0f07cc108531ba6362612b82c22b0d015c0e02f8063044a0b62b79c10900e55bc625d91eea7330b949cc52fb8e4e02d497d55cf80c2263a0a4c14920aa04f48834149825e05248524a35946a424409790f2946b04ec0a3905487d70fac4e14a29945204bc09a8fe094533f2c0a090548ecf01840318ffb026a41d22afca29146a157c51143478f1619fa0f0c2a50552419c1a1909080ef0e240f080cf00ee03fa0f0c1e1015a02cc258805f00c65c0c3b383471d7639440c38969026204cc76c8ef1068615ec7548795081a3bd4153898c868f1d9c03b97032e0a078405683892de604bcb7889692212171c2e68fa51f5a573c4c3876d1f1a0d1c1a187411ebe261415287df2e15573e0f080ad266e25cc1ce8f8d06861034b838f5e8ecf01dcb81970503c202b405984b100be018c74b90d90ece04ec09e90f3220e0d0c2e3857b2192442420682a513191d9e031807721b2017c74b97032e0a0784056838912d244242e385cd220e443cb8489870eda1d9c879834706861d048648985054a573cb85c96d07fe25d2b84c06321b2017c74b81e1015a5c22b82c1e1015a02cc258805f00c615dcb828e9721b2441c09e897d14525c2699b8973073a43cc1a1840d21925c1e152896cae0b12c42bb805f2e0a39447788187026625a2b82c4b10aee12b409796f112fa25a47d281b90b8228a488489752e0a3eb2b81c07703c202b405984b100c2017c2568e8120aa5c0c2bb90a5029225f44b485b50372170451490a712ea42b4b82c7f70b515c0e0308f3500be3a0403b905503c202b4b819091028e25a40c590a70b9a42b4236844d12e95c0e030805f1d02263c031806120ea017c74081e10686419c152807720aa3cd405680b30962171c2bd90a7081a062c4c6570180c63dbc0c8918eadff0a9415496ff06863e340c891ecadff3d7c0c89152adfb47ac8c68343251f0a948a85255896217542bb407783c202b405984b100be018c0f481eb0aee495403b8e511ede3dfc7d2829f251d01de0f084b1015a02cc0f5857700be01dc76596fb8972470a03bc1e1096202b405981eb0aee017c03180771d765be625c918c80ef03840f084b1015a02cc0f5857724aa0cbc02f82e500ee3bc402096f906863aa40f9829b04be00ac108927900a55be6030805f00c63b641ce813f12e625bcb73c439256901de17280e103c212c405680b303d615dc92a829f004e010403b937784ca014a03bc839106e2114939926d00ee019a947c389027a25f44ba96e714521c84206929d25aa260c112831312d54956030805f1d02263e25c90a483c30e24030806301f2078479a907526ee07ac92a80fd251e420c1b4836d214e0b9417b89e3131e160c4f2537783a603e20f0c1e101c20cbc03193771e3a3dbc0168083026a027c42f884900ce5bde14f8f7ea6ef0e249bb836901f94dde1c4937701f95bd609a813d20594dde07c965303c2018c1b680cf05ee4ddc4b4896f032207ac94791c505ca463a9bbc0cf00c604d409e8ffb200e40b41729377131e064481756f380c643647b796f1825e061c4b456e585ca25ba9bbc5c7251d44268848f4b03123e9a884c191030e442234ec2b92321078607c81e100be01847408e6b071212c4b72812b02723bc42ea8579266e4c5c206878d26563be496c8a370d3a4ddc94780fca6ef017c0308e811ca2018c75d8ef32b9606442219376adcb017c0308e811ca20774b7285cf03ae3bcc0c88968adcb077402f80611d0239441c484b1095a074c92a89690b4a5bc20f0c05f00c23a040318ebb1cd60e241a68ed90dce0e7409b83b912e605ec0f096e503055bc60c88ef2addf073c49456ed8f2a19fab74d2f713ad01de03b96e900e95bae17294df00ee5ba6004810704f55b9e0ee896c9bdf12c42e581711bdd5b9605684b1071205c41a695d10e4e15d2b71c98512fe1c244ba898712e6108498656e182723a02514d6e10ab6157451456e192f215644c347fd87221ff44b856df863220a403356dd84ae0bfa3dac7b5033e16a2b6dd28700925b669ad93ccad2f5a5c2c556d7880a11b2b6ac0772b220c623f6c44b0eda1fb2b69c1792d615b460b2806ead9f07cc94056cda422125ab65c7930e055b162a184bf2d895b0e2a481672d855afe07596bead93097c18b56c7830a01c2042c085018e0432af8c15f2be15b162e385a8ad87) (ReplayFast.packedGroup 6 0xbb6112826a82f7073c0c7896b02f625b4176806322da0c0c999896e85db25b414f82a5055244c48d5822b068a4a544bf8631130909e624e84ad09b109164b681e3039e4d9c4e34241873e275a0c7c2650966018c8b6824509aa063c14c82ad054a471c89881f78bf219f20c7c24509a6135424e80a504ca01040138dd31b9e0184841806322da12c42568067008e210c423800b048207dc9369269149a4e0c0869485238a01540c2818d031e472449485a52c260e0428a91b71176123c48492ef0c0a4b640f18980848b0294132802700c2420c031916d0962005c256824500ce011c421800b24da49a4526810d290a47140c291c90b9e16a426c8699092e46dc2519612848b018c8b682ad054a471ca579130847f0ffc16f417b839e07644ba4085814a019c421926d008e0024042824500e90216052804700ce210c93692690012002c086837d010a061c0c28a4d064608fc052804700ce210c934800b021a063c0bd82ed073611140c380630f8a09e46de81f3073a36b46fa822d067a0d14b89840b0e825b8a13cc04706460294033884324da49a4005810d010a063c0bd82ed26ca0df42228a4d00c6208c1aa89491182241c17781f704f20e84a4292710f561814276840b131226044b7844104ae0bda276c39d014a017c031971723e20b7c2e786cb07d34b641cfc71b07150bbe177806322f20e94b89840b0e9a261a177c063089645b2176c067108649a40058110847f01d42588063047e4ac46de8e191b2a38b417889291c4d08fe258806318b6537c8c9918f21b224a48ca417b808e019c42180a5149a49a4005810d030a061c4b6823f02f6044211fc4b100c608fc12281f51382463c86c82f705f6079448e417b92da0df40528067108602149369269008e0024005810d030e018c9b281e5139e021c0bd845508b20e74b8d8c5b2dde464a0bdc3230012234441194591b79021e3e287e30fd227644eb872129ad011e0338847108649b405280772dca226c4ab896d010e5c4c200970f13b2271c210874d06fa011c020970f014a5bcc4134109a24a0d0c7fd404786420ef4052806100c641d46bd83a720ce23041a18fcb008a209c040882305da01d2022c045008e208a043c89b12da01dc4ab8067014a0cbc030805f0ae204240bd8181016a272c1778087212241541cf844d036a0704856898d139e17240d2439f80c24154424939510962324052832f09620fa43b285750b5e071c0c585c7214d021e0338843010a021a177c381070626a44eb823d8e364a52042d2690109021e033884b251208f4030896d00be06042ab817b012e210c93680872a6a03c211ec2ef073e09ea043c86511c6218c033884324d249b442380870da61b643878835118e0bb402394f521e5021e27686df0db61b743708087047a011c41341098ae2226c4b6807712ae019c05281ad03c607940e789c7139e26349b380c702121f8c482837d108e01044dc882705ca020c9708458920b212c944806121220f141404109908e029403089d9266e271408489b905ca420a2b8c89b12da01dc4ab8067108e210c052806100c641d48bc8a4d231e24144e38a0f138a0f144ec8571039e2634084c1090082209a2b8c06100be018c86c8181038215c44e74a0f80c6018483a84b1095a22c43fd85a9131a07940c390d8920b018c8bc806120ea21249ca884b1192029419784b100be11140f192fb07d243640c08765030e24142ba489b80ce212c46480a5065e12cc02f80632e12226c22283ff05b208b4507917922da0fa4a4a876505d619ec8c986c9133211b48ca92ef03da4e02507c0a500ce226c1ff970d065e5c6421491ab0eca231a44dd7092dca019c4259289014a018c44d82d3224a5554898489b913625d4b8480632e0625ac507917922da112c1838313232a25bc4c186c905f5283e05280672e1a5c64a2691aa91375c24b72806710964a2405280630816556cb86889b224a5a9c89e489b88165c0c421926d109602941978063045a226c8bc916d141e5254b7794452325525646488a909660c64a4a83e8941f029403182eb23265bbc4d78a0b0612283436492ef0c66283ab77c4b100c6112422590d92dde465244dc40b1096232494480a5065e12c4256971926ae439c8d581cf03ca0e742d483e304f622c49a189fd1252226c8e5571990964a24aaa570d90964a24030806320ea5554841555b8816212c94488a91086029403080632e325c74116970d0d66556c83a908325020b9485583190d92112c856555b90964a244218a4d2e36463caad91c4ae3b419c5269152ae1b0184052884308165c6442588c925120cbc25980630cf61d94b8683e705c65c6c13e9074ae1b212c46484b30cf61d941978061014a210cb8c83e9266e5c0c031970d2e3641d484182e513560c4c4f4571b949a0e748c75719a12229348f6570980be018cb8482deae2f29341ce91ec941306b49db8a08ae1b28044d6862f13fd0e2e1c59392ae13017c03183bd2e260ffc20583f305ba08b419e834526ae4e4cb7156e580ce212c944888f014a0cbc02f8063040a084410b85eb2e125c4cb8683ff081625d4b8b82dd0816029403197192e36472417d96e4ae3712cc365867aae3309848b6571780c61a14a5f916d05f60c1c4b7570d865e019c425888f0422085c31989d7065e019c425888f0422))) (q (ReplayFast.packedGroup 6 0xb9476540a580be011c0318ebb014a3bd41508eca814b052414c84b3014a19fc3c581e0814b0524023805f00c63aec765829b1d520cf41a2939300be018c0238ebb1ca23b2c1728149014a39ac0308e8105de4c5c207878b0f2a3be4778813912ea26144b787d326022622177c04700be018c75d8ecb05363aa414c84b326e10786977804700be3be40a480a51cd60a640308e81096619fc98b840f0f2a4c6c09c8ef08293017c02380631d763b6414e8eca814b017c02380631d763b2c14d829d1d520d0c76c4047803a011c095801100ee01840a48047025612c40f080a50bae15e43c6878905dd13b609d814d1f950bbe03096f10276042625d90a8814b078427680470256018c97780a5026a04ec2b882ef0b8a18143ca83430da6042415f91908da70a9415691548b8b1d9c80a82ad0f2a40c22b8c1ad096215e40ed81ed134a26544d1936707431c1c98642ef808e04ac0f080a5026a04ec17784bb07410bbe3908047014a04ec09a92ef03c213b40958077002200743ca82ef23e6405405d856d07d215c404243a1a5de01dc008801d23de48c4818840d0f0202ec4eb958b25ed0bbe3ca867723e626344eb81db03b224f44e740a5a5de0784276804702560294258806100c641d42e290ad03b607642bc83e9146e1acc22195cb097642a46f7909121060d5422582e52da90786276804700c2018c17792ef074241d42e290a5215a076c0ec814f02a64bd47e59091081a0784b7443a185de4bbc276804700c604ec09e96f523d648a41a183a10dbe4bd4206898d13ae076c97b42ef808e04ac03b8011003a1f14ae7813b027a5bd48f594d308c612ec1779225081a1764367838b103913b6023812b014a01dc0c284ed027604f40c886db0da61b8491191eb0ba25842370c4b1095a175c0f7857908c61fdc9bf91ec8da71b6c02384ed027a0614095807700c61b4cb80870f23191b4e36d80a509da0644023813d027604d40c2812b00ee018c36986e10e1e5bf4b7a470f895a12c42e5930503de16a41c2840312e11b86b7f902e8da74bbc36d80a509da0644023813b026a061409580770da65bd480a9035205e1b7c36ec5cb03dd1b4e052804709da4bbc36d8191027a04ec0c2812b00ee1b7491192290da647aa36fc1ed034d1b7600e801100ee4e7a36dc047025601dc0308011003a0526514939f029113b60c2804700ee0184031907509da17145148a3520aa07840d781b112ae0ffc4ae45c58b8a4bbc03090ad00c641d40529083053e0b9436d86dd0dbe10344e093310882572a36fca4914224c044f0931f13d51b760308047025601dc008801d212205340a98fcb273e429236dc06300c241d4052908305ca0a7c97790ad008e04ac258838503da069c848846902a610dc21990a5010a270494e85788b8b4bbc03090ad00c641d4023812b00ee1714841829f0da7173c0f781a787fe100c0d345c580c2011c0958077096212b48488153214a172c0f785a90ae30e144b844ed80c6018483a8185008e04ac0528077096212b4276908305ca15c485385d1125207bc2d482fb07d6118c3fb89df21220f444f6457180c6018483a9083053e029402384ed030a04ac03b84b100be15c48488153214a175c0f785790f121fdc16f89db0b0a273a2b8c047025601dc23185d903dd13b60958061146a052482a827902f50e86947918c85df12ec25c92252e1648a2176c4b922a109e6258878d2b1909163c6857883eb4e4c40e418f8e9e1caa0bdc18b214d011e0239364810b4c1c5254047831e05ec176896b03ca078c205804707d24a744df4047831e05ec176896b039e078c4d79367131607944da807712aa0a640308063004e011c042907482f705ec03b8279048a07d41c38011003a1c9411592d502d225dc23980ba84f305ec0c781ad00ee26a44b58955136207940f181cf136a26bc9b3837d04f20e84469890309720bbc2e243a188aa0bbe26a83e884f30ef41548570848b0d3c0fac4bb02f612cc031824512ee25b40fa84d50cfa0e82122c17b00ee12cc03181e503c6073c27689c912ae09144c689cf138e1354043867d008e46420fac17b096625dc26a867d238d05ee0bd827905de25b4152829f03ea1b4c1a191308da70bbc0c7896b093a00441a7847e85df07d40b881e302f609e424e8061131e009c36982ad054a12e491294af22a105ee0fa806302f605c4b7c417b80c6018483a827902f6063c4b589692e02173c17741f584f2018c0fa835512d907d613c817b00c2018c0f281e303ea41d401383550da701dc4ab8085138d07d630289c7139e263403b895726ce021c023c37d018e029403080270082019c023808510860c8c0fa8d7b24da20d446694df24a5181603183548ae3262c2588061095a018c83a91792e020f042d488b1135909e60c7807700c2018c14c85712e0625ac4aa81e503c626bc13c9075004e021213cd703093a1b4c4d580a500be018c302827905be1b2c9a146d380be12b403182fb05be1a7636584d88c0b017c256806305ca0b7c4d5937d09b115c60c7840b05da25aa276c4b300c60d542078169069e1a049ba83a1853e1a721a7c3870e4a08ac1a7435586aa0a7c15491aa86ab45b415a917885df01dc259806303de25b41f588ad12e625bc13b916d056a0ae4158917923224494201970482f7063c0e7896b02f6) (q (ReplayFast.packedGroup 6 0x18425681e903c607644b1897f133e16a429b81070b0a429a3d5c37f0e0e0f143a6845526921dc23b3c70d066d1d2e39092d48e37201c1c8932a8e1f0efc4f987212e2a28f41df83c313e625fc02383512ba202d44b185311449181602f801f002208ec3028e8c8dc30f5c4ff8087147d181600f801100c6274411d8604831f2344466934726b20ce40c7870d0f8a1d1c51e46df9e863d1c1ce8f288db7033c0d146898d120afc15290de8d13017c0318e8f054e3a7232ec06127d1181686782ad218117160308f23026a3cea2ccc1710489156e29b842f8e1a591a1f4c7150e7d0f9e030805f1e7e396c09a8f2687cb1a243eb874f085d0f8e9a383388743018403196e6870711043e0423d870608f451e43838a3a14a429b8a2b144a258c059925685df017c03192c505ba274213cc70d066e4b9c22a424188721ab20fac05f00c60b7416f801f002208e4969840b08c225fa0f0c01f00224bbc94f82388377017c0318ef9232a0ab491841ab80be007c008806305be08ea0c6c0470962018402f8011003a3bdc855818d025604bc09a813b027a443481991f1244e02e40f585790f2a069e25d922e831b063403191931f56017c77b80270082019c421926d29be47220c6c0632326017c77b8047003e004414c82a5055a455c91781498bf208ea052c4b9244d021e030806307f64af2022c05f008a3b2a03bc4b71de1011602f80611d0239440318ebb0f8a011c25984ad05ca01dc76c80870292011440680a505f61a14353825705ee4ce420f8439082e06344ca818703223a5c2e88ef2831b017c0308e811ca2011c0c68a4513ea291c4d083752bb6061c9ae95d4831b12cc02f8313031a4ae433d86c11de9063602f80611d0239444c581e5030e3a5a0a4c05f008e018c75d80611d02394417280771db2021c3fc80a505f611043d882f71de60db41258191035626544c583131341029602f80631d76394417284b313c227a44f6831313564ae433d89e70cba3bd2022c05f00c63aec72882e500c23a046848d0d0f8a011c40c86cd1dee0bec4f089ef13ca27744f684270e960dd438880a5066e0ce40188083053607cc102805f00c62704a2082dd112e209c32d80452af102963a5842711564b944199359119e250439584550b6a1dca043c05f00c63aec72882e500c23a0425984ad0f161fc44018ef505421b044ea89e907f6104417d8a0113061a9c08382572672268203bc06100c60ef41ce8077257a20143f8880313f2280418995e3135901de1de806100c601dc95a843913c227741eb89ec80ef27e44f883d71409011e030805f00c60cbc0238ebb1ca23a040528087025601dc1ce814905ca031446283e307ce111422587651df206341cf8817103a22c498089de831b011c02f814900ee029419780870256018c75d80611d020e7472882e5018a23141f1844903ca3a5a0a4c05f008e3b2a062c82104fd01de043812b014a011c02f8ed908165c4c200970f13b2271c21080770742090203bc077014a021c02f80471db2102c4ab8401138e01847408e51035a061c0e0898d139e06942cc81e10189021e9ab8086818b173477c4087810e02944b6805f008e343468480631d7639440308e8100ee2544062898702923b641ff897507e625cc21083a1073e26120a4c06100c60ef41ce970312e625ac45883eb256a1fec1c0898912ea10e44b487cd12de061c0c69398818b021c052805f00c2011c74080631d764cdcb898973073a3b62043c0a500be01840238e811ca2018c75d832f02921d94043844508063b641ce83e5118a49b441096eb1d95021e0d3814900be01840238e810962021c09b8131027e39ac74b92a91de1021e99b80a500be01840238e8100ee3b642068957139e271c4e2837d037e021c08384211df211544c6878d11a22334778886726b204e42ad80f11396031406489cd124a136c4ed850b0afe063a0d3c149014a011c03b805f034e09e476c81f5081a3a5c4ab81bb138d09e60a4805f00c2011c74080770022007409b813f1cd65a3c77841f5a66e029402f8061008e3a0476c840d138a041c4c6925b03c2176477c41e18f8a4bbc99841a78292017c03080471d0201dc008801d08064c5c76c80bb027e15b47784149834e135c0a441a78292017c03080471d02394403b81a71df2078476c81f504f2175c2e88ef11de604e40c882ef03b6254a177c05f008e39440308e81034e3be42e88ef3032216bc6848d0d03b606b44ca936706fa11544688867008a03c4064969684f3017c03080471d02394403b8e970266061c7788279276e26540dd895283eb017c02380611d023be40f08ed9014a01dc1f5881107fe118c4ec895713ae271474b83830e0e1d34099873d0ee623dc49641e1826204fc74b85d71de1069e052805f00c2011c74080631d761f149778a4907d6069c1ff8ed9073a280450187db1409069e4ec930f13ad0526052805f00c2011c74084b10af23bc409c813f0266157c7358ed91d2e1c9c19f83430292078477c92ef034e0fa20f0c05f008e018474084b10af23bc409f8ed902663a5c2af8727027239ac19f83430292118c0fa4149808e017c75480a51ca2018c75d80770292078477c846303de06141778ef70ae35434a2042ef80be018c36482dd0716266c4e041e19276069c960414980be011c72880631d76) (ReplayFast.packedGroup 6 0x6ae17e8395147a0cd4505837f040a01140fa822513e61d9c97288cf010e27fc21081ab082225fc1d38a3b0fce145422a830b035a06c41f2c9e726c6267a1d3c045066a282c1ca8a3d03ea089417e837f040a27cc3b392e5119e021c4ff842126ae11543f483a189ae28ba0fac05f00c626dc0fa8a3b0cee4b4c16e4395866a282c022806100be007c0088063003a4bbc4f983a1074e4cac93f841106b60d641ca896312fe02e417b89b70472026c4f382dd060e1e5480483e39f8e04f473243a7866a282c02292ef13e60dd417e806100c628fc94f89b70e7e49bc3a386e70e32258c9b2835b06b228940d683bb05ee4d1499f89e725ca0c1c22843a180be018c0f082d8866b011419a92a514790cd619a89f305fa011403080630742101c1f68405147e10a44ff897f0e9a0e8c0f687ff2622135c4cf89e71476041c3ed934a874725fc51f870d06f212c4030805f145e15e43ee855d1e0242d43b9813507c624fa1d0c335008a017c00f801100c60b6423689c3047207b44ff939d086e1fe219ac04525de0fac1c283ff147a27fc234846d086e07b43fc42fd808a0ef419a8a0b08da26644e181ed03d225fc4ff8a2f12c60f244f9804725de0bf219ac3bd008a0e844f992ef2e0628f419a89b687430efc370433580c6017c1de82df03ea28ec33b8a3f078a1f7c4ff851507420c1c4f341f586261f9c28a40458f8a0e9c02289ff03ea0cce4588a41010e28fc02f806305be0b741de83ed07e6081450589f3084e0dd4388833725ca233c11ed35708a907d602289ff074e018402f806313a207d44e192bd0742282c51f89e707b60c0c7638ac5236107d602289ff074e274400f801103ea08ec1778333136e0c341808a0b047a279a199c01f002227440fa823b05de017c19a833314150cd60318303047f4cf44f341f580c64cdc1f583f5141625fc230830d060626dc4f3824b08720bda022c05f008a282c19983a7008a282c0fa823f13a2017c00f801100c60f94651423f80be018c11f41f5808a282c1d3805f00c607d416f833388c601f20fac04514160e9c02f801f0022274411d81f500f908f603188ad05f626dc366830f147507d602f806308c6328a022c70f0089063e030818f03ea0ab483581871ec907d603080631eae061c82f418f80c2018c15f82a51eea061c83c4045847a27cc1ba801f002207d411d89d107821084222839b074e1f14030805f145e063c0d68455119a22f432e899f008a07744bf8413020e0e8c73e82a520c501161d3839b088a07d44e883c1047a28bc0c7865d084227cc1ba87c5035a1154468892f268e007c008823b12c607bc344804506720cd4382870d041a28f494a89b6808b27cc3e2809d144a1cac1068333136e1d0c022964714791d0e29b92ad14791cae00f80110476017c7528ea9082a1e1c3a1851f09b628aa344c8cd117a23449a386890e560cdc36a83a501d61b4a395c063057e0a9407591908d13233445e88d1268e0ce419a86d5054a0e9232ec9f313a2017c0088063003a074c0e7896312fe104c05c809b1ff2399a0c7c23d13e607d44e883a70f8a18140dc81c1133e063c4b1460593a2018c3448604831f0dd41e0842100c24edc9b7857f0cba033c4f380fb03460c0c04b8443122e063c520423d83ea27441d3872b047a26dc18692c485fb14dc51e423d847a28bc26982fc847b08f4023472b83ea004400f83e5846e0f94387c05f0bb201f21f2c047047a28ba0fac421074e1f1402f806307ca28ec16f82dd077a07d4468935708aa0dd41bd8806871706b403e41f580be0e9c03182dd040a0b7c1de9347071628f41bf876713e608944db81f5060e279c31382fb0d3628e21c5c05f074e018c16e820505be0ef44018a3f071626dc112872a8717017c1d3806305ba0b7c00f801104b608e41a2838a87cb0e9c43283a707ca218c38788d1268e0e6c02f8063101a0b72432c05f00c60b7a431c3bd078a0efc1e18a3f13e625fc3fa87f1008e57445178a3d105f14dc4b1470f88420e6c3e2805f003e004403182df05ba20bc387840b13e608e448b830b13ce1104992482f80be018c3e282df081a4d944f981ad06ea1152406c205101610343f889f3147a0dd43b3480b840a28fc387840b0e5727cc1ba8711066d1c3e222897f08c2105c1898225136d0f9602f807d0f8a29041f2894b25e2251c45f86b3088a1cac4bf81e5145e2064208870e8e5706b421083c30e550e9e3e284b300c2018c3678a3b0cf619f43c592bd0f1227fc1d38a3d0e361fc44028a0b148228bc210880b035a1c3c4bf83c307ca251c4a588bf25e21caeaf08455020e0df44cf81d312c50f963a7842100c60f943d389e70d0a0bea387c1ad00c2018c95e89ff0e9e10840ee81cf12c6267c1be85850e56252c978845908aa0c4c1df870f100f26dc11289f2874f018403184b30d9e19ec3c592bd13fe1e2433e8a3b0f8a017c4038a0b06fe202c0d683a712fe07940ee81cf030628bc4b1899f012e14dc063804701e227cc43283bf0e1a20ba1d3c80b035a10841bf806100be0f0c22a88d1119a4d1c45e880d212639f41d3814f0daa0ce44f986392e0626da406c05f020e267c0ed81d3145e258c29b8ed9027a47aa405c06100be06044bf83c31d25201e030806309661b3c33d878b257a27fc40587f726ca1fe65208a2f0962))))) (q (q (q (ReplayFast.packedGroup 6 0xbbe8da8f9704ca14cc03d90fb05de22949c1846100b612948f942ef80820bbc26082650cba14cc01b8333240a1abc8a3802b05660c5c17182e52306194c21e849d094e135402b91e90dc3530c41b443da71a194c01b92a108fa1c8c2fe86f70bba376c358843d0f7e153c92c46af8d5e0c5c17182e5274e460a357c299054201bc8c18653271a4e9417ad3f505ea1d8408d940085df099432e8533006e017c19992051c0e381490386d10d5e451c37088a10e0a0c5c15091831f2e0104a22885510a2247c45c868f05de17fc30092a108fa47a425e8493045e136ca1d956d0a151c161758f968dc3481c93694451f2d1abe10282b304d62e6403d846d00da43ec7cb8bbf15f60bac0d895928d53014c344c0090429197619986c1240918162778563278514ce199920509763b8a296c5eb08f512b605a8234874f153cacf43358bfe1222199c33323d2010c1d38ee3236a01ec87d8f97066a20dc936953529f6537ca22909b2402460caab9206866b0e9c771807b21f646d4132833500b6118607691f288a351c433d43a7866647a41d3920108a22384420940f2369114619991e9066a010ca5c91f2874f12e48fd8027066a0ccc8f48543097e171c8f98451228e0e9ca7644518a860cd419991e9008617e497f901f284a0e9e41b96131f2d0cd619991e9094247ca199c3a723f612f425394af228e0cd42288461095a460c299852d00be0cca299c02b0d0657342f5920704c65654443882128823e5a296c4bd0eaa1e6ca38871d2ac112b6031852c88c3118425691830a5b193433e867f0bea1d543cd44ad853646d2230c06300be460c1528ee288a30cd425394af228e12f41d38e071c0a1b2c8da969f08a20ac414d8ee32306017c3268295096a11841484451866a46d43659207094e12f4b4f8451295e451c12f826b074e381c70289a9170e0bec3268295096a118621c876128021544aa0947308f5114617182e72306106e3268290866b129ca579147074e12f48da825f053200ac8fd8e071c0a0cd402f803725420b3c03d85eb0cde460c7cb90fb2b2a527c443889124010cd61d383351dc50e9e22884f71c0e381420d84f5299e12f425394af074e118426c8563126e5bdc25a4461894e52bc8a391b504be114427b84bd074e407c8f980eb0cea09ac23f92a1094a003c16c8a7b092a596495d43a7a28e407c8f980eb236a09ac13284a5171e29ec15880f9074e3b8a228d5610836381c70285f50bde533ca0e84bd2cc6004425a441b8dfa13bc2a29493228e098c25e84a72cc6558449b800f002200dc8c1849729b212d4771924d0cde0a94b2e91f2880b129c26c411d823a519a201c25f008200ac1f5c3a100ad0f960c585b52d2d0e9e0b794e0874700cc03743a1906e49b4a6f4395a94220da19ac4b923f50cce25c8ee285fb136c28442ef893a129c9e691e884f3128c9e6423f87f60a1421c88fe847b10ac3a783a511861e9a106c6af09561aa20fcc08b024107d602681f88377034c07d41ab8e9a1dca0c7c13502723bf2083c727016654b2043c4b3095a018c9bc82fa808b021c02284b3020e1a040c783e91479063e2598087020e19f41d08045010e274400f8011035608ec0c781bb0966041c340867d0fd21f445058a41086e1b2c95f41bb80be14548ac82b11df1063e2598087020e063c33e41ab810e12cc083867d008a011c9778a3d031f135c26a8a2f0a662862083c08700be007c00881ab141606ec51e81070476011c0fa807c820f06ec51e81ab1416021c4e8804500c2017c0318ca3031e011c1f58385080610044ff8a3f12fe07d43ff931108de267c4f38437020e09dc52087c720f907d60f681e9105e28ba0c7c1bb147a06ac5058087008a004400e89f3031e279c98888ad03da07a40f189b7145e258c05c897f041a14dc04d8fee831f0bbc031805f010e274465181ab141601141828a3b031e0fc420489ff12fe09dc0fa87ff0c0a135c4cf81b3145d07d64bf89f300c20044031801d03d207644b180b9133e026c0838fc4831f06ac50582ef010e274418089b7071a27cc031805f19460ef40dd8a3d008a01840c783ef08620eec237874903da0e8a0c7c1ab14160bbc04389d1060226dc1c683051476018c02f8ca3037628f402289ff083609dc0f187ff0c0a135c9b9899f031e4c2c76241bb8356282c04389d1008a017c00f801100c61c6c1c892ef08521d0411d86e7194607d44f38301037507d60308063262210cc0f183bb083506ae04389d1008a007c00881ab147a4bbc11d82ef061a06ee94f89b6835706ac3f387e9074228ea0d5c08713a2011400b84ad00c614540dd830d06220c0c4db8a3b13ce135412582fb14320bdc34d85210a5a0da424b8a2b26d62892043c2fd066a282c1ca8a3d06fe021c51f87df03560ccc4ff842103ea234411e41f580c60bf419a8a0b072a28f40438a3f0fbe011428a805f03560b7c16e833313fe10840fa89e705f608141bf934710161d9c51d89f30d36089426a872c83eb08141bf8307136e08949ab827913e506ae04384b3002219ec26a847e810f0cd45058395147a011402f806303ea021c16e867714761f9c28a830b047d021e022833514160e5451e81f5010e27fc210837f05fa0184102822513e61d9c97288cf03560b4c33b8a3b0fce14547cb909b08aa0c2c0d6818707c9) (ReplayFast.packedGroup 6 0x128c0218263199b5a549e6491b8e420d4248cc73b0d1f1404666427d8d1e246448d92731172527413e537990da51729bad27328b54dce2ef86590dce17f2242c49f09092486490945aa6e31be43cc536f8062050c198809ea6cf034c28742178662085a2c5c5b90b154c6e153959491f7180435a868e8b1714040c4858b026223e447d886d11724c6c08652b185564ac2085d3e502152c761ce8b1c99f333e467b8372a6c704d4849535d819e532a7e6ce3b1c7a0dca7e4cfc90276054c7e65359a5b610529a5c129024605641da50f38f2a43ca9a4c78d21e51e063c096caa68b19b42ba534389e2023405d4cb58c4232f465a862717954cfe02094e6a67b562409353398b7a260299bd6511fce051c80d53338ca65722998c243216d4cae0c29294916f22dca13531f8126049a98dc00729714c2e98582a905763d5a98bd5eb04aa0dca902c211000e014404f4a4bab822632216c18714950e06298852b1861090e25f85c7240901ce1c0804124ce01cc121842ca627022c0ab8126822304440058280a62307ccb5348638a8605ac43152779a7a34fc381442d818e10b493b530f8b8e5032986c08b02ae02e2985cf5b054a3daa983c3f701814c0e3ca8680a60310dc35652fd887606a297dc43b02453a4e1968e92a5ef0c9c1958232a5eb061494852e78b9a584a970c2632b291c6699587410e3215ea96fc80b136e56e44f952d3908253a2962c0ed25294ac61ce82810016042a952d27b2be9481e194832b052d10660ab9206882710649818412a5371afc332529580824e42947c733041949fe19383290825496e0a681532079481e0459430a40b150cb095201891e2afa8fdc7310e66206a8f9c19b02b20eacaf651e98e3249828dac9950251465642888b92c05460e0cb9430a28f174cb0a50fb9562135c55650f38a92059c2bc49e78686279a4f9c16113e5429e2e3951e9bdf37bc28540c38012030a51ac5b9146903161ce80c4a137092c457507d8b964e1a82fc1770af9407e0bb962c93b3056c4ec4ff982d615f27e2c2652d213e5e22781ca9dc707f40114ea58b76113c0e44e93864e02fa5a5c63316953a3e12b86149c5b05c42be4e278cae0a4270cc2b1053e44a2703c0eb02720282702c5cb0a8624726fac39d2bcd37be26d80ba9bb70d0405e4dd383f60a5a6e7c7f7257d28a609880e706624eea4d0c13113424f145144dbd82e65ac26cac189278e19724f8c0e913e11f0621b87c09af71ec4a219468999312d4663c75f077132c646487029947183424d4c09826226861ce89a0979305d42bb4bbf80660b2cb554b87918a030405d838925352b160fe85e8957306140e44a4b873a043a522c449148927de01a82c713ed291e0ba857a948b0b9c14e831894830574a91433d83f60b1419e823a947f1ec42e4881a947b0c9c1958238947708941c3840b0691273630089cc9473057c0934a358a02162a517c0cf06e528ae15b93f6905f07ec162882e945306245074a2582ee15da50cc2a728b52846010823293130b144c44a0f82624ef2505c39b28ad1aa6073865d10e621bc44793830d511abe9f5815d0a9256a4b8886ae93df27bc33249ff889e16ec0e349f582ca27ce2a4857a93e3050c0e5486b81ce1974096808310d5162e0c4858a93df27bc18e491185960eac0b18cc72d5201ba486c90d122249a444594392cdd27be48788a293cf022c0af962693b705944ecc549024925fe2a7897e93a3553c25a49cd85ce1a3a4e4c43508cd26fe0ae81f89373113c18e49b78a9254924dac5c1135b11340e3486990d226b40a0814f20ad26b643492df1f9926ae4d59145055244aa4d5c2bb054a46024d2c67b095e15d24d0c189021d267e1968329024d266e0fd898c932b154ca53498d852a51fc14849038476240c340498b804204824c4c039068659224c3c4af0d01260639d854092ff022c09449738e4a4b524b8c81f106d25ae3ca817126091bc6018938a86f70dec65844998de212624b4c1332a21258e257947892af04cca8947ab8fbe1eaa1e6c3cd18112556a24964a863f00a418f495182665a4a2afc12b0abd078650d81e08f6b17443da494b804e59b24a3c0292be5250e1de8cc885830ae4160493f85722b12310c62117911cbe070872e927b0d8cb1040df8bae037a49dc3852bb91c2e38595d2927310fcaf4492985422ae22f3c6cd12710a362f3828c8f4f0b343d349258e1a59f2484c4bf2cbd241e162966a920b175cb1a490387ee576247fc1392869100620092fa91c71934b3a48c98caa53c20efc38903bd2136390884c918f034c9b548c58e6e250a461c4ab0cfd23063818345047515c6178818b0ae122fe06781a8917715240ad8578915b10cc17f428d8ebe0a3432c48ab8b66581a0ccc157033207e421881ee91374bf4353486780c655b2432c54310c7172c2bb482f80725a12406c6cf0cfd0c7e192831f01ce027a405c1612625201ea6e82808fff151caa047f98a92059c2bd47a78c9a0ea41494787800e21fc41d80a08ee716e4280858a8ecf13fc2d2474981d207123a3c2cf00dd1d0e44588968e5b159425a472b808253ea387c8d70e051c1617586b30f465a82357d5a902ea00cc04585492b464fac09380bb0af61c8421d88ff07120b1c96a465d825a5462299c2d50d0111863298292887b039c199c12d29f9)) (q (ReplayFast.packedGroup 6 0x37fc6fe925528524bfc4c894ab2c91149e09290952afe149c7c88187035a06948d78175006656a427b92ff132247b45c384d301da08a42be826514ca1c749308bd6aaff3b748f68f91024a42540c38527132212749bcc0272589149e09290951f22061c80c91ed01d204b49bc81c50b5e149a9bcc18726f24062293d01923da03a409290951f22061c0d681a501f2251ca9c852714dd4fe69fc8852aa171a6c90853bb894e52ba092d1ed024a478c2a48061277612d425080432a1647fc329864722fa47f47c884bb1dba57cc80c9425072a46baa85cf91024a478c02191ed0942591c87b96a52a7e238480c88572a16202a9ddd1ed024a478c2608f9123fe127cb5288e110ae51148d742bf8ce654ba092c4a700c2152425e84b51bfe37f415f84950926003c02685e3024a194430842bf857e003c025957f2cc50afe46280610a9212f425a966b02ca129c76e82bf025212f424b96490ebe191c49b83b506ce4f1a15fd64721ee59ac0b28edd02c240642538549097a47b4074812b030a036c2859581007a45049dd85af038a21fc4229307054a0afc8be893723f94eee26d9561097a13642ba8673277559aeb238dff1bfa59aa9f8c0610a9212f425a95b9024e1d7c9f855b9897a023c00c80930a1612529f8c4bd011e01842a484b52b724bf424b85e327e215dc26d954ea7e312f42e993f0ab73023c24a92fd80324bf43d053f18a92520c46293f10af61e8449b95b8811f012c047849501b61e82b35c0610a9212f425a84a72cba174c06a875f024a004c00787a1092a10eca90893701b64fc6a41850b27e215ea092c4a708fe598c39185df2b3103562a48125024e004c00c80d52b01597e249822f2905597625384bd096a15e42bb871f0eaa13bc38185df254201f2b23c54900c237fc6fe85d502b615dcb4584ef0a16591c25e84a7096a124c2f1954eac8f056c8f68f912c8e15248f1807b235e3b7401384a101d64e3c17582e523fe45f4b28c4c12719592625d91fcac8f15242ea857709ee406270cc2b91c3152061629480ac6b1494558562da6b658029d4d6a5275223eab10c5b110230644408441d88821ef2160c2c10839584615882b922b9325617d8439052932466758ce70fc333ac3f047c98f92339c6758c908f931f3c3eb87c9192933b621f82fe8fc31f846764ceb8fce1f4c6754c918f9e1f1c6484ceb8fbe33aab03c7c70fa2322a22ec3650e02142a209c35908ba10e420955f9ad7201d2a7ac2e529ea537a3a4c5b90e91541e0a29506abe713dc35755ed83164a52af5c4a12bd3010cb1e95e7a8da5092a3dc54902c215da1d7c553075d1dcea5c947b0ee52c1658287f8a9a31e24a6855e1ac96538433c857aabbb181ca2855d98bbe17f2a79c54f29e5574e16b94a4aba320dc2a79612ab9f566c25a4a258b8e2892ae3c4f710c5570e007804d291611faab7c19b2c0950de2e894369ac3152c2a684af098e1ec43648d610cfa1a9c3c1956eab83017cafd93d5a7aa5722acfc2d70f163582ac8c5cd2c2951f62e385430f2a05dc2bc4cc987721d846645307804e019a787c1632d612c5e12985e50c252c160bb808b260e26da408c50128fa58021bbc25300450cee1c8871710221d0204ec377013a0cea1e6c13b029a3c3a1e3cb05079a0f1c58783c116210f1e1e983c7162d5636ac6959119121f5c66d55918faa1fac64b558d8fce1f943e78c8c9cfb00e41a1823a9ccf3b6c73381391cf94dd632485e8a6db0db41ad80fc8e9f150ca34936d119516569ba8838874b1d3c1d245918b2a164425a55898bf200f411b55798f123582ab6c13b056a019a7cbc041030e25a40019294913b17047cb487589c6035c04a411190ea227408843eb84be0faaa8fc54f06520cb4a8f43eb80820faaaadc7951c59551e1788db6a893056ca24552d8c8e572271dc2e305ca0bac71d552586c60d5c137952299f30a6c67c55138532535ca89552386560c9c2fc8238aa3f066c094520580124812903c64d240d546694082e71127224c18b5513aa26369c1528db6aa270ac414f8da4aa234b8c67c4e3b86560ca46df92e31c75543668d829f1b7d370e6e182e705d634c2a7ec36105ed53d6ac88314a9e30ca41938b2f1621370e6a782e51b8553b602094de99eb33d4a6ec03d05a60522a6cc2cd29af0cac19495f8a94f0abc14d8db8a9430b1ca4e549f80da2b6a50ccc37143152761b1836106560ca4a3fc28f052a194c17f41b78c9a51fa0d7d49d036e06bc594549d954a06cc52b547f86560ca4a3f5495806e0b540a4547f859e0a52a35c4f728d5269e02f8037134d085e0188216a73b54e44a3849d2739267e1b0836506520cb40909589133d51e632395c682930cac1938148a8e70594a24546b82ea51aa597cb2f07962c5aa33c1672891516607f80b8a8af0b5c037544d810625a2a24c549133d50e605d838901814fdeaa3805a947321f40e243af81160ebc51c53e981b6142a9bcd37910fd4f1e2f18610a7771bac37e84db0bfa11ea138c2712d3211c411b4181811606029cfc49d1321209e0f98826a73b13a4afd5399893a52ba3ffc5450ffd4e46343945a84f3010c13c48978a0258f43d288dd11fa1622413c083073a209c44b96c0a6230a8c988538180564e029c5c08b14714e061319690a6ff180435a84a304c617b4ae18488a6fb) (q (ReplayFast.packedGroup 6 0xcca49fc943127d1f263d187c89f231f4cb03486b807a54923d5c02910d51cbe21087aa8a331cbc28c495582ba255276fc29b2d9d1c4e045937a885700f4a914149807a052204ec71301390e9621583a49c0b152ca8e4e03833e381249cc0cf1271035e06b9526840f00c4103448d898e1232700c0612a4135ee1699676999b00a4aa64b91895e553a55cc75909692246a44926b1f211906a2282eb2a79122e416883e866747bc25291b1172243e43208edf0666406c07c80291f2653a4020883724da53ec62d800d24065644177846d2c8a2a8a199c48b001a19044c891f70666479425e91b1172243e476f82651f26016c4488836891746c476f848b22862ae402ec85104ca0172245cb9121f247bc320899123ee16fc245803708fa13cc19991e5097a46c4950872309d23b7c7018e0104be016c41e88eb0a7613fc24a8493007e3e4c2ee83a10e06219c8bf4ab98c82122c01b847d09e60ccc8f291b125421c8c02f8e031c0250ec2a6955f240651147c94333a3622e4487c848b006e190423e84e91dbe47bc199899123ee16fc132805b106e20f493d939511d658f413c853b0a82003490184ff15710cce02191b1172243e424580370c8211f42748edf23de406c01494e72bd220e441b800d107649b47c9833329be316c84b917f2aae480a5c8c07b0915218e250963c8c83122c6668edf1722003425f886323ee46c413284a723ca127424591ef0b7e016c41f8837107a20b493d939511d609e490191f509fe2ae42a084e92c9617ac32286410d661b142ff82ef0b9a35ea55cc7390e760bbc2e686cd0f62206c2d38445157147d625391e52362099424e8edf00b620dc93d96011f253b7e24591ef01da333603d90f89723127425391e523de58f44708841282e46c2431c4a723ca122c8fe800d10c613d4b25871d214d218e25391e523fa00342a1848b00be12fc25a886323620994021849d1c0638045c884f709de406c9e08029199a480a5c8c4a723ca47f400685430b8e127424585772bca56c40ba90f9212e406ca9c8f92891746c48f78e031c023b7c013957309162e442fd85f3094a09948fa805b1072211403384b9025647dca0e9337094e11cc8f2857723fa171c006533789162e442f985fb1c06380476f8027236255cc13291ef094a47d402d8839108a12e48fb941d00ce04ac41b926d007a11f44c884ef20364cdca1d813525da425c3ab95491f2547d68fa8ede97233b7c5c891f5a3ea218e8f780eb203603b487c899109ee129c43191e523fa00325c8d1b12286097c1708edf2ae647bca0684b923ee264427b849d094e016c8f2826b106e010c5c8927b2a6e134c5c9540da362450c12f82e109163b7cab991ef281a11cc252967ca81b406c1708edf2362450c12f957323de09ac25296bf17222e3c41b84d3094e49ec5c991e50a2657d2245cedf2ae646c48f794b922860b8412f848b287a11ecab0901b093a4794075826b2bd212e453a800d23ee134cb29940c8917122c27a91f4acfb2e3c546936d24f9122e8d894b92286097cab991ef04d612945c78b9509a613542538b931732479430b862b124e010c5cd883724c249ec53a851f091552e6ab98027236247bc7018e0107be504424e84a704ca47944939691008620e441b9203108a49ec2608067297212e400691f72cda13dc2778543285e17149e15573853224fc1608063007a07ecab98481046e08ec1c3872704de0d3412680ab004555ce7c982c10be617ec8d8826523de129449f81fb007a0a640138e031c025874020883724da316cab9920323ca13049c686532cc6137414a87610e0559d624f96daacdf0b94a2d566da4f6090cb01800ca6fb00ac9be5649a4da4a4a0ebc549007613dc40592a903ae4a5aaf2c5432bc955ce938928705c64c8490154ad80921ec426391ff8d5a1a9c17185ff295947f68f795eb2036010c25094b911c2215c7c992912c6606144059096a3eb12e48fb51ed8b9a00328f1cf5b1a7634e4a1d493f927e45fc14f91b0a35f0004a6f517d830e2b9287bc02b04be015a7c8c3eb04be0a6c24e95712b293b76046943a9bff00acab9961c9bfb1bf42fe4c7d85aa19f2006cf91008246bc006917d23da12941d0966c801b003425291ec8a4f0acc10a400dac92149c76e8f9100f643dc8d7800d23ea59b441b926d288a47fc6fe86cd09ae0bbc236844f0b8231f26fed66d107e20b441b85271dba592495095fb0e4617ac8d782651f22017c6ff8dfd0982194c9c684dd2986478cb2f85ff0c0e18fc38186c10eaa47f416795ccacdb149c76e91af04ca01ec87b805b01da47b2b24d1af0a4e3b741328f9100f643dc24e84cb09aa129c8f691e301da5b6c02d91ff106e49b4a6194890ca645f2a8cc6bb2a3155fe353889b281145062ec9614a12b113c17749b98d8a26e280cc02b008603b402c927925c1282e37e86e909f9149e00684b923e9049650d928328790036abf90190a4e43dc0929095005201ec7c891af1dba282c4279445001a47fa505c135108a21b425d806723fa0ac414f914122fa50d41cd88e2801b1304abf9019024a425429390f700f63b747c891af0baa0994006849d09b21b2cb24400d826a010401480832c3a20e441b886d24da537c03a800d286a45f41718a0aacd713dcb23c03b2cc555fe27b852721ee01ec76e816b0baa) (ReplayFast.packedGroup 6 0x19403e85d51ef637246e384bd094e59ac8018429001a477c83f80610a92056cad984b525da56e42778b9111ae5822214c065094e12f403e85d51b92371c8b482ef0ea61be437386f709760ccca5b877d0e7e10a4960516992124dea3a9d66b2006371c6e4806500fa129c25e8c2d0ea641fc09a8083235603ac2a185d51ef60bbca4781cf03c607742d2850522d2558497c90a6a2d3009c6e48dc709d213d42b980a10e064b4442c88d72abe49b48b494852365523e2ea92ed0aee4be427a847f0f32004433447538a8617540ad95b3033653cc97684f52b365b143a987f30f3151a625c8ec6a87f01041f2540da81a129c8d4540d8b6a46acb38818b1ef54ffeb0094ad09fe12bca3453b1a3564ffc8d484a127614ffe2e3803726ae06b42a18dc91b8e598cb35965d09d2400c0b28f7b128e41fa9d8c0430b8e150c9d88ec71ef6090c41b94e720062f2627b8bc8a763010c9ab85c7097e37246e3802723561b8c41b927b0a8612d425d8487066613fca3c959b0c96565caa553a9848620da9bdc4bb06654d3e00690e32356210402084a1269b5094ae39002a6771284021886311c2210442b9291284a58cc0c29003101641fa99bc65d20fd4bf631188248bef018c32682c911c607ec33e867f0bee17c452587570e06154425a51ff809247fa975c73f14361c5433d52e1831655723bbc2250eed0926124802286070c0c92e943f08a54b3e0e5887f11e61582961d531118a14242708128a56f1d643dd526b84960bfa884d43b180e1c0c393823a82f7442482a817b1e691c661c887188527193414942198056014a109c219000a084a932c7611319476613182652265474e85b818b1e75472e17893a8a033127c80c51c189f6592a8d8c6e7256d45d62f08202a2771bf437b8554a033098c80c50f180564b8284bc33327fe416249dc93b017d337e3118bee97db425c66f8bed0c322fc266fc6330c4e337a84bc6390c3e18ac5f5508d897a12d2248c8c50046124406e850e8bcb094c2f28202874705cc1d1501186ce4cea7c4c1912591224601588909be31aec9d84515aad6545a06ac4b7223d023e8d8808f2022472c6f8807b21e203b48ba91d30b7e03548ec84bf0a2a3e2484b913b034242340998957030e000c0e2888329d506860ae854f2b4629040d08f0f275655ea84bcdf11f12023c80891cb00f643c4102802b29d620dc93d9097024a09ac13191c0a12f023c8088df122ea474c06a91d9097e57ec95084f309f6425a8e0cdf11f1201ec878917523a6472c2df84a709a613548e08be517c6187cb065203a95e0b542fc949309aa47f627984fb299945d6047901101aa476428a9174a3ef55acada51f5aad619bc25a46698cd212d26f8cdf11da901ce0398054a3bb1ab435382570c2545d62a192ff09ee12fc51290a7096a1c743aa866d0f3137c606a91d9011e404428a84bb097247748e984f725fe150c25f94a9214d0356047901101aa47046f88ed5097259ac8e94df1811e404403d90f101aa470425e857f094e59ac8e585db09b24a848e984b71f124774a998675025653826f6c4f725fe05d42fa85ef283a5782598c03b2a8211fa06acf8901aa3b5403d90f103164bcc42888b910c6472a06ad1cb01aa43c42f1c027288d03569a791cb011e40446f685151be213dc4c892ff02d617542be94290aee12743aa854501aa010ca1d88e12276210494540d5ac063e22047c08f166245d48e991f5239613bc04780d50baa3e246f685151be247dc8ec95eb23be470484684bd0a92056cb4584b51722142c2f18492a3ef45d48e991f51bda14546f884bf0a8612d4acd934ca3eb023c06a917523a617547c485152bf611ecad98ed5211a477c8ec84bf0a86429c25a866d0e3a1d5497551dfa98e4994b195175811e12e459840d5811e0354598c07b1da9035624e8515094e472c8e080432bd650948ec883724f612e413c91d323be54b49a6408fa1e200a4047849d094e135426984cb2396470437195eb2a7e3e2441b91d923be584c25794c2811f43c404780e723a6051404b8515239603e42758f892a66251c8ec908d097e153c25a84b723ba53dc32691df05f645d425282f11539023e03e8b3121e200dc7c491cb005247d423e84e9128e42340b291ef23b2511c8e084bd011e035497e9580a3eb010424e84a729ce470441b95eb048647628f7c5c723cb12fc26c4b31a1e2025c6f685151be2133c26a91b116624a8423d8ed509de13d40a080e701f229642b484b5299e4d32598c4d709aa133c6f68df1166257ec76a84bb2cce4772598cded0a2a37c427784f5239647948ef93c1096a57242a4856923b242342dc812d166147966f68df10a2a13bc27a8f930d0a1b428d8c4a5239545fe04181370141450e326899aa1f3137c26e812687470b5c1d150979bda37c487c956b212d43e66f685151be212d4a679097896e47723bbc3870e951856247861506da4daa3bac7750daa1dda22dc327070e0dca22bc441291d0d4e22d835308ad33ae67583330ed247aa675c76b0eda4892616c07d1857175426c4a2d895212ac3b14a15945a28742928a14945b14e42918a2c96ef4b3c9614b7396e630ac5ba858718652dce6168b730b022dda616c5830b0a30b2673c7c919ce33ac649501b86b60db407f4a9986662a641608ec69f2717bca5b4943896e)))) (q (q (ReplayFast.packedGroup 6 0x1bb43a08ba918b2189c62b45a1a97e30dca4243c9804e3f1213fc5a11a6a01041e4861b1bc612ec67e861d0c6236dc03a884f24e6516c13f84b71b4e3764b6994731b8e0e746b7461d8b42186c6f184bb19fa528437f86ed06c60d944d391a9009d186e1e4836306c20bfc37683570d9e481c37a861c8b432ecc51e836306c20f2417f86fb0dda0d5c2d086251a9a1b3c90382650f7a1d046a986311762186c5d784d10fa22e9a312c5a117660d8c1b083c905fe1acc376835706ca0994020876b1f9a1b3c903861d8e8218c426a861a8b430f2435985a1166a0994020876b100516865d983c90cb61b4451e836306c20bfc35986fb0e020d941948327178208142d094a1006a18c497b89a705a200fc02784a717fe478c1328bab174a2e7c5d0862507960efc30e8bae97ff0994afc4bc18cb61bb437f85fd09aa4a825d9c3c90de92cd625d8cee95c7379c3008dca8c63370c6f395471a69186e318861b17f6314c33a86191899186e30d8625180619d462c4631989e2ffc62e86750c62315a51ec35706c609ba42cc8cf06a5200e25d8d1e8ed70bacafc461d901e200c5e043c98d9628f437f86ed06c60d5c195832907921b346f1826f0e8209943b585fd10b24b8c34d84d50c3921666d886ed0dfe17f46df802b1bc609941b1836105ee353471d83eb175218c45d7476b9c7e378c1b1836106ae0cac1938035272e08cc6df82d105ee353417284690666112c5d143c9947a1acc37f86ed0d9a01ec26a8859166a0d5c1b0846f06c609bc37d86ed06560ca41938205006a52842d0823300da0b443cc83c905de368c132844917650f261b2832d06520d84571832722d235cc3b594f118ea0f246344d738df61c046dc91e31b1e59a46b951698896113c6c7485986ae0d8423786ed06c609bc37d832b06ca0ca4193832d011e362c8b48035046601b41688ae310b21e646b78131089a53c28d4c5fd22fb129c95051698dfe1bb459ac5fd254128f636586b3147a2cd46a682651c760104afc4b3586c60d841ab832b06ca0ca425d8cef00820994afc82e305ca544251ec6cb1433378c4e7c4bb19f9168601a8a3c8a230b9450c948881b7168422180db0f7e1be428845158bea145231bc63715fa2cdc31d8b528c6f273c578863715f5273e31e86391669272e4e589cf0a52275a896c6672bb13f262a7938a9dab01bc03e4b559572168a59ecb3d168615645aa4eb79daa1da47684ea18de613f2733c13322f9339609c8e7a96ef2ddc1598ce4831f40e40c790b099c333840ff8255051d1f2e3ee87cb187d3866b088efd05663aaa672c2a11d4133860ff8ce10529338e25d915c99c312cc01140958a92151404a4cdf9c322dda65ac4b10af5328e808846e97e3098c7514bef97de04f409c8e7497df3c0409a903c97db39acb708ef096b312cc1244b1f8fba1f2c5ac4ae9963e2ba25f5c3331da20a747604b5b85720a8475b4b51896215da5a7cb4f0666052c09f9058969f0ccc889813121612d260fe8702968f02840a9813f1cf52d0629487dd24512cfea05800c96671f445ad4b23968a2d1c3e38b488c6b01342628ca28c5318d43148fc9029e4d8a314c6351ccd18863148cb50c42189431e8bf095f32c8c5998af90c3e2bea599c639169d2c8e57e8b530c462d4258fcb1f0c4a18f457c4b1f95e2189c5994629996a1884672862917e92c6e57181a295d32cdc57e862916a118d631a8ae91cba04fc7364ae9826e4c8a31ac14d1f91187630e8ae90c3618d43188bf295d32ba4312862917dd2ba65f5863d19c12b9658d8b1f0fa22c8a571d33d024116165f6924f19c6337c67045818b02161459f8587169116162c28583168116065728ae30b022ba2871c48f0a190926126824899db092c676500387264aacb2b430388460c0a703c02909d6381a7bdc73b17993726b0988369473061c5268a388e9349a443e87488d4712bc2d689450d4611042e687bc9533194425a40a1814246b442c9468948f56bc54b48599ef6010403d90e310b24a84afd8723014246b454c91a9097a46ac07684a51f2e41fc6e486fd09b613cc249849520060964a83948b001a53dc52385fc9b9302848d6807b21c62a648d491ab01da3dec2528f9720fe12f442c92a12bf61c8c02f8dc91b8e3b1c27f943f001a53cc52385152bb13b1e24984950bba0964381948b0aa61944a154a99953212848d54a99a3563dec03d90e310b257ec27480a1235a03b42df95651f2e003483f84bf0a9e291c896802b0dc64a5441b883d030a584c47595a30b9a150407c810105de51c487d87db1569291e42c80a1235a52bc4a1485980be02848d6849d23563dec020807b0996134c25390e323525034076800d1f2e41fc2a79613106e539c9459003034244b23c3d59b268a592a3a9c54300be05d497f84f72bc215dc52385c90eaa5082050c0a11d8e01ec7bd90e31b92371c9d891ab001a4ceca99872b235204ac42784a72cd64fc44369337200510a60c595090f0e1d22050c0651ef601f402081ad085246a43a9907f014212748d5933b2cda003441b934c8143009c03289912006020c09a91df001a4d3c2a184bf23de245435980a108fa429c23d8011007a1d9433485eb1532199419940a189d246ac07584a1014259b442c4753a35217542a4815b2d1656cc8d584ef26761434aff800c8853) (q (ReplayFast.packedGroup 6 0xad415885f90029225e436810e875312fc2a584b4802b535c6c290c50bde17d400a9651283a225a00acf410c9a434400a921115be431c25e84a7092e5a7c026829507520bfa56fd6db093e432200acf4121a20bac6c294d70c9a018c20d82932cf2006c00a8471075a19ccaa08adf211a12d486384bf0c0243340d2819116f52b7e25484e109ba126c23e90c7093a5b6a3c7c29f0ed60ac42fc90c08ed70ad414f82b105321dac3c784b921b528be2a786728f1f0a64158829f056a1dac3c788978972432a3c7c29905620ad414f876b0f1e221eb4089028f1f12e487a476b8ed6193434093030f1e431401e92ff03f65624410d49904751dae6c390c121aa362444b46738ce64164827876b057239dc14c8037056e4144a5288868ce7413c1328a2f209a018c3b582991ada35ac3268903209609ac15882af1cee414401b8b970ce619fc41083ad2a82135426795fb09ba12d2410c76b053228bc826864d209e0994481826b20960ac473b8037172e19cc33f829509aa1b2c267905b2d3e2082339c76b209e0a64517904d1206412c15790510ce61e2c82e86c515bd2e5e326847f09aa19f2481c64d11c607ec2fc803d120528be827876b0542416414f8e77053a41441d18fc300520a6c8258f2904ca2e5c51793bb20a52e5e827876b0536412c150939920b12d8e39d8cbc96bf1aec13296bc945f58749a98a2e923316dc48c4ae389de3e4a3b5c07d209e35b46b58ae320a61dac24e905504ca010c79496db20b613045af90590d96191ca61883725165afc82592031f852d7e82796db20b6010c13286c12bf20b8c172904d274e194c82595750bda4a2c0f88839107e0a44487888911520b2c332821316be0c7256fd05520ba286c53ec73b17e91dae7948a7d254257ec3b58ade96bf0f5c8284a7da09e099453e4b3586b20bfa53ed2a115c6414c82784a3008629f436086bb20b2416ca5786470982412c94586e11e512b8e01b904f094e598c9508f2904ca41542528adf0ed629f43609059295e412c135802b07d62e3c167904c8ed7010482782650d661b343b5905a95bf4154252904f04ca4174941873b179a08a46114a7d984208a45e5460d809a183424b4a3d8d961ab2490c60105ce248213ec60105ce09f2517d04f291249c4943904d05c64e9c82d4a1989ba13f24e7d35300e9224e4498ede937b0104b0e935318b5269e35b96bc81f7033407d499f81d62ac2491c56f0ad215cc9e94897a926566c9814887896e415a302c4f50c0920869c090529007598c00784948e8b010c3a0c6e100ad1c4601d84811c0a145237dc263219d1bd626386c9275d1b1e1bf863183625752316c7610236577a312c43f28c9188621f8a2e8c3b15342d1461b8726595c30bc36d04dd089e08a87448437077480196570436089c066456581ba58c2299c3fd2aed1326a6d85f92926566c2b98532882b00cc3a342ad8b6e0ab217cc08312ad0ab6250889684ff5ad40e242778f624eb2107d46110f903de1078db701ee369c1ab836304de18741b08365065234d413b82d100f601b46e38d8b133e35bc0d1818702622b7a13bc0f71b4e21ac50c42698d7e023a107c0f71b4e21ac1ab836304de18746f182c7139d082e3e48c91193103de1b1820506ae099c07b81490dfe1bb4380836504c6082c2fe86790cde083c25392e908e637449c9850d1b962f5c2648269011e1cec4de8bf317ba2b8c28086a70b22377a134cdd106ae0d942ec85cd1b1603fc6ef80ed0a0229f2107c6ed0dfe17f432d836306ae099c0a48329064e083c31086f50d0a37442528bb517722f2c5e78bcd0e221d341e587db0d8e1dc447b8922841f1bb463b420b86c608141ab826702921bb410593930c59082e0a486ff0dda0d8c1ab84a72726184c2c240f7840a1bfc376836306ae09a407b8de30bfa17b4131820b172903de10280f719fa544c1ab836304d2052437f82631352083c26086472b9a12d413b8b970c26129c26c85650972376213bc14917321bb41ab861f27262e6a107c20501ee33f4a8994d71b6e0d5c1b1826904c6083c2f590f1110e20840a48b990dea379c9c88b96841f05245cc83630cfa2e5432393c70c2e2e5a07bc357040a0d8c134826301ee35bca6b8db706c60d841b2832900f6362c69a82f70346061c5af8b5d04ee2d8a07bc26329ae36dc1ab820506c609a41b294e100f6058c0ae8d8b01ee371c6ab80e7054629d2105c2a70c49052613f8299041e082c0a49512841f082c13f8299041e378c1568624841f082c032827f05320ae4a4e950c8417082c10782f904fe0a641b1835704de1874a4e8da485f3105413f829906c60d5c15082f91b4d105613f829906c60d5c6d882f984de1872107c20b04fe105430d829d05f2083c681461b84fe0a64a6b8da5292a33da20accfd292a369a17cc20b19ea083e1ab86ed0d9e1d041b086cb04fe0a64a6b836305f209bca4a8db31b6a09941738baf0e7636aa105c27f05321beca6b820b04fe529c6e382a31b6d082e13f82990df6535c107807b0415083e13f836306c20d5c1b28cf919f9082e1ab86fb0d9e0d84365827f0532535c1b182f90dea08141348329064e11bc20a86730c620c9c30d820b041e2e7a37dc27f05321bec6f1829b293a36fa37dc27f05320a9c1598625a93a36da30ec32b064e00f4119461b86ae) (ReplayFast.packedGroup 6 0x1bce16293208a7b35f46bc90910de604221f5c18f029e050409a8673029a04ac1f5810900c6193484894d9059a1e5498192ed0bea12a42a28d7d1f25104e32682cd2dd90fae09a818f20ce063c0a78141026a19cc016841321060fac83a44138a7a104c25190808827127403284130d6630b426090750b4242aa209c25f0826128c839453d893a175425e84d90d66420c12f907508270ac41728894831f053c0a081350ce60534095818f0826240c01684a50a7a418c83883eb014114f6075802d29d220f44758a470a7a12ec835907907d6422229ec4a70baa12f426c8149175e1e544b592ed1c5a09ac2a2854709d2550423f800f092a13fc925853d14f618cc5574a4781d600b4a7485d5012e2ecc3ca896b148e4bb471684a90a8a151c27a84d90a121b3c39f851b03d2077c20b83bb06d20d6407e4a478baa1e549768e2d095e11cc26a867a920703ac01689030bf252bc24e84a729d220dc523879505a6261c9764a47a11e57ac121800c92074dec04b80651206300c5d84903897a129c6168149175e00f42ea84bd094e598ca088bc109de17cc258878125d91bce3ca8d7b095e4bb2209c12b012e053409a802d028219cc0a780eb031e104c4818a4703f6018c2ea803d0de62fcc25484ab28524bb42778c0317fe504424e938f05c62a5c162907e98070104075802d17664dda5ffc5f301ee1e040504bf3812e063c0318413025604d401681410ce6053c0758903148e17545e0849d176653a2379c37106de1bcc5eec04f28952f06a17803d2822136423e85f3029213bc4e8873706e20d7c39880fd0a352746a0e89d0948f018c2ea8065097a129ca08803d285e30b42f98a4702922ebca0e8b9121192ebe39b87350925240e16489028827053c095814d026a0504339818f005a025c0328baf1782175425e864d00c642342538c2d0d3a0524b4f8413213202848318bcb894a2632209c5470a8a1e54166898708365504209836f05fd2f062ea80eb094a53a441b926d178257ac12192711afe00341718795059a106c9768e2d09ea58ba5e0cd75211e35dc3ca8bb9859a2ed697687ff8ffe261a5d7c135029e063c02080eb005a2ebc5d88bb300a6509412f84a120c92ece41b84bb21421284af59330976312ec8444baf826a0504339814f031e12f42ea80eb094e136435984bb211241ac158825f2d7a42ec8a39651217a09ac2a1873b254616dc85b4bababce09e20c7c18f026a3cba5d4c73b0b6e14fa0c7c14f028204d4339814d0256063c2ea8265094a3cc46938d2512d61e5479c92ed2bd612bc2a285471e6635ecaa084a704d619ec5e286cf0b6e3cfa0c7c13509763cea0a7c141026a19cc0a7809700ca063c85280eb210a3cdc02082652d7e129441b926d18b642cc26086cb0c8e530c84e84a709b252bc0f5826b14f5063e25d818e9743336c66e87df19192e7e3038ac4973750749e84b97a7065afa5bdd02d027a3f2a5acc35d06b206a259acb3518321f1c60b4b358fa61f3461e4b059882306c3ef8c3e95bf00ec27b8b04949755aca3c4a2d85965292410c2c703f620844fb4a13ad1a19ca4e7c2d31cf9269e808941a931b097c01589bc91ff1d5498c48c186ce0d64137459d8b3a4fa241ac43503510976394825d106a23341328458913f112c157831890eb191c36592ea8b33150c2cc485b81d215023c7c0831c0d19fe2a781228a5b13a4296465785660282312c2b304be269a271ca4b0cfd126e0ae841484cf092c133444183b201f21d2cccb2c650d16080964a85eb092c59a826e858700f4a1d88c0849f15343d78a2d0b51005600a8e9d0532093c199829d21be0abc86782c3006a01bc7a883451fce00a4132961d106e49b4a22911d0ca64e9c17a9650868b00d4037815d1ea20b0c0fd805f068a4fd44c687612ca2423488e96db22050d166cd8d9d0ca6195432b911d2db6440cad39662867b58cc0c880832aa1093e7a8824f05871294885424f849e437c1728299002a3a7414d90cf006a01bc0b980411fce00a4132828f939e5872127c0151d3a0a6412789110ce6433c5df8fe729c205e48898f5104be0104885808301d6381c42d8218849f09cc1de80151d3a0a6410282c3113e22f4b699113122219cc127833d06b20994147839b068a2efc7f3434591fe21bc9c196bf22150a3e12781fb28fd093e3b581fb006a2444339836d06ce093c14a828f19c212ac171824b00fe01bc7a881a3105e04ac9a888750d464462127c39b2da6444c01a89110ce6017ca708bbf07ea3f9c9cb88ff04b6092c126824f049221bc9d2887500524e0c255849b104a440a19ec33d006a53841fa826f272d0cf6b69911303f600d4488867304e60ef402f8d9b1b3a0a5414784ab095e194c171862500de447409581731fce020c7a882ff26a2110488c85ad10ea008c01f8c5b109e2154436891f11fe0e9435d8690802b0ae400a8299053e437c15a83330562433c56f878f22060cf43298344867b2a5c01e833d2d5e284a1a2cd9b1b3a00f432a84ab0ed607ec19e8a13047609bc926834516b2093438184e309352b7e14f82b9002a437c15a83330562433c3b580631b36367414c803d28761e3c8818a47897a129cb3184db09ba137c2499651211a07d49e3478f804e3f14a07911d106e194c9368a471ea11dae32b83ad2901005614c878f0ed6))) (q (ReplayFast.packedGroup 6 0x330c641809d18da01441c480b1184a02ac1de95631966031c66283dd167602b451d80b6818f0e241de956319661ddc05bc63317a102ae0588c25013a31b40288389198602ac3bb840d06f22f42055c0b1184a330c04e8c6d015624b447b8c8319561fa466288170e0e0bbc1f9840b18f22cec2ae81aa81630144661809d18da02ac49a92f1125a23dc43b892b117a320c65587e906fe02c405b8cc5102e1c1c17780c716760fd463c84210e9a4b1c22982a10ee1031e0df855d06a61dd418682b90cc62f440aa8bc1196502de0588389064e213459d81bf0c6211541a98b81084610841868c5518f22f4431083f703a63642058c3db07b233144268b3a80a3330c04e8c6d015624d49788c8319561fa41bf80b117a202dc0288c25061a0f049298b8080a302dc0588bd11956320c55b81c1198614dc04e8c6d015624cc41887e901a6023c22383010626315465f8051018e2e040788c79078a331433b80c881e308fc1138cc507ba2cea028cc5505320dfc078802904ba01441918321064a20ac63c9289050a09ec6e240d3816e02c45e88cab19062adc0e08cc3013a31b4055893525e21fa41bf881b102e19dc06484590846108428140c9877a0c0462a823f18f20f0c59d806d05c208b41bb40b781622f446558c83156e0704661809d18da02ac49a92f10fd20dfc22a8353084610841868c5518f230941f9823f102e0bba058ccab19062adc0e08cc3013a31b4055893525e224cc41887e906fe0e1c0588225184a02dc22a84232d5e315205bc37f077a0f6c1ec83c1198a2cec5c08721018e2fb41a640b1813a31b41c38cab19062adc0e08cc30a6e02ac49a92f10fd20dfc05883bd06924b543a58727198a205c64e855916823fe488740b188aa108c1338c548157320c65587e906fe28843858c9d01622adc29b81c10e7a1c2465980c917a20d3c1c3822b015602dc065c24904d903261bf873d0e1232cc3838cc50db21b5439383270e5218e43138cbf19761cd4a8585dd18aa0afc211830706f608b422c80c9184a233465288bd09b6497449787028163320c1bf8cab0fd21c2c64e872714420e240ef810701660ef40588bd10c662fcc6598c25044608c418680d30a3a03ec65281d303ba136c95d80cb260a13f2069c63319660ef41bf873d0c721b543838627197e331465d83f72a1631e41818c548163320c1bf87e90e163274059834f19661c2439e851d24ae329204eccc3190632ac3f4837f022a02743858c9c813b330c6558c830fd20454217851d194a1cdc10d8ab7013a1c341bf84db2576231c26180b101a62f4492b8097015e0ce459d92e5037e2162069ccc30e1a0dfc51086c70c72189c6598cbf19761c8c2ee81492a161c0c62a854d11ca23449a38337040a44b425a40b19986320c655821b156e1fa408a842f0a3a3294069809d0e1a0dfc08b92e51066233c4a080b1035a06fc2df8b3b015e06ecb2b8cc5102e2f440d582ef061a31e41fc8c24822f0cdc19c8261012e495c5e840b19906086c55b809d0fd20dfcaea84551702107c211842118aa31e419481d301620d6c1c982f717a20a141868c24822b330c6418cab04362adc04e870d0fd20dfc496893525ca4bc419b8339012e045459d81bf0c620d4c22a8b81083e108c2108c5518f2033c0e9965712722f440d18313041232fc612828505f61a5ca294115926a4bc4661821b156e02743f4837f022e494c1a98453122e2e040d6841f0229045e661837f0e1a027449692e50672025c19b8205126a4bc410d8ab70fd228840e681ad03722e0430d80cf17a20c4c18386c7041232fc62a8cb3184a10fc49c867500da068c25f82dd022e58da0e6d5d508aa2e0420f8421039a04560678c79022a068a10dc09d0e1a1fa41bf855b038224b449a92e525e20cdc1a9820504be09ac5e8409d8fd20dfc51083bd07a60f541eb83bf184a2cec6628c79047e1d5c6568c55170206ec496893525ca4bc4929830706162f4465f806d0cee0b841028925012e086c55b809d193a2ffe2b992b28377156c385842f156e327428e80af0ae61c7c0dd4bf38e1618cc64e8cb3045a077a1e0c3db078233125f6c097016a03c42988c9c9783025c1a7492f8eae31e21e0c3c107b231e459d8115087614ca3bbc40d0eed089e1fc822686030c041838c2519060ffc1c28379aac60dde3198cb2837713f426d8ca481630de4510842f0e1614dc28e8c9d156e32940dd88c70e6e034c26d80b1015254041b98377196d239621184528d8f18cc661450398f208fc62a40cb8e3e03dc59d84450b5e06b45c081ef1782329406592611985032e06585830fd21b1c1bf851d11a224bc472850297831c7c5108737118e4aec26d84c3270e1d5427e8b31012e02cc3cb8c6d0f8a0dd41a9926111a2330c9a39334844f0a1411346d78a8615e2281c5030dae1cf25d9c0412d752dee5f6814f16f52ec62bc810093934da44e442578d4e095c356470f90ce1c3a5bbd36927252d2627884f927852cd6367867c960b010c0758058955f12dc87648d9955e337c76088d91d5d2abe66f8b76948f2cd45824621849618824e7c2d30d05240e97f92a9285e492244ac5470eaa15ea29ec77f0f22524c2fc84f31692273a122c5d704890fae50d92830901063e2319436829f04d40c78f35026a04ac0a681410ce6053c0c7853d07d5) (q (ReplayFast.packedGroup 6 0x334c2698cbc99bb0184aa248778d8a21da66dc8db11012fce13280a097b314045ec4181807202fc0c08bf295fb49e410c4af795f62bdc3158afc9997094c3554cc584ca2fc2661c35706c609bc97b445b88b608ea65fc36725d2226a65dc5f9186932de7248e4b053a3932659c895180d32b632382d303ed329646495a6939f17e44e74ca3a6a649c264ed515103502ce05982389933054c0504c91829a053cb6183328a7b524c27d84f3299e17e429e4c8d856a0a7c8c049cf8f2a273a641c4f92a5531e632386c90d4d31de0fd876b13123b740114ab98d922ae2636d613106e4fb2634d42f007a1204562959898bb1edc8ff4c5989de524a325c64b2ad1315e3248ac498ab1384284485b89d6216a627c73b0c85313632682cd2cf131062398574987f131c2d684af0d6130f646588a7030a13fcb169290987715249c64c39abd6397261bc331029a028a47bc08311ed2cee76c8b3b1d7530ce41b94248deb191c37a41298aa604a2246c04924da49ec03a848d252130c6b1a8cbc932705942a490f30af219c44c996089853039c53ec0292bd90ec64888a7c82530ec40944c218a86131c96593d4983752ec41f427784ba09da60cc4c7271a194c473426d80620544157833104da0abc198944e982f1c94b2548f7809223da601cf6527563dd233fc67f211128f651e906097e7376cabe48cd898e23325f6d68b08310976263825c97831dbc1774b818ca6241a5adc65329592d661998b418296112445a41a386e20dac0d192d6841315241044b3b8c9a0b34981420982ce0822597ca2d00192c860738f1c9637131c2a192cb00be57240ba8b492b592ae6323949a953311241bf49f1889227c2547d2cb2b351136499808f089a0282094d29124e20614171812900424b8a1a4c385069129f6aab800c947b3facad291348cff022c33f91d49477194c2638867251a12d2514c0cf29c1085e0058216944b3fcc83595a522c1288604589f38e2638024dad64b238233fa4c5c2e72ab12506015944692730cc405149358c9a0b3c33e492f925e48da499c449212924be0c281872b4a42ca496ca2f2c2514f6169853d0d0112360c282e3091924ae9758a7c924b0a8ca20491784a6184a47bcccb2945044e17281128713059404995ba84f70e242bb4113873a0644a6a884f10da49cc089800b04f523b621f936105fd239e93282948503517c087410b82160a0242cc5ed04c221621dcc76107712396130945489c7193427147358e6a4a3a19ec13706792346420969c919f10dc3fb95ca919b1ec40aa48bd8a8a13bcb3048a78a8656aa449d5a909ee05d4ac392fe910f0a8400a487788960c72234d43527ca11a242cc66504260f5c18e484d8806435a419c2e704be0a6c4494831811600ec01144578d4a115a415c15703f1086e25085b10a0213ac075821a904f23b445341b98c9a0a5a0dac649096906be0d781b9036a06c452f47e180c2154caaf47d78e464fca320c1752b52017c2a480ce869718ac2a040cf811600cc52081230e2606a45ac80cf28c60364a6980b928660d2a053c6b70c81028e053800301451f5627b930e8b2f05842a4808b2c121c4c40580331c0215e42cb81db0f9f2d649ae81a88eef4b7c3ca89f28eeb1d74a9688d48ee313bc2bb425384a60964011474fa8122ae43df474d896e3b323a2c063097e171c25a88d725962e4239ec4b9239d1c861d5815913160a5a386c4bd094e1254ae184928e17514423f4709897644da383d30f097e08aa378c26504c644d21fbc3f7081a0a5236cc4631039195e0138744857b0af432b46d5ac8259321f2c50107c91b1e885922b03163ea2354c19125290f9602483e48d3b1a748e786bb24751a7636086b523a11a5e1ae93dc8c67442c07390308c633f847e58131202918b60a181311f9d18860988fd28c3b058ca2b461b9ce2398c1508e648c2f0c2c472460f8ea21c54a43460d856e00522cec35f06d6119a2ccc9ab1d620a8c761455d886a033c58d455ba2ae18048a4455988620ed2281c35d0c2d132617d843911c51316125901105fd11be25795bc841319341044469853a37d2122c171048911662e4859888ab5254264445380be244a223c2b716b510be2518df087831f5c1e044238a862892210c2d3110d107e260869c88170fbc31643f989c216721edc4c50c190f6621b8dce87ab00a43544099911602621e9c00124090f0e151882687831acc3f04393828a53e21c4c5c90e9d0e1e0158a2886ff04b46ca437b829626d21bcc2af0de10dde0c8867286a70d74234434f83da11ba19cc43326010cde22192be864b21b493992b086474d6c9494321804e4e3a181c38d19450c0639a836b06de1ccc17b86b084db002c108426784ca26f212ec54d153109261ae8dea84632cbc1df83d7164103f61b2835701f908ae2a184f509de1c3a113c6eb26e1088e30e819d26d5086e29d92a511cd08261d582cd2bed077e32384c114790736a8193bc8383142ca79850c8377183c0d5c4c102ab095c97486a6822f3c6c13c8f24822b045408b8c330f9e30c208bc7d50fca30fa08acc3918761f4461741078896595207dca4b08fd02de20880b681e3218c25092d311c1034e16c864d0cf503263a887150fe21e62063c14f19ca3b3205bc57328e102c60f493a081572a3c295853718510276505945080a3) (ReplayFast.packedGroup 6 0x4b821c1c3831ded084e2f682129bdf12ec8e74ded89ee3fe26f5c85725e90de62f68378952f12dc775444785322a5c22342b9856a0ae41994de789b615d204fc331029a027a6e7cdcf1ce9378e9fd8f8e97d712ec90a463585ca0bac7614447888e24fc5f541f58c6a23140fa4ddf83ca309a6edc2b5005a0534b6f4ac385d60b948c545238e763bd2290cac30a4614826ecc2e505d6466a6e8c51f0a6a58026e7d61b1d15372e25c91d09b8f2d5ca944a2980be28a26e2d3c524e9370e0768db7a1ce039c8034ce9894657d2673d25919f53366360831c993b04c464e4cd7826216e464ec87d141d15662ac8c9c90b31b0442c436386ca0d8cb0f4cb3893a4b22657c493045e23146f74cab825a4d4264cd26d29d9315e27b8c56992f03ac7f349f19f323c6c4f88f8a90b30adc42c4c938dca3a82647c5ed1ec12fb61ad82fe8a4f09842f685268e271c4c5f64a2982ba26545144c8981ce0dfa5cbc265172e4c1a635c06318d5321e14f96b298ff0b9463b4245995e118c2eb91fb048931de1328c1b2d7d309e4628c27018131ae01e8c7698cf12942014c658bfe31a236cc5d70f1a1b62631c6eb1bf9315ea17964b0be6507401b805f02ea2e1ca588cb28a4314845694485ab8a1212617d353284911ae0a1846a984f4aec05c40c381c2030a561cca1158614e46674b9fa7822e7a60cc187141d2fbe15b800c976704043eb42458f1a50bc01e8463048a24142eb85470a8a507440e943b03fa0e7c9568238935b09945d940df81be4e323cfc79f256650b24d5d59b1349034e069868292e717d433d48738bf225ca3f4c1ed041504de01581368b3316644d58ee08fb32ebc708413d8fb204f473947d9829e3bfc09c8e888fa7062c395950313590f4e95b87bb0eb612d21e1c4b922290e0e75d8edf1d5104de19882a307860e7409b943510e60f4c4374381a91a0e0c14940ab81560e023e8d58d0fa61f443f487d919d11f463e9958d19261f446474ba1a6da4a9a0acc159263d04f681d813d1fa5079e2ba81e70af52d5e5db84c9899249aa5a9cdb727724ad2120ccc704812d2e254957e90b716fc42d49cd8d7627323a2d55718310e262a283888abb150c3a241d583aa15722ccc3bd0b3128e60978a3884fb0a8413e4821853620823e3c3290f8d266e257899a968b1ccc5a549938c9a264a29ed4dd0a791f5e39b87d691cf12bc473438d871a09ba351c4a10d451dd64588774906301844184b43884251d2048c54b01212ce62f88c56966701847634b05807a4422490ce8f2d3506ee2ee81ba84fb1adc13e48218d7624823c3c4af0f0d1cd601a88208d4700a458241a180c20682283c4ab0d450dbe1b7836b05ee1cd2048c0910a0d2cae37486f70f350d7e1af836f04dd2c8e92384e696333b2464c91b8962b2c540508ed7053e45da58acb15053a0ad475c4b159d920aa48b547c78ec21394381405180a21f1c7c88c7e8f8f32ac65487c7194d2c4e65f874f02a92c4609d8a32961f017c0318ec505ca396a356ce81026e39aa19cc3390d590e065488381184d1f9e6438c2f061a2f8a3f2c7e70fca2d4c3f48b2a8fcb1fac3f247e7968a2d0c3f38b28961b2fbc519ce8b029e3f52511c265051d266e1dc8761133528460098a1087830f0417743e18a9e16b21e2c3c507c2318c1e88c6a92c325845958afb060e2c324b0c96106160c24577496195d60c4c5844241aa2a090495a43c596722c641e58b12846308c45878b15078a2c42298ca23146614c44b04b1f96462c7c5998b568f9b2e847c88cd90f9a3222501ca010c56280a5a6cb4d07ae0f2c6394b4d98ca0f14633462f8c5e18ac5f246ad84ae0bdc3564443888610fc35647db85de054e0a987db1e01054e0a9813b21692d2e38f92dc95ef1ec42e8881a8fa7563466b8cd30fa6321a3edc13f1d151f2657b87c90c722d2a3e4cb530c5e2d321e0d25b1cea0544780420b8f92082c67383c10fb6325a6dfd46b1bd936e601b861c851f01041474113853a044a6dbc761076936d607380412a0d36cea8a824107691ee60cf87b90b4d0f4e447885d07a536c605083311e2d369e019815d00dd36969c1849d2849367624e805a9b370a64a8987fe972f2e5c4234d95a0c258cc7ac4b75830e399c0368b74949b04cc0c385b5149921f643f887d10da49b49aa4a4d949a21f45074d91830e51726c7c0e90a75362e2df80e905f1362625c92089aff0b940c596d49a4f228443b43438e2e4e4a044c039068605a407980888d931cec55943cd829e0f3478c418f8d921e2c0c749ad8b7626b2596c03b1a4d1f963f28b2c9af70cb4193836506ae51626bbd27b114135d616b96ec813300ac04c437783160dda6abc0491aad35ce0f08a1c9adf15942874d6da81e5054ab64d6b829e4c1a48ec19f1239026612f94df07420264428420789d2081a04cc09900a5071e22785c1038d355e8ca94a299fb131c67e4d3583220a0233ec6470bf2524c21088e3059219f434087570d9251c2693d5a70901340ea0a930688b7140c460845a99ff0d6417b4cfd8c8e292c49e84b499f34ba444d4cf78f6e1eb42ed4cf5811a022c2aa48b38ea21fd43cd482780c222ca3f7c7f52b951db6362844b0eda16f439d8877104e1fba311c6232c19226e355889b05ed339616a8cba99b716fc07481450e76227466d885a99bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b49be4e95894e47ba085c131021529f62528a7c891700ac2454e5f848620dca7546d78b8e1b5a6ccc49f2d490176252944501da0172686d6a526b6554a684c5c7261e23fc36b4d05a1ca355c8754d0185d60bc475a4337866e169265bcec91cca57ac7674b3b839e5b124dec0411d9239941218c328c1b05c43ca92ec86fb1af4a1340e381c60df474c9107094a3d344de90ff167643a45af898d219636f487a917d0bf2183259dcd990d0a41f24ded6db21d10df6071837d00f61daa44fc4a523851dae2528ef086fb038c03d837c890b1214b6d8f1f17563e92242d0091756470a1becd131ca634441be84851d9a2d7c132898d137a3aac01284a72cc65044a5784fb09e617cc77e870305420adc75e876b1db5121677396db1d990df673688d91d99038e071837d090a1a1425186030c351a4625290e68c37129487e4485890a0df43428603897a017c8be80370e1a129cb3187230e6e5a7c27785650a16171c84791ef0cce44b42ef81490da25b4ca1d8b910f5e1dec0b296c526d227249c98816890b0df430181752b52264427b92ff09a64c3c2be85eb0cf2186c7a48f451e963d3c35d82650909186e14c861b16be439230dd6db20e1180e2138f491e962eac788442787063f7c46c90e487075b6c8738bab1fb50df674b84a51c8a0df474a8e9111b259ac72f437dadb63a42071c07b01c64e7c2ea966b0706109c6778cf106f9109eb6d8d071a0a26344818ea6870703dc6808ec92702240c751437d9c9e4e044818e4681c7186c07184a51ca1038e30d849d0baa1a1465b8e6b1d9601040148b5f288a099425182eb0d760a64427885510a23b9493988a9270612f418d80532d3e13641be80e3084e52bc3678ea907063be47fc889f08360134b668b3a884f3b2ca228855123e1aec1758b5f1a1234343428ef50da2029c34882b70f8a180caeb8427255d32de252861a985f010461794448c37425430d8e411c96099472880eb097a175425384d9196e52bc367826b1cb629ec39d926f179932de25e85d5094e1364342870d1c96099472880eb0da232dc866803d2cc613bc95d850b0a0629ea866ce571c9609941358e4714f617b49258c63178d32de72586bb19e211643f98cb71c920b9c63b461b8c3639ac46c8eca8c37425425e85d50d0a1c34253873709b205248668e6516be09944c689bd1cc20094a57942f282217ccb31861b283a13bc03193cb2119433684a88d921991fce0a485d50fe6073c38350cd897a175425384d90d0a1c3439b8041284a03ac0148837252a49b40c2807505e23ad4866946f0fe61b42866c1851d9e23140c896051cf51fce0a4938704561fcc8535095a12a39447208bab1c9d425684e96db212a3b2a84ecec911b239a284ad6751cca2eae0218baaa11f130ca8d507da2fa1c3401b96631767282c5d9475d80c2152433488ba876f1d741db907c866f0cdc2d1507f897e5962245c73b00b3098c2f6805909161912839c5c7097e150cb6285a3033a4dac2868cc7044e429a838d0ed1e8a4dfc8e590c3058e434a522cf71148a3e3a835cf8b148a3db25abcb57105d13261fa84c904652dbea4f8b6e8ae30a6c2b850638972441a33fd08902ba19fa82ec54920b9149e00480011112149a82fc91123e141760b28578a0b707ec1638744a0b3017c4304d8f89d6363a7fcc2611ff1230e03688c2a0af12ec77f505592161f5a057c03b015e11f23b8c50b07f21dc262bd6d30ea6315a829c02927c2016a828c26b1339413e14c830d29c204ac45a504d9eba20cc7b64ff983e60a6ca8c48d984ca3fe2238c8d905ba09941358b98869b0d3407680eb1fd10d3681980e722190b4e238924d0c2208e411b835b0e4e0b4c1a6504b87f207ba808d2cb04552fb65f694c49ff300a44de459782ca536c24d85969bb7112c6ed404d8c9a006c026829529c6106a7fac64d059e1a02061c25f21ee030c02d4c15a6a653b244bc671182905862a481611441042e1ce8187112e213ca7f8009000e042a7f3cd371bc258cc6b84fd588da11345534e05806e574c32682cf1c0a24dca3b962f11cd3f3625d91bc9b37366cae7857a998f05c443243b98772331ca15486184ba31341f143258262061ca7f8325109d0e1e1c388612621305e1a884f5182d3f0e9ce90b29f27061ca829534964303b45904f91805600a47fa4f29830e474a76ec331150d3b1e9c194e89d43066c4ec4e8f805603b4af647ff8ffe15e2152cf61054a3dc22ebc5d70f1237b273ec4f720bd39de1bb92f29ccf13dca3d4e3f9cae590c7384b9fa6d6301a1f1cc07287613ec5cf95a6818f155c06383e29c0f052c09f86729b87370c6db80eb1fb5381601b8747059e1934229947712c5325e462850b0aa2048a5a9c03d176e17e416481fb05ea08da584c2f1284d242e261886690e72ebc3af40c1807650f4a1c8873018118ce31980ed192d1d7e2fa8b08876b0ed43af8b52817702eca1c8711a036242a0dac64b0e2206d4ad34dfd89e6142a4f9c54f13e537d608086589be308041484c4d89e63812584d4cf19b9241e009847e887f524c2fc91fc86d70a9c93141ff920e12bcaf84021a9b20b343268c4d07560a5401081ff04020bfc456836b06b210fc8da879126b21a024bfcbf900da2c220e6c14b0b6a073221ac431086a25fa4f7c2610bda27ba0e6c18b039a) (ReplayFast.packedGroup 6 0x525c11d490b86420bc45d5918691af06e434288d7295e2d4c253890b1d92341c5af8a970a7a2c52485c8d7295e12743428b531b32238442b94451a1a3ad246bd0950d0a242c46b9095121600f434285cf17963b4468d8eeb05d6511413286bb094e1c34b3184a510aa2144a08882d270617ac2f990550c8a016c17d853718952f4601e84a70e1a598ca0885050bf613f254bc4a52139242e25b96751da1235e6218a9689873134261890b180e235cad34bcb896e4252489c4bb22251c2625b8e9c8373244c0dc870909723fac874491383723a345e58e908a7336648dd4207897237ba0dcc2070a723fac0dc428f8aca37f20dcc709040e14e407b84b90d0a3774899802f19c6476444f80410b424e04147916f23720b8c031864d097a129cb4f870d0372106c25a8761059a13840508b31042e402229cc539212a2f2c135868517e23b3c25285b11226176404782ad0f4a3b24253870d0f522f42489c4a5178a129c9c08ec88a7342547518ead0b62511442888b910c63a9c253826b04ca129435d8bc509ae414229ac4d9142e32a43aa93290f2e1c7c23d452f84be244a103c5cf040e12e413585cf1b4a414c83582650e6a263429c85350a5e12745f28bd512124a0a835c26b1b4a173c8298bf1094a4e0476484a712122f142de808ea0c31cec047505384d63a8c13284a520e2129c4848bc50b7a3aca6d2cda517962f1e25b8ed0840f09ac25f8709212a476467190530b424e0448980f7040d244e02082eb05622634afc849d0d661362103c041097e37748b791b9113e3654031864d1226219c2538839106e0ea4a79956b10762cc48429561178e402409a8083040d414e8998feb894a3f9e013826699c74764342869d19c637bc15896bc9f8f17d427d943c864303ac1904da5896e3aba6cac041094a4a2a278d30f09e21572384c7090aae038c6ca89912cd6127401382672186366e9c090e49b2b1c242ab80e30baa05ac01d84f713224bfcb3581d72b8e4aa492a9429093a24f40138267186e4e046ca8dcd295536569c08fcc986f44bc8308d57226914b60139294857706144058376817b4bbc94180bc842f03ac826809f1b4a211a04fc2bb209a212c423888f10ba30dc2968217013d1c262ab80e30e12365401384a504ce3fac2d0938104c63fdc80292c900c6193483f908d201615240c88fc69b2b009c2528267192312ec80647098aae038c3848041094a03ac5d588d9284a0c8441c883705e221149368c91209a028403e879501ee17540b8896b21e64bb47f3814f095212c46cd9306992344bc89184bd20fe24dc89a85491b291c26016826b008212940758bab11b25094190929510720bc40c288450e12098c25d904d237a43b48b980a1094e32440b88af0a09b00bcb0b409f805e027a7f6d675218d35de53084d514b10c5622482af06292dbe8a990670cba3fba4f8c0e3014e42524bfc5650a1523b60d68187025a293c4768a528e6b00ac020825f296511ae0a1953288ab03a423540b1877a06b40c3813116de27244bf40a78162029a08bc08320a502c644996d3035a1a1430180b11efe350c7c68f990d7611542248fa9056e099413c8d77063902c60588685035a224c30196d30e6a4eac0b281168e6b1aec252826501da016c41f8837115249ec13c906a822f02c435d8685035a224c301942f2da64eac0ba80ed0e6a17ac252826500b620e441f8837107a20ec416927b272a191413c811713e214a47c58f33005245fa058c685035a224c3018f7d016254fc78b4fdb8c8212fc0b04c17853a2a12449d6d3035a1a14449860300ba1aec175944504ca215442888a911720c6c13c844923c1224e0d686850c0602c460b91b72a7e401a058d42f2da6017c0ba8893132213dcb1f926109aa132c269930f112a02c43e194910fa2023a60bd6d3014206b434280f9182e05949d582fb01da12947ed900522d6050c1788a529fb73434a9f8ff6982f305c802939d2101305e6cc953f11c23f1c42b9292814f029c0d686850c06305c7cc93811ebd305e34281ad0c0600dc60b8fdb0d76098407684a52702016c826883f145a22a4b398f8a9fb73f6c7be4c17835a1a147ac860301da09942528f5d00b651b413c40a7835a1a1401b80a70c06305cae98fed221e2d7c9c082af23c1443e9c091b69fdb44c48a48e8f89465b6a60bcfed17963fb401b95d3035a02849c08dcd01da36fc07c910f200a305c0b2846a814f06b43428603014e3a3c896862504c248340159690a25b471c9bf91b69d1f029c5e580a7225a05d44c884f7270212749878e8f237544b6053826b035a03e49c091bd01da098c25286b51506135453d510fa70242048969004814f1a147f6913122aa156c0534fed806e443c7f696d105322d7c8bbd12f1fd645a62508baaa21f56a40ba899109ee0a6424e930f16be4196897956522693fb6887967520ca3fb4896c4a52a71443e7f5939d20c10c8e1918d989dbb03a476e5109897a125cb2f800f2cc5435e4208ccc9303170c4c04c43897a129ca08803d0e1a598c2f989e589b61846285822f86da184411749e3819a03fa4acc9e313ca147c4ac4ba598a22e941898c42a1a7174c9a450cd8b8e12fc2a1806303f6219c25a846f0aca14349b586eb214e4c3c3cc840f08224e8a47dd53b11f542561c580e2a0e33a9cb3a8ea29fb7)) (q (ReplayFast.packedGroup 6 0x2fac02e80e301222d7c25b80148217307c5f5805d01c6155c04880f71b1a042c348827f218652bc16a84a709aa439421f838284ff03dc342827f1b8641f49be90e484ff363407b86851b36070601b805f22fa12f425396630e1a5a7c27985650a2a142a0dac84b084d042e048805d21da2fac3bd405d80ba042c0e084a50d0a06d4a5794db0bf2524c16a8b531126129c26584d509a604ac27486832b6a1d94296953301da16fc13f8561030a23c447a927b11b614e43b3853a836b03dc08581c100be12945f5868517da0c8c8998ddd23b24e0401592c92cf646e40c391cd097a41f40da854f21090c8e13580f701da024434285bf064603e483e917704c629fc2698a7a864703b47cb85bf0082025c1d180a1029654cc13f8185147a4a2c41c883d24e64e5449288b5089a1b3c191906f2b4a45c2191c0f700be126c32689351ae2235c84341c180ba042c2528beb0d0a07040158ea316a652bc75a84a71a1a3b220e0c4a501da2fac84a8f971cf6042c02094eb2bda20dc767926d097e153c03a89371a01042e2528c1f0382017444986850b2a473c085884b1951042e44986851b7a0284191916f0a5a0aac08584bd1886068484243239b7a377407b82c7275607ec095815d2a66421447391cd0646130c8dc4595912603b404886850b7e165407c884b13de1ad48069169237916560768f970b7e36f433f80a08383307c25280ed17d62fb40e082eb288a1cd4617884f10aa2144429927311524e0c9ca94eb00b600142ca8ff3096e3fc22cac59522ba1adc4c58a2b224e2efc89f45959682413c94084b722520dae5df8332838300dc07680910d0a03dc0e085bf0b2a03e483e89ef0d6a45dc9c091bc838303dc0208685239e44cc8ec938100560dac96491b922de061c0e090848b2b00dc076804101223e5c61280a102e62efc76a8299096e44dc8b9928b05e21652612c5bf01da19fe0a5953304fe061425b867e983f024403e4bed8aae27c25f5c09117a3019403e45398d0a310c29c4bcb893a47920e0c063097a129c3869663175e5a7c23f856509b61c8c0e04bb38b7e2a3a5d8c4b924292eae2539663176611fa5cfc03d097a129c6219663175e08aa5cdc49d1a192d2e2a885532cfe56d2599c4a5267d1c9e0fd88e709850d46a6483510e4e592a54bd43b2821033603080cd104d07069e581c0951f04cc7c949ef93a62ac42698ac893a71acc26a90fa930f29642698a5e928b47b4177490b897e219a46bc4bf07521452425cbd118851f8635e8b088f6b3ae4b108e788f5f135465344398c9a0b244718bb703f6539421c8bec812301ec048479f85ae53823bdc4b701c50fdeb3f823507ee261a3acc0630c9a219c94286ac812306b404840c38056030a389c4bf1a11016601580588e1f1cdc5cf4021ad020082377c2b313dd1bb601e879e819f057406746e58b7e363a36cc1b71c09148624e8520840f1be410340bda4de02f235cc4a722111ab616491428d1b12bc5a5468b8dda1b922cbc3a30b2d05662a881588d0f1b2c6564615898231e22d5c4c12b05146698a8061029e3a6c02f812d1d0a062c72144ed975e2cca242c4f51735033e03080ce849f055c38942078dde1f820dcc4ed0d5902460dc868511ae02442428c43040e2d4c7f594af093a53bc2d54207840e3fac3428c43049d081e7f5803d00c61a1462181fb1ade03dc10385d509ee240c3988de11b9a146401380f0890b0244342848516a63faca5784a72b8e52bc24e85ab897214b68b78d0d23711216ae38feb040d093e7e684a11a1a12ec8b94223994a0f7a048c6850122310c12794af16a612747f3822306422eac178916a849f1a146218feb094a3f345d58c90812312e404842239fee343480240918d0a024411194af16a61274253824f10d6524ca5785f9097e173c342942f0a86316496594cf09aa19ec3be83370c2a31a2111cc4b04461a142e784bf0da21364253849d05f6009c24290730f46099c34286d1011e1ae439d8c5f05e21a348b542238b9e12fc34286d109b2129c24e803d10ce121483990cd11821ef2048c4bf0b9e1a1404885f9295e524c5a9886b0d9e12742538223049f2f2c6178ca88447150c547949a812312fc2e7803d0122088c1ab86ed0292330c9c984d905be127425386d91216358a111c091097e173c01e86850446504423e85f3049e1294342969905f612142a1845909de4b2c49f82df2876307c5fd87af0d163092111c0910d0a0bec25f85cf007a127425384850a8611643da893f05be0ed4138822307be429c43285eb0be61d943bd812b0cb24c1c25a884b108627044e985ab04860bac34386652379088e2a192cb08b250bc01e84730445093e3868bd10fae150c3bd87af16762ec2111c4ef152e007c0fe84b50e061dec3ac8223049d024625f85cf007a018c0488149080a0d8a048c4bf10ce173c01e86850122504423e85f30fae313438684a50909024601381fb00c612fc2e7803d093a129c242942f0a86313496585770aea12d438787b52b6604ac299809104ce009c02080630a5a06144a280d70046013c670829900ce210c423824327065094802452d8a5a03ac6484485890a2faa654c485237131362a190108dcf1d543cb46e58dca1bac37384fb180d312e9418a1b07bd0336066804e97ab16f43e64bcb9ffa34348114a97846e) (q (ReplayFast.packedGroup 6 0x3e403e805f006e13040d48b2f06c62ccc2df814509d60be4134800d0246427c01484a10dc6274c41b926d298653b43299076824700dc02f8f0f02c6296c52f8c931416134c9508723024613f2599d213009212849ce933f215e20fc41b88a924da49eca7680750912465c17185ff0ca60ec49d386ab08920adc8ad86b327cd2cbe260803700be03a4253917d2cc61c8c27e84dd09b612d4249869309b216bc53441a9817603a407c8b2e8247137c4ca90f92ca2048c21d81a906da080ca314b2f8b7229a246dc037094e45f4b31872309fa136c94c803f29f62144372d38316651ad607c84c10d6a01f402f88db0e6e4e7437290b68d6b130407c807d00be1ad446dc5430b8e4b2c01b87998e6e2a149ea93d32c9615ee38e805f2b92193c12e85c70a8615ec4a788db0f312a160a48e9506c529ce0368a848d6b02ec39b81a5006e03a453986b5159a05e44f9800d0d8212941328449056e4f6c99f46b581d2050c09680290d6a2cbc83b4acd8d8229f62528d7694e70b9415086c118ed1cde02f84c10a9251cc9c684b505b6193cad884850e6e1cc41b784d50a3529ae0bc806d13e62fbc5334a69894a28f636089ee94730a7c5cb49f58b8e150c9e796c4913f345468b943a84d311243b792ce8177017405d807d04d2227c8078175132213dcb35849d261e46fcab291d6913f01746f4935701ee00a49ce908b02ca227c8eb85c701224c3c2778b910bbe45f495091bf093a397a44fc05d0052511c30191be84d302ec03e826926ae5724327825d098e150c07b889f034612142e3964b214e15eca10871d129e236e36689c926d24e4c51f489fab92193c12e84c70a86227c9ea85c7259511ae2e38b1a84d301f405d82690c8256a40ba803309824d5c07b88db132213dc97f966b093a13542698b87112a15dcad6857d04521514b1481552876032423548db8c8205d4019935701ee5b4c516826b132213dc97f966b05b612745c3901f143611aeb1d8c3684d301f405d8dc301f209a40d288db034a03e46e1846b13e7062c21385d3089a11b453648dba6ae03dc01b8a2d05b6109c235d087273a402a213c5b9031629ba16dc4c109a6135cafd836f0c0909a66e1807d098202ec1348549271a05949ab80f70142538416d942f071235642358de08713152425a864f271a12141c493c084d34d5c2608549096a193c9c681652da653841348299084e236c24e95fb1317514495048dba0ca00c4af691d5237645c42f690188af705e4b69952f0af5227eb2581652b6227d42e4952f2d6250823fcc05d1e0a1fe44c8966b093a559477647f980ba3c1473986e581d229f235ac4a52bd916565348a73079629aa2a0c187031641dc8349019213d14fe39d85010a7d141e27b84c10a921652192c6bf13dd09a6a3384c100c2152425a864f094e2ebc24287f92cc611ec3c0803d18c502ee5e880bb1d9a00dc02e91d101ee03b413491cd0b72062c3958851270622e446d88632372129cb3184e9113e26042a0933f00b6023c80491d90c721b3410381a516fd09a605d80ed00822f4476691cf00ba47446ee80f704d2227c19284a720b25644899848b011d0c9602084c1239e141c0d08dbd210a028482d832522dd141e6ee80f722664764348802b2592061c8424269817603b45e88ecd006e01748e884c1239e03dc07c9009273a42142a7889f267e20dc1349613237245f42538bab2c2a286c28d42698b5e173413489ee8177262c2df935701ee017425b91db01da141c05d91d5031659c454791bd2112081c27640bb81da01748ed8de5006e16fc9ab80f704ba12944789089011602440ae95a50d6a02ea283c4b701da01748ed85bf26ae403427582f9000242248ea809104ba129499f883d272a23ac93a86e52672061427f808f0a0e179a276c4c1006e45f42538baf2cc6318c39194512abe44ec2ee815d09da492c657448b894a1afc24546ed8eaa1bb204ec03722fa0274b31498b97a22f1a4abd5052521197e2d785cd0cbd2496a5693ff095e23846f585a88cc3194462e465f93de00f449084d30cbe2a442fd86610f2e2b32490d1e508fa2a34ac58661156923d601580291cc123c60c3813312ae07140018ec71101238e25b8efe8d17024434593732c95224e263854f02ba555c5104767894a1d9a3bdc4f708451d9e0c393788e4b15240308b4928f51c2625c923a8d7301742dc9565214603b451c468b941637d2103c68b0982129cb238207175e13cc1f1469180c21a44a29825d0d6b193cad34691a87a00ec045955728a6193c2fe8725017e406c8ba80cc8cff00ec26084a72c8e2ebc23f84fb09e6543caee86b88a7f121c46e88eb0a7d165656f938d25bd0dce12b83728a7717cc24244c991c62edc0fd84c9087114e625c8708870712fc1c1442988363254b6e400189d605140749507000210a2296c03722fa41f4b3185f50e0213f2261c6ff28a110fe301907c885303a42144427a016559c802438387460574045849b13e50c8e25f864b0c9a248413fc3a911ae32c211ac4bd094e1c345d7845d038106d6031864d2119042e03289f0812312fc942405d97d60174071855701221a140858235094a30bc4c681b51fad08d660f827f02160174252898d06465254a5785f92926536c16a84d5016a10fc1af8234864702443428d851b0607047f6427f8216) (ReplayFast.packedGroup 6 0x500463883cf07a2304c59249558b2a01f2442c20b0e6616442c98363278109de36685cd04ed1a4e260846d0d2e272436687b10b9a56442d385a909c2438ca2145938b22164c34f84928cc7017c0ba87128b2b00cc02f86cd0b9a09dc0ba8d7b16350ee6349908c860311b44e488ca81b328fc3c28b76815f02ec01f854100fa221405780d9124203b418092351766198a180c1a5001a112407682b707720c040c3806d14ce4f7c5b843b9834a0034224830102622b349ef818715c10c0625b90ae81b300cc490800d01da05740378299094a099406c805b246a20f4116d3951681036622480ed094a099402d883f11523362067c03302ba01bc0678553095e255427984fb0116017c1b184c10d220c04514943b03fa3b8c2f492a104a613540278db301b226fa057c0bb007e150403e8921110a003402f80ed0982591c253917d09861a443768929034a0ee4116806d015e02d44c58595056e3ca24c5c0ed094a2a32116c03300de08b425283c4925300cc0ae8d7b040d248601984c1132213dc97f966b02ea56a426a84d30afa2e1c11495ad02aa03241cb48db82622b849ef8a4e910b03b405d872b10ff21443ccd3830e731294a0b44c3ac8e45f426184ec8e03130409181608ddf017c26084f702ea0b6c62b95ad06011a4616381fb27564e340ae88e68cff061c66b4541807e025c05d807d006605cc6de806f1af60b2c2a0857f08d603b43778701233237042df84a511e241e433f86908e03099407682e504f645742df84a500b623c441b8a2524da5b1a377c0bb007e01f46de803302e635ec2a080ed008211ac03782cb05321bbc25b8265224e1294360848b00b208648ce8739107e1b343d885cd1152530440d46ef84ca0b9425286c11836016a2a0c07d007e05cc019806f059635ec6de80bb09da1bbc07685410e0209ec8cf894123111c068a683e522c11bbe25b85418a8203b40b9803300de0b2c377827b232e25048c34541806605cc6bd8adf034a1502377c03302e635ec6de8701034a1bbc2a0c173006601bc16582991b7a017c27b92ff05b616b480f85eb045209945e983eb0a822db2380d5f30ddf456cab3914a89db017cb3584ec84f7010413d46e585ca561449446b5894a23c2331d0b72ace42822e4c4d309aa2e0a2d6c50926ce4d0a1fec6c10ddd0be6949885110a622e49ca8a0f1ba2070a0eac15d01160ffc1f680b903aa26fa13dc25f074208620d9c5430b9209ea01fc0bb007e01f40d9820f01f20be41fe86332072409c2df8a8f1fa2555c7ff889129123fcc4298f0f272a2d621fec03700be0be41b1825d0cc64a84afd95910e46324c5058a3b2bf64a8401b805f06c6282c3eb8041143616b428d84a50b7e57ec95087230f2e03b487d8ab50d861dbc1fe466381da010424e86630b8616fc81e90230b5a1b345ad4663893a28f22d6cffd0d82137e132830585425aea17cc03700be1304253917d175e598cac885eb0e46282c27e870109ba136c1d48a3b0926027450d85ff0d261a8434f851b0b5a16bc0c282f91ffe411c17284a50d8a314217cc0ed14b6221441686c1094a092e132863e841f00dc02f84c10a86171c96580f90f3106ce03e803f041e06cc81f90392a660f94095814b204e0cccb58809c8367083c01f824b036612dc81b41b38e56214445c88630365092e107807d017603e401b805f0982129c8be96630e4613f426e84db096a124c34984d90b5e03b4534423d89be137487c92fb1c01083e03e80bb007e03e401b805f0e6e06941078d65207e18cc21389f3145a0b6a107c03700be13041078363047a092c24e95fb01da12846ae90250c0a109a125c0ed11b6410cab2902a847b1b342e980ed084e3f3c360818714e1083e01b805f0982129c5d79663228e083c2e186c301da129487d420fa08635a42dc818b0c0a03b453741b3896e408a091c4c1187500fe05d80e90d6a048c0d9807d0cc616fc0a284eb05f203e411e824b007e083c43f889c841f488425090bd008200a402a9557106e32648d2403f80be131c253917d0e4613f426e84db0752124c94c809d0d3e00fc2d68185041e296a125c6cd0b9a2b2452f806d15220c141878311153e29fc552824b0719198e03e81b302461ad407480bb01f200a49ce90b10a9e555c8cc82e50cc61b9490a8ca30dc51b9691e80371c62129c8be8bab013a286c28d84d71e1e1b147ea4663898e17343d895910b52127499541b382461ad407480bb00fa03e40d985bf14d1197e01b89ef14b201b449043fd94160ff4269898a87fb0bbc16884d7094a197a11ed5fb09a62aea0d9c6e5098e03a40d98a690b5e170c90c8029273a128437195d1216906ce02f825d01d201743e286cd0f62564425286c113de2b5c1fe94e114c2050c0d981bf14e22a9c03c823d15420fb408e965122f50ff63d886c115ae1f140368a95056e0a8411e8aa1165e11cc567866315aa0ff45ff4b2fac962af42948ad32572099454146e5806e017c26380e9094e45f4b3195910e4613f426e84db0752124c04e8a1b0d3e146c2d685af030a1b9452dc1c5039204acb5889328dcb1b9444048db8d82170c4f741a98a52426c56941238d6a03a405d81a901f201f446d8e37246a4e742df814509d642dc0918333168221fe43f888110764e0c2528ccc91b7000446d95eb242906a635a80e90176)))) (q (q (ReplayFast.packedGroup 6 0x2b403e80370c3a00341f280012026356c66e917c815b02b401f864700c2130425a854929ee01f405d803719ca187489f8bf3202e1294018967a817700341d880ed1e1e465c13d915a815b00fc03e8db9014100fe02e80bb007e032c03e8181015a059c0d7815f038a16fc25b90bb01da1ad20e2c57f08920174859892f01da13ea0afc44902be12dc14641c388920174859892f05f2485a0b3c0ad0302032c01f80bb00ba05fc1a680f902ce11240e481c514ae11b44e485cd149e297c0c385bf2165059e02e91f92132362c80e40ad80fa017c06580ad006605740378167097e153c0488a21051629020b3c0bb038611240c0803f00ba0a3425b8167248102b60c0803f00ba0ecc05d803f0302070c02e834d015a48ec181c3d1168102b60e18143017600fc0c081c50a9e12fc07c805d069a112403e80cb056e02b4719830300da2a2c23685cd087e129490b8dc90e710c0e07c869d14f90716224805d07660a3405681c4851b01740b39236838b000492041c38302032c01f81af80ba250c8fc418180fa032c0c084bf0ea602ec01f80cb00fa06bc0c081c500ba07240e190bb2d6e41120e4c1430c41070e05d80cb00fa017c0c0803f035e0714224805d069a03e40e482b703860614b62806d151611b43fb8801214e47bc2398a928393150c36b871303aa295a0e2c4bf00ba42649ce8753203906060d7807d019600fc05d805d034a02bc0c08449038a05d4076816711b642e20e2c181017600fc06581af02be017405781a500fa0d3407c8a6b13e618b4527418180ba00fc0d780af019600340c085b92ce259ac8f341af80fa017c065803f017601742a48165038a171c36b871303920d3407c81d5035e21fc97941d5a61e171c25f86970fee20242d191ef094e4daa0e4c16528e613c47ed41c580fa032c01f80bb00ba19041a680f9030211240e2814302ce41020e2c16514ae11b434b93fd0ba6325c82e8a5f14ba1c6c28e8a628303017401f807d0196407400695eb0c06479a0b3c0ed0b72062c39595030391057e02e8333217619fc92040cb807e02ec0b381c50196057c6de8173006601bc165828d036216fc0ea818702660c0c0d2936901da297c0c085cd264d0c0e0768a4e83ab017407681d48363017407681b0851b00fc05d815f038a00cc0b9806f05960bec14c8dbd0196059c02e80e12c7e406c36d927d036216fc0ea818716ea04cc56d84d715b20c2457341d5a0da09ec83d41b1a2be09ec8cd415f807e059c02e83cf0972017425b8f08819707140b3803f01760174030808b075e057c03e8dbd122200cc03782fb03aa06c405c833f081a0fcc5208fc9137e09a4adf83f901961c341cf828d15860c1c3e688171bb20f94922428d873e09941838ba68363071403e803312220ebc030803f203606c47e480910cb20a342ef917d019906c605d807d038a057c6de901b24fa58fc019806f03aa00fc48882fb075e059c02e82690f8622fc4df83f307f64fac18183ed03620b9489591a104be062c5b443eda3d20c1a0d8cb7903623112183c5db09ae2052181c96109ae2ca4585830715e907160b3803f00ba0c0c1f6903b1fa616fc0c3813310fa0d340e243ed82ce0c0c03e803f0176017407480f91f8616fc6c58a6921750c0e0b3803f00c20c0c03e89111e1e1a2a1e7d05724750c0e0b3803f0176017403e891102c63c3c1a680f906060ece81d84b720890c0e17d805d060605140008a53070b0b948d04303a336457c02080988303297c52b84d7030109a62dc85bf246d06065308181062633b4528418194a60c2c530416780fa059c0c085430b8e2f220c0c07d02ce09a401f80bb006628b4ad496d300ba06940578181070a0c0c12483ff24a213dcad0438580ba03b41e74303889e170c5be84d3132109a6ad481790d5e26dc32090d309f20ecc36b416780fa05e401f8167097e150c2e386d7261e1e3419b84db0c0609a20b3c16700fa05e407c805d007e0d34b6980bb034a02bc52783ed14da0fc41818a65070a170c53784d714e21b0c184904511da42ea1f8c05d0f1a174c2be842709d241044a390b887db113c0df8a6f0ba60e16824812d217d059e03e80f900ba00fc1a696d30176244486983cf089e170c1c285c7154a09240b34385a1a601f40bc8385049220d44ed87a107da004ca5243858176017401f807d2da60d3448890d3079e113c07c803707d60e121e7d16704f6469a1c2c91105f6434c02e8aa915360b9439d91a6851317244c842698a86171c25f833713ea52d49b541818f1a174c73e4167a1a6059c2a4946700c212fc2e380910dae4c3c96583370f260fc426d936b13a2049c25385df120d02be0c3818b217102b60a585bf01d213ac134403f817600fc2a080af015a0f3c349846d0b9a1ec49a086cd0b3a10d49d0846706b60e141c88813030209749594181a7d6060414482e101550f3e3808300815b03b40578541007e02ec4aa893300fa017c449866304ba1e741e788850b86322c55280ad06661da48498dfb1bf2061c5be93690e21221649980ed05de02b42df90b5030e13ee09881c383860f463cc8880815b322c552963f280231cc5a683d1015a2ca21e7c0bb007e1504057895500fa224c331805f04ba1e74019857f0982134c26b95fb09f613cc092888509a61e7449980ed128a12946408aa32c7e) (q (ReplayFast.packedGroup 6 0x22949369383235e587201fc001007e017403e80f10a86171c5e4834d21de180c25282350e7103c602e8001007e01f488d80f10c822644b358673093a355c88240f1807e000402e911b00fa367c7f4834d005203c421f9104807f01f401f820f04ab05d40198d7b08d5083e03e805f007e54b4107403f80fa017c01b803f067e1d1c1a78d7b05b60eca01fc07d00be000401f899125fe13dc0ba8641093a19cc260966b09a6135444a8d05179256b42be89210f1a02b201fc00101f201f439b8673008200dc12a84a5007e43ac7f29119220200a40759425107220dc41d926d24f653b486e8a2d001a1b04674917f0a2627ba01fc0010ce6010401f942526a639da12ac4c1094e2ebc8a383db04aa0d5c0a48da301ee09bc25286c513390956260803700be129c8be9663228e286c27784850c0a146c2f0897e846b4ea488241c381c213a42958530834700046828672815f1cec3628a42807f00047f28d571fbd000602e803f0002068c12a80af07a20e8c11a857f051a0f5c1d1805d1c6638d48e891f9038204c40e1428da1664264845826981da0c0a11ac05d074608d41348307051a03b425288f121720f9485143d18002095405783d100ba3a241eb8efe815f068c01f899125fe13dc05781752b52134c33c857c815f068c01f94ef09ee4bfc12a805d015e150c8538423097e565c83f85c70cf252a41f48599139502be0d1800104aa00fca778991093a59ac1f8805d015e1ae48b1802f25890fc612a87f887af03b45d942558346000401f86470d961304b11825507ae107c7e3803b094e0fc42a1854b0a9a24f4aa0867b00fa0e8c49a879b0d261bd43d8825710364f2417b43f1807e09549b2947887db1a9c247964e87af095401f864709821b2cb1181a30b8e17347e3807d00be0e8c12e85910f3616ac12b95cd0cf60b3ca7e91f484ab00fc32384c10d96588c0d1800100fa017c01983a3096a33946df826b2276094420f84a706c647743ad855519ea569c27080c1025601b4ae6860f17ae54cc37842518982191c02f84b50d96588c6df913b1f8e0e8c019825506c6477467b88b319ea26d4ae682cf04a2094c97442558c8e130436596231b7e176c7e3805f096a129cb2383db09e6155467b87790b56573416782f727920ce440a42518d4e1aac44d8cf704aa094467a80228767107c2538fc70c8e1304365962325fe13dc2f7941d0aea1e2417c43a1810e16aa187c9af141a0c3c4e341c992f225ec28b898483631b2c3238c35082219ea0d1c001007e01741d081b1025601f407c834d034605fc16b852d03920ecc81d8fd30b7e3e4a1d9c4bf00be00dc1b1805d1f8616fc6c58d812116428c252873919b6274c41b90bf23ee4b9a0e4c05d015e09a4a9989572439068e00083a100fa017c01f80370c0607241b181a2839306c403e817900020e8402e834d01f206944f990b920820034b5b91d683630e84000803f00ba01f401b94570e8e07241d980f9069a06c42df84a5130d07260e49418876700fc03e803700be0e84000805d01f20d341d98a85034712fc2a185c703461e1c25a43d1897201743b390b2879f12e481d43b3834a02bc52743a1800200fc32386cb098201f402f84b5006e0e441a7833f02fe0d9c16b959f2c96598c17c95cc872300dc32384c100be12d436596230a860d9cb259663127a292a1a7c0370e8e03e467286470982017c25a86cb069e1a3443a85e509220e441b385db157d0e4643a80370c8e130402f84b50d96151c145867b015a129cb318563083d0d3ea7080f90c8e130402f84b50d960d0c1b3834f0cf2592a1a7c0372cc61d1ca2b84c10d96191c33d85f5069e0e0e9c9835b19f10d9e26e80ca869f00dcafd966309a6207455f86970a1d0d0e55c87890ba6589219fc6470982017c25a86cb0ad601b4ae6423184620bba194c6470d9619ec40c881307220d0a17cc155197e572a145c4c10c8e12d4396828b0a8a159c2848abe851713043658647096a1cb434685672402107a056c0ad02a908b6193832906ae0d841a78416835f25dc28c8996815b1efc346836725d1000601f80ad00fa00dc30e80012be6126c0ae94db070606bc183828d04ca1294076805d0516016c015883d045a4512000c03f00fa00dc30e80ad00ba0be407c834d0a5a00042a784bf126e010425281b1067e0e8480e90010763099422483af853a53d21d0c05d267e20dc184926d23ce52248c0433f80ba02848078309267d06c617d805d23a247e40d8919b1bb20b5460b400180ba0c1c252828d000241041f290288003000499f830900190a3602e91f908920a32184c5bf09d6051441c883d11e620ec9ca856101460f5c45a430780ba47448eb83e5237d0be601f807d006e02b4030805d02ca536c3a3834d1f22129414580910b8e264a145c04100ba57b4a0191d7074246820e2c8d111c106be01d84bd094e591c5d7870d08fe13cc22e875e8303458c10b800c82cf132c25a415f8a92018449b84b519061dda056c061007e191c36584c12c4612d42a88549015a0ef403e803719ca02ec06584812cc60d8c3af40cbacb625cc27e40bb8c8e018426084b50aa653dc365808b093605746d980ba815b00fc3238061098212d42a994f70d9602b4045807d0746126c019815d1b66339405dc9bf08861f3a056c03f0c8e1304365962329ee) (ReplayFast.packedGroup 6 0x37c65e405989760162089c4c10baa0c0a06fc4a5069d016625b8058815b155c0478eb7094a1cec056826b198a2f3c1f48bcc815b312ca088d73198217ec3734059898200040568d171a2a3bec76786c10baa044c7748049093e09941828ebf0ca6594406f85450a8e3c1c284940700b239bc27b8903024a09ac5eb40599a2a345c075942500b220fc756882d113e319432141139d9e1b0400084a72cd645047378f070082129413280eb284a501c02c883f1d5a032641693ef282102b6260800100820a3425280ad1d9a3b9c36082650a02218c6ab95eb11be23847418e6d1152210442b806102ae022c01d90f70e7253b403a8eab01c23af4171929713ce589c3299321088e0bf476d86ed044a0c745ef83dd15e502b625284c100021754064811313224bfc27b816b25522d44ad6889509aa02b2089c00102260cec12285b7060e00a407595eb03450ceea248302848b3bbc6ab8e8a822733ccaf58d06819300042ea84c10d9a037c089826b048a4bfc27b803b02d637b448295ad0b5a05540648cc517ad091665b86c108e1044e1b784a5000200f412282df19860c0c4818cb70226355c61c428d8002129c19d9141051a0dde9418a1b2ac10a36780876b051a0d3e26b82908677129400085d50982129c5d78c2b02920c0c8a3966b067609ac47a8cc525922f140c885b71d150cee0a484a7228e13045d7803d282217ccb3184ef090a005c50b8d73092e12542db85370d36492c0478b0f15390c1e73488111cb90c0e03095b305e752f432784848367232c0e781b2852316dca11428d8d7e2d8a11ecbe3253e334a078c2e501e1083e2ea872483471aa473f41139dd23b5c75c81131cfd00feb1994ed1d0e048c7604015994e1354669400180ba000400a8da11b3e068c11e8e9f00be43bc2528265007e3f1c0e083a32406434401584032592438424d832306ee446a01fc05d002a00040d1823d1d3e43bc13284a5007e44542968fe9220a5afcaf5820f107220dc88d86c5107612fc890878f0b9a24b211ec001007e017400a83c2846b0acc0f9931b0e865552107c001002a0174020803f222a3fa407c834d2bd650944f7911b107220dc2d784bf1076584c3c78a2e8347000402e8015223a00fc25b91148203569cb234015802a191c26086cb2c4600fc252807d00be00dc67284b504d604041678935036e57348fb94770bde337406a875505f2477438181a30fe21fd426e84e1072d040600a807d19ca129402086cb0c8e130401f8001041e0354080928b106e530c42690e4820300fc00a807d00021294672820f01aa040401b80410d96191c26090c72182430ca61826529da20dcb0e884f284a000c4368fd7074602ec50990c4841f03dc6c384031b0503ee370969c81ab191c260805f096a00dc3659623094e45f4b3184d901f6337412883668037046cb284015841e08d4b28865300be006c260803f00020354020811b04d608f4889910321da433c37d8015005643dc964883f106e0614454926d24f6530c93888630912580435986cd05c644642ff84ff063a447c61f85910b7a59141658b92847b006c10782352ca2046c00080d50ca600fc11e84b70082476486590e9005617b415986c127da37fcafc8839107e07c4171890f111222a41488859059643d211ec30321fd046e329805f006e0d8c16393a703f64fd49d582f30ec2046c4cd83f5273608ec281835f0be617eca1d804f0f8e13742708b22846b000411a90df21da006c000910300820354132801529da0b9442895f911721b14431911f013a446211ac001007e006c06a84b704690276366809c846b436c874804104ca0b943608887062e2284452926d270646bc02b40d5893e186a04ec4c10f62173449240518e761afc569401b894e13045d783db007e0004107805f22fa57ec391801b013a318c8d8945104d6130c37f864f0bc21774ac894f32abe124c50d87970b1e166c35880d5177e1d14236806d15d22d3c252828d00a208d206ac00105ee10cc06a8101807e000486d90e918ce432a00dc4a7041e57ec8be84c1175e17cc00d86532ca2528416381fb27ea13743b08b048037083c8be84a72bf61c8c02f84c1175e00fc000801b02921b3450d823309e636f449483e310c2557c376846d0ce61d6c2ed810101ab2f5406a4233829245f425395fb0e4600dc02f84c109fa2eac26e83b90925006e253820f22fa017c2608baf007e000426c801b1b7a24a437682332b22164c82c86931436082c6d14233800219cc01f8101008219cc25b909722322d3c69a4101a1b643a4888811321e9006e26084a709b216bc107917d2bf61c8c01f8001020203e427e834f0036564450d84a5047a0a64a70812b0466221c00a8fd901d6197a119c0f921da370c32f401b894e083c1a784c1007e03e426c80010bb60f44252801b110e00547ec86c1133d006e26084a72bf600fc8be872309fa136c24a801b0926017c26e908d0d42136401b83db000208f41cf88af2726201419d823306b22e9403682d1076a0b941e290d4847b136c07c830700da08a4168823d0c6e19cc70381391fb90f461a78001155d0d3e01f800121b6444c8748fe3110e1b0463f4307983a2a342928c22860712dc881428d998232e43138bce841f00fc0008539041d09be6de8690846b445c177420f92263a62078c3171142))) (q (ReplayFast.packedGroup 6 0x1304b11860703f25584116c47f00760d9a0fcc5f50cf24c2493f89952a82507c270880281a30d9ca38941f08ea33d4206882704a602e4068804e82a700fc36586470982588c00095cd0cf617e40a9841f094e11dc239822902aa32fc0fc84b1038626cc2ba81dd03d2476440e82e883f312d41b1875b23ea1efc62a82751039054e01f86cb0c8e19ec2fc95cd0982196c00081ad0baa173c2ec815300c6004416c84d308fa07b40f281eb045a07e41cb815483f3004400b84c1092a2eac61383f3094a287450f89fb0e5e281a0edc4a506050726030801f0022005c08c86290391054e01f80010bb2173c2ea86cb0c8e19ec2f785f92b9a1304b1184b51626129c0f681e503b608c411483d105b2054c3a7875b06c204020a9c6cb2b9a077c105828505de07e40a9863687a300fc32386cb0982588c00085d50b9e176425a867b162607b40f282312c8e13cc25385f92b9a08b41668b3110e61d6c10584a5011e0c0c1e2c4b9247242d48ec8191004e4b22118c4a70cf617e41b39663001e125422e84e10a1655041ae875b0ec24b6c20b8230878707fc43a430f861e0c144d483111375070e29881c3144e14dc4af41c3838614a44b243c1919e0ce21dcc9850a3a25ea1d3cee71d06355c77d439791aa0bf450a896512ba256c3978966847f08fc46a81de86db1ed475f434f8c5e28c2189c0a1168e0392059d2a701650c3625c8bf0860f412c55f4305861e0c4c18689d485d3157c17443039d66100c76242e98fca2cf40478313164d08c610583c104610a361b6936d0a1e2afa13ac1e9157d08f639d86c517e904660c18061096a046401141ff8f06130436586470fe24e4c0ef825719fd068e5878dcf1e0d04e69418a1b2c9500fe01f812980f60002082c26501e10396842839d22dd02b60c881db16d500fe0d181050272009c020803f0002173c0568129094a045c26382651bae20e441f8837108a20b4936927b17620274072948924e258340ff84af0a9a0b8c71d85ff0e761b1464f86450bd612e485891992ada232419996831c32019c09a8b2d2071068e0828139015a1cf2082c139007e00040568129094a045cae385432ca2010408282651bae20dc12190272312053c51c4105a11240348b98083020904e601f80010b9e02b409484a5022e3b447438eeb04ca027478585230d8a04e477e85bd00b208f473881250f5d04e600095c7048620dc71f4129807e00042e780ad094e56441bb84c709b2052409480410d660f6c252813904ca375c41f88a9190e068c0ff873b051a091465380eb0b7a40e20ffc4b92479068eac8854303fe59448d24139894a56442e7808f0e7607fc65385bd239d04a61ed8ed11e160a3412280eb1ce102b625d8139007e131c00085cf025202b413a874d0d86129402082650e7603c40d18ee71d7a0ba40928c4b1cda3aac17bc0eb09150ba601f80630ca60ea448596511a22344c13280010b9e0ba426a8bcd152e09aa174c4c723fe530c669859b106e333c28f873883471da42de853509aa08f209cc2750252068a02cc0eb0272016213ac03f000202b425281290b9e131c3d886cd013a3b2413286c101e23ae403186530752095c8ee86e904ea4e4c93088af06ba2a0c5f1850d0a3e2f6a13ac7b115ee204c23193b281e30a8407840ad897600fc09484c7094e564405680010b9e131c25384d9029256441bb83db034609d4146c4c7175e129439d8265143a2f34430826a84eb129439d8245194e03ac2de8e6c848b129439d8265179a4a9c55941a3896e3c02056c0ad1d9904a625d8001007e09140d985432ca2571c02084a5034609d4361812909be398a094d425106e090c0948eb884eb00fc0008245094a571c4de41a3811e39d436081a2848b12ec12241ffa3de052426385cf0a864b2c252873b03fe2874653852b27aa326a122c03f0002380c2a19651094e0f6c17b959106ee571c1228e651cea398c252873b05ca314a122c03f0002150cb2884a72b220ddc8f786b301d6068c0ffd1ef0292131c2e785432596129439d8ab3143a07749ea930e8347023c7628129854231fa08bc5cf098e01841d3819b2a3e153caab95fd04ba4b5c48e934b0226004c5d580d6820b053c0168041094a509441c88370642207c4228275260d0396250961281930e74372405989d6045a01fc059007e3c0c01384c10082000425280c924364754132940f259220e441b8185108a49b493d927129be5834171919f0bfe194c35894c30d9a235414b8cfb08c207c43908299103e42dc082806681931294253914123aa490c1bb82650e761b146eb8bcd107e0324135403f80b200040d1803f025203945d8886311c22104a07873c81cb13042ea80e4825312940138129237a42840c9c2651f1104a64318d5711c24224077c841281d039619d81d71c1a57ac6b3403f80b2068c25280410002017468e8d191dd6140443188dd11c223f442088571da2099439c803f2c664bcca6f8e3f2d3a01d407080ef01ca3bf474381931d8200ec75782e305d216c40308653025207fc99081fb252e4c34411858925660ccc2238d6f044a25243b695db17bd068e02c8001094e45041bb81a3094e00048a08377048a12e425291cf247a1b1406f8b62848b0004253914106ee13045d785d52cd630ac19d80df208e477c85e41a39e16129439d8ed10d8a) (q (ReplayFast.packedGroup 6 0x3c2436884a50fe6116417d91a3191a0b7c1728bfa81b7007c02e80a91e12000492080db243e1284af58d57208a42ec0eb870881b7017400f80a924823c24013800118861c342529165118a098c9648185032242ecb028708815312ec05440d1842e479a05ac01f00ba12e405a40c7a37e475caf5900e816b48dcaf592168153007c02e80a9016a39ca044c089105e31ac126804e816b007c02e84a5016a238a05bc03b094e12f4b23870d2d3e0a3a05ac01f00020174b3595c703ae3bb47828d571d1102a600f805d1da6238c00f805d01523b8415b80eb1a3e1b04252873918ee20e441b8635111249ec1bc8eb1173e3bb4121803e815303ac00f800100ba1b0425282650e7203c441b883d1d8649b493d88eb01523bfc275805926723a2478691f307561764782803f02b216c4253870d24962ab2054c04100ba007c68f8d21000205c43838f0525e6528c0c296c31d1101c624f8290807f007c02e8eed2c063c12012c01f00ba46fcb0191d6803f000403d803f09821b2c3238001003e021c20f84a710ea009403181ff0cf617d41c14025807e007c2608001010e21d420f84a7093a1b2c32380a90e2a0f0c3f8878b0f124e4c33e81df0c2a06ec8ee91ff06ba0b8c61a86fd0532143401285a7030a0104038884f10a221149c180b504ca43dc6eb8ea6816b2c649838ec8804b00fc00f84c10002021c43a80a90fe21854365841f094e191c0dd82570e2a4e4c1ae804f23ba1bf458b81df05c612743c484b5227620c40658481004a288c01f8001003e021c3658647083e127426088750fe247fc3c483c30cfa1e2c2538041014232dc8978217200902a632384c1096a21d420f84a70d96588cae6867b065217d423b87ad27260d8c1ae835b2a82013c97484e500461aac141889a810f1b2c32385d925d5007e01f84c10d96191c000815303d6107c253801f01ca021c0548011018e30d424080b700221b2c260841f018e120461a84b1003a53dc32384a701ca02d4a388407081a4b6406884f30daa02e2068c0cb161a136c12940c78bf219e4239826b038626cc0f4830525b2023a05ac4b1123a018ca7b841f094e130436586472c4625ac43295c709de11cc4fa8c3505b221ac63486a5016a231c06d850d06a61b7205ac4b10b4a094c0ec81d325b2256404782ef146604ec58740a9a9ee191c36584c1083e129c07295c901a230d405481b1016e50f40c140a9883e034461a86472b92130425a86cb094e039405a836708ea51c41b18687080e103413580a906d24dac3dc40a9ac4602a40f783990b3e06741b940a9ac4602a407980f5259a4c5c66540b5883e034461a86472b920ea426084b529ee129c365943d292609ac05a826b29ee1b2c20383072c822f5c8ec8265011e031c3f240d1894e1b2c32384c12c4611dc67e4087807e191c36584c102a607ac20f84a701ca007c00082f901a2021c61a81dd016e070a072c6f70ea24772043c03f03d6000406881dd083e129c0a984c10d96191c25a8755010e0722068c03f003e130436581eb083e129c0a9864705f212740688063002201841e0848125b20bf4047825301ca1f6c34383c503b50396030879525fe0bbc58881a281a300fc0a9801f09821b2c0f5841f094e191c17c8c35047e000425a87550d1a315458b808701a250f42408abf051a004c0e98613024244ea043c03f098207ac20f84a7003e1b2c32384b50d1a2c5c62a815305f230d411f80010f2a4bfc2b3828b292607a45d082d917ae0a5c35287d104ca023a00fc03f03d6107c25380010982054c36586470f161e2400f94f715ee23343d886f508be078c0ec8c3504ae0ce48ee8283010e169c1c686fd0a1a159401d80b58c521f2200fc153007e1de43c4878b03d6107c253849d0002130436586472c46007c0ee81e31036072492f9651096a156400b801100c2070c08c847305fa02d461a804505b221ac11c95a704b617a422b895901ca0b940f684b906d907b601f841f094e127426086cb0c8e0962072c0610142280c07284b90459072662a8abf06ce055ca0f401f82a600fc3bc87890f1607ac20f84a7093a000426086cb0c8e588c0f6801d00c6004400f80610ab20f0440d87b3039211cc17e8c35008a0b6443582530c522cfcad38a030bd20c4c22b8609016650c44ac850305ca0d3c2d8826504b30e9c32b918684a70ee44be41c9803a070c0609367039107b60a9803f0ef21e243c581eb083e129c00084c10d96191cb1184b503da09d41b3941f08ea33d41b182532b4e119422f81e904b2532a129c7790f12191c26084b519ea107c23a941f09ba30d43c586cb2c46206c3d98b4504b20b64464820104a6115c966960b03dd096636586470982588c33e8ee31672156412c9183024109d601f815303d6130420f84a70c8e12d462a8789292609ac5eb91d904ca0c320f6c41f094e191c26084b518aa1e0c3bc878b0d96588c2fc85ef0cf211dc2398155197e09ac1b18bd7119e2654aa08bf3280213941e380c1299107ae0a9803f09821b2c32380010baa173c2ec81f9003a005c00884d3295e11fc23e81ed03ca07ac2f7867905f209ac187849501ee2eaca4187d706ba1dfca65422d9cf63b24b108ece83f317642e785d509821b2c32384b50eaa134c0f681e503f208c4116847a846313043658647162507e6365868d0c8e) (ReplayFast.packedGroup 6 0xe242bd848081eb131c00090e7238607b480391b70a8603d2078c0cf094e127403c803f098e000475d8e971de23b942a18c3d01ea3be473586bf020a07b2067c079007e131c01e800109b211fc23e81490be607a403e805f184207aa03cc03f098e00f400085cd0b8e48a477891071c2a384c8c686bf00be470c15082e5089e01e4b0c8185030e482485284a720b22eac2c983e0807f00f400081af01e200fc25381ed03de017c6de8363019e010437781fe807f130400084d92c2a264435992292446441c8c6803f238503c60d78001040612740f081ef01e2083e8c686c1020903c601e84a700be0d8c24e81e109825b4ca1780f1071213541b740f1800205ec00086c104ca03c496480291ff5080e260803d0cb6000426c847f08fa58543598149143617cc0f48203041e488c883902d016a48a2107c05f2da6121447f846d0e66386c6cb8e2f0b761f32101c0011d763a5c7798ef9007f0a8401f41af89a606ba0ffc17b214a463406491ea83df00040908eba83db000407b8ecb0dde470a0f0c001200e471461490e6835f00f4260800108fe11f42f981e9035e13dc0f541af800200f4260847d08fe17cc0f481af03c207ae090918c83c3017c00085d305b638ac6c98d5f016a385a0d7c001007a130423e847f0be607a46878d0b1d763a5c7798ef1090a0a84172818b0ba615bc36093b703c206bcac9863d134507a607b8ecb2386375402f848483b70a7c4d641d98c9e0afa090c2a10241075e329926d24e212341718ce683a749ec67441c9856e33620e1c38f127506ee323962319b906c60bf8ad8834700048e2963321050676000907521220b9414e960e833313045e594c282a31304107412789724892066c6530d9606dc16796231ac2054205cc4b72319022e019805f09820574045854f03420244449955700de049c32783f30172406c10180cc82af00049128333149a42a201cc03900c20d8c36586472c4600e40ab808b0332067498694d3076a2d2c1a09563132a20ac10f93750c12065c20c419dac46093c989951504ad060e25192c88303563c42a4159acfe31f20a9c26529e902ee1d180331b4e0b5405d41518d9630d498495cc827b16d42c64129894631b2090c6c11359046622786c3154e298456a84091fa903d66e4933e81a348ac91880b581ce062c39595031d4902a6041812d07490176000814f11ee42a202bc4b71de900fe2278d7e804b062c4ff401fa1b2441c0319332800300fc25c803f0082017400f80a9016a03442528027004a099402b883724f649b400080f5097e173cae38e331c6a485c938960d2c2637642ff956b0a9a3294a1e40f5807e010402e801f015202d4252802701ea00941328057106e49ec13580010232121c43184ff246e175427b85d7024a2f5a08cc03f0082017400f80b501a21294013802504ca015c41b926d0002485c90e81d72946428a012c0f500ba007c05a80d1094a00fc00091391b2a20dc93d80252b8e372a07ac03f097202a405a801f16a653bc02e84a5007e009c8e88dd91445034605480b50076007c000805d0906129c25e96470e1a1f6423f80f309e617bc117850b018e052433388d7094a049425384bd09061f6408c8a1d04ca4182063c5cf23c902d601f80410152007c000805d024204a45a980c7079e0174000801f015200fc020812102522d4c063864d00c6019425c80b523a2457c04882b1027a2e5a063c4a520fe031c1328dd7106e49ec06880f510c6410207ad07f01ea57ac3ca8171059a536471c8bb481a3383c70880d10f2a05c45dc412980ba007c252803f00820544a1284b9025220dc8e88c9923350546090803f004e007c02e900f2052400460a93ec8253017400f8121094a0104a12883724da04a4af5824324e20e148eb4129906e49b400f805d237e53b48c54121807e02a400f800100ba129c25e94af01e609ac1bb81290242129413584b923b23dec91f4129a01e412413284a51ef5048625e80010152175402e801f094e120c3ec8c2b0eba0524a57969f094a00fc0a7802700820194054801f00020174a1288390642211417180670532106c2cc879502e22ed207ad5eb0301034681480d1229d03ce36785d909b100fe054801f0002017402080f500f63f1c6908d1f094a3b4c13281191dda03cc758840321ee3b0c41b80630c9a49ec244803f0bfe242c13f40f3800203d403d805d003e02a46908d1f094a3b4c13281191dda3f1c07985f9295e524c29e8b5309aa13cc7708ec3299e0a743b694890cf63c3442887791172569c24485ff1671046601d84a7097a591ca57847f09e609acaa089b10c9602da07ac00100f603cc2ab80410152007c02e8e731da603d475894af16a6212c24e8ec31dda0e54a1240f580ba007c76980f31ce613ac0758029008202a412f827b00a63b0c41c883b0f1e3a240108ee102a224e2079c0a9003e000402e80f300f6348468f8eff0baa13dc4c892ff02d650a45a894aa81e70104054801f0002017403d8eff1ce603cc77684a12bd650949d48f0481e739cc0758ed3094e12f4a578c2b04ca09ac36784a514f63c341bb936d0489036e010814e815304a400f805d01523c24384805d003e02a4079921f0942036c02080012b8e090c619904481e7007c02e80a91e121c24253801f0152017400080db23b6173c8f284bf1c7a))))) (q (q (q (ReplayFast.packedGroup 6 0xb42e7841f000202e4a2280a48033053c009802d000212e498394af22a20ac48e14013805a00042ea80db09760424009818525e6213c4228019012642a200cc02d01b612ec0848013030a4bcc42a88a9109e21142ea80010a92056c00c90f329a252bc08991f123560bbc89e82eb0d7a0ac4b644113829a413498382b52261006600c84bb000200b406d8109245e004c0cb815b0baa22eca248061030a4bcc42888b90ee222f408984bd04f24832089c0011c461d5454b91c70a5e4552084c5d50002130420f8e23067642a2009c4bb0032036c2ea802d0082000408480132152024c421926d18b6420a049cd7d1af2053c9838299012642440b887950ffd024e82694af20cd004e2ea94491176056c4ec9605291a1d5c0098093118a11fc0898e1b2a8248aa089c7570b02053408990f32d860fec711919116e62a5c3694113866637dcaa04109a15648bc91690f302b62764b0291f1291a231408e401981b600b400080190212000484185d5083e06bc5af90aa803312fc2ea8543259647bc0a480611176056cad995fd2ade5a2c38f84ef26d6004c00c89d1093211fa06dc5d5005a00048ef813501b64c1c25d8113097e47bc2a18149259606bc8e3829f057246440b88706835f25ac83f8354822748ac8e282b1295e454a06dc4bb005a477c421926d01b6040c2ea8001022648ac20f81d68227175400084bf23de150c359811303b606bc917938d232106be20f907f2325044e8e486cb238d036e0208001290a316c25d91c500bb45b483f91c6805b06bc24e802d04ca587425c883711b212ec06d8001094e388c70f9225241a48bc121811300ba48aa0ecc0010149075e000922d23be42aa0d7c0db000212ec8e34181894e46da06dc181093a129c0208097000206bc0eb81d9124e20e441b884524da07a48e4915729da0ac48269193260e036c8f841e98d961304323865683b30994131913083af38249078e0b229246dc87b82b1097220e49048845022635aa0d7c02d00ca000443581af241e382c8db86cb09821a1c13291e10bee2c54b0e814d1a0506be0168001035e47245a993ed182a464a0d7c0010d96130432386871976530c32b829910860994983814d2355060624e84a70d0a000446c91b7270234348988b5322d904fe25c9222827b1aec6ed4123800212ec093411f897648aa08ec14d0b01046e15a894a800b099408d80052a31046e17386bb04ca0c5ca8c88a500124e1208bd38310ba333207ac25f00564e0c445868921ed030e0ba899109ee127406140f1825a0624527409b80020bb203bc4a7228d01d600092230e56441a01fc4bb003f01dc03d84b701e200fc03b809b0ca6018c04895c900ea09cc32d800122a2007c852939d205a2efc34991eb0b2a112408b83fc81e301dc03d8075007e01dc00091310ca6018c04d82630bda00ac04890832b92470c32d90e7273a061c8038bbf0d2646ac15e85950ede243494d808e80ef000404d803f00c6194cae480768137026c078807b01e9045e32d8ceb178248a207ac00101ea12dc91140f581ea00fc03a8001023606940bd8e77109e21b41358265022e2efc1658b5d05662dbc864411b81ea00fc03a891104ca045e25b800122a2441c8f582b30d821cac224818081eb000425b91c281e3026c07840dd831604f4395409b80ea037407a826b00f6000403a803f2ca2099401b8a2d024606940bd809b09aa1b045b5409babf626442b480f906a22b645328b61013618c2087c5632bf503d606e803f024601d40008ea91de63a04159963303220104015825f109e214496488892706127410c89911cd6020c1d2809b0425037601f812300ea00047659131238a420c01b8a2d005646ac131819100020cf4964939f200d01d625d80748113052449e84a7185501d601f865300c6196c00080f5019e343c6858ecb04ca046c03a85cf022e0ea44858c07152e12742538ee5013a3be40448ed903ae0adc6934089a87607ec16282c31312282a03ac03f000203d4067811b1d96010413286c11a16343cb2881fb007a194c77980dd05c601d4afc884f05320adc43682951db20e6c3b08b811d02507c0c8810f2cc602245bd40dd800200fc07a80cf1de6046c7788ecb00821b046858d0f2ca213040fd803d0ca6018c32d86f31ba63b64376839b0ede04847408551023e047492380dd0a15048609f8d34823b59443b0811d0aa22a5c26a84d319a22e142c18cd48237000476582651a16343cb28865300c6048cae485d5120615142a38e811de639ac54b8191005232ca07ac03f00fa033eb2884c1007a194ca5093f502361d842538baf2cc6137454b403f897600fa05cc0012df501e6279847c807f01e403d803f00023aec75482a71d9659bc944885529d901e601f800100f2033c05c8001019e36ec892805f098245b416d825f04d61b042f680f504aa141c4c8817b034a13545b540f58002436407c8ffb273a039c83a8a83150252f40ec905c819f03d409084b7005600048e1851104be4824067823482430004082c4b722a103d60908001226207cc15380412aea03d48db966b1b6d03d615385ed04c62bf487840f1800201da067c5eb22f900fe25b803f00f601e60008ebb02423b2a01fc03d0cb6000401f8079019e127425380f100be0d8c07a820f00be131c01e85432da650bc61092cb27a6) (q (ReplayFast.packedGroup 6 0x3b2c2ab82650082191c36584c1015a107c24e84a71dca530c41b882521ee016c0148ea901c239ac343867d00723b6475d8e81073a0482056c01300023b2c1328d0b0d9613042ec8ef90d8a04040dd85f91d0209ac05641018c8e1b2c0098001186a19ec14c81f9135a018c75d405d8c020172052c0130002040476580a51d76004c000842f1ff23b949dd8ea8814b000400980a51de612fc6878ecb1a1604042ab80630c9a219c1d4944516be214414c88b911ae09e43408ee50136596cab040a58002004c08e8ea91d9604040528ebb05362d7a052c01300023b2c08e8ea904c2040435d80a50afe0b3408f83811df21e942d9801304d6042426b8bf6823b004c0008ecb014a04042108122821309ac6628be92bde4c743e08be517ce1f7c5de40a5802600047658109014a040400980011df2049c24e898d023a3aa2093c0130002511442888b901e612f413c8ee4823b004c000811d02474eec75d842f1dc90426080801300021e942d9810905d61af40938ed88213004c0008eca814b040409181090026000408f8ef9014a062c0808013000222ac480885725c23b2a08fc6cf023d049e3f688b71299048e00980011d963a5c0e68ed8823f19341668346823b193416485f9166904260808013000204247658e971d7615c47544109802600047658e971d764b849dd88551dca247c4e641018026000477b40b790fa071a052c01300023a5a046d4db059e1934580891b29921a02043d3cb1be21c0a039c2e524e2214445c8049053a1124a7a96190c76188a02ec2f12a7a554a012c2f111f6554a009c01300ba023400084b90202470a009c01300ba0422009c05d014a009400080630c9a02444c7805d014a009425f808d0d0a004c00080872a6a04bc427884509724c1c81691c3056201cc8a84087804a017404385cf097201740528025097e02343428013000240b48e180730a5e454202ec0250a8612fc2e392cb014a596432d80130002009c05b884f108a04747fd805d1b7651f40af91792ada41d208ec0b7109e211401280a5097e5964000811d28fa0d54983812b0fa9047604680130002401c080c29f16bd02de01280a50cb602340009485288a0172052c0010976010409180250b8e004c818808d1322571cb358e67093a442c90690a92db254d2046c06500fa12e401285cf011a0004052841f093a129c09e8027004a173c25f80130002150cae3900702524082052c08d007e00940098001244a571c023409b894e01e2046c001011a483c00990332cd60292046c4bb004a12fc00980011c4a40cc714818d245e026ca49943d22ae1454ab5969d011a139c41b84ff03a5026e0008013206613dc0ec4079807601e459840478002011a044c001221600fc886407396ae1d62023d033007e40c2012c0890002047c0128089008e009c02080130002026c4c8966b093a12ec70e8e21241a09e4b48860100e5026e0918089804a011c04480b7004e010434280130002026c24e84a7020236a46d6855b229209e4b488073a6be23840c5884110ae01ca080c025004e026c24e84a72702099c00091b6816f1a14000915327021684905918f00c602da04dc025008e26440448025008e1a14000809b0b424e040848063016e3622044d4af004a1a145a9849d004e000404482670301022600083c91a1a45b2023c001002640bc80380130002009ca2284bb05d6213c42a9031108a247c25c902d008e3f2cab6901506fa40d436789cf08263fbc2d08ffa808f511442a891f0002004c25d90310a92011c80a820921a63fec3f09034808f511442a891f109e21140008013004e12ec81882eb056a046c0338fe1025653441be9034804b00940008047002640cc25c922709962642023c001034e0004916818d1c4a38a40099033016e483c25180472156057c05240478002004c8198027032212e4964922704c653bc8ab4025802600045e88127004a40bc70b8113027d00960a88bd1024e1b2c2608027002600040128fcb032212e48168c2b023a401a012c15117a2049c32384c1004e000404484b5003a005c023963902020094b1984b910a248249c1815a820300ec26084a7083e377c24a4089897200ec5e884c1000204040448e12820312c45e8812702a2130436586472c46009c000811322764294b1988512706056c90484a7020203cc20f87550eb621d43f4922882b74fb48e1415189822f4409386cb0c8e588c009800100c252f425a85510aa612e4709902d16621274253813da41207a413291c2824f00fc00080272456004c8188127007e000470f8e2302a226448e390a9093a064a08ec2651965044e2ea83b282130004b7c4105820a455206dc063097a129c5d7822b211e2e7c8f79561214e195415f40b98cea1362049c001220d021e0009062805b54fc90640258002263a009c01317a10066012950329f5004e25d8001002612e4020802d0032489404b8e131c2a021c91380932446470ca228855123e036c90484bd01e648a435e80b881b700049138e8f238502e6000922723860bac04b813d161247ac010918c812700042e784bf0a9e066c06385a90e0a470a043c06109821b2c32384b519ba0d9c23d40198032004c091401981260064421926d034600b4a5780930032210c936814f288a075c20f80870d960794135863681270064421926d0026) (ReplayFast.packedGroup 6 0x52f433d8ecb05923b642b98ef91d0206e495e8ebb0d8a2c72012c01300023aa4012800122aa017c001800122a254b4010402580260004754800122aa000401b802500f6574c8a98daf22620084864913d1b7e0cfc260864708923fbc1a194bd191202d48564025800600048a840218006004c000915113e2455a00fcb5508dd000e0018001003e00b401c80210066000c000801f009242ac0ae806f239200948ab8e251c520b3c0e091931122483a024c049030e000c00080390042007c8e4802522ae097c0158e251c52060c90781c10059007e01c80210066017c2ab84c1003e191c36583a32c46017412e804100fe120c1b1807914961274b25867b013a51c203fc0390982017402f801f0c8e12d42ab8021074609740668049035a000403f80d501ee37cc1d88dba80ff00e4260805d00be007c32384b50aae00841d1825d019a012400091b7230a0ec48f0405d8072017c260801f0c8e12d43658049035a008405d85570002094489d841f094e47743d180dd2416007c36584c10c8e01240d68039004202ec128841f093a00040bd935f0bfe1aac17194c31142017c25a85572276129c8ee87a30746009406e800d22a647143788314803f004c00f80390042009402481ad0002455470f91c700ba48ac36384ed0b6a1cac906885311224e548c8968706d50176009801f000200e470f8021006601248e38e23004a0174ac8847f2bf648c463187232a1e42a40998187016d01760208013003e000401c8021009200948aa81ad093a129c945808b241a20dcb2490a88043000c01280490072004c0008021003e017402391551b6a4e74020922b2152555c8c88099238d017601c8021006e13040128049035a017c2ab80010c8e0e443659623096a09ac1b395fb2cc6592c24e83630462550c0f0959f02f6069413280ad0361008602480030002010481980e7004a455c01c91c904be09ec10c9193107220dc41d888924da53fc855803704da417a001c0490042061c09981030d0a00940d6803900be000425b887d000603dc6ea91c7008254d4a2689690502213c803807f073623cc4368033074646ac1bd842d011e45b4367864d059e138c1498ce1101a080417f87650f061de41ac963f0e061d2c1d480bf238a13a42da8560800700840248187026621f4012803900be0004aae81c7109e21b402e8003149a10b40678daf1b56456489291530d9e193446b8934819f01240018021030e557442a88a905d6031a001c0010072009402480210266061c43e81c72aba213c939886d28ba0174067810d0006002c03f8951073622240818685035a44f480a82ef04be263476f80330d9e12748bc893512120b3c1498ce10bd6069426288ad042a2dac1888b64819f0e8c7f790351dbe047c7fd405d804201240c3955d109e21b4a2e9273096e009401c800122aa40c476f80cf06d64642010c0210002375407b802522620174342803901c2070488740e1804201240d680011b6e01240008021200e051484180252262017434281ad007236d407c91c5097e153c22982fb22da0bc4529816314e60a8c8d5405d8042000425b91c680430004010805d096e42a202ec02100ba009401c8001019e038448891250c4a4642070c0010666189489e40cfa88a215445482eb0092009400084b722aa031e12f83148043017406382eb00921a1401c8001288a1cd412f885501ce22a418a802121220e8c7e540218002033c7fd80212029033e1d1849b22f1031e01280490072017c0009067224a126c3268fef012236d48a9405d804a00e40009445109e49cc76f9067006e017430e913d053a2d7a02ed445109e49cc76f80250aae0004082402d896e48ba012c025007201240d685570026000402e80c7005a1a1400f8047273a42a2016c0010aae00e402481ad004a017401680c7806a0b54a6d8ce5295e17e4a49817f09a6132c26a95b5068a1a0cb2d8409081e1e2c26d823b02720cdc10e87bb0fa1017601c800100ba525467293bb295e480c24e8e291baa5b6c705405d896e012401c8dbd004a155c0008e1f238e388c199815708920994020922b075e464416380cf0e4e48bc747920c804b00e401a804900023c3c25b802502ba4eaca6d806f2322471c1998299008211240a94025896e00e4787800101c20094672919100ba471a012c0391e1e038425b80c700ba0092070c039275601242ab80011686033c016c84b096e40c4016922e818f00040248ffb0aae464c425953f230900960008557109647248db8025173652ba012c0010aae212c8db91c9004a471a02ec5570002031c42580e123e2478435d805c81c30124000829d00e62d7c90740c785ca01240d680390d0a339402383330c6600a4224829d00820994b158052815b052c0a29014809312dc01c80c70202012406380390aae0004070910d1b26035487e4049818e02b402480390002038488690e709821b2c3238ce52192128c132802b0e81040603d8088818f031c00080e11d1e439a070c07b0071031e34280390aae0004056807b1b2e364c87e81c120f902b601c800100f6442a052d4e1052a258c47383ad283d015e35e844b188d00e6009800100ae155c0098001014a13043658647007201f42e780c7093a129c772809d0332198441b969d1d521a1ca4985f908a100e600080131de601f40098001014a))) (q (ReplayFast.packedGroup 6 0x71e0008e5a8373000472541b1800239420d7c00119e1069e0008f3a834700047d2419d80023ed20ccc0011c91065e0008f248327000478e41918002395a0c6c0011ca9062e0008fb8830f00047c3418580023f020c1c0011eed06060008f5282df00047d5416180023eca0afc0011f1905760008f8a82b700047a3415780023d320a9c0011ed105460008f42827f00047b6413d80023c52099c0011f4d04be0008f9c825300047c1412780023d3a091c0011ee504860008fae823b00047db410f80023eea086c0011ef904260008f48820b00047d1410380023ef2080c0011ef103ee0008f6e81c3000472340dd80023d9a068c0011ec9033e0008f40819300047ae40c780023d82061c0011f5102fe0008fbe816f00047ba40b580023d8a058c0011a7102b60008fac815300046a3409d8002354204cc0011a95024e0008d428117000469540898002355203fc0011a8901e60008cee80eb00046a940498002353a023c0011a6101060008d28807f00046a040398bf64f0a012c7490cb900860c4849f146a1dcc29388f8803f16e44d0401b8a4230c4650401980023e02009c001089621dc18c826105c62edc7b04003803e12d2000c0030002004c8e180390002000c009807f003200fc913801b23d65114312884f22a221b46de8f0f205a3644852401b802601fc00c803f0006000491382eb0d6e28ac450926d24cd004e001801313e2006401f80012392000400c803f00720094010807b2da6006c8c993ab02ea0594024401b8002006401f8039004a008403d910d2da647c422482b704e60b9417d801b016242aa00dc019007e09cc17d82e5000200e4012802100f64434b6991f10892006c91685430b8e12fc02f865b02ca058482e871303aa03e41a68a9a804b006401f8039004a05d40b7816502f20122012c019000200fc00d922d007238a4712930f09ee1c1c03d9193069a09ea00dc019007e006c023803900f601d4ad482bb05324bcc427885111124e0c01280c3004100960008019007e006c01c807b0afe01d4320802521560aec0ba804700825b4c9d591f10192464a012c02500eb006c01c807b008e15fc00c803f00060004913910700ea1adc175862510aa45444548dbd145647aa023c0010006470c00c803f004a472200dc047004a022c023808921a600e400d8019007e00048e491f100f64434224814300f1022601c801b003200fc32d800100f6024c85580a90111022e0238003002627c40454093804a011a045c08b0036006401f865b000248cc04480b52391022e03d8038808f011c03fc019007e000c009800101c6489a03cc18b01ce4fe43954047803200fc0018001244e00e400d8019007e000c00091c30d6e4b841758855008e22a48528a2b23d63c3c3128020808f020c6554039803200fc00180130002425477b401b8006006c00c865b0006004c4f880468037000481640198072133c045807f00f212ac6ba8093003202743c4844d015a12fc04c801b0006004c00089f1245a47c4919804104be1f4c05a82af29ea04ac8198415232502b604c808b0006004c00089f12391027625488c30af100e604c8079012606b4045807f0036000401c86031c52472490786d91122464a04cc01900f2024c0d6808b00fe017c00d820500020cfc26086470d9654b4b11841f068636fca5e8d7504d612740d2817b08da11340f0825f16c90066045807f00f2017c26684d30032191c08784b48033022c001801b002627c42e385d30b5e01e4049807f00024724916923304be010439580b5003221544299033025622a49ca83a30b2e10540ce8c1923e1024e0458003002627c4049808b00fe01e400080990982191c36596230db201ec86c409980f2000403d910c812709cc045807f00f2017c00d800100f6364c873910d0806130436582db27ad022e03f80790036000c000802b011606b404984c10c8e1b2c70980d52412056c25186e08127024c045807f00f2006c001800101320bac39a944501ce215445480c7205a0e8c8f54099800600048e1409380060004913408b811601ec03c408b8006024a03fc001011601fc906408b8002000c9128079002627c4917807b2216388c70f91c7094e59ac8a395c101a240c203fc001238e006c03c8003002648944f8922f0982097c015807b03061b1c2e38543025101e600980011dea006c0018013000242547788ecb1dee130432386cb297a01e476c807f083e127425380fb1dc901fe00980011d02000c77885af0baa171c74b817b193901e6000801300063bc484a8ef70d96191c6878d0b0f2a5bb4209867b05323aec2fa85ef283a01742ea85d30b8e3a5c77c8ef3089e1b146bf405d8c8e1b2c33d8c41083d00b6a64891b1fe90096001801313e1006e012802d00ba006a039cb3903fa17c4138860b08b608da02ecce50006000402e9227000600048e18e15292a1a14a228851117209e4904920310950176a6d82d500f600d4b6995a92da20cfc01c8049800244348f8903321565adc8e440398006004c05380e2803700b400180010036387c7119225241a01ec8858039014e48ba01cc4bd006a017c8be853b2cc5006e241802d000600048e39225094601ecb6996db22160ccc917807300364642016c01300023bd40018013000242547788ef70982191c3658cbb0d0e53bca4985f92936) (q (ReplayFast.packedGroup 6 0x3024094864b013506360f5842f019101ae03d806a8217155c085406b833209d407b818d00d61a1402f9381032204320ccc18d00d60b3c342805f1ff20adc023802b1f8a04fc0c8c4bd22fa1c3425396630bde47d44f2418d8d0a0b3c17d82d505ae033c0f681e503d61124173826b04ca2e8c35d846d0d9e2eb2072c1ad01c502ce2538202814f12dc03bc06501c6029c03280e3034603b400c86b70166031c01a807f0d0a129403b873903e620fc454870d22fa598c2f9884b188636f482a82fe8167019410280e3014e00640d184a501661adc342807701ca0324135826520a2135c5e2826b097a5a7c32d805f006e57ec950870d28a215942ef908d031a2bc42b480c70b7e07820c6c1bf037a2eec9288a7a81cb02cc35b8261056617b4070d05104d603d426b8b8f00da22945e28af1037e0c72059c077094e12dc05381f2815f01ec06740798b7e03b44f740778d6e180413e8043279a4ed447082e3108201dc03c85eb04ca00d424186852c9602bc16381fb29424eac4fb82712cca389c11d835f04460fd4a4b40afac9603ec351813d09ee12dc10740798c021adc02193cd11be20b412540778d6e180402193cd11be20b447288e11082099431f85eb2c96078435181db09ee12dc063404580ee09b418381b9015e073432386cb098201dc07093bb0cfa524c2fc94af0d0e08240d8867b07860394a3881910332011431580790a0623049b593250bce077c0c687f50d1d01e613284d317c901160c88077015e0734365864701c217e433d8687292613049dd80e528e206e413281b10cfa00f403c81af008a12d41b395a703fa2b1430480b303662f8454085d901da0a520d9c4dd0a062304387804f264a179c418941e8333064403b80af039a1b2c32380e10bf219ec343949309824eec07294710cfa36cc0dc8265042e06c41048cbb0332063417e83c10a022f6c63d8c85044a0efc6374199898217343d88be30672578a0c8c077015e0734365864701c217e433d8687292613049dd80e528e219f41e181b104da16fc2d88295031a2bdc3d88338815f03849dd803d0bf2082434280e10372371c05740778aae01dc18940af885e066203bc1b103720b6416e807704ca08240708079035e01f42698903052e57ac075818d015e06cc0c881c718961b0439d8bf517422b4a16ec4c118590b6607086cd0362312c36681c700ee082425180e100f21cec26a8a1d09ae037c0c6803d184211f2150c4d509ae329a13cc5090a1e1bac1ae9392815f01dca9686cb0c8e02bc4668ab8815f071c11e80ae80ef06c403b81c704f2063426080e100f206bc2db873b094a00f42538c4b2cc6329c6b9860484f3130403c81af0b8e09e43669147114e232c3d8850508820fb49e08785103109e626085c7080a09e40d881c7047a06e439d84c10a864e340cc80e100f206bc3658191054200f425394112cc617cc9ea84ef13ae1e0494e4279838e06c411e81b90d8a1cec2608543271a06642e3966b00f206bc85386d704f21b2c0c882a112464b044eb81e32dad09e60d882972ca603ac569423d87d24a0c85341c58aee10242ba40e181c208f40c681b1061a08240e28862847b06e416c81b1061a0824070849f04c208f40e688210c021aec0cc937f04f2064446f811f105a313c0e3423d8372038413082d9097e01e40d7826b00fa08f40c882b3096e09b42a18cc7271a4f5416e89a8847b063c11e42d9862a09b484a81cd01c2085c25f8543271a066415185c700f206bc0dc82d904c20c3c0c885ed064257249e9864f2a5e09ac5ca432184d626a2187d52d0d9655e418789d4863300ac5a088830dc50c5610b830701c206c40dc830d0412128402190f7106e49ec41f88a904be00ac1578fc510ee07340e387b1066a185211ec1b10d96071c43a823c861f1b140e3430d81c20c3c18a81cd04c6129c8a3826b036212941864315861e155c84a4313a12a0732187c4a7097a038413181b1094a0c3c135830d01e601f2187c30704d90c360d884a706ee3dec0e34307896e0642182c2a32e0d08463918ae280a70a7c002403182824c1a004c331028600c4157825f01ce0864051821110be002441e80528433039c446888f10be20fc9b7800704310c0e2da865d03123712000c00126150bfe0008a4485f300046f142f180022c82152c00105490bb60008c8e85d700046d842e980020f32172c00118050b6e00086de858b000493b42c38002171215ec00107cd0aee0008d4c856f000469942a7800234ea14bc0011c810a560008e44852700046a4428f80023cd2146c0011e7d0a2e0008fb0850b000479b419580020652141c0011f3d0a060008f8484ff00047a8427b80023dfa13ac0011a6d09b60008e5284cf0004793425b80023c8a12cc0011e3d095e0008f2084a70004788424f80023c5a126c0011e3109160008d22848700047d0423f80023e5211cc0011e6108de0008f2c846b000479e422f80023cba116c0011e6508ae0008d24843f0004795421d80023ce210bc0011c9908560008f8e842700047b5420f80023dc2104c0011c9d080e0008f1a8403000469e41ff80023e620f9c0011f3507be0008d3e83db00047ac41eb80023d5a0f4c0011a5907960008f5a83c300047af41db80023c4a0ecc0011a5d075e0008f5483ab00047a241d380023d2a0e6c0011cb1) (ReplayFast.packedGroup 6 0x10400f94db0bd65324006821f016a07b40f280e71531003604b800d028629540d680f8801b06b40d280a10472003412f80e7025a06241ea837f06222b9a00fc035035a01040d2802d00121b2c323806b012e30d449a8c7d015e03e400f80590472003407380f080b306b40d28143066211540bd8adc808300b4004806b012e0cfc0bf401f83d6087c05a81ed03ca007c0f04035805a002432386cb00d600d449a8c7d00b100d601a80090982017c32384b50a8a151c36596232a8201ec020403580121b2c01a95cd05aa0b3c016806b00b301ec339815b019e04dc0a84035805a01ac04b867900f605fca70402d9b72002403580970722002436582d72b9a1dfc3238d750982017c25a941f00120b5c61a959f00be00dcb3182308013002404680dd030e0b5401a802d00d202740358097292652bc2fc807305a613541cf82650b0a0164a4b408d805a0024046818704be0162046c00900d601ec0c080e7040a01a404b823f06925ab4b44818704be112453c402d80f600240c0802d0f3e08fa016c009030e536c06e825f00d20cbc0358029012e0ef410c802d016501a603580090052025c03d81870302030411f814300d2536c06e825f0662086404680b3860a060a034c009018208fc035807b0302039c0c3809700da099403480dd06620abc5439003171101a6004818700da0994034807b0302030411f844900d6025c02f843903060a74066818b097e02ccb688235199202ea059c009030e09940b08009018208fc035807b0302039c059816f0612016a066c009030e0994035807b0302030411f81430892039c1bf823502ca05842da81cb11024e0c6ce94ae818300240c380c101ba536c132805881830b5c004818704be538402cc00900d6058c0bc823502c202cc02c816e81670024252816e815f1b2c32382d705aa246ca64867a80d702bc05984c100be191c25a86cb2c4601acae4864b29ee0ea403d825902ae01fc14281590746031c10a80cd00320abc2248131041e09041ce8693277d01ae05780b30982191c365962300d6095c6df8120815f02bc03580b304ae01ec093812907460034149855719ca02d409980d5063204ba057c5570166130402f8647096a1b2cb11864b29ee0ea403d80c10082094c0ac83a3015e056c066824103aa381c15782db0d9601ec0ea864700be0ea426096230c9601040ac825f04d62e2c0368aec818302cc365807b29ee017c260864b0aae191c25a803707220e8c7e380cd04821a4c060832b06ae011c11580f71af602c44f1829d073a01b454480ed007d0306365864707521304325962314961c0c33d8b2b07861734adb40b380d600240c580b3032d02ee1ce8c0b03322e2a059c00900f606040c383a3047e017c25f864b009202746df9203013605bc059816080d70024035809d032e01240d783a300f6480c0c381c102de08fc0c080b381ba0c64121406b831a02cc323805f098212d42bf81ad01761b2cb118dbf2276094420f84a723ba00cc1b1875b136a08c467a83a3283e030403695cd0fee3394135806b0b6a06c40f6827b128204320d8c2650fce2e4c1888bbc81670634672824f03b6098413581ad01f20bc40c984a5128202cc53d418d831a01ec129418d8c8e017c26084b50d96588c2bf807b0176075402092031b7e02bc0e980d504a2055c135825f0b62042462a8bd880d715fc0d680bb034a0e8c36584c10c8e017cae695a90eaa006410a82850892062403586ad0782083c14e8b7080d70064063806b04be06320d7c57f001205840cb95a9074601ec320817505aa08fc0c38181034a08d406e84490262062412f8ae1134e2b620ccc8c12835064602f8044831b0a140ab8121034a06245ae89a716e101ae10a82af018d002600481af00d60634019806f292a480ca4985f906be12b20c6c19104ca09ac0c68ff9008e06620c6c68503b207a40e0818c835f01ac004803300de369c1d1807b03221a1402f81b70c9a2d0ca3b826504d606640ec80cf03ca087c0f081c1094a0324191858b016906660c886bb00d60e8c03d8685270206640ae82a7038106661578b990d9e13542368b8f171a129422481d2801306c400481ae814b1934b4f8429092d002603d81910d7601aca7080a5270206640d981090012080a0ccc0372cc6042c0cc400980d601ec052938129c200dc0c886bb09d200240d9815d145a06620d9c685036a15a429640a5806e1934a3b81b70d0a07640ed80cf2a7e032425e81b5094e45f4b31969f0db255ac05241af836209ac0c882650d0a0bec03d81af03660b9c7fc81db019e039c07c8a76836700dc342805f02a20adc023813d027e12f4253917d0e1a598c2f787d70422136c325820f10e6048c181823683630644035803529b61a1426481af0d7601ec08593bb033106be2178fc5005204f20ccc0f9021207fc0f984a500f1064607b8275032207b490193bb04f6093c8b4810c83231a140c8827501ee017c01b9381021a12f40da84a722fa1c34b3184dd2ad65a7c4bf419181ee1a1402f807b03aa06441d1824f2702043425e8037094e57ec950870d2ba618742f787d7003208bc3258303025106460c89381021906460a980a1054601ec0ea820500d606441178da7049e0bac073826b04c62e24b568a74832312f403d81d502a609d407b805f070e4c44127889910e2)))) (q (q (ReplayFast.packedGroup 6 0x5bc00a8181129603b43cc8846813b02740c08147056a252c42493950892072c076816e813b02740cb80150baa02c2057c23f013b053415a8b9702dd00560b78003031602bc0c285b7013a1acc092873b094a005205dc003031605a40c2816f013a02f425284d5052102d625b8160816312e40b040af8006062c25d810302de0286367809d810e090c04bc86301de2382048c2a119bd021e25e840480cf000c03e4053a5062c7a024c053027d00be25b82808007000c05940138f621b3449885e7041a12cc32780d7122d000e25c80b30976000c032802f0501000e03380490026000c22c84bb05720cccae3825b00d305345cb40678092015e25d80c280930194017c0130006150ca68878912d6565c2e884bf12121b3c96581e3103a4ab4239949b01a610acacd401380f6011400c80270006004c107806309760a2c484811f0c9a129c10a809103e635b41424013808e009c0018909093a129c02981f302c2503c0c794f71072085414288452ad9000e0018013033a083c059802f00321b141328049018e09ac41981610d96191c49581a280930a7c0ce94af0bf20f7c24e80bb00a60b8c0b081df0d96191c34387b708a100be009802e808f12ec14540138166000c25d8013016e011c140829f097e150c25a80bf057601942e586c50092247412e864f00ae1a54b6285a30336069c1dd806702e2078c19982df020d019e2a184bf2596019a02bc5430b96247405b8281053e019402b85770aea331cad9853306660b7ca0281a680af0aec61040498502040c36891e5093a014a023c0130502004c05b829f2b8e030c12d82c3172d004e2e5854312d601247508013020208dc0a98213089604ec023805703062474365809d012e260c4be89750ffa4cb202bc04712d6004c10985cb02a60ad40248ea1046e04ec080844b0a861af402b81e3138e283494e823d2581015e97689830cee25b2023c96b0026084c25f85cb02a60ad4080844b008e150c96584b52a5a192c237864903061af402b81e300cf4c3c26d8b9080af12fc2a184b5008e4b2c0338669112d004e4b580491d4212fc009805700d254b43258185030e08fc64682350f7a0e7421b808680d3004c4b580491d42004403482ef047e0274050815e80d3004c4b580491d4201a4057808f045e02749c440af92d60124750801300d21b2c15480af051a4e241ce813b03c6280498389f910860c2c06240af92d60124750801300d2004404e9389051e0286ae383eb05d21cec4c2409d8b961b2c0f1823d25b101a60c28187046a112c9c4839d133227e202bc01312d6012475096c5033e015c04b8069047d025e36583a080d306140c3823508964e241ce81d113f1015e009896b00923a842e585432a5a06140c3823f191a08d41ce813b010e078c38c8ae4809312fc3ba83b508765b12009c96b097e1a1417d80490c96015c0098775076e066cb624057897e150c02484b512d6172c05082ef0d7a0a7c173805718022ff433486d7180a08f40f187dd0fc6312202bc0b10a8612fc965866b0cde19c44d540139d421a1417d8057051a023c1ce813b05ce01a40098b0680af0aa475084bf0a861a1417d8049096a015c1ce813b010e078c97686711605021e2a185cb097e021c6068c0b0fd61f8c60786691821021e25f864b0b96150c25a92cb0cd619bc33889a50dae073cb6287bd06c2566a02bc2a9097e150c25a8685045e0b9c225808700ae19ac5fc4087897e150c25a85cb010e19a41ec86710e360452043c22b0a86172c25f92cb00cf566c853404992d6172c2a180610092019c1548097013a08bc35e82e70896021c4f489c113c24a740f386d713da10041e589dc813b0aa41ce9389138a27f404e81e313f102763f587e314024a7450240978ff622c4b62408785ce112c4ef89c313c1019e050815f05ce08f439d89ea8093018414682ef011e04ec173806912de004e0b582668007004c02480e5097641fc15d8002809312fc2a1938d0092000e03185cf097e150c9c6800312164b2c83f870702e2036c04b850d13ea0da43de4013802600be05a828a8027242c2e7806700c619341d48091050a00645db80c704c206743628009008a0ac4017864d015201fc1358013042a0b343d3808717322e4c3c886cb0d022e743de87170f95004e3628009008a55b4414801280cf0b8c25f890b013a01fc054819d015e12bc2a7854b016a0a2c00c80c102c21af417a8067018e1d6416481fb07ed019e1328009008a009c054807f056202ec18b88a3108a2cc4033814f04b1030600480450b9e006420f80c101771b1405d40c180120114054807f05320ac461a967f018d02ee1328317114a4e0c253940f03e502d625d80b380f60112057c09d097e018c9c684b502c2193414580a70081027648585cf097e018c2a1907f271a12d40018287293a107404e84db198e025a04ecb3b0ab9025e1138de6811b0024199828b029601ec13f4073819e076c096821e80d710c41f7840b271a0ed2012c189004901a61ce814d08d1017e25b80c280b312dc13f40418976011201ac009005b12e4022400d89760472004c0090982017c32384b5001a1544a5e86cb00d6025c06580370012130402f8647096a00342a885530d96588cb259663003f0d8caa0400d801a002403580970721003601680090d9601ac04b8035035a) (q (ReplayFast.packedGroup 6 0x30c13d93d30a8e152454b828f03c20acc13084bb07aa00e2020c4bb0f5600e6022807b03a5008e00d8015001e005c0a484c1007211e40208093090a4f4c2f0959d012a008c9b6804e808300543668a1b004a135400a81490982028439d80410132095c097812905e6248c24f808d166e049c0a780b28083135406f401b8022005c26a801f014200543668a1b0292003c260871d0eaa006c01c8567096a193c9e082c50132024c03880888073135405080150d9a286c00795fb01f22e849b68045004a0774ad992e915d2053c12b80df0325007e277941318c5006e26085090a36024c06193c1096a159cafd8040802f004400780a1002a130426c847308ee0d8c00b84af0c9e56b42ba96532a5e006c01c83710e623184049401b802a005c32780110982136423984af0aea54bc05095ad2ca604ac329865108ee003c00d801f28425b4c0e28045004a1f443a783690a1e2afc02b4025814a041200fc765002a130426c847708e612742f580a10f1a156400f8d6f258607c411080250156012c024825b027a0aac1264049abd6012410e404b82ba0a0c155813e8093020c014804312e25092012c19303fe030c14780fb02be00a40218083073a0aac403401f917a2afc0c981ff01860a3c07d815f00520e741558111286a2454470886f0cca12249c192fc803754bc95c83eb073e09e43c684e7142201b416f4017802a130426c800f08ee0d8c23980110142588ca5e84b5162615142a38c0704d6005c38b85fd272617841ae835b17b9005e0508015001e315426084d908e6005c2b59653103a2afc22281e3032604cc0e98c89051d005e00a84c109b211dc23985eb014215f4a97878d0bba2be4174804500f601bc07c807305322afc13181930266074c1ea828e8023003c00a84c10142191c3659623096a15142a38011002e11dc00f4017802a130432394bd001201143658ab90cf621d43ca856b0ace0ba4a49826b0f9100462608647096a451c20f82310ac611ea007c4a7002a003c365800905b9003e00780110321003e00784a7282217cc01e9663014200548a3837709822ebc242814900ea0aec01f80fd08ba1afc00d4011801e00f4b3184ef094e50442f980a1002a451c1bb84c1175e005c24a849708ba492ca4187d706d2004400a84c1094e005c24a80a1007a598ca4185d50ada0da48a3837709ae00941248090804b018405081d704ce043c056828d057a0092008c06100c613bc00a91470982028426c8699002215cc3c0929d127e0ba44b64011896612c40308063098215e43b1806b256a282451b817103ad003e25380a1002a130400795fb0091003e0078497014e181c008870a801f003c025847f290651443038492814f2ebc24a849708ba181c2424049802a0284253914706ee130423d847d18c6003c0088495092e492c285860706d254bc3a7807d008a451c2ea8e2d0afa266416082e10156291c0564015802a2fb40248bd080d31aec086404d8bc60032024c0150162013403480c903fe155c0d680e3094a01245a980a680d301342ea80a1094e1c34621826b016a07840f681db04ca1294b51404d8aae06b407185d50142081403484bd094e1c341358c2b04c612ec05a80bb032609ec09980c31ff21d7407980fb029e02b43d481b5009a1e9405c8aff0ad2558205dc4a5178a29ec075852b0a6e096c5e18bcd01e64a0a05ac1dd24964aec2a2857680d308142ab81ad01c602c42ea80a1021a080c09781ff04c20ac425d8ff9050604fc05a841300d2057205ac1ff0d9e04142db873b04d603ac95140b1802a06b42ab80e30792093c8b4827a814b0284133810f2bd602b2026c04d014902be25d825a814f12ec14140a1813a01942a184bf032212d4327825d0b8e011400492cb000600dc54293d32b821214987964b2b6205e438e83012842253c26a80d88123082c524874e811b170c39d86c5012101960028015013a0114004807702160a2a024c0490219014e2e680ac800b00b42ab80150012029c02994e105320a04132806505ca034413982e7000a5ac417d849d011a4a841148aea80cb005400480a705021aec132803700f609fca7082051ff24e0413580b705060b2c8be84a72cc60234199945115f611242ee86d115de203c574405380f6002400a80a700a60ccc13f828104d2030a029c0a7001205cc0b6816304b6069c06180a7001209fc073878f10be20f439c8280802b00540228009020602d4010c16f030e0054022802100f60602010c021032e03ac00a80450012040c02996d3047e1124132873927b20722029c021035a03e40cb8015008a002408180dd0566014c11f835108aa01b476e4053802a0114004810301ba00dc159825f004206b407c819701d600a4516818300a608d48698185089e1b0c2e1831d13de228c24e8889254217ac98d4053802a01140bc8021035a03e40cb80eb025a09ac5284021802a0114004810300f656a40c3818100a608fc16880dd02de57ccb35877b046a090c010818a80a70054022807b030205d4af9966b09ee05bc11a8243094a4c3c2c5818a802b061c0b7809d031601940c084bb020600542ec80a0802b12ec08180650302027400a823f016206142ea860d02e2556c3ca90f3017612a42588235032e0f4c09a805280cb01941c5409d80ca019a00ac3bd056a02742d780af032e) (ReplayFast.packedGroup 6 0xc5c0ce82e30025008e002804500f6001c00581570032005c03f801f024203b40118739106e49ec43181f3040e13b2011c007000a0114005801900f6055c00b801f01da04842dc828b00fe064401d8285034a0624b3881f309da129c0fa8039094a09949538b6680170014022807b0322007c01d966b25fe264427b95f302ea56a425283630016042c26984d5099616b4ad6857d045200845e488952c462c4c0aa85450f1a1fc46038bd704ca1bc45f981d5021a162c117401f800e00140d180c325fe264402b804500f657ccad4800b04f605ec0d284d504521b041328b6a80230874a23822c801b001c0018157097e00641458005032201146de81a104de08541428693041e33242248277073a0be43ce8c748017001408582550041001e25b805f000a12e4022803300f60a0413f85bf094a099407693e3107220f4444939511d62d041998bbf1b7a02dc068826b053600acaca85eb2ae2120426984d509d20d2c5f14005801a001c002800302ae09640738065003e011400480370516068c07c8011094a008c012819d0d9a004c00c82650d82002c54181a913dd00963e285c30e761afc09c8acb09a22b4a011c00d000e068c2528005000603e400f804502ae096407380652b22067409c86c8803f02740024011801a001c0d184a5000a000c07c815704b2039c03284a72b2206741bb86c8800f00b40028003000e007c0e984a504a603ac07c84eb001a002413f81d5001709943608a83157a2ac49568a0b08e6129c5698acf265e18645684007800a001c001819301f2129403c84b9008a002412d86c1049d001e0738011003e0014001857f01f2008c2528079000e217c41d883d11d2016c31c885a800f16fc073814509d6129408b888124ea22d42128029063e1e3c1c98ccd0146002c0038081107e20f41848375032a23ac43c887b10b6234c39486390c3e185c12388228047039c0148065097e02b402987b109b2127425381ff0086015441f88a90972011400480370186004c13d82e304ca1b0418d8a83088a578a008c005003e000c01180e7028a03e4012849d094a479401a8010804b0014001802301ce051407c85c113de1afc01a80c309d6260447488ef1076435a011c5c10f8a00140328003001a064c07c82f10e7612944f786bf04b60024a7b8875008a05f44348a62803f001403286cb003e001403286cb00060164002806500461b2c017402381ce051400280650d961b3425b80bf113a22049c18739018500462e6800300a6030c3b4811904f50016008800d000a096409080232bd607cc42580eb002e0114af581f3094e031c04f8215097a129425d82630e1a0a2cb5f84ff107220f442288eb17520674079811f02ae0a940184023801a001412c801100460a2c0128045007a07cc253823300f6006425280eb01f21b04558403d8242218c47088410d46099400c4025801a0014023802389820034002812100fe096400880090c8e1b2c022801900462e5c0a781412bd601840dd815703e6009433d40238012011414c82b103ee031a002c023000900960fc8086804700d400f800d004a12e40228037004645f4b3187231431008e0118010804b004401284a70047008c10d84b70505009626084b90322011425a95fb0022008c25c8045254216c401280eb0982003439184fd09b612dc1408283092601ec34f84a504ca09fc07c8ab7155605142c393f68073129436090fa804b086c011c4b70239007e25b825a802f00240b080770515005625c8046802300340d184b9008a002402f400f85260264381400d801a018405080110326003c07c93b703a605ec0738952801f028400a800d096612c4031800f0982175401e86cb00ba0f0c3c483c125b20092008c011001a0644050801704ae218c4708841281e093a00bc00d032201840a7801100c6003c05095eb007228e40914011801a06440308063001e028410181ff027e053c51c8038801b003c008800d0b5e174c0118017040607fc141810501d612941924017801a005c0088015094600fc00f8057009100fe2e985d50b5e0054050803f098257ac1498099023a181425d8049ac96011201fc04304ae094c13380ed0a7d003600b8011001e028401e803f008a003412b82030326178c129400d802a005c0078011007a028407c800d025e08040ff82830212012407585b907be2b1c2f680c8801b005c0078011007e011405080572bd60032020c0990bc6022a01fc03d0142005401b964b06c60bf401f8049008200e2024c4e9098207bc097810905e61eac1164041805213a426093ed107220ec02495eb0126030c02082f3051d012601484e90982026409382f3087a087201fc0a101f2095c101819304a614042dc80ed158100f605980a1015e015c25d82832bd6047201cc12904f657ac08640178022005c2ea85d3004600e450d800f006e00f423b804500ae0284024812f020a037c01f40498142010c0268253019e075c17b827e8073003c00b803909a611f201fc203020a0a0c07580508073005405080230baa130427784f505fa11cc2b18479003e12d4328864f058a127c1b1860501320914045850101d22aaa011c5d501f1007e260803f0126181200dcbd704ca04a40868919011d005e0508015002e1b3450d81490bd6004400784c109aa007c284801b0046146c0c981330126))) (q (ReplayFast.packedGroup 4 0x3f1c97f85ef2c460034a0e84b5003a264424e8003090632fc0d584f7007652f41d981130ba61fbc43a8cb502ee00440e18a488023000c056810f051a075c2c582ee801b001427b803b065a0c9c1b283571d2658e407f4001800e191c001848309820024022800528fa54b4b2c90a7119a000433c887513ae275431c89a88017000c0038009008a00340d1800b0242218c4708841281e0062005c0070012019a001c00500160044001966b0485000e00880130006001c002966b0402044a009c007001201f2008c007002200340f993bb094e00640d180070d96002403e84a520a24504362819c8023002c003803502c1002e0038009008a002c25c8685000e0014054807f03e6026c25e870d094e1be437b80650c21003601a800680170014005816b0baa000c003803b1f8e53bc2eb966b09ee16b439f826b003607fa005c0052cd607fc34284a500ca01a40ff8109025e16e4076800700120114013800513de58fc45f880b002206241444007800e001400580272cd6007c0068283002609fc2f186e3023a20e43bd88450502046c1994013800a002cb35800d0506001c00f8003023a025c140400d8976001a005c015000f001c005828b000a011400c801700461b0400680c704c20bb4159807b02ae007c01d84a501ea038445284a71372) (q (ReplayFast.packedGroup 2 0x1c00480450082024a006c005000e00240068ded00f90036003800525fe17bc0108065001a3f1c001877d0f121e54336931d024a00440098545283a003c04982ad0111004e0028167132100460028e6713221274258808525520042000c00b000e001497f84f729de004c1358000802713040038647000a) (ReplayFast.packedGroup 1 0x1c002800b000205243658fc725fe264427b94ef00ca17bc15f84d11bda15d4001941c8003002c00080051322134c00640038006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40113 : (runProg 6 (evenMask 217) (s40113,get4 s40113 0) p40113).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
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
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 46] [58] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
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
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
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
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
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
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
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
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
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
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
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
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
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
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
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
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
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
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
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
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h38 h52 h68 h71 h72 h88 h98 h104 h108 h116
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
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
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s40113 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3299,Z7225,(R u1 Z3 1)⟩,⟨(R u65 Z875 65),Z4498,Z7726,(R u65 Z875 65)⟩,⟨Z1538,Z5427,Z1538,Z1538⟩,⟨(R u52 Z2600 52),Z6522,(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨(R u1 Z408 1),Z3471,(R Z7334 u88 88),(R u1 Z408 1)⟩,⟨(R (R Z1067 u5 5) u53 53),Z4946,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z5715,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R Z2804 u102 102),(R Z6925 u108 108),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z3757,Z7456,(R (R Z617 u68 68) u108 108)⟩,⟨Z1202,Z5089,Z1202,Z1202⟩,⟨Z2175,(R Z6056 u88 88),Z2175,Z2175⟩,⟨(R u121 Z2944 121),Z7026,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z721,Z4170,Z7586,Z721⟩,⟨(R u27 Z1402 27),Z5276,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2388,Z6288,Z2388,Z2388⟩,⟨Z3194,(R (R Z7112 u71 71) u88 88),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3318,(R Z7258 u108 108),(R u65 Z31 65)⟩,⟨Z916,Z4586,Z7795,Z916⟩,⟨(R u27 Z1554 27),Z5469,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 Z2653 52),(R Z6643 u108 108),(R u52 Z2653 52),(R u52 Z2653 52)⟩⟩,⟨⟨Z481,Z3545,Z7367,Z481⟩,⟨Z1099,Z4998,Z1099,Z1099⟩,⟨(R u4 Z1827 4),Z5764,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2845,Z6946,Z2845,Z2845⟩⟩,⟨⟨Z665,Z3825,Z7488,Z665⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5136,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2231,Z6096,Z2231,Z2231⟩,⟨(R u121 Z2979 121),(R Z7048 u71 71),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z766,Z4238,Z7625,Z766⟩,⟨Z1467,Z5328,Z1467,Z1467⟩,⟨Z2427,Z6344,Z2427,Z2427⟩,⟨Z3210,(R Z7143 u71 71),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3359,Z7285,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u27 Z938 27),Z4690,Z7846,(R u27 Z938 27)⟩,⟨(R u91 Z1597 91),Z5508,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2671 52),(R Z6884 u71 71),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z510,Z3593,Z7398,Z510⟩,⟨Z1115,Z5029,Z1115,Z1115⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5786,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u52 Z2872 52),Z6968,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨Z682,Z3879,Z7517,Z682⟩,⟨Z1347,Z5171,Z1347,Z1347⟩,⟨Z2249,(R (R Z6142 u71 71) u108 108),Z2249,Z2249⟩,⟨(R Z3100 u116 116),(R Z7068 u71 71),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z796,Z4314,(R Z7659 u88 88),Z796⟩,⟨Z1502,Z5371,Z1502,Z1502⟩,⟨Z2451,Z6440,Z2451,Z2451⟩,⟨Z3262,(R Z7172 u71 71),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3418,(R Z7308 u88 88),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u52 Z1002 52),Z4917,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1644,Z5587,Z1644,Z1644⟩,⟨Z2768,Z6903,Z2768,Z2768⟩⟩,⟨⟨Z565,Z3651,Z7421,Z565⟩,⟨(R Z1147 u88 88),Z5062,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u121 Z2102 121),Z5854,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2928 57),Z6990,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z704,Z4094,Z7558,Z704⟩,⟨(R u91 Z1383 91),Z5195,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2352 u45 45),(R Z6208 u108 108),(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨(R u121 Z3150 121),(R Z7089 u71 71),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z816,Z4378,(R Z7698 u108 108),Z816⟩,⟨Z1519,Z5397,Z1519,Z1519⟩,⟨(R u121 Z2523 121),(R Z6476 u88 88),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3279,(R Z7195 u108 108),Z3279,Z3279⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3305,(R Z7232 u88 88),(R u1 Z10 1)⟩,⟨Z894,Z4526,(R Z7776 u108 108),Z894⟩,⟨Z1542,Z5432,Z1542,Z1542⟩,⟨Z2633,(R Z6574 u108 108),Z2633,Z2633⟩⟩,⟨⟨(R u65 Z434 65),Z3489,(R Z7340 u88 88),(R u65 Z434 65)⟩,⟨Z1073,Z4954,Z1073,Z1073⟩,⟨(R (R Z1788 u33 33) u39 39),Z5735,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2815,Z6930,Z2815,Z2815⟩⟩,⟨⟨Z630,Z3792,(R Z7469 u108 108),Z630⟩,⟨Z1208,Z5104,Z1208,Z1208⟩,⟨(R Z2217 u108 108),(R Z6073 u108 108),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2948 57),Z7034,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z728,Z4186,Z7602,Z728⟩,⟨(R u91 Z1423 91),Z5314,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2403 u39 39) u45 45),Z6300,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3198,(R (R Z7117 u71 71) u88 88),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3322,Z7263,(R u4 (R u1 Z37 1) 4)⟩,⟨Z922,Z4614,(R Z7822 u108 108),Z922⟩,⟨(R u27 Z1565 27),Z5478,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 Z2657 52),(R Z6648 u108 108),(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨Z489,Z3550,(R Z7380 u108 108),Z489⟩,⟨Z1103,Z5009,Z1103,Z1103⟩,⟨(R u101 Z1895 101),Z5772,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2854,(R Z6952 u108 108),Z2854,Z2854⟩⟩,⟨⟨Z670,Z3854,Z7498,Z670⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5141,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2235,(R Z6110 u71 71),Z2235,Z2235⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7053 u71 71),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z775 u71 71),Z4254,(R Z7634 u88 88),(R Z775 u71 71)⟩,⟨Z1475,Z5334,Z1475,Z1475⟩,⟨Z2432,(R Z6373 u108 108),Z2432,Z2432⟩,⟨Z3234,(R (R Z7155 u71 71) u108 108),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3376,Z7292,(R u1 Z101 1)⟩,⟨(R u91 Z964 91),Z4722,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1620,Z5539,Z1620,Z1620⟩,⟨(R u101 Z2732 101),(R Z6888 u71 71),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u27 Z522 27),Z3603,(R Z7404 u108 108),(R u27 Z522 27)⟩,⟨Z1128,Z5038,Z1128,Z1128⟩,⟨(R u104 Z2042 104),Z5793,(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨Z2887,(R Z6973 u88 88),Z2887,Z2887⟩⟩,⟨⟨Z686,Z3883,(R Z7532 u108 108),Z686⟩,⟨Z1354,Z5177,Z1354,Z1354⟩,⟨(R u101 Z2311 101),(R Z6150 u71 71),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3105,(R Z7073 u71 71),Z3105,Z3105⟩⟩,⟨⟨(R Z802 u8 8),Z4330,(R (R Z7671 u88 88) u108 108),(R Z802 u8 8)⟩,⟨Z1506,Z5377,Z1506,Z1506⟩,⟨Z2464,(R Z6452 u88 88),Z2464,Z2464⟩,⟨Z3266,Z7177,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u72 Z284 72),Z3437,Z7315,(R u72 Z284 72)⟩,⟨(R (R Z1037 u88 88) u116 116),Z4924,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R Z1654 u88 88),Z5606,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2781,Z6908,Z2781,Z2781⟩⟩,⟨⟨Z578,Z3726,(R Z7428 u88 88),Z578⟩,⟨Z1154,Z5072,Z1154,Z1154⟩,⟨Z2117,Z5870,Z2117,Z2117⟩,⟨(R u121 Z2932 121),Z7004,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z709,Z4122,(R Z7567 u88 88),Z709⟩,⟨(R u91 Z1388 91),Z5201,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2362,Z6230,Z2362,Z2362⟩,⟨Z3172,(R (R Z7095 u71 71) u88 88),Z3172,Z3172⟩⟩,⟨⟨(R u72 Z820 72),Z4406,Z7704,(R u72 Z820 72)⟩,⟨Z1526,Z5402,Z1526,Z1526⟩,⟨(R Z2537 u97 97),(R Z6488 u88 88),(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3283,Z7200,Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3309,(R Z7237 u88 88),(R u65 Z20 65)⟩,⟨Z904,Z4546,(R Z7781 u108 108),Z904⟩,⟨Z1546,Z5452,Z1546,Z1546⟩,⟨(R Z2642 u116 116),Z6596,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R u65 Z447 65),Z3505,(R Z7346 u108 108),(R u65 Z447 65)⟩,⟨Z1091,Z4959,Z1091,Z1091⟩,⟨Z1811,Z5748,Z1811,Z1811⟩,⟨(R (R Z2830 u39 39) u53 53),(R Z6934 u88 88),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z3813,Z7474,(R (R Z643 u5 5) u45 45)⟩,⟨Z1216,Z5116,Z1216,Z1216⟩,⟨Z2222,Z6078,Z2222,Z2222⟩,⟨(R u57 Z2953 57),(R Z7038 u71 71),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z739,Z4202,(R Z7615 u108 108),Z739⟩,⟨(R u91 Z1427 91),Z5318,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2411,Z6308,Z2411,Z2411⟩,⟨Z3202,(R Z7123 u71 71),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3337,(R Z7275 u108 108),(R u1 Z43 1)⟩,⟨Z929,Z4658,(R Z7831 u108 108),Z929⟩,⟨(R u91 Z1580 91),Z5491,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2661 52),Z6662,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨Z500,Z3570,Z7385,Z500⟩,⟨Z1107,Z5017,Z1107,Z1107⟩,⟨(R u101 Z1902 101),Z5776,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2858,Z6957,Z2858,Z2858⟩⟩,⟨⟨Z674,Z3861,(R (R Z7505 u88 88) u108 108),Z674⟩,⟨Z1324,Z5150,Z1324,Z1324⟩,⟨Z2239,(R Z6118 u71 71),Z2239,Z2239⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7057 u71 71),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z780,Z4274,(R Z7640 u88 88),Z780⟩,⟨Z1493,Z5339,Z1493,Z1493⟩,⟨Z2436,Z6390,Z2436,Z2436⟩,⟨Z3245,(R Z7160 u71 71),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3385,Z7296,(R u4 Z149 4)⟩,⟨(R u91 Z973 91),Z4905,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1627,Z5547,Z1627,Z1627⟩,⟨(R u101 Z2740 101),(R (R Z6894 u71 71) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z546 91),Z3616,Z7409,(R u91 Z546 91)⟩,⟨Z1138,Z5047,Z1138,Z1138⟩,⟨(R u104 Z2054 104),Z5833,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6979 u88 88),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z690,Z4050,(R Z7546 u108 108),Z690⟩,⟨Z1358,Z5184,Z1358,Z1358⟩,⟨(R u101 Z2320 101),(R Z6164 u71 71),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3132 121),(R Z7079 u71 71),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z806,Z4346,(R Z7676 u88 88),Z806⟩,⟨Z1510,Z5381,Z1510,Z1510⟩,⟨Z2471,(R (R Z6466 u88 88) u108 108),Z2471,Z2471⟩,⟨Z3270,Z7185,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z3446,Z7321,(R (R Z321 u5 5) u8 8)⟩,⟨(R (R (R Z1041 u68 68) u88 88) u116 116),Z4933,(R (R (R Z1041 u68 68) u88 88) u116 116),(R (R (R Z1041 u68 68) u88 88) u116 116)⟩,⟨(R Z1658 u88 88),Z5653,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2788,Z6914,Z2788,Z2788⟩⟩,⟨⟨Z588,Z3742,(R Z7433 u88 88),Z588⟩,⟨Z1164,Z5078,Z1164,Z1164⟩,⟨Z2150,(R Z6032 u71 71),Z2150,Z2150⟩,⟨(R u121 Z2936 121),(R Z7016 u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z713,Z4138,(R Z7573 u88 88),Z713⟩,⟨(R u91 Z1392 91),Z5211,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2371,(R Z6248 u88 88),Z2371,Z2371⟩,⟨Z3180,(R Z7101 u71 71),Z3180,Z3180⟩⟩,⟨⟨Z830,Z4422,(R Z7716 u108 108),Z830⟩,⟨Z1530,Z5408,Z1530,Z1530⟩,⟨Z2574,(R Z6492 u88 88),Z2574,Z2574⟩,⟨Z3291,Z7209,Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3314,Z7243,(R u65 Z25 65)⟩,⟨Z909,Z4566,Z7786,Z909⟩,⟨Z1550,Z5462,Z1550,Z1550⟩,⟨(R u52 Z2649 52),(R Z6635 u108 108),(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨Z462,Z3522,Z7351,Z462⟩,⟨Z1095,Z4964,Z1095,Z1095⟩,⟨(R Z1815 u97 97),Z5752,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2837,Z6940,Z2837,Z2837⟩⟩,⟨⟨Z651,Z3820,Z7480,Z651⟩,⟨(R Z1225 u8 8),Z5128,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2227,Z6089,Z2227,Z2227⟩,⟨(R u121 Z2975 121),(R Z7042 u71 71),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z753,Z4218,Z7620,Z753⟩,⟨Z1446,Z5323,Z1446,Z1446⟩,⟨Z2418,Z6326,Z2418,Z2418⟩,⟨Z3206,(R (R Z7138 u71 71) u108 108),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3352,Z7280,(R u65 Z69 65)⟩,⟨Z933,Z4674,Z7836,Z933⟩,⟨(R u91 Z1590 91),Z5503,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2665 52),Z6684,(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨Z506,Z3577,Z7390,Z506⟩,⟨Z1111,Z5021,Z1111,Z1111⟩,⟨(R u38 (R u37 Z1914 37) 38),Z5781,(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨(R u52 Z2864 52),Z6962,(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z678,Z3868,(R Z7510 u88 88),Z678⟩,⟨Z1330,Z5155,Z1330,Z1330⟩,⟨Z2243,(R Z6126 u71 71),Z2243,Z2243⟩,⟨Z3052,(R Z7063 u71 71),Z3052,Z3052⟩⟩,⟨⟨Z787,Z4294,(R Z7654 u88 88),Z787⟩,⟨Z1498,Z5353,Z1498,Z1498⟩,⟨Z2442,Z6406,Z2442,Z2442⟩,⟨Z3257,(R Z7165 u71 71),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u4 Z165 4),Z3412,Z7304,(R u4 Z165 4)⟩,⟨(R u91 Z982 91),Z4911,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1631,Z5574,Z1631,Z1631⟩,⟨Z2748,(R Z6899 u71 71),Z2748,Z2748⟩⟩,⟨⟨(R u91 Z555 91),Z3642,(R Z7416 u108 108),(R u91 Z555 91)⟩,⟨(R Z1142 u88 88),Z5057,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 (R Z2058 u102 102) 104),Z5850,(R u104 (R Z2058 u102 102) 104),(R u104 (R Z2058 u102 102) 104)⟩,⟨(R u57 Z2918 57),(R Z6985 u108 108),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z700,Z4066,(R Z7551 u108 108),Z700⟩,⟨(R u91 Z1379 91),Z5191,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2341,(R Z6188 u88 88),Z2341,Z2341⟩,⟨(R u121 Z3142 121),(R (R Z7083 u71 71) u88 88),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u72 Z811 72),Z4362,(R Z7681 u88 88),(R u72 Z811 72)⟩,⟨Z1514,Z5390,Z1514,Z1514⟩,⟨(R u104 Z2481 104),(R Z6470 u88 88),(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3274,Z7189,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),Z3463,Z7329,(R (R Z326 u5 5) u39 39)⟩,⟨Z1053,Z4941,Z1053,Z1053⟩,⟨(R u98 Z1758 98),Z5671,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2797,Z6919,Z2797,Z2797⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3752,Z7441,(R (R Z613 u68 68) u108 108)⟩,⟨(R Z1196 u88 88),Z5083,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2162,Z6052,Z2162,Z2162⟩,⟨(R u121 Z2940 121),(R Z7021 u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z717,Z4154,(R Z7581 u108 108),Z717⟩,⟨(R u27 Z1398 27),Z5228,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2379 u102 102),(R Z6266 u108 108),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3186,(R Z7106 u71 71),Z3186,Z3186⟩⟩,⟨⟨(R u65 Z859 65),Z4470,Z7721,(R u65 Z859 65)⟩,⟨Z1534,Z5420,Z1534,Z1534⟩,⟨(R u98 Z2586 98),Z6510,(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3295,Z7216,Z3295,Z3295⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3301,(R Z7227 u88 88),(R u1 Z5 1)⟩,⟨Z878,Z4502,Z7730,Z878⟩,⟨Z1539,Z5428,Z1539,Z1539⟩,⟨(R u52 Z2601 52),Z6524,(R u52 Z2601 52),(R u52 Z2601 52)⟩⟩,⟨⟨(R u1 Z411 1),Z3472,(R (R Z7336 u88 88) u108 108),(R u1 Z411 1)⟩,⟨Z1069,Z4948,Z1069,Z1069⟩,⟨Z1765,Z5716,Z1765,Z1765⟩,⟨(R Z2805 u102 102),Z6926,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z618,Z3762,Z7458,Z618⟩,⟨Z1203,Z5090,Z1203,Z1203⟩,⟨Z2193,Z6058,Z2193,Z2193⟩,⟨(R u121 Z2945 121),Z7028,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z722,Z4174,Z7587,Z722⟩,⟨(R u27 Z1404 27),Z5294,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2389,Z6294,Z2389,Z2389⟩,⟨Z3195,(R (R Z7113 u71 71) u88 88),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3319,Z7259,(R (R u65 Z34 65) u97 97)⟩,⟨Z918,Z4594,(R Z7818 u108 108),Z918⟩,⟨(R u27 Z1558 27),Z5470,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 Z2654 52),(R Z6644 u108 108),(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨Z482,Z3546,Z7368,Z482⟩,⟨Z1100,Z5002,Z1100,Z1100⟩,⟨(R u52 (R u4 Z1828 4) 52),Z5765,(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨Z2847,(R Z6947 u88 88),Z2847,Z2847⟩⟩,⟨⟨Z666,Z3827,(R Z7489 u88 88),Z666⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5137,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2232,(R Z6104 u71 71),Z2232,Z2232⟩,⟨(R u121 Z2980 121),(R Z7050 u71 71),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z771 u71 71),Z4242,Z7630,(R Z771 u71 71)⟩,⟨Z1468,Z5329,Z1468,Z1468⟩,⟨Z2429,Z6346,Z2429,Z2429⟩,⟨Z3211,(R Z7144 u71 71),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3372,Z7286,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u27 Z941 27),Z4710,Z7847,(R u27 Z941 27)⟩,⟨(R u91 Z1598 91),Z5532,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2672 52),(R Z6885 u71 71),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z511,Z3596,(R Z7399 u88 88),Z511⟩,⟨Z1120,Z5032,Z1120,Z1120⟩,⟨(R u101 Z1995 101),Z5787,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2874,Z6969,Z2874,Z2874⟩⟩,⟨⟨Z683,Z3880,Z7519,Z683⟩,⟨Z1350,Z5174,Z1350,Z1350⟩,⟨(R u101 Z2304 101),(R (R Z6144 u71 71) u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3101 u108 108),(R Z7069 u71 71),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z798 u8 8),Z4318,(R (R Z7667 u88 88) u108 108),(R Z798 u8 8)⟩,⟨Z1503,Z5373,Z1503,Z1503⟩,⟨Z2454,Z6442,Z2454,Z2454⟩,⟨Z3263,Z7173,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z239 65) 101),Z3432,Z7309,(R u101 (R u65 Z239 65) 101)⟩,⟨(R u52 (R u4 Z1005 4) 52),Z4918,(R u52 (R u4 Z1005 4) 52),(R u52 (R u4 Z1005 4) 52)⟩,⟨Z1648,Z5588,Z1648,Z1648⟩,⟨Z2771,Z6904,Z2771,Z2771⟩⟩,⟨⟨(R u4 Z567 4),Z3708,(R Z7423 u88 88),(R u4 Z567 4)⟩,⟨Z1148,Z5065,Z1148,Z1148⟩,⟨(R u121 Z2106 121),Z5857,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2929 57),Z6991,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z705,Z4098,Z7559,Z705⟩,⟨(R u91 Z1384 91),Z5196,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2356,Z6210,Z2356,Z2356⟩,⟨Z3155,(R Z7090 u71 71),Z3155,Z3155⟩⟩,⟨⟨(R u72 Z817 72),Z4390,Z7700,(R u72 Z817 72)⟩,⟨Z1521,Z5399,Z1521,Z1521⟩,⟨(R u121 Z2525 121),(R Z6482 u88 88),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3280,Z7196,Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3306,(R Z7233 u88 88),(R u1 Z15 1)⟩,⟨Z896,Z4530,(R Z7777 u108 108),Z896⟩,⟨Z1543,Z5443,Z1543,Z1543⟩,⟨Z2636,(R Z6576 u108 108),Z2636,Z2636⟩⟩,⟨⟨(R u65 Z437 65),Z3491,(R Z7341 u88 88),(R u65 Z437 65)⟩,⟨Z1077,Z4955,Z1077,Z1077⟩,⟨(R Z1789 u33 33),Z5736,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2824,Z6931,Z2824,Z2824⟩⟩,⟨⟨(R Z639 u5 5),Z3799,(R Z7471 u108 108),(R Z639 u5 5)⟩,⟨Z1210,Z5108,Z1210,Z1210⟩,⟨(R Z2219 u108 108),(R Z6074 u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2949 57),Z7035,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z733,Z4190,Z7603,Z733⟩,⟨(R u91 Z1424 91),Z5315,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2404 u39 39) u45 45),(R Z6302 u88 88),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3199,(R Z7119 u71 71),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3325,Z7264,(R u4 (R u1 Z38 1) 4)⟩,⟨Z924,Z4626,(R Z7824 u108 108),Z924⟩,⟨(R u27 Z1566 27),Z5481,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2658 52),(R Z6650 u108 108),(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨Z495,Z3563,(R Z7381 u108 108),Z495⟩,⟨Z1104,Z5013,Z1104,Z1104⟩,⟨(R u101 Z1896 101),Z5773,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2855,Z6953,Z2855,Z2855⟩⟩,⟨⟨Z671,Z3858,Z7499,Z671⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5144,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2236,(R Z6112 u71 71),Z2236,Z2236⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7054 u71 71),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z776 u71 71),Z4258,(R (R Z7636 u88 88) u108 108),(R Z776 u71 71)⟩,⟨Z1481,Z5335,Z1481,Z1481⟩,⟨Z2433,(R Z6374 u108 108),Z2433,Z2433⟩,⟨Z3237,(R (R Z7156 u71 71) u108 108),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3378,Z7293,(R u65 Z129 65)⟩,⟨(R u91 Z967 91),Z4726,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1621,Z5544,Z1621,Z1621⟩,⟨(R u101 Z2734 101),(R (R Z6889 u71 71) u88 88),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u27 Z531 27),Z3613,Z7405,(R u27 Z531 27)⟩,⟨Z1129,Z5039,Z1129,Z1129⟩,⟨(R u104 (R u72 Z2044 72) 104),Z5799,(R u104 (R u72 Z2044 72) 104),(R u104 (R u72 Z2044 72) 104)⟩,⟨(R u104 Z2888 104),(R (R Z6975 u88 88) u108 108),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z687,Z3886,Z7533,Z687⟩,⟨Z1355,Z5179,Z1355,Z1355⟩,⟨(R u101 Z2313 101),(R Z6152 u71 71),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3106 57),(R (R Z7075 u71 71) u108 108),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z803 u8 8),Z4334,(R (R Z7672 u88 88) u108 108),(R Z803 u8 8)⟩,⟨Z1507,Z5378,Z1507,Z1507⟩,⟨Z2465,(R Z6458 u88 88),Z2465,Z2465⟩,⟨Z3267,(R Z7181 u108 108),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u72 Z285 72),Z3441,Z7317,(R u72 Z285 72)⟩,⟨(R (R (R Z1038 u68 68) u88 88) u116 116),Z4925,(R (R (R Z1038 u68 68) u88 88) u116 116),(R (R (R Z1038 u68 68) u88 88) u116 116)⟩,⟨Z1655,Z5615,Z1655,Z1655⟩,⟨Z2783,(R Z6910 u108 108),Z2783,Z2783⟩⟩,⟨⟨(R u4 Z580 4),Z3727,(R Z7429 u88 88),(R u4 Z580 4)⟩,⟨Z1158,Z5074,Z1158,Z1158⟩,⟨Z2130,Z5871,Z2130,Z2130⟩,⟨(R u121 Z2933 121),Z7006,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z710,Z4126,(R Z7569 u88 88),Z710⟩,⟨(R u91 Z1389 91),Z5204,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2365,Z6234,Z2365,Z2365⟩,⟨Z3173,(R Z7096 u71 71),Z3173,Z3173⟩⟩,⟨⟨(R u72 Z821 72),Z4410,(R Z7712 u108 108),(R u72 Z821 72)⟩,⟨Z1527,Z5403,Z1527,Z1527⟩,⟨Z2541,(R Z6489 u88 88),Z2541,Z2541⟩,⟨Z3284,(R Z7203 u88 88),Z3284,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3311,Z7239,(R u65 Z21 65)⟩,⟨Z905,Z4550,Z7782,Z905⟩,⟨Z1547,Z5454,Z1547,Z1547⟩,⟨(R Z2644 u116 116),(R Z6630 u108 108),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3517,Z7347,(R u65 Z450 65)⟩,⟨Z1092,Z4960,Z1092,Z1092⟩,⟨(R Z1812 u97 97),Z5749,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2833,Z6935,Z2833,Z2833⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z3816,Z7476,(R (R Z644 u5 5) u45 45)⟩,⟨Z1219,Z5117,Z1219,Z1219⟩,⟨Z2224,Z6080,Z2224,Z2224⟩,⟨(R u57 Z2956 57),(R Z7039 u71 71),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z744,Z4206,(R Z7616 u108 108),Z744⟩,⟨(R u91 Z1428 91),Z5320,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2414,(R Z6322 u108 108),Z2414,Z2414⟩,⟨Z3203,(R Z7125 u71 71),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3339,(R Z7276 u108 108),(R u65 Z66 65)⟩,⟨Z930,Z4662,(R Z7832 u108 108),Z930⟩,⟨(R u91 Z1584 91),Z5493,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2662 52),Z6666,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨Z501,Z3572,Z7386,Z501⟩,⟨Z1108,Z5018,Z1108,Z1108⟩,⟨(R u101 Z1903 101),Z5778,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2859,Z6958,Z2859,Z2859⟩⟩,⟨⟨Z675,Z3863,(R Z7506 u88 88),Z675⟩,⟨Z1327,Z5152,Z1327,Z1327⟩,⟨Z2240,(R Z6120 u71 71),Z2240,Z2240⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7059 u71 71),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z781,Z4278,(R Z7641 u88 88),Z781⟩,⟨Z1494,Z5341,Z1494,Z1494⟩,⟨Z2438,Z6394,Z2438,Z2438⟩,⟨Z3246,(R Z7161 u71 71),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R (R u4 Z162 4) u8 8),Z3386,Z7298,(R (R u4 Z162 4) u8 8)⟩,⟨(R u91 Z977 91),Z4907,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1628,Z5548,Z1628,Z1628⟩,⟨(R u101 Z2742 101),(R Z6895 u71 71),(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨(R u91 Z548 91),Z3618,(R Z7411 u88 88),(R u91 Z548 91)⟩,⟨Z1139,Z5051,Z1139,Z1139⟩,⟨(R u104 (R u72 Z2055 72) 104),Z5847,(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,⟨(R u57 Z2914 57),(R Z6980 u88 88),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z691,Z4054,(R Z7547 u108 108),Z691⟩,⟨(R u27 Z1363 27),Z5187,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2322 101),(R Z6166 u71 71),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3136 121),(R Z7080 u71 71),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u72 Z808 72),Z4350,(R Z7677 u88 88),(R u72 Z808 72)⟩,⟨Z1511,Z5382,Z1511,Z1511⟩,⟨(R u104 Z2475 104),(R (R Z6467 u88 88) u108 108),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3271,Z7186,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3447,Z7323,(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1042,Z4935,Z1042,Z1042⟩,⟨(R u98 Z1752 98),Z5656,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2790,Z6915,Z2790,Z2790⟩⟩,⟨⟨Z592,Z3743,(R Z7437 u108 108),Z592⟩,⟨Z1187,Z5080,Z1187,Z1187⟩,⟨(R u98 Z2152 98),Z6036,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u121 Z2937 121),(R Z7017 u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z714,Z4142,(R Z7575 u88 88),Z714⟩,⟨(R u91 Z1393 91),Z5214,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2374,Z6250,Z2374,Z2374⟩,⟨Z3181,(R Z7102 u71 71),Z3181,Z3181⟩⟩,⟨⟨(R u1 Z836 1),Z4446,(R Z7717 u108 108),(R u1 Z836 1)⟩,⟨Z1531,Z5409,Z1531,Z1531⟩,⟨(R u98 Z2577 98),(R Z6506 u108 108),(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3292,Z7212,Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3315,Z7245,(R u65 Z26 65)⟩,⟨Z910,Z4570,Z7788,Z910⟩,⟨Z1551,Z5463,Z1551,Z1551⟩,⟨(R u52 Z2650 52),(R Z6636 u108 108),(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨Z471,Z3524,Z7352,Z471⟩,⟨Z1096,Z4968,Z1096,Z1096⟩,⟨(R Z1817 u97 97),Z5758,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2839,Z6941,Z2839,Z2839⟩⟩,⟨⟨Z654,Z3821,Z7481,Z654⟩,⟨(R Z1226 u8 8),Z5131,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2228,Z6090,Z2228,Z2228⟩,⟨(R u121 Z2976 121),(R Z7044 u71 71),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z754,Z4222,Z7621,Z754⟩,⟨Z1447,Z5324,Z1447,Z1447⟩,⟨Z2420,Z6338,Z2420,Z2420⟩,⟨Z3207,(R Z7139 u71 71),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3353,Z7281,(R u98 (R u65 Z70 65) 98)⟩,⟨Z934,Z4678,Z7840,Z934⟩,⟨(R u91 Z1591 91),Z5505,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2666 52),Z6702,(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨Z507,Z3579,Z7395,Z507⟩,⟨Z1112,Z5022,Z1112,Z1112⟩,⟨(R u38 (R u37 Z1915 37) 38),Z5782,(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨(R u52 Z2866 52),(R Z6964 u108 108),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨Z679,Z3874,(R Z7511 u88 88),Z679⟩,⟨Z1331,Z5156,Z1331,Z1331⟩,⟨Z2245,(R Z6128 u71 71),Z2245,Z2245⟩,⟨(R u52 Z3069 52),(R Z7065 u71 71),(R u52 Z3069 52),(R u52 Z3069 52)⟩⟩,⟨⟨Z789,Z4298,(R Z7655 u88 88),Z789⟩,⟨Z1499,Z5363,Z1499,Z1499⟩,⟨Z2445,(R Z6422 u108 108),Z2445,Z2445⟩,⟨Z3258,(R Z7166 u71 71),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R (R u4 Z166 4) u8 8),Z3413,Z7305,(R (R u4 Z166 4) u8 8)⟩,⟨Z989,Z4912,Z989,Z989⟩,⟨Z1632,Z5577,Z1632,Z1632⟩,⟨Z2753,(R Z6900 u71 71),Z2753,Z2753⟩⟩,⟨⟨(R u91 Z557 91),Z3645,Z7417,(R u91 Z557 91)⟩,⟨(R Z1143 u88 88),Z5059,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u121 Z2093 121),Z5851,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2921 57),Z6986,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z701,Z4074,Z7552,Z701⟩,⟨(R u91 Z1380 91),Z5192,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2342,Z6190,Z2342,Z2342⟩,⟨(R u121 Z3143 121),(R Z7084 u71 71),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u72 Z812 72),Z4366,(R Z7685 u88 88),(R u72 Z812 72)⟩,⟨Z1515,Z5393,Z1515,Z1515⟩,⟨(R Z2484 u108 108),(R Z6471 u88 88),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3275,(R Z7190 u88 88),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u104 (R u72 Z394 72) 104),Z3465,Z7330,(R u104 (R u72 Z394 72) 104)⟩,⟨(R Z1063 u5 5),Z4942,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z5683,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R Z2800 u102 102),(R Z6920 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R Z614 u108 108),Z3753,Z7443,(R Z614 u108 108)⟩,⟨(R (R Z1197 u71 71) u88 88),Z5084,(R (R Z1197 u71 71) u88 88),(R (R Z1197 u71 71) u88 88)⟩,⟨(R u98 Z2163 98),(R Z6053 u88 88),(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u121 Z2941 121),Z7022,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z718,Z4158,Z7582,Z718⟩,⟨(R u27 Z1399 27),Z5230,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2380 u102 102),(R Z6267 u108 108),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3187,(R (R Z7107 u71 71) u88 88),Z3187,Z3187⟩⟩,⟨⟨(R u65 Z862 65),Z4474,Z7722,(R u65 Z862 65)⟩,⟨Z1535,Z5421,Z1535,Z1535⟩,⟨(R u98 Z2587 98),Z6512,(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3296,(R Z7220 u108 108),Z3296,Z3296⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3302,(R Z7229 u88 88),(R u1 Z6 1)⟩,⟨Z883,Z4506,Z7731,Z883⟩,⟨Z1540,Z5429,Z1540,Z1540⟩,⟨Z2620,Z6530,Z2620,Z2620⟩⟩,⟨⟨(R u1 Z417 1),Z3473,(R Z7337 u88 88),(R u1 Z417 1)⟩,⟨Z1070,Z4952,Z1070,Z1070⟩,⟨(R (R Z1786 u33 33) u39 39),Z5728,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2806,Z6927,Z2806,Z2806⟩⟩,⟨⟨Z619,Z3763,Z7459,Z619⟩,⟨Z1205,Z5091,Z1205,Z1205⟩,⟨Z2207,Z6066,Z2207,Z2207⟩,⟨Z2946,Z7029,Z2946,Z2946⟩⟩,⟨⟨Z724,Z4178,(R Z7598 u108 108),Z724⟩,⟨(R u91 Z1421 91),Z5308,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2392,Z6296,Z2392,Z2392⟩,⟨Z3196,(R (R Z7115 u71 71) u88 88),Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z35,Z3320,Z7260,Z35⟩,⟨Z920,Z4598,(R Z7820 u108 108),Z920⟩,⟨(R u27 Z1559 27),Z5472,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 Z2655 52),(R Z6646 u108 108),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨Z484,Z3547,(R Z7377 u108 108),Z484⟩,⟨Z1101,Z5005,Z1101,Z1101⟩,⟨(R u52 (R u4 Z1838 4) 52),Z5767,(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨Z2850,Z6948,Z2850,Z2850⟩⟩,⟨⟨Z668,Z3830,(R Z7494 u108 108),Z668⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5138,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2233,(R Z6106 u71 71),Z2233,Z2233⟩,⟨(R u121 Z2981 121),(R Z7051 u71 71),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z772 u71 71),Z4246,Z7631,(R Z772 u71 71)⟩,⟨Z1469,Z5330,Z1469,Z1469⟩,⟨Z2430,Z6350,Z2430,Z2430⟩,⟨Z3219,(R (R Z7152 u71 71) u108 108),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3373,Z7290,(R u1 Z99 1)⟩,⟨(R u27 Z947 27),Z4714,Z7848,(R u27 Z947 27)⟩,⟨Z1606,Z5535,Z1606,Z1606⟩,⟨(R u52 Z2673 52),(R Z6886 u71 71),(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨Z512,Z3598,Z7400,Z512⟩,⟨Z1126,Z5033,Z1126,Z1126⟩,⟨(R u101 Z1996 101),Z5788,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u52 Z2877 52),Z6970,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z684,Z3881,Z7520,Z684⟩,⟨Z1351,Z5175,Z1351,Z1351⟩,⟨(R u101 Z2307 101),(R Z6146 u71 71),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R (R Z3102 u108 108) u116 116),(R (R Z7070 u71 71) u88 88),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R Z799 u8 8),Z4322,(R (R Z7668 u88 88) u108 108),(R Z799 u8 8)⟩,⟨Z1504,Z5375,Z1504,Z1504⟩,⟨(R Z2461 u40 40),Z6445,(R Z2461 u40 40),(R Z2461 u40 40)⟩,⟨Z3264,Z7175,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z247,Z3433,Z7311,Z247⟩,⟨(R u52 (R u4 Z1008 4) 52),Z4921,(R u52 (R u4 Z1008 4) 52),(R u52 (R u4 Z1008 4) 52)⟩,⟨Z1651,Z5591,Z1651,Z1651⟩,⟨(R Z2775 u53 53),(R Z6905 u88 88),(R Z2775 u53 53),(R Z2775 u53 53)⟩⟩,⟨⟨(R u4 Z574 4),Z3719,(R Z7425 u88 88),(R u4 Z574 4)⟩,⟨Z1151,Z5066,Z1151,Z1151⟩,⟨(R u121 Z2109 121),Z5863,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2930 121),(R Z7002 u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z706,Z4110,Z7564,Z706⟩,⟨(R u91 Z1385 91),Z5197,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2358,Z6222,Z2358,Z2358⟩,⟨Z3158,(R Z7092 u71 71),Z3158,Z3158⟩⟩,⟨⟨(R u72 Z818 72),Z4394,Z7702,(R u72 Z818 72)⟩,⟨Z1522,Z5400,Z1522,Z1522⟩,⟨(R u121 Z2529 121),(R Z6484 u88 88),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3281,Z7197,Z3281,Z3281⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3307,(R Z7235 u88 88),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z898,Z4538,(R Z7779 u108 108),Z898⟩,⟨Z1544,Z5447,Z1544,Z1544⟩,⟨Z2639,Z6592,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z441 65),Z3493,(R Z7342 u88 88),(R u65 Z441 65)⟩,⟨Z1086,Z4956,Z1086,Z1086⟩,⟨(R (R Z1791 u33 33) u39 39),Z5737,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R (R Z2827 u39 39) u53 53),Z6932,(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z3810,(R Z7472 u108 108),(R (R Z640 u5 5) u45 45)⟩,⟨Z1212,Z5111,Z1212,Z1212⟩,⟨(R Z2220 u108 108),(R Z6075 u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2950 57),Z7036,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z735,Z4194,(R Z7612 u108 108),Z735⟩,⟨(R u91 Z1425 91),Z5316,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2406 u39 39) u45 45),(R Z6304 u88 88),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3200,(R (R Z7121 u71 71) u108 108),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3326,(R Z7272 u108 108),(R u1 Z40 1)⟩,⟨Z927,Z4638,(R Z7825 u108 108),Z927⟩,⟨(R u27 Z1570 27),Z5487,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2659 52),(R Z6651 u108 108),(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨Z497,Z3564,(R Z7382 u108 108),Z497⟩,⟨Z1105,Z5014,Z1105,Z1105⟩,⟨(R u101 Z1897 101),Z5774,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2856,Z6954,Z2856,Z2856⟩⟩,⟨⟨Z672,Z3859,(R Z7501 u88 88),Z672⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5145,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2237,(R Z6114 u71 71),Z2237,Z2237⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7055 u71 71),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z777,Z4266,(R Z7637 u88 88),Z777⟩,⟨Z1482,Z5336,Z1482,Z1482⟩,⟨Z2434,(R Z6375 u108 108),Z2434,Z2434⟩,⟨Z3239,(R (R Z7157 u71 71) u108 108),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3382,Z7294,(R u65 Z130 65)⟩,⟨(R u91 Z970 91),Z4730,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1622,Z5545,Z1622,Z1622⟩,⟨(R u101 Z2736 101),(R Z6890 u71 71),(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨(R u91 Z541 91),Z3614,Z7406,(R u91 Z541 91)⟩,⟨Z1130,Z5040,Z1130,Z1130⟩,⟨(R u104 (R u72 Z2046 72) 104),Z5820,(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,⟨(R u104 Z2893 104),(R Z6976 u88 88),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z688,Z3887,Z7536,Z688⟩,⟨Z1356,Z5180,Z1356,Z1356⟩,⟨(R u101 Z2316 101),(R Z6158 u71 71),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3112 57),(R Z7076 u71 71),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z804,Z4338,(R Z7673 u88 88),Z804⟩,⟨Z1508,Z5379,Z1508,Z1508⟩,⟨(R u104 Z2469 104),(R Z6460 u88 88),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3268,Z7182,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u72 Z287 72),Z3443,Z7318,(R u72 Z287 72)⟩,⟨(R (R Z1039 u68 68) u116 116),Z4926,(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,⟨(R Z1656 u88 88),Z5616,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2784,Z6911,Z2784,Z2784⟩⟩,⟨⟨(R u4 Z583 4),Z3729,(R Z7431 u88 88),(R u4 Z583 4)⟩,⟨Z1160,Z5076,Z1160,Z1160⟩,⟨Z2140,Z5872,Z2140,Z2140⟩,⟨(R u121 Z2934 121),Z7007,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z711,Z4130,(R (R Z7571 u88 88) u108 108),Z711⟩,⟨(R u91 Z1390 91),Z5205,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2367,Z6236,Z2367,Z2367⟩,⟨Z3174,(R Z7098 u71 71),Z3174,Z3174⟩⟩,⟨⟨(R u72 Z823 72),Z4414,(R Z7713 u108 108),(R u72 Z823 72)⟩,⟨Z1528,Z5404,Z1528,Z1528⟩,⟨(R u52 Z2554 52),(R Z6490 u88 88),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3288,Z7206,Z3288,Z3288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3312,(R Z7241 u108 108),(R u65 Z22 65)⟩,⟨Z906,Z4558,Z7784,Z906⟩,⟨Z1548,Z5460,Z1548,Z1548⟩,⟨(R Z2645 u116 116),(R Z6632 u108 108),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z455,Z3519,Z7348,Z455⟩,⟨Z1093,Z4962,Z1093,Z1093⟩,⟨(R Z1813 u97 97),Z5750,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2834,Z6937,Z2834,Z2834⟩⟩,⟨⟨Z647,Z3817,Z7477,Z647⟩,⟨(R Z1222 u8 8),Z5125,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2225,Z6082,Z2225,Z2225⟩,⟨(R u121 Z2973 121),(R Z7040 u71 71),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z750,Z4210,(R Z7617 u108 108),Z750⟩,⟨(R u91 Z1429 91),Z5321,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2416,(R Z6323 u108 108),Z2416,Z2416⟩,⟨Z3204,(R Z7126 u71 71),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3341,(R Z7277 u108 108),(R u65 Z67 65)⟩,⟨Z931,Z4666,Z7834,Z931⟩,⟨(R u91 Z1585 91),Z5499,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2663 52),Z6668,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨Z504,Z3574,Z7387,Z504⟩,⟨Z1109,Z5019,Z1109,Z1109⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),Z5779,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨(R u52 Z2860 52),(R Z6959 u88 88),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z676,Z3864,(R Z7507 u88 88),Z676⟩,⟨Z1328,Z5153,Z1328,Z1328⟩,⟨Z2241,(R (R Z6122 u71 71) u88 88),Z2241,Z2241⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7061 u71 71) u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z783,Z4286,(R Z7642 u88 88),Z783⟩,⟨Z1495,Z5342,Z1495,Z1495⟩,⟨Z2439,Z6398,Z2439,Z2439⟩,⟨Z3247,(R Z7162 u71 71),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R (R u4 Z163 4) u8 8),Z3388,(R Z7300 u108 108),(R (R u4 Z163 4) u8 8)⟩,⟨(R u91 Z979 91),Z4908,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1629,Z5550,Z1629,Z1629⟩,⟨(R u101 Z2745 101),(R Z6896 u71 71),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨(R u91 Z550 91),Z3619,Z7412,(R u91 Z550 91)⟩,⟨Z1140,Z5052,Z1140,Z1140⟩,⟨(R u104 (R u72 Z2056 72) 104),Z5848,(R u104 (R u72 Z2056 72) 104),(R u104 (R u72 Z2056 72) 104)⟩,⟨(R u57 Z2915 57),(R Z6981 u88 88),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z697,Z4058,(R Z7549 u108 108),Z697⟩,⟨(R u27 Z1377 27),Z5188,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2325,(R Z6168 u71 71),Z2325,Z2325⟩,⟨(R u121 Z3137 121),(R Z7081 u71 71),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z809,Z4354,(R Z7679 u88 88),Z809⟩,⟨Z1512,Z5383,Z1512,Z1512⟩,⟨(R u104 Z2476 104),(R (R Z6468 u88 88) u108 108),(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3272,Z7187,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3449,(R Z7325 u108 108),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1043,Z4937,Z1043,Z1043⟩,⟨(R u98 Z1753 98),Z5661,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2792,Z6916,Z2792,Z2792⟩⟩,⟨⟨Z603,Z3745,Z7438,Z603⟩,⟨Z1189,Z5081,Z1189,Z1189⟩,⟨(R u98 Z2160 98),Z6046,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 Z2938 121),(R Z7019 u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z715,Z4146,(R Z7577 u88 88),Z715⟩,⟨(R u27 Z1395 27),Z5215,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2376 u102 102),Z6258,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3182,(R Z7104 u71 71),Z3182,Z3182⟩⟩,⟨⟨(R u1 Z842 1),Z4454,Z7718,(R u1 Z842 1)⟩,⟨Z1532,Z5412,Z1532,Z1532⟩,⟨(R u98 Z2584 98),(R Z6507 u108 108),(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3293,Z7213,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3316,Z7246,(R u65 Z28 65)⟩,⟨Z913,Z4578,Z7789,Z913⟩,⟨Z1552,Z5465,Z1552,Z1552⟩,⟨(R u52 Z2651 52),(R Z6641 u108 108),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨Z475,Z3525,Z7364,Z475⟩,⟨Z1097,Z4969,Z1097,Z1097⟩,⟨Z1818,Z5760,Z1818,Z1818⟩,⟨Z2841,Z6943,Z2841,Z2841⟩⟩,⟨⟨Z660,Z3823,Z7486,Z660⟩,⟨(R Z1227 u8 8),Z5134,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2229,Z6091,Z2229,Z2229⟩,⟨(R u121 Z2977 121),(R (R Z7046 u71 71) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z757,Z4226,Z7622,Z757⟩,⟨Z1455,Z5325,Z1455,Z1455⟩,⟨Z2421,Z6340,Z2421,Z2421⟩,⟨Z3208,(R Z7140 u71 71),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3355,Z7282,(R u98 (R u65 Z71 65) 98)⟩,⟨Z935,Z4682,Z7841,Z935⟩,⟨(R u91 Z1592 91),Z5506,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2667 52),Z6704,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z508,Z3589,Z7396,Z508⟩,⟨Z1113,Z5025,Z1113,Z1113⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5783,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2868,Z6965,Z2868,Z2868⟩⟩,⟨⟨Z680,Z3875,(R Z7515 u108 108),Z680⟩,⟨Z1344,Z5161,Z1344,Z1344⟩,⟨Z2247,(R Z6134 u71 71),Z2247,Z2247⟩,⟨Z3075,(R Z7066 u71 71),Z3075,Z3075⟩⟩,⟨⟨Z790,Z4302,(R Z7657 u88 88),Z790⟩,⟨Z1500,Z5366,Z1500,Z1500⟩,⟨Z2447,(R Z6423 u108 108),Z2447,Z2447⟩,⟨Z3259,(R Z7170 u71 71),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R (R u4 Z167 4) u8 8),Z3415,Z7306,(R (R u4 Z167 4) u8 8)⟩,⟨(R u52 (R u4 Z999 4) 52),Z4913,(R u52 (R u4 Z999 4) 52),(R u52 (R u4 Z999 4) 52)⟩,⟨Z1635,Z5578,Z1635,Z1635⟩,⟨Z2764,Z6901,Z2764,Z2764⟩⟩,⟨⟨(R u91 Z558 91),Z3647,Z7418,(R u91 Z558 91)⟩,⟨(R Z1144 u88 88),Z5060,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u121 Z2096 121),Z5852,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2924 57),Z6987,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z702,Z4078,Z7554,Z702⟩,⟨(R u91 Z1381 91),Z5193,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2345,Z6200,Z2345,Z2345⟩,⟨(R u121 Z3144 121),(R Z7086 u71 71),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u72 Z814 72),Z4370,(R Z7686 u88 88),(R u72 Z814 72)⟩,⟨Z1516,Z5394,Z1516,Z1516⟩,⟨(R u121 Z2516 121),(R Z6472 u88 88),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3276,Z7191,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R (R u72 (R (R Z400 u68 68) u71 71) 72) u88 88),Z3469,Z7331,(R (R u72 (R (R Z400 u68 68) u71 71) 72) u88 88)⟩,⟨(R (R Z1065 u5 5) u53 53),Z4944,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z5710,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R Z2802 u102 102),Z6921,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3754,(R Z7454 u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R (R Z1198 u71 71) u88 88),Z5085,(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,⟨(R Z2166 u108 108),(R Z6054 u88 88),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2942 121),Z7024,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z719,Z4162,Z7583,Z719⟩,⟨(R u27 Z1400 27),Z5261,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2381 u102 102),(R Z6268 u108 108),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3192,(R (R Z7109 u71 71) u88 88),Z3192,Z3192⟩⟩,⟨⟨(R u65 Z866 65),Z4486,Z7724,(R u65 Z866 65)⟩,⟨Z1536,Z5424,Z1536,Z1536⟩,⟨(R Z2589 u116 116),Z6514,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3297,Z7221,Z3297,Z3297⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3303,(R (R Z7231 u88 88) u108 108),(R u1 Z9 1)⟩,⟨Z892,Z4514,Z7732,Z892⟩,⟨Z1541,Z5431,Z1541,Z1541⟩,⟨Z2632,Z6532,Z2632,Z2632⟩⟩,⟨⟨(R u1 Z424 1),Z3488,(R Z7338 u88 88),(R u1 Z424 1)⟩,⟨Z1072,Z4953,Z1072,Z1072⟩,⟨(R (R Z1787 u33 33) u39 39),Z5734,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2813,Z6929,Z2813,Z2813⟩⟩,⟨⟨Z621,Z3789,(R Z7468 u108 108),Z621⟩,⟨Z1206,Z5103,Z1206,Z1206⟩,⟨Z2209,Z6068,Z2209,Z2209⟩,⟨(R u57 Z2947 57),Z7030,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z726,Z4182,Z7599,Z726⟩,⟨(R u91 Z1422 91),Z5313,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2401,Z6298,Z2401,Z2401⟩,⟨Z3197,(R (R Z7116 u71 71) u88 88),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3321,Z7262,(R u4 (R u1 Z36 1) 4)⟩,⟨Z921,Z4610,(R Z7821 u108 108),Z921⟩,⟨(R u27 Z1560 27),Z5474,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u52 Z2656 52),(R Z6647 u108 108),(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨Z485,Z3548,(R Z7378 u108 108),Z485⟩,⟨Z1102,Z5008,Z1102,Z1102⟩,⟨(R u104 (R u98 Z1845 98) 104),Z5771,(R u104 (R u98 Z1845 98) 104),(R u104 (R u98 Z1845 98) 104)⟩,⟨Z2853,Z6950,Z2853,Z2853⟩⟩,⟨⟨Z669,Z3835,Z7495,Z669⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5139,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2234,(R Z6108 u71 71),Z2234,Z2234⟩,⟨(R u121 Z2982 121),(R Z7052 u71 71),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z774 u71 71),Z4250,Z7632,(R Z774 u71 71)⟩,⟨Z1470,Z5333,Z1470,Z1470⟩,⟨Z2431,(R Z6354 u88 88),Z2431,Z2431⟩,⟨Z3233,(R (R Z7153 u71 71) u108 108),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3375,Z7291,(R u1 Z100 1)⟩,⟨Z959,Z4718,Z959,Z959⟩,⟨Z1608,Z5538,Z1608,Z1608⟩,⟨(R u101 Z2729 101),(R Z6887 u71 71),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3602,Z7402,(R u27 Z518 27)⟩,⟨Z1127,Z5036,Z1127,Z1127⟩,⟨(R u101 Z1998 101),Z5789,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2883 u40 40),(R Z6971 u88 88),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨Z685,Z3882,Z7521,Z685⟩,⟨Z1352,Z5176,Z1352,Z1352⟩,⟨(R u101 Z2310 101),(R Z6148 u71 71),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R (R Z3103 u108 108) u116 116),(R Z7071 u71 71),(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨(R Z801 u8 8),Z4326,(R (R Z7670 u88 88) u108 108),(R Z801 u8 8)⟩,⟨Z1505,Z5376,Z1505,Z1505⟩,⟨(R u104 Z2463 104),(R Z6450 u88 88),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3265,(R Z7176 u88 88),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z3434,(R Z7313 u108 108),(R (R Z268 u5 5) u8 8)⟩,⟨(R (R Z1036 u68 68) u88 88),Z4922,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R Z1653 u88 88),Z5601,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2780,Z6906,Z2780,Z2780⟩⟩,⟨⟨(R u4 Z576 4),Z3725,(R (R Z7427 u88 88) u108 108),(R u4 Z576 4)⟩,⟨Z1152,Z5069,Z1152,Z1152⟩,⟨(R Z2112 u97 97),Z5869,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2931 121),Z7003,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z707,Z4114,Z7566,Z707⟩,⟨(R u91 Z1387 91),Z5198,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2361,Z6224,Z2361,Z2361⟩,⟨Z3170,(R Z7093 u71 71),Z3170,Z3170⟩⟩,⟨⟨Z819,Z4398,Z7703,Z819⟩,⟨Z1525,Z5401,Z1525,Z1525⟩,⟨(R u121 Z2532 121),(R Z6486 u88 88),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3282,Z7199,Z3282,Z3282⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3308,(R Z7236 u88 88),(R u65 Z19 65)⟩,⟨Z901,Z4542,(R Z7780 u108 108),Z901⟩,⟨Z1545,Z5450,Z1545,Z1545⟩,⟨(R Z2641 u116 116),Z6594,(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3495,Z7344,(R u65 Z443 65)⟩,⟨Z1089,Z4957,Z1089,Z1089⟩,⟨Z1799,Z5747,Z1799,Z1799⟩,⟨(R (R Z2829 u39 39) u53 53),Z6933,(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z3811,(R Z7473 u108 108),(R (R Z642 u5 5) u45 45)⟩,⟨Z1214,Z5115,Z1214,Z1214⟩,⟨(R Z2221 u108 108),(R Z6076 u108 108),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2952 57),(R Z7037 u71 71),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z738,Z4198,(R Z7613 u108 108),Z738⟩,⟨(R u91 Z1426 91),Z5317,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2409,Z6306,Z2409,Z2409⟩,⟨Z3201,(R Z7122 u71 71),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3331,(R Z7273 u108 108),(R u1 Z41 1)⟩,⟨Z928,Z4650,(R Z7830 u108 108),Z928⟩,⟨(R u27 Z1571 27),Z5490,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2660 52),(R Z6652 u108 108),(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨Z498,Z3566,Z7383,Z498⟩,⟨Z1106,Z5015,Z1106,Z1106⟩,⟨(R u101 Z1901 101),Z5775,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2857,Z6956,Z2857,Z2857⟩⟩,⟨⟨Z673,Z3860,(R Z7503 u88 88),Z673⟩,⟨Z1307,Z5146,Z1307,Z1307⟩,⟨Z2238,(R Z6116 u71 71),Z2238,Z2238⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7056 u71 71) u88 88),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z778,Z4270,(R Z7638 u88 88),Z778⟩,⟨Z1483,Z5337,Z1483,Z1483⟩,⟨Z2435,(R Z6376 u108 108),Z2435,Z2435⟩,⟨Z3240,(R Z7158 u71 71),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3384,(R Z7295 u88 88),(R (R Z139 u68 68) u71 71)⟩,⟨(R u91 Z971 91),Z4904,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1626,Z5546,Z1626,Z1626⟩,⟨(R u101 Z2738 101),(R Z6892 u71 71),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3615,Z7408,(R u91 Z544 91)⟩,⟨Z1131,Z5043,Z1131,Z1131⟩,⟨(R u104 (R u72 Z2047 72) 104),Z5832,(R u104 (R u72 Z2047 72) 104),(R u104 (R u72 Z2047 72) 104)⟩,⟨(R u104 Z2899 104),(R Z6977 u88 88),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z689,Z3890,Z7537,Z689⟩,⟨Z1357,Z5183,Z1357,Z1357⟩,⟨(R u101 Z2317 101),(R Z6162 u71 71),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3118 57),(R Z7077 u71 71),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u72 Z805 72),Z4342,(R Z7675 u88 88),(R u72 Z805 72)⟩,⟨Z1509,Z5380,Z1509,Z1509⟩,⟨(R u104 Z2470 104),(R (R Z6465 u88 88) u108 108),(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3269,Z7183,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R Z298 u102 102),Z3445,(R Z7320 u88 88),(R Z298 u102 102)⟩,⟨(R (R (R Z1040 u68 68) u88 88) u116 116),Z4930,(R (R (R Z1040 u68 68) u88 88) u116 116),(R (R (R Z1040 u68 68) u88 88) u116 116)⟩,⟨(R Z1657 u88 88),Z5628,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2786,Z6912,Z2786,Z2786⟩⟩,⟨⟨(R u4 Z585 4),Z3732,(R Z7432 u88 88),(R u4 Z585 4)⟩,⟨Z1162,Z5077,Z1162,Z1162⟩,⟨(R u98 Z2148 98),(R Z6030 u71 71),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2935 121),Z7008,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z712,Z4134,(R Z7572 u88 88),Z712⟩,⟨(R u91 Z1391 91),Z5208,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2368,(R Z6246 u88 88),Z2368,Z2368⟩,⟨Z3178,(R (R Z7100 u71 71) u108 108),Z3178,Z3178⟩⟩,⟨⟨Z826,Z4418,(R Z7715 u108 108),Z826⟩,⟨Z1529,Z5405,Z1529,Z1529⟩,⟨(R u98 Z2573 98),(R Z6491 u88 88),(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3290,(R Z7208 u108 108),Z3290,Z3290⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3313,Z7242,(R u65 Z24 65)⟩,⟨Z908,Z4562,Z7785,Z908⟩,⟨Z1549,Z5461,Z1549,Z1549⟩,⟨(R u52 Z2648 52),(R Z6634 u108 108),(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z459,Z3521,Z7350,Z459⟩,⟨Z1094,Z4963,Z1094,Z1094⟩,⟨(R Z1814 u97 97),Z5751,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2836,(R Z6939 u108 108),Z2836,Z2836⟩⟩,⟨⟨Z648,Z3818,Z7478,Z648⟩,⟨(R Z1224 u8 8),Z5127,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2226,Z6084,Z2226,Z2226⟩,⟨(R u121 Z2974 121),(R (R Z7041 u71 71) u88 88),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z751,Z4214,Z7618,Z751⟩,⟨(R u91 Z1430 91),Z5322,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2417,(R Z6324 u108 108),Z2417,Z2417⟩,⟨Z3205,(R Z7127 u71 71),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3351,Z7278,(R u98 (R u65 Z68 65) 98)⟩,⟨Z932,Z4670,Z7835,Z932⟩,⟨(R u91 Z1586 91),Z5502,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2664 52),Z6678,(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨Z505,Z3575,Z7389,Z505⟩,⟨Z1110,Z5020,Z1110,Z1110⟩,⟨(R u38 (R u37 Z1913 37) 38),Z5780,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨Z2863,Z6960,Z2863,Z2863⟩⟩,⟨⟨Z677,Z3866,(R Z7509 u88 88),Z677⟩,⟨Z1329,Z5154,Z1329,Z1329⟩,⟨Z2242,(R (R Z6124 u71 71) u88 88),Z2242,Z2242⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7062 u71 71),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z784,Z4290,(R (R Z7653 u88 88) u108 108),Z784⟩,⟨Z1496,Z5352,Z1496,Z1496⟩,⟨Z2441,(R Z6402 u88 88),Z2441,Z2441⟩,⟨Z3251,(R Z7164 u71 71),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R (R u4 Z164 4) u8 8),Z3390,Z7301,(R (R u4 Z164 4) u8 8)⟩,⟨(R u91 Z980 91),Z4910,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1630,Z5572,Z1630,Z1630⟩,⟨(R u101 Z2746 101),(R Z6898 u71 71),(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨(R u91 Z554 91),Z3620,Z7414,(R u91 Z554 91)⟩,⟨Z1141,Z5053,Z1141,Z1141⟩,⟨(R u104 (R u72 Z2057 72) 104),Z5849,(R u104 (R u72 Z2057 72) 104),(R u104 (R u72 Z2057 72) 104)⟩,⟨(R u57 Z2917 57),Z6983,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z698,Z4062,(R Z7550 u108 108),Z698⟩,⟨(R u91 Z1378 91),Z5190,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2329,(R Z6186 u88 88),Z2329,Z2329⟩,⟨(R u121 Z3138 121),(R Z7082 u71 71),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z810,Z4358,(R Z7680 u88 88),Z810⟩,⟨Z1513,Z5387,Z1513,Z1513⟩,⟨Z2477,(R Z6469 u88 88),Z2477,Z2477⟩,⟨Z3273,Z7188,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3452,Z7327,(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1044,Z4938,Z1044,Z1044⟩,⟨(R u98 Z1754 98),Z5670,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2794,Z6917,Z2794,Z2794⟩⟩,⟨⟨(R Z612 u68 68),Z3750,Z7439,(R Z612 u68 68)⟩,⟨(R (R Z1195 u71 71) u88 88),Z5082,(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,⟨(R u98 Z2161 98),Z6050,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u121 Z2939 121),(R Z7020 u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z716,Z4150,Z7579,Z716⟩,⟨(R u27 Z1397 27),Z5221,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2377 u102 102),Z6260,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3184,(R Z7105 u71 71),Z3184,Z3184⟩⟩,⟨⟨(R u1 Z849 1),Z4462,Z7720,(R u1 Z849 1)⟩,⟨Z1533,Z5414,Z1533,Z1533⟩,⟨Z2585,(R Z6508 u108 108),Z2585,Z2585⟩,⟨Z3294,(R Z7215 u88 88),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3317,Z7247,(R u65 Z29 65)⟩,⟨Z914,Z4582,Z7794,Z914⟩,⟨Z1553,Z5468,Z1553,Z1553⟩,⟨(R u52 Z2652 52),(R Z6642 u108 108),(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨Z480,Z3527,Z7365,Z480⟩,⟨Z1098,Z4972,Z1098,Z1098⟩,⟨(R u52 Z1826 52),Z5761,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2843,Z6944,Z2843,Z2843⟩⟩,⟨⟨Z663,Z3824,Z7487,Z663⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5135,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2230,Z6094,Z2230,Z2230⟩,⟨(R u121 Z2978 121),(R Z7047 u71 71),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z760,Z4230,Z7624,Z760⟩,⟨Z1461,Z5327,Z1461,Z1461⟩,⟨Z2424,Z6342,Z2424,Z2424⟩,⟨Z3209,(R Z7142 u71 71),Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z88,Z3357,Z7284,Z88⟩,⟨Z936,Z4686,Z7842,Z936⟩,⟨(R u91 Z1596 91),Z5507,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2670 52),Z6706,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z509,Z3591,Z7397,Z509⟩,⟨Z1114,Z5026,Z1114,Z1114⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5785,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u52 Z2870 52),Z6966,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z681,Z3876,Z7516,Z681⟩,⟨Z1345,Z5165,Z1345,Z1345⟩,⟨Z2248,(R Z6136 u71 71),Z2248,Z2248⟩,⟨(R (R Z3099 u108 108) u116 116),(R Z7067 u71 71),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z793,Z4306,(R Z7658 u88 88),Z793⟩,⟨Z1501,Z5369,Z1501,Z1501⟩,⟨Z2448,Z6438,Z2448,Z2448⟩,⟨Z3260,(R Z7171 u71 71),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3417,Z7307,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u4 Z1001 4),Z4914,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨Z1642,Z5581,Z1642,Z1642⟩,⟨Z2766,Z6902,Z2766,Z2766⟩⟩,⟨⟨Z560,Z3649,Z7420,Z560⟩,⟨(R Z1145 u88 88),Z5061,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u121 Z2100 121),Z5853,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2926 57),Z6989,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z703,Z4086,Z7555,Z703⟩,⟨(R u91 Z1382 91),Z5194,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2348,(R Z6206 u108 108),Z2348,Z2348⟩,⟨(R u121 Z3149 121),(R (R Z7088 u71 71) u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z815,Z4374,(R Z7687 u88 88),Z815⟩,⟨Z1517,Z5395,Z1517,Z1517⟩,⟨(R u121 Z2519 121),(R Z6474 u88 88),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3277,Z7193,Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z406,Z3470,(R Z7332 u88 88),Z406⟩,⟨(R (R Z1066 u5 5) u53 53),Z4945,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z5714,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R Z2803 u102 102),Z6923,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3756,Z7455,(R (R Z616 u68 68) u108 108)⟩,⟨(R (R Z1199 u71 71) u88 88),Z5087,(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨Z2170,(R Z6055 u88 88),Z2170,Z2170⟩,⟨(R u121 Z2943 121),Z7025,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z720,Z4166,Z7585,Z720⟩,⟨(R u27 Z1401 27),Z5273,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2382,Z6276,Z2382,Z2382⟩,⟨Z3193,(R (R (R Z7111 u71 71) u88 88) u108 108),Z3193,Z3193⟩⟩,⟨⟨(R u65 Z868 65),Z4490,Z7725,(R u65 Z868 65)⟩,⟨Z1537,Z5426,Z1537,Z1537⟩,⟨Z2594,Z6516,Z2594,Z2594⟩,⟨Z3298,Z7224,Z3298,Z3298⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40113 ok40113)
