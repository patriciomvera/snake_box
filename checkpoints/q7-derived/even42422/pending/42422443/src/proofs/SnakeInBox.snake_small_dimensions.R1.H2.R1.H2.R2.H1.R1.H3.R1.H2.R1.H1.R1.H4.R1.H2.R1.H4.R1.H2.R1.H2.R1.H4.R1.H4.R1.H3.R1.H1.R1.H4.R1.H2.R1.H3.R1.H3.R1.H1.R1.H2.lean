import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s31245 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539285) (lf 57349) (lf 57349)) (node (lf 61026049810447) (lf 900827140743299136) (lf 61026049810447) (lf 61026049810447)) (node (lf 1695823) (lf 1144039661221429348) (lf 1695823) (lf 1695823)) (node (lf 17248936145) (lf 96768029491236) (lf 17248936145) (lf 17248936145))) (node (node (lf 1171471) (lf 878287699444989976) (lf 1171471) (lf 1171471)) (node (lf 2023591) (lf 1135030260728823904) (lf 2023591) (lf 2023591)) (node (lf 15101255833) (lf 9298276022413756923988) (lf 15101255833) (lf 15101255833)) (node (lf 2039929) (lf 882795691481841700) (lf 2039929) (lf 2039929))) (node (node (lf 153935386189844) (lf 864777999202385950) (lf 153935386189844) (lf 153935386189844)) (node (lf 139100905971869) (lf 9150368772665060474908) (lf 139100905971869) (lf 139100905971869)) (node (lf 69825364451415) (lf 936847139790258212) (lf 69825364451415) (lf 69825364451415)) (lf 9445881521099734106334)) (node (node (lf 1017911383462019235) (lf 139649520590974) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8412634141899923931268) (lf 9371810772940340330536) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1099008066820014244) (lf 7231970431693979353102) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3490077))) (node (node (node (lf 1597575) (lf 3490145) (lf 1597575) (lf 1597575)) (node (lf 4362477615) (lf 1144021520621748288) (lf 4362477615) (lf 4362477615)) (node (lf 13893165199) (lf 8265042160611307880494) (lf 13893165199) (lf 13893165199)) (node (lf 1007699) (lf 15838576682) (lf 1007699) (lf 1007699))) (node (node (lf 10134659219) (lf 963877532842246168) (lf 10134659219) (lf 10134659219)) (node (lf 12416622745) (lf 1144040758518464614) (lf 12416622745) (lf 12416622745)) (node (lf 1117015867253227672) (lf 806234502782550030) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 17114816731) (lf 7674728336952530599984) (lf 17114816731) (lf 17114816731))) (node (node (lf 120407194837147) (lf 107213927809064) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228243487) (lf 8486511165991677591580) (lf 4228243487) (lf 4228243487)) (node (lf 9371950412022486253726) (lf 891816092325429308) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304359002361)) (node (node (lf 8412490009117514285188) (lf 1026927929101942830) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120453701) (lf 1035923583350390830) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121016361) (lf 8117261028144852451348) (lf 8121016361) (lf 8121016361)) (lf 3178801))) (node (node (node (lf 1613957) (lf 3309935) (lf 1613957) (lf 1613957)) (node (lf 1466531) (lf 963886877818667092) (lf 1466531) (lf 1466531)) (node (lf 14698569875) (lf 9371846808334429126708) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 122058407919676) (lf 1728691) (lf 1728691))) (node (node (lf 83418980840616371656237060) (lf 878294296783290396) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9224227824150620029082) (lf 7895918118056491204636) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14967070875) (lf 16577151002) (lf 14967070875) (lf 14967070875)) (node (lf 114852675792889672121417788) (lf 7674737355146901635140) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 4093878293) (lf 1008913530189774888) (lf 4093878293) (lf 4093878293)) (node (lf 11806208975238779568176) (lf 1116987276192055326) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 141302345474257) (lf 8781316789903305113614) (lf 141302345474257) (lf 141302345474257)) (lf 17248821441)) (node (node (lf 8486285992611741450374) (lf 963869285632622644) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695949) (lf 1008911881190768704) (lf 1695949) (lf 1695949)) (node (lf 16846266603) (lf 8191093040436098662420) (lf 16846266603) (lf 16846266603)) (lf 3522875))) (node (node (node (lf 11342651527) (lf 3219847) (lf 11342651527) (lf 11342651527)) (node (lf 466967) (lf 1026938372113596502) (lf 466967) (lf 466967)) (node (lf 1761367) (lf 9371900862525073948744) (lf 1761367) (lf 1761367)) (node (lf 16712114357) (lf 140750776959046) (lf 16712114357) (lf 16712114357))) (node (node (lf 2080579607) (lf 1008892087766876188) (lf 2080579607) (lf 2080579607)) (node (lf 106115557187757) (lf 783720903631814684) (lf 106115557187757) (lf 106115557187757)) (node (lf 123709890928797) (lf 13960110160) (lf 123709890928797) (lf 123709890928797)) (lf 139104664527037)) (node (node (lf 10551960982613777399830) (lf 105564660129856) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1153027620231119024) (lf 6641611585233067819048) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7315693605) (lf 130851414065166) (lf 7315693605) (lf 7315693605)) (lf 3326221)) (node (node (lf 103915728511141) (lf 900827140340645946) (lf 103915728511141) (lf 103915728511141)) (node (lf 6241787981) (lf 1026937274816561236) (lf 6241787981) (lf 6241787981)) (node (lf 9298226494919463764140) (lf 114359544709146) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3227975)))) (node (node (node (node (lf 286727) (lf 3490135) (lf 286727) (lf 286727)) (node (lf 131403519221903) (lf 963877535526600768) (lf 131403519221903) (lf 131403519221903)) (node (lf 6375989319) (lf 1144052855360962684) (lf 6375989319) (lf 6375989319)) (node (lf 17248919729) (lf 114360215797796) (lf 17248919729) (lf 17248919729))) (node (node (lf 783713206178758790) (lf 94568201674776) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362543157) (lf 1035953267949748324) (lf 4362543157) (lf 4362543157)) (node (lf 15101239497) (lf 9371972933313251541088) (lf 15101239497) (lf 15101239497)) (node (lf 17249018041) (lf 9445579732637779984420) (lf 17249018041) (lf 17249018041))) (node (node (lf 12416393365) (lf 954849991749959710) (lf 12416393365) (lf 12416393365)) (node (lf 9298023808194401697948) (lf 8412616103305648078876) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 105785658228184424664121374) (lf 114361222430762) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9408965512754617893054)) (node (node (lf 10773348927598900822020) (lf 837765197531136046) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 56630687899719) (lf 9371846801737359360040) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449927751) (lf 8117450176030667472910) (lf 7449927751) (lf 7449927751)) (lf 3227941))) (node (node (node (lf 1335443) (lf 3309929) (lf 1335443) (lf 1335443)) (node (lf 106114751783081) (lf 1008916280780783688) (lf 106114751783081) (lf 106114751783081)) (node (lf 1712209) (lf 9298059828740921819182) (lf 1712209) (lf 1712209)) (node (lf 2007267) (lf 107763951239216) (lf 2007267) (lf 2007267))) (node (node (lf 7748434236364146507923) (lf 1026927927625547800) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711688377) (lf 1144050654123114616) (lf 16711688377) (lf 16711688377)) (node (lf 1794139) (lf 1112492471583473678) (lf 1794139) (lf 1794139)) (node (lf 9372081034554964132026) (lf 8191291214212866113584) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6862900449933387776138) (lf 878300894658461736) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953575599) (lf 9150611967044938924060) (lf 12953575599) (lf 12953575599)) (node (lf 70925010329681) (lf 1153029268759904324) (lf 70925010329681) (lf 70925010329681)) (lf 17249067257)) (node (node (lf 1368103) (lf 1116999921649516590) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 837768498280611892) (lf 13490512069) (lf 13490512069)) (node (lf 6778593321) (lf 103364025614356) (lf 6778593321) (lf 6778593321)) (lf 3473717))) (node (node (node (lf 1105927) (lf 3391859) (lf 1105927) (lf 1105927)) (node (lf 33538661720085) (lf 1026937272601968724) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544308438262509879364) (lf 9371846814931498893376) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8121131109) (lf 108864805060676) (lf 8121131109) (lf 8121131109))) (node (node (lf 117108525703317) (lf 878297595318222876) (lf 117108525703317) (lf 117108525703317)) (node (lf 35738222026805) (lf 9297870667660967264284) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725987057755) (lf 1153006175593095194) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224768221) (lf 9445723865418042146884) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 103914386186389) (lf 1035935127954047016) (lf 103914386186389) (lf 103914386186389)) (node (lf 11806492703664705568816) (lf 783720904437121064) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 6913040483) (lf 8781343811501069385742) (lf 6913040483) (lf 6913040483)) (lf 3252619)) (node (node (lf 97318121824421) (lf 1026919680415924276) (lf 97318121824421) (lf 97318121824421)) (node (lf 1679499) (lf 1135012670757371968) (lf 1679499) (lf 1679499)) (node (lf 1639378441399517284) (lf 8191147083631627206676) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3408193))) (node (node (node (lf 13490135173) (lf 3441021) (lf 13490135173) (lf 13490135173)) (node (lf 1515699) (lf 1117010364661170262) (lf 1515699) (lf 1515699)) (node (lf 12618104422856248573974) (lf 9298167929425630068808) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16443547861) (lf 130855843250256) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671562903) (lf 1035913685531148316) (lf 10671562903) (lf 10671562903)) (node (lf 139100906021045) (lf 900814493943660572) (lf 139100906021045) (lf 139100906021045)) (node (lf 8265136760400524181660) (lf 16577691740) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 9445872513900345131196)) (node (node (lf 122606218076303) (lf 116561320181844) (lf 122606218076303) (lf 122606218076303)) (node (lf 1614019) (lf 7822203205952626606120) (lf 1614019) (lf 1614019)) (node (lf 130307497681093) (lf 7305649321597894688782) (lf 130307497681093) (lf 130307497681093)) (lf 3178773)) (node (node (lf 103365905588388) (lf 963877535123947578) (lf 103365905588388) (lf 103365905588388)) (node (lf 7315497029) (lf 1008923975818674262) (lf 7315497029) (lf 7315497029)) (node (lf 13503516619794991923246) (lf 130852219371546) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3244363)))) (node (node (node (node (lf 1106053) (lf 3293533) (lf 1106053) (lf 1106053)) (node (lf 1071961176731410598) (lf 1026927930309902400) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6375989263) (lf 8486313017503677579310) (lf 6375989263) (lf 6375989263)) (node (lf 140753462198448) (lf 130852890460196) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 7600842271574514024582) (lf 878300893584719896) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4362543145) (lf 1135032459752079460) (lf 4362543145) (lf 4362543145)) (node (lf 14295834777) (lf 9150621013826612281444) (lf 14295834777) (lf 14295834777)) (node (lf 8389615723) (lf 7674737337554715590692) (lf 8389615723) (lf 8389615723))) (node (node (lf 32437673631771) (lf 1026907585788018718) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564735) (lf 8412670146501176623132) (lf 1564735) (lf 1564735)) (node (lf 140202833862863) (lf 140749501890602) (lf 140202833862863) (lf 140202833862863)) (lf 70927023841345)) (node (node (lf 125906229436579) (lf 900827139535339566) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023060679) (lf 8486529186987256873000) (lf 127008023060679) (lf 127008023060679)) (node (lf 1108016365720846502) (lf 8707800029585975410702) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3457321))) (node (node (node (lf 172037) (lf 3260781) (lf 172037) (lf 172037)) (node (lf 11879686313) (lf 1035937878545055816) (lf 11879686313) (lf 11879686313)) (node (lf 15101206733) (lf 8486529190285791756334) (lf 15101206733) (lf 15101206733)) (node (lf 2023651) (lf 122057602613296) (lf 2023651) (lf 2023651))) (node (node (lf 46731190542357) (lf 1116999920173121560) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 7084252369413516525592) (lf 1531963) (lf 1531963)) (node (lf 8255168603) (lf 1062947927880466446) (lf 8255168603) (lf 8255168603)) (node (lf 70926889558125) (lf 8191345257408394657840) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 8043618172539877081226) (lf 878307491728326696) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325087) (lf 9298275991627431346204) (lf 12819325087) (lf 12819325087)) (node (lf 1585337444088905808) (lf 1071971072536854608) (lf 1585337444088905808) (lf 1585337444088905808)) (lf 141304358772929)) (node (node (lf 11342766243) (lf 1144021519413788718) (lf 11342766243) (lf 11342766243)) (node (lf 14027399365) (lf 1135006073687605300) (lf 14027399365) (lf 14027399365)) (node (lf 1621361843262521384) (lf 120956211920916) (lf 1621361843262521384) (lf 1621361843262521384)) (lf 3408183))) (node (node (node (lf 1171591) (lf 3375481) (lf 1171591) (lf 1171591)) (node (lf 103916265447589) (lf 1117009265149542484) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916741) (lf 9371954901322555981888) (lf 14295916741) (lf 14295916741)) (node (lf 8389566549) (lf 129755526299716) (lf 8389566549) (lf 8389566549))) (node (node (lf 117110136283269) (lf 864776899690758172) (lf 117110136283269) (lf 117110136283269)) (node (lf 68723570860085) (lf 7379454319987958022172) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725987057693) (lf 2023466) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067049149) (lf 8781650087062056714310) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 103364630364308) (lf 1135014319756378152) (lf 103364630364308) (lf 103364630364308)) (node (lf 141300197744817) (lf 954857690277511208) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504007331) (lf 96766553096206) (lf 15504007331) (lf 15504007331)) (lf 3514795)) (node (node (lf 11879653541) (lf 1116991672963498036) (lf 11879653541) (lf 11879653541)) (node (lf 1695883) (lf 1008916279237279816) (lf 1695883) (lf 1695883)) (node (lf 1639378441399468108) (lf 8707754996888236507156) (lf 1639378441399468108) (lf 1639378441399468108)) (lf 3178821))) (node (node (node (lf 109961364422788) (lf 3383707) (lf 109961364422788) (lf 109961364422788)) (node (lf 2023609) (lf 1144031962425442390) (lf 2023609) (lf 2023609)) (node (lf 14430036119) (lf 9371972920119112007752) (lf 14430036119) (lf 14430036119)) (node (lf 991351) (lf 130856648556636) (lf 991351) (lf 991351))) (node (node (lf 14429642899) (lf 1135014318951071772) (lf 14429642899) (lf 14429642899)) (node (lf 106115557138605) (lf 1026915283510263836) (lf 106115557138605) (lf 106115557138605)) (node (lf 9298167940976408625308) (lf 15838666860) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 9445872510601273245884)) (node (node (lf 999886538786652302) (lf 125355869429860) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1613893) (lf 9297942731852075089960) (lf 1613893) (lf 1613893)) (node (lf 134706081079461) (lf 1062927584633110542) (lf 134706081079461) (lf 134706081079461)) (lf 3375385)) (node (node (lf 1062952877965025444) (lf 1026927929907249210) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 893005) (lf 1026943871886327904) (lf 893005) (lf 893005)) (node (lf 16040943791) (lf 1071941381091835930) (lf 16040943791) (lf 16040943791)) (lf 3178833)))) (node (node (node (node (lf 1597573) (lf 3277151) (lf 1597573) (lf 1597573)) (node (lf 1071961176664227982) (lf 1116999922857476160) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040730831) (lf 7379562416274619760686) (lf 16040730831) (lf 16040730831)) (node (lf 140753327751344) (lf 13288128554) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 663601) (lf 900827138058944536) (lf 663601) (lf 663601)) (node (lf 8120639529) (lf 1117019160754192486) (lf 8120639529) (lf 8120639529)) (node (lf 16711950489) (lf 9298276032309361573990) (lf 16711950489) (lf 16711950489)) (node (lf 16980599019) (lf 936857579513495594) (lf 16980599019) (lf 16980599019))) (node (node (lf 10404369013426501156891) (lf 1134993976845107230) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8523358271) (lf 8265105201110486532124) (lf 8523358271) (lf 8523358271)) (node (lf 8265145767599913156766) (lf 990890336124108848) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70926889590881)) (node (node (lf 125906229502117) (lf 963877534318641198) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486430125394151096454) (lf 9372080988917983051816) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121016421) (lf 8781713106670514438158) (lf 8121016421) (lf 8121016421)) (lf 3309867))) (node (node (node (lf 4630683653) (lf 3211631) (lf 4630683653) (lf 4630683653)) (node (lf 434227) (lf 1135017070347386952) (lf 434227) (lf 434227)) (node (lf 6107603027) (lf 9150620984139798331438) (lf 6107603027) (lf 6107603027)) (node (lf 2056403) (lf 107764756545596) (lf 2056403) (lf 2056403))) (node (node (lf 83418980732527781374738436) (lf 1144021517937393688) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 94905178124558541550665754) (lf 7084360455804573614104) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16846135515) (lf 16577101844) (lf 16846135515) (lf 16846135515)) (node (lf 68726792364093) (lf 8117450201319434911804) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51129237069845) (lf 954870334661230632) (lf 51129237069845) (lf 51129237069845)) (node (lf 17114325151) (lf 963864888861179934) (lf 17114325151) (lf 17114325151)) (node (lf 17248821471) (lf 1153051258992459884) (lf 17248821471) (lf 17248821471)) (lf 17249050817)) (node (node (lf 11745419427) (lf 878307492533633076) (lf 11745419427) (lf 11745419427)) (node (lf 876621) (lf 1026922981165400122) (lf 876621) (lf 876621)) (node (lf 8255299691) (lf 140747421515796) (lf 8255299691) (lf 8255299691)) (lf 3359035))) (node (node (node (lf 10134610055) (lf 3473785) (lf 10134610055) (lf 10134610055)) (node (lf 9002857885867424759972) (lf 1144030862913814612) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443416773) (lf 9372062987713613070400) (lf 16443416773) (lf 16443416773)) (node (lf 7852433461) (lf 120959567364166) (lf 7852433461) (lf 7852433461))) (node (node (lf 7822230218758660702340) (lf 954848892238331932) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 68723839311901) (lf 8486258964412544385052) (lf 68723839311901) (lf 68723839311901)) (node (lf 105180088500219139439820828) (lf 16577429564) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 141304224653533)) (node (node (lf 120958896808084) (lf 98967590363188) (lf 120958896808084) (lf 120958896808084)) (node (lf 869299194305118384) (lf 1035922483570327592) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6778806309) (lf 114358739402766) (lf 6778806309) (lf 6778806309)) (lf 3195149)) (node (node (lf 1342104577880973346) (lf 1144013270727770164) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 1794187) (lf 1135017068803883080) (lf 1794187) (lf 1794187)) (node (lf 15906676941) (lf 96767358402586) (lf 15906676941) (lf 15906676941)) (lf 3293509))) (node (node (node (lf 109962438312068) (lf 3539327) (lf 109962438312068) (lf 109962438312068)) (node (lf 1564839) (lf 1035951068926492768) (lf 1564839) (lf 1564839)) (node (lf 16711868629) (lf 9372081006510169096264) (lf 16711868629) (lf 16711868629)) (node (lf 2040055) (lf 140752387571806) (lf 2040055) (lf 2040055))) (node (node (lf 153933305790484) (lf 878294296917508126) (lf 153933305790484) (lf 153933305790484)) (node (lf 139101174472877) (lf 1144008873822109724) (lf 139101174472877) (lf 139101174472877)) (node (lf 53332690034719) (lf 17181892736) (lf 53332690034719) (lf 53332690034719)) (lf 115457138711704186634747966)) (node (node (lf 8191210140077751713934) (lf 136350985707640) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115943859833552900) (lf 9297969753449839362088) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1099008066820260004) (lf 8191147080333092323342) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3522841)) (node (node (lf 61026184060967) (lf 1135014320964337722) (lf 61026184060967) (lf 61026184060967)) (node (lf 14832738501) (lf 1144037462198173792) (lf 14832738501) (lf 14832738501)) (node (lf 9372022478413690945710) (lf 8191201130125690634266) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3375445))))) (node (node (node (node (node (lf 155653) (lf 3359063) (lf 155653) (lf 155653)) (node (lf 91277957943850287122137102) (lf 954868683447631936) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436465223) (lf 1117019162968784998) (lf 5436465223) (lf 5436465223)) (node (lf 17248936113) (lf 103365099356196) (lf 17248936113) (lf 17248936113))) (node (node (lf 3154370575) (lf 878288798956634136) (lf 3154370575) (lf 3154370575)) (node (lf 2023575) (lf 1135030264486920288) (lf 2023575) (lf 2023575)) (node (lf 16711868617) (lf 9150621006130030886998) (lf 16711868617) (lf 16711868617)) (node (lf 13872528070710259515448) (lf 936838887815594020) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10268893333) (lf 878307491057238046) (lf 10268893333) (lf 10268893333)) (node (lf 139100905906333) (lf 9297942725255005323292) (lf 139100905906333) (lf 139100905906333)) (node (lf 69825364451359) (lf 98418102239274) (lf 69825364451359) (lf 69825364451359)) (lf 9445881521099734106302)) (node (node (lf 1351717) (lf 139651064365182) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 8412616109902717845544) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 9445579720543152078862) (lf 1892455) (lf 1892455)) (lf 3440927))) (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 4362477609) (lf 954873085252239432) (lf 4362477609) (lf 4362477609)) (node (lf 16040845519) (lf 8412616113201252728878) (lf 16040845519) (lf 16040845519)) (node (lf 111830139851395718072385586) (lf 15972810794) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403094675) (lf 1008889888743620632) (lf 10403094675) (lf 10403094675)) (node (lf 16711622837) (lf 1144040762276560998) (lf 16711622837) (lf 16711622837)) (node (lf 1117010369560772760) (lf 98415820488718) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 17114816699) (lf 8707746005082144538672) (lf 17114816699) (lf 17114816699))) (node (node (lf 102815008776339) (lf 783718703467708456) (lf 102815008776339) (lf 102815008776339)) (node (lf 8523341871) (lf 9150593952646429409308) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 1112511166368432188) (lf 1843297) (lf 1843297)) (lf 17249067261)) (node (node (lf 8412526037914533249156) (lf 1035923581135798318) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4899528773) (lf 1116988376643207214) (lf 4899528773) (lf 4899528773)) (node (lf 6912811049) (lf 90169885884436) (lf 6912811049) (lf 6912811049)) (lf 3375413))) (node (node (node (lf 11074183301) (lf 3342703) (lf 11074183301) (lf 11074183301)) (node (lf 1466515) (lf 963886881576763476) (lf 1466515) (lf 1466515)) (node (lf 8043744303020015894674) (lf 9371846811632964010042) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9224480056518695862450) (lf 129754989428796) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 99516071190675) (lf 94568470110236) (lf 99516071190675) (lf 99516071190675)) (node (lf 1126003273486450842) (lf 8264852999531353325596) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14698569883) (lf 1112485875318915098) (lf 14698569883) (lf 14698569883)) (node (lf 114852565098911132447113276) (lf 8117504248913009967172) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6241361941) (lf 1026913083346157608) (lf 6241361941) (lf 6241361941)) (node (lf 96718788228421268288241712) (lf 1144008873956327454) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 17248821457) (lf 9445399576558056931342) (lf 17248821457) (lf 17248821457)) (lf 9482770506747171569856)) (node (node (lf 1384489) (lf 963877534721294388) (lf 1384489) (lf 1384489)) (node (lf 1679555) (lf 1026926279700283456) (lf 1679555) (lf 1679555)) (node (lf 1126030764565946594) (lf 891794094777778196) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3277117))) (node (node (node (lf 13490135175) (lf 3375485) (lf 13490135175) (lf 13490135175)) (node (lf 417815) (lf 1026938375871692886) (lf 417815) (lf 417815)) (node (lf 52232641372183) (lf 9371909869724328706120) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980549861) (lf 120960238452816) (lf 16980549861) (lf 16980549861))) (node (node (lf 5838675991) (lf 1008913529384468508) (lf 5838675991) (lf 5838675991)) (node (lf 106115557187741) (lf 810742501396086812) (lf 106115557187741) (lf 106115557187741)) (node (lf 139103322218653) (lf 16577593424) (lf 139103322218653) (lf 139103322218653)) (lf 139104664395965)) (node (node (lf 10551960982613777367054) (lf 107215270019136) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1153027620096901296) (lf 6862972514117985091624) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6778560549) (lf 140747018862606) (lf 6778560549) (lf 6778560549)) (lf 3162383)) (node (node (lf 130304007577765) (lf 954865384912748602) (lf 130304007577765) (lf 130304007577765)) (node (lf 7315529805) (lf 1117009267364134996) (lf 7315529805) (lf 7315529805)) (node (lf 1957999) (lf 120956614574106) (lf 1957999) (lf 1957999)) (lf 3293511)))) (node (node (node (node (lf 286739) (lf 3539287) (lf 286739) (lf 286739)) (node (lf 131403384938639) (lf 1008911878976176192) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449731143) (lf 7084360467899201519662) (lf 7449731143) (lf 7449731143)) (node (lf 15906513073) (lf 120957285662756) (lf 15906513073) (lf 15906513073))) (node (node (lf 927828394254614662) (lf 107213927677976) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3825639465) (lf 1035953271707844708) (lf 3825639465) (lf 3825639465)) (node (lf 16711950549) (lf 9298276029010826690656) (lf 16711950549) (lf 16711950549)) (node (lf 1153058410315284664) (lf 7305793448880598712356) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1253525) (lf 954870333990141982) (lf 1253525) (lf 1253525)) (node (lf 9298023808194401632412) (lf 8486403079600620503068) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 140202833862875) (lf 135804584968234) (lf 140202833862875) (lf 140202833862875)) (lf 2105473)) (node (node (lf 95119098552483) (lf 864786795295408174) (lf 95119098552483) (lf 95119098552483)) (node (lf 98531217821735768226848834) (lf 8265096200508301541416) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6912794663) (lf 8707745986390446866446) (lf 6912794663) (lf 6912794663)) (lf 3309861))) (node (node (node (lf 1597587) (lf 3178861) (lf 1597587) (lf 1597587)) (node (lf 11879702697) (lf 1026930675532202056) (lf 11879702697) (lf 11879702697)) (node (lf 6510223433) (lf 9371846805035894243374) (lf 6510223433) (lf 6510223433)) (node (lf 2007251) (lf 108863462883376) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 1035911486507892760) (lf 1220629) (lf 1220629)) (node (lf 12416524441) (lf 1144050657881211000) (lf 12416524441) (lf 12416524441)) (node (lf 6376104027) (lf 882803942785318926) (lf 6376104027) (lf 6376104027)) (node (lf 2072701) (lf 8707800048277673082928) (lf 2072701) (lf 2072701))) (node (node (lf 8043492070650799079562) (lf 837761898996252712) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575583) (lf 9298185919634883772444) (lf 12953575583) (lf 12953575583)) (node (lf 70925010313297) (lf 1112511167039520838) (lf 70925010313297) (lf 70925010313297)) (lf 141304358969537)) (node (node (lf 3154452519) (lf 1135002772938129454) (lf 3154452519) (lf 3154452519)) (node (lf 13490512069) (lf 864790096044884020) (lf 13490512069) (lf 13490512069)) (node (lf 8120770601) (lf 107762072190996) (lf 8120770601) (lf 8120770601)) (lf 3506485))) (node (node (node (lf 1543626759) (lf 3424627) (lf 1543626759) (lf 1543626759)) (node (lf 93091568025198314593337380) (lf 1026937276360065108) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308438262509879316) (lf 8412724209487914467392) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121131093) (lf 114362363281476) (lf 8121131093) (lf 8121131093))) (node (node (lf 99516071190661) (lf 810733704162213916) (lf 99516071190661) (lf 99516071190661)) (node (lf 35738222026781) (lf 9371657643955939688476) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555816989) (lf 12013830180) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224768189) (lf 8191291226307494019142) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 121506572230805) (lf 1116985075893731368) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806492703664571351088) (lf 837764099965665320) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 7181475939) (lf 9445426598155821203470) (lf 7181475939) (lf 7181475939)) (lf 3318163)) (node (node (lf 11342766245) (lf 1026927929504596020) (lf 11342766245) (lf 11342766245)) (node (lf 1695939) (lf 1144019870012129344) (lf 1695939) (lf 1695939)) (node (lf 1639370194860933196) (lf 7231970434992514236436) (lf 1639370194860933196) (lf 1639370194860933196)) (lf 3440961))) (node (node (node (lf 13490266245) (lf 3506557) (lf 13490266245) (lf 13490266245)) (node (lf 1564857) (lf 1117010368419266646) (lf 1564857) (lf 1564857)) (node (lf 14967038163) (lf 9371954905720602493000) (lf 14967038163) (lf 14967038163)) (node (lf 16443547829) (lf 140751448047696) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268893319) (lf 1116978478823964700) (lf 10268893319) (lf 10268893319)) (node (lf 103916399599773) (lf 954857689472204828) (lf 103916399599773) (lf 103916399599773)) (node (lf 9298167940976811344028) (lf 16577708126) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 9445872513900345000124)) (node (node (lf 122606218043535) (lf 117660831809622) (lf 122606218043535) (lf 122606218043535)) (node (lf 1630403) (lf 8412499016312405999656) (lf 1630403) (lf 1630403)) (node (lf 130307497681061) (lf 8707601871202370748430) (lf 130307497681061) (lf 130307497681061)) (lf 3227925)) (node (node (lf 129754184655012) (lf 1008908580441292858) (lf 129754184655012) (lf 129754184655012)) (node (lf 630853) (lf 1035945573582946390) (lf 630853) (lf 630853)) (node (lf 13503584176538449985582) (lf 140747824168986) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3260747)))) (node (node (node (node (lf 1138821) (lf 3342685) (lf 1138821) (lf 1138821)) (node (lf 1071953480082833550) (lf 1035933476740448320) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 7449731087) (lf 9297969756748374245422) (lf 7449731087) (lf 7449731087)) (node (lf 130857723101360) (lf 140748495257636) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 401423) (lf 878304192119652376) (lf 401423) (lf 401423)) (node (lf 4362543129) (lf 1135032463510175844) (lf 4362543129) (lf 4362543129)) (node (lf 16711852185) (lf 9298276031209849946212) (lf 16711852185) (lf 16711852185)) (node (lf 8389615675) (lf 1062946276330831914) (lf 8389615675) (lf 8389615675))) (node (node (lf 50031738740763) (lf 1026927928028200990) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362592315) (lf 8486457122796149047324) (lf 4362592315) (lf 4362592315)) (node (lf 140202833862815) (lf 882803945067020336) (lf 140202833862815) (lf 140202833862815)) (lf 70927023808609)) (node (node (lf 99517413531813) (lf 954858787842981934) (lf 99517413531813) (lf 99517413531813)) (node (lf 127007083520135) (lf 9150611973642008690728) (lf 127007083520135) (lf 127007083520135)) (node (lf 1108012517094375590) (lf 8191345238716696985614) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3162411))) (node (node (node (lf 303109) (lf 3309933) (lf 303109) (lf 303109)) (node (lf 12953460909) (lf 1117002668079775816) (lf 12953460909) (lf 12953460909)) (node (lf 15101206729) (lf 9150611976940543574062) (lf 15101206729) (lf 15101206729)) (node (lf 2023635) (lf 129754184122416) (lf 2023635) (lf 2023635))) (node (node (lf 46732801155093) (lf 1134990678310223896) (lf 46732801155093) (lf 46732801155093)) (node (lf 33539064422427) (lf 6420223625954293252120) (lf 33539064422427) (lf 33539064422427)) (node (lf 6376087579) (lf 1071955127135223822) (lf 6376087579) (lf 6376087579)) (node (lf 70926889492573) (lf 9445723854422925869104) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1286173) (lf 900812293779554344) (lf 1286173) (lf 1286173)) (node (lf 17114325179) (lf 774711505487986718) (lf 17114325179) (lf 17114325179)) (node (lf 15101321437) (lf 1153035865829670992) (lf 15101321437) (lf 15101321437)) (lf 17249050873)) (node (node (lf 11745435815) (lf 837768496066019380) (lf 11745435815) (lf 11745435815)) (node (lf 14027399365) (lf 864793394579767354) (lf 14027399365) (lf 14027399365)) (node (lf 1925227) (lf 122055723565076) (lf 1925227) (lf 1925227)) (lf 3424567))) (node (node (node (lf 1237127) (lf 3408249) (lf 1237127) (lf 1237127)) (node (lf 103915996881045) (lf 1117009268907638868) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832804037) (lf 9298185939426093072448) (lf 14832804037) (lf 14832804037)) (node (lf 8389566517) (lf 130855037943876) (lf 8389566517) (lf 8389566517))) (node (node (lf 6641530511650192507012) (lf 878307490923020316) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 68723570860061) (lf 7822176177757792567324) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718556749) (lf 12013928496) (lf 68725718556749) (lf 68725718556749)) (node (lf 141304224719085) (lf 8781641085360360095824) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 120956816408724) (lf 1144006673658003496) (lf 120956816408724) (lf 120956816408724)) (node (lf 106115557171377) (lf 963864889532268584) (lf 106115557171377) (lf 106115557171377)) (node (lf 8634112179769926238370) (lf 103363622961166) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3547567)) (node (node (lf 12416524453) (lf 1116999922052169780) (lf 12416524453) (lf 12416524453)) (node (lf 1794243) (lf 1026930677746794568) (lf 1794243) (lf 1794243)) (node (lf 15906726117) (lf 8781541973183208931348) (lf 15906726117) (lf 15906726117)) (lf 3195205))) (node (node (node (lf 109962438164612) (lf 3408255) (lf 109962438164612) (lf 109962438164612)) (node (lf 1564851) (lf 1144031966183538774) (lf 1564851) (lf 1564851)) (node (lf 9076798001593970114710) (lf 9150620998433449492552) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040503) (lf 140752253354076) (lf 1040503) (lf 1040503))) (node (node (lf 10671546503) (lf 1144000076588236828) (lf 10671546503) (lf 10671546503)) (node (lf 106115557138589) (lf 1035922482765021212) (lf 106115557138589) (lf 106115557138589)) (node (lf 1826911) (lf 16577822828) (lf 1826911) (lf 1826911)) (lf 2089087)) (node (node (lf 999903581552459926) (lf 125357413204068) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 55531042054213) (lf 9371729708147047514152) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307497435301) (lf 1071934784022069262) (lf 130307497435301) (lf 130307497435301)) (lf 3408153)) (node (node (lf 1433647) (lf 1116994971498381370) (lf 1433647) (lf 1433647)) (node (lf 14027432133) (lf 1035951071141085280) (lf 14027432133) (lf 14027432133)) (node (lf 17114718439) (lf 8191147086930162090010) (lf 17114718439) (lf 17114718439)) (lf 3211601)))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 1138823) (lf 1138823)) (node (lf 1450033) (lf 1135012668542779456) (lf 1450033) (lf 1450033)) (node (lf 14027448463) (lf 8412580084404233699374) (lf 14027448463) (lf 14027448463)) (node (lf 1007733) (lf 13959299114) (lf 1007733) (lf 1007733))) (node (node (lf 149538950479886) (lf 954846693215076376) (lf 149538950479886) (lf 149538950479886)) (node (lf 8120639513) (lf 1117019164512288870) (lf 8120639513) (lf 8120639513)) (node (lf 16711753881) (lf 9372081032898448162936) (lf 16711753881) (lf 16711753881)) (node (lf 16980599003) (lf 999913472794427434) (lf 16980599003) (lf 16980599003))) (node (node (lf 10404369013426366930962) (lf 1135014319085289502) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4228341807) (lf 9298122869240100470812) (lf 4228341807) (lf 4228341807)) (node (lf 9371954918371161194654) (lf 1112510066051481648) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70926889590849)) (node (node (lf 125906229436549) (lf 1008901983371526190) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486466154191170060422) (lf 900815594529030190) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6913040457) (lf 9445795893325266255886) (lf 6913040457) (lf 6913040457)) (lf 3326251))) (node (node (node (lf 4630814725) (lf 3244399) (lf 4630814725) (lf 4630814725)) (node (lf 483379) (lf 1144024265844047944) (lf 483379) (lf 483379)) (node (lf 14430150867) (lf 9298194936729743179822) (lf 14430150867) (lf 14430150867)) (node (lf 2056371) (lf 108864268189756) (lf 2056371) (lf 2056371))) (node (node (lf 83418980840616371656237074) (lf 711654512359882780) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 138001394393243) (lf 7822284261949826400280) (lf 138001394393243) (lf 138001394393243)) (node (lf 14832853147) (lf 882803943187972116) (lf 14832853147) (lf 14832853147)) (node (lf 114852675792889672658419804) (lf 8781532987974186729532) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 4093878299) (lf 963862688562855976) (lf 4093878299) (lf 4093878299)) (node (lf 1581121) (lf 1008900885134966814) (lf 1581121) (lf 1581121)) (node (lf 141302345490641) (lf 81373390077966) (lf 141302345490641) (lf 141302345490641)) (lf 141304224555201)) (node (node (lf 15503515811) (lf 900827139937992756) (lf 15503515811) (lf 15503515811)) (node (lf 876623) (lf 1116994973712973882) (lf 876623) (lf 876623)) (node (lf 7449960491) (lf 7231862348601457147924) (lf 7449960491) (lf 7449960491)) (lf 3391803))) (node (node (node (lf 11208351879) (lf 3506553) (lf 11208351879) (lf 11208351879)) (node (lf 9002857885867424759956) (lf 1144030866671910996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295802005) (lf 9372081002112122585152) (lf 14295802005) (lf 14295802005)) (node (lf 16980582645) (lf 122059079008326) (lf 16980582645) (lf 16980582645))) (node (node (lf 7822230220957683957892) (lf 954870333855924252) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 68723570810909) (lf 9150341751067296202780) (lf 68723570810909) (lf 68723570810909)) (node (lf 105181121531399715726917660) (lf 13154803780) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 141304224653501)) (node (node (lf 1302559) (lf 107214464712756) (lf 1302559) (lf 1302559)) (node (lf 9445602264933595545776) (lf 1116987276863143976) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 59930162520101) (lf 120955809267726) (lf 59930162520101) (lf 59930162520101)) (lf 3244301)) (node (node (lf 1342130966160039970) (lf 1144021519816441908) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 1925259) (lf 1144024268058640456) (lf 1925259) (lf 1925259)) (node (lf 15906676909) (lf 103364428267546) (lf 15906676909) (lf 15906676909)) (lf 3342661))) (node (node (node (lf 1171595) (lf 125353654517827) (lf 1171595) (lf 1171595)) (node (lf 1564823) (lf 1035951072684589152) (lf 1564823) (lf 1564823)) (node (lf 14430150809) (lf 8412724220483030745172) (lf 14430150809) (lf 14430150809)) (node (lf 2089207) (lf 130857722298476) (lf 2089207) (lf 2089207))) (node (node (lf 1261038683667218452) (lf 94568604327966) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 139101174472861) (lf 7084333436405832597532) (lf 139101174472861) (lf 139101174472861)) (node (lf 69825498701911) (lf 806241101328810020) (lf 69825498701911) (lf 69825498701911)) (lf 115457138711704186634616894)) (node (node (lf 2885984291) (lf 136352529481848) (lf 2885984291) (lf 2885984291)) (node (lf 125907840344261) (lf 9297996775047603634216) (lf 125907840344261) (lf 125907840344261)) (node (lf 1062975421309026468) (lf 8707655914397899292686) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3162395)) (node (node (lf 61026184060943) (lf 1144016569262653498) (lf 61026184060943) (lf 61026184060943)) (node (lf 15906480325) (lf 1035953270164340836) (lf 15906480325) (lf 15906480325)) (node (lf 17248936173) (lf 9445579727140221845530) (lf 17248936173) (lf 17248936173)) (lf 3391829))))) (node (node (node (node (node (lf 286725) (lf 3408215) (lf 286725) (lf 286725)) (node (lf 97318524477583) (lf 954870336271843392) (lf 97318524477583) (lf 97318524477583)) (node (lf 6376005711) (lf 1135043457082949752) (lf 6376005711) (lf 6376005711)) (node (lf 16040730801) (lf 107763145932836) (lf 16040730801) (lf 16040730801))) (node (node (lf 9961593105864873598982) (lf 756688309610414104) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 9076653869361316282518) (lf 1144037459983581280) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14430052505) (lf 9150612004428334268512) (lf 14430052505) (lf 14430052505)) (node (lf 17249018101) (lf 7231916400593078714404) (lf 17249018101) (lf 17249018101))) (node (node (lf 10268893333) (lf 900806796221415454) (lf 10268893333) (lf 10268893333)) (node (lf 7084401006900703232156) (lf 7084360458003596869660) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 69825364418591) (lf 103366105989162) (lf 69825364418591) (lf 69825364418591)) (lf 9445881521099733975230)) (node (node (lf 55528894308389) (lf 810743599766863918) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412670172895966150788) (lf 8486403086197690269736) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6913024071) (lf 7305793436785970806798) (lf 6913024071) (lf 6913024071)) (lf 3490079))) (node (node (node (lf 1335435) (lf 3539297) (lf 1335435) (lf 1335435)) (node (lf 1369129474381430824) (lf 963880284506996808) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14966972559) (lf 8486403089496225153070) (lf 14966972559) (lf 14966972559)) (node (lf 2023669) (lf 17180917802) (lf 2023669) (lf 2023669))) (node (node (lf 10403111059) (lf 1008913529116033048) (lf 10403111059) (lf 10403111059)) (node (lf 12953526441) (lf 1135043454868357240) (lf 12953526441) (lf 12953526441)) (node (lf 1117015867253129368) (lf 806241099852414990) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16846250171) (lf 8781532981377116962864) (lf 16846250171) (lf 16846250171))) (node (node (lf 120407194820755) (lf 878297596123529256) (lf 120407194820755) (lf 120407194820755)) (node (lf 8523341855) (lf 9371954881531346681884) (lf 8523341855) (lf 8523341855)) (node (lf 53332690051153) (lf 1112511166905303108) (lf 53332690051153) (lf 53332690051153)) (lf 141304359002337)) (node (node (lf 8412526040113556504708) (lf 1035935128356700206) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436416071) (lf 1135002775152721966) (lf 5436416071) (lf 5436416071)) (node (lf 8121000009) (lf 9932455956) (lf 8121000009) (lf 8121000009)) (lf 3391797))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (node (lf 1482805) (lf 1008922874092453972) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 9150485886046581620800) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 130854501072956) (lf 2007157) (lf 2007157))) (node (node (lf 117110136283283) (lf 107213927710748) (lf 117110136283283) (lf 117110136283283)) (node (lf 1126004372998078618) (lf 8412426952121298173980) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16846119067) (lf 882803943590625306) (lf 16846119067) (lf 16846119067)) (node (lf 114852675792886373586534460) (lf 8781587035567761784900) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6241624093) (lf 1026927928699289640) (lf 6241624093) (lf 6241624093)) (node (lf 11806492703664705601592) (lf 9371846796239801221150) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1153045214564942032) (lf 84671925010446) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3162371)) (node (node (lf 3288670245) (lf 1008905281906409524) (lf 3288670245) (lf 3288670245)) (node (lf 1794253) (lf 1035933478955040832) (lf 1794253) (lf 1794253)) (node (lf 1941613) (lf 7231916391796985692180) (lf 1941613) (lf 1941613)) (lf 3350935))) (node (node (node (lf 13490266247) (lf 3391869) (lf 13490266247) (lf 13490266247)) (node (lf 516119) (lf 1035945571368353878) (lf 516119) (lf 516119)) (node (lf 12618104422856248672278) (lf 8486511190180933402696) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980549845) (lf 122059750096976) (lf 16980549845) (lf 16980549845))) (node (node (lf 5838725143) (lf 1026906486276390940) (lf 5838725143) (lf 5838725143)) (node (lf 139101174472891) (lf 837764099160358940) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103053717661) (lf 14764703795) (lf 139103053717661) (lf 139103053717661)) (lf 139104127525053)) (node (node (lf 87421577519247) (lf 109964250415176) (lf 87421577519247) (lf 87421577519247)) (node (lf 565315) (lf 7084333443002902364200) (lf 565315) (lf 565315)) (node (lf 59930162274341) (lf 6936714440123032567822) (lf 59930162274341) (lf 59930162274341)) (lf 3211535)) (node (node (lf 130304812916909) (lf 954870335869190202) (lf 130304812916909) (lf 130304812916909)) (node (lf 663629) (lf 1135023665873649748) (lf 663629) (lf 663629)) (node (lf 69826438291503) (lf 122056126218266) (lf 69826438291503) (lf 69826438291503)) (lf 3162443)))) (node (node (node (node (lf 548899) (lf 3178845) (lf 548899) (lf 548899)) (node (lf 131404458745999) (lf 1008913531800387648) (lf 131404458745999) (lf 131404458745999)) (node (lf 5302181903) (lf 7379508373079091216430) (lf 5302181903) (lf 5302181903)) (node (lf 17248690353) (lf 122056797306916) (lf 17248690353) (lf 17248690353))) (node (node (lf 927837190347636870) (lf 878297595049787416) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 3825639449) (lf 1117018061242564708) (lf 3825639449) (lf 3825639449)) (node (lf 15101239449) (lf 9372063005305799114848) (lf 15101239449) (lf 15101239449)) (node (lf 2056315) (lf 7674728330355460833316) (lf 2056315) (lf 2056315))) (node (node (lf 1515673) (lf 1008893187278503966) (lf 1515673) (lf 1515673)) (node (lf 9298010295745849426076) (lf 9150485866255372320796) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 140202833862871) (lf 129754385449002) (lf 140202833862871) (lf 140202833862871)) (lf 70927023841401)) (node (node (lf 99517145063587) (lf 878307492130979886) (lf 99517145063587) (lf 99517145063587)) (node (lf 98530627489893313900199942) (lf 9298113868637915480104) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 8781532962685419290638) (lf 131407143297191) (lf 131407143297191)) (lf 3326245))) (node (node (node (lf 1597603) (lf 3195245) (lf 1597603) (lf 1597603)) (node (lf 12953460911) (lf 1026930679290298440) (lf 12953460911) (lf 12953460911)) (node (lf 12396644407632502292552) (lf 8412724199592309817390) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2007219) (lf 114361021104176) (lf 2007219) (lf 2007219))) (node (node (lf 29139004465171) (lf 1035935126880305176) (lf 29139004465171) (lf 29139004465171)) (node (lf 16711622825) (lf 1144052853146370172) (lf 16711622825) (lf 16711622825)) (node (lf 6241869851) (lf 891811142040076302) (lf 6241869851) (lf 6241869851)) (node (lf 70926889607277) (lf 8781587024572645507120) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 8043618172539944263818) (lf 878304193193394216) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 17114341567) (lf 9150620974244193681436) (lf 17114341567) (lf 17114341567)) (node (lf 1585337444088922204) (lf 1062958375723958342) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 17249067233)) (node (node (lf 6912548903) (lf 1135014320159031342) (lf 6912548903) (lf 6912548903)) (node (lf 14027399367) (lf 900818893063913524) (lf 14027399367) (lf 14027399367)) (node (lf 1621361843396968520) (lf 108861583835156) (lf 1621361843396968520) (lf 1621361843396968520)) (lf 3522869))) (node (node (node (lf 2617368583) (lf 3539315) (lf 2617368583) (lf 2617368583)) (node (lf 93091568025198314593337364) (lf 1035944471856726100) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308434414017740820) (lf 9150593972437638709312) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121131061) (lf 120959433146436) (lf 8121131061) (lf 8121131061))) (node (node (lf 117110136316053) (lf 878300893853155356) (lf 117110136316053) (lf 117110136316053)) (node (lf 68723839311931) (lf 774711505353768988) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057749) (lf 16577232932) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067180253) (lf 8707800060372300988486) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121508719730843) (lf 1116999921246863400) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115691421873) (lf 864785697729937448) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504023779) (lf 90169483231246) (lf 15504023779) (lf 15504023779)) (lf 3416479)) (node (node (lf 11879653543) (lf 1035926879670681652) (lf 11879653543) (lf 11879653543)) (node (lf 1794255) (lf 954873083708735560) (lf 1794255) (lf 1794255)) (node (lf 1639378441399517260) (lf 8117450179329202356244) (lf 1639378441399517260) (lf 1639378441399517260)) (lf 3522881))) (node (node (node (lf 13490266265) (lf 3539325) (lf 13490266265) (lf 13490266265)) (node (lf 1515687) (lf 1135024763170685014) (lf 1515687) (lf 1515687)) (node (lf 14967038151) (lf 8486529204579442917448) (lf 14967038151) (lf 14967038151)) (node (lf 16443416757) (lf 122060555403356) (lf 16443416757) (lf 16443416757))) (node (node (lf 14429659287) (lf 1116999920441557020) (lf 14429659287) (lf 14429659287)) (node (lf 139100906021037) (lf 963864888726962204) (lf 139100906021037) (lf 139100906021037)) (node (lf 9298167940976811278492) (lf 15838576691) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 9445872513899808129212)) (node (node (lf 122608365592719) (lf 123156846174304) (lf 122608365592719) (lf 122608365592719)) (node (lf 1728707) (lf 8486285992607378423848) (lf 1728707) (lf 1728707)) (node (lf 125909316706469) (lf 8781388847497343172622) (lf 125909316706469) (lf 125909316706469)) (lf 3277077)) (node (node (lf 129754989985965) (lf 1008913531397734458) (lf 129754989985965) (lf 129754989985965)) (node (lf 7315628109) (lf 1117010366875762774) (lf 7315628109) (lf 7315628109)) (node (lf 13503584176538181550126) (lf 9445471640749164757018) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3293515)))) (node (node (node (node (lf 1204357) (lf 3162463) (lf 1204357) (lf 1204357)) (node (lf 1071961176731410574) (lf 1035935129564659776) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027448519) (lf 7084387489496965791790) (lf 14027448519) (lf 14027448519)) (node (lf 1153052362329948336) (lf 11811553322) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 663567) (lf 864774700667502616) (lf 663567) (lf 663567)) (node (lf 8120705081) (lf 1144039659006836836) (lf 8120705081) (lf 8120705081)) (node (lf 16711950537) (lf 9372063007504822370404) (lf 16711950537) (lf 16711950537)) (node (lf 8523833403) (lf 891820483057057834) (lf 8523833403) (lf 8523833403))) (node (node (lf 10404224882845128286226) (lf 1116979578335592478) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4362592303) (lf 9150539909450900865052) (lf 4362592303) (lf 4362592303)) (node (lf 140202699579551) (lf 891811144321777712) (lf 140202699579551) (lf 140202699579551)) (lf 70927023808577)) (node (node (lf 125905692598437) (lf 954870335063883822) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023044231) (lf 9150620980841263448104) (lf 127008023044231) (lf 127008023044231)) (node (lf 1108016365720617126) (lf 8781641049076476379150) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3195179))) (node (node (node (lf 565253) (lf 3342701) (lf 565253) (lf 565253)) (node (lf 12953460905) (lf 1117002671837872200) (lf 12953460905) (lf 12953460905)) (node (lf 1008921229322191048) (lf 9298185929530488422446) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023603) (lf 130853695766576) (lf 2023603) (lf 2023603))) (node (node (lf 46732801187861) (lf 1135014318682636312) (lf 46732801187861) (lf 46732801187861)) (node (lf 67623924883483) (lf 1026915283241828376) (lf 67623924883483) (lf 67623924883483)) (node (lf 14967087323) (lf 1153019920428040206) (lf 14967087323) (lf 14967087323)) (node (lf 70926889492541) (lf 8781713125362212110384) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1946378261) (lf 900827139132686376) (lf 1946378261) (lf 1946378261)) (node (lf 12819226783) (lf 900814494077878302) (lf 12819226783) (lf 12819226783)) (node (lf 123710025212113) (lf 1112518865231642718) (lf 123710025212113) (lf 123710025212113)) (lf 141304224751809)) (node (node (lf 11342766215) (lf 878304193998700596) (lf 11342766215) (lf 11342766215)) (node (lf 1646789) (lf 900822191598796858) (lf 1646789) (lf 1646789)) (node (lf 7449976939) (lf 129752305074196) (lf 7449976939) (lf 7449976939)) (lf 3506487))) (node (node (node (lf 1368199) (lf 3424633) (lf 1368199) (lf 1368199)) (node (lf 134702859460773) (lf 1135023663659057236) (lf 134702859460773) (lf 134702859460773)) (node (lf 16443482325) (lf 9298194946625347829824) (lf 16443482325) (lf 16443482325)) (node (lf 7852564565) (lf 140750642741316) (lf 7852564565) (lf 7852564565))) (node (node (lf 7822122132367603810436) (lf 900805696709787676) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35738221977629) (lf 8264898035527627112476) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725718556701) (lf 16577331248) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719069) (lf 8781650092559614853200) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 120958896808090) (lf 1144021519011135528) (lf 120958896808090) (lf 120958896808090)) (node (lf 141300197728433) (lf 1008900885806055464) (lf 141300197728433) (lf 141300197728433)) (node (lf 1876069) (lf 107761669537806) (lf 1876069) (lf 1876069)) (lf 3383707)) (node (node (lf 12416589993) (lf 1135006071473012788) (lf 12416589993) (lf 12416589993)) (node (lf 1925315) (lf 1035937877001551944) (lf 1925315) (lf 1925315)) (node (lf 16980484331) (lf 90170288537626) (lf 16980484331) (lf 16980484331)) (lf 3227973))) (node (node (node (lf 900812294652477572) (lf 3441023) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 1466535) (lf 1026943869671735392) (lf 1466535) (lf 1466535)) (node (lf 15101255893) (lf 9371981927318366765128) (lf 15101255893) (lf 15101255893)) (node (lf 974951) (lf 129757271130206) (lf 974951) (lf 974951))) (node (node (lf 14429708439) (lf 1144021518205829148) (lf 14429708439) (lf 14429708439)) (node (lf 139101174472885) (lf 1116987276057837596) (lf 139101174472885) (lf 139101174472885)) (node (lf 53332690034775) (lf 15973376110) (lf 53332690034775) (lf 53332690034775)) (lf 70927023726687)) (node (node (lf 999903581552459918) (lf 126455381057638) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 97926090784102505085681668) (lf 6862999535715749363752) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 134705543946405) (lf 7231916388498450808846) (lf 134705543946405) (lf 134705543946405)) (lf 3424537)) (node (node (lf 26941189349391) (lf 1116999922454822970) (lf 26941189349391) (lf 26941189349391)) (node (lf 14832771277) (lf 1117015864433901664) (lf 14832771277) (lf 14832771277)) (node (lf 16040911023) (lf 8781442897289941483546) (lf 16040911023) (lf 16040911023)) (lf 3244369)))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 1204359) (lf 1204359)) (node (lf 35737416622121) (lf 1135014321366990912) (lf 35737416622121) (lf 35737416622121)) (node (lf 14966972615) (lf 8486367060699206123566) (lf 14966972615) (lf 14966972615)) (node (lf 958547) (lf 14764703786) (lf 958547) (lf 958547))) (node (node (lf 1204243) (lf 954870333587488792) (lf 1204243) (lf 1204243)) (node (lf 12953526453) (lf 1135033559263707238) (lf 12953526453) (lf 12953526453)) (node (lf 1117015867253227720) (lf 12013649934) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16980598971) (lf 1071971067906097194) (lf 16980598971) (lf 16980598971))) (node (node (lf 87421711769747) (lf 1144001176099864606) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341791) (lf 9371909845535072895004) (lf 4228341791) (lf 4228341791)) (node (lf 9371954918371161129118) (lf 1062947930162167856) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70926889394241)) (node (node (lf 6641602578041397330052) (lf 1008913530592428078) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466157489704943750) (lf 1008901985586118702) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6913040425) (lf 84672327663636) (lf 6913040425) (lf 6913040425)) (lf 3359023))) (node (node (node (lf 1220741) (lf 3260783) (lf 1220741) (lf 1220741)) (node (lf 1482931) (lf 1144024264971190339) (lf 1482931) (lf 1482931)) (node (lf 14295916691) (lf 9371981913024715604014) (lf 14295916691) (lf 14295916691)) (node (lf 1859795) (lf 114361826410556) (lf 1859795) (lf 1859795))) (node (node (lf 83418980840614172431630340) (lf 878288799225069596) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 855787295844221082) (lf 9371846792941266337816) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14967070931) (lf 1112496870032703508) (lf 14967070931) (lf 14967070931)) (node (lf 114852675792889672658419772) (lf 9445615774628938547260) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6241361947) (lf 963877533915988008) (lf 6241361947) (lf 6241361947)) (node (lf 70922862567481) (lf 1026915283644481566) (lf 70922862567481) (lf 70922862567481)) (node (lf 15101305041) (lf 7231790287708884205582) (lf 15101305041) (lf 15101305041)) (lf 17249018081)) (node (node (lf 15503581351) (lf 954862086377865268) (lf 15503581351) (lf 15503581351)) (node (lf 876635) (lf 1135009372222488634) (lf 876635) (lf 876635)) (node (lf 16040960235) (lf 7305649324896429572116) (lf 16040960235) (lf 16040960235)) (lf 3440955))) (node (node (node (lf 13355835527) (lf 3539321) (lf 13355835527) (lf 13355835527)) (node (lf 9002839869819446395028) (lf 1008923973604081750) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134705007206549) (lf 8265096218100487585864) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712114405) (lf 129755660517446) (lf 16712114405) (lf 16712114405))) (node (node (lf 7822230220957885309060) (lf 963856091493089308) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11658630518499585720348) (lf 9297915703657241051164) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 105181121517887267174711324) (lf 16577495108) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 141304224522429)) (node (node (lf 52228882915343) (lf 102266125246522) (lf 52228882915343) (lf 52228882915343)) (node (lf 1153027620231151800) (lf 1135001675372658728) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 55531981545509) (lf 122055320911886) (lf 55531981545509) (lf 55531981545509)) (lf 3260685)) (node (node (lf 1342130966965370923) (lf 864793392365174842) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 8634058124478226382986) (lf 963886880033259604) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 16980484269) (lf 107762474844186) (lf 16980484269) (lf 16980484269)) (lf 3162439))) (node (node (node (lf 1269899) (lf 136348770959427) (lf 1269899) (lf 1269899)) (node (lf 2023615) (lf 1117015862219309152) (lf 2023615) (lf 2023615)) (node (lf 15101255881) (lf 9298185950421209350228) (lf 15101255881) (lf 15101255881)) (node (lf 2023655) (lf 140753327095916) (lf 2023655) (lf 2023655))) (node (node (lf 1261038683667218452) (lf 107213927727134) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 103915996946589) (lf 7822203199355556839452) (lf 103915996946589) (lf 103915996946589)) (node (lf 53332690001951) (lf 882803944261713956) (lf 53332690001951) (lf 53332690001951)) (lf 141304358985967)) (node (node (lf 11208532131) (lf 138550008963196) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172896167502018) (lf 8265006128515753967656) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1099004218327990436) (lf 8781442890692871716878) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3277083)) (node (node (lf 61026049810471) (lf 1144021520219095098) (lf 61026049810471) (lf 61026049810471)) (node (lf 15906611405) (lf 1117018063457157220) (lf 15906611405) (lf 15906611405)) (node (lf 16040960209) (lf 9445795899922336022554) (lf 16040960209) (lf 16040960209)) (lf 3424597))))) (node (node (node (node (node (lf 155655) (lf 3424599) (lf 155655) (lf 155655)) (node (lf 105015240155279) (lf 963875882702389312) (lf 105015240155279) (lf 105015240155279)) (node (lf 7449747535) (lf 1144050656337707128) (lf 7449747535) (lf 7449747535)) (node (lf 17248919761) (lf 108862657576996) (lf 17248919761) (lf 17248919761))) (node (node (lf 113811198828687) (lf 878294296514854936) (lf 113811198828687) (lf 113811198828687)) (node (lf 1515577) (lf 1144037463741677664) (lf 1515577) (lf 1515577)) (node (lf 16711868569) (lf 9298185957018279116896) (lf 16711868569) (lf 16711868569)) (node (lf 16712114361) (lf 7231970443788607258660) (lf 16712114361) (lf 16712114361))) (node (node (lf 1253527) (lf 900827138461597726) (lf 1253527) (lf 1253527)) (node (lf 9298023808194401697964) (lf 7822284264148849655836) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 105785658228184424664186958) (lf 108863664209962) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 9445881518900173848766)) (node (node (lf 10773348921001831055364) (lf 878300895061114926) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1630279) (lf 9150485872852442087464) (lf 1630279) (lf 1630279)) (node (lf 6913024039) (lf 7674728318260832927758) (lf 6913024039) (lf 6913024039)) (lf 3178789))) (node (node (node (lf 1597579) (lf 3539301) (lf 1597579) (lf 1597579)) (node (lf 11879702701) (lf 1008916277022687304) (lf 11879702701) (lf 11879702701)) (node (lf 16040714383) (lf 9150485876150976970798) (lf 16040714383) (lf 16040714383)) (node (lf 2056437) (lf 103365904662576) (lf 2056437) (lf 2056437))) (node (node (lf 14161240211) (lf 1026904287253135384) (lf 14161240211) (lf 14161240211)) (node (lf 12953526425) (lf 1135043458626453624) (lf 12953526425) (lf 12953526425)) (node (lf 1117015867118911640) (lf 846775145766289422) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16846119099) (lf 9445615768031868780592) (lf 16846119099) (lf 16846119099))) (node (node (lf 120409073901723) (lf 810740301231980584) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953575611) (lf 8486529180390187106332) (lf 12953575611) (lf 12953575611)) (node (lf 70925010329693) (lf 1071964475467087940) (lf 70925010329693) (lf 70925010329693)) (lf 141304359002305)) (node (node (lf 8412526040113757855876) (lf 1116988374428614702) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436416069) (lf 1144009974407479342) (lf 5436416069) (lf 5436416069)) (node (lf 8120999977) (lf 96766955749396) (lf 8120999977) (lf 8120999977)) (lf 3424565))) (node (node (node (lf 13221798021) (lf 3359091) (lf 13221798021) (lf 13221798021)) (node (lf 31339638464533) (lf 1008922877850550356) (lf 31339638464533) (lf 31339638464533)) (node (lf 51132995510293) (lf 9298059838636526469184) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389599349) (lf 140750105870396) (lf 8389599349) (lf 8389599349))) (node (node (lf 99516339658901) (lf 783712106397941788) (lf 99516339658901) (lf 99516339658901)) (node (lf 1548349) (lf 9150296715071022415900) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 1112511164086730778) (lf 1810525) (lf 1810525)) (node (lf 141304224768237) (lf 8707854102468317904964) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10478164998020038606868) (lf 1035920282600914984) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11806492703664705601584) (lf 9371972897029367824414) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1859683) (lf 7231817309306648477710) (lf 1859683) (lf 1859683)) (lf 3227907)) (node (node (lf 10920724719606218145828) (lf 1008913530995081268) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1925325) (lf 1116998272247857216) (lf 1925325) (lf 1925325)) (node (lf 13429788191944845590604) (lf 8117360107336654782484) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3375425))) (node (node (node (lf 11342651525) (lf 3416479) (lf 11342651525) (lf 11342651525)) (node (lf 93696104730989123072213014) (lf 1035945575126450262) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12618104419007622332438) (lf 9150593976835685220424) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980549813) (lf 129756331606096) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893331) (lf 1026927927893983260) (lf 10268893331) (lf 10268893331)) (node (lf 103916399665325) (lf 864785696924631068) (lf 103916399665325) (lf 103916399665325)) (node (lf 9298167940976811344076) (lf 14765416540) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 9445872513900345131228)) (node (node (lf 105014032031887) (lf 116559776407636) (lf 105014032031887) (lf 105014032031887)) (node (lf 581699) (lf 7379481348182792060968) (lf 581699) (lf 581699)) (node (lf 107598678076771388835266596) (lf 7231862345302922264590) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3440913)) (node (node (lf 130304812884133) (lf 963872584167505978) (lf 130304812884133) (lf 130304812884133)) (node (lf 6241755205) (lf 1144030865128407124) (lf 6241755205) (lf 6241755205)) (node (lf 13503584176538450182222) (lf 129752707727386) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3195211)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277149) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 855780697969049742) (lf 1026926277485690944) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7449862223) (lf 8412526041208705155118) (lf 7449862223) (lf 7449862223)) (node (lf 140753462198480) (lf 129753378816036) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 927837191354310794) (lf 810731505138958360) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8120639541) (lf 1117018065000661092) (lf 8120639541) (lf 8120639541)) (node (lf 16711852233) (lf 9372081019704308629600) (lf 16711852233) (lf 16711852233)) (node (lf 8523849851) (lf 8117450188125295378468) (lf 8523849851) (lf 8523849851))) (node (node (lf 1269787) (lf 1008913529518686238) (lf 1269787) (lf 1269787)) (node (lf 9298023808193998979228) (lf 9371846795140289593372) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 123710025162911) (lf 130853897093162) (lf 123710025162911) (lf 123710025162911)) (lf 70927023841377)) (node (node (lf 125905424130211) (lf 900815592314437678) (lf 125905424130211) (lf 125905424130211)) (node (lf 98531217785703672605851654) (lf 9298167911833444024360) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720846534) (lf 8707754993589701623822) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3424553))) (node (node (node (lf 7158066364012550996100) (lf 3244397) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 106114751766697) (lf 1035937874786959432) (lf 106114751766697) (lf 106114751766697)) (node (lf 14027432137) (lf 8486511175887282241582) (lf 14027432137) (lf 14027432137)) (node (lf 2056439) (lf 120958090969136) (lf 2056439) (lf 2056439))) (node (node (lf 29139004497941) (lf 1116976279800709144) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622809) (lf 1144052856904466556) (lf 16711622809) (lf 16711622809)) (node (lf 6376087635) (lf 936847138313863182) (lf 6376087635) (lf 6376087635)) (node (lf 70926889607261) (lf 9445669811227397324848) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 8043618171440365453450) (lf 864783496760524840) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819325103) (lf 9298194926834138529820) (lf 12819325103) (lf 12819325103)) (node (lf 1585337444088922192) (lf 1153030368271532102) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 17249067201)) (node (node (lf 6912598055) (lf 1144009972192886830) (lf 6912598055) (lf 6912598055)) (node (lf 1646791) (lf 1116991675178090548) (lf 1646791) (lf 1646791)) (node (lf 1621351947657871400) (lf 114359142055956) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3359031))) (node (node (node (lf 4764852231) (lf 3252619) (lf 4764852231) (lf 4764852231)) (node (lf 93091568007182266614972436) (lf 1035944475614822484) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14832804051) (lf 9298167925027583557696) (lf 14832804051) (lf 14832804051)) (node (lf 8389566565) (lf 122058944790596) (lf 8389566565) (lf 8389566565))) (node (node (lf 117110136348821) (lf 878304192388087836) (lf 117110136348821) (lf 117110136348821)) (node (lf 33539064504349) (lf 6420223628153316507676) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555767837) (lf 1466410) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067180221) (lf 8781587036667273412678) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 121508719730837) (lf 1134999474403246120) (lf 121508719730837) (lf 121508719730837)) (node (lf 141300197744829) (lf 900814494748966952) (lf 141300197744829) (lf 141300197744829)) (node (lf 15772475619) (lf 9529802766) (lf 15772475619) (lf 15772475619)) (lf 3449251)) (node (node (lf 101716705222821) (lf 1035935128759353396) (lf 101716705222821) (lf 101716705222821)) (node (lf 1925327) (lf 963880282963492936) (lf 1925327) (lf 1925327)) (node (lf 13429788191944845590604) (lf 8707745989688981749780) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3547567))) (node (node (node (lf 92369178378372) (lf 3359103) (lf 92369178378372) (lf 92369178378372)) (node (lf 1515671) (lf 1135024766928781398) (lf 1515671) (lf 1515671)) (node (lf 14967038103) (lf 9150611991234194735176) (lf 14967038103) (lf 14967038103)) (node (lf 9298276040562678857908) (lf 129757136912476) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10671546515) (lf 1134992877333479452) (lf 10671546515) (lf 10671546515)) (node (lf 139100906021021) (lf 1008900885000749084) (lf 139100906021021) (lf 139100906021021)) (node (lf 9298154428528259072156) (lf 15839158380) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 9335178535360133824700)) (node (node (lf 855771350710796430) (lf 123158389948512) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1859779) (lf 9150368779262130241576) (lf 1859779) (lf 1859779)) (node (lf 134706081079493) (lf 891790796242894862) (lf 134706081079493) (lf 134706081079493)) (lf 3293461)) (node (node (lf 129754989961380) (lf 1026922978950807610) (lf 129754989961380) (lf 129754989961380)) (node (lf 761933) (lf 1144031964640034902) (lf 761933) (lf 761933)) (node (lf 16040943847) (lf 936833390257455130) (lf 16040943847) (lf 16040943847)) (lf 3342667)))) (node (node (node (node (lf 1335429) (lf 3211615) (lf 1335429) (lf 1335429)) (node (lf 8781505959783715618958) (lf 1116998270033264704) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14966989007) (lf 9150422825756193669166) (lf 14966989007) (lf 14966989007)) (node (lf 140753461969072) (lf 13153894442) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 5436219407) (lf 878307490654584856) (lf 5436219407) (lf 5436219407)) (node (lf 3825541145) (lf 1144039662764933220) (lf 3825541145) (lf 3825541145)) (node (lf 15101141145) (lf 9372081021903331885156) (lf 15101141145) (lf 15101141145)) (node (lf 17114833147) (lf 1071964470836232234) (lf 17114833147) (lf 17114833147))) (node (node (lf 10404368998033204142098) (lf 1116999920575774750) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4362592287) (lf 9298113862040845713436) (lf 4362592287) (lf 4362592287)) (node (lf 9371954918371161194702) (lf 936847140595564592) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70927023611969)) (node (node (lf 125906229469349) (lf 963865987097739310) (lf 125906229469349) (lf 125906229469349)) (node (lf 7896134315035445444742) (lf 9298275998224501112872) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870067985174806694) (lf 9445723835731228196878) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244331))) (node (node (node (lf 2483200005) (lf 3162479) (lf 2483200005) (lf 2483200005)) (node (lf 864788446912544936) (lf 1135017066589290568) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 5839167571) (lf 9371972905825460846638) (lf 5839167571) (lf 5839167571)) (node (lf 2056419) (lf 140749300564016) (lf 2056419) (lf 2056419))) (node (node (lf 83417800140907063963435012) (lf 1143997877564981272) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 94905178124558541550665770) (lf 1116987275789402136) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832853203) (lf 12013699092) (lf 14832853203) (lf 14832853203)) (node (lf 70926889361469) (lf 7305793462074738245692) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 33537051025429) (lf 954855489308098600) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325167) (lf 954857689606422558) (lf 17114325167) (lf 17114325167)) (node (lf 15101321425) (lf 1112519964743286878) (lf 15101321425) (lf 15101321425)) (lf 17249050849)) (node (node (lf 15503532199) (lf 864790093830291508) (lf 15503532199) (lf 15503532199)) (node (lf 1712329) (lf 954865387127341114) (lf 1712329) (lf 1712329)) (node (lf 7315742763) (lf 130851816718356) (lf 7315742763) (lf 7315742763)) (lf 3522871))) (node (node (node (lf 1630343) (lf 3449251) (lf 1630343) (lf 1630343)) (node (lf 6936804533563976614036) (lf 1135023667417153620) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832803989) (lf 9298276011418640646208) (lf 14832803989) (lf 14832803989)) (node (lf 7852564533) (lf 114362497499206) (lf 7852564533) (lf 7852564533))) (node (node (lf 7822230220957885309074) (lf 900827138327379996) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 68723839311925) (lf 8412471988117571960860) (lf 68723839311925) (lf 68723839311925)) (node (lf 105181121531399715726983244) (lf 12617932860) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 141304224719037)) (node (node (lf 990895282651873428) (lf 107214062059566) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 141300197695665) (lf 1026915284315570216) (lf 141300197695665) (lf 141300197695665)) (node (lf 6778806341) (lf 108861181181966) (lf 6778806341) (lf 6778806341)) (lf 3178765)) (node (node (lf 828759099802173604) (lf 1135014320561684532) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1925339) (lf 1117002670294368328) (lf 1925339) (lf 1925339)) (node (lf 16980484325) (lf 10335109146) (lf 16980484325) (lf 16980484325)) (lf 3260741))) (node (node (node (lf 109962438312070) (lf 3506559) (lf 109962438312070) (lf 109962438312070)) (node (lf 1466519) (lf 1026943873429831776) (lf 1466519) (lf 1466519)) (node (lf 14430150857) (lf 9372062992111659581512) (lf 14430150857) (lf 14430150857)) (node (lf 974935) (lf 130856782774366) (lf 974935) (lf 974935))) (node (node (lf 1253401) (lf 756691608145297438) (lf 1253401) (lf 1253401)) (node (lf 106115557073053) (lf 1135001674567352348) (lf 106115557073053) (lf 106115557073053)) (node (lf 69825498701915) (lf 16577839214) (lf 69825498701915) (lf 69825498701915)) (lf 115457138711704186634747998)) (node (node (lf 999903581552427150) (lf 126456924831846) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 97926681079912863791333380) (lf 7084360464600666636328) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1099008066820260036) (lf 8117360104038119899150) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3490073)) (node (node (lf 61026184060971) (lf 1135009370007896122) (lf 61026184060971) (lf 61026184060971)) (node (lf 15906513101) (lf 1135030262943416416) (lf 15906513101) (lf 15906513101)) (node (lf 17114718383) (lf 7231970438291049119770) (lf 17114718383) (lf 17114718383)) (lf 3293521)))) (node (node (node (node (lf 1335431) (lf 3408225) (lf 1335431) (lf 1335431)) (node (lf 3288719401) (lf 1144019867797536832) (lf 3288719401) (lf 3288719401)) (node (lf 16040714439) (lf 9298023799943902789678) (lf 16040714439) (lf 16040714439)) (node (lf 958515) (lf 14898937898) (lf 958515) (lf 958515))) (node (node (lf 1812111379) (lf 963853892469833752) (lf 1812111379) (lf 1812111379)) (node (lf 12416622761) (lf 1135033563021803622) (lf 12416622761) (lf 12416622761)) (node (lf 1008923978503880856) (lf 16577052686) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 17114816747) (lf 7305793455477668479024) (lf 17114816747) (lf 17114816747))) (node (node (lf 102815008792731) (lf 1144021518340046878) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341883) (lf 8412724189696705167388) (lf 8523341883) (lf 8523341883)) (node (lf 9371954918370892693662) (lf 1071955129416925232) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70926620958785)) (node (node (lf 8412526040113757855906) (lf 1026916381881040942) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1646665) (lf 1026916384095633454) (lf 1646665) (lf 1646665)) (node (lf 8121016393) (lf 7231817312605183361044) (lf 8121016393) (lf 8121016393)) (lf 3440943))) (node (node (node (lf 1351813) (lf 3285391) (lf 1351813) (lf 1351813)) (node (lf 1532083) (lf 1144024269602144328) (lf 1532083) (lf 1532083)) (node (lf 14430134419) (lf 7822284277342989189172) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 120958896275516) (lf 1859763) (lf 1859763))) (node (node (lf 83418980840616371454885892) (lf 756690508633669660) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1126004373065261234) (lf 6198817663272125448220) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16846151899) (lf 12013748250) (lf 16846151899) (lf 16846151899)) (node (lf 114852675792889672658288700) (lf 9445804925813288452156) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51131384569883) (lf 1008898684836642856) (lf 51131384569883) (lf 51131384569883)) (node (lf 70922862567473) (lf 1035922482899238942) (lf 70922862567473) (lf 70922862567473)) (node (lf 17248821469) (lf 8707529813608332689422) (lf 17248821469) (lf 17248821469)) (lf 17249018049)) (node (node (lf 15503515783) (lf 954870335466537012) (lf 15503515783) (lf 15503515783)) (node (lf 12175328519692063703106) (lf 900825490133680192) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 15906726115) (lf 8117306064141126238228) (lf 15906726115) (lf 15906726115)) (lf 3506491))) (node (node (node (lf 13356032135) (lf 3187075) (lf 13356032135) (lf 13356032135)) (node (lf 516153) (lf 1008923977362178134) (lf 516153) (lf 516153)) (node (lf 9003002017000365523092) (lf 9298113886230101524552) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712114389) (lf 130855172161606) (lf 16712114389) (lf 16712114389))) (node (node (lf 1237015) (lf 963877533110681628) (lf 1237015) (lf 1237015)) (node (lf 106115557187765) (lf 9371702679952213475356) (lf 106115557187765) (lf 106115557187765)) (node (lf 139103322218709) (lf 16577511494) (lf 139103322218709) (lf 139103322218709)) (lf 139104664527069)) (node (node (lf 10551816850382935736334) (lf 107214867365946) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1153027620231151792) (lf 1144008874627416104) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7315693637) (lf 129751902421006) (lf 7315693637) (lf 7315693637)) (lf 3293453)) (node (node (lf 1342130966965346338) (lf 878307492936286266) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 5436448837) (lf 1008922876307046484) (lf 5436448837) (lf 5436448837)) (node (lf 139104127590573) (lf 108861986488346) (lf 139104127590573) (lf 139104127590573)) (lf 3211591))) (node (node (node (lf 147339658625028) (lf 702645114081869848) (lf 147339658625028) (lf 147339658625028)) (node (lf 1368215) (lf 1117015865977405536) (lf 1368215) (lf 1368215)) (node (lf 16711950551) (lf 9298194957620464107604) (lf 16711950551) (lf 16711950551)) (node (lf 2023639) (lf 140753461313646) (lf 2023639) (lf 2023639))) (node (node (lf 153935386189846) (lf 878300893987373086) (lf 153935386189846) (lf 153935386189846)) (node (lf 139100905971885) (lf 8412499009715336232988) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825498701855) (lf 1112496871106445348) (lf 69825498701855) (lf 69825498701855)) (lf 140203773386943)) (node (node (lf 15235063971) (lf 138551552737404) (lf 15235063971) (lf 15235063971)) (node (lf 7822338331541218279556) (lf 9150449844055423057960) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003074083391570215076) (lf 9445525677347623534606) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3293467)) (node (node (lf 61027123585067) (lf 900825487919087680) (lf 61027123585067) (lf 61027123585067)) (node (lf 1062970472298815684) (lf 1135032461966671972) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 16040960177) (lf 11006197796) (lf 16040960177) (lf 16040960177)) (lf 3490133))))))
set_option maxRecDepth 524288 in
private def p31245 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x149c79b89ea93f719dc5018a0b112a10dc32c80b301c603f43b887730eaa1d3440187fb1dca149c22549379296123c24a82af0d0e0aa4137826d04d609a4234828b048a08e4131867900fa009400989fb03460ebc2c98637058a24dc5018895141e196405980e3030a281e07e824f128f227c3b949378046004c12280d9051611841ec83d100fa01ec49b80e31382145c0bc8a070e2e296432c80b3128d281e1ec846107a2145c5228a75150a243405981850a0a37024fdc0250026279c2a683a9124d279e2a68592938317cc2ca499784ce2dfc1a0492b8f92227e43387a4910b1a8c382474f835a06ac5268f83132516063aa87af04cd098e33c801b00261d3c34582af1ed219e43a7868b0b02099413182a3055e0aa4143826b08d2265c247848314822704503889f14ba1964059892b0e3a1c5c1648a6d14e2093434b87a50e061d342fb87c91109265e33c874f0d16252e1578f588f1f215c3c7493b94aa1c74501489b93aa1c744db474f8026006c3a78483090e01d2447c8b70e1e22ca3bbc02500361c0c38285f70be611bc7b3474f8cba196c313867908d229845368f7f14ba1c743878a0714e20cb42ce87030be629922c0c67908d209ac14382a9055e1ddc2c084790916281c44f892b14ba0c4c164871d0e2e29b453880ff0d2e1dd4381874f0bee1f2c442c885132d16062348777055e0aa4143826b04d219e403e858111362904501847f148a1c7438b8a5514b203fc34b8775058a1c0c3a789e30bee1f2c18982c91326221610e83408eef0a8c15782a9050e09ac134867900fa223c4db89c108fe271438e871713aa276407f86970ee20b143818755136617dc2f987af04760c4c4c289cd035619d4133458180260abc154801b0cb2160433a893b0166221411c8287140e1ddc49548f7849a22263d2874d0ee603ea2c0c2a904da09ac234807b111223dc503892b0b0206ac4cb85f50431249e2be85770bb60672444c889055e249a4a3c2390e2e27ec3bbc0fb05921ddc12687510f5524ee15782a904d619e444a88ab113e11fc49bc8a31ea21c5c45b86970be61c0a444c1ad1112160447b892b84d609a403e89e7058a1a8c34e8a710e2229b2493c01b0026221453248f7855e006c009888491130abc154801b0026281c442c48300e9160632c8239055e1a1c15482870792009c00983130592099c3d787550f46093412580b30306061444f8889114e120c23f837f1ea2177c2c0446980fa252c33c8f7f127e3c0c4978f530e2e196c4a9868b0d2e09a41358287055e0a8c3828703058a221449384f30bee17cc49582391246251c1898675035e11a449d84790a2a24dc47b80b301c203ec499c2671df61dc2234c67501c6099c3da875110123b9423489370712123c4994f039efe24fc33c807d004a006c154868b0c4e18b4322865d0cb6197c3308943129e24dc493870f0472254c19687050e060b1427985f70be624ac4a381c10d2619d42a4828501be11bc49d84371e063b927c1c1bd0bea16527c0c77510ae1f2a7bfc4991e8d3df632d868a9ef70cb434b8f799e4a1c127bbc01b00263dd624b80729ee70bec0aa4f718c760a12792c3d907a201f403d8027004a006c00985191e4a05ba7b7c66b04b93db60b785189ed712647b4c49500e93d9e0e082849ecb04f46d84f638712374a7b0c7510eed3d7e28a81789ebb29f41ec83d1142e3ca438e867b154a1a5c3808703067214627adc23f0cf61a8c3214f598036004c03a4f5792e206144ac4f55847a096212ec23d04b93d4e4a7892f0e3a24fa7a8c8a311661c7444a4f4f94c20dcc5204f4d8036004c7a5c10b00e93d2634982b784760ada7a3c01b002601ba7a2c3f11e8716dc2e64f4190e2200a79fc6970e05085600d839f002601ca109c21304f2085279ec17d03811db641f876c9e7712ec09546f1847e0afc317828484af08f412b46ed8de2189c3764f39847e1a741614b77852a0a3c5bb4f37847e0af25c0c3150692099c5bfcefb0f8d15ee33e81bb0aa216421b1c57b0c5216021afc36304d60d7a5becb8116fa1c4c5bf4f358cd215da799cbc10e2a2fe21abc35706a20a12414c46d072d16be3ec85af0e971d2c4144f31905e3cbe42787d49e5b09e41ad4f2b8cee11a23cfc20304ce1e7c42b87b287330dac1cc4f29955229f438b8a169e4f06dc2ca4f2581d2039c28c83d9005d3c8e03d808c9e4301ec045808d00e601c407a833505563b8278fc85f0f253c761b287570fa20dd4222807f1e3704cc2774f1987d2157c2e54f1789b63c563ae8f13907e203a788c36507d2159401d83768f331d2c3cc4f0f8b7a0f72786c03b06ca0ddc0c48f0b8fb21e2e40d878a8f2b21843ca47658eca1e52784c5bb03ee076a783c03b038a158c0c34f058556075a781c623100a3c0643388488fbb217c3ee4eff8b6e172a77ec2670f463bee43887ae9df307440394ef78f26217c3ab4ef58b122f52771c3390d2e3b8a3b1c85f0ec53bce42f877a8ecb21843b24ef19066206c3af4eef8eb61e2642787889ddb106c0464eeb8ac2172a774c26104ca0d12773c4cd0ca21afa410c82310413b9621b84649dc719ec28987250e093b8633e81b705093b7e19982c49dbb0ccc35182c09db70c5c1a44ed9837a165a76bc1b70b2103b623980ed094d320e33a86771905305e1898315182d) (ReplayFast.packedGroup 6 0x367409d8da8929f0bd417f892792c21c7c4b648f787b20f24276874910fa0bcc131487d927e1c644a74751913e214a3a4c46915021c6c50544698e321c7c50d42638b42169c131871914ea249c53c42639522249c54e421580fa11a4131821513a20a2c3a8874910fa23dc53e89fb08ae13940a88aa50e3a285c17b897893f70f641e4807d0046004c06c84e716fe054247bc8af13a208e403e807b0046004c29984e309c205c45528a5101b2245432980b302a2038416388f690fb1d2403e887d04c625e43a482eb05ee098c4fd8aa50ea2085423483c9004e004c50b83070e3a29f429e848d092e28cc1bf8da10bb60d8c0f0861893f7098c3a48b7f00fa1d2443ec10b02a11d263a882150e92008c009845701b505d6195816e82e305c413d81748e93098c4758751042a2744234807b1b8234ec3a489fb0fab02546d7474993a223ac6e0807d1b3a04ec6d48da510fa0f641e4844508a611546d583eb006a2a64519837509121f5427687490d561b944178f431b692a662d185a915322a34493c54d124d37061e8807d004e006c05a80af14a222bc229847b09220e5c51981351a1737741d18dde8ea3098c03e8751149b054c4758a41949a050c5204a4d80fa29923a8c7511e99273633d8f7a8ea302ac3a8846904c608544e8828b047201f40118013092211dc45780d314d2055407182c7139a0bec552865311ed273624484771a151d462348263042a27344e8828b14a2293403e80230026036c0aa8751154a2dfe1818978949b01f40a988eb016a2dfc526475193a2294432c823900fa008c0098dc102a6055405580d9058e125c242824d14fa29a43d584cd086e1d443ff844a939b098c10a807d139a2a946e08f4d02a5370652889d10046004c47580db016a13545264927804a004c49349cd88d2098c51980130792009c1bf8da10cc627326dfc6630bae15dc31b86e69b4316a45464d0b94fa285c7948f5d0e3a17cc5528a990d2e199437385d70b3a2a32447c339111d08566858263042a23ac03e815105fa25e2691ce411bca0acc70f4d0b84c6085447580c71e8d1abe3a987cc842b1abc011801302660854663c10b01a908560998263042a28cc3578a5107b20f2466384e909de125c45780b11a1604ec6d482ff12f1342e03e8d9c949b01f45264b7f80fa2dfa663c263042a28cc3578a5100fa29045bfc4cf14fa125c45780b114cb3d946ce4a4d9eca3682520c07d1b6204d46f14a37873e01ca4fdc3d9079214f427449d98a7a139a4e6c5a31532175c4a5c54d0aed24ee1a0889b9f0203fa3bac8570ee91abe00d80130d5e123424480748f5f0c9c15e46af8cda08f4131846914fa1abc534867f08ee10ec51987af142e3ca438e8aa50d2e190c2d185a91532153454647af84c629f43d28aa50e1e2aa419687ae911f01f403d80f51ebd1e9614e866d047a0094009888e8d5f098c53e823d07b20f4403e84610d5e09f4317867b058a145c5548f2913e61c3c27d8aa51a16331c17a82b31a451abe1318a7d0cda08f4234802500261abc14e87a515521c3c552888f85ea096412d84570dda175c2ee81a08f4b1e947a347af853a0d7417889788f4b0cb423084911e4a28cc38385f30b462a62357c46114fa08f450b8f291eba1c742f98aa515321abc45784910b4628ca357c5f7134e0c542f98a99035a1a5c148867700fa038c07f87710eaa1ebc76f8267047627ca131c01b0026098c247849300e9098e3a686af04c6118433c846907b20f4403e807b1efe27143d2865d0d1609ac13782a9136e226c38b8a4113b11e963a689c508c2009c01183d9088619e41ed802513921e94345826904d60aa44db889b0e2e276434b86430e0617cc2a947a58cf2189c32d889b13aa1c3c4ec832d0e0617cc2ce89cc8e9f19e432e89e704da1a2a3a6c6790cc20a8c34546af8036004c7b58025048a004c33c874f0d1619740d1865f0cb61914313846904c61d3435787a514aa29243878a59065a1c0c2f9859d14991e9623482630cf21d3c34586450cba196c32f8025048a004c0d186af0e9a0f241ec84e70c4e0a2c2308023111e2a443878a95065a1c1479280d9114e1e947ab88ab84660d82447c3c907b2139c23086790b52223c24d8a370e1e28ec1968f78911f061414582450046004c06c87a5111e0cb4381859d0be622aa3d2c2390cee038c059824f1b7e1e8c293875512951abe1e483d909ce009c00983850516091411c86770046291453a8a81086e06142d48a270936036445180b3049e36fc6dd87a30d5e155c423474d851608e44fd893b148a29d4540818505ae092c3d2874d0ee616a4513849b1ea2038c503c0b301f924ee4fd828b0e3a24ec5488185140e3d4424d85a9146d281e11c80e30166281a52ec8670ee527ee1e483d909ce009c0098385048a008c5018a0b141e286c0c284cd1d1e0dcc4ff849b01b23d440598dbe908f1d5442386229297200c77249379e821dc23a7c26308c2009c1ec894b091e125415782a904de09ac234828b0cf20f4403e807b003624dc1ce89fb0e9e3d444518717116e290634b8f6d0e091d3e1358269051608e433b807d01c62904522874f12761c5c07f8a590ee21a5c3aa82c50f5e278c18982669483038c11c867700fa10dc32c80b301fa1dc43b987550e9a200c3d287fb1dca093422582c70592)) (q (ReplayFast.packedGroup 6 0x223c18289cd0bba08c40f58a270cca1b9c0ca8399070211a42a98776911f09644bc894f0606228a43ec10504b225e44d787a51eae253c43e85dd04621842236c67b07b20f442f989c11f0a11b428c479f820a26bc3d2867b0d2e1c1438183d907a2223c28c846b112a08c43cf4895804a009c1e483d907b6041412c89af0f4a1a5c33d87030be61c141e8888f0a3211ac44a88a30bba0c0c30c89cd08ee10d244ac6970cf608f433388950c86175c2a948a3820a26bc3d28f5712f2096443ec92706091e7e08289af0f4a17cc2f18f5712da01ec10c869712f209641ed83d90792009c012821b0bfe22543cf887d130207441b148958d2e19ec11e86670602190c373855309d2114c0cb83628f3f0c144c086630dce13940a788951426262c0d7879e912b01ec38f89c5148a228c486899b0166020c69d479f847619c44db898b112a24041478083063603843cf498193021c7c50785991425260653a859914f1223e08289af0f4a1a5c33d87031eae096403e807b111e05bc137827f01d212942508665144e26042ff86e708ae139418281d104b926060828a2712f20964012801303ae0edc30c86e50bae069418082531482238438f88d092f304144d7807d00f626043d28f5712da287c48a888f067205bc07484a512f2289e2ee8231076e186250fc105135e26043d286970cf609641ed807d004e00944bc85dd05fe0c0c11881eb0c22273447581950be6199408885530dce32fc50bc44f0c85277633185d70dcd260608289af04b20be44bc446987b20f2423447778c8611cc36884a5093a042c22f4469889e13a210cc3370bee06cc10c42598eee1d340828777047a0a7c3338259032626044a9846892db27cc4ee871f13d511a64b6846912f126063bb8105047a0a7c3338259032626044bc871312d91dde0828777135f19e41568f7c925f198c50b4777820a1ddc4978953135e27361ec83c90046004c27480db14822384468871f11d526be03e8023002605444b0c10b01b1254e152832d046a0d6a497c1050f4a23de11a835e8f4b23dc7944777820a009400986650eee139437586ed0c5e1a5c3d2896111ee0a942eb85dd046a06941ad827903ad1e9649781048eef199403e8f39020a1ddc3d286970dd2254c4b0c5dd12f1254e33d892e8f4b04143d28f29127f19e4497c2ad0d151e9608282a50f4a200e33c868a8f4b0a941ec83d100fa29f44f989d111d62aa4167823506b60cac48a851d09fe04446fc47778cca1e9408288030dd61bb434b87769007041433287a510061a5c366892f046a07b44b6492f8e2608d40f68980900719943d281050dd2200c3bbc7770e2608d44b04803820a0a9433d832d0e0617fc1ad47a591ee1a5c37484690eef17744b64263819a13a210acf5d1005041610a82630e3e1c4c0828f771e8e0f641e8807d00f61e943bb89530b5616842d38a3b15422a54242867d0a9a198c2eb851714e215dc0b883a9123a3e0c27e89af010635723bbc2a7065a1ddc17d835c8eef0a9c1ec83c90cf62734196869708f6223c38183610eee13a42ff86e68f4b23dc49786971df5098e0828f77042a0094009893f143e098c2d085a714f229d42a686630bae15e40ce82f91ea1098e7bb82151e8e041449f8a1f144e0a9c1ec83c9004a004c11e86671ef61e9417a80c706be09642748263150b3da40d04a27939a12142d58a26943f08547bb893f020a23dc34b8a1e95030c541a04a1f8cf616842d38a79155a29d2505c66704b923de5058a1e84c73b7c54241059e8e23dc10a8f77020a098c0858a4090fb0f24013801308f612141bf426391c21c64477410591ee08547bb874915020cb433d8f47054e21f41e4807d00f6009c012801302aa054c1b082f305ee0324082819d02de1ddc131838506fe121479287050e0e18dc2ff85788eef19ec1ec83d10c4e18b438287770a3123de10a8f770e922a041968f47054e0f641e484e708a6115447b835c9eaf0ccc7ab47ad8216054a3a9c7530f59093611c824c9f0b19ec34b87008eab0394338807d00f6192c21b844b0ff21d5440184671f0a3e1c6ee83a11bc13e2643387fa9eef3ddc7a34f8781ca05747724f859ab20e846aa4f7f816a3d9a7b9c4e31ee53dee11e82f5053a199c12d4f7380fa3dca7bcc67d13cd3db603e80230026035406c830102a9296603e81530e2a290447948b780fa01ec01180130a66138c26f817101aa280c38a88b711e629647b6891c9407008c00980d500fa01ec0b888d1140622544808f6d81623d9a7b4c5d70dd93d9e03e807b1a7636cc0ae8d9c9ebf09ec34b867b07a2006c37f85f30a8a10cc2fe83990dce18ac332847309453d764388850908b3e0407d4791908a1e427acc07d00f6144c0b84f5780fa3d4e11f86a305893d4611981ed004a004c11985db034607a2542ca81150a282c17c8f4d8bba1bb2536c0e301c229b44478918943f287c38f8a849e871f2c781c85710a93bee33d85a10b4e284c5078aad8be615342c882790e052a065568a850e1a2a02556c7190e262ab276fc71304662602493c2fb0606249a70fc0ff1b833d8442d4a0b8e261c545054da18bee084a3d7c07d047e1eba54ec6970dd121663c8884510b1258654c898088d325842344a998bba07b250dc5db03452586389871f143e258434b85dd0dd1285e2eb86e893f7) (ReplayFast.packedGroup 6 0x1dda3d3c8dd0e822374459807b1aa2004c00d8e370f4e025471688ef123224743868915086623ce24c807091df01ec6a880951c5a01f46ec815d0a6e38c2459c32d0e6222cc1b048dd80f635441e483d1012a11b471648d990c220b2468c92b0499232e03e807b065603d40b7446f8cbe24fa0bac3d900fa0f4403d851d0a2e11bc0ba48bb865a1cbc1b048b38026006c15388af854a01ba43fc26d06c10ae611d8111057121f611d82b890df01f403d826f04d605ba3d3c07d00f61e9a42ac7c7102b21c443747d38966057408b47cd84f60d823d6c8610fa51e9e195836104de05ba3a4c1171de61d5a37fc7610f8a1f6a2a9c0e31701128e25181050aa638da345c81510be1fc22a9c4a30aa6088411189228aa701ec6d044a386763d5c03d82190dfe128c34587ad0e9221542a989aa8d17128c03d82191eae19ec156874d0d16197c43e87cd11760a243d347cd87920f6427389d5138a26f43e6898490fb0f241ec84e713ee26244f189eb0f9b0884266871d1d651eb603d8aa514fa269c38e8553844235fc04a85531d5d1e9e2518f5700f6086437f867b07b20f2403e82ad0e9a1a2c322865f0cba139c3d689ab14aa275411083410f96215c3d3824d015602d40a988ee8f5b009c1e48013070a0f64273823b1eae1bfc349887d0f9a1f3c43687ad1326292452282210e3a3a9c2af86bc8f5b1f343e7886d0f5a271438e8ee690fb0d141a0871d0442266a3d6c07d0f961f3442b87cf0f4e21b4126824b015602d43d6871d02a623823d6cee70d7a158453a44a39eae01ec10c86ff094621f424a847d0f5a27cc4d388af14d222ec110829301c624ea3d6cf570dfe0a5442a89f7135622cc53687ad044224ea43ec07b0432128c48048558e362152251cf5700f612647ac887d10fe1c6c4d584a3123121fe03d89a70946245243ec87d10fe269a463c10b00e1230e42b87a691770b343d648b7816609323dcc8710f7121fe03d8d631c4a07d471b487d8dfe01ec6b18e251c6e21540fa89aa8f5b0b1c16489d50f5a25f242ac2950ce2191c341885510ae1f2c1a282c7059a0b5c4d9895d0f5b064c0f446ff86260c544c44305834a075a12cc1b3041e09ac0eb4163860a243412c810502c614f429b84330dfe27fc7b982350f5a235237fc07d00f605c448289af14661c5451d82191f0a263c30284a3810608846a84163860a2434082825902c60f641e88f73054a08d41b08909065a0cac2a287ad0a4211f446a4163820a0c1448689af04b20f441e480270036004c2518533116e058c1bf89ff146620a46df8715145628ec4a78599145d058e0ad853309e60f641e8807d00f6125c23e8f6d10fa14840a98a410ce2086446c88d110fe2374463831701c2020c77281630dfe201a45bc53300fa22ec24b8f6d02a622da45dc9ff1466241438a8ee3147522de2998f6d10fa290446888bb1dc62962251c07b020a01f40b884a3118623ea251c2590a8a138c18284a3116e125c08588d5026a3d9a45bc25909c6243408289af00f6008c00980d514063d9c09a88d911d621fc45b80b30cf61a5c10c87051196231c135866704ba020c11081d11aa1128e03e807b1bc202546a24305921a09641e4807b004e004c1cf837f094614f418288899aaa1d5604a8e4a860b096425184e30a66041429e8909135e243444484c700260f24013839f06fe1d5446c88d106e61c5447288f30bae1a5c7ab861906c624bc11881970609242611a835f0dca18623aac07d00f605c400983c9004e0e7c1bf875512120dcc48885d706c6074430c47558eaa0dcc4b3496d846207aa4b3c9671187177411886188eab004c1e48027073e0dfc3aa8a490bae0d8c0ca89668eab26bc44480130792009c1cf837f004625b405580d501b61d54240824511863d3a4b6cf67016202d446188a713920aac333825d12b3064c4b848c38bae0d8c0ca819712b1222603e807b02e2004c1e48027073e0dfc0118a5111d624544618373151a175c1b1819701b62222461c96d1c9d128e48680130792009c1cf837f020a26bc03e8dbf094629445468373118623ac726813d1bb9230e03e8b7f02a922566e6813d1b3d1eb6011801306be290417a80da8947243412c81050046004c25184810f5a3dcc11a80d506be290417c88c28f5b096425184810cfe243408289af00fa3db4520815311a2296434b850d0e0a3d7c7c244a3873e243408289af094601f43d6889492db01f403d8d5502ba377244ac105121a008c009896d046a22541af496d873e0f4400d8027072e2434082801307920dfc4b689750cfa06dc4f385a5141d25b61cf83d10036009c1cb890d020a1c5400983c9004e0e7c1bf896d129e25d66df892692db004c1e48027073e0dfc6df85a51529253e33d85f31e4d249e2cf85a51511243612c8489091a240600d801300e1228e0db85928eef0ca43bb489585f20bd406d888f9482230a444c07d00f605c452889d11efe245243ec07d0a663db4526479f815e22241264777836608a410744698cf23df212cc25908d20bd417c8105046a0a944bc802500261ddc2eb81a503ae06dc4b8859912e91dde2348105046a154c30c46ff90ae1e0a2a9c3d1079211b61db843488d325e408289af04b20f6c1e883c9004e009400d80130f4a19ec34b8f570f3e09cc13c827b0672253c236887d0dfe))) (q (q (ReplayFast.packedGroup 6 0x3e4e19986a3057d3e4602283fb08b60dfa7c7c10915593e3600f81a2972f0dac5cb4f4b807a3d2a7c5c03f00e13e1e0518cc7807a115c6634f8387fa1b7c22e84ee9eff06cc1084b978b7a2e5a7bec18d005d3dde069866d01a93dce3b0857490c3109c4304f6d881616241c54f698dfe0dda7b3c5c10b7e190a7b2c0d301aa19b47aa47d3813e04d43e94ebd8b7605ec75e4f5f8b761f927aec5a515b5205e3f288169e4b102c792493b808a24ea79fc3fb1e7d2cfe01481a081bb2cfc12d40d781ba005406b4a698dbe1b3453e8a690c853d6619788229e770f9c79d4f5188423c8a7a7c3a31e793c060208f009367102c4d94f47876a01c279fc5731bf13cf62b183769e77111c1ba4f3186661a8c3844f298a9a16423bec77d077d11662e085bf08a211643214f258ac60e8c7924f278fba1f42792c3770b121f443ee838e9daf010422d8ed69e430fec0238573076a0e0278ec56502f6173c4c581da9d9f00e47674f0187563bee02b80709de3027c09c811685831a9c1604eed850a03bc079802e8ecb02143b281da9dcb0fb435985d09dbf00740384edd82f6076a76cc55507013b5e1da837e9dab11ec1cb4ecb9d96076a406c80d09b13b46556806e9d9f172c7988eae9d971e6c3f74ebd8402076a75cc4ab0fdd3ace0be802e8aeb050c018807e8adb15b42ba86429d5f111c1bc49d5903617a24e0c04100ae0eac03949bd895a027c08d49b38b120e3a438c38f0bd21f8e40d87e290cf00fc0e8806e90cb028c095486184123c8a42fc4b30e91215e0e681d50509213e210805d011521361f58f1c8b5f0d942d7484b80a23c82076c67f01d91d260188748905304d47b2441d883a20a21bac36506e90de61b2837886ef0d941bb44658cee1192424c6771dc91a0e338868288cf19dc23346fb8ce61bea37bc6730ded1be633986f887170d9c1c5438f86ce0e3a125c2390495093e11c824e871b0d9c1c64823847e26ca3e7c7cf13811ff621289d48f9f100c4de47c18f9e1f023bcc7cf0ef11fa642b87e88f63215c3d847c590ae1ff23cdc7c50f351e363e2878c8fcb21843f24809904620223ffc8230ffd1e064118780906f219c42447ed90ce21923ddc8670f751e76438879c801f213c00747e1909e1f823d9c85f0f651d1642f87448fd7217c41b4623909a188a3f4c84b0c450efe3f583be8fcf1fa41df47e58fce0efa3dac7ed077d1ece3f283be84cf1ed413347b18f66099a3a3c7b104cd003e3a3800e8e8b1d140074ea780fa01ec0b84aa987d22aa26fcc041070124261b48908914719f44514da18cf63cfa4a9c72f12a52dde14c8b769aff19f4793412d80fa04b2094c07d025104be03e812e826301f4098439d86d60e72044c07b0111024603d80908e0319ec38042c5847e0b12161c23f05851c2633d87088e0719ec381412b80fa04aa221c36d08850dfe1b4837e8e0f19ec38340a9848602a212dc23d04b5164e33e8592990719f476c45978cfa165a2c7c67d0b1d2e6633e8ed68b2319f42c845958cfa16521cdc36b07350e5e1b5839686fb0da41be438586d20e121c1c36907050e061b48380830309040c0408b80f6022a4aec07b1dd911ce33f8472811b109c04646358c6a25724bec41b12f920fe39989ae82c71c2c0b141058e16041241ec6711905206641e883f10311d2609a809f0e9201fa5cbc41f07b929f625c8a7c96ff0f041e684e896f7081479e4841840a0a1240dc81b10812de62db891493d701041fc836908a627aa59fc04303412ab60298055050916b62c485ac95530ddc03ccf310b9501de03b801100f1069e13386231e021ec20cfc1a7002e067a046c07b00b6082c0464aa5853a0a9c0694aa182ca0a1253ec4b70c8527064e0840908163b5253cc13b1bc11dfe3cc877e8f6f099c3e787b694e30da41f9837e93ab01ec260816913a929b671f813d1bb528ce1f98a328eb321843ac4a6986da0f7252ec369008e0e0252cceb90d663af252ac23f1db929465068a210e262862407c80f107e1f5a526c03500fd27564ea812a948b1a843824a33876210d24e6cb97171e1c4c5cc4793939a1e4a513c051007a01ba160c23f06620b0250fc1450276378a509c1451ce1280e11f82c093ff115c27342bf847e0afa4fbc2a700dd27ce0e9810900dd2126424862293d70ed41bf49e7888a25824f1c01f0341275600e808a8f0b208c3c249d18aaa172a416c82d10c21fca3b5c84f0ed51dee3bd89cd90be1f42403c857100d27160288f22811f01ec04749c1937a3b3c2078eca937b101c2028ed08ff729743fd49b780560f724d9c69d057d26ae1b78642934f2dec1648b7893370edc0394993854e0d624c7c52709b5262e78f882a8f8720fc3e147618f8a1d824c4c4b50a39261633286e8930301f40518f3a92fb01ec028808a92f30f141e089758cfe19ec28b4967966a0e4459f495d84ea18fc2c845af8b5e0dda3bec83f0ef91b2e36586d70c85253e02b83ab073124ee22d80d492470f0c1e4891d8486090401749199de21732419c81b1066173248ac3f1006201fc77885ca8a3f206c419451b8a3e0f3428d48858cf60ccc44247058cf61c12486c2ed0d3a1ba2484c041076a0e0a482c23d018e0a8412d490180fa0af611f82bc91f704f471747ef8fde0efa477c7ad0fe50af619882bc91bb0cb41ad48b380f6) (ReplayFast.packedGroup 6 0x6227fec6471ff9232e03e807b02e20f641e888cb0e761c9c28b50b78dba13b285ac6950df5013614f866b032e0972025c04b009a1ec2859c32b06b921164228348a1630a8c12d50af854619847aa47c38f861d72856c193046207a2855cf37058609ac3138f54a1530b7c3d74f1d8b76080478e50a7865e3cda852c3f100fd428e2af8b78a07f16dc48c47e79e5e1f9a46ec2a90e562372809c335207d231e22b849e903300f446345078bda2064283477f895a0acc09f877f202542861558284a13f0bdc1af509d82f63c22371c6e30c85426e02e802ea1330f542fc509782ce028c7d150138b76404a84ac2a104ad424e2dd817b0bd21e6c0ed5091809e26ca847c3d5005d3fb67f6842c801f003c3cb81de988b042c03b49e38e2e3112008c01113c5210e00f857b07311e6e3cd8842a11b10541d6908b80ae0e62844c54d0b1d421e028895ca10b1e640ef413f856604fc08d508384a60672831c1cb02fa0672050c0a1020603622b8c5bb20c515ae2b8856b0c8542060208382a0ff1ae42da8918a0fb101c1ef8f3b11de3fd214bc297038d1ede11d831d0f6d26de03e84c5057626da52ec3f314b941ee0d0819f02fe095432147518a6e1d42416c82d0b9541e61f59077806a0dd283ac3fd07ae17542775033882a14f481945358a6a10d2839c7d90a3e171a838c62908bd41be77e9008a0db0f1421a506b896a3fae1fe8fea940f0a34503410181ca212207cc10104c203e2834c68f0ded419e1478682a0cb105420b8472a0c71bd42f34c3f8282390a582c0ed09392aee21b844a95730cb47c64ab1960a2ac405880af187d2ac65588ab9016a2aea0d3c549034d417e02e8421072d3e36153835c936f26dc0974b0780223e323a8c41708690fe63a8824e870b0fe40208384871b10341c64b0595622c140598b069f2b1b9437185769acf053c06b4bbd8c961a0a5d9c4df0cca1b9a5d5c51317530ce43834ae795ce359c2af8d6a95cf158c2b08d8a808f15b4023838495c72ea45d58ae305922b9a5d5cba905960b3c5d54ba995ca2ea416a8bb297633e545e48bb105922ef27cacf9517660b445d54f95859a0b5c5d44eab89fa3e522e8c0e902f117260668eaa81cf03ac073802e877317241dc85d0995f32bc82f506187d2157c1d383769b83370407f505f9a2e02546524caf81260264657505d8f16416e3af807ea0b319fc33c84a09d5719b412e4d919b223aac04a8d7a9b2302640498d90a0af03bc01750558fda21ca829c7530c45414627d8848a09f205440e4d878126361a826c7b910c5412e02180d2a093157c2b08cfca08f16d420387b2a08b05a44be4117827a12b408b5043895a136a278c04f071d13ae27583c509e103ce07980e900e14106038807303663c1281fc07100e606cc7df503d825e3fcc095503b883610d248cc3f1123201fa1c6c04f071940e602083ab109540de4de80bf05a21372778c4ad1de140d640784dca0670eb421a503185661fbc3cd81dca05f1d5c03f502d876e01da815c375101e1362814c53d0869409e038807301d2215a812c4271e45408e0288860a0431d340ce501f8bea06f42c8501d8366075a412c0ff0a5e1de4412501b81c60a3407d87710ee63d0444f84650c3a093280cc4c10259405e017891d03720a1234dc0e101fd1a6634c869b07b9405619186f8a02707dc0ee47258d2e1c9437350118d2a21f2807c65109aa1afa806c2f306b93d4602e8f50a0171a3c37c50098ca20a4c16b88b6a00f3934802c6b31ca1400e39183370bee3682800c64b01f637066e086829fff1c4418c83449fdf17cc3834c73862e0d12637c3f31bf131b61808904970f192c38a8fef0d052e163338904970731b45c38b850b322e0a636cc6f0b4e16846364c6f98e61674637468b880a10b434585069ffb1c6c14a86831e860d127fdc6970e09263e255898e884712d421183dc9ff329f436684e69fef14942164ff58a5610b27f5c53f1fd5132626485c69fe70cc44114ff187ae13a27f7cf430685135e25d812e877f0efc78984d69fdb1ecc3f8478d87c616dc2b085cb1fd21e3441a4feb8db2139a7f4c17b030d3f9e21285189e1700ec2b18f071e160dda554c36515513f9600e80749faf13040bb4fa39f460f724eac66b1fad1ed64ea87b494071a745014fcf82f63f3a7f1c10b144d3f3e01d8fce9fc33c2c0c34f5f88163d7a25fc84102d6022a25ec4bf097a3f2a7efc7b710b93f76212808a9fb700ec2b283789fb316dc3d94fd783323d527eac5b703b53f4e1d7884b8842015c4254fd180ae0dac1d7841c9f9f3d3c7858f069553157c5544fcd8d460ccc3814f3b80723cea3b2c2010ec9130e26284c31f9715a42b786429f930ac409743a987520dfa7e2c0511082215c7e24fc78a66139a7e2c109144d3f0e2da85ca9f8301cc0b2816710ad3dce26c8f7310253efe086810705093ef6019807e9f771d8403f4fb98cc615e27dbc5b71e313ed620787b290970e5c42583989083022c4208f229ed33da403f4fb3876a3e9a7d8c20b041a0a127d7c10d04b53eb602888669f5714cc2744fa982d605b41424841866a21027d3c03f00a23be27d2c14b014604ba7d1c12f0d4a0afa7d0c191005d3e7e13581729f3b14fc2734f9b8b76076a7ccc42701152a860b38aa09f2f3d9c1ee4f95886e11942258f891009)) (q (ReplayFast.packedGroup 6 0x24420bac01b1522003c39d872714ea2a5413088cb02ea244427f8e4084c3006c54882f912e1080e189801b1522003c38583450512272417f897083f3006c5488163a17a25c2082c07d00362a4479c89ef001e1c2c189834305220a544a1883f1519006e007801b020a1cbc507410580363d5c4f78313059a04147fe8a8c820b006c394800e815b038c07f40239e061a0a00dc01b141e04144cf8023058e0b340564023820a267c00d8a0f0d56003c0b187430d1207e414482911392250c0d9822b004507e60b182030036283c7ff8a9482c704144cf8a950036283c18c868f001e1c2c03d853904c23a9c48881630f8e205437c90c30bc614141098a61043611d423f8a49170e2a320b1c00f0a723a9c48882610e1631ca082ca950036283c08281f902c609847ff800f0e161f2c781873d151a191c3414261852a0a4c5468499114d07e60fc897082c7003c00d86ab0e8629d45078a950d1e1c2c0b182610526229c24984871492298477390511e82218a0b1c01b141e08840b14203801e006c355874314ea2a5450783190f8e080c40a8a49218611e427d8a6083f30b1c16b90ad1391058e007801b0d561d0c53a8a95141e0c64347870b02c6292410183431db607e2101ca950036283c18c868f001e1c2c3e387c9102a1fb48618ee709fe07e616382cd122224044f7416394ea2a545078319001e1c2c23c8a6109f60d2442a86fa820b006c5078a950ce6003c3858943043a06ac14881050c3e191c3288a8d149211e42498a610aa6229a082c94303f2239400d8a0f043a0a440828a8d152a0c64355800f0e1601f403d8163058e0d0c3e38815218613cc39e817114ea13fc48841f98036283c10e8291020a2a3454a83190d1e003c38582d906861f243f686bf09a21cf453a416387b20f2403e815502a214fc4ff4105952a006c50783190d56003c385807d0d021a0c3a1885d0a7e1abc1a182c705b20554472401b952a19cc007870b020a267c191801b050e0aa4153829d054a21bc54688a71392250c48886470d0608e40d580e11fbd041654a868f001e1c2c03e807b11660ca44a1873f045a2a34109820f0c8e0a642f1827f0d06214440a86f90dee0c9427990ba80372a54191868f0d56003c385807d00f61d0439f8a75151a191c00d894305321a0c42888150df613cc27f84fb1222298419580f502f1006e007873f151a1d0453a870b046a1e9c00d89c9020a405443a8f03100e1a0c130829b114e008c0db8927145612442428a4920a22982082c5e5151206dc011c95903ad006e1918673001e1c2c03e807b04720a3c8338851102a1be437d81f909e613fc2c0891101be0cac0bc400f87b6004c00d83d1004601ec007810502c62a441018a950e221c343878a0f151a29d43bb82a50e9a126424a848b08fe267c4e48803114e28ac52480d914c20e5c31480b311462a242fc85e51ec5080e007810504060a941968361001e0414101822f12e1080e7ab8203001e058c5488105141e1c6c54684a30e9a08c41834203801e058c0828203152a0ad450784a3046225c215ac203152a003c4a981048407003c0b18a91020a1c4447b8a0e815b429c4f7400f80f6358c00780931c6d012e0708293113631ca007c04b12e2003c0f08e46809725c400781e1043601f487181931286012c4f790bd21523cdc16189011522283c13583110c4e244416c829104b6239405580c7114e0384422404b9c4a0acc03e8dea801f25c400782c703de012c50790d5139202b44f782cd0bba2a42056c07d2155012e4b8800f1c4a01f402589ef056637aa007c971001e08cc507404b85c21eba007c00f06260c6486e400f9c4a25c403d800f1392012c47282fd1b063a240f7803302f606243c38f1f1d7a17fc75f404b8096003c4e48e2512e202b43e587c90eea1fb472382ff05ce2a444f782b5201e29243368ffd151a0a8c249847904ba229c53080ab05261e72056c21b068d012e00789c9043625c403e8dfb05fe0b9c54889ef0d2621f43dd87c9068d003e19d821b1c4a25c443d807d00f608e414483430f961f1c46187b9040633246fd8ded1a960794019817b009637f42db83f121ca23940078a910b9e42f441589ef0e8a21f4056861b0499003e12286ab0ca60c2412682b1015a003a872c2eb060627bc8638a909b37124c069420384360a241a187cb0eea230c1018135049a193432c8a8d1492124c23c88a714c21e7607180fa840725c4118821b05120d0c3e487ed0f8e1e7440a87cb0f1e230c4b88203044e267a101c94311ca086c71289710356439410182011b36439c54883030bba07ba873c65320161af454a86931eae27ba6cdc5b716f2438448c420391ca086c712897100f6360c10181e5060616ec6cd8a91122a4382872c033038d438e01280131392068c86a822f141d435616490d4a1c3194c12650df80fa055447282cb14d943764f78f571529436e326824aa1b30a7486bc6671ea9435616b89ef217a2a42869c0c702a143466a78d5305663512867c71f219b193483350cb83a20682864c8552015429e03e90a6a18f1a4c43e50c5866e1c1a861c71121831a3c37d492b868224ac12550bf9ec21a6a76cced91fd142f603e82ed1e7142ee0bc891083b30c6444f87c90689046e78f8ef303ba07641de800b023542e63f6885291d316844744eef9dde) (ReplayFast.packedGroup 6 0x44dc1d7842100a20e642fa8f50a26f448c2dc8e57006a157c1d1913580f216dc70d513386de05fc01745b9a246399a258c5b909621eca898c1bd0b2944be25d8130a2470e9c891512d8cc615fa21dc43b08e5413e37d904f0a594476203911c9acf042c6b3512b8216115c2535129853a0a12893c5630b9d449679790eca247026471980351c2a44862db8aa8909f017421083991ea206f4427500d881e403288fc051011144762da85e8a2373cec40784ad088e04e426c511983ee445e2dd817b1d9544562dd87b48fcb1f9441c4ff7880a3fda889c7271b4113de27b842ca223041412d910f8cce13aa886c32906b5442e33c84a4a15307b485440d7a1ae035a884c5b50aa5441e19f8e6aa20b1d041af51038a7e13b2880c32d0e0d359e22b8d66a1ff16d42e650fd9f7e01ba08ec27f04f205f408e50fb85fa068a87cc55f21bd43de3ec851f077143d62c48e18814b029401750f3847a09040d150f1892e124427350ef83260a7c17e8256a15b162485650ed80763cf2875c23d048218b431f8577034543a60e981cb0509439e2128f22a1cb03a414250e38fba26ca7eac5b71db900162af85b71faa001403c50df8b6a01e27eacfb713163f5286dc32f042105ae01f805102d6436a4f9c03f00a227cc55050ad8b7642b286ec5150e85359e1298d66a1b727cc142439d88420e7286cc51f1dfd3d8e21281691ec604c286ac82b0fd6179a865c00b017d1f0e21280510f85430e01e810b0146052406a50bd897613ba85dc7bb0e8d215605181492095213e42788551ea142d641587eb0bd207cc7a850ad83ee17a208ec173023a00ba7a7c4bb1e9d3e9625d8fa4a15705046d74de380f6014401f891c94cb0f341e084ef091213b2414c82914ca050c6f14fa183363e8259fc015167d42a611e82410349429e2b18e08a12f05147314f3982b23ce40aa50859e2a01fa841c05b10810e7633e867f00ba0e7271fc3fd20ea17826d4ce3f028a050c6d44e3f9c7e05046d84a139426391283cc07f0dfe0dd250fc3eb006a04ec1598a1f00fd419e03580768ef73cec3bd8ef09f8b3cec37f85749cf314942958e789d5f38447118e898ac6289e0bd85ce821301ac7a88207040a213c210836b00a201ec01e8e89144e24740848fc51d9e19f41ce406b9ea2081c4278421204601440ea8eaf00d60e641cb863501ea3b82757c1d51ea2081c102884f08420dac811805100f624744258ecf073a19f42bd8eaea0c733d467b8fbea0bb382c70e8e711f3705ec7cd505b99a2333c7df5057880e10b2823c57b0342073c77050118ac6380a806c4b30f653ed625585bb1f6909460e78250a0033eb408684be9fff042c51381d5097f109402884be9fc3382c09e8dd49fbf022c0b288409fb7208c0974fc7884a1f0e0b4808a85bb01fc3e182dc9ec700740454f0787d600d482e8f069eb3028c0a4804304a6036a7abc3c507ae17827a7c07b12b2052c84b4f4b803200b40ce425184a2067a79cc0a302613c961e083cf0bc13c763358f549df3189c31b857c9d9f19fc07a82849d7f0c1c08f830e9d670e9c4654eaf80a201ec42b806b20ad3a9e3cc905a9d13040c51345cf8076173a0ecc70f03b137f61f68ece852f3e1414b41638cb2058a6fdc3e91e3915c620785709bdb0fc42e64d8387c6411a6a5c29b2001332601d8f24827f12b409f4c6f853a4032636c0391d5d2e1e1958f8c814300f40504b85851e436a5bbc03f20c513c620684f0952b0c7c85a4a9187d23f6a546c31f202115d61f78574937b04e44de407987d201e41bb4a8985ea43622e4c2a10b9129d63338c6c94db197449f4a618b76077a06ec0dd033d29361d1837694930e8c4d94a2b80ae0eb443d4a1f8ebe16ec8424a0f82963e1a4ffc0e902ed27be1948216939319ac2bb441d86d610724d5c03f2195267e2a68b9893030ebc7a549718086420a4acc14b1301250e1d58df8924f0ecc637491187ea14f481d490187fa1b94472817311ef12d47e348e58976053427748cb87be101c7a788ef085922ce1fa9032914f0fac526489b9e5e41e243dc03f1df121be4be908710ab0cd410848458f5a20e2403c5890b5d1f1e20a83968f4f16241008c248f0f1e243cb4745908e218c35f46f986da26aa1d4c5130e090b0602083a8824f049c16045cf9fc20dda2a9c4ab1f69128e1d289b288eb01444be9013210d0d0e1768f588617028c09442c386d6017c75942978e0e2214196830a84c3376c0ae8e4084071a4c35f41f9943e29b20bac4fd0201058e05a84cf1575041633680cd1f5d003e007897080370a6c5de400f80362a4400781050e72283a082c07d00362a4408282c71e7227bc1308a95063e003c38582cb059223944e48b85215a229c4a1829315321774113821b03de267c1a4818303561f2c3c78296820b006c548810502c627ba082c00f0e1605d4507810504061f2c78181f900362a444b8873304620bfc54689c916ee193434141f980362a4400781050dba05d4507870b00f607e44f7831304061f1c3dc881504c22a5434a9011056e1be42f18213133e08040fb89711aee0c0c09e88e484c3003c00d87231521041600d8a91020a2a644b8410582ea283c10d81050f8e205403e801b15223ce44f78313001e437c29f8a7504c21c8c54a42b588ae096a130c00f0e1642d427984ff1d4e)))) (q (q (q (ReplayFast.packedGroup 6 0x70c03581fc896301dc0ffccf319de3efa05bcf51204607fc0e681d5038602dc02888191e4610941e680891f4e262c231c3eb006a3abc25784b108c6368a258c3eb006a3f1409a824700fd12be2318ccd19962a846ea44638ac6173c2d7817b21e90e3e70d8e09214e289a14bc6e5227907fe05b805110323c8c21283cd07823d447d3898b07d600d481181ff1b5e36dc6d68da31b66232c29185250a5236c42318db883ff02dc0288073002a01dc40c8f23084a0f341e08f511f4e262c1f5803520463f140ff824700fe04d40a084af052e3914738838f1bd112be7058dd51c060e3e372838f11c90a5e09983eb21da158c79787f520ae12bc0f28bd30c12422414b8bd517b617945cd44af8a460fac8428da908c71b6489f438f891a44f2123c75f0eb6206c797837706ea11142b18dff1c0e382c7068e111fd616242b88e1283ff3f141f5803506ca386c7348e091cc6399485385bb02f643b4786900d0fb209246f087991c7a05347e48a60816f3d447d3898b0412408c05b81c303fb0fac7078e7b1cba07f40048cc883fb449c70740b79f4e014440c898b0412408c03b807301ee043400a80171e4610941e683c1080202247a88db506e20d8c6798e0f016e158c61141cf87d600d41b28cb720b6418c6708ccb0b7605ec2038edd1d963f143cc8f1f0952339c3af83fd109a01fc372814119ad02de7e283eb006a0d946778e211cba383c73d8cf119da39d473785bb02f607fc0fe900d1bce2a840e08583016e04cc0e7812f0562077c3cb8f1f1e5e21341ba8a0b05da02d45d640b787d600d41b2807f0eae1d6c3ee84b10f661dac797838b071e12bc1bb837508c6001c32a855d016e20dc123874693170e7c89a9087040e08140f9860b1f4e014481189111032262c1ce90670dc642324c5c3a31bfa37446e98dc3131636f26fece191cba396472f85bb0abe37f289ad139040e08141d183a7073e014481191351cad44e61d183a71ea2395a48ac5b5122944d61ce842120ce0e64371c6351f7d1b4636886e2a0c30b940974f879bbe04d46d64f718c5e3dc22e1c6290b853bd60f78236930b0f341e08b7f130a13b261fc5630dfd13c68308d5a823308241f58035187e458c89c83b7023201fc3ab875b0fba3cbc1bb90ed0aaa383c01f81d1145645ac62280771cba007c08684f10346096c2c186611705046609981cf226a3e1c77a4115822a046400583bd03bd44e68b991629303015c4c04ef5a272379a61fd17122c645cc515842903c2082472e8c3f076e015430285951dea39ea8b9c209215545c610483eb22c642ac8b890ed0fb21e647108ebd0c0a39ea7ebcfd7025d45c61048e0ea2df0bf406c51638412357a8a4cad31626168458a5147809e332261fd16b1ccd073e61f8db48393073c0e48284a26b390c0a28e6e8f8f015c1d687c6a2533efc03b51218282354a855c0951ccd421672385291c8141860a28d52931f0fac01a8145210a1adc4c74e3f87ae13ba53cc1031da1284e37283fd0bc113263728e3e841345c410443bb83a23112104c03514f2408c8948a7900a2408c26483eb006a157c87c906115521f643ed8f2f077616dc28f87610fea08241dc807f085a3c8c35581331426148c1e083cd09d929e626483eb006a45bc71e855f06ee1f6c3b0807f026642ac53c8f87212d3e3e01e80731f1e01da86fc0951aa542ae8558e3c8993437c89a8fa7204600d426483b72251132686f81e1226a074401f916d1f5a3e9c1f580350852448426450dfa26a0fac01a90df2046157c1bb87d90f3244a484390f922c544a687c8e68a1bf44d4028902307d600d42af837721be1f643ed8f2f1c22147c3cc87610fea44a403f914722923c8c355852309a20f041e6913f1ce13ede1f580350abe0ddc3ec851f1f6e353a89ad13522e300d42af860500f216dc2da8e22a26b00d42af913522df00d404a91211a9d45365cf808316791326028902306ca386c6688e230abe418420385b50fb21f44797851f0f661fd48a684c909521aac70e810721e204341e08840a2db08f4120819c988b0edc622516b876e21ea8b4c3b70ea1459e6a780951c35459604a8d4c84130824711435386a608da8b1c209225238428b0c01500323e8a894c1f304123f547114ff39f8a382a4acc9591f4a3fcc85e4e9d847a44a26f7ce9d0b6a37ba128c55504a1457e0bd8e1aa2bb1394377498b9faa262c74d47878f0e3fa28adcfb5028a40ba8acc7931f35455e2c4911c84a3078412851558a5210b237fc3eb0aea1bfc6364c53990e324c38f8c52a2a710443d943bf881e0efa87fc6b321fd45463a681a2a29f007c00b80709f5f19ac7d747d39e2613723bec4b30efa1f4a1cdc05707350efe35985b507d60d9429384ab0aa60efc4158373229b16d42e3514b8866183a8a4c5cb077610b28a2c5b52289451e2b290f71e21451635a81411231450e02b887a899316d482b84c91b0541fe0a2907e85670acc09d811b205d45062738a1788aa285a89fc03509ce13b4222813320f144f625d814d09d944ee01e847490ab094c42a50bd829642f2806c135201a40ba89cc13b1c853a6e2da8f18949b0fac01a855f149937be74d900d1bdd44de0a191238d662462785c17b1e1542d68918e67226e3f4473283af084201441cc858307d6157c89c8e690b6a103c85a8fc2a273) (ReplayFast.packedGroup 6 0x1ed472480510112056c791842507ca02dc1b383a50b1236ac7288e4f10be37740b3816510ae0a5c27b85bb1c2d0a5e2ba807f1c9a050414b8e3889ef101c3af87570eb2206c3d987f309ee179a3dac1f31c92101c2c490931c2d15c605b8e4a801b15c4006806b80820ecc23a400d8ae200340358e0883b7059c1da9026830f076c00489b280d70f8c81c80410b6a01440358f2301121094703804100a20d9c6d18e0d006240341da8fc11ba901ae02881f3040a081c4038e070b6a162488e883910761e543f089b30012076c6ff400d8ae216d402887f1038607540e6806b0ac200341f185cb105620bc41a87dd0f121d841158089154200cc03f81871f0e0024251400d8ac2408c2b887f103aa12fc0e681c30b6a01443da8089154200cc1f885cb105620bc3c48fe9030e00346f747b583e61ed2403c39f0fef3efc03847f1808201441da80728f6b15842da83f10b9620ac78f8edd1c3515c605b857103aa01ac25f87f11c9608ac8434571816e1ed472585711c0a3d440f983e30b6a02dc2b08fc310563c7c76e8e168ae302dc3da8e4b07c61fc421289c503e638142b08fc310563c7c3f591570ae11fc61f1838b1f8613d62b08e0487170f8c203882b0a3e1f743fb8e4f1c920d9c1d28d8320ae162427a838a8f6b421c1028207076e44a23c9c95b030a25ca3a3c561122915c67458f9b1d29157601980311b7514060a082491dde01fa258c589151512be1cf881888030e9c1d18e90871f0e9c1d18ecc86f300fc8b643759e5e0de20cfcfa71f5a124424b81e303a20ff41e68b7f21e229d42eb819e852f0ff4372913d120204742468076824f2fec5ab85a117f902de05b805122d6262c1048297204602dc84381f3024d0d4e1db913a852f182c05b41ff876e244206bcfb50fe102de14b8fad016e035c1038205131608240ff4297816e035c0f9898b0412408c0934247829e331a093c3eb1c1e12bc7108e0f1f3639ea08ec6e507fa23942448296816f035c11580d7040e08144c5811d1f5a00fc0f1916d016e3f8c1c740b7823a078c01f916d1f5a035c1038205016e109425a853312ea3efa05bc11d03c600fc8b68fad01ae081c10281f3016e0fac1b29023075e157424b84851f7e418c82d87cf19be33ac2c485bb17e62fac27a87b4823b035c0f9898b07d600d40289023024e10940458169023a091c7f1840110523a9a123c98b07d60ff425a86e50a6644fa08ec12700a21094045816901ae07cc4c583eb006a408c7f1835302a204741fe84b506ea11147d5412781ae07cc05b898b07d6408c7f18127048e33342578400848f0ebc0f282071316014481186e5048e0f341eb84bb0972022c5098173058a08b41378f6f060d091e1fe84c707d600d4123913f00fe122478d44af8f2643b2093d02307d6262c06b81f31fc6081c05b803500a201ec1a984af0116089c2588127097605cc0a8811d04de0ddc12b9011045a2b8a258c3af06a60ff426383eb006a091c03f8133096213a424b806f003241d41ee44b187d600d4222849106ea01bc8b0811c895f07cc1a984c707d600d41e68421010e091c03f81331416208c096884c88c70f3404381308803333482e8fc509610d4e1f580351b52333403f875f0eb61e64797905d1e7612c208ec7d90fb61e643b0807f100e12c46d140d780a23c8c21283cd07960f0404480b7131608241f5803506ca408c06b8fad007e07446f183531fc6043424884971b6a3f1403d8e2119e639ec73a8e6f0b7640342748de7023a2a821a9c0510112035c7d680e91e460f2c6f181d1007e3d4405b898b2046078c11b8fe30c120cac153849106ba24041a98b7b071f332c7df4353a112411a06bcf51131608241f5803520460d4c0e180d70e8d07f63728a6481af3d4405b835300da07340ea81c303fa00f4028808902b63c8c21283cf0802262c1f5803520463abc1c784af021e035c0f28609196e284c5d687f30eb21eb403f83770ac63f8206bc3cd07d600d423184c708ae091c03f813301ae2992231c10f07d600d40aa81f91eca01fc04e8757048e3bcc08b43539fc607f60288f23084a0f340448f51131608248118353038607540e6846303f90d4e7a880b72046262c0288f230802109428080890ae209bc135810d02e601bc00a884503ca0d4a422c3cd07d600d4422807f144e131c1234845879a04cc7ed8a0a8ae33d4405b9023131601447918401084a140404483eb14c208dc304832b06ba335c70d8e691c12395c7328e6b0b1243b4422857099af0f3c20083eb196e284c5d687f30f5a43b4666cff31b452eb62168e791759332e65c8fc519d132de20083eb006a15542eb83770fb63cbc3b087f500fe10b40998e7914ca2eb673691551ce529867a880b72046262c0288f230802109428081e5079a0fac01a8a27098e091c03f85dd1415289e1f580351b5201fc3ad82471e5e3f148768da2941704cc5328da893f70cac465c0e902e521364fd8807826a05046ed450184120fac1b28e211c1e39ec72e8e750b7643b42c487d90fa2206c3ee87b30bce14047b647479c1e158c73d88071cb91b8e892875a8abb19f437144b19b6e3e6c6d241cfa2b243b205bc0b7040e08147d3898b00a2408c40c84b1045607cc03b8371039e3efc33e86250c6219e42be8b828963408c4c582091f4e02dc10382050962)) (q (ReplayFast.packedGroup 6 0x3b0a765c5f704213b0e0a183e500620e84223902a9d630fdc8b44eaf87d60dda6edc4bb1bb53a9e2af86fe81d7109c028808d00e201cc28880eb21413a2e71e8e8b001a02546c04e8b9c7a08241d283a71d6d1b160c986c4836306c4017469f8d3e1c02722c36507ce3ed2710c035028a3da2701c3a1041137fe03d84271e1d37f61e38ff09bdf138c17d86ec8ecb16ec3b24ded86e213d26edc36b1bb513d627a8e0f0ac63942130c2611aa5376e20a83dc89eb157c27a4d659e6e0afc05184c51ac912f61b484bd1f2d374e1d887508dc71b8c7de4aa188aa23da505c07700e601547df420b84162a82362c29f21ad1b060d98a0a8c371b0430d86c4856b0a8c15a418181ca05840c0868286970cac0bb4347863a3d2212fc34b04be0d1a5f7c72916f52fa61e683cf0d512cee5a08c070a0a2fb259ccb3917d22cec2828bf896732fbc59c84fb16852fbe27e84ff17dd374602b83ab00823c04039847b133e0e6a6e1c0410756015c03a4c4f87be313a4e2c7151389076e1f581da827f0b4409f424384863f4a000c3a3000136f61f3911a9b4b0d9c7af484b8486212a41dc2a9107520b632c882c856f0c7c15b453587ea14d2035c10900d5157601a855c9b07042481c446387ca118a636c3e718d933862b88ce09acb01f47d14507881e141a693d0f320f5343e34f83dc99ef0e8c08c48c78a7a231a678c4810a4133b61d78818995316d420785e88adb35946548ca70ad9339e04c8e3c9287250c84083c11da9335e16083ab083e3b547804ccd838a0f9c7444ccb8b6a37b2663c7d114931f745244901808a240265bc60b0231328e2eb8fb8989f0e8483b4bf380823d1a5f5c0151dbd2eb60a18f170ae91f8e84887e3173b16242da840b0bd10e3623087d10fba0e325cbd0fb03412dee2fb83370e05299600a801d00e529866c980931d61289e19a821694170cd476749c58e1a1c4c627498b84520a9488641db806a076c03f491597f62f4c2cf8bfc922308ac80e49018762116c53848e58db2440a426cf392031211602b8399133e01ca420c15b1de114d620b85348aa305a428e41bb837615442c9483b8e7e200a416c28d0166093a411c573124d201e0218253034903ae07480eb01151fde5aa821f17391446791833501150ade34a82b68a17144428583dc814b00fc0d0829f21d22ab405240f1887e03c405447f18a7e42da3f0c3ab22851ed6028827504e6378c10883cb1e451e561008d02848701ec120824306d6426a211c5bd07fa108a3c5c00d2169042603d81088f07194c0ecc1d904951bae37581f703f6328a375ccb303ea343a2b8c0990ae116462ef857e8ae315c404a8c9c8ae30034669454f874204621bcc1d106f112fe1fe8b9688eb13047b1410980a2042209fc6530405002e01a83eb00fe287c3ab800b1de604fa231c3ef07d63b0a1cec54f0b210e2e2aa8b78800343e474d800121c620aa1bacd7f211215ec0d043538d3a1baa128c2a12221081e0b4809083b70dd43ad41d5898205a47f341819e061e0a06bc4c102d204aa05bc3ed21fd00360068fa7076a06040068fb303aa00347d383b501ae00347d380b7075e392206bc00d1f4e0ed406b419f9ece284a06bc0b719b60d9c00680b7040e035c8008e4e81af02dc72880b71c2e076c1f2800d1f4e0e7c7d68051021a041c420819f01ae3932103c1db07ca003405b8051040e393c70b84251f8e12fc7ff89c51bba36ac0f9813500620acc5bc82511c71081e00681d11fc602dc0ed8e1709e616d41b3838707ca00347d3839f1f5a01446d58031201a377408684971fbe16241c583c109ee3d142ba807f0d56393489e8a0a840b45b40f190ea83b700347d383b5001a02dc028916b1c950036811800d19ee00341ce8cdf040e0814028800d073a408c02081da840f00341028ce3001a18c431289270c1615e2102c00d03ab02dc66e41cd8b12424a006c0b700a2408c03d800d039a042469341cd80a208140e6800d2046384400690231b6e408c0068205006601040288207076a27ac03980711ce2070c0ea81070aea21043af83c10f163b6214bc5b70ac220b42164207801a408c7114205801a060681180b71ca5003605b805100f6003466d810986d2010448e400d801a042405b8051030220641da8e4883fb04ec7de4181801a01440c081cd876a206206bc0d71fed06060068353016e06041f28e4a8303003405b805110323ffc7f181c30302385c72785bb0b120e7c1b38e4b09ee38142c4840b0066424c3c6807f03e604cc7288ddd1e4604f409d8e4d03fa38e20c0c1cd03aa00f4028807b01462a847ef808907960f342318207005e21940c081490c6e0afa0b3c3b708e900360b3806b001a02dc3058e5083b70e942c483b500e635fc2b8416782ce0f9414b9039008201443ca82051e460224212815b1b5a396c42f81db1bbd1e560b38297207201040289023040a3c8c1e083a50b120ed41c08073211215c61188bd4830f16ec3af87570f321f740c3416780a20a5c102808902b63c8c21280411b5e39941da89eb204e398c0b383ef10be3782102c051040a081c203c041076a1fda14bc0b71c0a00342b882971ea207cc2108407016e157402883e51b56394470b85bb1dba1e643ca875f107215d403f85e91c9a050409a85831c72377408e8398852f15c405b855d001a) (ReplayFast.packedGroup 6 0x72c11a827905420d843a0860718f635d42b1840104a231a426a8c5c84a313442678c810b3231fa082cb2b1622133458f40ed81da04142668b230b322c82082cb150b322c4a076cb2f0b322cc2009c68f09fe0c94827400f8542004c007827906b103760878a8c81130c7415c404789fe0c94860402585a6080a00bc0470b2e31f427580ed117e2b3c56e8abf15a61334041872f090a298428d8d92801f0a841ff801721a600941288c97065632540218013020a0a84482800f01120f041e483c301ba3b34048910509d631f46b280ed117e2b3c56e8abf15a6298426680831b250376150810501ba010c64b827d04a2005c01290d3120a004c007808907920f0c1e283c7072a2354031859691ab0a8408280dd0086325c13e8251002e009486989050026003c04483c907860f141e3839513aa2ba424b84eb06ad0e5611e839f008e06043358ecd1ef215341ca400f8542075c033806100da065c0c68391001e169447688eb005d003e473800f005d0e4646a88d7005d0226482801721a6094464b832b192a004c082910509d60e440238c7d0b2e018c04480ed117e2b3c56e8abf15a613340418d5a917f169c5958aff158a2c442668083117d03b658a8b31160203b456d84cd117f087c6bb46f1917e1bc459448bf917e2b5c2cc8ad8917f16842d38b268723005c8698905020a00941288c9704fa010c06e82a112960e4445f8063054219ac78e819b020a08f4766913307a60f542428442917f23ac47488be87270f2c84c43918cd608f47bc854d1e520dac1c983910bde3b341ec844292970a843358f1d0336004c00b90d304a204141bf818112963ca42fd835e94c32b7c27f8abe87ff19841ff49898c961944598496785322ef2482c10b1ef50dee023859683032b441bd40ed958e020c5804047808e16a47ae4047965216ac56b4017992e0cac00980dd020a011c1e383d7025a29d41af8f9d002d011e64b832b192a010c00980dd020a011c1e083c5025a04c448280c7003a029c1af86610cd64254048890902b214fc7f583f5131207b459f806d093a03b476a858303da35d46c8855f12ce2fc45308c00808f004c0c08046959314947164967966e2cf41b9896683030d7c0c0853f002d060653a81050302005a530c4ff098b399471880971ab90c2e2c98b1c830312ec273404784a2325c195827d192a004c06e8105054208f41858129025a425412d8f7b002a007405383cd098a011c33580910302441421a8d7500e6064c2f08d910abe2bc22cbcb251611060664a80dd192e0cac09683cd0252007404882a10616096c33586610c521914082909509763dec80c810f04a20c440218013090a2e542f0819306be1c2c3a085fb075e2b042cb8a61030245242668c7c83032cc45648add16360a640c04c7d96462c7c2d38ad4972b037464b832b00260a84185825b0cd601b40f68b9484a3004c882825098f731ec26784d118f931ee63d84d5190d094608582509bfb38bc73180971ab5094609982511b512e2e5c584d5171d35961e083c50a39325e150801306b1325600982a106520d62107c20f1f320842649c32b02e5009615080c30049324609d8ddc972b0c2c0948b3f21292e4e0be81a097230f0c1e984e897070f1c71f41018a0a04025bfc8571f1d2cb60e881e3170529665968a591c852cb635b86b51d8d0e561ca84428027004c586c73f0e9910be195842e95a32b442cf85ab15b12b4656885a11615004e009866b05420ffa221c4430d52190a579c36910b3175c2bb40438cf60cb474e401384662bcc0218011002621ea093c7130e32325a009c23315e6010c00989ab075e06ec09345d98532071c42c86828af70ca433e81bd1d3910be161816e87ff042c12d437b961a2b6c2d18b2c86af17641bd842f07fd004e009804383a22bca009c555020a24240094017818e0562009c01317220edc57981e3073e003408c888880272bcc009801700863b3a009cb91092e2bcc2aa81a102fa2cfc5c8801301ba0d5c5c38f8d04fa0cb4194857b018e21960ac912f02a115ee2aa801101122cfc89981a1020a08f4094857b10ca443c5bf457b873e15ec24285ff0a36046459c8e4e96ff21945bf8dfd14fa13a41fe85f907ea183a432c1f910c90d5e082823d06ae19f431289050e7213ac56188649723155457982331707004443d4b5582fa26aa592cad10b4e2c3258ecb191705009612d862b0151004e2aa8af30026009411981a096332c642cd85a90b4a2e5258ccb190b3e168c5c94b19972216ac6484af382164252565c4f517fa2d5c2d58bd290cb2bd42cc8af28f5f2d542d38bf48de32cb42ce8ada8d733254649870f19090b0e7eb812881bb0a8419380dd1dbe3d520e4c4d509a2291a06ec327054208f415f862f155a0372091c6b91d15037658c87af05420c9c15f8f7106b22b2c4328f370246189c12d80cb058608f431781c91f1a1bc40e082330c06422406e4b1985420c9c116835895973b7c482486585420c9c15f8f370c4e219412d4ac399d2051466c486590ca0f341e983c51ac92b065608ac3163214145924ac389fe13f458e4ac195862b0427d8aca9dbf189c15f4d759aea02646c34d759d4202546ba4ed995de2bdc2668aea9dab12141cc84729d9f0a8412d866b13551bc60be86f09d9b3e8478e41b1836a06c2761c4ab0a4a))) (q (q (ReplayFast.packedGroup 6 0xa40788ce91d3a110c1c240f1807e03c21bdc7410c310d2e85c820280d30c7c03441059c9a050c6d540cb819610f41a581050052005c00782f305be0a840858909070600540338475069a00341bd43838542005c007838308eb0f6c15c844386560ca488f43db8886024c69d8d551abe0f6c6a744439b4e38cc7148e1507b7050c851438385e208f41a683db04ba189442b8a0a819704140148017001e08f422180cb04a60e0c23a8e4d070a014485a904112b90e161c28e2e88eb0d346748b7e8887041421e834b0052005c00782f105e60b7c150823d1212110c12e862508ea0d3442b800d14ca0dee161837a88eb110c7058e4d1cde38bc2b2809301322bc46ad8e63105211d42a181bb12f9110e1ed88d519d238bc874809306560ca488f8d5a887b003c17982f105ea05f41a5810505be10f45e98bff17c22ee45fe8bf115e21c64328842b004a14c4410886a887b003c17982f105ea05f41a5810505be0b1c150823d087a2f445748bb5179a2f645eb86930caa1c6435f886910c63c0c3dc8967011216645a78b3517aa0cac770443d801e0bcc17882f502fa0d2c08280290b4a2f8c1b990811c990f6e0e888d4873b1a4c044904d00490d2e3308679020a003c17882a1047a1d341a7810b04ba43a446a41058936003c17a82f3092e0414178817c820b04141cf8029002e24241db800d02320e6a082c00f05e20bcc1ce84970052005c17a806d12120edc1a581051c9a42d46fe434b87b60d2c726855f0b710f6e10f859d0b4e2e8c2bd8c02873b125c0148e2f001e0bcc17882f502f90e6e3aa8d88820b31ec082417d9db20e6c0be8bf6873713542688bde86970e6c1a584d1099a2b4a1cdcb8d171e133c56e43958fee0e541ce871907350e765ad821f17450e6e5ae821f17490e560498d96870b024c6ad434b97162b520bec4cf17c903b61ed908e81870f641e9802e814b0cac0be816e80c3014419480908053003c17880a505e6005c16f82a100c200a4061853f0a7a14cc07681bb025a02a4315825d135618620ddc32b069605f6006836081db12ec25b80a880c30294240800f05ea0bcc052848d039603b40be83c300c105f600782f5014a123417980ed039613bc1e980618cf218c431282810cfa0a84085849704ba0e6c030830a81db003c05280ed065a0a843988361072a08f442b82f10542042c24b817c81db003c052848d070a005c076866104aa06ea1cac00f04aa005c052848d070a19840ddc4970a7e14f4178823d0c320d3442b8aca81db003c17a82f3014a12345c182f105be0a8411e81bb01da042c12e41cb8792072a076c63706de18f401f8d2701da01840e5c3d909dd06ee53e8442814b003c17982f509d61724178803f014a03c60e58b92814b003c17982f509d6172406682f1089e124405283d907a612ec054806111a9029600782f305ea13ac0668491089e114c23d80430b92005c17882df047a13b41e083c907860fd428b80f1025e04b4014832b02ee26ac05290b519b903c600782f101522354076c3c30792018601f80611ef901a682a86fa802f08f4150800f05ea0bcc178801700863d5c79280690e82123426480f101da0cac7df810b092e0ae4312823502fb235412e40f18c160a8400782f505e201a415c832b1e4a0ca404782f305be3d5c09684990a46005c49385fd07ee10cc2f085b30b7e0e7484680f104a614f48b4817d0126356c6aa8d451aae34ec1d18dbc82fb37647178e291aa238c46d383ef06ca10443be40f18542075c185406982160a84007801705ea0bc4021817d06563c94194834d0f5e16f450985f901e201b403483af0376164c0d0862904b903c600782f505e22c3416f82f3002e3d5c096839507fe1f3c01f88d500c2063401780f1015210f424e48d5807e22fe00880728f9f0a840eb837a8f5f003c17a82f11e4a0a8400b859702fa0d341a786168b2f0fdc236417d80860bd41788f571e4a3a744ba817d02ee003402883611e4617ec108417d8cfe2ce467540ed99e2151200bc00f05e2005c5aa823d0542003c17a82f11e4a005c2cb82df05e62c3407682790b9213240be801501960b0c034837b90520dea2cbc281210505f6076827905020a8411e8aad00e6042c13c82a1050208f45568017001a003c17882f30b92132417a8b0d045a17fc1aa80ed1eae3c9416f825d092e0ebc24286270c52163c38181c10de2145c0148177025220a200bc0ed001e0bc400b85c902fa00fc0d04017854209e400b85fb06c10e561e483db0bc1005e1508279002e181c1b04017801e0bc417984c904f20a84140823d155a0bd458682b901da3c9416f8617072a3e3c5328b1d0af63c8c21782c31052005a1cac00f05ea0bc417984c904f20a84140823d155a2c3415c80ed05be01a45c9810b075e097431586290b1e0e5401480a90382084c0f98f25011605a43e785970de231ec0a187af1b6614946d745979ce2382c70e81cd1cb10e561ff8f25072a0b0c41486f087ff0f0c1ea85e0872b01ec80b8f2284a3026404a8d50836b016c04540ed80ce03b40e585c881db003c17a82f1046a3c9413c81b3036a3c8c17982a1099203b41b086071bf903b600782f305420bd413c8235057206dc0368b0d0706094407642b98e820d82076c0ed020909460da81b7001e0bd41788f2500da0e640d98f23161a) (ReplayFast.packedGroup 6 0xfc03c83f3076610d4669863b007e0ecc1f9837f1766249c1398269091a01dc0ca836101e308fc11e83071762024c653407980f20eb402b839700e2248c240843480f316dc0788d131a2a00d42af83a300f103c609480f1012632aa078c3a301e104a60498cac81e316dc078405599c2181430080a9014e333c2db82690c5a200c31f8275210e04242fa857700aa075c67e8b1901e1015684381f30212378c02a8cda81e300d455440bd9942024c67d40a984d218b4670860110061814053863f030615e449383f103d6060c824826904ea075c0548b57038a340a054c5b70152172c0f9882b1e3e3f52054c26904ea060c0eb85cb17fa2d5c5cf882f043e3cbc68985ab21d9029e2fe8ce0813b284450c80878b322852034c3b7205101562af80551516018e2cf8a8e80ab001466740438a2a0ce407a87050c7211ca014c32101c21602012c56f0979005e625871b1909003e0128029002e003c17882f305be0bd4021831b04a6018c034805507920f643f8888e80d3065c129870b0cd60b1c01583c307a61fc41ce812f10520e5446d88ed11e2233c460898912ce13341a5405580c6003c18d80170336065c0218355004a00a402a8069092201ca034c67f093a0edc1c14055801e0bd41798017004a010c1aa831b04a6018c0c8819b005e02742aa80f7048a03c41cf8491076a0edc2758055017a35d202ac00f05e60bd401282a10636094c00b81910336018c01780f1075e1214021834f1d3a0b1c16f82f106aa065c335823d011a42240e58055010e01a40ea80a908821cbc28b40698922121464980a7024a13ac1db83b500d204143c58f6706ae0f72034c70b117601a202ac00f058e0bd416f82f305e2005c0128043069e0c6c129806301e23a740468491090a066c0cb870b047a3f740da83cd025a02a402a86390e1201a2078c0170636018c0cd819700e503b67188ac91c5d018e150800f0636094c00b819b032e010c1a7802500520bcc16f82f5047a00740318051155a0b0c33e80550301010e02182a1001e0c6c129857b004a005c17882f305be0bd40be80f104fa0cac196834d01da0074094882909d611ec28d8b3902be05860498d5c82bf37cc09a8dc881db066c2aa80f7048a01cc1cf8491076a0edc275815f020a03b404e80bc81e30a840be800f05e60c6c0218253002e066c2bd80250aaa0b7c17a80f7048a08f41b080550586007404e8a6522d60e7c24883b509d6041405ec3eb063a00e41bb87d70eda02f42238e63012a356a02ac82909d612440b08a0a80870a84007831b002e066c2bd802505e20bcc16f823d01e211ec248817d00e6299421780550086146c56083db069a33ac50543db86c20ca47188acd043e2b821cec36d06d20f0c276845e872b238c4708fa081db066c0c8866b047a3e8407680c3035103c615080a5054205f4007831b030615ec012802901e105f6006844306c103c617882f305ea2bbc57a80f109d60f6c0be8acd15ee0e541ce43db96062bf438c84cd1ce50e760d587190bb10c763ea8d3a8637005c150810b1edd072e11e8e9d155a07020ddc0a51176184430c84190bf106a635486f8804b005c264802482c3330409a8cb882bf072c52040f19312191c58b4025801e0bcc1788025005203c424b8ae881e32bd42d58acc814b0ca41168360804b003c17882f5004a2d7400782f505e200a4602849701e10096014800f05e210f401280a509022fb2052c029001e0bc4150874105be2eec349815f180e19cc11d84d5002e0b1c0b081a9014a2a320d4c4370ca219ac3de87c10f8a1fa443684490a8e1b0c1b885c50aed05862308c07063e2cec5a08111011203943df878502c1057e1638481037622ec5f68b41045a0394088831d0112057c5d14025801e0bc416f8025169616ac24b8bb4804b10f432884d50e82003c17882df058e0a84349802503522d7c386839d201e218c3dc881507b506a61638481037622ec5a98b33045a0394088831d01122d240afc7bf01061e140af40258d2608ec338865109aa003c17882c705320c6c18e80890f7a1f0443680250e1a16ac23a8043090206a43d880e5092e2f3a23ac00f05e2125c5ed431b8d26194426a8741091a003c17882f5058e0a842d985b908ea0c6a2dcc7c110da009438684970b562f6a2d9c741001e0bc415081bb0b56125c59a431b858e2d0c1958361045a2e9c18d887d014b043c05244758d261c342d9900e887b1234014800f05e20b7c17a82c716a22f8c5db82990d2618c45f3870d0b7211d421e87bc8c63123400782df05e22edc11d802917c619c43a082c70542010c24081bb03522f7459b831d0112039485d45b9891a003c16f82f1176e00a45f1864705ea00942d9c869087b3c0c21e439d96960e7459941bb8a2606ea2bdc0170993042c0264475827a2a3221ec299092e1a0c32586470b56317a1edca8d152a043c2798c9281e316ac5ec4029821600a2065c32d0e0900a600b849b001e0a840148f6e80d32bac5778af715da2b9457c868f1dce13ec03440298336013433c823d14160d3c3a640178196172400782f1002e00fc0e88491117d005e00782f10196172407880cd0cda00a400b8e9d0c66117c493838399aa0264671401781960e0c0668017088610f412883db124e38b221ec25101260f6c4938d588707003c17880cb0b92)) (q (ReplayFast.packedGroup 6 0x7d4002439586ae3784660806b067a0d546ec405f80be16341cc43798f363c221abc33d013237621aac0931a890d3e02b8cec867b00346a2833d012a37821a6c057075e21ea19ec3b7069a3774480860b1bce0d346ee86051bd20104538833d1baa36743a3845310510d363058de7069a0d2c6ef434d875a18146f4800d1a8a104c02b860b1bce0fc42da833d1baa15842e5882b0fd618346f584152116160c2f386f5083a379219ec33d0c0a37a21a5c3a304110cf619e8a2b1bbd0cf62c4840b0c16379c2da83f10002375c6ee800d1a8a08042f487e310720e7c46c89d114b90cd61f58cc88637404c045430ba16a0942161c035027a12b481540138e1e004a10ac4d105b602d404d41018c96040410a8682857b02c438d8ffd04ca352a151c2a9100509d686f8e3c8483192c21b8836845f0cd47764225866a4392102c65305ae092a0eec437016611320ecc82d128e281a0eac42b1049073618c871701f61bec40a8770839714141928101218206d6404887683371984858412d823e0af2093c66105460972073c0e7001d03f6117909e81e3038450340bd81c610dc0598467015324dc07e40a785de280a04dc651049a1eac3a987ff10da112c31086be80f316ec20587ee80cb0fac8a3405587d63a2200bc065001a01e403280550c7e18ec316827304d23384305860d0c6a1c0c401908d002e0de42bc89270136029c8248bfb18022ff42f28715173e08b45e1409b9a5a33dc728401799c201540328635211a09a4316860d100609cc31d87030c1601e41138233002e32c469c8d2d0b12026c1008d0c8137307461e87151871005e032823119c2015431a908d04d218b430688030c1601e431f80a9013615e44939049002e1aac1dc882b0fba2c6409690910402341a00bc06519c2026c305862d0c7e15e4493904900f2183402a8635211a029c118823304d2200c139863b0e0609d400b914b0615005e6298127002d029e69780011a51026e05480790b6a0194118823319c2015431a908d04d218b430688030c1615c410d863b030600fc0f080a7040a1ba42aa83b300e60fc402485cb10561f7407880bd0d6a026c6238c570b3e315205ec63b0c8215b41008d04813702f419e81ab0136071c3c7876681e332d41008d1081371ad404d82011a0e16244d985ab193102a603c85b500ca08c4119822719c2015431a908d0c761834305862d047a066c01f81e1014e0814374855507e60ecc1bf83f10b9620ac78f87eb173a34bc6838d210d6a077407880a8833718fc3168579124e4124134862d10062dac61985a1186105f610081cc81e30b24609407980aa33d2032c05500f209cc032827501e1057e5be89cd0e221c6c38e8c8c82531c345104127824e1ae2078c211210d019602a815f00aa03c40cd8ca500ca09d4139821700f2347c68e85b50c6a423468a812902fa1f8c5ce8b6d0b5220e44f588d91a320fb42e5419b81e2329402a8d1f0826019403c863502be340c0cd8cfb007e029c2ed916c8337347c849908d025103c6049807901e24234032827504e6015410b8cad0dd60154659858916da2e840e28ca1014e15542ed8cb1173a20e446c819187e23f0a078c0550c6902a631d862d047e08f46058c1505a20b3c60f915d15f5019603c80550c6a09a413a908d03ae00fc139821701e201940af8191015204a668f85891a2903c6078827500aa09cc10b812902bf1bac68f8795194904a6134827503ae015431a80790c5a04a4308815f03362e6c6138c25032a072a0cdc19b036a167c5d18195186506d65d081951861066e2cd85a51871057e1638183047e08f439f87330e521cf418381950336057c2cd8c11183a30f461d8c2f0512195c0ec415f983630d46168c3702be303a0cdcc0d183230ac6148c2102bf0a243c141298c0e24fc0cd40f180f2015431a826904ea42340eb8273042e18b40788607104624fc094815f0dd6066e0cd81b51736309c2ed81cb8b32308a0dac59b0b3e2e8c2ed8c32833730945d08c390bb61694618415f84ea09cc10b8d1f194a344c68a8d0307461e9a094c26904e601e4078860706b618b449f863b00aa1c0c13a81d70c6a423401f8217086601940948d1f1c6e329468a8d030f4a1624100815e825309cc13a82170dd60644054c0a90b1204a20c8c9a302bf269448e40f180f20edc02a861100f218d41348275211a075c139821702be06540788d1f194a3454681858904022e82078c19500aa18d43758b9b1742167c5d1873f0e6603c20afc26904ea057c0eb417d9a3e344c68e80011a29057e01f90a8825b32ac0008cac8153024c6594079995e01e402a827504d21ed40eb40a7807e43ca03cc0a9014e015403c8612814f029c054c5711a2d029e2b880550c26015469880a70152342205ec23f047a269c11f823d059a0b5c5ba40a980aa18d42e2870b04ea09cc11f823d03ee08445b08b6316922db42ee85db16e22dac32782d10d26166c2cc86bd16ce2dbc434873f0936123c4618b65156640245b440a780aa18ec13a827304d21c0c30a85711a62345c69982111a1207dc0548b491a02079c1ad80a71c7902a602a827504e607dc84e821116922dcc78f85dd0f422dc43888224814f0cfc5b240798ae2090411e81c3038a340401f8a1b033901560538cef19c218043028419014e02a46678055017a) (q (ReplayFast.packedGroup 6 0xb5c1648bdb18f2310c1a18c2b219a2174348c6af0c6917265de85a718c231c40cc85c88c73038c0ec40a7823e0cc405346318c6a18e431846418cae092a31fc2ff0d8918e61898345058e0b241668c410d8a31e2096c2eb025918d61108315069118c662183431855188e32e883a89d7114c2754147a18e051c3c087be8c4319dc13388091e55185609a81468bb304d46d545cf8cea06bc01445b98c9a1e7a2d9c29d05e20d6a2d8c67d037a0a122d6c3fb06fd163676385611d1d03ce0798287812638a2079c4f501e60d8c1db8d55210e17d448882ad03d62452079c57b01e63554079857b04260d8c27a81eb173e15b471440f38af60d8c0e180f3050e2b9c6b58d711b3235ec01d84a58f0e4272143cded0af6084c0f58b9f050e024c75a428783f6080474941b7812638ca079c3630c221c2c2a181b7050e15ec0f583b701e63f442528579812638aa079c47503ae03cc13c8176850f157c2bd821303d645320dbc57b06c6070c214857915ce42347e881eb036e2e645f881d70c6e09ac143810d08ea1c2455a8b3d1802038427f88248af7421c0d9886e8af315e42db8f19105e1e241e48d69000235b21e4c03b079115e66b780011ae515b60fa81fb1d2d152e714854781263552282c3a3199903ce13f850501e514960208a70894b0e8c2af8bd2883b10b420e446f893e11bc25245158cfe442a282c03f03ad13561e6906c899306cc112419f83ce067a25ec4b909dd04d609a805c89630fd40344481991a323c38d8c5088eb09bc135817688e302d4126444b8e32133409f442f85560ab4252442d885a2f243868bc6885b1c543888c04883b30245e5871b180d0f868b780d485b710541d6884482530da46aa812905b507a61ac8993115d04a61b48d5506d6355c1d1812903d20dac6ab836f0bfa35842c7858912ee176c545412983d20da46aa855507c2181c1ff812903ce112a0f4c1df1ab207a42aa83e107fe08cc04c8d5087c315540ef83691aaa00b400c8c9f193a0f6c21e85dd06be08d40d0844a83d335640f4836b1aae0dbc12885ff1ac2163c25841e986d235541f5803506ee3cbc3fa87d90e960dac6ab8d59080607a42168251083a18242ff8d631ac21c642d641e986d6355c20183691aaa0fac1b7836d193e327421e86631ac6190c3668ff51ab5077e6a783691aaa0fac24084751ab2077c2dd85fd1ac1077e238842f06d235541f08d4d00760ddc3ec879902f63c3412285cf090207a464f8c9d1dba077c10e82b1059235446a981e507b60c1a240cd4f06d2355421783e11a9a357c78887d907d211c486c447588e210bc1b48d5507c2353401d83df06ee1f6428f8d4f08ea3bfc6af447587c235346a7817b01323544238842f06d2355401d83df06ee1f6c3b081e9193e327403f8f0d0266091416a8d5303ca0f6c187447186d235541f0844b8ac63532220c019004201ca1f0c441089606541f08d510032008404c899b1ab10f860f183e0889711042aa83691aaa07a41f58035085e0ddc79787f508ea112c2388d511ab20f841b58d57080618242eb842d1ac61c7420e44758aaa0da46aa83eb006a0ddc3ed87610056065c4b2895b00fe01b4099888b209602bc69d447183d211041b4836f005a00640ce866b0aee112c3058d508897088c490444183d2110464e8c9f08ba354c23881e31aa2112c19f8d6288e30f541e1836f005a00641b5897303421784451883f12ee16644bd445d87b6079c1ff444b9aa20dac6ab836f0bf6353c6b0858f042607dc2c489a48887079c403444186d2355401a836b1aae357c1f08d510abe0e8c04c8a4d21f228b46ac87d91ac2088c219874b0c0216c453b871f1ac50f861b48d55085e04620f4c1e906d2355416dcd5f06d6355c1d18fb683d3258c1b48d5503d2354421781e503c6354c6a682db0ac628742ef8a1083d30dac6ab836f03d20f841b48d5506d6355c0f38d4d1a9e0fac7e743e18bba0f8221ec6c70da61be21f0c5fb025107a66b0858f0b122852094c3e1087a04a46a98d631aa20cfc1af82d113be0da46aa836b1aae3e4c510870f0e1a283450c83a3092a2802094cd631aa60f8435b8d5b088210f46a8833f06be04a44ef89b903d243440cc81931f4a2844498819b05bb169c50c41299aa6358c21e8d51067e0d7c4dc83e10d6e356c1b48d5507a60f0c1b7836d056200d41f582dd026605042778d3b08ba0ad47ad81288883354c6b1843d1aa20cfc1af8962825304a450c443d9ac6354c1f086b51abe0da46aa836b1aae0dbc21782db0bfe35842c7858912ed0b6e0f18d4f1a9a0fac876817b0ac61f6c786876105b63ef21f0cd5306d235541e9836f07c225fc21782091abe078c6a78d4d006a0fac876817b0ac61f6c2808a931c421d8469d857d1ab63ef40998f82885f0da46aa836b0746355a20ec36b1aae0dbc2ff8d610b1e162454f43e19ac6354c6a8835f067e28721edc6cf0dc21be212dc66704b50f6604f84ad088e3cec3e887d71de61db478990368793158c7f443b9818e42521cec64f0d22152c31143998956454a1cbc3e10a4a12ac7f64395844e3c8a1abc72b0e050d5617b835c867b1444108405d867a37641aa839506ae378420d8397073e342c82f805d12fa3f44238851102e50e5e19e8dd9072a37746eb83eb1e1637541ab8de1198232fc01f8166800b) (ReplayFast.packedGroup 6 0x9640d98911041a0a9418382c51d7e083a3c3ca3514721c3451f470994da175c2ed85830d9a059c3848616890f07dc2434785840626323b3c36906d63a942c48e9e8e131b3c4bf897b12ca1c64219896e8d9b00841e585ff0c161d9c366822b1e461b82366c7090bb617fc39a86cc8f071b144a846cd8bb60dac1b786cc8efb0da41b58eb70b123aea3b6c36906d63a542c48e968ecf1c242eb85db06d60dbc2ff858f0ece059c53682350d851d9e54f8167003200844a4873515361d2e2d58719146229ec3a2c49700dd1cd61b78369005a0064810865d0af91c261b5836f0bfe163c0b3870915161cd411982310bba28544a486c3153e16a438e8a31092a29ea39ac36b06de17fc2c789770e13182c2ff87088e630064010859b0b32167449a894d0e57126c03747218b3228d2384c00d0dc11bbe01680190e9a1bae536819c8c5b09a431688028dc30da41b586e10b123b0404a8d848dc30da476280951b191b0e3618a9e8d9f25ec2cf89768d9b163c363c97b12ee168449046c592621c6c4a646c395361c6c50a46bf954e16844a846b9940228d438d8a388d17271c38b89da82cf0dac730868b0d0e0edc0b383a312c91ade00c802100e10bae1e982ea8d170da472a41678d1638dc00b86870032024c67c81671ac51a2e343836904620e5472a8cb70032008451b46878c6239aa324c66703450e5601083cb072918c604a8d63001a026471b461b93720b444ef45df92c61726164895a8adb025c094455991162314057895a8aa313cc23943d980360a6c09bc0e31c3d00e609b83e700720f622a6c6630aed146e1f5913e85a7234c4ef82d3143900961fd80248a1309bc3e644d382823ef225fc07d097612fa175c02b02560bac0984405880a4552264c1351129127e1f3903518d9121e752856d1b1911e633c849c87c303641f090ae889b15f40f18576873b102c4384355855613221a9c6970cb61c84374434389f620547a090c104ca4142198c32b06b10b9e152823511750a86386868f201d097e17a8739053a08b4886423f8d3a1bba002ce1b1cce392c0028d58845319742bb4203935a1c6c4d441d98c8e3ff434182651c3d06c626084250aa10186195806082c7234412f413f886e1e743fd844c81fb191c38c868281a30ca406840f18e6a0a8a066c73f127d031e025883a8137038c503404b8cc2310432f8c610cb631e43428687018e012c62480f1058e0b44621832706b9012e3308c41018e2af4146865f18c202cc34282390cba31c432d8c7900960b5c80487a30f561d4c7a087ff03b211fc63584cd0e3a026a063c6850cc2310432f8c610cb631e424c848718d6318c09f8b4502ea202c35780cd18920a2418b82d7018e0d12066c65f18c21984620813f168a196c63c8685093231ac266848718c619140d88eab016a2c3c0ba88090cee08e40668c2b0642058c1338bdb035603f45c4416385162e2407e8bda827f1a1434386611882197c6308645027e058c624832b170e0d841638203051608d45c4420388e22f6c1aa8b0e82c7197c630813f090e318c21b86770cb631e4342849918d613343308c4104721974638864505120b5c063820508e2391c5ed8b0f05d6310c34985590e8904fe2438c63086e196c63c849918d613343308c410c8a1eac3a987ff10da058c2248b0f04061a143308c410cb631e419583311892310c063813e84071a1c342865d18e21984620865b18f2080c62482d7018e157c30d420386aa2f6a078c661188231e432882a9157a02cc146824d0f563d840788b45065622ac5ed41d9957a19442228a3d18c6127c33b843701c621242338abb0a460e7420484ab0a12134c40b40f18cc203c4620404b8e9a31040d8815b03b2318432f848b08f231ac631851b09fa080c63c82d70e3a012a101c203203639040578b0f06062f6a101c2c705aa0b245878c4309ca0d4a0ecc74d18820a3432c81d9140e1dcc44f88b720120b2463c8bdb1886196c4d7890d1712177c0c28c70836303840728abd090e318a066c32905520a8c314865d019a2e24068c22906c10336638859d203e31d2063c2af093211a4635871d18f103161f1868a809b31dc624823f188203141508bdb009a0b1c4ea8c7101a231e416c8b0f018e43bc06640d185420b1c4ea8c710c7e03362d38b88809b2f6c11f8c41018a0a8463b804d0c7e0bfc5c489d50b4e31c2026cbdb18ee08fc620804d10a61fb46248c6b0e3e31e43a186471c8e0b9c17e8c43161e134410140c5818a2e246358c49157a31dc11f8c41009a2174357885b1ec21c7c14a82230692099407f40c5847e3104062819317b5031611f8c41053e31ac6248abd18ee013442e86af10b63d8438f82950d6e0b1c7aa866d094d01366248c6b0e3e0a5451f8a3b177a31840668abd0d06191c3248c7918e20d0c5c4804d053e065c05580c501a2435c0d882c703ae086c07c8f8104bd0d0e14a86830c9231c43238c790b4231d42a68ca303322f6a066cc49052a31ac38f80cd171217245ed40cd98920a5438f8bbd18c203340268c710c921a0a11fcc7718d6312438f90cd18ee312463586b9157a0d0c38f829510ba1abc639825f068a2d141888315062603a46158c43047e088c5c48bdb0c6206cc155874319f20a1235cc3430e3e0a54866885b10ba3d8435786b79dd203fa1a1c71f052a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38a23d2c369003200841e5809319ba04a479185111f6243a44fb474f8a2622122ecc3690bb1188e1b485d90b27006401580d3091a036a2a4c2a908d20d6c31182f706d20a8c32f83c307a613bc01582e1025e00643a680db099223c432e854900960dbc016836b0466164c30881a311461c82311c74d054619740168019034a0aa4234897f12e6164e151865f055211a4025816707a60f0c1b4801900423944359858d09ce126424a807086b7012c0b38369005a006472887a506b608cc49085930e9a0aa4311846920421e4c4bf86b51d0d164e1ad823300961e944bd86c70b26260c1c9c36f06d60e4a2c9c04b0f4a0d6c11983691242059c1b7870d12fe169c2a6897286b7012c3d2801900420d6c4fb910c86b70dbc1b5874f0b26012c30887a507aa006401083cb0bf20cb44fb835a8f4b0dbc1b588a30f4a08d430847dd92a228e42d48a928fb30dbc1b4802d00320d8c2bb825503391f5e3eb87d9150e1c3454147d98e261c6455747d7954e2aac3878a7e8beb0dbc1b585f519051f3e0888df68f9b1f14557871715051f1638e8711150d0cce1998f528f831c7438f8aa688bb1174553871f15051ed64a08717200625523d7c2c90f4302cc6e5479d95561c44553477d86723682366c16708ba1c6c3888bab15550cfe71c833f1c51159e38c8a0c88bb1c6c38e8a7e84bf22c438d8896827f1aa42b5845c81a30cdc7bf404b8d9a0dbc1b580d1009604fc2ee897b0ace097c2d385a50edb28c4451893484bf04fc2ee80d10d9a0dbc1b585670b4e097c4bb83938be6163a12fc5d70bba005c0b3874b0e2a1c4c384876d129229ec12f84330726185a12fc2a5005a006412f81a512211db61b7836b0cfa164c1ed874f84da3cb23a5c36f06d62a8c45189548e130dbc1b58a15114624c22b3c5d7002e059c1b7836b151619f42c785930be60f6c1368279152e0d6c38a8a10827f0dac1b786cd01a2012c09f85670b1e17cc2c981670e962a9c55587110e1228623a5c36b06de1b34068804b027e159c2c7859304f209b42f9867d0386005c0b380190b561e1c384874b092e3b423a5c9c509022abc38e8a208e1309e443f45678386059c00c802115361d2c54f413f809603443668167027e2a6c3618a9f12921c3415288bb154504fe1b7836b027e163a1abc36f06d62a2c4518944827f0dbc1b588a30be625344a8870d12a9012e366816706de0dac09f858f1146164c80f85f30e9e09b413c84691006012c1b083568a93006401580db06d213244734357943a24c45088a210b521c3c50084951419012e3a68019005a068c0b3836906ae012c54989ad043a3a140c289d68097059c38e8711150e2a5c24a85a900950d5e4a8871112a904fe068813f0bba25da09fc74d01a2273c0b38a9f0ca60d5c551870f14f61264245847f115a293c09f8a6686af034454f86cd06d200841e58549142a0a8c196862706ae2fbc79185fd1ae915263a689cf0ca6059c144871d05ae29ec24c848b115a293c45b87ab1ec2026c23f8a6684b319ec34b86f8849f28642cc8a1081a30344127870907fe26bc243424f84b21c2406885830d9a059c2ee81e7049e1a042cc876d00c62a4c219871b0c2e1e94508424f8e1209640c981e70bba1b343be87a1049e2a9c4e982d719ce389a127c7a10efa1c2412c819303ce1774068816706d20dac1278a9313961c7416b8a771d6e38f424a83a51459093e384893f0c8a1e84366877d0c2e09640c985dd030603442e2836900420f2c2cd85490ace209c3a9879d049d1e9e3ca89bb040b0a24102424f927e197c3228167049e1e543888a3e849f059c24a849b0d160a24102824f14ae02cc45a47a18b061c2412c81e70d9a1df430b87a50326060c0688a191422166c2a487a08f4b262c4a983928f431b342e283d5079624fc322865f0ace209c3a987a111ba262c2fc47a193722804502882d0936225a3bec25903ce034436681670bfa1d9c3be833f076e0d7c3d247959526166c51c42598e12034436687950f4217f412c476d8b3229dc38c8a92890f25ec2cc897284b31d9c1b4876d0af6096424389a10b3226a23d0c6cd0e1203443ca816706d200841e586170f4216643d38a191aea3c8c2fb8aab0e222a9c2ee897a8f4f1b341b487a68f431b3430b816706d22a3c3d08a110f4f0a940eb808d1ae91e8638d8a930bba25ca390c3d507960b9c15280a50bf1018e390806314591c862cd87208f2b1b3438487950bfa1e823d2ca110b3628023d0c36906d639242c48e528f2b0ab448887948f3f288c2cd8a4a8f1f272c52588a914c604fe146813e8e13034438485dd0f1e16742d085a315262a3c516874d091e272c525828b0ca6120c24d8a63027e22a23c7c02d003225142cd8599126a2534247874d034624a449c895107a60f0c1b480190056125424d84e712820f8444384cd01663732384c0d112e6167449040d18b06176c06887350d8d08360598dba827f02cc09f40d1841a1c242fe8a6d0bae176c366836900420f2c3c785f712f6074c4bf81670e1a1c6c0688a208d9f1b3c4b2420d8d9a1c242fe8a6d0bae176c2c1816707aa0f2c106879f0bf2262c20e479f86d200841e5879d8bee1e3a106c36906de15f43358ef90d9a1c242fe85d70bb6160c10685f70d9a1e561b4802107961e3e7918d74841b0f5401083cb0bf2) (ReplayFast.packedGroup 6 0x1a40ee82b70096059c062836f06d2138c0f7912d04ab29dc38f8a8e83df0dbc1b686790afe29dc38b87fb152d031603481dd056e059c0628a9313961c6c38e8653151e29dc270847f09321e3a062c04b06d20d8a034c04b06d203141b1835b06de0dac5088069143a07bc49888a3107e02720f7c35b142201a450e8369002e03140ee82b706de0db40f783030b1a1b443c98cfe83df0d6c16e8369018a0d6c0348a1d056e07742718a0d04aa26e40c28e870096196c374869d13be07bc2ef425586b6012c0b38667215e1ba450c869701e71c4c510406986b6258c0348a190a9a0314079406986b6012c1b48e5112c6059c35a80c503ba0adc1e183cb04aa24c411880690c31095612a83691d0e42bc0c289b884ab0da43f78e04818b0adc01680c5003209545cb835b03ba012c1e983c30b1a069418181e108722864358c93f0c32197c4ec458d85fa258a12ac35b018a28444b18255143210e40c9854d8b4e24c221cca1106de00b400c836b0346228c043425584aa03140ee83d3078600b400c843909ce197c15a893f034510e61b4816706b6095450e804b1ca21ad40ee82b7003200ac2708a050e9a12644dc889701b21e8212ac0c503ba0adc1ad84e3141a0d6c508802d0032095450c89af22a109561ad81670e2628841c98086818b0774025836f06d209542a6835b0306012c0b38a1d06d2394435886b5098e0f4c1e1836f0aee3cd4335865d140a139c4dc8a190a461c345c28a210f560e4c3ff85330a7a28542248e411c7a167c21c8437018909560ee82b706b6012c1e983c306de0da412a830303c2065449885771e6a186432e84e7086628642d58a0084ab0adc0ee814d06b6012c1b783690b1a1fdc12a85768fef28740b3802d00320c1c0ce8a6d14321c341998a208b1b0dbc1b48f9483bb0adc0ee835b0b1a287402586ed0f830c0c4b1458d86b6012c0b383690f820d8c50890050b191fbe0c2896305fa26e23e0c7c102ce012c355835b14321c64506870d14420e4c50a85a10b3e1e0c50081d1086618623e0c36900960dbc114816700960da452c874d06b600b400c8a11172e06940e182310e1218642cd83b7140107760ee836902ce012c80347af803200847b540f380960da411880f30c31195e38d897a83bb0adc0ee865700961bb4181835b02ce00841e5897b0e3e1c544b789831dc6400c47e809103be255a32bc1dd0cad1e5654985990d851c96025836f06d200b400c81a11392067232bc97f02ce2a9c38a8aaf0f822a0c01083cb07c208c432b83370bee06cc5d5808b042d195e0b383e1040608c41b482211c510f860b38aa70e2a2abc3e08a8306b6012c1f088b509b6195c10181df12360ce4074851302ed195e11385f70c21136e01083cb01163c8c2fb8baa87c303dc3f4430985fa0ee43f482fd041b08c40f841dd856e0c2426d81dd041a0bf4857420d83ba275c32b893f009615fc5498369003200ac32f8a570e4a22d410683e1016615846e7472586de0dac24d88a31472166c54f465793ae012c2bf8a9312a206142e6c3691c09083645a8369003200ac52b83e1041915fe1b783690afd0776025836f06d208a40c1802d00322a4c3a689d70346195c2e68a830916295c24c88b5105a1eac3ff847f03ba29ba2e6c16706de0dac38b8aaf127e228c11886270cbe2a7c5f789ad0b9a126c3ca45cd94ae275c1b48019005622d406c80b3044237122bfc65d0afd136e4bf8309856e012c376865b0dce1a74181830909b61c944b983010606256c1808303005a006432d84db034a0b1c1b482890cae1ebc4af883f12421e4c7478e8104960fb42db87a30b9a1ee44188a8d1e26410a3d7c3691ca11c9615b804b0dda0c0c32d86e70d2e260a26dc36f06d215da184c65b00961b9c37683030d2e059c38b8982856f0d6c025816711a61ebc3f788ed056e1c7438b88f111ea196c34b86e6856f1fbc47682b70e9a233215bc8e30fde23b43d7835b11a6012c1ea83c306d200641b683cb0056091414487f71102034c18488f10dda196c163845f0dce1c9446d89b70d3a23d432c80b3116e233c6e78dcd1b3e1e8c1f684ad0f72136c15b88110b6e20ca184c2450fde23b43d7835b11a6012c0b3836f06d20db4355871114b223d41848e511eb61acc32f8dcd0166236a3fbc7ef093223b23f7c7af06b6234c025816707a60da400c8021079600ac38d871f0e2a23c447188f50e4a400c7718e510cca199c04888c9025622f406d87ee83bf020c0ef47ef86d20fc40418d471b1234f42568bac8f5f0d6c469816707a60dbc1b4836d00420f2c01587f70f5e23b438f871511c623d433d90031dc61a5c00b8091119204ac45e86d10df2295433388cf119a0b243f747af86b6234c3fb804b02ce0dbc1b686790f5e238c38b88f50ff7005c36883528f5f0d6c46987f70cb619e41b7836900320db401584df0932035446d888119b61b4437c819b0d3a23343d788ce8fef059c1e983c309da23c4277871b091623b23f8ccbb0da11fbe0418d808c9300b400c86630c911fa600c802100dd052e0a4814b06ba42cc1938f388fc7044402e47d984660d7a3d2c8f111da1c6447145498e3225ba1adc04b0a920d6c3d28233046a1f644bd89210b4e25ca3d2c04b0c2214243f480170fc60da43d2836309ea25ca3f4c0170fc61e940f547e386d2)) (q (ReplayFast.packedGroup 6 0xe4c361859915260ee4311420d81e600ac034813307a60414097835b0096059c1b783691432083450e82d31ca20e4c35686b30e321b0c506861512060ce428987050c4e15dc127420d86b62864079801704b2198c50885a70b321c220eec06902660064015857f09c503ce015806902660f4c082812f06b6059c1b481dd143228843868a1d041a087407984c8843b0d6c0ee820d137228640b38a210e1a287409580690266006401584df01b60b3a106c16706b6077450c8a210e1a15fc50e41dd82ce0d6c095802b00d204cc1e98105025e012c1b480210b9a077438a89fd002e083410e8309123e14cc29e86190c1e21840b8421d86de0da41b686d11f2a19f454b8599154508362bf80f3056d07760b385cd06b604ac034810513ea0b2c00b81c7040607740ccc13306d20db40cc86650b26117a101c06902660dbc1b4801906da00ac10184df0da2274c06d8a53016a32f20e3c0690266012c1b4801900561bb410184df13a6036c52980b51b950416034813306b6012c0b38369003200ac082812b0666173434e820d1766036c15b8a5313a602d416a81c7043a372a199c16706b6041409580690266012c00c802b143228843868a1d0d3a08345d989b901b60b3c37682ed12c504ae3168a50820b0d6c0b3836f06da3d6c095810508ba28642b38a1c820b01a4099804b07a60f0c1b480190056083433280db09d20412095c069026604ac199461593be044404487bf0f021852095c3d3005604bc3a7812a8b9b1e7438d8715155d15fe025820d00d20d6c0b3802b02660f4c097857f0b9a0bfc4b145cd86d232441b48e388aff08f4333825906d21c544fe82cb1c7208f4333825905fe260a271c0db08ae03ca270c67b0d2e0f8600b86f881e701a409980190056036c332835b0096059c37385930d2e18b40798a0c859f059c1ad8069002e0da41678a210e26283426f8a05016a36aa167c6970cf604cc1e983c306de0da41b6802b0da21be43328a0509d202d47718dcb02560b3c52a89de856f059c1b7836906da1c5415b866508be137c316867b0d2e005c50b42b7856e0c0e1b4810500d10ade034813307a60f0c1b484e9056e36ac09983d306d200ac12a8ee3025629541818309136a02d44f2430985961f3a181c8ff016a242a15bc36f06da087412a867b002e1b4212aca5b016a276a10ec36f06d20db465e87f0840701a41ad8a190096080c106c6670d3a0ba4374420386d227d41658e3903bb0bfc4bd41998266006401580db0331071e02586ed00d204cc00c802b0dce199c06d819905da25ea0ccc36902660f4c015812f0991031609983d307860da400c802b0c5a29fc33d8697002e1be4332866709d2036c52989d3099e02d46e6406983320834062818300d20d6c025816706de0da40ee85770c4e198c12a89d3154e1e74144820507262dec3d486c304061e440e38783032a25ea0e3c1af043a071a12ac04b06d2059c106835b03ba0dbc2bb866300d2031438d871512fe2abc0ca83930f06168436141dd83320834062806903ba0adc1ad816706de00b400c836b0346228c181871b0f2a1c7c1b7836b1146138c31d825486070664062802d003206940d182b700960c24181823103d90c261b7836b018a00640cc802d0346228c1068a9b034a01a4025816708ba08c430c843300c50666106806903ba0adc1ad804b02ce0b74184878303321c6c3ce83930d860ee42ce8a8e87730dbc1b489c88333059c106835b00960adc0ee806905ba0c243c180c5154e1c940cc833f8b4e2a4a184c04b02ce083415b81dd00d20b7406281930cae25fa106c0c5009600b400c820d05fb4544114c36f06d208a2106c2fd018a01a40b383690e9a0834118833e85fb0bf415b80c500960dbc1b4802d003208a45cb42fd818a1d3410681e10afe077402583d307861ac2106c02d00321bac0d240c583ba0adc062820d215e053c093420d818a01a40ee82b70096059c106871b05ba0c244bf42dd82ce138c18082fc841b031415b82dd04190bf63338a9d0c590b7617e897a841b059c03480c5056e0ee43f48369067e08c44bd40c586b6012c0b380c505ba17341068aa713a625ec1b4896d0d8a0614702420d85ba03142aa85cd056e07740b3806908ba1384337835b00960dbc1b6871b0e2a275c5578f5b13f20b24106830712da0f82106c3691d0e06144a8820d12fd17360b3806905ba0adc0ee84e30c5a19ec062804b06de0db400b86d10d6a1c7c4e985cd030a1124106897a8d6b29fc35a85a712811ad61b7836b114618ee2cc8a7a8c5b18b4543871514fd18b638f8717155511264a0871f12990b7603481dd056e012c0b382dd09c6196c224857f06a624fc2c6c9410e2e25522bfc67903ba0dbc1b6855b8c5a1b42224c2dd0cb60adc0ee84e3018a1554034804b02ce0da4224863b19fa1ba418187928893196c33c836f06d20db436886f906a61a7434581851d0e0b244f684398e2e27f216ec0c50aaa10e422487dd05ba0772224c1dd07a60f0c247849509cd10e6062806903ba059c1e983c3087211243e284e70b3a16a41c9848f146111260e187ae88730314327806902ce1c740ee84c7056e012c1b48e510d5a0b7449489410472138423f8939127a19dc21b84490ff2200442387530ab6081216ec3d3078624fc32f84e7092a07be24c86b6818b) (ReplayFast.packedGroup 6 0x59c37980a90fae02f43868a190376059c386817900520d7c170897a8053059c38689d30d1e19cc1e9836f00420f2c015836b13ea0c7c0bc835f03ba0bdc476812f0052253415288a30e4202941b08a9b13520cac2f28917012204446f88df503ea3522014c50905a20a2c04489a9035600a41b0832b0fc6245a014c23904d60a9c45880af21c21e8c01482030b01022614582d104720ca42fa80a515360a9c0d688b1015e43843d187b90b020224101c0e3122e29ac287817283bb059c386897a837702a40628167017a1c3450c81670e1a06ec178897a83770d7c0bcc23312f504fe14e832705be0d72070c019004203362468070817b02f40628a1d02ce02a437987d7027e0334070413f817a2a7c05486be81c3031450e86f3002e0f541e9836d054a08d40eb81bb06c20d7c13e8327027d03361368279019a08d41b040cd84f209b40168021038208b415c40bd81522a9c0b386f30fae0dbc00c802106d6228c4a885ab0e8a28e2054c0bd019a126c24a848f116a120c541874d14ae29bc4eb84fb01c602cc14680a9109103360cc80bd01c228e205ec199002e05e437981670e1e033453b848b047612640cc89cb092a122c52588a9051a28b423f8a63056e0d5c1c480bc819b1a3c0b3870f0ce6012c32780cd0936125424788a509061d345238a5f03ba271a066c1670e1e05e400c8021040607bc52384930cbe01d60668074856f006401081c300e9080e34781670e1e19cc0258373040628a211dc67907aa0f4c00c802b0932198437c86a9064e0b7c63780d50335080e02583730c9e12643a6847f113226ec51281dd886e08e42b1855720a620b20bcc6f3018a012c0b381dd09162814079c199092a28441b98a00818b012c0b3833b018a1bcc38881dd0b9a125424581991472295c1b98a92818b0cec07980c502f2080c2204213835a06ac36185f50f09080e55381670d720dbc1b588a3034f167c3614179818a03cc55382950ce2059c22e833b155e0e4c24b847d09121b0c45a8a6f14ae038c21b80ff0ee23d04233884909e6162c44289f904760c4c2c040f3833203145578393153e19d43a689d704720a240708a39091e295c079893f0906126c3138a6f116a2fbc07189ad140e0c540d7893281e72a4c2ce895081c32a4c025839f06e6295c32f893f0fb903160b3871d01e6031407087cd16f6189c49f820281c30314079804b0916066424a85f5041a11fc19b85f716f62eac38386270d1a1a8c2798499127e03840bb8317034e24e4527889d148605e44f241a786e6251454588a914c627c40bcc291035a038c1c4823b0c41038649a8a23145a226451289e114620a440d6865101c619dc21b823b0626069a062c0f3009603840bc848b018a084c24a825f83320832109c04b175612540cc8213126a28b42f9859d1461084e2f9821306e608764a285a31515084e3cf8a4e818b012c5368495041a0314313893e841b28fc54b837314b505e60b3871d00960dbc1b587cd133a010c18a8a5f0cee05e4536874d127e228c53b89c70cbe29ec11c8289148e06bc1b98a2909362294071906e82f3059c10187cc81c303cc0b3871d02f21f344ce890f01c2080e10181c794ee06660cc81c6840725041c9859d14f5038618a81670e3a012c1b7836b14da1d3449f88a314ee271c32f8a7b04720a245238675035e0dcc514849b114a40240708efc838f29b439a417981e612540bc41998bb608a20bcc0210032051c03980210796024419d804b14da122c0bb81df13420dcc4ca417792260dcc485414780420f2c048833b1322077c483410586de0dac3b640f381e6059c38d8167028e04144bd822700420f2c0b8c08b0425041648b833b00420f2c0824147922e173419d8021079617dc082c7850122077a079c1670b9a117419d871b06d60ce4366874f0a26010c7f785f713ea29ac361883d0f0a305c11d82cd035e03cc458829301c61ec43de90c7021e136c0b840f382ce11742e68513067203a426d8176818b0ce41d4406986d20db4336845e8097059c1b4804b06b601a409980c502f203cc0cc81c7028e07747288105155e1acc6e6848b04a904160b381c704060da4034819901e61c444eb820d020a22d2106c0c502ce05e40e3835b09320772101c069026603140e38199028e03cc1ad804b02ce0da450e89b91ca21acc6e680af016a225c2498a0483bb1f345108a1d0e1e28320e3c1c7018a19e41b7836d0ab6031432d819900d204cc02583d306d200ac374869d025e04d46e5813b1b3d071e062865b033201a4099804b07aa0f0c1b483cb0dda1b9c4db84c8833303cc0628069026600640158d9b01b505e60bc80c50cb613820bcc0c500d204cc1e983c3003200ac0798179092613bc06d830282f301a409980c501e6006401580d30606051e1e983c309da122c2774105815e36aa079c74d018b01a4099835b0096059c1e983690056041409780f3041a07744fa823b06260b2c062845d154e39441c986b30d8619d42ec80ab09b6051c088891706722eac28985d102f217dc12f80df0f0a0a4c0d78221132d03161068069020a07744fa82cb01e600ac09983d3025e059c1b480c5038e3b8c48b8111198a096410186670331077610680f3043a077415b823d059f199c12c421d841a059c38d80f3005601a409983d3020a04bc1ad804b08ba))) (q (q (ReplayFast.packedGroup 6 0x841e58f2303660a140f783cb0042022c79181c300320dac3a58a3f208201c40e983550d8229cc1c48cde850b022415a83cb00423c8c0d981ef00da01d43858a2111720a4c142873d08fa2aac53982978c8e0a5a142ca2107960084791806d11720a4c0e1874b0cea06cc2888075002e0f4c1e1836f06da0dac3a18a870cf20ab4247868509060a142738a5b0c8629cc06f8651099a10dc34680ff19ca39643b88585108d0ad61e580211e46022c03a870b002e070c152873f0e5e1b043a58aab14e6191c2cf8a3f00da22e414ec29b052f038c6e0428b8366436a133c1b3144d0906062836d06d603d4239853921b9084e19e8f22811302240e88212818b031403a8a1c845b01d40148aae84270224118822b07960084791836f06d6228c11686cf07aa0f0c10985e1047725cc1b484f4845b0f5411883c306d20e7c11682130bc225fc03a860d12e62b9c08c80951ca21584746422d846208d41b7836b11460da44bb822d143a2a9c06285990c120d8c549422d873e01d430186090c1a04643704227803200843958072843b0064091c0211eea1fa2048c2d7059a26d2044c08900ea0f4c1e180190042048c304860d001a01cc0378497092243c44a08939099a02420d0c92905ae24c2048c3690121048e10e808900ea0dbc1b4836b0c1218340d083b91e6a3d2c0f08395044e08b4091809181220e6a116c36906d639441c78118844f0f4c1e18f9c834306841b5836f011201d4301858f044e08a654585a1151d089e044820300e906861b5836f011201d4301858f0c12087401680190e7e1ca411481a1044e080c03a870b14222a5c54589a105220c8c31a85e521910876044807506de0da400c802106d6080c30186090b1e0d8c54585a10b462a3c3958a2c8407169c2ce85a906de0064010836b0c06163c518872b153502261b7836b12a2080c549859d153e163c30180888407080c553836f06d2197410e844d0aee1824377421d84062a9c109c65d06de0da42be420392a2080c10e836b0c064224109421d80522abc4a883930427168454f4203867e254201bc0370a0107d601d8eb283df0cdc76541dd8e5a136a0e0c70f068506ee006857a835b196423841ab85b20af203cc36700f106a615382b8834f19b415a41a3806245120b7c0351d5d011e387804682db1cec6f7416b87e6374a078c65b01e104fe1d9852480bf107c02f411d865a444a03ac6ab00e904460b6816a81e700c480640c787c60a5a05ec3ef22b502be0189136814b0fbc5d6400b8276002a044c075018a28740148aaf002e0222048c441073e0462044c32d0cf600b4010822d046a17cc0e08019004243f203ac167011202442a4807512f60246048816700ea02243eb832d07a60f0c00c802b0466427c2d988bb06be1e9427682a705c2034c09788288113029424b8091005202bc05e808913060d7c0ad909f05c20bac47a87e313f902be0488019004202bc07980a508660244014804b1172247c044832b06be0d8408884750a1e29cc071837b005202441b0829d13b60d7c163807515560a6c06385b911e9044685a8169023a1512079c0a508660244014804b003200ac05e891f06560224284836102de05cc85a80c7053a23d406985331051031e014809106c20a944aa826d00ea2aac1ea83c306d6427c2f08f790b422a8a05ec09100320084057c2e700dd029603a80910052059c1b7836b08820b9c4518aab0f0e167c551407580ea12540f78075812200a41e983c3003200ac03a80a5048a02bc54380c70936123c45c84e714b6036405984cd1b6102be00c802105ce01cc00c80210e55029603a8091055202940cc804b00420f2c05788bb04660ffc7918118815f00a43a689da80eb024400c8021073e01d405782e700e502be0cc80170cf20244014804b07aa0f4c10689db0cbe04fc0d44075873e02440cc8029009601d42228373041a0b9c1c9821c80eb0e7c04881990052012c03a8493041a292c1738393127216745274075812200a403a8245073e0664154804b005a00641b586270cbe083419688bb05ce1c0c1198605034624e43c9840080eb0e7c0488019004201d2048c0c5015e02a405e809081cb122c50280f3009502be0628a1902ce00a451080bd1372194c1478719141a039444289df05a2044405786b8822310cc23e85451412131c24b8489112e281405988b715761ffc3d540e5818a059c50c8719141a02f44dc828f0ca608e40148a2109e614342898a09120603940d389df0d260b44088889703561ae40dd8849035906ee0628a19051e201444f88b7035b122450241ab818a286411c828f034e277c072867102ce06ac40587b70426167c38441ab81ca012c1d18f2a834f03940628a190ce2059c0148a2106de0db43518f5b1f9a2dec2f987850d860c840d78267101216644248a110cd22812088c0c5005228840b38a190e3228342868a090a26240c07284f3017a26e41478671047212345028849100a202c12087b70726161c36140bd8e9a03140b38029144202f43358393049e1b0a05ec67b047a1be450c83930d86093c1b48ef9032e16843c140af8726069a054c1991422012c2498a0506e6126c500409193720664508804b112e024450283731402120c50485630c7102460cc8a110cbe123c49f8a010b5224c2044c019004208d40374029818a) (ReplayFast.packedGroup 6 0x22d409b801a80c700145578029008e29bc01187410e7e2a0c553806300eb01b445a406389f600a4385829b015a038c3b887791e822174232861d012d011e011800501121214241847d08ee22d45538a570536011c4eb829f00c61f5c0b3801b0e86216c7b0869b01f2246c05888f105e60cc2031c0050046121445a8483154e0a6c23b8a5700c61c2c397801b0482216c85f891a80c70b9c0624047954e192c14d8a83016603e43b98779113e21741268bbd219e0b1c3eb89531439008e0028a3906de0dac4518a9f002e02241e183cb004610d4031838914de19fc0234023800a28e41b7836b11462a7c00c802100e212642cf8aa6800b01d40028543004505c64ce81df121d04b614783f9219903d61b6836b01ea11ca082c36f06d21914323864f0aee2a3a07fc36906d634d469b8d25000234aa07ecaab09f629fa04bc29b0d0501a6329864713a5008e00283c3079611b2002c36b00d201b4011800500ea0dbc4518089012e1cf423e848900ea1c2c07e80ff1432225c1ec8a0481ff0c6409680ff11623ff41668105112504b603a870b14a6227414a8296820b0c6403a870b039603fc45888831ffa0b64445812d110103fe21b831900ea1c2c14980e3015a1dc43bc88151e82217480584670036162454d40fd80ea1c2c01088a114d628245218293050a07640d581b3059a237c4b589e9025a0cbc107409781fa0dac034806d00460014379807506de228c00b808907aa0f4c1e1836d07961d0c24786850906139c32185170d5203fc04b8a5f148603b426680991cc5025e34780750e1613ec5068a7b114a0c6414980ad0ee2205404b900b133a178c14540ff9cca026471840fd81120e0a034c089070601a2075c31b1e4501a600b80050386022401083cb00d2041407585e30bca264435b835502e103ae00c802100e20014011808906de0dac451806914020c6403a870b201621cc44f86f307aa00841e582ab01d603f479185f91afa025475640fd855621cc44f8911030608144dd819312c903ae0e18105044225944c88911030606540c987a680d30da403183a3074a392a031c36b00c60e9c72b406386d20dac724404780320da41d183a50b123a8476280eb1b0d008e01180190042022403880170796011c3bb808b07060d52023c089000a1bcc1b7836b11460f2c1ea85f90c26008c03a873f0386011c2ed86ce808f018c1ab8a310b4a2a6a011c36b00da01d43a0873f054a00141b788a3002e022401083cb00463c8c045851103661b040238069153603f44564069854a01d439f874100da00841e58023002e3c8c04586c10942011c002870b03de22c453584fb01c601a440a8f4120d2162479540698ee2207407f80f90a5a0a3405584c700d2274a0f7c089054a01d439f874100da00841e580230a22005c791808b0d822444023800503661c2c07e88a109f607bc42890cd0b3222440cb88a883df01d43858815152a41a444985e321b503f603a870b053603f4428885b102a3d8407f82652016178c108404780ea1c2c53f88a514be191c14e402386d20dac03680750e821cfc15280050d1e1c2c1b788a3002e02240118a7b14fe2294323829b0d06214440a8097133a06cc19482170bc617ec80583250b32243c53b86c11e6a1282011c36b00da01d439f80050d1e1c2c1b788a306da008c54d88ad053603f4428885b102a3d8407f80ad01be099453385510df5008e03680750e7e0a94002868f0e16005c04480230432011c04b89171352099c36085e303de29aa10cc06d00ea1cfc45882a5000a1a3c379808910ea1dd407c80ab04ae0864322865304ba274a12bc18304ae274c0c9897a84af21d43ba8873113e20b41468a53015a11dc535421986d601b403a873f116221d43ba80f9015621cc3f682a50e160dbc45183d5079624442fc86130b8a1af435d82c7099a095c52989d308ee0a340568a6a80470a9401180750e160dbc1b4821910ea3c0c8668599112222a40cb866b0af9086634780750e16011c4418097111a099c36085e3114207be27d86f6812f179480a40238d1e01d4385836d06d60a6c07e885110b620547b080ff015a037c13286fb201613cc2f185e508e626640d989ee800b01d438581c306da0dac002873f0e821cbc5558a870e96008c03688b9053603f442d8f61104203fc05680df14e611dc2398a5b09e6133429640238b3e28fa002c1ef00ea0dbc1b588a30112008c5108219000a04a404a8e2c800b0da41b5801703861d2c0d982b5073e04a404b8e570b1239a42fd8004856b00640108a3f00e20f541e9836f06da166c2cf8a971556197433c86431f7e0cbc354421983861d2c1ea83cb136217e41108219147e1d9c1d38e2c843326c403a870b00da22e414982850c6a2aac3e584830eea02b4539402380ea1c2c3948219004601b415a8a19112e191c14d868310b63d84056869b1412090448142b580ea1c2c14289a91162088418a829306921f2c3ba80ad0d3629ac1208916850b01d438582950c8e1a0c42d885d1ec21abc31a888d03b203e416c82d70156255c46490ef130d008e10c80750e5a1ca41b7836b1146022403a870b00460a1454d8a15134a29ec14a86351e8603f2142c2850b3e2862142c59f14fe26a421582211c59008e03a870b1402264451a8221062a0a54323834900461f2a0f7c0170112)) (q (ReplayFast.packedGroup 6 0xdb4015810305ca0be409780d106c209c413480f90da220a446241038052006401081e881fb0a0410840f9803200ac55240cb87a600ac34e86c9025e07e2014c0050e72001400b80290cca09641198983019608d40b38713044e05e2065c23312de006c0028369005a00641b68233046a00a426f866508be164c17a8a85151100a6119800f12d1006e002801900420bec0688017003605b40818f8d0051006e06880170036001417d800f0032008452384e501921bb40818029915e0d7200dc00505f6032c014801b06be1c9c4c1401b81a2001400b80fd020603e417d801b06b9040e17d83d507a60f0c1b78027079609f4193832b14d23ce207ec029000a0bec007810301fa0d4419686ed09ca296a081c0f9003503f600282fb0e720d72014c00505f603f427281550e72199401482fb07a6059c1af814b0e260aa40bc40fd801e032c4b440f9800a0bec00780c901f21ce452d852307a60f2c0158b871f1a1474485832709fe04c469189e481f31c9c55c40cb800a0bec07c40c98192032a07cc7390fb1032e3328028812320fc113402986d20db4272845e801f00a40e1801900420244002800f14ea01ba007c00501223dec222801900560354081800e8123032c222800507a6006401580911722036c07c882920c236a207cc73901f20be446240f9800a3d3446240f1899e36c2048c09101a31ce4002409181a2001417d802b01220a9c5c3835d064e2192048c0910051034600c802b13cd032e00c80290386048a048c1c30fd102260c1836f06d2274c0c28a8f12f6198c2c840698386089a014c06906de0dac45180290e161c84002802900d208d4152870b005a0064065809101120bd417c82810609032e2eb8610811300a4034870b0112024611a870b06bd022611a8017000a0f6c3084075890e25da034c00500d2255408e86970cf60dbc1b680170be6190c4a486630cb625142cc894c80d300140148069043a2502034c71301e22532031c07509fe23e2014c0050e72059a00dc2a50fd1001600c8021000a01cc03780910e16018c24b84910936041c242801b00d224f44a0894d127203e438587430726252401485db124101a60028019004201cc037849b0922125c04880690e860e4c0448a530b42293a044c005003200840378073092e126c04880690e860e4c24883d307863e74031808901a2032c26680ad0b422852068c069000a0064010806f00e6126c248809107a60f0c7ce849700c6022453f8a19099a02b61118e2e80d3001400c802100de01cc2428107021a126c24b806301221c2c044872f001e01a406880ad07a60f2c28b82990d06214442987b90fda041407e89c30382276a082c3d30796145c52f8a870396243c19589fb06b2043c1638a8d054227b408f88e281fb085422580fd13d2237c19382e3132503f67a081750382247c4fe88f5023e27ea068c005003200840378073092e0f4c1e5848501221cbc28b8107001e043424d849107863e74031870b0112291c5218a5314b626fc27d90cd10a220548608a95062227941ac82e31cda072446d401b800a0064010806f00e6126c248801b1272292c2d38a528037001400c802100de01cc24281070936125c03180910e16006c49e8941129a251406880f98e5e003c4aa89290382214486640d1800a0064010806f00e6125c24d80910e860e4c062c7311291006e0028019004201bc08380730936024424b801b001e1d0c1c980c48197001400c802100de01cc24b849b01221d0c1c985a114f503160028019004201cc037849b0452169c3988a9a8037018c3288005003200840378073090a126c04884970e16006c04b872f015a0a642d3868314ee298c54b81c110a102b60028019004201bc039849707a60f2c24285170936124404883c31f3a018c53f8a6b099a03f473640979432169c508401b800a0064010807300de126c248866f092e0edc03180910e16005c044836f06da0cec14887430cf60e4c7ad864300361a3437e86130b8a1af44348f030d062a6c3988a8e80c7001400c802100de01cc24b8063143a00144a8822301220064010806f00e602241e983c306d238a42488f9d0216295c71784471b4d018e541800501221c2c00c802100de0224397873f054e2abc5538063012e0d6405680e9001e275c8668851102a2a544fc82e112fd02b6048872f15062abc031800500320084039808907a60f2c045851d076e131204bca8301221cbc5578063000a254404483d300420f2c1948511065626b428e891b043e020c6bc4091800a0064010806f0112031411682a7117500a6498895106d2253408282950b321a0c4a2885306c60ee444f8183125200a4125407589e613ec07a893c80c713cc27f84fb123603d45374047806a3da2014c1a112a1008e4d481df122d006e048861a800b00140118075000a008c0238a6f003600a4553836f06d6228c54f808901c6018c0628a1d0e16025c4d685f701c6025c06889ac812f0a6c33a81af044218d45c087cb0c3e3c0c04b406385ce006a014c48f09361ca452b88b5018a1d34151895313ae189c16380b3019613cc80d401b800a011c5378023002e0dbc1b68aaf00521c2c0318a1d0632006c5538679092a123c24d86851506295c45a864309f6038c3468849036a1bea00dca1d155e00a43858681052a1d0c244849714ae) (ReplayFast.packedGroup 6 0xbbc043894d089223e48668f431db5021e002865b0cca189c00783d306da0f2c1b582311f260afc28e812b04f611cc04340cf8036033c496823112bd033e14480050cb6199400d821b06260b241a087cb1e06033c4a6893908922ef2067c2c90512191418980cb0036086c1a087cb1186093405580050cb6189400b83d306de0db40158231019e04c40ab86cb0047008c0b340cf800a196c312801b001e0dbc1b680e902b21b2c42b8167067204aa065c01b000a033c4e380c90cc6196c53b80d50196250206ac23112dd032e2d38a7e8193003c5068289002e086c002836f06da096454383190192190c34e89ed05920d043e588c301aa032c0b3812b107e06644a08a77030a190206ac5dd12dd033e00b801b001e0014333825901aa182406740d5802e00143338259001e006c06580cf8296059a065c36f06d20dac30187330aee163c53f863b14ed03261b783690cfa19e40828a7b14fe059c3048106815b026471340a981924334341864b137d024618c831313f9021e4bd898312d223f44b582950201018e1a4822300c5010e4b780238e3e25ea00dc00f000a008c00d801704b2024409540398442088c3da89248053006401080a900dd006e00d81670052001400b80428053059c01480050e662a644bd40298046006c002803902ce005c0218029153225ba021c1330d560dbc1b4836d0db61b2c66e8cf319a200d481f40298036008c01c8167002e001412c802906de0db4043804312be1a7411f86430c0e0e0a021c983063205640558155021e0a5400283d305621a5479c80430f762a342e48a75019e222c4b48d4b177a038c428896b102a03d427986fa810f2a640024043852a21cc4298bbd008627f418c86fb09e613ec07a89e880871f24439800506260d141a482c90086021c54a84fb015a270a043c9db019e296a021c81f01ea13cc0b4856d0a5d00a6002800f00522a644b140398d020472014c00f0f820012011c0050cb600e4011800f02ce04ac025866500420f2c1b58087141a291c8018f23133a05c411080431c5e111c01484a0810f059c0028663001e00841e5871f1422400c791898d0252020c481877d0be6021a011c00f02ce04ac00283c300420f2c50c8a7f20063c8c4d4802304420ce47178ffb0a5645a471640398036001433380190056199436b896102b1006e0028369003200ac00d80d50e1600e432286650dae198c32d86671eee1b4c6d4888111b6239c47688cd016636ac6da8565025900e606d800f0036005c002825901aa1c2c1e9836f06da00ac06588d3110223d4149831901e21b2c21e8643047e1a3409788cf00ba03fc01c84f3152a21dc43c88210d5e14bc04c83488073017400788d305260da41b6802107960dac07a8473011622f406f826109fe00e40e640ff852623d41e983690796145c46f80e309f6073472080399c9e075401c8e6c81e30f4c1e5867f12ea33ac27d88de8197035400b800506de0da4065867d04e20a0433c8ac319d204f436d805d0aee040a065c36f06da1b2c06540db81aa005c002836f06da238c08f8ac30197032c32140d5801e006c00b800507a60dbc1b6802b02ce041406a8a0d11c6036c08e86430d3a20fc097894100ba088c47d40db91c6001400c802b0cca196c3338f7702460b1c6d440d582ce003c00d8005003200ac06d80ff01aa03c432d8667026e04aa078c717001e041400b8005023a09640b688f514b60954078416d87aa0f0c1b7836d079608f40cd82590c8626dc41488f481ff059c00d800506d200641b6802b0cca117c08e874d01a5036e0b3800f003600141b4801906da00ac06d80ff08be034c11e825902971d3409540ff912e234c00c802b01aa281426780b11b61036e00788d3000a006401586650cce3ddc55880f11409006e0078005003200ac00d82c701fe199436b865b0cce059c09580db024604dc4698a051372133c05a8db0826f006401580db0e3e400c52988ed13a626a426780b50442371a091c00f0256001450688e3148e29fc4e38295035a227c80187c9133a088454040ff803603fc08f816700960474249849b148e28a41b981c6823f00141b7836906da1b6c00b86cb0cfa19e453d8a7f020f16642bb8a7681ff006c007800507a60dbc1b683cb06d603fc08380170d96096433f867d12ea0e0c0688a150c0234ac2c48d36820f003c0028167020e003c05440ff800a0f0c1e580ff02ce012c38b811d0926126c21a8ce104b2097a08ec00f000a041e270812a820b19e433d812a81ff006c00283d307860dbc1b4836d07961b6c00b86cb04b219f413882810cf225d41c184350c0215dc081806d0cf219f407f8cc31a3604f4378410387a600b400c802b025e0ba417681a503ae1b1a07fc22300c603fa07cc00f000a234c47188ed119a237c38f90cd01f2059a00dc01b005600141e9903c81f31c8c42d88f5104213ec29740d1941213ec51040ad8446018c31f896b09f6260a031c06312a9006e00d806d073e003c1b481f911a6230411180ad1c4e38a402e80390053042c6d3401b801e0f0c016801900420f2c015843503f2234c4718391070610ac6708e2d0442024c464831b0251003e0078029000a1ce41af400f81a209cc13e80190036003c002836f06d20db401582f505f21b444b4866508be042c06940d18052006c00283d306de)))) (q (q (q (ReplayFast.packedGroup 6 0x25400684f10dc5021e00691648077021c044817b012202b4128809700a20f7c01d8a0f00ba026c04ec2b3143e07cc8128e3481370f7c7e74091811202441d280ad07ca025c2b18e20812f02647144091813238ba044c0991c01021e04c8e1480eb0f8c775406d888e1362034c05d0f8638c2031cd5d0a52358a025c15b02d23bc402e40438ed6432a01cc7c7211a249c09f899f08f6370a016c4d705d244f2015c0c1000602ea014c3fd12b21b9485e4027853e065c78e4023804602640498e4b216a3562011ce2d061638a2010c005148a343c382401b806204d403f40198cfe11e2007c4ab0aa62032002c0290046059c00d800f000a009c00c8495091200b200cc01b0032008447980270052008c0b3801b001e0014015802d94a61c5452d8ee32006077448581df132900ae070801a804f111401480230096059c00d802b005a12640138039041a1c5451a8373151d00e60158005003600a47719003028e006c0ee800520063b8c22280230096009c007837302ee077c4d04027800a198c013402d8d6e00ae014801b092a11f424b802b05260a54458402b8052008c0b3801b000a00ac016866300722a3c4548a6304721c5404d8a970ee23b8c801891313420e4c2e78a8a805b00a40118167000a0dbc1b4802d0e2a216454740398cc6199c4e5402d802e001412c8027152d00ae01480170046059c002836f003200841b5865500de228c016802b0e2a166455182cf139d00ae00289d3116200ac14f80b10156096c18088ec805b008c0258563005a16645358639116100b65338639115900ae011800513a629ac45880e301f61dcc7c48abb098e25ec17f8f4c8053003c011801b01ca00141b783690052198c42c40299432093c50885a70e11009e002836f15e5008e00287370037003c00280270052059c3998a19001e009c0148167004626e4326828f000a006c36486d5141a131c1b7836d002e1c8c321867f01a21a0c42d88210a5900a60078027003600141b7836d0e16041400b86d1005204ac50c8697125e28442a68027001e1c2c0028017005204ac1b7801b020a0db43688697125e0dac04340298e16003c0138005107e00a2013c01b001e00141ea83d307860dbc1b68027079600ac0828039058e005c534802d09d2199412c864302561a740d38ae300da07b2016c02706de0f5400d800f005604141e583c3000a00e400b8a69058e1c2c016801900c6010c03482dd02561a5c49781ed034901a6002802d003220fc17e404380c6009c1b783d50036003c015810507960f0c0028039002e29a4163870b06da07c403480430bbe196c321869d12bd018e013836f07aa006c007802b020a0f2c1e180050072005c53482c70e16018c034806d025601d4118897b0bbe3e4c38f89ec80eb0014801800f1de901b6013836f07aa006c007802b020a0f2c1e180050072005c53482c706da196c1a986430d161a741648439019101a685782dc80c7009c1b783d50036003c015810507960f0c002801714d21c2c016801900c6192412c82fd0255018e013836f07aa006c007802b020a0f2c1e18005002e29a4385802d003208c441f807505ba198c0d2403980561c2c025800f020a006c00283d507860dbc1b6802707960dac00b86d114d2390c01c8e27069638ea01cc02b001e001401c8221107e04ac801899d0e3e26a2015c01b000a0dbc1b681670dba1b543648023002e0964321802b09ca0f4c1e589750cfe33ac66c806300d20b5407888f480d3276c27d89c280c7271c16a88e28057006c5c88167004600141e983cb0cfe0a0c13e86790cf625d401589c7148e2a1c52f8a7f051243340808851121e1ee405389ed02e60b2406e402b82ce19ec33f802b0046006c263800500d20a54054885b10ba2084357852d0a6210ac0448a73144a0c640368062811313ec27e8a3f123e01b405389550122088c1a4406987a60f2c4ba867b0cf219fc5558a6b09f633aa015c06900564162034c00500361b2436a83e08057008c00d80050db21b2436e836f06d2006401584e501a6005c50b85150cfe19e465c8cf319ba33641cf8141041203e404c8cd48047001400d86c90daa1b741b7836d047a190c138825b0046115c82c402387a60f0c53a82628037006c002836f06d6032c01181c300d21914331865b0cce02240b38603013902260e1821b001e0014385812b200608dc7a682c705da025c148871f182e274c044892a80d3008c00b801b000a0964062800f02ce01a409540c5800a070c1b7836906d6180c30487330aee02762c782030451008e00b801b001e00141b7836906d6008c12c8075126216340b386030c1215dc2c780c5128901d600b800504b2003c1b7836906d608c441f88a30256059c304857700e9008e007800506de0dac331865b004624c4043c8a30139008e00286670cb61914065801b0046274c494871f052a1a0c115885d0d22261a011c0190042021c067806f0196001432d801b0462008c00286670032199401580d90dae0562067c0050cca00640158667010e0364065865b0c8a006c10d80210796033c118822b1e4625ec38f81670c1a156418e40878196001432d86650c8a006c10d8087019e08c4011802d003608c400286630cce00640d286090475033e14489391182112416a80b502c5021e14480050cb6006c10d80cf014e) (ReplayFast.packedGroup 6 0x35402fce6300be392c0678e090ac61bfc1a78dae81ab025404c85ff1aa1034e3048d62805f00f4017405f819e0eac02f85ff1e023c144e040d1819e015c1fd8cd6819f0014046c0071cad01be636880f00d901a6223849e80c70eac78089c100be3c12002c06901a20234213807b0b7a00fc006806300a20e0c791808b0a223efc03781d3000a05fc0c5818f019e0ff453485e0819f01a401f80d100a2018c0068383011a109c28880eb070e038c7df806f1e46022c03d81d3000a063410590e9073e056c003805d1cc6392c1f7813d006a035403f80a10eb6111444d406981a2109c028808b02b6144407080df011a01ec1c180e301ca0374034817304de09dc0eb80cf1c9601741f580d281cb38247318e2d1c96141470d40e381a2109c028851101c20e0c084808d080d038600680d1870e037c2ff80cb01a1037e1c38006808723bc20240378492134c01b80430eb5020e041811481bb0ff425d809081b70a9c03b40d59cc61dec6d740d39cca217c6d740d1800e3562067c03d14f1032e0498e2c805f01f4051802e819301f4261803a818f38f48838e2c818b10fc23940c18dca053c0f38253061a0c3c19382c4817715ac0f38a12816311142d640ad884a081a054c62b08aa2c12053c4b5084a00ea04ec6df1541026e08580a3029224ea044cd8b001a3a8a03ac05101d5005600a8fe4804b0e9c79e4007800e003c00680951aad00461da80410021003e00380991c55001e1b38403000e003c04a8025074a022404d8d5f13d602542148d5b00ea35340e891670b6e10a41da807702160c7405786030c6101d604a8d5b085201d48b3409b801a003a03ac5b700e9022600785ff004b10a4007800d074a02546b08589000e327c4f583b51ab600946af91670b6a0e9404a840306ce10a403a8d4d03a221ec03b8049021626cc18e87df0eb215d203ac3e50066031c03a882b106a1ecc3b084cb214900961da89eb008215c421483fb1f2216b43048df9063a114422c86312112050c7e5852b18ca28bc58585d70a8a05640a9802501120aec5f44087809e021a007c00f04a1004622d810b121201dc5f5819701b1003e0078427000e15c404c8cd5008201441da80ea801f09440038367085200441c180991c6a16d4028804107ca15c421489eb076a206471780eb1b4e0f04212814306fe38c40768445001d0016002822e812f00140734091800a37fa044c0050a1501a6002842280c700146f14047800a1a6201dc00507b900be002802e8023001c2148383013238cc71a83a50b1201440208571085227ac1da8bf30b5a03ac039848d084a35fc0768c64801704f402e4007800e10a40058e030135002e2e284290045001e21480070016011c728400b8016001c214809a8017001c2ff8007001602540068c9f03ca15c46b0803b1ab60ff4372806322ca0744008886710f643c425b84b90ad63d5a031c6e507fa02541d081f50a46182403184b50a3500ee1d08095001a35840f28429007645940e886090022358c433907d02160c7201dc1f50a56182431840299cf239ca003c429004600141f2800b04a2025c04c807b00a2001c1fe8029084e108c6ff808b0a2238c425d815b02e60174077885f048e369a014c00b012e001c37283fd006a0e8404c825107ca38d42c480291c02158c87681f50b5e1f6c29181c30ec244f47f1801b1b4d00a604c842900160e0c1288097000e38d42b88e150b761b941fe83e506ce10a46b38da70c2e14fc89e805d005203cc7184029800a1b941fe807b096a109447b83dd08aa113c2e9819e800f0e841288051013210a41c183e50ae238bc01d8da7007a042c03781c3000e38d404684271c2a022c2888e891c02094c42a90e90222017405080ed088a0b0a003ce2f0076369c1d080070052380201dc3a100a23cec76187d11c623bcc3e18fdd10820172014c03f03ce014420183670ae2094c0858b7700de38540e985bb072e38c47d48fdc800f38bc1d0805107ca10a48768cc903ea1f4400380ed1de61f0c7ee805d02b6045a005c4290016026c04b400b807610a40058029008f1e2c2a740298bfe0e840e8800d007e078c1ef842906ea025413a8d610b12004443d88670216126c18e814116b2011c2d38c0280230e840248011094615543ef87ad02dd002e2148023000a0f7c005802907fa01a4128809900a2109c6ff8da7011612a425d815b0e920172034c00500520ff401a83df04a2026402884271c4e38547a78f2300ba07cc1594029874200a404c8da71f8a38ba014c03507be15c4214838304a202640468051084e389c70a8f23011607cc4f982b300b9002e01a83a107be002c128809900a2389c6d38e35028238542c483670b7601fc0c384f703e6439c718400b801600d41d083df0806094404c80511c4e38d470a85bb00521f7c3f988390b1226cc82b8f6d0bd2179c00481f309f6027488f8e3102d20172014c03507be1d643d6807f189e04ec222802900b9002e01a836704a202647138e351c5e385400580bd00d1021e10085bb073900ee21480890136022401d842907be0e840438095001a0c7489086e28113025c01d808907420f7c04c8e271b4e0504371403b885200ec04d80910076021c1d083df0852003487687db0ec209d40fe8a0f00b9024601d84290122026e006888881230e841f2803b010e)) (q (ReplayFast.packedGroup 6 0x316051811d01b202347e8811f01ca010c1a680d2808708041f583650826445c0bd80c50a06010a06cc0a3023a16241d1808701c9028e0518f2101a603644f5810f01ea039206cc01b0255028e855801b0256028c0b38143076a03643a380d303c2074446a838b01c90366018907f0259028609c8a4c80f33d640694045895a01fc3b080788067427477b8fbc800704ac02e800301c9009e2079118800707dc1f7877f00060aca00dc02700fa05ac0b3802700fa1814002804500ba0284087813d095a3f44046812307e2039400d803301370fc41b3840d01f1011603e8605000a048c4f5810f0c061a1c022812d028a039435985b7028e2464019c11b006600440694045800a048c04d80e5028e046a013c0d900fa009c02286011202055c04981b71b4e38dc0a38e1481b3020403e8027083201141c283b107e640a2022c605004f01f4013805d008a04f4051c9eb021d0116013811f008a0174259800502460fc4208807d01020d3c008808d01a60d9c01980f922cd009e03e80450146009a022c11b00fa0014040806313d6043c0919167028e180c343402788b6011408583b51212026c06c802700ed02864f5807d81420d3c03e40a182f21814050828682f31d54050c1790c0a02842bc4179811a02860bc86010c0a055c03e810b076e028429b81b7188a0e8c526838d08dd0286300860502ae02040508093036e0e1471b855f149a1acc87b40a1876e042c01e84570a7a44ac463874d014105e60ab808100c605de0408cf682eb0d941f38eb882270e64089407d82ae01f2089c82b022501f60ba807d050d05d603e86050ea9051e2db80ae80fb01f40ba8147010233dc6d6417582ea18140db8605010202d4753838482eb008c040811900fa0e3c1a5808c82e31a2425340b5883212c203ec07d016a181414340b580fa18140db807d0c0a051c2af808111661bfc1c2407d8eaa42ac03e87d50abe157406980e507d62de40bd8eff105e1e247978189016a2a4203ec34d050e05c41a681b7012601f47538da680fb369c717908d07ea17bc03e81350abe2de470a4171869a008a089c6b30b8d006e02e812301ca1d242db801a8203024c71a40839cfa36e40808e24803710341b3813500361d5c3d98113010505be1d68efa80fb01f46ed414b9b5a36ac0a58da282db38ac700814b1c51059e040806282c7034c07280c7011904e60278cc6813f04e404f414987d205220aec3a321f1010e20980428277102c8564091827602420abc5fd0009055602386e6829b3e1438086a109cd05261b284130b6a05220a5c04f07ce33220a4c7e7152103d607a8ebc828f024c6d34141823a0194046413b87ee001209bc419000904c61fa8415075a10d42a08610818f104c0be408981121462003c007018d04be0039096825b001c71e412b800e39a2094c00719c5048e0038e66823f001c732411d800e392a08dc0071b5d045e0038ed2822b001c754410f800e398a073c0071d3103960038e1a81c7001c74840d3800e382204cc0071d0502560038d5881131df428b40259c5a001e0038025075e10a40068089000a213a012c099012a0094003834d1aa1009607380071fa2094401a83e5012a02248b280e3004a034a044c429022a02243c5810e811302640728115012a022208ac42901ca008c08a83a70411045604c80e68223003401140e7812a0394714800d1aa9039607280e6820f024c71740e588520394002800d020e043e04a8d5e820f001c3f08095000e00346a78d4d00661e340e189c081cf039c00340839de63c7c041811a81cb03940034105900e267c4b840e5875601047808105108a3744072410580ae0eac4a141038b7612cc8184101826a2de207fc5690ade114c1fd80191ff23f2a064c3fb0ade0322007c2bf0d4a003a064cf67019103ee260884c81f33f643ab90a4806f00c401b40f59dee15d2078c619000a185a077c6b31bf502fe1f4907318d902e60a186b30aea02bc3ae83bd0fa5027e256809f1de226f426e80b9017e0d1c14687bd0eea1a6a034c55f00d103b6259911881d70e8c79d8f27212101be2af806e81d326044cf894e81cf360c12840e587820b0203ac3c1070601d201bc141006d038e04a800d1ab9038634f87010d4200ea036c1430aea3c5403640438b76080475e879b0bd500961d380430049037e01a80bc801f003c79b807d00750376383870104d6189c401406d87ce01b2016c14d005903461f580d0804b0f7c01240cf87fa239204ec3fd0139031620987648143028406280d8800b0014067404d809a03744e289e281bb31ac634870d18cd00a601480dd01be3992014c0291cd5037e2938e6281bb39e42948e6c800b00142ff803f0486018a06ac3390041034601a9078819712044e28c8b0e223132031c2510195017e2b1806e801f1a9c15f4005800a003c068800d00be03740318e091c5a0fac0e280d5001a38b409a915f1e0d017e007805e81ab36bc01e915f224e0e7c425406381a2003c002800d00c6392a002c00f000a395a007c0d1001e02640068e00801f003c7e8809901aa0f94068800d1c620e9c8768f2f0fea10142fd8e3681ab0264068800f001a360c714400f81a2003400740d1819e3f4406a80d11c960fac06780d51ab2037c25f805d1cca0574259834f0e9236ba065c0cb1ab101be1f3806e81bf) (ReplayFast.packedGroup 6 0x178c72c83ad109d007e02180510836144484385e3003e086c07e401f8092007c1fb8043210e178c1c3913100a2106c288807b043601ac2c483b70c0e165c07081bb00ee12640d48b1d1b7e176c20e8bd507463b22024ceb1003f007c73740438022356a015c3790275007e0088d5b021e007c674806a803f043c00f8e590002393200fc3f1210e07cc84685831c9a16d42af85cb10561fac6548fd11cd9006e1eb85bf0b8217548a0401382aa011c2e14011803e006c095802b0026004400f834f009202640218e168093004c1a7802b003e0504009834f0056004400f8e0500be038a021c06501cd00ae00d80130056007c008816280573b5c1e0845b01d22422009c01f00261f52008c011009a074400f801313021f52008c011003e0232008c01f01ca007c009811b0022017c08e401f809a020400f89eb00a622cc0158cb707460122015c0131b55007e00d80130086007c1a78db6803f010c00d80131b6e010c015804d188a070c1dd804300ae006c00f8e110746015471140438026010c0278db1069e3962027c04300ae013404083870c1604f2021c057009a006c04080431fa245a41fb804f077631146bf823100fa33dc026860d002639740318e0701de386203ec3631c92162427a8bfa809f013402b804322d20fdc7e88013009205dc6d54049802636b2021c04d0026010c1db8db31c9e0eec40c834f1c1a012419a8e5a80870fbc026860d0026013c03180431b5a36ac3058a2b06ca36d427a8112808701341db83bb10320d3c0248e491c0e010c70c40639cc20d3c6dc404f809e013400980630c1a36e472a83bb066a384a031c06300fa0e1c02683b7002602046d5814b165a33da03ec36707de013404083bb0c1633dc27a81131ca1018e1b383ef009a004c2aa811300c60eec305836280af0134306801b00260104480892702d6155416d80571b7236c46d98dad07de0d9c08980638c1636d202fc04f0b7608041d1858907390136026805e80af004c6db404d8102018c1a78057009a0dc403e809300a638bc0b68e3480af020c02b83af00be042c7c5408380be024c0b38087009a0dc403e8e351c4e385404183f7076e013401a836500a61d4471880bd020d021e040806301260edc041810b010e453c2214087809a15541f5803506e201f42bc804f07460ddc3e88a491c690216846841510860412041c093036e020c02f804d01420d3c7154083809a0dc403e810080bf024c0098da6809b004c026816680a731141db853d08ae44ac26a883f018901360498da7120238a2016c3fd029e030437284bc8027006c0518013082a12c400980a3007200b40268e0514560a1a026c0a3002642342c187c708c23f44026802d00a6382c70684ab1d4e383c303860b1c26380437a852703f6141a029c013014628ac1f58365211a160c7e8804d0826024c7188e2f095638541009114809b00b405180131c2228ac080402d8026028c01c80a3002600b47298e17211a104c1008583212500b600980a3009a3f44016860b02010136049804d0026028c70a8fd10c1600b2026c41304020362016c02d0026028c0268e7b1d4e22cc738404d8026028c846860d0b0622cc0268e75016e39b2026c413009a050c75384ab00be149c73e404d9cde39cc2da8e9b0dea4352016c0130146020414380931c663a9c09883848057006c72f401f80fa394a009c0130af2024c00d8e35003e0a1c2c483a3010e385200fc01b1c6a028c4f5816b1c5e38c400f8e331046380407a8e14803f12ac0a180310136385200ec3bf0231004e051801d0a7a004a00ec0a3027203ac305860d0826020472c8e731cde04f42c483f10b6a249c0b585551cda1bd42f3883911b23f0a009c0a3076e1354063813901d6182c306860513d612c429a83d101ba15541b1803f22d6074400e801f0092014c03b810d028a02a42bb863d0c6e4194380849d088a004c0f089850266076c72a8e51034638e2009c44501ee155405183f5082602ac0ce82451f5e025c0168237026a020c0f98181005613943b7876902be0134065881b0ec616ac2d185ed010a004c64c40dd81460edc29a89eb07ea031c09c860b0c1a1814055817902923e140a68f3122021c1c06e845504d62c7412e823117620c1c0a34179876e45ac0e888d5160e2c740f0819a829327ac05183b7018e04e430584f5029201dc115823118022fec2f28b9e8293028c30589eb09ea0edc26a80c70c1a04340a28b1d046224520a3ce431c72000471d414588d2124c06240c7814604e4075860b076e183430280810b1e16548448d7f0c7a18a431b827f04da09e40df892700ee200c381887b027a14f429a80a30c1613d4040847313fe127422280c71c92398472e8e071cb61bd40a48b4709f23222063c0a30c16020467b8e05018e385a09ece5919ee3932075c0a30c1a04e4305813d124e03ac05bc5750ebe147c74d80b71ca903ae72e80eb1ca104f6051860b02860fbc30681390aaa1bfc2ba875f0eba147c78981911ca239f409f816b088a39d4255852709b1044e2da81128273028c30280811cbe183473f81391ca604fc4f5816b088a39c473b83ef028612ac2938f7282730e8c65b40c587ea139a04ec09d1ecd028e049801b02560094062804f011a0394051811d082608041a680d301b33af43cb878907d6073c1e485a32125))) (q (q (ReplayFast.packedGroup 6 0x14095800f0156002407240ab80a212ba000c7c30001007e00f82130001009600f8024813702ac000401381360002008c0110025029e00f8612813300440aa4007803e001a025c04b0001025e00f8f7e80c3018400040918122000204ac5110001024e7ee8000811f1e2c000408ba10e0002043d03b0001011e0088046810b3c8c0004083803e1842040c427000101f600f8e3080f7007c0784079803e38a201dc011007501d600f8da680df007c108406b803e0d7a034c01f06c1019600f81d680a301440004063811e000202dc08b000101664ae800080af108400040558836000201ac3b30069014e1578224809f000402d81b312b90086008800101aa00840474045850609f40b940438196010c38c87130e3e316a021c0430e2e1c7464d404398ae1c3c62c4039803e07aa01ac001008201441f9813f019a40ea019c26f1f3d00b609280c28047000402c816501150036000800d000214dc21285970002008c0b584f506c600b43fe882903d62bc2016c153208a0002011c0010a6e005c028897d210e45a401f83b712f2404a00fc00d000100760ff8000802301ec000c01d002200041a780570b8a0312000c001002201e4032806f00f90046008801f00d601e200fc01d009e240404a834f003d00460498065006a004401c80630046158c0e284a500890046032803506ca013c02183ef00720edc00e810b0002131c031807d005a004402a807f131e1d7c019881b1fa2029a016c06307de007402781e710aa0214022805d005a029c2dd84ad08161f9201cc039012601a4029806f8abe010c00e8ee5105e3cbc1a78a4d005901a6000807c80a7014c00e804f1202152a032c01d009e24042a34057803a013c480807480030004027860701250006027860d003a013c480803d021605bc300854b000200b200fce5119ee025a00ec04f016a007400f8605070900760328057003901960278065003a14ec20b8a33009e0194300801d0c1a152c7e8802d01260006000806280cb0194040806901261acc03e40698286024c03a80690abe0ef405f4065803a05ac02740398bfa013a00ec01d02ae01940278043003a00e4040860100fa020c037854a81070584718406f828612ac049852700dd019600e80538c0a013a00ec0b5003e00cc01c8099003a0194027860d1caa014c0358e510b6a02ba035c60b009d019602784ab0c1a01b4293807c803b0264019803900d6013c306808700ca182c00e8082813300cc01c80990102152c0a18093017a018a04cc03300720264040401587de005204cc54b009e0edc0a183ef07ee12ac22380d70132136201cc0330072010e05a80428073030402780b9007200b2060c0b50086031c05cc0c1009e1804222807d0172055c04940b987de02e404040d78a4600bc21a40c7818e10241b380b50086020404984ab07de00c40a180f90089031e02783f3076201041c0840906ce02d42b9801f00460fbc255804f00c6182c03c91190089030609f804e816b27ac05a804f0c1601d405a80c1018b33dc01640b580ea031402783f5006a024c05a806302ba40cc01640c5818a030401640c580f20e8c0ab806300120112060c8b3009d02d605a804e817b103c2da83f1006a3eec0ba40b784de10ec21740098b7607dc2c48008815b1bd45e540ab80f6106c01d40579d62013a00fc01f00ad02a62db91228057114c07f837c801300ac004839c805f00bc20d8027006600bc20d80ab00fa181c017841b01260fb401784190836018c20a802d06ce44243ab882b0b6a0f0466585cb09a2155445383b71bf201d2017c04f005e109c0068612805f009c08f83ef004e02a4056804f0842023409b84ab01ca00bc09540ad95920452055c0270a4e02ac20d80328157009c38584c70051009e2128417009d0096095802501a60394013811e80430cdc01040a9801a013a053c02d02760112051c63d20e1000e02780030f16114c08e40a188b6000a04dc07b014d02664098761114d004600884f0812f00446c74095802235ea049c0111abd021e0088d428107004469f4081802234ea03ec0111ac501e60088d5080eb00446aa406b802234f2032c0111a81018e0088d6080af00446ca40558022354a029c0111b1901160088d4e806700446ae402d8022355a011c0111a99000e02b804f00060014088400381ca013c0068025009e00340788057009e00340118003005a12ec7f5402d8006015c005906b005a047409580d300ba047c1b283eb081e03b2016c0570016000c08e812b00ba047c1b283eb0b7607dc207810301e604b4016811a8017044402740038006015c231804d001e002c019812a8017002c097805f218604b2007c04f001a0092001c04f001a0094026805708c6000c096812b001e018c08e8035008a1d5c722811e808b01fc03c805e805f3694029400f8256015c02684630016003c08e811f006a0056722902e801f002c02b84631fa2047402e808d006a0112001c12b001e000c026400f858e0134027800d00a2019408f842502d202b426080fb065e436c7c9800f1efe06e40d8852100aa00bc23e8159002a035a032c11d06ca037a031c7c3009d017e0a1811a80af013c0848041001a0ed403a837e80ab0f141e08cf11ac9014e41c813a809f004404a404d822e007e00f80499c5e00440068d5a803f043c00f80430436) (ReplayFast.packedGroup 5 0xc02280b51051004600180070022003400b80550a6e021c1db89790169004600383b7002200ae085803d00e10046001800700aa014402d815902a604840148003000e1c2c009802517f2014402c8431013617542f880108053005c20e8ebf0cf202e4093402580062f2c38e80250092149c03e402598122f2c38f8223180e20fc5af40138026001c02a870b003b018415380912059004e003870b00260094014842d00561c5400e801f800610c401a8dbf00522ff45eb801700aa0144045805b003e0d5433e859b1805007e0018051009e015401a8dbf00522ff45eb8ab700e200f401f8065053e2ebc01d809902ae007a01dc0350cca2f8c1b980b31b5500ae0018013000e00d43858029085a36fc0128bbf178e16945e14029809e005c33c82ad01720192012c70b086600745e087130e1e2f1c4d78bc8803b1c4438b871517ee20fc5fa4013800e0edc00987170e22001c03b870b003a0abc24c846917ed007600187150e2e01543858bd7085a2d6c5fa8223086201e4023848d13ba2f8c1b98bfc8027000c003805500ee1bcc3858b4d177e004c2168bc70e263ccc218804713ba16a45e14013800e01545df805100b6022c00b8053037a168c5e240078026002402880a100be15d4003801b8eae024c779804a8027000c00980050099004e001810f02460284004803100be02a4072400780061c2c003811f0142043c2ba83ef09561d74052806d1e261acc08e84d9024601041da80b0800f00a4001c007003a000a003c0070a7a14fc03d400787fa001c0438128800f001c1fe8086800f002401d84bb096e12e425480170036001c0a880bb002604741da802a8027004c0ab836507d60092003c007014212ec02e805109520f34275811d07d61d240ad805a800f004c0ab86d9000d00ee00b801b0026055c1fe809b00d200ec06784ed000f3e14003403b88a60ff404d811d0076015c046844502660e8c06840698026055c1fe8feb09ce0534003c6e50bba055c3438069000e01ac056812a8027005c1fe8013096a14cc055801a8067232c019807100ee00fc4884069800a1b641fe8ce10252047c00984b5011211ac04e406180c201a2048c0610121020e80f8083014605c205cc05500a2022c1db803f015e016a047c09b011e17c4041407580ea012205ac051007a016c04280af80e60d54038402b87f600aa008c3cf0021006e1e3801a8113009c04440538cf2014a038c05100e101ce02880728157009c4ba40a18012046a048c2a500d101d60a1807480c72ea4862806280f301e401a800e810f0edc043408f80aa024400f400980120d3c04640098012028408e4009811e)) (q (ReplayFast.packedGroup 4 0xc42ba83ef0ebe1d5c3ad875d0f323bcc3b58f13002a04741fd8041076a00741c085ad1e7e0044222845101a6032484e809f00b90056004800b000a0084050812b0062017c00a400b814e002c0288081002e021402d8041076a04a405740218006043a00fc003076e022c01a902d12220ab404184a7211a02da00cc003002e00d42a183b701721894319845f0031005608f801501c90076001810f07de02841fd8f3f0b5a0e0406984450aaa00da008c003021e02842ba875d1e260fbc01383c1005e047c255806d09b20474222804106fd0036001800c800f001c0088013876e00aa008c011000e005c02a870b003a004c028808b076e016c04a801f0052008405c803f050219e403980710086062c0128431011d00a6030809101b500960288067005a232a010c007002201540288095076e022c01c83f702ae021c03780970bb606f403b84991639007e00b80550cf6008405c83f70071007638580070022005c2ee801d017200e200ec0030c4a18bc3734013800600340034011800e0154385801d0006001c02a80510e16004402c83b7005600342fb80628023000c00383b700560034001801300222be400383b7005636a45e5805500a2016c00b870b004a2fe401d802900060edc015807504462d7c01a8bdb1b7e007c2d28c008077) (q (ReplayFast.packedGroup 3 0x3c001400980120032000c001001b004c0158011004600140068032802b00b4001c003002a005a001c0050042000c00d8c3f0039004e028802480230144008400580260012016c6070009007e00f8004803300640024017802e02e4002402b81160012011c3b7000900260048022801b003400240298c020012013c0170b61002e00584f4804b002404a400780160d8a001c007000639ca010c00b000e395200ec0071b71006e0038e12802b001c67c40118012016a007c5430009002e01a800480130154002c003000a0024028810f01420fbc02f8031003601fa002c00b000a0024010800f19c20284094812b00be) (ReplayFast.packedGroup 2 0xc0048005000e168c0004003802a000c0054005800a008c5e94001800200145ab4007800e00145fd40098006005401c40018002000c488802a800f00040098009004e00aa000c10d000100160018015000d000600180150002003c0068005003d000e00280190005003e0148002801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31245 : (runProg 6 (evenMask 217) (s31245,get4 s31245 0) p31245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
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
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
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
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h6 h8 h16 h22 h52 h68 h70 h80 h85 h108 h120
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s31245 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3715,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1164,Z4516,Z1164,Z1164⟩,⟨Z1958,(R Z5498 u22 22),Z1958,Z1958⟩,⟨(R u120 Z2893 120),(R (R Z7399 u16 16) u80 80),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z300,Z4052,Z300,Z300⟩,⟨(R u91 Z1391 91),Z4666,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2256 108),Z5814,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3052,(R Z7491 u85 85),Z3052,Z3052⟩⟩,⟨⟨(R (R (R Z591 u4 4) u16 16) u44 44),Z4210,(R (R (R Z591 u4 4) u16 16) u44 44),(R (R (R Z591 u4 4) u16 16) u44 44)⟩,⟨Z1545,Z5112,Z1545,Z1545⟩,⟨Z2394,Z6370,Z2394,Z2394⟩,Z3258⟩,⟨⟨(R Z878 u85 85),(R Z4366 u22 22),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1761,Z5372,Z1761,Z1761⟩,⟨(R Z2593 u116 116),Z7118,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3762,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u8 Z1209 8),Z4552,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 Z1997 101),Z5544,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2924 57),(R (R (R Z7420 u16 16) u80 80) u85 85),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u65 Z434 65),Z4092,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1423 91),Z4706,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2272 108),Z6114,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3143 121),Z7644,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z648,(R Z4256 u22 22),Z648,Z648⟩,⟨(R u27 Z1570 27),Z5173,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2434,Z6498,Z2434,Z2434⟩,Z3291⟩,⟨⟨Z932,Z4400,Z932,Z932⟩,⟨Z1819,(R Z5426 u22 22),Z1819,Z1819⟩,⟨(R u52 Z2656 52),Z7182,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3545⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3824,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4590,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2109 121),Z5616,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2944 121),(R (R Z7439 u16 16) u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z485,Z4128,Z485,Z485⟩,⟨Z1496,Z5065,Z1496,Z1496⟩,⟨(R u101 Z2317 101),(R (R Z6236 u16 16) u80 80),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3182,Z7733,Z3182,Z3182⟩⟩,⟨⟨(R u6 Z688 6),Z4288,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨(R Z1627 u16 16),(R Z5219 u22 22),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2475,Z7051,Z2475,Z2475⟩,(R u120 Z3310 120)⟩,⟨⟨Z985,Z4438,Z985,Z985⟩,⟨(R u101 Z1889 101),(R Z5457 u22 22),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2734 101),Z7210,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3868,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u27 Z1365 27),Z4626,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2170,Z5760,Z2170,Z2170⟩,⟨(R u121 Z2976 121),(R (R Z7460 u16 16) u80 80),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4162,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1528,(R Z5088 u22 22),Z1528,Z1528⟩,⟨Z2368,(R (R Z6318 u16 16) u80 80),Z2368,Z2368⟩,Z3202⟩,⟨⟨(R Z747 u16 16),(R Z4326 u22 22),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1657 u80 80),Z5327,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u52 Z2554 52),(R (R Z7080 u16 16) u80 80),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3380⟩,⟨⟨Z1132,Z4476,Z1132,Z1132⟩,⟨(R u37 Z1907 37),(R Z5475 u22 22),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2804,(R (R Z7299 u16 16) u80 80),Z2804,Z2804⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3722,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1184,Z4524,Z1184,Z1184⟩,⟨(R u37 Z1969 37),(R Z5508 u22 22),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 Z2900 120),(R (R Z7403 u16 16) u80 80),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4062 u22 22),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u27 Z1395 27),Z4674,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2260 108),Z5842,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u108 Z3097 108),Z7521,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u68 Z605 68),Z4218,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1549,Z5151,Z1549,Z1549⟩,⟨Z2406,(R Z6418 u85 85),Z2406,Z2406⟩,Z3263⟩,⟨⟨(R Z908 u22 22),Z4374,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1773,Z5381,Z1773,Z1773⟩,⟨(R u52 Z2600 52),Z7131,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3799,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1232,Z4564,Z1232,Z1232⟩,⟨Z2011,Z5549,Z2011,Z2011⟩,⟨(R u121 Z2932 121),(R (R Z7424 u16 16) u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z455,Z4100,Z455,Z455⟩,⟨(R u91 Z1427 91),Z4726,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2276,Z6128,Z2276,Z2276⟩,⟨Z3155,Z7662,Z3155,Z3155⟩⟩,⟨⟨Z665,Z4264,Z665,Z665⟩,⟨(R u91 Z1584 91),Z5180,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2443,Z6566,Z2443,Z2443⟩,(R u120 Z3295 120)⟩,⟨⟨Z936,Z4412,Z936,Z936⟩,⟨(R u108 Z1846 108),(R Z5431 u22 22),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u52 Z2663 52),(R (R Z7191 u16 16) u80 80),(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3568⟩⟩,⟨⟨⟨Z88,Z3835,Z88,Z88⟩,⟨Z1324,Z4598,Z1324,Z1324⟩,⟨(R Z2138 u44 44),Z5716,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2948 57),(R (R Z7444 u16 16) u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z498,Z4136,Z498,Z498⟩,⟨Z1501,Z5071,Z1501,Z1501⟩,⟨Z2332,Z6291,Z2332,Z2332⟩,⟨Z3187,Z7758,Z3187,Z3187⟩⟩,⟨⟨Z703,Z4296,Z703,Z703⟩,⟨(R Z1631 u16 16),(R Z5313 u22 22),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u57 Z2490 57),Z7066,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3322⟩,⟨⟨Z1016,Z4446,Z1016,Z1016⟩,⟨(R u101 Z1893 101),(R Z5462 u22 22),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R (R Z2775 u22 22) u56 56),Z7233,(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩,Z3615⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3876,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨(R u91 Z1378 91),Z4638,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2195 u44 44),Z5772,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2980 121),(R (R Z7466 u16 16) u80 80),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4170,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1533,(R Z5092 u22 22),Z1533,Z1533⟩,⟨Z2377,(R (R Z6328 u16 16) u80 80),Z2377,Z2377⟩,Z3206⟩,⟨⟨Z765,(R Z4336 u22 22),Z765,Z765⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5331,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2573,Z7086,Z2573,Z2573⟩,Z3412⟩,⟨⟨(R (R Z1142 u70 70) u85 85),Z4484,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u37 Z1911 37),(R Z5481 u22 22),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R Z2829 u56 56),(R (R Z7305 u16 16) u80 80),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3747,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1196 u85 85),Z4532,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1973 37),Z5516,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 (R Z2907 u116 116) 120),(R (R Z7409 u16 16) u80 80),(R u120 (R Z2907 u116 116) 120),(R u120 (R Z2907 u116 116) 120)⟩⟩,⟨⟨Z352,Z4072,Z352,Z352⟩,⟨(R u27 Z1399 27),Z4686,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2264 108),Z5854,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 Z3110 57),Z7531,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z621,Z4230,Z621,Z621⟩,⟨Z1553,Z5159,Z1553,Z1553⟩,⟨Z2416,(R Z6446 u85 85),Z2416,Z2416⟩,Z3268⟩,⟨⟨Z918,Z4384,Z918,Z918⟩,⟨Z1799,Z5403,Z1799,Z1799⟩,⟨(R Z2642 u116 116),Z7149,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3512⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3814,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u120 Z1240 120),Z4572,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u120 Z2051 120),Z5572,(R u120 Z2051 120),(R u120 Z2051 120)⟩,⟨(R u121 Z2936 121),(R (R Z7429 u16 16) u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z472,Z4112,Z472,Z472⟩,⟨Z1447,Z4910,Z1447,Z1447⟩,⟨(R u37 Z2290 37),Z6158,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3169,Z7673,Z3169,Z3169⟩⟩,⟨⟨Z670,Z4272,Z670,Z670⟩,⟨(R u91 Z1591 91),Z5190,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2461 u16 16) u44 44),Z6622,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,Z3300⟩,⟨⟨(R u91 Z964 91),Z4420,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u108 Z1855 108),(R Z5441 u22 22),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R u52 Z2673 52) u56 56),(R (R Z7196 u16 16) u80 80),(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,Z3574⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3858,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1344,Z4610,Z1344,Z1344⟩,⟨(R u108 Z2145 108),Z5737,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2952 57),(R (R Z7450 u16 16) u80 80),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z505,Z4146,Z505,Z505⟩,⟨Z1507,Z5078,Z1507,Z1507⟩,⟨Z2345,(R (R (R Z6300 u16 16) u80 80) u85 85),Z2345,Z2345⟩,⟨Z3194,Z7789,Z3194,Z3194⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z4308,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨Z1641,(R Z5318 u22 22),Z1641,Z1641⟩,⟨(R u121 Z2529 121),(R (R Z7070 u16 16) u80 80),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3337⟩,⟨⟨(R u68 Z1027 68),Z4458,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u101 Z1897 101),(R Z5466 u22 22),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R (R Z2779 u22 22) u56 56),Z7262,(R (R Z2779 u22 22) u56 56),(R (R Z2779 u22 22) u56 56)⟩,Z3632⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z3881,(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨(R u91 Z1382 91),Z4646,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2205 108),Z5778,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7477 u16 16) u80 80),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4184,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1537,(R Z5096 u22 22),Z1537,Z1537⟩,⟨Z2381,(R (R Z6339 u16 16) u80 80),Z2381,Z2381⟩,Z3210⟩,⟨⟨(R Z772 u80 80),(R Z4346 u22 22),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1712,Z5338,Z1712,Z1712⟩,⟨Z2585,(R Z7104 u85 85),Z2585,Z2585⟩,Z3432⟩,⟨⟨(R Z1147 u70 70),Z4492,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u37 (R u6 Z1915 6) 37),(R Z5488 u22 22),(R u37 (R u6 Z1915 6) 37),(R u37 (R u6 Z1915 6) 37)⟩,⟨(R u120 Z2836 120),(R Z7330 u85 85),(R u120 Z2836 120),(R u120 Z2836 120)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3754,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1200 u85 85),Z4544,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1987 101),Z5532,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u120 (R Z2911 u116 116) 120),(R (R (R Z7414 u16 16) u80 80) u85 85),(R u120 (R Z2911 u116 116) 120),(R u120 (R Z2911 u116 116) 120)⟩⟩,⟨⟨(R u8 (R u6 Z369 6) 8),Z4084,(R u8 (R u6 Z369 6) 8),(R u8 (R u6 Z369 6) 8)⟩,⟨(R u27 Z1403 27),Z4698,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2268 108),Z5866,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3136 121),(R Z7597 u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4246,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1560 27),Z5165,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2430,Z6470,Z2430,Z2430⟩,Z3276⟩,⟨⟨Z927,Z4392,Z927,Z927⟩,⟨Z1814,Z5417,Z1814,Z1814⟩,⟨(R u52 Z2649 52),Z7170,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3820,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4584,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u57 Z2070 57),Z5578,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2940 121),(R (R Z7434 u16 16) u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z481,Z4120,Z481,Z481⟩,⟨Z1470,Z4980,Z1470,Z1470⟩,⟨(R u101 Z2310 101),(R (R Z6176 u16 16) u80 80),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3178,Z7691,Z3178,Z3178⟩⟩,⟨⟨Z678,Z4280,Z678,Z678⟩,⟨(R u91 Z1598 91),(R Z5214 u22 22),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u108 Z2467 108),Z6706,(R u108 Z2467 108),(R u108 Z2467 108)⟩,(R u120 Z3305 120)⟩,⟨⟨(R u91 Z973 91),Z4428,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1876 37),(R Z5448 u22 22),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u37 Z2714 37),(R (R Z7201 u16 16) u80 80),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3862,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1355,Z4618,Z1355,Z1355⟩,⟨(R u108 Z2157 108),Z5751,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2956 57),(R (R Z7455 u16 16) u80 80),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z509,Z4154,Z509,Z509⟩,⟨Z1516,Z5083,Z1516,Z1516⟩,⟨Z2351,(R (R Z6308 u16 16) u80 80),Z2351,Z2351⟩,Z3198⟩,⟨⟨(R (R Z723 u70 70) u80 80),(R Z4318 u22 22),(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,⟨(R Z1653 u80 80),(R Z5322 u22 22),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u52 Z2545 52),(R (R Z7074 u16 16) u80 80),(R u52 Z2545 52),(R u52 Z2545 52)⟩,Z3373⟩,⟨⟨(R (R Z1063 u5 5) u22 22),Z4466,(R (R Z1063 u5 5) u22 22),(R (R Z1063 u5 5) u22 22)⟩,⟨(R u101 Z1902 101),(R Z5471 u22 22),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u120 Z2791 120),(R (R Z7295 u16 16) u80 80),(R u120 Z2791 120),(R u120 Z2791 120)⟩,Z3639⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u72 72),Z3886,(R (R u68 Z193 68) u72 72),(R (R u68 Z193 68) u72 72)⟩,⟨(R u91 Z1387 91),Z4654,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2252 108),Z5788,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7482 u16 16) u80 80),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R (R Z587 u4 4) u16 16) u44 44),Z4192,(R (R (R Z587 u4 4) u16 16) u44 44),(R (R (R Z587 u4 4) u16 16) u44 44)⟩,⟨Z1541,(R Z5101 u22 22),Z1541,Z1541⟩,⟨Z2386,(R (R Z6348 u16 16) u80 80),Z2386,Z2386⟩,Z3233⟩,⟨⟨Z776,(R Z4358 u22 22),Z776,Z776⟩,⟨Z1737,Z5350,Z1737,Z1737⟩,⟨(R Z2589 u116 116),Z7113,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3439⟩,⟨⟨Z1155,Z4508,Z1155,Z1155⟩,⟨(R u101 Z1936 101),(R Z5493 u22 22),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2858,Z7348,Z2858,Z2858⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3716,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1173,Z4518,Z1173,Z1173⟩,⟨(R u37 Z1959 37),(R Z5500 u22 22),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u120 Z2894 120),(R (R Z7400 u16 16) u80 80),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u8 Z308 8),Z4056,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u91 Z1392 91),Z4668,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2257 108),Z5829,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R Z3075 u44 44),(R Z7493 u85 85),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u68 Z593 68),Z4212,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1546,Z5113,Z1546,Z1546⟩,⟨Z2398,(R Z6402 u85 85),Z2398,Z2398⟩,Z3259⟩,⟨⟨Z883,(R Z4368 u22 22),Z883,Z883⟩,⟨Z1762,Z5376,Z1762,Z1762⟩,⟨Z2594,Z7127,Z2594,Z2594⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u8 Z1218 8),Z4556,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u101 Z1998 101),Z5545,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2929 57),(R (R (R Z7421 u16 16) u80 80) u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z437 65),Z4094,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1424 91),Z4708,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2273 108),(R Z6118 u85 85),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z3144 121),Z7649,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z656,Z4258,Z656,Z656⟩,⟨(R u27 Z1571 27),Z5175,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2435,Z6516,Z2435,Z2435⟩,(R u120 Z3292 120)⟩,⟨⟨Z933,Z4402,Z933,Z933⟩,⟨(R u52 Z1821 52),(R Z5428 u22 22),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2657 52),(R (R Z7188 u16 16) u80 80),(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3825,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4592,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2112,Z5671,Z2112,Z2112⟩,⟨(R u121 Z2945 121),(R (R Z7441 u16 16) u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z488,(R Z4130 u22 22),Z488,Z488⟩,⟨(R Z1498 u85 85),Z5066,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u101 Z2320 101),Z6248,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3183,Z7742,Z3183,Z3183⟩⟩,⟨⟨(R u6 Z689 6),Z4290,(R u6 Z689 6),(R u6 Z689 6)⟩,⟨Z1628,(R Z5221 u22 22),Z1628,Z1628⟩,⟨(R u108 Z2478 108),Z7052,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3313⟩,⟨⟨Z989,Z4440,Z989,Z989⟩,⟨(R u101 Z1890 101),(R Z5458 u22 22),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2748 u85 85),(R Z7218 u85 85),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3602⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3873,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u27 Z1369 27),Z4628,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2188,Z5767,Z2188,Z2188⟩,⟨(R u121 Z2977 121),(R (R Z7462 u16 16) u80 80),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4164,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1529,(R Z5089 u22 22),Z1529,Z1529⟩,⟨Z2371,(R (R Z6320 u16 16) u80 80),Z2371,Z2371⟩,Z3203⟩,⟨⟨(R Z749 u16 16),(R Z4328 u22 22),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1658 u80 80),Z5328,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u52 Z2557 52),(R (R Z7081 u16 16) u80 80),(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3382⟩,⟨⟨Z1134,Z4478,Z1134,Z1134⟩,⟨(R u37 Z1908 37),(R Z5478 u22 22),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2806,(R (R Z7301 u16 16) u80 80),Z2806,Z2806⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3724,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1193,Z4526,Z1193,Z1193⟩,⟨(R u37 Z1970 37),Z5510,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 Z2901 120),(R (R Z7405 u16 16) u80 80),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R Z348 u72 72),(R Z4064 u22 22),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u27 Z1396 27),Z4676,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2261 108),Z5850,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R Z3100 u116 116),Z7522,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z4220,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨Z1550,Z5152,Z1550,Z1550⟩,⟨Z2411,(R Z6432 u85 85),Z2411,Z2411⟩,Z3264⟩,⟨⟨Z910,Z4378,Z910,Z910⟩,⟨Z1786,Z5383,Z1786,Z1786⟩,⟨(R u52 Z2604 52),Z7134,(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3810,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u120 Z1234 120),Z4566,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u8 Z2029 8),Z5550,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R u121 Z2933 121),(R (R Z7425 u16 16) u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z459,Z4102,Z459,Z459⟩,⟨(R u91 Z1428 91),Z4728,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2278 37),Z6130,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3158,Z7664,Z3158,Z3158⟩⟩,⟨⟨Z666,Z4266,Z666,Z666⟩,⟨(R u91 Z1585 91),Z5181,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2449,Z6584,Z2449,Z2449⟩,Z3297⟩,⟨⟨(R u27 Z941 27),Z4414,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u68 Z1848 68),(R Z5432 u22 22),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u52 Z2667 52),(R (R Z7192 u16 16) u80 80),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3837,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1329,Z4600,Z1329,Z1329⟩,⟨(R Z2140 u44 44),Z5732,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2949 57),(R (R Z7445 u16 16) u80 80),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z499,Z4138,Z499,Z499⟩,⟨Z1503,Z5072,Z1503,Z1503⟩,⟨Z2333,(R (R Z6294 u16 16) u80 80),Z2333,Z2333⟩,⟨Z3188,Z7771,Z3188,Z3188⟩⟩,⟨⟨Z704,Z4302,Z704,Z704⟩,⟨(R Z1632 u16 16),(R Z5315 u22 22),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u57 Z2493 57),Z7067,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3326⟩,⟨⟨(R u68 Z1018 68),Z4448,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u101 Z1894 101),(R Z5463 u22 22),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R Z2776 u22 22) u56 56),Z7238,(R (R Z2776 u22 22) u56 56),(R (R Z2776 u22 22) u56 56)⟩,Z3616⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3878,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨(R u91 Z1379 91),Z4640,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2197 108),Z5773,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2981 121),(R (R Z7467 u16 16) u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4178,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1534,(R Z5093 u22 22),Z1534,Z1534⟩,⟨Z2378,(R (R Z6332 u16 16) u80 80),Z2378,Z2378⟩,Z3207⟩,⟨⟨Z768,(R Z4340 u22 22),Z768,Z768⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5334,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2574,Z7092,Z2574,Z2574⟩,Z3415⟩,⟨⟨(R (R Z1144 u70 70) u85 85),Z4486,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u37 (R u6 Z1912 6) 37),(R Z5483 u22 22),(R u37 (R u6 Z1912 6) 37),(R u37 (R u6 Z1912 6) 37)⟩,⟨(R Z2830 u56 56),(R (R Z7306 u16 16) u80 80),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3749,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1197 u85 85),Z4534,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1974 37),Z5519,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 (R Z2908 u116 116) 120),(R (R Z7410 u16 16) u80 80),(R u120 (R Z2908 u116 116) 120),(R u120 (R Z2908 u116 116) 120)⟩⟩,⟨⟨(R u8 (R u6 Z356 6) 8),Z4076,(R u8 (R u6 Z356 6) 8),(R u8 (R u6 Z356 6) 8)⟩,⟨(R u27 Z1400 27),Z4688,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2265 108),Z5860,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z3112 57),(R Z7575 u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z634,Z4232,Z634,Z634⟩,⟨(R u27 Z1554 27),Z5160,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2418,Z6454,Z2418,Z2418⟩,Z3270⟩,⟨⟨Z920,Z4386,Z920,Z920⟩,⟨Z1801,Z5405,Z1801,Z1801⟩,⟨(R Z2644 u116 116),Z7158,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3517⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3816,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u120 Z1242 120),Z4578,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u120 Z2054 120),Z5574,(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨(R u121 Z2937 121),(R (R Z7431 u16 16) u80 80),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z475,Z4114,Z475,Z475⟩,⟨Z1455,Z4938,Z1455,Z1455⟩,⟨(R u37 Z2291 37),Z6162,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3172,Z7677,Z3172,Z3172⟩⟩,⟨⟨Z671,Z4274,Z671,Z671⟩,⟨(R u91 Z1592 91),(R Z5193 u22 22),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u108 Z2462 108),Z6626,(R u108 Z2462 108),(R u108 Z2462 108)⟩,(R u120 Z3301 120)⟩,⟨⟨(R u91 Z967 91),Z4422,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u68 Z1857 68),(R Z5443 u22 22),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2700,(R (R Z7197 u16 16) u80 80),Z2700,Z2700⟩,Z3575⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3859,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1350,Z4612,Z1350,Z1350⟩,⟨(R u108 Z2154 108),Z5741,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2953 57),(R (R Z7451 u16 16) u80 80),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z506,Z4148,Z506,Z506⟩,⟨Z1510,Z5079,Z1510,Z1510⟩,⟨Z2346,(R (R Z6302 u16 16) u80 80),Z2346,Z2346⟩,⟨Z3195,Z7806,Z3195,Z3195⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z4310,(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨Z1643,(R Z5319 u22 22),Z1643,Z1643⟩,⟨Z2537,(R (R Z7071 u16 16) u80 80),Z2537,Z2537⟩,Z3339⟩,⟨⟨(R u68 Z1029 68),Z4460,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u101 Z1898 101),(R Z5467 u22 22),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2780 120),Z7263,(R u120 Z2780 120),(R u120 Z2780 120)⟩,Z3633⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3882,(R (R u68 Z190 68) u72 72),(R (R u68 Z190 68) u72 72)⟩,⟨(R u91 Z1383 91),Z4648,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2222,Z5780,Z2222,Z2222⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7478 u16 16) u80 80),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4186,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1538,(R Z5097 u22 22),Z1538,Z1538⟩,⟨Z2382,(R (R Z6340 u16 16) u80 80),Z2382,Z2382⟩,Z3211⟩,⟨⟨(R Z773 u80 80),(R Z4348 u22 22),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1726,Z5339,Z1726,Z1726⟩,⟨Z2586,(R Z7105 u85 85),Z2586,Z2586⟩,Z3433⟩,⟨⟨Z1148,Z4502,Z1148,Z1148⟩,⟨(R u101 Z1932 101),(R Z5489 u22 22),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u120 Z2837 120),Z7338,(R u120 Z2837 120),(R u120 Z2837 120)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1201,Z4546,Z1201,Z1201⟩,⟨(R u101 Z1988 101),Z5536,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u57 Z2915 57),(R (R (R Z7415 u16 16) u80 80) u85 85),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R (R u8 (R Z378 u4 4) 8) u16 16),Z4086,(R (R u8 (R Z378 u4 4) 8) u16 16),(R (R u8 (R Z378 u4 4) 8) u16 16)⟩,⟨(R u27 Z1404 27),Z4700,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2269 108),Z5872,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3137 121),(R Z7607 u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4248,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1564 27),Z5170,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2431,Z6472,Z2431,Z2431⟩,Z3277⟩,⟨⟨Z929,Z4394,Z929,Z929⟩,⟨Z1815,(R Z5421 u22 22),Z1815,Z1815⟩,⟨(R u52 Z2650 52),Z7171,(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3821,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4586,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2093 121),Z5579,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2941 121),(R (R Z7435 u16 16) u80 80),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z482,Z4122,Z482,Z482⟩,⟨Z1483,Z5003,Z1483,Z1483⟩,⟨(R u101 Z2311 101),Z6194,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3179,Z7695,Z3179,Z3179⟩⟩,⟨⟨(R u6 Z679 6),Z4282,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1606,(R Z5215 u22 22),Z1606,Z1606⟩,⟨Z2469,(R (R Z7038 u16 16) u80 80),Z2469,Z2469⟩,Z3306⟩,⟨⟨(R u91 Z977 91),Z4432,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1880 37),(R Z5451 u22 22),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 Z2716 37),Z7205,(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3863,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1356,Z4620,Z1356,Z1356⟩,⟨(R u108 Z2158 108),Z5752,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2973 121),(R (R Z7456 u16 16) u80 80),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z510,Z4156,Z510,Z510⟩,⟨Z1519,Z5085,Z1519,Z1519⟩,⟨Z2353,(R (R Z6310 u16 16) u80 80),Z2353,Z2353⟩,Z3199⟩,⟨⟨Z724,(R Z4320 u22 22),Z724,Z724⟩,⟨Z1654,(R Z5324 u22 22),Z1654,Z1654⟩,⟨Z2548,(R (R Z7076 u16 16) u80 80),Z2548,Z2548⟩,Z3375⟩,⟨⟨(R (R Z1065 u5 5) u22 22),Z4468,(R (R Z1065 u5 5) u22 22),(R (R Z1065 u5 5) u22 22)⟩,⟨(R u101 Z1903 101),(R Z5472 u22 22),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u120 Z2792 120),(R (R Z7296 u16 16) u80 80),(R u120 Z2792 120),(R u120 Z2792 120)⟩,Z3641⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3951,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1388 91),Z4656,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2253 108),Z5796,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7486 u16 16) u80 80),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4194 u22 22),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1542,Z5104,Z1542,Z1542⟩,⟨Z2388,Z6354,Z2388,Z2388⟩,Z3234⟩,⟨⟨(R u1 Z836 1),(R Z4360 u22 22),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1750,Z5361,Z1750,Z1750⟩,⟨(R Z2590 u116 116),Z7115,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3441⟩,⟨⟨Z1158,Z4510,Z1158,Z1158⟩,⟨(R u101 Z1937 101),(R Z5494 u22 22),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u120 Z2887 120),Z7352,(R u120 Z2887 120),(R u120 Z2887 120)⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3718,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1180,Z4520,Z1180,Z1180⟩,⟨(R u37 Z1960 37),(R Z5506 u22 22),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u120 Z2895 120),(R (R Z7401 u16 16) u80 80),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R Z326 u5 5),Z4058,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u91 Z1393 91),Z4670,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2258 108),Z5840,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u108 Z3090 108),Z7502,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u108 Z595 108),Z4214,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1547,Z5116,Z1547,Z1547⟩,⟨Z2401,(R Z6406 u85 85),Z2401,Z2401⟩,Z3260⟩,⟨⟨Z898,Z4370,Z898,Z898⟩,⟨Z1763,Z5377,Z1763,Z1763⟩,⟨(R u52 Z2597 52),Z7128,(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3764,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1223 u22 22) u56 56),Z4560,(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨(R u101 Z1999 101),Z5546,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2930 121),(R (R (R Z7422 u16 16) u80 80) u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4096,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1425 91),Z4722,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2274 108),Z6122,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z3149 121),Z7650,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z657,Z4260,Z657,Z657⟩,⟨(R u27 Z1572 27),Z5177,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2437,Z6552,Z2437,Z2437⟩,Z3293⟩,⟨⟨Z934,Z4404,Z934,Z934⟩,⟨(R u52 Z1824 52),(R Z5429 u22 22),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2661 52),(R (R (R Z7189 u16 16) u80 80) u85 85),(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1307,Z4594,Z1307,Z1307⟩,⟨Z2117,Z5714,Z2117,Z2117⟩,⟨Z2946,(R (R Z7442 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z495,(R Z4132 u22 22),Z495,Z495⟩,⟨(R Z1499 u85 85),Z5067,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u101 Z2322 101),Z6254,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3184,Z7746,Z3184,Z3184⟩⟩,⟨⟨(R u6 Z691 6),Z4292,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨(R Z1629 u16 16),Z5276,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2485 u80 80),(R (R Z7053 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3317⟩,⟨⟨(R u52 Z1002 52),Z4442,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u101 Z1891 101),(R Z5459 u22 22),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2753,Z7228,Z2753,Z2753⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3874,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨(R u27 Z1372 27),Z4630,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2193 u44 44),Z5769,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2978 121),(R (R Z7463 u16 16) u80 80),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4166,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1530,(R Z5090 u22 22),Z1530,Z1530⟩,⟨Z2374,(R (R Z6325 u16 16) u80 80),Z2374,Z2374⟩,Z3204⟩,⟨⟨Z761,(R Z4332 u22 22),Z761,Z761⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5329,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2560,Z7084,Z2560,Z2560⟩,Z3384⟩,⟨⟨Z1136,Z4480,Z1136,Z1136⟩,⟨(R u37 (R u6 Z1909 6) 37),(R Z5479 u22 22),(R u37 (R u6 Z1909 6) 37),(R u37 (R u6 Z1909 6) 37)⟩,⟨Z2824,(R (R Z7302 u16 16) u80 80),Z2824,Z2824⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3742,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1194,Z4528,Z1194,Z1194⟩,⟨(R u37 Z1971 37),Z5511,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 Z2905 120),(R (R Z7406 u16 16) u80 80),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R Z349 u72 72),Z4068,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u27 Z1397 27),Z4682,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2262 108),Z5851,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3105,Z7523,Z3105,Z3105⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z4226,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨Z1551,Z5154,Z1551,Z1551⟩,⟨Z2414,(R Z6438 u85 85),Z2414,Z2414⟩,Z3265⟩,⟨⟨Z911,Z4380,Z911,Z911⟩,⟨Z1787,Z5388,Z1787,Z1787⟩,⟨Z2639,Z7135,Z2639,Z2639⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3811,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u120 Z1236 120),Z4568,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R Z2032 u56 56),Z5566,(R Z2032 u56 56),(R Z2032 u56 56)⟩,⟨(R u121 Z2934 121),(R (R Z7426 u16 16) u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z465,Z4104,Z465,Z465⟩,⟨(R u91 Z1429 91),Z4730,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2285 37),Z6134,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3160,Z7665,Z3160,Z3160⟩⟩,⟨⟨Z668,Z4268,Z668,Z668⟩,⟨(R u91 Z1586 91),Z5184,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2458 u16 16) u44 44),Z6590,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,(R u120 Z3298 120)⟩,⟨⟨(R u27 Z945 27),Z4416,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u68 Z1851 68),(R Z5433 u22 22),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R u52 Z2668 52) u56 56),(R (R Z7193 u16 16) u80 80),(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3841,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1330,Z4602,Z1330,Z1330⟩,⟨(R Z2141 u44 44),Z5735,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2950 57),(R (R Z7447 u16 16) u80 80),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z501,Z4140,Z501,Z501⟩,⟨Z1504,(R Z5073 u22 22),Z1504,Z1504⟩,⟨Z2341,(R (R Z6296 u16 16) u80 80),Z2341,Z2341⟩,⟨Z3192,Z7773,Z3192,Z3192⟩⟩,⟨⟨Z707,Z4304,Z707,Z707⟩,⟨Z1634,(R Z5316 u22 22),Z1634,Z1634⟩,⟨(R u121 Z2516 121),(R (R Z7068 u16 16) u80 80),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3331⟩,⟨⟨(R u68 Z1021 68),Z4450,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u101 Z1895 101),(R Z5464 u22 22),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2777 u22 22) u56 56),Z7251,(R (R Z2777 u22 22) u56 56),(R (R Z2777 u22 22) u56 56)⟩,Z3619⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3879,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u91 Z1380 91),Z4642,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2201 108),Z5774,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2982 121),(R (R Z7474 u16 16) u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4180,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1535,(R Z5094 u22 22),Z1535,Z1535⟩,⟨Z2379,(R (R Z6337 u16 16) u80 80),Z2379,Z2379⟩,Z3208⟩,⟨⟨Z770,(R Z4342 u22 22),Z770,Z770⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5335,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2577,Z7093,Z2577,Z2577⟩,Z3417⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z4488,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u37 Z1913 37),(R Z5485 u22 22),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R Z2831 u56 56),Z7319,(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3750,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1198 u85 85),Z4536,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1985 101),Z5521,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u120 Z2909 120),(R (R (R Z7411 u16 16) u80 80) u85 85),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u8 (R u6 Z357 6) 8),Z4078,(R u8 (R u6 Z357 6) 8),(R u8 (R u6 Z357 6) 8)⟩,⟨(R u27 Z1401 27),Z4690,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2266 108),Z5861,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z3118 57),(R Z7588 u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z639 u5 5),Z4242,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1558 27),Z5162,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2427,Z6458,Z2427,Z2427⟩,Z3271⟩,⟨⟨Z922,Z4388,Z922,Z922⟩,⟨Z1811,Z5409,Z1811,Z1811⟩,⟨(R Z2645 u116 116),Z7161,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3519⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3817,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u120 Z1245 120),Z4580,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R Z2059 u72 72),Z5575,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨(R u121 Z2938 121),(R (R Z7432 u16 16) u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z478,Z4116,Z478,Z478⟩,⟨Z1467,(R Z4960 u22 22),Z1467,Z1467⟩,⟨(R u101 Z2304 101),Z6166,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3173,Z7685,Z3173,Z3173⟩⟩,⟨⟨(R u6 Z676 6),Z4276,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨(R u91 Z1596 91),(R Z5212 u22 22),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2463,Z6680,Z2463,Z2463⟩,Z3303⟩,⟨⟨(R u91 Z970 91),Z4424,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u108 (R u68 Z1859 68) 108),(R Z5444 u22 22),(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨(R u37 Z2703 37),(R (R Z7199 u16 16) u80 80),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3578⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3860,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1351,Z4614,Z1351,Z1351⟩,⟨(R u108 Z2155 108),Z5745,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2954 57),(R (R Z7452 u16 16) u80 80),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z507,Z4150,Z507,Z507⟩,⟨Z1512,Z5081,Z1512,Z1512⟩,⟨Z2348,(R (R Z6304 u16 16) u80 80),Z2348,Z2348⟩,⟨Z3196,Z7810,Z3196,Z3196⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z4312,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨Z1647,(R Z5320 u22 22),Z1647,Z1647⟩,⟨Z2541,(R (R Z7072 u16 16) u80 80),Z2541,Z2541⟩,Z3341⟩,⟨⟨(R u68 Z1032 68),Z4462,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u101 Z1899 101),(R Z5468 u22 22),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 Z2781 120),(R (R Z7293 u16 16) u80 80),(R u120 Z2781 120),(R u120 Z2781 120)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z191 68),Z3883,(R u68 Z191 68),(R u68 Z191 68)⟩,⟨(R u91 Z1384 91),Z4650,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2250 108),Z5782,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7480 u16 16) u80 80),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4188,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1539,(R Z5099 u22 22),Z1539,Z1539⟩,⟨Z2383,(R (R Z6342 u16 16) u80 80),Z2383,Z2383⟩,Z3219⟩,⟨⟨(R Z774 u80 80),(R Z4350 u22 22),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1734,Z5340,Z1734,Z1734⟩,⟨Z2587,Z7108,Z2587,Z2587⟩,Z3434⟩,⟨⟨Z1151,Z4504,Z1151,Z1151⟩,⟨(R u101 Z1933 101),(R Z5491 u22 22),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u120 Z2839 120),Z7341,(R u120 Z2839 120),(R u120 Z2839 120)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1206,Z4548,Z1206,Z1206⟩,⟨(R u101 Z1995 101),Z5537,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2917 57),(R (R (R Z7417 u16 16) u80 80) u85 85),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z406,Z4088,Z406,Z406⟩,⟨(R u91 Z1421 91),Z4702,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2270 108),(R (R Z6110 u16 16) u80 80),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z3138 121),(R Z7610 u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z645,Z4250,Z645,Z645⟩,⟨(R u27 Z1565 27),Z5171,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2432,Z6482,Z2432,Z2432⟩,Z3280⟩,⟨⟨Z930,Z4396,Z930,Z930⟩,⟨Z1817,(R Z5424 u22 22),Z1817,Z1817⟩,⟨(R u52 Z2651 52),(R (R Z7173 u16 16) u80 80),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3536⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3822,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4587,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2100 121),Z5580,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2942 121),(R (R Z7436 u16 16) u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z483,Z4124,Z483,Z483⟩,⟨(R Z1494 u85 85),Z5020,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u101 Z2313 101),Z6196,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3180,Z7696,Z3180,Z3180⟩⟩,⟨⟨(R u6 Z680 6),Z4284,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1619,(R Z5216 u22 22),Z1619,Z1619⟩,⟨(R u108 Z2472 108),Z7043,(R u108 Z2472 108),(R u108 Z2472 108)⟩,(R u120 Z3307 120)⟩,⟨⟨(R u91 Z980 91),Z4434,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1885 37),(R Z5452 u22 22),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2729 101),Z7206,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3864,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1357,Z4622,Z1357,Z1357⟩,⟨Z2162,Z5754,Z2162,Z2162⟩,⟨(R u121 Z2974 121),(R (R Z7458 u16 16) u80 80),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z511,Z4158,Z511,Z511⟩,⟨(R Z1521 u22 22),Z5086,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2354,(R (R Z6312 u16 16) u80 80),Z2354,Z2354⟩,Z3200⟩,⟨⟨Z739,(R Z4322 u22 22),Z739,Z739⟩,⟨(R Z1655 u80 80),(R Z5325 u22 22),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2551,(R (R Z7077 u16 16) u80 80),Z2551,Z2551⟩,Z3376⟩,⟨⟨(R (R Z1066 u5 5) u22 22),Z4470,(R (R Z1066 u5 5) u22 22),(R (R Z1066 u5 5) u22 22)⟩,⟨(R u101 Z1904 101),(R Z5473 u22 22),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u120 Z2794 120),(R (R Z7297 u16 16) u80 80),(R u120 Z2794 120),(R u120 Z2794 120)⟩,Z3642⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3963,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1389 91),Z4662,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2254 108),Z5805,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7487 u16 16) u80 80),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R Z4196 u22 22),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1543,Z5106,Z1543,Z1543⟩,⟨Z2389,Z6362,Z2389,Z2389⟩,Z3239⟩,⟨⟨(R u65 Z859 65),(R Z4362 u22 22),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1759,Z5366,Z1759,Z1759⟩,⟨(R Z2591 u116 116),Z7116,(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3446⟩,⟨⟨Z1161,Z4512,Z1161,Z1161⟩,⟨(R u101 Z1939 101),(R Z5496 u22 22),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u120 Z2888 120),Z7396,(R u120 Z2888 120),(R u120 Z2888 120)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3719,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1182,Z4522,Z1182,Z1182⟩,⟨(R u37 Z1961 37),(R Z5507 u22 22),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u120 Z2899 120),(R (R Z7402 u16 16) u80 80),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z346,Z4060,Z346,Z346⟩,⟨Z1394,Z4672,Z1394,Z1394⟩,⟨(R u108 Z2259 108),Z5841,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u108 Z3094 108),Z7512,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z4216,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨Z1548,Z5139,Z1548,Z1548⟩,⟨Z2403,(R Z6414 u85 85),Z2403,Z2403⟩,Z3262⟩,⟨⟨(R Z906 u22 22),Z4372,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1765,Z5379,Z1765,Z1765⟩,⟨(R u52 Z2598 52),Z7129,(R u52 Z2598 52),(R u52 Z2598 52)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3783,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u120 Z1231 120),Z4562,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u101 Z2000 101),Z5548,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2931 121),(R (R Z7423 u16 16) u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4098,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1426 91),Z4724,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2275 108),Z6126,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z3150 121),Z7651,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z660,Z4262,Z660,Z660⟩,⟨(R u91 Z1580 91),Z5178,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2438,Z6562,Z2438,Z2438⟩,Z3294⟩,⟨⟨Z935,Z4410,Z935,Z935⟩,⟨(R u52 Z1830 52),(R Z5430 u22 22),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2662 52),(R (R Z7190 u16 16) u80 80),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3833,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1321,Z4596,Z1321,Z1321⟩,⟨Z2135,Z5715,Z2135,Z2135⟩,⟨(R u57 Z2947 57),(R (R Z7443 u16 16) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z497,Z4134,Z497,Z497⟩,⟨Z1500,Z5070,Z1500,Z1500⟩,⟨Z2329,Z6276,Z2329,Z2329⟩,⟨Z3186,Z7756,Z3186,Z3186⟩⟩,⟨⟨(R Z694 u16 16),Z4294,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1630 u16 16),Z5302,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2488,Z7058,Z2488,Z2488⟩,Z3321⟩,⟨⟨(R Z1010 u4 4),Z4444,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u101 Z1892 101),(R Z5461 u22 22),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2774 u56 56),Z7232,(R Z2774 u56 56),(R Z2774 u56 56)⟩,Z3614⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3875,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨(R u27 Z1377 27),Z4632,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2194 u44 44),Z5771,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2979 121),(R (R Z7465 u16 16) u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4168,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1531,(R Z5091 u22 22),Z1531,Z1531⟩,⟨Z2376,(R (R Z6326 u16 16) u80 80),Z2376,Z2376⟩,Z3205⟩,⟨⟨Z764,(R Z4334 u22 22),Z764,Z764⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5330,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2566,Z7085,Z2566,Z2566⟩,Z3394⟩,⟨⟨Z1139,Z4482,Z1139,Z1139⟩,⟨(R u37 Z1910 37),(R Z5480 u22 22),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R Z2827 u56 56),(R (R Z7304 u16 16) u80 80),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3746,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1195 u85 85),Z4530,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1972 37),Z5515,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 (R Z2906 u116 116) 120),(R (R Z7408 u16 16) u80 80),(R u120 (R Z2906 u116 116) 120),(R u120 (R Z2906 u116 116) 120)⟩⟩,⟨⟨(R Z350 u72 72),Z4070,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u27 Z1398 27),Z4684,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2263 108),Z5852,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z3106 57),Z7525,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z618,Z4228,Z618,Z618⟩,⟨Z1552,Z5156,Z1552,Z1552⟩,⟨Z2415,(R Z6442 u85 85),Z2415,Z2415⟩,Z3267⟩,⟨⟨Z913,Z4382,Z913,Z913⟩,⟨Z1788,Z5401,Z1788,Z1788⟩,⟨(R Z2641 u116 116),Z7142,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3813,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1238,Z4570,Z1238,Z1238⟩,⟨(R u120 Z2049 120),Z5567,(R u120 Z2049 120),(R u120 Z2049 120)⟩,⟨(R u121 Z2935 121),(R (R Z7428 u16 16) u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z471,Z4110,Z471,Z471⟩,⟨(R u91 Z1430 91),Z4732,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u37 Z2287 37),Z6138,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3161,Z7666,Z3161,Z3161⟩⟩,⟨⟨Z669,Z4270,Z669,Z669⟩,⟨(R u91 Z1590 91),Z5185,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2460 u16 16) u44 44),Z6598,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,(R u120 Z3299 120)⟩,⟨⟨(R u27 Z954 27),Z4418,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u108 (R u68 Z1853 68) 108),(R Z5440 u22 22),(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨(R (R u52 Z2670 52) u56 56),(R (R Z7194 u16 16) u80 80),(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3854,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1331,Z4604,Z1331,Z1331⟩,⟨(R u108 Z2144 108),Z5736,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2951 57),(R (R Z7448 u16 16) u80 80),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z504,Z4144,Z504,Z504⟩,⟨Z1506,Z5074,Z1506,Z1506⟩,⟨Z2342,(R (R (R Z6298 u16 16) u80 80) u85 85),Z2342,Z2342⟩,⟨Z3193,Z7774,Z3193,Z3193⟩⟩,⟨⟨Z716,Z4306,Z716,Z716⟩,⟨Z1636,(R Z5317 u22 22),Z1636,Z1636⟩,⟨(R u121 Z2525 121),(R (R (R Z7069 u16 16) u80 80) u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3333⟩,⟨⟨Z1026,Z4452,Z1026,Z1026⟩,⟨(R u101 Z1896 101),(R Z5465 u22 22),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2778 u22 22),Z7254,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3620⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u72 72),Z3880,(R (R u68 Z188 68) u72 72),(R (R u68 Z188 68) u72 72)⟩,⟨(R u91 Z1381 91),Z4644,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2203 108),Z5776,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z2998,(R (R Z7476 u16 16) u80 80),Z2998,Z2998⟩⟩,⟨⟨(R u91 Z550 91),Z4182,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1536,(R Z5095 u22 22),Z1536,Z1536⟩,⟨Z2380,(R (R Z6338 u16 16) u80 80),Z2380,Z2380⟩,Z3209⟩,⟨⟨(R Z771 u80 80),(R Z4344 u22 22),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5337,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2584,(R Z7098 u85 85),Z2584,Z2584⟩,Z3418⟩,⟨⟨(R (R Z1146 u70 70) u85 85),Z4490,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u37 (R u6 Z1914 6) 37),(R Z5487 u22 22),(R u37 (R u6 Z1914 6) 37),(R u37 (R u6 Z1914 6) 37)⟩,⟨(R u120 Z2833 120),(R Z7324 u85 85),(R u120 Z2833 120),(R u120 Z2833 120)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3752,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1199,Z4542,Z1199,Z1199⟩,⟨(R u101 Z1986 101),Z5529,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u120 (R Z2910 u116 116) 120),(R (R (R Z7413 u16 16) u80 80) u85 85),(R u120 (R Z2910 u116 116) 120),(R u120 (R Z2910 u116 116) 120)⟩⟩,⟨⟨(R u8 Z363 8),Z4080,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u27 Z1402 27),Z4692,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2267 108),Z5862,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3132 121),(R Z7595 u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4244,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1559 27),Z5163,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2429,Z6462,Z2429,Z2429⟩,Z3274⟩,⟨⟨Z924,Z4390,Z924,Z924⟩,⟨Z1813,Z5415,Z1813,Z1813⟩,⟨Z2646,Z7162,Z2646,Z2646⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3818,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1248 u72 72),Z4582,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u57 Z2067 57),Z5576,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2939 121),(R (R Z7433 u16 16) u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z480,Z4118,Z480,Z480⟩,⟨Z1469,(R Z4963 u22 22),Z1469,Z1469⟩,⟨(R u101 Z2307 101),(R (R Z6174 u16 16) u80 80),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3174,Z7688,Z3174,Z3174⟩⟩,⟨⟨Z677,Z4278,Z677,Z677⟩,⟨(R u91 Z1597 91),(R Z5213 u22 22),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u108 Z2466 108),Z6684,(R u108 Z2466 108),(R u108 Z2466 108)⟩,(R u120 Z3304 120)⟩,⟨⟨(R u91 Z971 91),Z4426,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 (R u68 Z1862 68) 108),(R Z5445 u22 22),(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,⟨(R u37 Z2710 37),(R (R Z7200 u16 16) u80 80),(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3579⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3861,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1354,Z4616,Z1354,Z1354⟩,⟨(R u108 Z2156 108),Z5750,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 Z2955 57),(R (R Z7453 u16 16) u80 80),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z508,Z4152,Z508,Z508⟩,⟨Z1513,Z5082,Z1513,Z1513⟩,⟨Z2350,(R (R Z6306 u16 16) u80 80),Z2350,Z2350⟩,Z3197⟩,⟨⟨(R Z722 u70 70),(R Z4316 u22 22),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1650,(R Z5321 u22 22),Z1650,Z1650⟩,⟨(R u52 Z2544 52),(R (R Z7073 u16 16) u80 80),(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3372⟩,⟨⟨(R Z1037 u116 116),Z4464,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1901 101),(R Z5470 u22 22),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2790 120),(R (R (R Z7294 u16 16) u80 80) u85 85),(R u120 Z2790 120),(R u120 Z2790 120)⟩,Z3637⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u72 72),Z3885,(R (R u68 Z192 68) u72 72),(R (R u68 Z192 68) u72 72)⟩,⟨(R u91 Z1385 91),Z4652,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2251 108),Z5787,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7481 u16 16) u80 80),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z565,Z4190,Z565,Z565⟩,⟨Z1540,(R Z5100 u22 22),Z1540,Z1540⟩,⟨Z2385,(R (R Z6344 u16 16) u80 80),Z2385,Z2385⟩,Z3232⟩,⟨⟨(R Z775 u80 80),(R Z4352 u22 22),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1735,Z5341,Z1735,Z1735⟩,⟨(R Z2588 u116 116),Z7112,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3437⟩,⟨⟨Z1152,Z4506,Z1152,Z1152⟩,⟨(R u101 Z1934 101),(R Z5492 u22 22),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u120 Z2841 120),Z7343,(R u120 Z2841 120),(R u120 Z2841 120)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3759,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u8 Z1207 8),Z4550,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 Z1996 101),Z5540,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2918 57),(R (R (R Z7418 u16 16) u80 80) u85 85),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z411 1),Z4090,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1422 91),Z4704,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2271 108),(R (R Z6112 u16 16) u80 80),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3142 121),Z7643,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z647,Z4252,Z647,Z647⟩,⟨(R u27 Z1566 27),Z5172,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2433,Z6486,Z2433,Z2433⟩,Z3283⟩,⟨⟨Z931,Z4398,Z931,Z931⟩,⟨Z1818,(R Z5425 u22 22),Z1818,Z1818⟩,⟨(R u52 Z2655 52),Z7178,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3539⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3823,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4588,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2106 121),Z5599,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2943 121),(R (R Z7438 u16 16) u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z484,Z4126,Z484,Z484⟩,⟨(R Z1495 u85 85),Z5057,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u101 Z2316 101),(R (R Z6234 u16 16) u80 80),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3181,Z7732,Z3181,Z3181⟩⟩,⟨⟨Z681,Z4286,Z681,Z681⟩,⟨Z1621,(R Z5217 u22 22),Z1621,Z1621⟩,⟨(R u108 Z2473 108),Z7050,(R u108 Z2473 108),(R u108 Z2473 108)⟩,(R u120 Z3308 120)⟩,⟨⟨(R u91 Z982 91),Z4436,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R Z1888 u5 5) 37),(R Z5454 u22 22),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨(R u101 Z2732 101),Z7209,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z1363 27),Z4624,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2168,Z5759,Z2168,Z2168⟩,⟨(R u121 Z2975 121),(R (R Z7459 u16 16) u80 80),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z512,Z4160,Z512,Z512⟩,⟨Z1527,Z5087,Z1527,Z1527⟩,⟨Z2367,(R (R Z6316 u16 16) u80 80),Z2367,Z2367⟩,Z3201⟩,⟨⟨(R Z745 u16 16),(R Z4324 u22 22),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1656 u80 80),(R Z5326 u22 22),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u52 Z2553 52),(R (R Z7079 u16 16) u80 80),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3378⟩,⟨⟨(R (R Z1067 u5 5) u22 22),Z4472,(R (R Z1067 u5 5) u22 22),(R (R Z1067 u5 5) u22 22)⟩,⟨(R u37 Z1906 37),(R Z5474 u22 22),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2797,(R (R Z7298 u16 16) u80 80),Z2797,Z2797⟩,Z3644⟩⟩,⟨⟨⟨(R (R u6 (R Z272 u5 5) 6) u22 22),Z4050,(R (R u6 (R Z272 u5 5) 6) u22 22),(R (R u6 (R Z272 u5 5) 6) u22 22)⟩,⟨(R u91 Z1390 91),Z4664,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2255 108),Z5809,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7488 u16 16) u80 80),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R (R Z590 u4 4) u16 16) u44 44),Z4204,(R (R (R Z590 u4 4) u16 16) u44 44),(R (R (R Z590 u4 4) u16 16) u44 44)⟩,⟨Z1544,Z5109,Z1544,Z1544⟩,⟨Z2392,Z6364,Z2392,Z2392⟩,Z3257⟩,⟨⟨(R u65 Z866 65),(R Z4364 u22 22),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1760,Z5370,Z1760,Z1760⟩,⟨Z2592,Z7117,Z2592,Z2592⟩,Z3447⟩,⟨⟨Z1163,Z4514,Z1163,Z1163⟩,⟨(R Z1957 u70 70),(R Z5497 u22 22),(R Z1957 u70 70),(R Z1957 u70 70)⟩,⟨(R u120 Z2889 120),(R (R (R Z7398 u16 16) u80 80) u85 85),(R u120 Z2889 120),(R u120 Z2889 120)⟩,Z3713⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31245 ok31245)
