import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1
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
private def s11675 : Store4 := (node (node (node (node (node (lf 155653) (lf 15101304993) (lf 990879885126008840) (lf 155653)) (node (lf 10537361549) (lf 3178765) (lf 87964151709710) (lf 10537361549)) (node (lf 15906218149) (lf 3424633) (lf 8117504229121800667168) (lf 15906218149)) (node (lf 876623) (lf 846775145632071692) (lf 876623) (lf 876623))) (node (node (lf 1155085) (lf 62129722712109) (lf 1062952873400696840) (lf 1155085)) (node (lf 1302559) (lf 3211553) (lf 936852081955274766) (lf 1302559)) (node (lf 93091568025198314593337380) (lf 810734804009386014) (lf 8707800041680603316260) (lf 93091568025198314593337380)) (node (lf 5436465167) (lf 882803943993278496) (lf 5436465167) (lf 5436465167))) (node (node (lf 114359947894924) (lf 8389566517) (lf 5903651734897633214476) (lf 114359947894924)) (node (lf 53330676293661) (lf 3440961) (lf 7674566195271317061658) (lf 53330676293661)) (node (lf 12416622745) (lf 864793392700719162) (lf 7674728343549600366652) (lf 12416622745)) (node (lf 1745093) (lf 936852088599216188) (lf 1745093) (lf 1745093))) (node (node (lf 85232590831888008332066826) (lf 16980549853) (lf 7231970430594467725324) (lf 85232590831888008332066826)) (node (lf 1507492) (lf 3277149) (lf 936833391197290522) (lf 1507492)) (node (lf 4362592315) (lf 8264979113515059462196) (lf 8707854109065387671632) (lf 4362592315)) (node (lf 9298167940976811344028) (lf 76972122275848) (lf 9298167940976811344028) (lf 9298167940976811344028)))) (node (node (node (lf 872488965) (lf 1941731) (lf 882795691481792520) (lf 872488965)) (node (lf 121506572230797) (lf 3293453) (lf 882795691481792526) (lf 121506572230797)) (node (lf 103915460010125) (lf 3219847) (lf 1062937480238186528) (lf 103915460010125)) (node (lf 1786060) (lf 98417028366350) (lf 1786060) (lf 1786060))) (node (node (lf 9887652997285959254020) (lf 1639378441600868396) (lf 1062957271447273480) (lf 9887652997285959254020)) (node (lf 52228882915343) (lf 3227941) (lf 990899676335603726) (lf 52228882915343)) (node (lf 12685058213) (lf 1134993977180651550) (lf 103360401735728) (lf 12685058213)) (node (lf 1513262256791076936) (lf 990890335050367008) (lf 1513262256791076936) (lf 1513262256791076936))) (node (node (lf 14228357272) (lf 2007253) (lf 7674566187574735667212) (lf 14228357272)) (node (lf 106113677893777) (lf 3195205) (lf 846761396367917082) (lf 106113677893777)) (node (lf 12685107355) (lf 105562780860480) (lf 936852082894962748) (lf 12685107355)) (node (lf 15034122392) (lf 936856486645727300) (lf 15034122392) (lf 15034122392))) (node (node (lf 1286173) (lf 139104127525053) (lf 7674728317161321299980) (lf 1286173)) (node (lf 33538393350181) (lf 3318163) (lf 846764694902800416) (lf 33538393350181)) (node (lf 11806208975238779568176) (lf 9298167921729048674362) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 12913153249393756454942) (lf 107756703039496) (lf 12913153249393756454942) (lf 12913153249393756454942)))) (node (node (node (lf 4630618117) (lf 1941701) (lf 103358119936008) (lf 4630618117)) (node (lf 14832378013) (lf 3244303) (lf 1062939679260966926) (lf 14832378013)) (node (lf 167130062790700) (lf 3383707) (lf 7674692301558441803812) (lf 167130062790700)) (node (lf 14027432077) (lf 12013256718) (lf 14027432077) (lf 14027432077))) (node (node (lf 112160656195725) (lf 202317723697232) (lf 120952588042248) (lf 112160656195725)) (node (lf 1310879) (lf 3309873) (lf 114355518177294) (lf 1310879)) (node (lf 1515699) (lf 94567664500780) (lf 107758448312368) (lf 1515699)) (node (lf 15034097868) (lf 936847139790258212) (lf 15034097868) (lf 15034097868))) (node (node (lf 2080579607) (lf 206716307161204) (lf 7674584201973245181964) (lf 2080579607)) (node (lf 8265006124671490523280) (lf 3342667) (lf 7674692296060883664922) (lf 8265006124671490523280)) (node (lf 68723839311931) (lf 9664593992) (lf 1062952873400975420) (lf 68723839311931)) (node (lf 14832853147) (lf 990906279244038224) (lf 14832853147) (lf 14832853147))) (node (node (lf 33537051025421) (lf 16913268928) (lf 8117504218126684389388) (lf 33537051025421)) (node (lf 59927477755949) (lf 3195245) (lf 87967238848544) (lf 59927477755949)) (node (lf 106115490054304) (lf 12012879880) (lf 106115490054304) (lf 106115490054304)) (node (lf 53332690051105) (lf 129749619949576) (lf 53332690051105) (lf 53332690051105)))) (node (node (node (lf 145140366778372) (lf 1099008066618687652) (lf 6308626440) (lf 145140366778372)) (node (lf 12684861581) (lf 3375385) (lf 120952453464078) (lf 12684861581)) (node (lf 483379) (lf 837755302262030364) (lf 8117450188125295378468) (lf 483379)) (node (lf 15906611405) (lf 846775146571595802) (lf 15906611405) (lf 15906611405))) (node (node (lf 148439304364042) (lf 1859763) (lf 882782497342078988) (lf 148439304364042)) (node (lf 35736342749209) (lf 3359035) (lf 6051252716781923729434) (lf 35736342749209)) (node (lf 8120639541) (lf 864790094165835828) (lf 1062963868517138480) (lf 8120639541)) (node (lf 1744981) (lf 114361222430768) (lf 1744981) (lf 1744981))) (node (node (lf 1319065) (lf 2072701) (lf 936825693676109836) (lf 1319065)) (node (lf 1315075282931302404) (lf 3293521) (lf 8117450182627737239578) (lf 1315075282931302404)) (node (lf 139101174472885) (lf 1135030261064368224) (lf 990899676470018116) (lf 139101174472885)) (node (lf 12839492374438441861148) (lf 720652908340805640) (lf 12839492374438441861148) (lf 12839492374438441861148))) (node (node (lf 51131384602653) (lf 3178761) (lf 720660604922314766) (lf 51131384602653)) (node (lf 59926403915789) (lf 3441009) (lf 7674728328156437577760) (lf 59926403915789)) (node (lf 1459212463387459588) (lf 129754385448968) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1843421) (lf 738678302235164680) (lf 1843421) (lf 1843421))))) (node (node (node (node (lf 286725) (lf 1843409) (lf 87967238717448) (lf 286725)) (node (lf 12684861595) (lf 3195149) (lf 882793492458504206) (lf 12684861595)) (node (lf 12684992653) (lf 3449251) (lf 936836689732173856) (lf 12684992653)) (node (lf 876635) (lf 936847138179645452) (lf 876635) (lf 876635))) (node (node (lf 1206980094170578948) (lf 68726792478765) (lf 936856480001851400) (lf 1206980094170578948)) (node (lf 18144022454287) (lf 3277089) (lf 103360401735694) (lf 18144022454287)) (node (lf 11363716799950966136882) (lf 837756401773658142) (lf 882808885621522480) (lf 11363716799950966136882)) (node (lf 6375989263) (lf 936836688792412192) (lf 6375989263) (lf 6375989263))) (node (node (lf 13959954577) (lf 2072821) (lf 7674539165976971395084) (lf 13959954577)) (node (lf 10625756950164884652056) (lf 3522881) (lf 8117288053041151606810) (lf 10625756950164884652056)) (node (lf 1581241) (lf 1008908580776837178) (lf 882808887366418492) (lf 1581241)) (node (lf 2007253) (lf 990895284127760444) (lf 2007253) (lf 2007253))) (node (node (lf 119857371906203) (lf 16980484317) (lf 7674692288364302270476) (lf 119857371906203)) (node (lf 1532077) (lf 3342685) (lf 8707800036183045177370) (lf 1532077)) (node (lf 4362592287) (lf 8265006135112823734324) (lf 1062963868517253200) (lf 4362592287)) (node (lf 9298154428528259072156) (lf 87963077820424) (lf 9298154428528259072156) (lf 9298154428528259072156)))) (node (node (node (lf 2483101701) (lf 1859781) (lf 936838887815544840) (lf 2483101701)) (node (lf 121508719730843) (lf 3326221) (lf 936838887815544846) (lf 121508719730843)) (node (lf 130303739076749) (lf 3416479) (lf 846766893926055972) (lf 130303739076749)) (node (lf 14027432133) (lf 12012879886) (lf 14027432133) (lf 14027432133))) (node (node (lf 112710479126669) (lf 16980484269) (lf 990906273405468680) (lf 112710479126669)) (node (lf 52228882882575) (lf 3309861) (lf 107758448312334) (lf 52228882882575)) (node (lf 16443154597) (lf 810742500590780460) (lf 1062952873400696880) (lf 16443154597)) (node (lf 1513271052884099144) (lf 1062947929088426016) (lf 1513271052884099144) (lf 1513271052884099144))) (node (node (lf 14228553880) (lf 16443416757) (lf 8707583855704349605900) (lf 14228553880)) (node (lf 8264866511433774596240) (lf 3227973) (lf 936833390257504282) (lf 8264866511433774596240)) (node (lf 103366643826842) (lf 105562780926016) (lf 8707800054874742849596) (lf 103366643826842)) (node (lf 6376104027) (lf 990899682174271556) (lf 6376104027) (lf 6376104027))) (node (node (lf 18143888236557) (lf 1139544861982818492) (lf 8117450174931155845132) (lf 18143888236557)) (node (lf 26941055082509) (lf 3342687) (lf 882793492458635296) (lf 26941055082509)) (node (lf 11806208975238779568160) (lf 9298167925027583557696) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1576312102422429726) (lf 114354578112520) (lf 1576312102422429726) (lf 1576312102422429726)))) (node (node (node (lf 4630814725) (lf 1941669) (lf 107756703318024) (lf 4630814725)) (node (lf 103914654638221) (lf 3260687) (lf 103358119936014) (lf 103914654638221)) (node (lf 167133284016172) (lf 83572548304920) (lf 846766896207855652) (lf 167133284016172)) (node (lf 14832738501) (lf 129754385448974) (lf 14832738501) (lf 14832738501))) (node (node (lf 112161729937549) (lf 1007733) (lf 1062970465587003400) (lf 112161729937549)) (node (lf 1302682) (lf 3391797) (lf 1062963868517138446) (lf 1302682)) (node (lf 1507506) (lf 94567664582700) (lf 1062957271447273520) (lf 1507506)) (node (lf 123159329734800) (lf 1062947929356861476) (lf 123159329734800) (lf 123159329734800))) (node (node (lf 1253401) (lf 1693419988264583224) (lf 8707601870102859120652) (lf 1253401)) (node (lf 2617548835) (lf 3178833) (lf 846761398649716762) (lf 2617548835)) (node (lf 33539064504365) (lf 116557897138260) (lf 8117504248913009967172) (lf 33539064504365)) (node (lf 1810525) (lf 114361222545488) (lf 1810525) (lf 1810525))) (node (node (lf 51129237069837) (lf 3252619) (lf 936825694615896076) (lf 51129237069837)) (node (lf 59926672416781) (lf 3244397) (lf 1062937480237809696) (lf 59926672416781)) (node (lf 565315) (lf 107764152565768) (lf 565315) (lf 565315)) (node (lf 53332689952801) (lf 720660604922314760) (lf 53332689952801) (lf 53332689952801)))) (node (node (node (lf 106507) (lf 196820501061670) (lf 129749620228104) (lf 106507)) (node (lf 14832345229) (lf 3162395) (lf 6308626446) (lf 14832345229)) (node (lf 1482931) (lf 864776900026302492) (lf 882795693226885156) (lf 1482931)) (node (lf 14832738445) (lf 882803943590625306) (lf 14832738445) (lf 14832738445))) (node (node (lf 114909770817677) (lf 16376414386) (lf 936825693675831308) (lf 114909770817677)) (node (lf 53328528793625) (lf 3350935) (lf 720660605996105754) (lf 53328528793625)) (node (lf 4362543129) (lf 1008905282241953844) (lf 120952588042288) (lf 4362543129)) (node (lf 14832804037) (lf 120958292295728) (lf 14832804037) (lf 14832804037))) (node (node (lf 1515673) (lf 68726792364093) (lf 990868890009862156) (lf 1515673)) (node (lf 1315079681447600132) (lf 3342673) (lf 882790195668746266) (lf 1315079681447600132)) (node (lf 106115557073053) (lf 9664659568) (lf 8707854102468317904964) (lf 106115557073053)) (node (lf 12839492372788973043740) (lf 76969035268104) (lf 12839492372788973043740) (lf 12839492372788973043740))) (node (node (lf 51131384569869) (lf 3211529) (lf 882790193923571726) (lf 51131384569869)) (node (lf 59927477723149) (lf 3252619) (lf 8117450185926272122912) (lf 59927477723149)) (node (lf 14228750533) (lf 98415686041612) (lf 14228750533) (lf 14228750533)) (node (lf 15101304993) (lf 87964151709704) (lf 15101304993) (lf 15101304993))))) (node (node (node (node (lf 286739) (lf 15101206689) (lf 1062937480237678600) (lf 286739)) (node (lf 14832345243) (lf 3244301) (lf 936836688792256526) (lf 14832345243)) (node (lf 15906349229) (lf 3539321) (lf 8707800039481580060704) (lf 15906349229)) (node (lf 12175328519692063621130) (lf 98415686696972) (lf 12175328519692063621130) (lf 12175328519692063621130))) (node (node (lf 1206988890263601156) (lf 1639371844329750572) (lf 990899676335603720) (lf 1206988890263601156)) (node (lf 52229017165851) (lf 3326241) (lf 1062952873400696846) (lf 52229017165851)) (node (lf 12685090997) (lf 1008893187614048286) (lf 936852081955274800) (lf 12685090997)) (node (lf 1712209) (lf 936847139521822752) (lf 1712209) (lf 1712209))) (node (node (lf 114359947894924) (lf 16980549845) (lf 720652909414711308) (lf 114359947894924)) (node (lf 10625756967207516225564) (lf 3547567) (lf 720660609083113498) (lf 10625756967207516225564)) (node (lf 1515673) (lf 102264245895226) (lf 8707746011679214305340) (lf 1515673)) (node (lf 1843413) (lf 103366106267708) (lf 1843413) (lf 1843413))) (node (node (lf 981886983952629915) (lf 16980484285) (lf 846753702068322316) (lf 981886983952629915)) (node (lf 1523884) (lf 3162463) (lf 1062934181703303194) (lf 1523884)) (node (lf 1581121) (lf 9298167918430513791028) (lf 1062970465587019868) (lf 1581121)) (node (lf 9298167940976408625308) (lf 3221340168) (lf 9298167940976408625308) (lf 9298167940976408625308)))) (node (node (node (lf 4630585349) (lf 1859749) (lf 990882084149297160) (lf 4630585349)) (node (lf 10805813389) (lf 3162383) (lf 990882084149297166) (lf 10805813389)) (node (lf 130304812884109) (lf 3441021) (lf 990882084149395492) (lf 130304812884109)) (node (lf 14832771277) (lf 103366105989134) (lf 14832771277) (lf 14832771277))) (node (node (lf 112711552966797) (lf 138554371571884) (lf 114355518177288) (lf 112711552966797)) (node (lf 10738720922) (lf 3178801) (lf 1062957271447273486) (lf 10738720922)) (node (lf 9002857885867424759972) (lf 94567664255020) (lf 936856480001851440) (lf 9002857885867424759972)) (node (lf 1513271053890756686) (lf 98417296932900) (lf 1513271053890756686) (lf 1513271053890756686))) (node (node (lf 14228553884) (lf 991351) (lf 6936714439023520940044) (lf 14228553884)) (node (lf 8265006124671624773784) (lf 3342661) (lf 84668703965210) (lf 8265006124671624773784)) (node (lf 1548349) (lf 1135012668878323776) (lf 990895278423507004) (lf 1548349)) (node (lf 6241869851) (lf 107764152778820) (lf 6241869851) (lf 6241869851))) (node (node (lf 33537319477275) (lf 2072801) (lf 882782499087351820) (lf 33537319477275)) (node (lf 59926672416805) (lf 3359079) (lf 936836688792387616) (lf 59926672416805)) (node (lf 12953559201) (lf 98417028366344) (lf 12953559201) (lf 12953559201)) (node (lf 1843297) (lf 120952453185544) (lf 1843297) (lf 1843297)))) (node (node (node (lf 145137145552900) (lf 2007237) (lf 114354578391048) (lf 145137145552900)) (node (lf 121506840682637) (lf 3293455) (lf 107756703318030) (lf 121506840682637)) (node (lf 1369155863667154988) (lf 711654512695427100) (lf 8707709969688055742500) (lf 1369155863667154988)) (node (lf 15906480325) (lf 806232304564568090) (lf 15906480325) (lf 15906480325))) (node (node (lf 112161730035853) (lf 2007267) (lf 129749620604936) (lf 112161730035853)) (node (lf 1318945) (lf 3424565) (lf 1062970465587003406) (lf 1318945)) (node (lf 1515577) (lf 94567664648236) (lf 990906273405468720) (lf 1515577)) (node (lf 14027423888) (lf 103366105989168) (lf 14027423888) (lf 14027423888))) (node (node (lf 1261038684137005078) (lf 206716307161144) (lf 846753699786522636) (lf 1261038684137005078)) (node (lf 1351717) (lf 3211601) (lf 8707709964190497603610) (lf 1351717)) (node (lf 68723570860085) (lf 123154966904928) (lf 936856480941473860) (lf 68723570860085)) (node (lf 53332555767837) (lf 1062963873282097232) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 33537319477261) (lf 3547567) (lf 8707800028486463782924) (lf 33537319477261)) (node (lf 33538124849165) (lf 3309933) (lf 7674692299359418548256) (lf 33538124849165)) (node (lf 11953868501719538221060) (lf 114361222430728) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 53332555735073) (lf 882790193923571720) (lf 53332555735073) (lf 53332555735073)))) (node (node (node (lf 122891) (lf 1941613) (lf 936852081955274760) (lf 122891)) (node (lf 14832607389) (lf 3277083) (lf 129749620228110) (lf 14832607389)) (node (lf 1532083) (lf 1008892088102420508) (lf 8117504231320823922724) (lf 1532083)) (node (lf 15906480269) (lf 98417028497440) (lf 15906480269) (lf 15906480269))) (node (node (lf 10738606220) (lf 8121131093) (lf 990868890009583628) (lf 10738606220)) (node (lf 53330676293663) (lf 3375425) (lf 6936696432321592819738) (lf 53330676293663)) (node (lf 12953526453) (lf 98965711011892) (lf 1062970465587003440) (lf 12953526453)) (node (lf 16443482325) (lf 12013256752) (lf 16443482325) (lf 16443482325))) (node (node (lf 12416458905) (lf 14020088513050675347516) (lf 76972122570764) (lf 12416458905)) (node (lf 1417381) (lf 3178845) (lf 8707745992987516633114) (lf 1417381)) (node (lf 139101174472861) (lf 138548129792112) (lf 1062957271447486532) (lf 139101174472861)) (node (lf 139103053717661) (lf 936825693675814920) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 10805813403) (lf 3227913) (lf 936833390257324046) (lf 10805813403)) (node (lf 12684992677) (lf 3375481) (lf 882793494203629600) (lf 12684992677)) (node (lf 44535120437257) (lf 806232303625043980) (lf 44535120437257) (lf 44535120437257)) (node (lf 15101305041) (lf 846764694902669320) (lf 15101305041) (lf 15101305041))))) (node (node (node (node (lf 548883) (lf 1843361) (lf 846766893925957640) (lf 548883)) (node (lf 103914386186381) (lf 3260685) (lf 1062937480237678606) (lf 103914386186381)) (node (lf 15906218125) (lf 3187075) (lf 8707854082677108604960) (lf 15906218125)) (node (lf 1794253) (lf 1062947927746248716) (lf 1794253) (lf 1794253))) (node (node (lf 1206988891270258698) (lf 1639378441399517228) (lf 107758448312328) (lf 1206988891270258698)) (node (lf 52229017165839) (lf 3195173) (lf 936856480001851406) (lf 52229017165839)) (node (lf 12416622757) (lf 86871083188254) (lf 990895278289027120) (lf 12416622757)) (node (lf 62128917192777) (lf 936836691409895456) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 12080873624) (lf 16980549813) (lf 7231844329804901122060) (lf 12080873624)) (node (lf 10625756967207516209176) (lf 3178821) (lf 8707583863400931000346) (lf 10625756967207516209176)) (node (lf 11585104751533025091634) (lf 1008911879311720512) (lf 8117504244514963456060) (lf 11585104751533025091634)) (node (lf 1843353) (lf 1062952878165819452) (lf 1843353) (lf 1843353))) (node (node (lf 119859250954395) (lf 16980353213) (lf 8707709956493916209164) (lf 119859250954395)) (node (lf 1417261) (lf 3277151) (lf 7674584212968361459744) (lf 1417261)) (node (lf 35738221944865) (lf 8265006138411358617658) (lf 35738221944865) (lf 35738221944865)) (node (lf 1576312652513886286) (lf 103358119657480) (lf 1576312652513886286) (lf 1576312652513886286)))) (node (node (node (lf 2483134469) (lf 2007277) (lf 90166262005768) (lf 2483134469)) (node (lf 12684894365) (lf 3211535) (lf 90166262005774) (lf 12684894365)) (node (lf 1062952877763625100) (lf 3539325) (lf 1062939679261065252) (lf 1062952877763625100)) (node (lf 15906513101) (lf 114361222430734) (lf 15906513101) (lf 15906513101))) (node (node (lf 94568470151309) (lf 62129722499121) (lf 1062963868517138440) (lf 94568470151309)) (node (lf 10738720922) (lf 3211569) (lf 990906273405468686) (lf 10738720922)) (node (lf 93696104730989123072213014) (lf 1008900884195442732) (lf 990899676335603760) (lf 93696104730989123072213014)) (node (lf 123709085556881) (lf 846775147242684452) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 116560313417880) (lf 974951) (lf 7231862344203410636812) (lf 116560313417880)) (node (lf 8265006124671624741008) (lf 3195211) (lf 1062934181702926362) (lf 8265006124671624741008)) (node (lf 35738222026805) (lf 123154966773832) (lf 8707854098070271393852) (lf 35738222026805)) (node (lf 6376087579) (lf 1062957276212330564) (lf 6376087579) (lf 6376087579))) (node (node (lf 51129505521691) (lf 1843393) (lf 8707745985290935238668) (lf 51129505521691)) (node (lf 33538393350157) (lf 3424615) (lf 990879885126139936) (lf 33538393350157)) (node (lf 12953526433) (lf 98417296834568) (lf 12953526433) (lf 12953526433)) (node (lf 53332690051153) (lf 6308347912) (lf 53332690051153) (lf 53332690051153)))) (node (node (node (lf 1188989885655097348) (lf 1613989) (lf 120952453464072) (lf 1188989885655097348)) (node (lf 121508719763613) (lf 3326223) (lf 114354578391054) (lf 121508719763613)) (node (lf 434227) (lf 810733704497758236) (lf 7674728330355460833316) (lf 434227)) (node (lf 13758931085) (lf 98416625844250) (lf 13758931085) (lf 13758931085))) (node (node (lf 1216014782356905994) (lf 2007219) (lf 76969035284492) (lf 1216014782356905994)) (node (lf 18144022470681) (lf 3359031) (lf 129749620604942) (lf 18144022470681)) (node (lf 4362543157) (lf 1135001673762045996) (lf 114355518177328) (lf 4362543157)) (node (lf 15034097808) (lf 107764152565808) (lf 15034097808) (lf 15034097808))) (node (node (lf 12416458905) (lf 8389615675) (lf 882782497342357516) (lf 12416458905)) (node (lf 1315079681447600162) (lf 3244369) (lf 7674728324857902694426) (lf 1315079681447600162)) (node (lf 68723839311925) (lf 123154966970464) (lf 8707800059272789360708) (lf 68723839311925)) (node (lf 12839366271999406669852) (lf 76966753566728) (lf 12839366271999406669852) (lf 12839366271999406669852))) (node (node (lf 51129505521677) (lf 3383707) (lf 1062926485121908748) (lf 51129505521677)) (node (lf 59927477723173) (lf 3285391) (lf 8707709967489032486944) (lf 59927477723173)) (node (lf 1459205866317692932) (lf 12013256712) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15101305041) (lf 936833390257324040) (lf 15101305041) (lf 15101305041)))) (node (node (node (lf 221195) (lf 68727060930667) (lf 103360401735688) (lf 221195)) (node (lf 121508719730829) (lf 3178785) (lf 882808885621522446) (lf 121508719730829)) (node (lf 1482805) (lf 774706006990356510) (lf 936838888755429412) (lf 1482805)) (node (lf 6376005711) (lf 846775146974248992) (lf 6376005711) (lf 6376005711))) (node (node (lf 13959831692) (lf 8121131061) (lf 1062926485121253388) (lf 13959831692)) (node (lf 53328528777241) (lf 3408193) (lf 7231844337501482516506) (lf 53328528777241)) (node (lf 1515701) (lf 98965711093812) (lf 129749620604976) (lf 1515701)) (node (lf 1810645) (lf 129754385449008) (lf 1810645) (lf 1810645))) (node (node (lf 1269787) (lf 14020088513050675216444) (lf 1062926485121531916) (lf 1269787)) (node (lf 1515685) (lf 3195229) (lf 8117504225823265783834) (lf 1515685)) (node (lf 139100905906333) (lf 9297933718055750565916) (lf 990906273539784784) (lf 139100905906333)) (node (lf 8265136760400524181660) (lf 990868890009567240) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 103914654638235) (lf 3326217) (lf 1062934181702746126) (lf 103914654638235)) (node (lf 11611185293) (lf 3408249) (lf 8707745996286051516448) (lf 11611185293)) (node (lf 745551) (lf 98415686320140) (lf 745551) (lf 745551)) (node (lf 123709890896033) (lf 936836688792256520) (lf 123709890896033) (lf 123709890896033))))))
set_option maxRecDepth 524288 in
private def p11675 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x6fc0f0451581f603e4285450f8a2a14ac07a850e8a2b03bc075851488a703a4229426184c217aa226c14b01c909860e880b2837b08ec13081bd03c108fe07980ed01e21132030c23f00c117be00580188bdb01c401345eb8bd6033212ac17304a917ae0e8816d029605bc07085e981ba03920f2c22f035907860f0818703c9179e008854a8bcb081c0b680d08bc7067401845e185f606b2092c125008d177e0c385d68bbb01cc2edc011004517660e881888baf0524033416b82c605aa0c0c18105ae06aa2eac1a1035613d401c45d3831e06c2168c01d0152073c16880368ba3003c07c8024805b09f401645cf83a2077a2dfc09b006916ee04080628b73161417d827e8b0b00242a5c0770045152610781a88a8f0bfc13c44f5852e0b6a268c2ff05a509fe0fa81a8841f09fc16d420b85f6009202fc567055900ae0158069041613d410785bb0336151c03784d1030e017a168c29705a115060bb82cd859a09fc00c452580a6012a250c19d0b71088e16481768187004c0bc402b841e16ec0c3820b00561344040805f8162018a016c00d0b7d00ae292829305460a3c2c0820b09ea083c2dd819b0a8e00ac2a48585018500ae292828f0942173c10785bb0336151c0e6805f0b020a5c10584f5032e15040b9819d0a960074015802d0a9202bc0d181f1063e0b4411181d88a4b149425045cf841613d405385488b77083c10585bb0942082c27a85490346029c2e58293039e0b9c2e7854703e207a22e7c20b041e173602185728b77134404085ba8273066c044803080c304e403045bb808600c20ddc1970375166e05080628b0b06e40ebc1f103ad1446042806684f709ec14185a0841f083c25040c3841613d40f880a50b0a030a231c1950b65083e231820b09ea083c2a380770b350a760e680a3053a007a1e0c05b0265083e105820f00d2118c27a806b09a202c42bb420f88c6064c2a0801100460a042b3820f033216ec0c4420f88c6152c2e680110782083c0df8023004a01a407c8511009a049e09381328b97068c2e545cd832615022e5c0a7006d172601b856900450b1616280228b8f067408380348b8b03ac012424b808e092c02445c3827e04b2162c2c502ed17061478283004916fe0ba8017037216122dec1a30071082e10583c1041116ee0e8854909a20bde0d182f68a4b149401c405d80ba03422dcc107006516c614180268b47081c138420f850614942d84209841e08222cdc5250b35075e0e581d685170a2c011459b85ca168a105c59b041516de0dc85ab80b2107610381c8853b0a7414980368417082c250427380b209ca105c5ab041610742d882c900b200340bc81b9009109ce10380ca841709cc2318541032e16ac01a80e7083a160c288800b041609ec15380db023e0afa105c51100160054029857a82f705ec124820b047516d60cb85b3838205ea2d8c28f007116be07f802e8b5b065c01845ab84e6023423145a980fa018a139c4a10a4a09ca2d3c28105ff159c01b42738a9609cc17282fe8307060c0ec45a580fa01222d1c41d0b430024011459b894214960d185488613028401b430781e615f217fc57d0839015e02b813285870b0c12f42f7815200da172c2810577159c01c427381e6149200dc01b05fd09560088272824308fc090425382e6166a127c2030361086e127821a82eb05cc0ba417982e605e20bbc17302ed0936126825480c30934129401f803e018201bc01d006d05a60b081688047006c01140278036009a014c01b00510a5e15d8296830b0c240c242a786120a9a167c30705c90616167818485cf0bdc173459f8266015c09380468b3b082c10ac2150475166e00880f904e50bce12c8228844b0bcc112427f857609fa2ccc25b03b1165e06f81328b2b090c13542df80a6072214cc29905bd164e0c5817a8b2309ec141c309050507f60fe81b08b1f014c0dc81c8829704740a5430381fe0392177c30305dd1636040804c8b17160416a42a585760a922c4c1670189161e17482708aeb064401d85748b0b014c0244235846a09aa067c2e9019d15fe0cd808903a215fa145c2bb0515160e07f803485470bdc151458186120b7a2bfc1bf03bd15f6004802480cb0524032429d85ee0a722bdc1c100910ba60b7813285630ba415842ff80220bfa0c9c19303750bd617482f48af3065c01a428d851a0c1c13c42d185a20612188c2c905a90c3e008802503520bee14582bb05b509f617d827c85e30c2417842b38566048a185c2c500490b2618482c8837706ec0bd430185360a0217fc02302ea0b1614582bb05990b0e16182c5061d0ad618182b485730c4415c4209841208ea090c24d0272048215fc059008d048e08b812284ef0c0c180412184a6048413b82fe856f030c141829986120a8213ac2750585015614c805485670afc13bc30b056504be13b82b7025d0bb618882ec828f047411d412d823604b208cc119028d15de0e88062848b09141354575811a00c2085c10b033a00ca179c2f305970bec16545738336026c0184571832e00ca2b7c00f01d60094089828306120aba139c025050a09cc16581768adb0a1c170c2f705c115ae0b9801302ed0aae17482aa8553003c15480258036009201cc01d007115a61408567860e0a3214dc30705350aa606c828505f60aa20b4c137029e05a2128c24d04a1) (ReplayFast.packedGroup 6 0x5f41c980ad834200e4111828e80e301bc02c80bc80df01bc0ae80ad02a2039c060838707560e4c0d08131051e0a0c0458027076601d407e8070826300e41c940c1815a0544073822f018204c4089411985a604562b385f281830464056822f02a2039c06081150aee0e4208ac0ad02a2039c11782d90562044a060c1a10be60a3c14a856705060ac41698027022a03040d64119815a08bc0ae837d06f6068408c80370ace0b4c09b81ac82630ab42b385f3071101be0af815d015a0474080806f07020ebc04582810ace04c401c838c826306841c64071823a01dc03583c30a220e62037c0ad00e2059c0ae81a502a204c40b88041045601ba038c07102bf04140a8407180e2118c1d0407182ba0df4056839f01de01c4013828505960db40ae837d002205f40bb4071823a01ec03883a90a220e520aec15502b5004e0be801282b704c40704155823a0c0a0a8c11d01c901be08e811b06720d040aa834c800f068405180370ace0b4c1478581003a07d403781cd053a185c0ec8007043e061209bc1f3070904661bd80a7070902f60e081e8810f07cc0cf806b0b420a041678086815b0e741b883bd033e02b40f6838b0b960a3c2b3828305a617f41db8193077616cc2c2819706fd02b61ce836502a202b41b0813102e205341bf839d023a046c1a1833b017a0d6412b8241026e056c08c821d04ba0c3413b811b067601841ab4137863a01dc03583bb06c60e5a08cc3bf02360cec19780f9022e0d5a05ec26702ba0eec03b831c815b0e740a8837f06ca047408d80ad076a02f410c83bb03ea01dc1a1833b063a058409b823706b2057c197811902d108de08d833b026e04741a1816904820aca10cc39d06ca02b405e83b5023a046c0e9836106860cec10c825704820b0c0b4421984ce0d6205ec3b5023a046c1a08339068e07d41dd8267069a095c120825f061a09dc030834a815b0e740a8837f06ca01d411c80ad06c20d1a056c39d06ca08640fa83bb017a04740428237015a0c8a11bc39d06ca086405e811b029e02b41904219823a046c1a1814f067505461b2839d046e04c410c8171076a15cc1dd81f502a212841354239823a046c18c8317029e0c6a10cc365047208dc04c85e3005e16b410c4365834a010a1b1c1d100cd0d860f983bc82a3047408d836302a20da40a7836482a3047408d815102ae0d821b1c11d02360d8c1b3815506d5184630882848c2702042d64611859605e2196c32d0665183605180368a0f183403a807b0a0d183627b80770a9d175e02c81ce812f074404b85d68b3f029423e459180fa011a0eac28f0ace0b24169817503aa17ea05fc0bf0a8d08ce11982fb0bcd02ee012828305aa0a042b381a10b2200dc05d85fa816f068416a82d305ae0a0c2b3827d0b4200dc05b8016827b01f42cf4091812204f22c8c57d0b22005a2f8c0910b3d14ae0dc85a483c302742f8413d83f614aa08fc11f0095013e02c81fb01220784066813d009d177e02c81bf0bbd015e02b80cc8bf306e420e45ed811a011a095c1c30256012a067c207019d01260468048845303c412d82288bbf02440244589806a132a2b5c0a103c50b3600682cd0ad5073e0df81ce837b07e40de4109827e0382009c22f002500be084802e83d3046c025418183ea14ea017c099005d0566052806c802715ac00980ed059606040ac41cf825217e2036c06d0b11026e0df809a810f02940e781e8806b040c04385df006917660408048853301e40f8860b05321622062c075018914460e88510841701d403d85008357004410581aa83af01dc0eb42c1858203fa033c11d00cd16fe0e886188b1b020c094804c8aef07cc306431182ee054e188812c8233054c08c42d183460b4214ec06f053905fe039817e8a2b066c2ec426181f617b2112c0f30a2904861008260822f045c0904159844a05da09ec15902790c060d582c1862205da134c19904d10ae60e581e8824b06c4102803c80b7016c092424780ae049200dc1730035078e0428576836706340d941a98c2e0bec30d41418ad20bda096c19f03de06a207fc19f0571026e0cd85bf013607442c6804903c6091c0a080ff02590af60e581da84ff0684268827e8113066c04442b983e606a215ac0a7034607c40e586128467068413f4123834600da08cc2bd05720b0415a81230466046209ec13d048e04b213dc1a104cb169c2d0417f839a184418080268033002413d8018803f007c0bf8036845b0994116461d84fa0052134c2690459184e30981e88c3701dc01345c58a8a03bc237408b801e1712032c1d10116019230cc0830bad00c6040803080bf017c089409f813e066c08180348c2f07d40d64615828a03822c5c58b03b1151e2a380168c270bac14b8036841f06840d5820f0031034604780d08c2301cc00f456d8ada009a307c1ef0c1b067c0d6410182020392305c07903e2072c2cc4609801a05f40ba4607802205d2302c5670b9507f60c681fc8293052407241b383ee06ca301c0f30049173e10181b685c7080c0e4428b83b20a2c17140898112173a300c1a105c915260d08549002d17fe03585da8bfb05f40d445fb834206a2019c0ff006517e604e804e865b0cbc0d3832c8bef143c22f426180b209822fac011004917ce0d080388be3099c0f045eb8ace0bda162c0110589098604882608a57)) (q (ReplayFast.packedGroup 6 0x44077801f8b4e0092002c0050536159c00f4163801a04be0be8310803f028c00f405180a2058c09741cd83ba0912030c2fd00c106fe00780f5004906ee05980cc836b06fc0fc81e0836705b42d141ab8bc2022a0c1c60305f607920bdc1b9020105d6082826882b702c40f1402d85aa0b5c040802c821b050c07040e98976056c0ba84b901da131c0bd80e9021a12f20bdc15b0976110407580f30972084c263415b82b612e40bac3950b2d056e0bd84c102b605d4263417b82b6131c23184bf07e605f423c85ef051a17ca0adc39502b611040c184bf032e05ea0c1c3f30306056c220817d017e13020c1c183097e0b341f94183872a16720adc4bb07e615f414182d505120aac0ad84bf020205e609b8003023f06e4029811e82b7056c0ae84c082b712ec11784c50326183c26141258ace048a08dc38f0b960f4a05ec5690245006e1b880bd0772056c1d6801b02fa085c1db401b830602f41dc837f00de056c1d68217003502f61b8817903060dfc1db800d071604940c683bb017a0e740ec83bc817b0e2c060806900fa008c05e839680370edc08d80590182006c0254125824a06d20c1c15b02aa0eb20bcc15b042e0eb20adc0d502b505d60c7824e82a707c415c41278342017a06bc4f101ae13ba080c011061605e2078c23d04a1036e0be81aa81af07c40f784ec816f13ec0f98552812303ec12d835e8113171407880f308c100c601880ef01f614fa018c45d01e211da00bc0310a46005c274803b80b2070420e4031806e00c42938089005607bc208817d001a005c274803b08aa02440ba81b900b21764264849301520472048c0370062149c044802b082205f40a9403b811200dc0188527005607bc208817d033e003400b84e90bfa016416a828305920404303852b099100c601d803108a900ee208803b005605f4048810704a6142c00b84e9076a17c2048c017012213a201dc01703be13a2018c03b0ae5005e01885270432104401d80310a4e06cc015817d002e15cc22a40b5801202da018c0310056022601d85ce8063124c0188523082200ec04484550c2608442648007020d022603b827b014e00da018c1a103ea00c42fe8410806300ec16a82d30506159c2f3860d08aa13240188187061216ea01dc03b007e02240ae85228113104401d84550112149c05a84e9039a13240c185db0afa01a410280590ba6049a05ac03b009302d401e403b809200ec01540498b6a148c0d284110112149c02180d70372016402440898112148c0ff81bb08a9022606d802b03ee07fc22a841102fa003410784e9092607ec1118089006e1324054854700a61072111c4110926036c01581b90c12045608a82c6841f036c05a804281b707fc22a803b8076036c27441ff83fe083a10cc1930a45083e010803e83ff00840ef803c8123098c04841f78342124a093c3b5024d077e0ff818d03610736004849302020a042f58036830708140d882810ace124c0c38037024602842d44127839a049c02340db892607f4293824f0316064429184550306179a05fc191049d021600885c10b95005e00b802b010a149c24980bf0142028c06d40858466124a00bc0170a4e01dc1624017801a06340fb81bf010a13242ff828504fa0b7c00b40db83c6132200dc1b900d2006a06bc17d0c120b2c16b812d006d002e00580148007036c00180d6826316041788130805b0b2401641d98c0a0a042c241d58bd60a042ff416181f205820e8c11b027e04ca0e6c107047e05a422a41ad81fe13d42e541998b9613d42bb405d840e017205cc13b0171013e0df804e821b0674086419580de0e920bbc07107a9041e0ca817700b2041c015818d040a0f1c17182450b0d0656083802b02ee06340c884670316151425284f70a0e176c0c1c2810c0a00da0bbc107049e00aa0b7c28f0506022a09bc0090116187414241078842129408385450326041c2a2813709ee153c01b85cb051e0a0c2c2816e826f041c2a2813702df16d42334137884205dc2a7803702de135409b82810bd612920b7c10702de15120bbc107032615120b7c05903821692083c1a5020e10820b5c0a3023b068426885fc820f00ac252806382fa0034056405d82de017201bc03702d600fc0bb854300c61544083811c82ef05ac20f802b02fa00342a0406380c6128a085c19b012a160a031c41f0216018c2a1410b821616d4232410b821603cc294410b883e002401282810ace05ac01585f3094500de20f816b0056042c25181a1006e15440bb8543032e1194004852905ca180a0bbc4a3006e1544031c52902d600ac0be822f0ba900de0b5802b0342061c0cc819d032a15342328543001205f430085a10bba01a426980630142075401b410b821614a205dc0090175042e20f816b005616cc2a1817d001a042c2a8822f041e128a085c41f0b66150c0b5802b02fa05dc232810b059a144a0bbc21304aa03ac289416b849e063c0fe83c5040605ac0b8c5950b0d05ae0c8803d0b9d032e0508069019505a6112850e82c30044308802880bf017c01c415d8382164a042c1d1010a077a086c10d045904de03985a08263060c11340b9817205aa08ec5710af20234021410180e6008a05fc009034209ec05b80bf0bf503f602985f88183046c15f4071823a01c4080815a817b0a042f583bc80e30de403883cf001a) (ReplayFast.packedGroup 6 0x14200ec1a3003a072c2e5802d014e0a3c0158185020600d4057832704420c7a05bc40b07fe03b401680a70056040c01a80af063d015602a80b3804a01760aa859680af00d402b4055804a01540158093020600d40a8805782da081c02b4055829a00561038615021a005420e404b819e017403e80b2804b01541178005033e035405b803f004a03c40af83de804b08bc0cf80f30bea036c19982890096043c17a816d004902de06a8055045e003c05b844f087203b409340b7800a003c02a80d5007e08bc0cf80f301d60ccc0f780b7021e14640b6808b05120bd401240eb845e06ac0c180090811035602a822f000a03ac01f80d501e20f7c21e80f582fa1752078c60f05a601c41a8817d07ae18141ec407183de01c2075c055045e003c002803f01d611ac21c81ef06aa0664103844681d700fc06ac22f01e603741994055801e001402a80eb022a03d43018281050e035417080f107fe18141f540f181e2122c0eb81b9026e074429240eb817603ac22883dd020a09e4163800b01fa030a075c0bb01ea180c1408285059603ac20581018b6e030a075c5670b7a04042454055801e001402a80eb022b112421d82b508e103ae07a8603050203c41c7859680ab003c00280eb07060152082c43b01e3068c15d40eb81ea180c14085670b7a0e3c02ac5ab041a015206ac5670b7a12ba05dc469094e03d430180b983460b9205ac00903bd02b622585cb087d01c6103835480df07940578326802b0914138400f801e00ec00a404b833e012c0d583f903521032025c1ef00e1009617985a2801f16d40128005042e00ec0c985210ac2141423a800f0a960a042b385cb0965011e2c68106806301ec2b681fe805b029c14c40258b6a00941c1859c804b00ec01283070502159c2ce811b032900961ba859c800f03b40798450800b00940028007093600ec29880630831009601285df000d00960038005004a05dc2ce855d096e10d408a85b70c1100960168025000e001411780470baa012c0be8207079a00c2023c391008e165c247404b86ee081c018c2e904e2090c0258132805b16d4012c007000a009423b8435001200ec2ae817d015a12da012c005045e009401f8351028608bc1a880f30666037406a816f008d009601d8007800a00c401285cd0a7e13c4037853b011a126c0d08419000e13342ce853102fa00b42fe40478956004c1f74025804a173401840258062001401280470a1215742b284b703ea10d4006817d022a18240b585490372083c2724047804a00141178043008e04d41a84047845e0d4408281f506aa0d6c0e281c706a60c4c078830504ea09b413780b103a20d741a4832701d602e2018c00500de00c429f84f108ba126c023859d0a6210640be80bb036a0892023c4f100de14ec2ce8531046605f420c4031800a01bc023850908ee12dc0a285650326157421a817d022a182405a80bb0bf606e401881ed026105162ce855d046605f421a4047804a00140208046828711b40be83e0826b13f40be8402820b04142ac4047845e0d441ad806f008e165c06ac51b02fa103a023c0d501da038419980b1026a05140a1810f064e09341898349029a0c1413a80b8804b001400ac06f0b3900160028555008e0054012809504020f4c28a82e900af02cc02b40258ac614dc1e98473085a05d40798011004a0a141658101818603f409b4015808e15542e685370ac611cc00880f3004a0a1413e842d03f200542c7810080b70ba42d180e10486012e135809300b5011e1e981750abe058406a80e1028607440a28047009602640e681c504e105862aa85630a6e11cc079816100b205ec20e416188e6140c03b85550a6e158c008860305120aac1e9816102eb165c28f4161885a03cc0bc8160800b064c2da803b000a085c0208537006e157c239856301e6096c1e9810f066e08d410a40058abe11cc29b85030ac603cc30d84b1000a085c28f4005850216cc0c38619055200142704121824206220afc00d02fa0c020abc03501ad053e0208354829301ec10c413f82fa0c3a082c17d086102f605e857c81eb0024008842281d70d240ab833e81cf05f40ce40e38336065a048c07b01210186109806081af07942cf84848147035c25584fd0146136a06bc1e50906029423d408d81ae07cc0c0407183e61002030c08d00c208740fd820880c301c4030838304110186071817501c6003c038803f00c2039c0758535092e03d40a484ca81eb04ec29b406182be04141988133043604fc176832b00c20cd2071c0710056087401f81bf0502159c11e81bf05120ac407a8113022208c417c82ef04360cc4070813f01c60cf40a783448437086c06982a8847b125c01c81a30a6d08ee047824682df05bc2f9423980b2179211bc2e5011508b605481ef023908ae17f829e80e3087403842278a02172c2af41e5814e07920ebc4b103ae1212112c0fb01e6005a038c071041106ce13381b28447043c1964219839607bc2c5860e8423010c01941e18136013e059804e811b171c0468210833b00341604197833a065c2ad413183c2041a07bc0f704b601e4098421180861282107c0530bb107fe03d8598827702a40d180730b910156124823a80a304ec028805483bf01dc0ef41fb80e20ec20fbc10702d2114c2fb400580d600120f2c0a901d1077e05385c883bb))) (q (q (ReplayFast.packedGroup 6 0x165c00a40078006006c002800b001e001c22283db0022167422b401182fa06b421b4007801e001400580070006004200ec0a7023900460da801b0b3a004400b84170a5e018c24c4017856a0f940738494802313ac27783fb002204ba007c207000e05b401f80168017000c00284590016003c00e801f0a590076276849703aa056c265400f80160014001853508b213b420a800f0b09002e00180070016001200bc05901a1002e22c8415001200fc24b800b036614d2005c13b099601fc11c400780060014003800b002e00740c98045004a115a00ec5df0015005e00581930a59003e14085670b96125a005c017003a003c005844508b6182c16e85670b9610da005c0170036002c2ce852e803b007422b801f8036167200ec01d002e002c01d852e803b00ec296400780060014003801d0082007c0128445086e07cc053811d07b5009611281f9005a0cb200fc459092e13b41128084803b177c003c003000a001c007808d003a111421b845b07b6029c0be827e803b067c00b8225001604fc20b400f802e14d422c84ed039608940f88030801708940e581ef0061001e0028003000e006c01f800b001e10dc03183da801f005c11285f5050e0a0c17082d5001e094c09685970a19003e0be81a7082e072c0ff400b801601c422d400b833e005c11280db082e096c0a44007802e14d422c81cb04b601ec008822500520a1c17081ff03b607b40dc80590391000e002800f0006001c005801d013e00140078003000e002c00e8557020e007c27f81f3005e13740528025095900be04d801c803f074c0718120803b155c237801d003e13fc2df84dd010e10a200fc1b3003b155c23781070112007427f81f302ce01d401382870546031405384ac803b08042ab81770b2e00fc017400b8006002c2e68003003e002e0078003000e00cc0058045045e056c00e403582820c1a019c007001e02ec002401d815e028c19340138bd60a04130400780060014003801d00660fc40be80130086121c07f82d30ace00d42b980ac806b05f407f82d5059218240dc828303e6067c043813f011611fc0778047092100ce0098043000e00740018005006610140f980a703f202c4192403382fa06b401a40138006004c00fc0950336160c00f40138006001c00e8013040200fc0d9802f83ee088a00ec003003a066c017810b042100be0198007045e000c002802f008607e41aa835103e605f41f14033800600740cd8007045e001401980950b06000c00e8005000e08bc0178033808600cc037402f8006007400fc1b303c1007600280070016010400f8003008208bc0fc814f03e600741ec401f845e067c07980110306036c19981f301ba15bc1fc400780060014003801f0b9a00ba019c043027100be259850508ea07540ad84e2803f00140038003003e066c04a802f0b06013a017c0070006001400f82010afd007e2598475002200bc27180330a42007c07785d7020d007e05481a3003d00ce05481a30b4e022a017c4750966068c0f180a103ba025c0834007800600140058043000e15cc2428043087603cc0ad80af01ae11f418f806b062a0274016c0dd021d001e005804300060014003802d033600ca016c0050006002c003804302e600b405780d7064e00bc079822105a2110a017c0dd063d00b6001800b02b5001e0218573008605cc003802d015e035c18f8327021e099c194821f05a2110c05e83f6805b001c021802d014e00bc0588064805f043c058831e805b001c1ff84490ad602f2012c1a3045601b2005c5df0007003c0028003001612b42ad8025056a13fa005c003001612d42b080630865002e00180050016067c0f7802d008600e41f8848702fa17f42dc82d505ae0b6c21f82c904fa0a9430481b9009600bc083807902ce0564063820f08fd012e2f7849080730ad401ac063080900b60018025804a004c30a81d10bd900960bb8597007e05dc07083c10095002e00280030966002c15a85048017000c005801302ee016a005c0030016004e0bb85968017000c23a80050966068c11b85208007003c00280030016004c01283cb0b2d00960cf851901da12a4117805e802702cc0028003001608bc007860f05b20ac4009822f091203b408940138006004c002401d82fa0d42005c02500ba002a009c22f0232183a005c003000a067c0058013045e103407a848c802708bc076801300be0fb2005c003045e0014012800b00860d6c00e814d005a045c084833e805b08bc076810306650076117860f05aa0bc4169835102fa08a41fe860507cd002e0018005004a002c00e816301260dbc02b401d803a058c203401d845e183c16a82f10451002e117860f05aa0b240804003800a003c012800300ba129c2a9800b056a13e2005c4a70846154c28b81a303960f2401c8291052609f4173800b05d2014c0f581e7014207b406680930029000e012801d085612bc0168227051e0a4415382c904fa017428e80ed0006030c08f800a805b0074012805d07a2016a00ec025000a0154021801d005a12142d78099010200ac06b8298805b1214021848b016203b40f8802d0056040c0ab831e805b03b407b8167055e044200ec055000a009402e80430346072c0b980b7001a00741d183a709ce03b401c828f052a0a4414982a7056209f417380d90222002c0f580d30156) (ReplayFast.packedGroup 5 0x1ec132401380ea012c007807f0042004c00c83cd00d900660098075000e0024025800f03fa01fc010801902760e6c03640198a5e00d426c4013800e012c007820500c607f403a807f00b2008403e806700ba017c0e482810386159c09e810f002616f401b826b0121004e02f82810ace16f42ac40078096003c102806303fa01d403f84270852104c21281a301e6004c00383f480270814031837300ce01ba007c07f0096016403a8021006200e40208009002600b4027803f060e01c40074013802604ec17b802b00660a3c0e782830ba2006203fc04b000a01e6102806300b201e40db80c103d2023c06481cd04e101e603a804b000a01e4010806d840a018c03681330296039406f810e80f30814031805900fa019c02e813d02d205ec0e44067840a01f4036805d80ba019a01cc061007101d603c807500960014102857500b2018c1c3806d021e01fa03ac04b000a15d403a821d00f2043c02c807f889a01f42c8824b0b8501e60258059041a04ac0a385e880eb012c002808f040a01640d881870c3205b40dd404b8096015e05f8004809700f42e78004808b011402b82b5009501c614080a1024901be102817080db08ec0994027856e009a032c5690ba1018e2e9806080bf08942be405d830e06c2001c003041500ae001802a80b7000c1e940578006112202ac003085d01460018504809f000c296404b800611c2023c0030ac1011600184728087000c28140418006108a01cc0030aad00ce00185528063000c2aa402f80061402016c00309ad00a600184de804b000c1fb401f800610aa00ec00307fd006e00184148033000c28b40178006102a00ac00309cd004628e8003834a0184001400f80fa09ca001c1a50005003607d80308017061c2cd400781520006039817f00021722002c0610007001400180070016003427985b50022106a006c00d003602540de81b3041a0782006c53d0b6a106c29c81ef033e1274299822d02fa17f400684cf05aa152416480530a561822005c0050006001c00584f3001e106c0c980118a7207cc24e801d0a65003e00180070a72117c00584f3000a067c29e841b016a1272005c5df000a000c003803b0a7214f40f7845f093a14cc02c8207083600fc0be811d01960062003c0070b6a000c003800b001e00442e6852e8023001400180070016003c00a801103e6010c00b81f9069e05f41f280a7064a1454057401783e6126400e8416802b173429a400f800a000c003800b001e005c008c4eb0902018c1fd400f89da125c007802b014e068c0a982eb052e18342c4400f8c16181416e400b8006001c00580930036015a005c5df0036)) (q (ReplayFast.packedGroup 4 0x173c01e8005040601e400281b70362062c0c68191030e000c008800100f601cc0078619002900060c7818b0002005c009800d032200440058307050e0b84004818d0006001c17181b9057a096412d85a302da003a00bc191009100260c581910022063400180070396005c02c801303e200641458009001900660c5818d0006001c0c78001032200440d78059002607c400b805304b209c40b280c700160a8407985b0802f01dc02c8012800300042564015800211ea009c001090500460008438801f000424f400d80020fa2005c0010929001e00084aa800712a4000c0010076001a000c00702ba001c0098001000603a40068073032600ba001c01300c200040288043000e07040ad800d00d2000c026802b025200542e882810ace048c00585b2801b004c000801d0012010c05c802280030004003805b0b3900060098061000e029c0068001001e01ac0c98028801f068c00780188003029c0d1806103b20154012800101e6006a006c1c102b60034034800300ee013401580470252172c0328010801b029c0d181c1003207640e581f100aa003401580830b1a15ec00b805301f2009a00cc265003d004e00385b5008a003e0c9800780fe012c03a800f040a018c0fe80070012004c2ae855b0362068c09d818709ba16a403380a1020e) (ReplayFast.packedGroup 0 0x57000a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11675 : (runProg 5 (evenMask 217) (s11675,get4 s11675 0) p11675).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  intro h8 h38 h55 h71 h74 h85 h99 h108 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u100 := (R u116 (R u108 (R u99 Z1852 99) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u119 (R u101 (R u99 Z1996 99) 101) 119)
  have u44 := (R u108 Z2223 108)
  have u115 := (R u119 (R u116 (R u99 Z2626 99) 116) 119)
  have u52 := (R u116 Z2647 116)
  have u117 := (R u119 (R u101 (R u85 Z2742 85) 101) 119)
  have u120 := (R u128 (R u119 (R u116 Z2890 116) 119) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have u107 := (R (R (R (R u99 (R Z1812 u97 97) 99) u100 100) u103 103) u115 115)
  have u67 := (R (R (R (R u99 (R Z1814 u97 97) 99) u100 100) u103 103) u115 115)
  have u43 := (R u107 Z2170 107)
  have u105 := (R u108 (R u107 (R u99 Z2198 99) 107) 108)
  have u111 := (R u108 (R u107 (R u99 Z2201 99) 107) 108)
  have u75 := (R u108 (R u107 (R u99 Z2205 99) 107) 108)
  have u114 := (R (R (R u116 (R (R Z2694 u100 100) u115 115) 116) u120 120) u124 124)
  have u84 := (R (R (R u116 (R (R Z2698 u100 100) u115 115) 116) u120 120) u124 124)
  have u127 := (R (R u119 (R (R (R Z2853 u103 103) u115 115) u117 117) 119) u120 120)
  have u87 := (R (R u119 (R (R (R Z2855 u103 103) u115 115) u117 117) 119) u120 120)
  have u123 := (R u127 (R u121 (R u91 Z3038 91) 121) 127)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u128 (R u127 (R u119 Z3239 119) 127) 128)
  have u95 := (R u128 (R u127 (R u119 Z3246 119) 127) 128)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u68 := (R u99 (R u67 (R u65 Z118 65) 67) 99)
  have u83 := (R u99 (R u67 (R u65 Z130 65) 67) 99)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u88 := (R u119 (R u87 (R u85 Z1178 85) 87) 119)
  have u50 := (R u114 Z2541 114)
  have good : Claims4 f s11675 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 Z2477 128),(R Z6787 u68 68),(R u1 Z5 1)⟩,⟨(R u74 Z702 74),Z3372,(R (R Z7070 u71 71) u88 88),(R u74 Z702 74)⟩,⟨(R u85 Z1128 85),Z3860,Z7462,(R u85 Z1128 85)⟩,⟨(R u37 Z1880 37),Z6058,(R u37 Z1880 37),(R u37 Z1880 37)⟩⟩,⟨⟨Z247,Z2757,(R Z6836 u68 68),Z247⟩,⟨Z724,Z3470,(R Z7120 u71 71),Z724⟩,⟨Z1329,(R Z4771 u8 8),Z7543,Z1329⟩,⟨(R u37 Z1962 37),Z6310,(R u37 Z1962 37),(R u37 Z1962 37)⟩⟩,⟨⟨(R (R Z403 u71 71) u88 88),(R u57 Z2953 57),Z6917,(R (R Z403 u71 71) u88 88)⟩,⟨Z793,Z3616,Z7299,Z793⟩,⟨(R u91 Z1423 91),(R Z4838 u8 8),Z7689,(R u91 Z1423 91)⟩,⟨(R u108 (R u74 Z2158 74) 108),Z6502,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩⟩,⟨⟨Z640,(R u128 Z3196 128),Z6982,Z640⟩,⟨(R (R u84 (R (R Z1036 u68 68) u83 83) 84) u88 88),Z3746,(R Z7372 u111 111),(R (R u84 (R (R Z1036 u68 68) u83 83) 84) u88 88)⟩,⟨(R u27 Z1554 27),Z5591,Z7805,(R u27 Z1554 27)⟩,⟨Z2378,(R (R Z6726 u68 68) u111 111),Z2378,Z2378⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u116 (R u114 Z2568 114) 116),(R Z6796 u68 68),(R u1 Z36 1)⟩,⟨Z706,Z3378,(R Z7085 u71 71),Z706⟩,⟨Z1138,Z3868,(R Z7480 u111 111),Z1138⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),(R Z6110 u71 71),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z2779 u38 38) u50 50),(R Z6845 u68 68),(R Z272 u38 38)⟩,⟨Z739,Z3491,(R Z7131 u71 71),Z739⟩,⟨(R u74 Z1350 74),(R Z4782 u8 8),(R (R Z7638 u88 88) u111 111),(R u74 Z1350 74)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6326,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R u121 (R u114 Z2980 114) 121),Z6938,(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z817,Z3633,(R Z7332 u88 88),Z817⟩,⟨(R u85 Z1481 85),(R (R Z4855 u8 8) u120 120),(R Z7707 u111 111),(R u85 Z1481 85)⟩,⟨(R (R u108 (R Z2275 u100 100) 108) u124 124),Z6538,(R (R u108 (R Z2275 u100 100) 108) u124 124),(R (R u108 (R Z2275 u100 100) 108) u124 124)⟩⟩,⟨⟨Z671,Z3204,Z6993,Z671⟩,⟨Z1106,Z3756,(R Z7423 u88 88),Z1106⟩,⟨(R Z1628 u64 64),Z5691,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R Z2404 u43 43),(R (R Z6738 u68 68) u71 71),(R Z2404 u43 43),(R Z2404 u43 43)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u116 (R u114 Z2579 114) 116),(R (R Z6818 u68 68) u88 88),(R u1 Z42 1)⟩,⟨(R u74 Z710 74),Z3385,(R Z7092 u71 71),(R u74 Z710 74)⟩,⟨(R (R (R Z1222 u8 8) u20 20) u23 23),Z3881,Z7514,(R (R (R Z1222 u8 8) u20 20) u23 23)⟩,⟨(R u101 Z1935 101),(R (R Z6150 u71 71) u111 111),(R u101 Z1935 101),(R u101 Z1935 101)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R (R (R Z2880 u52 52) u55 55) u64 64),(R (R Z6869 u68 68) u111 111),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R (R (R Z775 u71 71) u75 75) u95 95) u111 111),Z3550,(R (R Z7147 u71 71) u111 111),(R (R (R (R Z775 u71 71) u75 75) u95 95) u111 111)⟩,⟨(R u91 Z1378 91),(R (R Z4808 u8 8) u115 115),(R (R Z7647 u88 88) u111 111),(R u91 Z1378 91)⟩,⟨(R (R (R Z2058 u100 100) u103 103) u120 120),Z6370,(R (R (R Z2058 u100 100) u103 103) u120 120),(R (R (R Z2058 u100 100) u103 103) u120 120)⟩⟩,⟨⟨(R u27 Z518 27),(R (R (R Z3073 u44 44) u52 52) u64 64),Z6951,(R u27 Z518 27)⟩,⟨Z829,Z3670,Z7345,Z829⟩,⟨Z1504,(R (R (R Z4864 u8 8) u100 100) u120 120),(R Z7724 u111 111),Z1504⟩,⟨(R u101 Z2311 101),Z6606,(R u101 Z2311 101),(R u101 Z2311 101)⟩⟩,⟨⟨Z679,(R u128 (R (R Z3316 u120 120) u124 124) 128),Z7010,Z679⟩,⟨Z1110,Z3811,(R (R Z7429 u88 88) u111 111),Z1110⟩,⟨(R (R Z1653 u88 88) u95 95),(R (R Z5982 u68 68) u88 88),(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,⟨Z2439,(R (R Z6745 u68 68) u71 71),Z2439,Z2439⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R u114 Z2592 114),(R (R (R Z6824 u68 68) u88 88) u111 111),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R u74 Z714 74),Z3432,(R (R Z7112 u71 71) u88 88),(R u74 Z714 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4756 u8 8),Z7525,(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z1939 101),Z6250,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨(R (R (R Z323 u3 3) u8 8) u23 23),(R u121 Z2943 121),(R Z6891 u71 71),(R (R (R Z323 u3 3) u8 8) u23 23)⟩,⟨Z783,Z3589,Z7293,Z783⟩,⟨(R u27 Z1398 27),(R Z4827 u8 8),(R Z7664 u88 88),(R u27 Z1398 27)⟩,⟨Z2117,(R Z6462 u88 88),Z2117,Z2117⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z3158,(R Z6974 u88 88),(R u108 (R u74 Z604 74) 108)⟩,⟨(R (R Z906 u20 20) u50 50),Z3694,Z7356,(R (R Z906 u20 20) u50 50)⟩,⟨Z1539,(R Z4887 u8 8),(R Z7754 u111 111),Z1539⟩,⟨(R Z2353 u38 38),(R Z6716 u68 68),(R Z2353 u38 38),(R Z2353 u38 38)⟩⟩,⟨⟨Z687,Z3351,(R Z7053 u71 71),Z687⟩,⟨Z1114,Z3828,Z7445,Z1114⟩,⟨(R (R Z1737 u38 38) u50 50),(R Z6018 u68 68),(R (R Z1737 u38 38) u50 50),(R (R Z1737 u38 38) u50 50)⟩,⟨(R u128 (R u108 Z2473 108) 128),(R Z6779 u68 68),(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u128 (R u108 Z2478 108) 128),(R (R Z6788 u68 68) u111 111),(R u1 Z6 1)⟩,⟨(R u74 Z703 74),Z3373,(R Z7072 u71 71),(R u74 Z703 74)⟩,⟨(R u85 Z1129 85),Z3861,(R Z7463 u111 111),(R u85 Z1129 85)⟩,⟨(R u37 Z1885 37),Z6070,(R u37 Z1885 37),(R u37 Z1885 37)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z2762,(R Z6840 u68 68),(R (R Z269 u8 8) u38 38)⟩,⟨Z726,Z3472,(R (R Z7123 u71 71) u111 111),Z726⟩,⟨(R Z1330 u10 10),(R Z4772 u8 8),(R Z7633 u88 88),(R Z1330 u10 10)⟩,⟨(R u37 Z1973 37),Z6317,(R u37 Z1973 37),(R u37 Z1973 37)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u71 71) u88 88),(R u121 (R u114 Z2977 114) 121),Z6924,(R (R (R Z404 u68 68) u71 71) u88 88)⟩,⟨(R Z799 u8 8),Z3619,Z7301,(R Z799 u8 8)⟩,⟨(R u91 (R u84 Z1425 84) 91),(R Z4842 u8 8),(R Z7692 u111 111),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R u108 (R u74 Z2159 74) 108),Z6510,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R u128 Z3198 128),Z6984,(R (R Z666 u69 69) u73 73)⟩,⟨(R u87 (R u85 Z1070 85) 87),Z3749,Z7374,(R u87 (R u85 Z1070 85) 87)⟩,⟨(R u27 Z1559 27),Z5601,(R Z7809 u111 111),(R u27 Z1559 27)⟩,⟨Z2380,(R (R Z6733 u68 68) u71 71),Z2380,Z2380⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u116 (R u114 Z2570 114) 116),(R Z6798 u68 68),(R u1 Z38 1)⟩,⟨Z707,Z3380,(R Z7087 u71 71),Z707⟩,⟨Z1140,Z3875,(R Z7501 u88 88),Z1140⟩,⟨(R u101 Z1932 101),(R (R Z6122 u71 71) u88 88),(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨Z288,(R u114 Z2797 114),(R Z6857 u68 68),Z288⟩,⟨Z742,Z3495,(R (R Z7132 u71 71) u111 111),Z742⟩,⟨(R u74 Z1353 74),(R Z4800 u8 8),(R Z7640 u88 88),(R u74 Z1353 74)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6338,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R u121 Z2982 121),Z6943,(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z825,Z3635,(R Z7335 u88 88),Z825⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z4856 u8 8) u124 124),Z7709,(R (R Z1496 u95 95) u125 125)⟩,⟨(R u37 Z2278 37),Z6546,(R u37 Z2278 37),(R u37 Z2278 37)⟩⟩,⟨⟨Z673,(R Z3209 u125 125),Z6995,Z673⟩,⟨Z1107,Z3757,(R Z7424 u88 88),Z1107⟩,⟨(R Z1629 u64 64),Z5736,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R (R Z2408 u43 43) u63 63),(R (R Z6740 u68 68) u71 71),(R (R Z2408 u43 43) u63 63),(R (R Z2408 u43 43) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u116 (R u114 Z2580 114) 116),(R (R Z6819 u68 68) u88 88),(R u1 Z45 1)⟩,⟨Z711,Z3386,(R (R Z7107 u71 71) u88 88),Z711⟩,⟨(R (R (R Z1224 u8 8) u20 20) u23 23),(R (R Z4747 u8 8) u120 120),(R Z7517 u111 111),(R (R (R Z1224 u8 8) u20 20) u23 23)⟩,⟨(R u101 Z1936 101),(R Z6158 u71 71),(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u57 Z2915 57),(R Z6871 u68 68),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R (R (R Z776 u71 71) u75 75) u95 95) u111 111),Z3564,(R Z7149 u71 71),(R (R (R (R Z776 u71 71) u75 75) u95 95) u111 111)⟩,⟨(R (R (R u91 (R (R Z1393 u75 75) u83 83) 91) u95 95) u123 123),(R (R Z4809 u8 8) u120 120),(R Z7649 u88 88),(R (R (R u91 (R (R Z1393 u75 75) u83 83) 91) u95 95) u123 123)⟩,⟨(R (R Z2059 u100 100) u103 103),Z6390,(R (R Z2059 u100 100) u103 103),(R (R Z2059 u100 100) u103 103)⟩⟩,⟨⟨Z565,(R (R Z3076 u44 44) u52 52),Z6956,Z565⟩,⟨(R u1 Z833 1),Z3689,(R Z7348 u111 111),(R u1 Z833 1)⟩,⟨Z1505,(R (R Z4872 u8 8) u120 120),Z7742,Z1505⟩,⟨Z2329,(R Z6610 u111 111),Z2329,Z2329⟩⟩,⟨⟨Z680,Z3322,(R Z7011 u111 111),Z680⟩,⟨Z1111,Z3813,(R Z7431 u88 88),Z1111⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5990 u68 68),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2444,(R Z6764 u68 68),Z2444,Z2444⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R (R Z2619 u35 35) u52 52) u55 55),(R (R Z6826 u68 68) u88 88),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u74 Z715 74),Z3441,(R (R (R Z7113 u71 71) u88 88) u111 111),(R u74 Z715 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4757 u8 8),(R Z7526 u111 111),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z1940 101),Z6254,(R u101 Z1940 101),(R u101 Z1940 101)⟩⟩,⟨⟨Z394,(R (R (R u121 (R Z2945 u105 105) 121) u123 123) u125 125),(R Z6893 u71 71),Z394⟩,⟨Z784,Z3613,(R Z7295 u88 88),Z784⟩,⟨(R u27 Z1400 27),(R Z4831 u8 8),(R (R Z7673 u88 88) u111 111),(R u27 Z1400 27)⟩,⟨(R u108 Z2154 108),(R Z6470 u88 88),(R u108 Z2154 108),(R u108 Z2154 108)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z3178,(R Z6976 u88 88),(R u108 (R u74 Z607 74) 108)⟩,⟨(R (R Z909 u20 20) u50 50),Z3696,(R Z7357 u111 111),(R (R Z909 u20 20) u50 50)⟩,⟨Z1540,(R (R (R Z4898 u8 8) u120 120) u124 124),Z7756,Z1540⟩,⟨(R Z2354 u38 38),(R (R Z6719 u68 68) u88 88),(R Z2354 u38 38),(R Z2354 u38 38)⟩⟩,⟨⟨Z691,Z3352,(R Z7058 u71 71),Z691⟩,⟨Z1115,Z3854,Z7447,Z1115⟩,⟨(R (R (R Z1760 u66 66) u97 97) u100 100),(R Z6030 u71 71),(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R (R Z1760 u66 66) u97 97) u100 100)⟩,⟨(R u108 Z2474 108),(R (R Z6781 u68 68) u88 88),(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u108 Z2479 108),(R Z6790 u68 68),(R u1 Z15 1)⟩,⟨(R u74 Z704 74),Z3375,(R Z7074 u71 71),(R u74 Z704 74)⟩,⟨(R u85 Z1130 85),Z3864,Z7465,(R u85 Z1130 85)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6082 u111 111),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z2776 u38 38) u50 50),(R Z6842 u68 68),(R (R Z270 u8 8) u38 38)⟩,⟨Z728,Z3475,(R Z7125 u71 71),Z728⟩,⟨(R u74 Z1345 74),(R Z4777 u8 8),(R Z7635 u88 88),(R u74 Z1345 74)⟩,⟨Z2011,Z6318,Z2011,Z2011⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),(R u121 Z2978 121),(R Z6934 u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨(R Z801 u8 8),Z3620,(R Z7302 u111 111),(R Z801 u8 8)⟩,⟨(R u91 (R u84 Z1428 84) 91),(R (R Z4844 u8 8) u115 115),Z7694,(R u91 (R u84 Z1428 84) 91)⟩,⟨(R u108 (R u107 Z2250 107) 108),(R Z6514 u111 111),(R u108 (R u107 Z2250 107) 108),(R u108 (R u107 Z2250 107) 108)⟩⟩,⟨⟨(R Z668 u69 69),(R u128 Z3199 128),(R Z6987 u111 111),(R Z668 u69 69)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z3750,(R Z7389 u111 111),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1606,Z5636,(R Z7834 u111 111),Z1606⟩,⟨Z2381,(R (R (R Z6736 u68 68) u71 71) u88 88),Z2381,Z2381⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u116 (R u114 Z2571 114) 116),(R Z6800 u68 68),(R u1 Z39 1)⟩,⟨(R u74 Z708 74),Z3382,(R Z7089 u71 71),(R u74 Z708 74)⟩,⟨Z1141,Z3876,(R Z7506 u88 88),Z1141⟩,⟨(R u101 Z1933 101),(R Z6126 u71 71),(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨Z293,(R (R Z2803 u117 117) u120 120),(R (R Z6858 u68 68) u111 111),Z293⟩,⟨(R (R (R Z771 u71 71) u75 75) u95 95),Z3545,(R Z7134 u71 71),(R (R (R Z771 u71 71) u75 75) u95 95)⟩,⟨Z1355,(R (R Z4803 u8 8) u100 100),(R Z7644 u88 88),Z1355⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z6354 u88 88),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R u57 (R u27 Z3003 27) 57),Z6948,(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z826,Z3641,(R (R Z7338 u88 88) u111 111),Z826⟩,⟨Z1500,(R Z4857 u8 8),(R Z7718 u111 111),Z1500⟩,⟨(R u37 Z2285 37),(R Z6550 u111 111),(R u37 Z2285 37),(R u37 Z2285 37)⟩⟩,⟨⟨Z674,(R u128 (R u127 Z3293 127) 128),(R Z6996 u111 111),Z674⟩,⟨Z1108,Z3784,(R Z7426 u88 88),Z1108⟩,⟨(R u128 Z1648 128),(R Z5970 u68 68),(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨Z2435,(R (R Z6742 u68 68) u71 71),Z2435,Z2435⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),(R u116 (R u114 Z2581 114) 116),(R (R Z6821 u68 68) u88 88),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨Z712,Z3388,(R (R Z7108 u71 71) u88 88),Z712⟩,⟨(R (R Z1225 u8 8) u23 23),(R Z4751 u8 8),Z7519,(R (R Z1225 u8 8) u23 23)⟩,⟨(R u101 Z1937 101),Z6234,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u121 Z2932 121),(R (R Z6875 u68 68) u111 111),(R (R Z298 u66 66) u69 69)⟩,⟨Z777,Z3566,(R Z7160 u71 71),Z777⟩,⟨Z1394,(R (R Z4810 u8 8) u124 124),(R Z7661 u88 88),Z1394⟩,⟨(R (R (R Z2060 u100 100) u103 103) u120 120),(R Z6450 u88 88),(R (R (R Z2060 u100 100) u103 103) u120 120),(R (R (R Z2060 u100 100) u103 103) u120 120)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R (R (R Z3077 u44 44) u52 52) u64 64),(R Z6971 u88 88),(R (R Z588 u10 10) u44 44)⟩,⟨Z883,Z3690,Z7350,Z883⟩,⟨Z1507,(R (R Z4885 u8 8) u120 120),(R Z7743 u111 111),Z1507⟩,⟨Z2342,Z6618,Z2342,Z2342⟩⟩,⟨⟨Z685,Z3339,Z7013,Z685⟩,⟨Z1112,Z3816,Z7436,Z1112⟩,⟨(R Z1734 u38 38),(R Z5998 u68 68),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2450,(R Z6769 u68 68),Z2450,Z2450⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z2753,(R Z6831 u68 68),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u74 Z716 74),Z3446,(R (R Z7115 u71 71) u88 88),(R u74 Z716 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4761 u8 8),Z7540,(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z1941 101),(R Z6302 u88 88),(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u71 71) u88 88),(R u57 Z2949 57),(R Z6895 u71 71),(R (R (R Z400 u68 68) u71 71) u88 88)⟩,⟨Z787,Z3614,Z7296,Z787⟩,⟨(R u91 Z1421 91),(R (R Z4833 u8 8) u115 115),(R Z7675 u88 88),(R u91 Z1421 91)⟩,⟨(R u108 Z2155 108),(R (R Z6474 u88 88) u111 111),(R u108 Z2155 108),(R u108 Z2155 108)⟩⟩,⟨⟨(R u108 Z610 108),(R Z3180 u64 64),(R (R Z6977 u88 88) u111 111),(R u108 Z610 108)⟩,⟨(R u114 (R u84 Z922 84) 114),Z3742,Z7359,(R u114 (R u84 Z922 84) 114)⟩,⟨Z1542,(R (R Z4899 u8 8) u120 120),(R Z7760 u111 111),Z1542⟩,⟨Z2374,(R Z6723 u68 68),Z2374,Z2374⟩⟩,⟨⟨(R u74 Z698 74),Z3353,(R Z7060 u71 71),(R u74 Z698 74)⟩,⟨(R u85 Z1126 85),Z3858,(R Z7448 u111 111),(R u85 Z1126 85)⟩,⟨Z1831,Z6042,Z1831,Z1831⟩,⟨(R u128 Z2475 128),(R Z6782 u68 68),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u128 (R u108 Z2480 108) 128),(R Z6795 u68 68),(R u1 Z16 1)⟩,⟨Z705,Z3376,(R Z7079 u71 71),Z705⟩,⟨(R u85 Z1131 85),Z3866,Z7476,(R u85 Z1131 85)⟩,⟨(R u101 Z1891 101),Z6090,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z2778 u38 38) u50 50),(R (R Z6843 u68 68) u111 111),(R (R Z271 u8 8) u38 38)⟩,⟨Z733,Z3489,(R Z7129 u71 71),Z733⟩,⟨(R u74 Z1347 74),(R (R Z4780 u8 8) u120 120),(R Z7637 u88 88),(R u74 Z1347 74)⟩,⟨Z2028,Z6319,Z2028,Z2028⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R u121 Z2979 121),Z6936,(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R Z803 u8 8),Z3632,Z7304,(R Z803 u8 8)⟩,⟨(R Z1469 u21 21),(R Z4852 u8 8),Z7706,(R Z1469 u21 21)⟩,⟨(R u108 (R u107 Z2256 107) 108),Z6522,(R u108 (R u107 Z2256 107) 108),(R u108 (R u107 Z2256 107) 108)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R u128 Z3200 128),Z6989,(R (R Z669 u69 69) u73 73)⟩,⟨Z1095,Z3754,Z7403,Z1095⟩,⟨Z1620,Z5656,Z1620,Z1620⟩,⟨(R (R Z2403 u43 43) u63 63),(R (R Z6737 u68 68) u71 71),(R (R Z2403 u43 43) u63 63),(R (R Z2403 u43 43) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u116 (R u114 Z2578 114) 116),(R (R Z6801 u68 68) u111 111),(R u1 Z41 1)⟩,⟨(R u74 Z709 74),Z3384,(R (R Z7090 u71 71) u111 111),(R u74 Z709 74)⟩,⟨(R Z1147 u88 88),Z3879,(R Z7509 u88 88),(R Z1147 u88 88)⟩,⟨(R u101 Z1934 101),(R Z6138 u71 71),(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z2875,(R Z6860 u68 68),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R (R Z772 u71 71) u75 75) u111 111),Z3546,(R Z7146 u71 71),(R (R (R Z772 u71 71) u75 75) u111 111)⟩,⟨(R u27 Z1377 27),(R Z4806 u8 8),(R Z7646 u88 88),(R u27 Z1377 27)⟩,⟨Z2052,Z6358,Z2052,Z2052⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R u57 (R u27 Z3014 27) 57),Z6949,(R u74 (R Z511 u66 66) 74)⟩,⟨Z828,Z3663,(R Z7340 u88 88),Z828⟩,⟨Z1501,(R (R Z4861 u8 8) u100 100),Z7720,Z1501⟩,⟨(R u37 Z2291 37),Z6558,(R u37 Z2291 37),(R u37 Z2291 37)⟩⟩,⟨⟨Z675,(R u128 (R u127 Z3300 127) 128),Z6998,Z675⟩,⟨Z1109,Z3787,(R Z7428 u88 88),Z1109⟩,⟨(R u128 Z1651 128),(R Z5974 u68 68),(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨Z2437,(R (R (R Z6743 u68 68) u71 71) u111 111),Z2437,Z2437⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),(R u116 (R u114 Z2583 114) 116),(R (R Z6823 u68 68) u88 88),(R (R Z163 u3 3) u8 8)⟩,⟨Z713,Z3390,(R (R Z7110 u71 71) u88 88),Z713⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4755 u8 8),Z7523,(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z1938 101),(R Z6246 u88 88),(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩,⟨⟨(R (R Z322 u3 3) u8 8),(R u121 Z2934 121),(R (R Z6889 u71 71) u88 88),(R (R Z322 u3 3) u8 8)⟩,⟨Z778,Z3572,(R (R Z7164 u71 71) u111 111),Z778⟩,⟨(R u27 Z1395 27),(R Z4811 u8 8),(R (R Z7662 u88 88) u111 111),(R u27 Z1395 27)⟩,⟨(R (R (R Z2062 u100 100) u103 103) u120 120),(R Z6454 u88 88),(R (R (R Z2062 u100 100) u103 103) u120 120),(R (R (R Z2062 u100 100) u103 103) u120 120)⟩⟩,⟨⟨(R u74 Z603 74),(R u57 Z3112 57),(R Z6972 u88 88),(R u74 Z603 74)⟩,⟨(R (R Z905 u20 20) u50 50),Z3691,Z7354,(R (R Z905 u20 20) u50 50)⟩,⟨Z1513,(R (R Z4886 u8 8) u124 124),Z7745,Z1513⟩,⟨(R Z2351 u38 38),(R (R Z6713 u68 68) u71 71),(R Z2351 u38 38),(R Z2351 u38 38)⟩⟩,⟨⟨Z686,Z3341,(R Z7028 u111 111),Z686⟩,⟨Z1113,Z3823,Z7441,Z1113⟩,⟨(R (R Z1735 u38 38) u50 50),(R (R Z6010 u68 68) u111 111),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R u108 Z2472 108),(R Z6771 u68 68),(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z2755,(R (R Z6834 u68 68) u111 111),(R u37 (R u1 Z212 1) 37)⟩,⟨Z717,Z3469,(R Z7118 u71 71),Z717⟩,⟨Z1307,(R Z4769 u8 8),(R Z7541 u111 111),Z1307⟩,⟨(R u37 Z1960 37),Z6306,(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u71 71) u88 88),(R u57 Z2950 57),(R Z6898 u71 71),(R (R (R Z402 u68 68) u71 71) u88 88)⟩,⟨Z790,Z3615,Z7297,Z790⟩,⟨(R u91 (R u84 Z1422 84) 91),(R (R Z4834 u8 8) u120 120),(R (R Z7679 u88 88) u111 111),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R u108 (R u74 Z2156 74) 108),(R Z6482 u88 88),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩⟩,⟨⟨Z618,(R Z3181 u64 64),(R Z6979 u88 88),Z618⟩,⟨(R u116 (R u84 Z1030 84) 116),Z3743,Z7371,(R u116 (R u84 Z1030 84) 116)⟩,⟨Z1546,Z5100,(R Z7803 u111 111),Z1546⟩,⟨Z2377,(R Z6725 u68 68),Z2377,Z2377⟩⟩,⟨⟨Z700,Z3359,(R Z7065 u71 71),Z700⟩,⟨(R u85 Z1127 85),Z3859,Z7450,(R u85 Z1127 85)⟩,⟨(R u37 Z1879 37),(R Z6054 u88 88),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2476,(R Z6785 u68 68),Z2476,Z2476⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11675 ok11675)
