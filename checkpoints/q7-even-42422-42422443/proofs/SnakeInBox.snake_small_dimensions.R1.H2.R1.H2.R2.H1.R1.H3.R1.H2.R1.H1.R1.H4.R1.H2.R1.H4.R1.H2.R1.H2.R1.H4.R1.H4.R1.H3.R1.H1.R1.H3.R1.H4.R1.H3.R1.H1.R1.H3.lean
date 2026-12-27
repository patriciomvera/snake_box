import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s11561 : Store4 := (node (node (node (node (node (lf 57349) (lf 140750441922744) (lf 3219847) (lf 6174736416)) (node (lf 83418980840616371656237060) (lf 53332690051105) (lf 9298185939426093072448) (lf 83418980840616371656237060)) (node (lf 4362346525) (lf 2056439) (lf 84671522357256) (lf 4362346525)) (node (lf 1515671) (lf 17249050873) (lf 84671925010446) (lf 1515671))) (node (node (lf 2483134469) (lf 48933166964805) (lf 954848889352650780) (lf 753732)) (node (lf 48930482233365) (lf 134155989721314) (lf 1135043453861691488) (lf 48930482233365)) (node (lf 15503515811) (lf 16980549845) (lf 1071931485487562760) (lf 15503515811)) (node (lf 12416622745) (lf 3244315) (lf 78071231709198) (lf 12416622745))) (node (node (lf 13355835527) (lf 1744981) (lf 954855486422417448) (lf 884828)) (node (lf 18143888236565) (lf 66527500738601) (lf 974880) (lf 18143888236565)) (node (lf 12483674284) (lf 1153058410315186360) (lf 103358119804940) (lf 12483674284)) (node (lf 35738221977645) (lf 3227975) (lf 81370034733076) (lf 35738221977645))) (node (node (lf 10604372102) (lf 103972048137830297584173080) (lf 1116987273641721900) (lf 10604372102)) (node (lf 51131384569877) (lf 1639378441399517228) (lf 16577790056) (lf 51131384569877)) (node (lf 1482931) (lf 141304358887647) (lf 15972810764) (lf 1482931)) (node (lf 8523341855) (lf 3244383) (lf 140747824168986) (lf 8523341855)))) (node (node (node (lf 548883) (lf 680003) (lf 7822122132363240767512) (lf 11006607396)) (node (lf 7822230218758660702340) (lf 70925010313249) (lf 963886874261880904) (lf 7822230218758660702340)) (node (lf 1351843) (lf 2056403) (lf 103363220307976) (lf 1351843)) (node (lf 1564839) (lf 3318163) (lf 1152999578522615822) (lf 1564839))) (node (node (lf 10000343173) (lf 48933166964745) (lf 1134992876326617116) (lf 17180917828)) (node (lf 101715094446217) (lf 1892455) (lf 9372081032898448162936) (lf 101715094446217)) (node (lf 101716168319113) (lf 991351) (lf 693635708220506124) (lf 101716168319113)) (node (lf 16711688377) (lf 3522871) (lf 9445624756539425865742) (lf 16711688377))) (node (node (lf 756688309476966532) (lf 51132995510293) (lf 9371972902526925963304) (lf 140752387571806)) (node (lf 15944730714125) (lf 13282128667113555558440) (lf 12013240352) (lf 15944730714125)) (node (lf 33538124849165) (lf 68727732019293) (lf 127550328406028) (lf 33538124849165)) (node (lf 139100906021045) (lf 3260747) (lf 9932865556) (lf 139100906021045))) (node (node (lf 2214715405) (lf 68725718605853) (lf 954862083492184116) (lf 2214715405)) (node (lf 12617752730) (lf 16040911023) (lf 16577839214) (lf 12617752730)) (node (lf 93091568025198314593337380) (lf 2105473) (lf 6174572556) (lf 93091568025198314593337380)) (node (lf 12819325087) (lf 3244397) (lf 11006148640) (lf 12819325087)))) (node (node (node (lf 1204359) (lf 11953940565910645915652) (lf 954846690329395224) (lf 130852890460196)) (node (lf 10671562903) (lf 15504007331) (lf 1035953265466703944) (lf 10671562903)) (node (lf 99517145063587) (lf 1728691) (lf 9127559176) (lf 99517145063587)) (node (lf 2023575) (lf 3260685) (lf 9530015758) (lf 2023575))) (node (node (lf 4764917767) (lf 876635) (lf 9372080982320913285148) (lf 13288439878)) (node (lf 101165338624136) (lf 1908841) (lf 16577003528) (lf 101165338624136)) (node (lf 1044936279962468516) (lf 2023639) (lf 81369766199308) (lf 1044936279962468516)) (node (lf 12819341499) (lf 3547567) (lf 1044913186124136462) (lf 12819341499))) (node (node (lf 92369178402948) (lf 1761367) (lf 9297969755648862617644) (lf 15972810860)) (node (lf 51131384569883) (lf 15638257833) (lf 12617932860) (lf 51131384569883)) (node (lf 12684992677) (lf 114852675792889672658419772) (lf 12616957964) (lf 12684992677)) (node (lf 106115557073053) (lf 3227993) (lf 10335027226) (lf 106115557073053))) (node (node (lf 1204243) (lf 12839492372788973043740) (lf 7896161332227578953792) (lf 1204243)) (node (lf 87421577519247) (lf 2105577) (lf 17181892736) (lf 87421577519247)) (node (lf 103915996881045) (lf 70927023808609) (lf 127550597431308) (lf 103915996881045)) (node (lf 17114325151) (lf 3244399) (lf 720928) (lf 17114325151)))) (node (node (node (lf 872488965) (lf 15436792007) (lf 7084387479601361141788) (lf 12617220156)) (node (lf 14429642899) (lf 59930430971941) (lf 1026937269984690260) (lf 14429642899)) (node (lf 8412526040113556504708) (lf 16980582645) (lf 130851011411976) (lf 8412526040113556504708)) (node (lf 8120639541) (lf 3227925) (lf 127552879132686) (lf 8120639541))) (node (node (lf 11208302727) (lf 7449862223) (lf 92365419773992) (lf 884824)) (node (lf 86871888846994) (lf 66527500755017) (lf 135799215751182) (lf 86871888846994)) (node (lf 11745468579) (lf 1153058410315284712) (lf 10334978060) (lf 11745468579)) (node (lf 35738222026805) (lf 3260741) (lf 84672327663636) (lf 35738222026805))) (node (node (lf 3020005381) (lf 66526426882121) (lf 864785692898099244) (lf 3020005381)) (node (lf 51129505521677) (lf 7449976939) (lf 16577511494) (lf 51129505521677)) (node (lf 12819226767) (lf 140754468946108) (lf 753676) (lf 12819226767)) (node (lf 9298023808194401632412) (lf 3277149) (lf 10335322138) (lf 9298023808194401632412))) (node (node (lf 1220629) (lf 140202699579551) (lf 9371900858127027437632) (lf 1220629)) (node (lf 122608365592719) (lf 2056437) (lf 1071931485486940168) (lf 122608365592719)) (node (lf 93696104730989123072213014) (lf 70926889590849) (lf 666610816082149390) (lf 93696104730989123072213014)) (node (lf 11806492703664705601568) (lf 3539315) (lf 884768) (lf 11806492703664705601568))))) (node (node (node (node (lf 155653) (lf 140750441906360) (lf 3416479) (lf 103365099356196)) (node (lf 6641530511650192507012) (lf 53332690018337) (lf 9298276011418640646208) (lf 6641530511650192507012)) (node (lf 4362346521) (lf 2023651) (lf 693629115579973640) (lf 4362346521)) (node (lf 2023609) (lf 17249018049) (lf 9529720846) (lf 2023609))) (node (node (lf 4630618117) (lf 57729259987013) (lf 8412670146501176623132) (lf 14898937924)) (node (lf 48929945329673) (lf 1099005867797004452) (lf 1144050653250650208) (lf 48929945329673)) (node (lf 15503581351) (lf 16980549813) (lf 999873891315466248) (lf 15503581351)) (node (lf 16711622837) (lf 3326235) (lf 1044913185855406094) (lf 16711622837))) (node (node (lf 1122313) (lf 51133264076869) (lf 8486529186987256873000) (lf 15972810844)) (node (lf 18143888236557) (lf 57731139051561) (lf 2023456) (lf 18143888236557)) (node (lf 12483657890) (lf 8523849851) (lf 4563664908) (lf 12483657890)) (node (lf 68723839311925) (lf 3293511) (lf 103364025614356) (lf 68723839311925))) (node (node (lf 11678113926) (lf 103972048137830297449857048) (lf 1135001672419639340) (lf 11678113926)) (node (lf 51131384569869) (lf 13429788191944845590572) (lf 1466476) (lf 51131384569869)) (node (lf 1532083) (lf 9445881521099734106302) (lf 17180917772) (lf 1532083)) (node (lf 12953575599) (lf 3318163) (lf 846761398515499034) (lf 12953575599)))) (node (node (node (lf 1106053) (lf 11953940565910847266882) (lf 8412471985918548705304) (lf 122056797306916)) (node (lf 7822230220957683957892) (lf 70925010280481) (lf 116554675683400) (lf 7822230220957683957892)) (node (lf 1351717) (lf 2056371) (lf 9127362568) (lf 1351717)) (node (lf 1564823) (lf 3547567) (lf 90169483231246) (lf 1564823))) (node (node (lf 11074084997) (lf 57730333745221) (lf 1144000075715575836) (lf 13288276038)) (node (lf 84122707067016) (lf 61029942616135) (lf 9127223304) (lf 84122707067016)) (node (lf 128105521160357) (lf 2040055) (lf 81366008102924) (lf 128105521160357)) (node (lf 12416524441) (lf 3350935) (lf 1044913185855569934) (lf 12416524441))) (node (node (lf 83572078723204) (lf 16376307922) (lf 9150620980841263448104) (lf 15570141288)) (node (lf 51129237069845) (lf 15638257893) (lf 135804584968224) (lf 51129237069845)) (node (lf 59927477723173) (lf 70926889492573) (lf 11006148620) (lf 59927477723173)) (node (lf 103916399599773) (lf 3342667) (lf 122055723565076) (lf 103916399599773))) (node (node (lf 2214715401) (lf 12839492374438441861204) (lf 9298185932829023305780) (lf 2214715401)) (node (lf 12617752724) (lf 17114718383) (lf 17180917811) (lf 12617752724)) (node (lf 103916265447589) (lf 70927023841401) (lf 127550328700940) (lf 103916265447589)) (node (lf 17114325179) (lf 3309933) (lf 12616957984) (lf 17114325179)))) (node (node (node (lf 1335431) (lf 98531217821735768226848834) (lf 8412670144302153367576) (lf 140748495257636)) (node (lf 10268893319) (lf 1876069) (lf 1117018059967332424) (lf 10268893319)) (node (lf 6641602578041397330052) (lf 8389599349) (lf 122054918258696) (lf 6641602578041397330052)) (node (lf 9076653869361316282518) (lf 3293453) (lf 108861181181966) (lf 9076653869361316282518))) (node (node (lf 4765048839) (lf 12175328519692063621130) (lf 7084324435803647606824) (lf 140750776959046)) (node (lf 85232590831888008332066826) (lf 66527500755045) (lf 1466380) (lf 85232590831888008332066826)) (node (lf 1044928033423917192) (lf 2039929) (lf 81370034634764) (lf 1044928033423917192)) (node (lf 12685107355) (lf 3178821) (lf 9445777878926756741134) (lf 12685107355))) (node (node (lf 106507) (lf 52232775721031) (lf 7084387488397454164012) (lf 17180917868)) (node (lf 18143888187405) (lf 15638241449) (lf 16577429564) (lf 18143888187405)) (node (lf 12617883812) (lf 140754468946164) (lf 557068) (lf 12617883812)) (node (lf 139101174472877) (lf 3277145) (lf 846761396367786010) (lf 139101174472877))) (node (node (lf 1812111379) (lf 12839492374438441811996) (lf 954868680561950784) (lf 1812111379)) (node (lf 105014032031887) (lf 17181819112) (lf 16576610372) (lf 105014032031887)) (node (lf 9002857885867424759972) (lf 70927023808577) (lf 666610812324053006) (lf 9002857885867424759972)) (node (lf 1581121) (lf 3285391) (lf 753696) (lf 1581121)))) (node (node (node (lf 1409359877) (lf 14362927238) (lf 9297996768450533867548) (lf 12617351228)) (node (lf 10671546503) (lf 57731139018789) (lf 1135023662652194900) (lf 10671546503)) (node (lf 11745435815) (lf 16712114405) (lf 140746616209416) (lf 11745435815)) (node (lf 8120639513) (lf 3277077) (lf 9530343438) (lf 8120639513))) (node (node (lf 13355786375) (lf 7449731087) (lf 1026913080728682536) (lf 17180917848)) (node (lf 102265051635858) (lf 66527500754985) (lf 12013699092) (lf 102265051635858)) (node (lf 12550791341) (lf 9445854497302812360888) (lf 846761396367736844) (lf 12550791341)) (node (lf 35738222026797) (lf 3293509) (lf 693635712649740308) (lf 35738222026797))) (node (node (lf 3020136461) (lf 53332287234073) (lf 9150449846254446313516) (lf 3020136461)) (node (lf 51131384602653) (lf 68726792429613) (lf 2023512) (lf 51131384602653)) (node (lf 16040452239) (lf 139105000128700) (lf 14898937868) (lf 16040452239)) (node (lf 9298010295745849426076) (lf 3293533) (lf 10335485978) (lf 9298010295745849426076))) (node (node (lf 83418980732527781374738436) (lf 17047478486) (lf 1116998268757999680) (lf 83418980732527781374738436)) (node (lf 999903581552459926) (lf 2007267) (lf 78074452492296) (lf 999903581552459926)) (node (lf 1515699) (lf 70926889394241) (lf 8559955861018387841038) (lf 1515699)) (node (lf 11806492703664571351072) (lf 3252619) (lf 15972810784) (lf 11806492703664571351072))))) (node (node (node (node (lf 90119) (lf 565315) (lf 3539325) (lf 11006410788)) (node (lf 7822122132367603810436) (lf 70925010313305) (lf 9372062987713613070400) (lf 7822122132367603810436)) (node (lf 6509830169) (lf 2023635) (lf 9127067656) (lf 6509830169)) (node (lf 1564851) (lf 1157564759124410560) (lf 78069889237006) (lf 1564851))) (node (node (lf 4630683653) (lf 40136939708425) (lf 9371900838335818137628) (lf 884804)) (node (lf 48930482233353) (lf 127558718603428) (lf 1144052852273938528) (lf 48930482233353)) (node (lf 57727112224777) (lf 16443547861) (lf 8781650052977196253192) (lf 57727112224777)) (node (lf 12953526441) (lf 3391797) (lf 78072573886478) (lf 12953526441))) (node (node (lf 2751668233) (lf 51133264076821) (lf 9150611973642008690728) (lf 17180917852)) (node (lf 33537319477275) (lf 66527500509225) (lf 135802974158880) (lf 33537319477275)) (node (lf 12483674274) (lf 16980598971) (lf 5905842188) (lf 12483674274)) (node (lf 68723839311917) (lf 3162443) (lf 9932668948) (lf 68723839311917))) (node (node (lf 11678236815) (lf 6376104027) (lf 1144008871808598060) (lf 11678236815)) (node (lf 103914386186389) (lf 1957999) (lf 2023532) (lf 103914386186389)) (node (lf 1466531) (lf 9445881521099733975230) (lf 103360267517964) (lf 1466531)) (node (lf 12953575583) (lf 3309929) (lf 84668301475866) (lf 12953575583)))) (node (node (node (lf 1204357) (lf 11953868501719538221060) (lf 7822284261949826400280) (lf 127554355527716)) (node (lf 7822230220957885309060) (lf 7181492323) (lf 1026937269984591944) (lf 7822230220957885309060)) (node (lf 55528894308389) (lf 1859795) (lf 108860778528776) (lf 55528894308389)) (node (lf 2023615) (lf 3178765) (lf 9445471634152094990350) (lf 2023615))) (node (node (lf 11074183301) (lf 48933166948361) (lf 9298275991627431346204) (lf 13288308806)) (node (lf 101165338640532) (lf 131407277777095) (lf 12013600776) (lf 101165338640532)) (node (lf 128104447385737) (lf 2089207) (lf 9932275724) (lf 128104447385737)) (node (lf 16711622825) (lf 3473729) (lf 78072574050318) (lf 16711622825))) (node (node (lf 92368171745412) (lf 14295908500) (lf 6862999537914772619308) (lf 130857453863016)) (node (lf 33537051025421) (lf 128108608659625) (lf 12013830180) (lf 33537051025421)) (node (lf 59926403915789) (lf 70926889492541) (lf 1044925280483049484) (lf 59926403915789)) (node (lf 139100906021021) (lf 3162451) (lf 140747421515796) (lf 139100906021021))) (node (node (lf 2214699017) (lf 12839366271999406669852) (lf 9298185936127558189114) (lf 2214699017)) (node (lf 1302559) (lf 1958121) (lf 17181335680) (lf 1302559)) (node (lf 103916265447573) (lf 70927023841377) (lf 130849266237452) (lf 103916265447573)) (node (lf 12819226783) (lf 3342701) (lf 557088) (lf 12819226783)))) (node (node (node (lf 1335443) (lf 98530627489893313900199942) (lf 8486457120597125791768) (lf 90167201955876)) (node (lf 14429659287) (lf 59930162520133) (lf 1144039658134208584) (lf 14429659287)) (node (lf 8412490009117514285188) (lf 8121131061) (lf 127552476479496) (lf 8412490009117514285188)) (node (lf 1515577) (lf 3326221) (lf 9530179598) (lf 1515577))) (node (node (lf 9597689991) (lf 6375989319) (lf 8412526037910170271784) (lf 753752)) (node (lf 85232590957988797898440714) (lf 57731273498697) (lf 2023436) (lf 85232590957988797898440714)) (node (lf 1044936279962468488) (lf 70926621024345) (lf 1044916484389896204) (lf 1044936279962468488)) (node (lf 9224227824150620029082) (lf 3195205) (lf 1152999578523238414) (lf 9224227824150620029082))) (node (node (lf 122891) (lf 1108007568553951382) (lf 9297996777246626889772) (lf 6174736452)) (node (lf 51129505521685) (lf 136904835899561) (lf 1466436) (lf 51129505521685)) (node (lf 1433647) (lf 1153060609606975676) (lf 13288128524) (lf 1433647)) (node (lf 139100905906333) (lf 3178845) (lf 84668301180954) (lf 139100905906333))) (node (node (lf 10134659219) (lf 105785658228184424664186958) (lf 9150539929242110165056) (lf 10134659219)) (node (lf 122606218076303) (lf 111830139851395718072385586) (lf 135802974306374) (lf 122606218076303)) (node (lf 9002839869819446395028) (lf 70927023611969) (lf 81373390077966) (lf 9002839869819446395028)) (node (lf 70922862567457) (lf 3309935) (lf 14898937888) (lf 70922862567457)))) (node (node (node (lf 4630585349) (lf 15436669062) (lf 7822284264148849655836) (lf 13288128580)) (node (lf 14429708439) (lf 64328745918533) (lf 1144030862041153620) (lf 14429708439)) (node (lf 15503532199) (lf 16712114357) (lf 8781496930589865377800) (lf 15503532199)) (node (lf 12953526453) (lf 3326229) (lf 140747018862606) (lf 12953526453))) (node (node (lf 10134610055) (lf 102157552558725185994768402) (lf 1035920280117641256) (lf 14898937948)) (node (lf 102265185853586) (lf 57731273269289) (lf 417824) (lf 102265185853586)) (node (lf 102266259734690) (lf 1153058410315284664) (lf 84668569567244) (lf 102266259734690)) (node (lf 68723839311931) (lf 3342661) (lf 9932374036) (lf 68723839311931))) (node (node (lf 9887652997285959254020) (lf 103972048137830297584173128) (lf 9298023798844391161900) (lf 9887652997285959254020)) (node (lf 33537050976269) (lf 1639378441399517284) (lf 2023516) (lf 33537050976269)) (node (lf 1071961176664227982) (lf 140754468896956) (lf 15570108428) (lf 1071961176664227982)) (node (lf 9298023808193998979228) (lf 3342685) (lf 10335518746) (lf 9298023808193998979228))) (node (node (lf 83418980840616371656237074) (lf 14967029918) (lf 1135012667535917120) (lf 83418980840616371656237074)) (node (lf 53328528793625) (lf 2007251) (lf 81372987424776) (lf 53328528793625)) (node (lf 1564857) (lf 70926620958785) (lf 666610817424326670) (lf 1564857)) (node (lf 1153027620231151800) (lf 3408249) (lf 17180917792) (lf 1153027620231151800))))) (node (node (node (node (lf 155655) (lf 581699) (lf 6641530511643681980440) (lf 11006574628)) (node (lf 7822230220957885309074) (lf 53332555800609) (lf 9372081002112122585152) (lf 7822230220957885309074)) (node (lf 6510092321) (lf 2023603) (lf 90169080578056) (lf 6510092321)) (node (lf 1466535) (lf 3252619) (lf 78072573591566) (lf 1466535))) (node (node (lf 4630814725) (lf 57730333745223) (lf 1116978477548699676) (lf 15972810820)) (node (lf 84122774184073) (lf 134155989721252) (lf 9150621013826612281444) (lf 84122774184073)) (node (lf 128104447402121) (lf 16443416757) (lf 9529573388) (lf 128104447402121)) (node (lf 12953526425) (lf 3522869) (lf 1152999578522910734) (lf 12953526425))) (node (node (lf 4899282953) (lf 48933972254741) (lf 9298185926231953539112) (lf 14899052638)) (node (lf 51129505521691) (lf 13282196222757368004680) (lf 16576610336) (lf 51129505521691)) (node (lf 1417261) (lf 17114816699) (lf 6174277644) (lf 1417261)) (node (lf 106115557187757) (lf 3244363) (lf 9932832788) (lf 106115557187757))) (node (node (lf 1006739465) (lf 6241869851) (lf 9297996781644673400884) (lf 1006739465)) (node (lf 10537353364) (lf 13503516619794991923246) (lf 15973376110) (lf 10537353364)) (node (lf 1466515) (lf 9445881518900173848766) (lf 108856349327372) (lf 1466515)) (node (lf 12819325103) (lf 3178861) (lf 84668570075162) (lf 12819325103)))) (node (node (node (lf 1335429) (lf 11953940559313576148996) (lf 954846689523990552) (lf 11006738468)) (node (lf 10268893331) (lf 15504023779) (lf 125351037239368) (lf 10268893331)) (node (lf 55528894341157) (lf 1859763) (lf 9127526408) (lf 55528894341157)) (node (lf 1368215) (lf 3244301) (lf 103363622961166) (lf 1368215))) (node (node (lf 4764803079) (lf 57729259970569) (lf 9372062967922403770396) (lf 127556637229126)) (node (lf 101165338640520) (lf 9076870068535266394278) (lf 9127780360) (lf 101165338640520)) (node (lf 128105521160329) (lf 2023655) (lf 81368424022028) (lf 128105521160329)) (node (lf 16711622809) (lf 3522881) (lf 1152999578523074574) (lf 16711622809))) (node (node (lf 92369178402950) (lf 16376307860) (lf 7084360466799689891884) (lf 140753058660456)) (node (lf 51129237069837) (lf 16712016103) (lf 16577232932) (lf 51129237069837)) (node (lf 59927477723149) (lf 68726792364093) (lf 90167201529868) (lf 59927477723149)) (node (lf 106115557138605) (lf 3211609) (lf 81369766592532) (lf 106115557138605))) (node (node (lf 149535728975880) (lf 12839492374438441861148) (lf 1135012667535720512) (lf 149535728975880)) (node (lf 18144022454287) (lf 2105583) (lf 17180917879) (lf 18144022454287)) (node (lf 101716973625493) (lf 70927023841345) (lf 6174736396) (lf 101716973625493)) (node (lf 17114325167) (lf 3211631) (lf 13288128544) (lf 17114325167)))) (node (node (node (lf 89070240841860) (lf 98531217785703672605851654) (lf 9150539907251877609496) (lf 12617023548)) (node (lf 10671546515) (lf 59930430971973) (lf 1117019159478976584) (lf 10671546515)) (node (lf 8412526037914533249156) (lf 8389566517) (lf 9127690248) (lf 8412526037914533249156)) (node (lf 3825639449) (lf 3457297) (lf 9530212366) (lf 3825639449))) (node (node (lf 10134560903) (lf 7449731143) (lf 8412580081105698816040) (lf 15570108504)) (node (lf 102815008792731) (lf 57731273498665) (lf 135802974158860) (lf 102815008792731)) (node (lf 1044936279962452104) (lf 113643749955258445950943288) (lf 84664543035404) (lf 1044936279962452104)) (node (lf 1548349) (lf 3227973) (lf 693635708623208468) (lf 1548349))) (node (node (lf 221195) (lf 1108007568553853078) (lf 864785691287486508) (lf 7248478276)) (node (lf 33537319477261) (lf 16712016041) (lf 2023492) (lf 33537319477261)) (node (lf 11745419407) (lf 1153060609606975676) (lf 720908) (lf 11745419407)) (node (lf 9298023808194401697964) (lf 3244381) (lf 84668569616410) (lf 9298023808194401697964))) (node (node (lf 10403094675) (lf 105784551419033653416149022) (lf 9298113881832055013440) (lf 10403094675)) (node (lf 122606218043535) (lf 2023669) (lf 9126903816) (lf 122606218043535)) (node (lf 516153) (lf 70926889590881) (lf 666610814739972110) (lf 516153)) (node (lf 96718788228421268288241696) (lf 3482023) (lf 15570108448) (lf 96718788228421268288241696)))) (node (node (node (lf 1409392645) (lf 126458200121478) (lf 9298023790048298139676) (lf 720964)) (node (lf 18143619751945) (lf 59930162274341) (lf 9372081013107238862932) (lf 18143619751945)) (node (lf 11745419427) (lf 16980549861) (lf 999873890375893000) (lf 11745419427)) (node (lf 12416622761) (lf 3162395) (lf 891790796243107854) (lf 12416622761))) (node (node (lf 11208351879) (lf 14430134419) (lf 1116985074618269736) (lf 15570108508)) (node (lf 1286173) (lf 66527500738633) (lf 1466400) (lf 1286173)) (node (lf 11678351522) (lf 1121531563521933496) (lf 262156) (lf 11678351522)) (node (lf 68723570860085) (lf 3162439) (lf 81369766297620) (lf 68723570860085))) (node (node (lf 1171471) (lf 103971162662587912732344344) (lf 9371810775139363586092) (lf 1171471)) (node (lf 51129237020685) (lf 1639370194860933164) (lf 15570722920) (lf 51129237020685)) (node (lf 434227) (lf 2089087) (lf 884748) (lf 434227)) (node (lf 8523358271) (lf 3162463) (lf 122056126218266) (lf 8523358271))) (node (node (lf 83418980840616371454885892) (lf 53332690051161) (lf 1144019866924875840) (lf 83418980840616371454885892)) (node (lf 2214830105) (lf 2007219) (lf 666607517547266056) (lf 2214830105)) (node (lf 1515687) (lf 17249067257) (lf 9445399576558056931342) (lf 1515687)) (node (lf 140750441922748) (lf 3187075) (lf 103360267517984) (lf 140750441922748))))))
set_option maxRecDepth 524288 in
private def p11561 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17562f385d5019e18022f3c0c301b2179a1e2c3b70789026e0f6804b009a026c33980a90236064a0e8c1d103fd06c60c980d1036204f205dc0e501751b0e0d282008d8301041d5821b01da094413b46bf80760132090c0130242087235ec17102250d660a88358855b010415646bb81ca1a4a0a0c1b302811ae611683d28d6f00d433986828167099c06380b28913008c106445d821206cc0a1445587760fac16e440585961012229c3d7076e082a228c1090231113e020821a822f002c08b440384a6088424441f183e20c6205ac073003e02d4201805c889b05242af41bd837a117422881b908a906f60de8453037e113a0dec1bd03861132047c093011e005a35ac3fd00b90b2610282c88d671acc2a84571829e053430141498c360524307454d8a9a0a7c2b841e983da07a40a2438b87160bd210bc315042d1ace0a5854a8d6300b404146af805a021c04281610d5d026e04d809100951a8e3328272892f0f1c1d94393872601721fcc26707f1124612283f287bb06d413843a387460f7221fc20d036a09b221ec16d010502ee03b81b3017510ee1748123055d0b0600b867d023e064a15dc03b055907de020806283bf0dbc0ef81f6856f0adc21f843d056610ea15bc2b705820aec24842b7892e0adc249467b8d4619ea1a3c205068d1abe03a81928d5b090c11086a48d570074121822d0d2a06d410640f781ee0182354c027053e0842352c6a504191a9e124853b0d4b06d41ff466d86960a2413942178332085a1a3c2970cd907ae1a381eb06c51a8e0f480ba8a77009429d46a181ea1a0a339c67300951a5612186948d3f027412b43cf841a0f3c12f469d84720e9a2e9c5d300b919c61ce83dc81a3055c068466f81ee03e40c943ff85020ffa1d4c17d01f505a611b816881e703cc1d4407180e201ea08bc013022d19ae039807a8bff0e641d0408d863a02322f1c2530bc50c9e0418327010905ce0cf81728bc708dc15582128ba70ff4107421584a6085219ec15b028902360d1833c810f023400680868acb092403d4541848e083229dc24904190ffe132826c87e709941f943fb842a08341fbc3bf0765079e0f3869c86c30fdc1fc427b86c209ea1fcc073019602ca04bc0970136005a1fbc39f07850fd61d98267074d0fce13f826c87c70f241eb43df84ca0f2a1e9c24304190f4606f801f00b90f0e12482108013197413380b300120e9a0b4c2ab02d100e601c83c2855b0ab410e43ab808201821adc03b07c50b2611782c8866f007c1fa432981920d6a106c20504190846102821084170814105420f840a083a10bc329066d02d602b80b48427081c1094169840e085a059c0570165057e0af8168842b081c10a405d80a601721d1c3ab07450e761d5839c872f0fdc1cb43cd87e60f4a1e4c3fb07a10f061fd83c0847b0ffc11e43a787fe0e9a1e3c3ff07bd0bd61fc82f4847b0f3411e4233879208ca1e2c3c704650e9e1e28232847f08141178297003a19b204cc23f013106b60d683a68a6f0cb43374405865e19c21b3c22f0cd50d8e1968362867f0cac19f433b86560cea19cc32b06710c661968366823b0cbc08e42af865e0aba04ac33101290956198825484af0cc412b42d587020c62148c2d505210fd602980c900e6101402e43e380560146084801680730f8c1fa4037806e00e40c9404f809e002c02843b1869e09ba1d4c0f1032505e60bc83b1075102e607a80b887b30f642a0853b018e15921ecc3d9018603642f143d98bfe033c2e941b587b20fcc1dc40b98d2e02e2068c159032503360b181e90369031606680d7018a036c29e40cd819a038c0688536819b151c06685d68d3b058c0da413f82b604fa34dc10902851a6605e86978022018234ac28704d919ce04886728d2703d433d439987f60e621cfc39f07fe0eca348c109022d1a3e08481128d1b056c345c03500c50e561d583948d13056c03146878cca09ba342c15b06b11a0e01a80608d030cc4196827a8593007414d81250592083a1c4c389077519fe1f583da8cfb059c0b2801687270e4c1704673809a012c0d580ac87d70f8c1f540af835602ba04cc09904a90d9619681eb06c916de29f80cf0be50f2e1e58232867b0cac19e434186560d02200c0d90bb90ed620083b4880b02cc201c65d07190ff61ca83ab07790ebe1d783b108090e9e19582d506750c7e18f835286330cac0d6831905ae0cea1c5c38b074d0e6e1cd83fc874b032c29b439b88060e921b2c34706c90d7606c85b686b7033c06185c082e705840b9417582c205d21acc109027d0be603d83b9054f0fcc1cd42a586ba0be41ac429186560c6c339420386420d6a090c32f02420a4415740b1854a0bec15340ab8162060405541ff840605f40ff467b80ee02e233cc3250541116622c837308c90f960d5813485930eec164838987120f9233bc3e9076f0fec1db467584c60f3e1da8401079d093e19581ad0681093612682fd049d04de17c8309049504ce099817f026d19ce0d6833e8ce3048c14782ae8cdf027413c81f104aa0c241b2466d841e0e1e1db838707d20b7a335c205052e00741074669852e0b7a333c3910ccb0fcc1ec4663840a0a7c013820e877f0ffc1df46618026003c026465f825a013232ec3ff073d0e4e1f583e30725196e0e680ea8cb3069c056411d823a0aba04ac09504a9) (ReplayFast.packedGroup 6 0x10642668151054200ec26a82c303f1042e176817b05fe0bbc19d830f030e05940b1810b02620a8c0a282e904de137a161c29706160bfc0c2817b02c605840db834d03fa0d54240846b037211b215bc2b70ab10af606f84fc853b0a742a940c186520af429e85330182151a15fc5630696157a15ec2bd074a14aa15ec0d5018e14a215cc0cb0a710ade2f9806d0a210ad62f980690b2d0a762b48556852b17dc034859884fb0ddc1b6842e84e70dc42184271884e10a41b5842a84df0adc13782b505860afc225426f84de0ae415e844484df110c16284a684af00fc031402781b6052c1a780268037006c12286f083f317ac30c825703f2163a12bc55104ae154406c84d309a2026c37a86170056170c301824900fe186a12bc06d0a1107ee142834b04dd07e6034855080ff0a7c03f41c58046038c2e941bf8756018401e8256832f090c2298272804f198c01383b904621a1a013c0270dcd057e18682fb04950436161810d0c1900ee2b1803b0b9a13b427885fd00da01a428d86f50b3900ee01d8628816b01cc01280c905f2122203fc14d07e100ee2b180250bfa034c32282490076192435283ff04ca01a431d83d70d56167411580a1076a0e641db851b006a193c04083c307e6043c309403b8c8a158c2fe80b50c7608b411582210a36193c319803b09de13ac03483f30b3a184c32986a1029a01fc2f040b580d201b42ce851b0d061a84076839f0bc101fe03982670492037c00f83d107e202d419b838d071e0e4414e829f052a03b41cc866504fa01ec03f827104a206fc0cb83490412057a0e0c161033e064a0bbc1fb02ee07e20ddc1bb038a0704233440586e611f2000c22300010fbe06983ee845308a437240b381de0a1c12182670d2a10fc05983d4806f01dc33d8036862308d41884207840e1b8a173c12d0d7d05ce1748404822304440b942ab82a21a6a01cc039046f0aac16c823705cd0c9633c8325061a092a2a7c54f0c4209142e24569844215520a4c5710291153e12382430b91153614d864a8a5f13242b482450a5d132612382430a6511f61b5837108f9125e30f86350492171a1f8c02307e10ce619c854c87e30fc402e4341829a181219cc2970536153a188c25304fe0a3c24b8276827704ec032417f82121b42028c2cf06720d0417d817f055d00de12680770cba0c14188802b006e093403b8050860b0bdc182431186220bfc1254093805a05c408c40918122024c030441f80c607b4030421d8082087220cc16502c6050a1f7c0df0991048620f81bf08310266020844f024202621f3c0db07dd00061a3866900021b4c1f345e38dfe08321f8c601071d02f607a80bc87df0d3c13943b581be0f443338490801300241ea420f844e178a0b4c3ef07e20ed41e0820f000205a2300c3b7042116fe30085be8e13024407d450381b2030c2814707850a1a7233ac335051619d2382c03b04351b660c7817f0159059e01486d90116059c0c94305860a092a381c1af01591c060c8818301590d1e16c83468d971b6c36546e7853e1b9a170c34b05c11bfe1dc82a7010108ce119866504e11bee1f586fa86130c241a943f587ea14ea37ec2d906960b7237dc2d905b905b60b681928d7b008c35e40dd81ba017237cc303054108fe16c823e8def094c13b42e380a60eec1d983bd07d60e9c1ca82e304d2017235ac29304211706011828f01c61ad22dfc5bf0486170237ac02901351bce3628041005219f404d466985b219a2358c0750d610e2e01a83f282bf0e2c0af421784ce085a377c23d04ce1bba2a0c0250a811bc605180cb00f51bbe37183b287471bb41d183f88ddb099c12480cb04d91bae0b780868dd305bc34846e7841e19dc17146e5805e085216bc2d905ad1b8e16c8237074d1b86123839a8dbf099c35546dd8a76092406a86a38d460ee2300c249048e1802358c07701f50b8616c82e08b7309942dc465d81521ac2059c0030cba02ca18dc29f06351b6e14f82970c191b6601480a700ea021236bc18901f51b5604881928d6305bc35846cf82121b3a369c3bf02d11b4600b807501a11b3e0a8866a8d9b054434246cb85b20c6a364c015022511460a884508d8f056c07a80648d3303d434c40998132005a2ebc267018e09b209ec1090366054409e45bb87d60b8a1ffc0d504920ffa1aec15b03ed07a60f480fa86530ca41ae80d301be175a1aec32906ba16ea07bc03d01ed09be13380cf04dd1b1619783310082087a35ec0dd048e0ff602e83fd04190e7e29d839f07f11ae607a80608d4f01dc072802d02e2022a228c02d02e2114234ec33504c502f603b80bc88bb0cc404e819283af075c05b81dc86c3024405641df86de077a10bc02506c1002602b8008816b032405a41998332085a11ec01d0d710826104823c878700941e1438782a2117218dc387041d02661988098835b0c6c0d6468b833a0802166c12d009d09de1328276851f090c1108488823b0a3c166811c8cd700b435e465f81aa1a9a04dc0350d06026c34545b98506094c11a827687e700ac32f43d984ce1a521d7c24307e50e6e060866a862b081c1328235074d0b5e132869c842f0c541cd8216842b08d410a41df86860b5c0ef40c5818a0f621a8c5b9019e14b216bc3af06a1093e16b824e862b0c540af431983de0c62339c08d0231179e18e81a3067d)) (q (ReplayFast.packedGroup 6 0x4ec05e409b8a221904001859709ba1884085809b0dea00ac2e4807d0ab2182403f80d30be5052e1b0866c810b0214043807502d9032e0658236827b0a7c1e14095812a0c3436c82ae81df007c06f856481bb092435183c2816b08b405a4025804a0d42067c1cb0d32039a059c0d5039a19c41ec407b81c60152034c14d0c0d017e0a685068007000c2f8806900bd01c606c80ce80d71acc2264067840a0f7a02fc0030aad015612181f2806f0bf418440258cce0b12001c025000617ec01285ed006e017c0128055048608ac29f85f909120a5c1dc866500d6019c2f4807f01be030c05d85bc80cf00941c3806680d70c1c0e281f880cf07ec2e84055856a151a01bc2ed004a17da013c675030d009603480030ac205ac03485590abe0a1c035824309ee00dc05980250a720bb410583b90cca0f9c0fc83870ab202cc29c82870abe152c013818a806f0a741158272804b14b401280a104860a1c32f86dd079e156c15f825104f5008612280d501421c1c1f1866c8007000c2f98003006e16f429f85f9003e00842e8807b0bd9008600180370042019c28285ed049a01541c381f880ab16f4122853f01be007c2fc81b701ba053c2e086bd03da0e3c2f7825b073201c41ad4037800614fc01080670a0a08ec02a85f905b200dc2e880c304ce17b410282430046085c1d381f907661ad4228403780ee0e1c1ad830703f217bc2e085ec801303640f2400382d608ec03485590abe0a1c12182d9001200dc126852d03ca02840f680030a72017c2ac824305ca04f40ae8410800701a401b852d0142157c0b585590486152c00180ee806f01a411d8559050e05ac121855f05b2002429c817d006e152c14f82e30d52052c1dd82690df500de12182870abe00dc0fc834f07ce0f5c1db830b0aba0bc40bd81ff03ea0a9414e846e83db03ac210414b8296062e05d81f882fb019c03484f682d701a42a9400380060be20aec6d902ba062c0be80ac80cf01ac033853e801b05ac006419981aa02840128287048608841a686dd03fa0ee41a5834f079a06640f6410f853e1bf2077c559049a008414380b104860ce424c4009818e03bc00485d68007035416c834b0cda0f6c1eb83eb07320b8416e810f00050d1e1a5803a84c708ac110862e842f08ec02a82d9069e0d1a0a5c14b06a905a6021821682c308d437b40cb844605a203dc2d90486081411d805504ce098c065807302c20e9c1ce83d500f50b8e102823b00aa0b641ab40218a7e08ec2f485ed0be617e4121820500420b640a6829f05c50de6115822d0a290dae06f849086c319fc37e4357878a1aa21a8c14f00b90a2e145869c8523179c148868e85f30bc401d4169852e05a212fc6c5096d03860a5824901c20d52105c5570416157207ec24901f90476121825e806f039401b40938126047433540b5814602d215dc4c90a6209242b7427d805a0c7206ec14f01b9063e0c786d6819303241a84217857609f405185bc836b175c338839a81fb01cc0128267018e06d41e1821701fa0be201bc171006d0d561a7829f0d520d541dd82310b750d561ee86a8869b08841e942e385c61aa203dc07b0dd90d2622a83c283570a5c0d54145860e051203dc25b00f50d1e102824304650cee1158323852e077a09cc139002d0c2e115820a8577029413ec5f10a1e027c2e340dd803e0372139c2bb0ab9025e0848096837f1a7c0df42718616006a0e4c323068a07241ab41ed850e07b2131c057040a0fd20b0c05502c1003600686c883e7008c1fe41bd84e209f4139842c8377098c20284a106de11ea045c1f3037606f201bc077005a00dc0454185830a0182136c22b067506d61e181b504d906ae12481aa845308f41fb822886770a1c1874321836603aa13bc23504a609fc13b431d80ee005a187c243087d0496092860e861717fc1fc4307829e07e2105c243052e082a0f6c24503d90bfe2ca82430b2d0ba637586ae85cf06cc34c41f5807607d40fc40cf819e1742136c24904d90b1607183b0810303b407a83f90ba101f62a7849680070204001807c8507094438241fb85de07ec01d40c3858a030c200428185020a0c2b742df8be60a142f842c58b6e174215cc29b053e192a0efc0230ba504d60c0818f0269070e0e181de84af055c12b41cd81420732155c1a706c107f601285e28167031c05941cd804a1b820dcc1cd0555048609081b90386106a0d5c3dd0785046e0d5811a8193032415c855883cb14b406a855883c707940f18064839f06740e781fc8587015c10286ee852b0a542a442a38bda01a42c8426f8a9a183a08dc11b02c900e601c820e84330cc419782188193034c06485d084c7128c252837908fd092e190824a831306240be813483db0284131401b80e6006a0d1c4b90d8a13120c3c22b0a81061620f80fa82ff0d3c11e82430d4505ee01582e6811f023c0564167805a05fa0b2c1ed0da9058e18e81a302e9058616c823b0795042e08581470831051601183468217042c0b081450965058627382d909c505160a2816502c20b7c271416189aa008c0c3818502f60c1c0b083e907da0edc1ca821100ba090405f816707de12ea0a2c4e3028a058c0b2838b04dd0596256806d097d058e26f829709a905160858187030a05740b28163028909be266829f09a9042e27182ed0216137c17f82ef061e) (ReplayFast.packedGroup 6 0x4ee0ac8002806b00d4001406580ca000a030c0610005018e031800281eb03d400140418082000a09ac14703ae00c2005c0030016020c3588060824b0494325411d8c6e0a64303406980d218e201cc62d0c7e18f43218641007218d208bc1af02c90096012800281b715640fc80db0a7d0416140854704fe151207dc191031a03ea07fc03b01e306ec078837706e20df424340f181e20dd41bd84a881e3120c1b6848481df076434581da81bb079429f40d583020ea2051c3ab0005027e0fb8002807b000c01e80f100c101ce001807300d602e4060801b049a028c30f86350b8e02cc124809e816b0e7c2ed409f803202ac04f84088167000c01586b68147006c2f8406b80d6039a050c019010317c4036855680e7006c2f8801b0c6a171c30f807d0c0e18e406a807f0aad007e0ad80028037000c07b806b01ce030400d808100e6007c00c868301da09342978421020a096c2e8852b0a8e0e7c2a140818cb20934297842101021072039c06b01ce030400d80728103041c29f4073849a14bc204401f814a028c295401b803e006c2f6401f80d601cc00d85c5003e028405985d880e7188400dc003049a006c00c86a10652039c039809b04860a1c21040738006006c00c86a10d06174404d85bd000603b404083a3073e01cc07783a08037010c15b822d00da008c2df820d07720a9c2de801b0ba201ae0018699064202e202fc6c70005016635c80028067091c05a4031829201aa013c5fb0a7e17e40a285f6804306241f282e880070be411d827305460364010802705c6000c184807f053a05fc00c812d02f61b3c0f681f9060e1702013c02301b2008403c82e3055e0c24136833b04ce0ad2010c2f900be0afc171824d03ea00841b4805904e608ac122828709150086018811d026a009c010816b05fa189411582870db9008608e8245022e00c4019826903f6062c14380a10cda008419a83d7044e0f240e6828304c100ce018811d004e045c07f82850066037207fc1b504f604ec1438196804f058407f834702d605b41158026826b0474018815d026903fe07f830a82bb05f41a5815c82c30bf41a5827a826b045c09a829505fa09a40d5829704620d2209ac13503fa05f414b81c4827706d40b6829703f504d608b8135051206d40b681fb069208c40d54135822e03740fe411d8062085c16282dd05c208dc14b834b051204740cb820a823b036411d403186120afc02f8117047600c40bc824900fe09cc15882f1030e00ac096815d03321afc0e5403183ea08ec13982bf00be045c124807f0cda0f5c1db83c305260a740158030822f037c11d40ff869607ea013c2470142009a059c2870275023e06d808e80bf08ec0bf801880b3058401d405380da006600c82e4804b107c1608062803313dc04d80ff0a2e0064059805f00ba0e3c1db838d0a16081402980590a26141c16b813d09fa009402c851902b61a240328013007a02ec0f440b3804a1b3408b809b0a16145c059811d0486066c0338518823b016428f852109fe092403340b3804a1b3c22882d3004a00b40b880b30d4e1b3c1ac8189026a02cc02c815707ca022407d869680e3099408e40258a1613dc012851100a60784011807103de045c02e41ef840a01641c682d70a2501c601181e10a220164291861b01c601741c88665075e143a012c5170a16009427b80710a09009602c809b0a4a147427c826501c60064012827f0a1d0786183851683370164289411781fe026a059c0b30482016428984f70a2e146404d850b00ce03fe06c850480cf099411c82d900a60814011806705ae08cc1ca83b300ba0b6c108407180e2016428984af0956143c288811700aa143415683788167142c28284f700e2090417782ed0a1e00ec1bc8515091207cc1dc80ff079a0a2a038c517028e053417286850a0d016627b850b0a2e01c4287805909fa0b94183850505ce1404059851080b3145c038814d0a0e042408584b105ca0c1c0a385050d761b3c28185010a22099c02c80f704ae06c409585150a1e09b4285405581b20152038c07105e201c428282ed0a2e00ec28c82d9013603641a58019072501c628a850b05ca143c28b833b00e20ada0cbc22b032d043e050810e82ff01b4139417985e207ea077c25b073203ba0b0c2f1055d006601180190a15047613f830e822f001414740f986c603e408b4071817e01c434982bc822f07bc032410f848e1032047c28702fd00ce14b82ae806304b416683f30cc2023c0d08116800f19dc087400584a608d4110824304fe09941d983b9077e0f1c1e68665042a084c0b0827504ba04741358005000e00c401981e106860c4c0cd8315041205e414682f4856b0c1c15f80bb0569000e00182fe8347000c0d1430b80061692184c0030b350bf6001858685f3000c2cb42e5800613ea171c0030b290b86001857e85bb000c2be42c5800615ca15fc0030ae90ad60018580855f000c2cc429d8006162a037c00300dd09ee001858884e7000c2c142698006161211dc0030a4d08de0018576842f000c2bd420b800615e20fec0030b4107ee00185a683eb000c2c841ed8006164a0e6c0030b3d072e00185a8838b000c2d541b5800616ca0c5c0030b45061e001858c82fb000c2d6416d800616d20b5c0030b61057600185ae827709140da400b8022002c04140bd81ea))) (q (q (ReplayFast.packedGroup 6 0x1403a8001010d02ae085832b01f1029e17b830106a5021e085868101f101d60028011000201d2032c0a700f10016002836900e6015c1b280a2804f0004013400580c6075403e824d00ca001420e4065849a01941ba800508490196210810100c9018e126807d00c6021c24e836f0935021e1ba837b093d018e23c847706da11ca001c04706d207440ff80a10132074c0d481a7000606f4002800100d5000e05081a703fe071c0bd81cf03a2018c0398087026e028c001406383fe071c0518056808f0da40008047014202640d3804e808f000404980630216011c19680a701f201ca053c36905d6015a023c04708ca117c08382de808f011c1b480a1034e026405340a981260182023c0470152011c1b4824f06be02aa054c36f06ea0dcc23182d508c1011e0008047014e024402080290e060dcc1ba8460808f029c1af843308ae011c0208029015202ae22d837108b102a60488702814f000402740a5827e004c0ae40a382ba004c0c2405f80be014a04bc02b012d01ae014802680a301440358192814305ec100409f821605c422e8060813305ec3614093800200d201fc03f028a018a037c06f011f01b40134085806a01bc0124005800a019606e80650be50166000803500b1020601a80290cfa01e40f3830101f101fe2ac855f0aae006c08580530a7e12d40fc808f01f10136015804d008101e601a806280eb00d4014813900c5010e020811b0033010c00c404180820062013c0270031013e027801880e3029c00c406f81520062036c129003101ae097801880a3049c00c404d825a0062014c029003100ae0158018806b00d400c404b819e03aa008c077002101261958116808b098c0294043806a012a020c0350099009e01a804880430004037401d843213d2004c21909b100160f2800901a61722000c00502f201ac002817900020104029801d0042181c306822d05e20b4410d803b04a201143044021800a028c0bc8043013e05cc0208053003a008417882d1043600ec29b8251004e18e4320822d008b090c1428439008a0f3a013c053053e009c24a848f06e2124a010c0210002014c00e864d0c6e192c11680510d95010e010800100a6007402182cf0c9a1834325863705b208b418d8051829a1572021c02100a20e041bf8383000a086404f80a30216048c08b833302e60aa4000804300a60ac409985e708760bec19f819500da183c09282b9088e10d421b840b08920c5c08181c280db08bc15886db06ce0e24163406b800a027c158843b00a608bc0b982a900020b240af86070c1e182436d82430919019606f85bc80bf1b6c137403381b607e407180d70be5009e116808080030004002804102e2027c0a2810b0146059422e812b02f20b2c013802d0dd1009e0398043049a01f40b480ab08220adc017808080030004010c189000900060028219013e0514051810b006605b4020805901ee0424021805300da01cc016805f02de07e406280e90142009c052802102261a440a3829303be0002010c16f015e06940108407026e080c066812080bf00cc039802d000a03dc04f8145008205c410c80430216054422886cf015e0c94148808502a2086404f81450146042c0b68109008201ac3678093034a087c13c81b9070a03fa019c109000a028c076805300be01b4019802d013100ce02980650b9215642ee80330c690196064806480db08bc116863680cb014c03280b50b8d0196029801d00e2172c13885de80bf00140208053008609f41268169015601f4040822d081d00be13f82870be9000600085588023004403a8180800b00bc02985550ab200142ad82290aad0016017853f0ab2014c002805f00c9001601780050abd01962ab80c70dbe14e2002c02f0ac214fc2ac800500a6019429c80bb03f2023c2ab4065805e15542ac80530586155a002c0050a5a00be002802f00da16f2017c06500da17e40368043056e0204029801d047a090c11483bd0bea0e54017805d00fe0c1c2f480bb02fa174416185fa80cb01b42f7402f817e055c0614005800a00bc03c80730c7900be01780050c5900be029801d044a00bc11a8081048e094c1fd405783e20c64032400580a60014112822d0c55001603c8073000a17d4036855a800b014c29d83b90cca0ffc2f784c1097a00142f840538c42014c2f680570c3a187c00d81610166006202bc05301fa052407a85d900ae099c0b58627040e18920b5c5ed0aa601b40bf80188293052400c85ed016701b42a940538bda188c2a9805301fa0f1c0a480ed0c3e16e430e81610b8a02cc3128341076903f62a9861f09ae042c0b5862301fa006a0b5c5530c3e0f5426b810b06d6171407ec5ed00da03e60b580188003157429c855f0aa6158414b800101fa14b2000c553047e000400c81610aa9031e0618559018e14e2001c0f9000506361738002831706fc00140bd817a000a067c0cf000506261ae8002830f097c00140998132000a0c2c33d000506060c2800282ff1a34001417d8d9a000a09fc13f000505ee0f18002812302440014179843a000a0b8c41f0005059e0b3800281ef03dc001416d8cde000a0b5c6f500050596227800282c31bcc001415d8d12000a079c0f30005056e0d8800282b31b0400141578d26000a068c0d1000502e605c800282931a0c001403f807e000a0a2c1570005) (ReplayFast.packedGroup 5 0x42c0684015800e11d2008c00708e1003e1e38158800f008401b8003005a000417880410216001c029802900f200d40228015002e004403f809b0066003c018404580a6137427284db096a053c03d4015802a00dc0008029005a010c0358047008a020a023c03700020054021806b00f2047c0168041006a01840b88029021603a405b803d01e60704047808902a604dc101808a801700540058045864e0442021c02900e20212020c02d03f100ee085800e805b000400182f1006e042c016818301f100b6016803f006e00a40988040805b00dc085802d08a2000401a8079009a01bc0b382f70df100ce06c80070066015431c4037800200ec3808036807701f412680210206041c20840378122008405681a1021601e401a8061023601f41268107006e000c17880b1088211a424c810d091500de01a806100f2042c010804d0056040c021807d049a0cbc17b83030656138438082a1082e105415984128007000c01d4033864607cc12186368043000c01981b702ee0eb41cb8020806707e400080530bf214fc019814f006e17a402685f7067617c201bc5f903f217cc261800100a603842de8027805200d403080790027042c021400f805200d40378166800b04240a8815a8007014c0018147014a004c00280bf0002003c01b80030216009c0a684cf01f1009e08584e501f1003e04d80370a7e155c2a585610abe090c14f814a800b000c007800500b6031c29f40058126004c00180370062051c052800506d205c407781eb000202ac0de4013800600dc018800f01ce01cc05483690006051c0528057000a00dc06a80a103ba058c078400f807e000c0a380a5000a00dc1b48031028206cc0c6813b00ae03bc0728143000600dc00283690026003c0308045008e02840d38026808f000c0028037026a058c0314045807a026409a819f03820bdc0ba4037806e012c0238003028e00141b48109008a045404c80f08097011c001814706d200dc0848672808f00dc001814700961a3c0238369021201140468063800a03c2025c04706d2000c0a38109008a00140d680f0808f0da401b809906d2000c0a3868f033a0282022c0a503d6050a01bc0010055001600281090006051c1b4800100561a6c1a281c9063e0462003c0f90432011426d40058006051c0528053000a155c2b0854b0ab2090c2af80070d51001600180690006051c029800506d200dc12580a70216000401a807901360184121828501f2010c00784210cb6050a002c05b0007000c0238369000a012c152800100ca018c05580f080970da4025800100e602040518153009a0bca025c0b9017a012a002c003008e)) (q (ReplayFast.packedGroup 4 0x360548001000e002407d80730986133c02984e5013605340194009800a004401b801f001a014c27084e9001201140654011800a1394006c037000202a404b803b0042006c06a40058c6e004431c80070152024c000802b003a051c183803f0212025c26d8005002e01b4006401d800e00dc00080a9005600b414b85d503be088c00e8012805b00dc0008007008e195427985e504ce0cdc01d85ce802318dc00a802d023a0044029402d802a185432b829b0021005603480068023001c00085d503be0fc4111801d004e01f2003c001000e004401480728023001c01b800101521a0400940078ab6011c01b80030092001c2ab80110ace09dc1f083c1003e15b410782f10ad50046054800302ca05e404e8255061a0bc421d8036800f00040038029006e000405480490aae090c0098331030e0c142014007800e041415d824d0915001e01b8001009600fc00f8557020a093415d822b0442061c008804f000e03040738420800f02a40208001007a00b401a81a50a6a001c2a44011815200dc001824d055600c400a82590022062c0bc82f10129012e00080270aae08840c340498002026a023c0ed015101160aa80368083024c0b84037800201e2019c10b006500160858004806b042c028403182160122003c007021d00b608580f28043) (q (ReplayFast.packedGroup 3 0x131c18884ca8017001c006804901be03642de400980060024049800100820014014831d00ee010c012806b087a002a006c053000e00dc00080050046003400a801f013600bc12180110bf2191c32886ad04ca0ebc11c8631001e0f52008c03700020014003801f0136053430580670c210036000809b000e0014011805d072219940068243075e0fc4305829f0c8d00360038001004601741c783b70c72181c26d813d004e171a004c03d0005001602c800380060bc402980a90082024c0008037008a00240588005001a03540c787090262027c0358165049a0304073801f0072090c02f8422801b0004006802700e5) (ReplayFast.packedGroup 1 0xdc054800100060014015801280070004001800500561c0400c40038126000c002810904f900160038047000a003405f80530092036400580090346)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11561 : (runProg 5 (evenMask 217) (s11561,get4 s11561 0) p11561).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  intro h8 h24 h80 h85 h88 h102 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u38 := (R u102 Z1905 102)
  have u98 := (R u104 (R u102 (R u101 Z1932 101) 102) 104)
  have u110 := (R u104 (R u102 (R u101 Z1933 101) 102) 104)
  have u118 := (R u104 (R u102 (R u101 Z1934 101) 102) 104)
  have u70 := (R u104 (R u102 (R u101 Z1935 101) 102) 104)
  have u40 := (R u104 Z2011 104)
  have u100 := (R u120 (R u104 (R u102 Z2049 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2051 102) 104) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s11561 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1657 u80 80) u88 88),Z3868,(R (R (R Z7468 u80 80) u108 108) u110 110)⟩,⟨Z485,Z2439,Z5741,Z485⟩,⟨(R u8 Z791 8),(R u121 Z2935 121),(R (R Z6767 u24 24) u88 88),(R u8 Z791 8)⟩,⟨(R u91 Z1381 91),(R u120 Z3301 120),(R (R Z7056 u24 24) u88 88),(R u91 Z1381 91)⟩⟩,⟨⟨(R u1 Z41 1),Z1820,(R Z5158 u112 112),(R (R (R (R Z7646 u24 24) u88 88) u98 98) u110 110)⟩,⟨Z578,(R (R Z2588 u98 98) u118 118),(R Z5850 u112 112),Z578⟩,⟨(R u91 Z977 91),(R u121 Z2978 121),(R Z6867 u108 108),(R u91 Z977 91)⟩,⟨(R u91 Z1423 91),Z3445,(R (R Z7130 u98 98) u108 108),(R u91 Z1423 91)⟩⟩,⟨⟨(R u65 Z127 65),Z2117,(R Z5383 u112 112),(R (R (R (R Z7675 u24 24) u88 88) u110 110) u118 118)⟩,⟨Z672,Z2662,(R (R (R Z6303 u24 24) u80 80) u88 88),Z672⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R Z3103 u108 108),(R (R Z6935 u70 70) u80 80),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨Z1511,Z3645,(R (R Z7196 u80 80) u110 110),Z1511⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z2246,(R Z5491 u112 112),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z690,(R (R Z2777 u38 38) u56 56),(R (R Z6480 u24 24) u88 88),Z690⟩,⟨(R u121 (R u91 Z1284 91) 121),Z3245,(R (R (R Z6980 u24 24) u70 70) u88 88),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u27 Z1572 27),Z3753,(R (R Z7342 u24 24) u88 88),(R u27 Z1572 27)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u37 (R u1 Z1677 1) 37),Z4912,(R (R (R Z7506 u24 24) u88 88) u110 110)⟩,⟨Z509,Z2451,(R Z5753 u100 100),Z509⟩,⟨(R u85 (R u65 Z862 65) 85),(R u121 Z2940 121),(R (R Z6818 u24 24) u88 88),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1387 91),Z3326,(R Z7081 u80 80),(R u91 Z1387 91)⟩⟩,⟨⟨(R u65 Z63 65),Z1827,(R Z5176 u112 112),(R (R (R Z7651 u24 24) u88 88) u98 98)⟩,⟨Z605,Z2594,Z5872,Z605⟩,⟨Z1029,(R u57 (R u27 Z3003 27) 57),(R Z6901 u70 70),Z1029⟩,⟨(R u91 Z1427 91),Z3579,Z7144,(R u91 Z1427 91)⟩⟩,⟨⟨(R Z188 u72 72),Z2135,Z5407,(R (R Z7681 u24 24) u88 88)⟩,⟨Z676,(R Z2670 u56 56),(R (R Z6326 u80 80) u110 110),Z676⟩,⟨Z1112,Z3166,(R (R Z6942 u70 70) u80 80),Z1112⟩,⟨Z1533,Z3666,(R (R (R Z7232 u24 24) u88 88) u110 110),Z1533⟩⟩,⟨⟨(R u8 Z355 8),Z2339,(R Z5618 u112 112),(R u8 Z355 8)⟩,⟨(R (R (R Z721 u70 70) u80 80) u110 110),(R u120 Z2839 120),(R (R Z6488 u24 24) u88 88),(R (R (R Z721 u70 70) u80 80) u110 110)⟩,⟨Z1329,Z3264,(R (R (R Z6995 u70 70) u98 98) u110 110),Z1329⟩,⟨(R u91 Z1591 91),Z3813,(R (R (R Z7399 u24 24) u80 80) u88 88),(R u91 Z1591 91)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1737 u38 38),(R Z5022 u112 112),(R (R Z7510 u24 24) u88 88)⟩,⟨(R u91 Z544 91),(R u121 Z2529 121),(R Z5774 u100 100),(R u91 Z544 91)⟩,⟨Z911,(R u121 Z2944 121),(R (R (R Z6823 u24 24) u88 88) u110 110),Z911⟩,⟨(R u91 Z1392 91),Z3376,(R (R (R Z7108 u24 24) u88 88) u98 98),(R u91 Z1392 91)⟩⟩,⟨⟨(R u1 Z103 1),(R u37 Z1885 37),Z5192,(R (R (R Z7657 u24 24) u88 88) u118 118)⟩,⟨(R (R Z617 u80 80) u108 108),Z2647,(R (R Z5984 u24 24) u88 88),(R (R Z617 u80 80) u108 108)⟩,⟨(R Z1037 u88 88),(R u121 (R u91 Z3041 91) 121),(R (R Z6910 u70 70) u108 108),(R Z1037 u88 88)⟩,⟨(R u85 Z1475 85),Z3620,(R Z7167 u118 118),(R u85 Z1475 85)⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z2170,Z5441,(R (R (R Z7685 u24 24) u88 88) u118 118)⟩,⟨Z681,(R u120 Z2680 120),(R (R Z6450 u24 24) u88 88),Z681⟩,⟨(R u85 Z1126 85),Z3180,(R (R (R Z6971 u24 24) u70 70) u88 88),(R u85 Z1126 85)⟩,⟨Z1540,Z3727,(R (R (R Z7295 u24 24) u80 80) u88 88),Z1540⟩⟩,⟨⟨Z406,(R Z2354 u38 38),Z5717,Z406⟩,⟨Z761,(R u120 (R u104 Z2902 104) 120),(R (R Z6492 u24 24) u88 88),Z761⟩,⟨Z1350,Z3270,(R (R Z7031 u70 70) u118 118),Z1350⟩,⟨(R u91 Z1598 91),Z3821,(R (R (R (R Z7427 u24 24) u80 80) u88 88) u108 108),(R u91 Z1598 91)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z1812 u97 97) u100 100) u103 103),Z5127,(R (R (R Z7637 u24 24) u88 88) u110 110)⟩,⟨(R u91 Z554 91),Z2554,(R Z5796 u112 112),(R u91 Z554 91)⟩,⟨Z934,(R u121 Z2973 121),(R (R Z6827 u24 24) u88 88),Z934⟩,⟨(R u27 Z1398 27),Z3415,(R (R Z7114 u24 24) u88 88),(R u27 Z1398 27)⟩⟩,⟨⟨(R u65 Z117 65),(R u37 Z1972 37),(R (R Z5375 u100 100) u112 112),(R (R (R (R Z7670 u24 24) u88 88) u108 108) u118 118)⟩,⟨(R (R Z666 u69 69) u109 109),Z2655,(R Z6112 u80 80),(R (R Z666 u69 69) u109 109)⟩,⟨(R u85 Z1069 85),(R Z3099 u108 108),(R (R (R Z6920 u24 24) u70 70) u88 88),(R u85 Z1069 85)⟩,⟨Z1501,Z3637,(R (R Z7176 u24 24) u88 88),Z1501⟩⟩,⟨⟨(R u8 Z259 8),Z2231,(R Z5457 u112 112),(R u8 Z259 8)⟩,⟨Z686,(R u37 Z2703 37),(R (R Z6460 u24 24) u88 88),Z686⟩,⟨(R u85 Z1188 85),(R (R Z3208 u110 110) u118 118),(R (R (R (R Z6976 u24 24) u70 70) u88 88) u110 110),(R u85 Z1188 85)⟩,⟨Z1550,Z3746,(R (R (R Z7333 u24 24) u88 88) u98 98),Z1550⟩⟩,⟨⟨Z459,Z2427,Z5724,Z459⟩,⟨Z770,(R u121 Z2931 121),(R Z6729 u70 70),Z770⟩,⟨(R u27 Z1377 27),Z3277,(R Z7046 u108 108),(R u27 Z1377 27)⟩,⟨(R Z1630 u24 24),Z3841,(R (R (R (R Z7431 u24 24) u80 80) u88 88) u118 118),(R Z1630 u24 24)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1658 u80 80) u88 88),Z3875,(R (R Z7501 u24 24) u88 88)⟩,⟨Z506,Z2442,Z5750,Z506⟩,⟨(R u8 Z794 8),(R u121 Z2936 121),(R Z6773 u110 110),(R u8 Z794 8)⟩,⟨(R u91 Z1382 91),(R u120 Z3308 120),(R (R (R Z7070 u24 24) u80 80) u88 88),(R u91 Z1382 91)⟩⟩,⟨⟨(R u1 Z42 1),Z1821,Z5159,(R (R (R Z7647 u24 24) u88 88) u98 98)⟩,⟨Z580,(R Z2589 u118 118),(R Z5851 u112 112),Z580⟩,⟨(R u91 Z980 91),(R u121 Z2979 121),(R Z6875 u118 118),(R u91 Z980 91)⟩,⟨(R u91 Z1424 91),Z3449,(R Z7133 u98 98),(R u91 Z1424 91)⟩⟩,⟨⟨Z141,Z2128,Z5403,(R (R (R Z7676 u24 24) u88 88) u110 110)⟩,⟨Z673,Z2663,(R (R (R Z6304 u24 24) u80 80) u88 88),Z673⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R u57 Z3106 57),(R (R (R Z6936 u70 70) u80 80) u98 98),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨Z1513,Z3649,(R (R Z7227 u24 24) u88 88),Z1513⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z2249,(R Z5492 u112 112),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z691,(R Z2778 u38 38),(R (R (R Z6482 u24 24) u88 88) u118 118),Z691⟩,⟨(R u121 (R u91 Z1293 91) 121),Z3259,(R (R (R Z6981 u24 24) u70 70) u88 88),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u91 Z1584 91),Z3756,(R Z7347 u110 110),(R u91 Z1584 91)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z1733 u38 38),Z4946,(R (R Z7507 u24 24) u88 88)⟩,⟨Z510,Z2454,(R (R Z5754 u100 100) u112 112),Z510⟩,⟨Z883,(R u121 Z2941 121),(R (R (R Z6819 u24 24) u88 88) u98 98),Z883⟩,⟨(R u91 Z1388 91),Z3339,(R (R Z7083 u24 24) u88 88),(R u91 Z1388 91)⟩⟩,⟨⟨(R u65 Z64 65),Z1832,(R Z5177 u112 112),(R (R (R Z7653 u24 24) u88 88) u108 108)⟩,⟨(R (R Z613 u80 80) u108 108),Z2600,(R (R Z5981 u24 24) u88 88),(R (R Z613 u80 80) u108 108)⟩,⟨Z1030,(R u121 (R u91 Z3029 91) 121),(R (R Z6902 u70 70) u80 80),Z1030⟩,⟨(R u91 Z1428 91),Z3613,(R Z7154 u108 108),(R u91 Z1428 91)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R (R (R Z2164 u98 98) u108 108) u110 110),Z5409,(R (R (R Z7682 u24 24) u88 88) u118 118)⟩,⟨Z678,(R u120 Z2674 120),(R Z6332 u80 80),Z678⟩,⟨Z1113,Z3172,(R (R (R Z6947 u24 24) u70 70) u88 88),Z1113⟩,⟨Z1534,Z3670,(R (R Z7233 u24 24) u88 88),Z1534⟩⟩,⟨⟨(R u8 Z358 8),(R Z2350 u38 38),Z5641,(R u8 Z358 8)⟩,⟨(R (R (R Z723 u70 70) u80 80) u110 110),(R u120 Z2841 120),(R (R Z6489 u24 24) u88 88),(R (R (R Z723 u70 70) u80 80) u110 110)⟩,⟨Z1344,Z3265,(R (R Z6997 u70 70) u98 98),Z1344⟩,⟨(R u91 Z1592 91),Z3816,(R (R (R Z7423 u24 24) u80 80) u88 88),(R u91 Z1592 91)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1786,Z5023,(R (R Z7511 u24 24) u88 88)⟩,⟨(R u91 Z546 91),Z2541,(R Z5776 u100 100),(R u91 Z546 91)⟩,⟨Z930,(R u57 Z2947 57),(R (R Z6824 u24 24) u88 88),Z930⟩,⟨(R u91 Z1393 91),Z3378,(R (R Z7109 u24 24) u88 88),(R u91 Z1393 91)⟩⟩,⟨⟨(R u1 Z104 1),(R (R u37 Z1888 37) u38 38),Z5316,(R (R Z7659 u24 24) u88 88)⟩,⟨Z640,Z2649,(R (R (R Z6054 u24 24) u70 70) u88 88),Z640⟩,⟨(R Z1038 u88 88),Z3052,(R (R Z6911 u70 70) u110 110),(R Z1038 u88 88)⟩,⟨(R u85 Z1481 85),Z3632,Z7169,(R u85 Z1481 85)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z2175,Z5443,(R (R (R Z7686 u24 24) u88 88) u118 118)⟩,⟨Z682,(R u120 Z2686 120),(R (R Z6452 u24 24) u88 88),Z682⟩,⟨(R (R (R Z1147 u70 70) u88 88) u118 118),(R (R Z3205 u110 110) u118 118),(R (R (R (R Z6972 u24 24) u70 70) u88 88) u98 98),(R (R (R Z1147 u70 70) u88 88) u118 118)⟩,⟨Z1541,Z3729,(R Z7296 u80 80),Z1541⟩⟩,⟨⟨(R u1 Z411 1),(R Z2355 u38 38),(R Z5718 u112 112),(R u1 Z411 1)⟩,⟨Z764,(R u120 (R (R Z2907 u88 88) u118 118) 120),(R (R Z6544 u98 98) u108 108),Z764⟩,⟨Z1355,Z3271,(R Z7038 u80 80),Z1355⟩,⟨Z1606,Z3823,(R (R (R (R Z7428 u24 24) u80 80) u88 88) u110 110),Z1606⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z1813 u97 97) u100 100) u103 103),Z5136,(R (R (R Z7640 u24 24) u88 88) u118 118)⟩,⟨(R u91 Z555 91),Z2557,(R Z5800 u112 112),(R u91 Z555 91)⟩,⟨(R u91 Z967 91),(R u121 Z2974 121),(R (R Z6828 u24 24) u88 88),(R u91 Z967 91)⟩,⟨(R u27 Z1404 27),Z3417,(R (R (R Z7115 u24 24) u88 88) u118 118),(R u27 Z1404 27)⟩⟩,⟨⟨(R u65 Z118 65),(R u37 Z1974 37),(R Z5376 u100 100),(R (R (R Z7672 u24 24) u88 88) u108 108)⟩,⟨(R (R Z669 u69 69) u109 109),Z2656,(R (R Z6186 u24 24) u88 88),(R (R Z669 u69 69) u109 109)⟩,⟨(R u85 Z1070 85),Z3100,(R Z6921 u70 70),(R u85 Z1070 85)⟩,⟨Z1502,Z3639,(R Z7182 u110 110),Z1502⟩⟩,⟨⟨(R u8 Z261 8),Z2241,Z5461,(R u8 Z261 8)⟩,⟨Z687,Z2771,(R (R (R Z6468 u24 24) u88 88) u108 108),Z687⟩,⟨(R u85 Z1190 85),(R (R Z3209 u110 110) u118 118),(R (R (R Z6977 u24 24) u70 70) u88 88),(R u85 Z1190 85)⟩,⟨Z1551,Z3747,(R (R (R Z7336 u24 24) u88 88) u108 108),Z1551⟩⟩,⟨⟨Z481,(R (R (R Z2429 u103 103) u109 109) u112 112),(R Z5735 u112 112),Z481⟩,⟨(R Z773 u80 80),(R u121 Z2932 121),(R (R Z6736 u24 24) u88 88),(R Z773 u80 80)⟩,⟨(R u91 Z1378 91),Z3280,Z7049,(R u91 Z1378 91)⟩,⟨(R Z1632 u24 24),Z3854,(R (R (R Z7432 u24 24) u80 80) u88 88),(R Z1632 u24 24)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u37 (R u1 Z1666 1) 37),Z3879,(R (R (R Z7502 u24 24) u88 88) u98 98)⟩,⟨Z507,Z2447,Z5751,Z507⟩,⟨(R u8 Z795 8),(R u121 Z2937 121),(R (R (R Z6781 u24 24) u80 80) u88 88),(R u8 Z795 8)⟩,⟨(R u91 Z1383 91),(R Z3313 u112 112),(R (R Z7072 u80 80) u98 98),(R u91 Z1383 91)⟩⟩,⟨⟨(R u1 Z44 1),Z1822,Z5164,(R (R (R (R Z7649 u24 24) u88 88) u98 98) u118 118)⟩,⟨Z583,(R (R Z2590 u98 98) u118 118),(R Z5852 u112 112),Z583⟩,⟨Z1005,(R u121 Z2980 121),Z6876,Z1005⟩,⟨(R u91 Z1425 91),Z3564,(R (R Z7134 u98 98) u118 118),(R u91 Z1425 91)⟩⟩,⟨⟨(R u8 Z158 8),Z2130,Z5405,(R (R (R Z7677 u24 24) u88 88) u110 110)⟩,⟨Z674,Z2667,(R Z6316 u80 80),Z674⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R u121 Z3138 121),(R (R (R Z6939 u70 70) u80 80) u108 108),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨Z1515,Z3661,(R (R (R Z7228 u24 24) u88 88) u98 98),Z1515⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R u37 Z2278 37),(R Z5493 u112 112),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z703,Z2806,(R (R (R Z6484 u24 24) u88 88) u118 118),Z703⟩,⟨(R u121 (R u91 Z1295 91) 121),Z3260,(R (R Z6986 u70 70) u110 110),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u91 Z1585 91),Z3799,(R (R Z7355 u98 98) u108 108),(R u91 Z1585 91)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1734 u38 38),Z5003,(R (R Z7508 u24 24) u88 88)⟩,⟨Z511,(R u57 Z2499 57),(R Z5755 u100 100),Z511⟩,⟨Z898,(R u121 Z2942 121),(R (R Z6820 u24 24) u88 88),Z898⟩,⟨(R u91 Z1389 91),Z3372,Z7094,(R u91 Z1389 91)⟩⟩,⟨⟨(R u65 Z69 65),Z1833,Z5190,(R (R (R Z7654 u24 24) u88 88) u110 110)⟩,⟨(R (R Z614 u80 80) u108 108),Z2626,(R (R Z5982 u24 24) u88 88),(R (R Z614 u80 80) u108 108)⟩,⟨Z1031,(R u121 (R u91 Z3038 91) 121),(R (R (R Z6905 u24 24) u70 70) u88 88),Z1031⟩,⟨(R u91 Z1429 91),Z3617,(R (R Z7155 u108 108) u118 118),(R u91 Z1429 91)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R (R (R Z2165 u98 98) u108 108) u110 110),Z5431,(R (R Z7683 u24 24) u88 88)⟩,⟨Z679,Z2677,(R (R Z6354 u24 24) u88 88),Z679⟩,⟨Z1114,Z3173,(R Z6955 u70 70),Z1114⟩,⟨Z1536,Z3697,(R (R Z7237 u24 24) u88 88),Z1536⟩⟩,⟨⟨(R u8 Z364 8),(R Z2351 u38 38),Z5696,(R u8 Z364 8)⟩,⟨Z724,(R u120 (R u104 Z2891 104) 120),(R (R Z6490 u24 24) u88 88),Z724⟩,⟨Z1345,Z3267,(R (R Z6999 u70 70) u98 98),Z1345⟩,⟨(R u91 Z1596 91),Z3817,(R (R (R (R Z7424 u24 24) u80 80) u88 88) u98 98),(R u91 Z1596 91)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1787,Z5024,(R (R Z7549 u108 108) u118 118)⟩,⟨(R u91 Z548 91),Z2547,(R Z5778 u100 100),(R u91 Z548 91)⟩,⟨Z932,(R u57 Z2950 57),(R (R Z6825 u24 24) u88 88),Z932⟩,⟨Z1394,Z3380,(R (R (R Z7111 u24 24) u88 88) u108 108),Z1394⟩⟩,⟨⟨(R u65 Z115 65),(R u37 Z1969 37),Z5346,(R (R (R (R Z7667 u24 24) u88 88) u108 108) u110 110)⟩,⟨Z643,Z2650,(R (R (R Z6056 u24 24) u70 70) u88 88),Z643⟩,⟨(R Z1040 u88 88),Z3069,(R Z6913 u70 70),(R Z1040 u88 88)⟩,⟨Z1496,Z3633,(R Z7171 u118 118),Z1496⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z2219 u108 108),Z5452,(R (R (R Z7748 u98 98) u108 108) u110 110)⟩,⟨Z684,Z2688,(R (R (R Z6454 u24 24) u88 88) u98 98),Z684⟩,⟨Z1148,(R Z3206 u118 118),(R (R (R Z6973 u24 24) u70 70) u88 88),Z1148⟩,⟨Z1546,Z3742,(R (R Z7300 u80 80) u108 108),Z1546⟩⟩,⟨⟨(R u65 Z434 65),Z2403,Z5722,(R u65 Z434 65)⟩,⟨Z765,(R u57 Z2929 57),(R Z6576 u108 108),Z765⟩,⟨Z1357,Z3274,(R (R Z7041 u24 24) u88 88),Z1357⟩,⟨Z1622,Z3824,(R (R (R Z7429 u24 24) u80 80) u88 88),Z1622⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1814 u97 97) u100 100) u103 103),Z5139,(R (R (R Z7643 u24 24) u88 88) u98 98)⟩,⟨(R u91 Z557 91),Z2558,(R Z5801 u112 112),(R u91 Z557 91)⟩,⟨(R u91 Z971 91),(R u121 Z2976 121),Z6837,(R u91 Z971 91)⟩,⟨(R u91 Z1421 91),Z3420,(R (R Z7117 u24 24) u88 88),(R u91 Z1421 91)⟩⟩,⟨⟨(R u65 Z125 65),Z2086,(R Z5377 u100 100),(R (R (R Z7673 u24 24) u88 88) u110 110)⟩,⟨(R (R Z670 u69 69) u109 109),Z2657,(R (R (R Z6301 u24 24) u80 80) u88 88),(R (R Z670 u69 69) u109 109)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z3101 u108 108),(R (R Z6926 u70 70) u110 110),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1504,Z3641,(R (R (R Z7190 u24 24) u80 80) u88 88),Z1504⟩⟩,⟨⟨(R Z272 u38 38),Z2244,Z5462,(R Z272 u38 38)⟩,⟨Z688,(R (R Z2774 u38 38) u56 56),(R (R (R Z6472 u24 24) u88 88) u110 110),Z688⟩,⟨(R Z1199 u88 88),(R (R Z3210 u110 110) u118 118),(R (R (R Z6978 u24 24) u70 70) u88 88),(R Z1199 u88 88)⟩,⟨Z1552,Z3749,(R (R (R Z7337 u24 24) u88 88) u110 110),Z1552⟩⟩,⟨⟨Z482,(R (R (R Z2430 u103 103) u109 109) u112 112),(R Z5736 u112 112),Z482⟩,⟨Z784,(R u121 Z2933 121),(R (R Z6752 u24 24) u88 88),Z784⟩,⟨(R u91 Z1379 91),Z3283,(R Z7050 u118 118),(R u91 Z1379 91)⟩,⟨(R Z1654 u88 88),Z3859,(R (R (R Z7433 u24 24) u80 80) u88 88),(R Z1654 u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u37 (R u1 Z1672 1) 37),Z4908,(R (R (R Z7505 u24 24) u88 88) u108 108)⟩,⟨Z508,Z2448,Z5752,Z508⟩,⟨(R u8 Z797 8),(R u121 Z2938 121),(R (R Z6794 u24 24) u88 88),(R u8 Z797 8)⟩,⟨(R u91 Z1384 91),Z3322,(R (R Z7079 u80 80) u118 118),(R u91 Z1384 91)⟩⟩,⟨⟨(R u1 Z45 1),Z1826,(R Z5175 u112 112),(R (R (R Z7650 u24 24) u88 88) u98 98)⟩,⟨Z593,(R (R Z2593 u98 98) u118 118),Z5854,Z593⟩,⟨Z1025,(R u121 Z2982 121),(R (R (R Z6889 u24 24) u70 70) u88 88),Z1025⟩,⟨(R u91 Z1426 91),Z3570,(R Z7136 u98 98),(R u91 Z1426 91)⟩⟩,⟨⟨(R u8 Z160 8),Z2132,Z5406,(R (R (R Z7679 u24 24) u88 88) u118 118)⟩,⟨Z675,(R Z2668 u56 56),(R (R Z6324 u80 80) u108 108),Z675⟩,⟨Z1095,(R u121 Z3144 121),(R (R (R Z6940 u70 70) u80 80) u110 110),Z1095⟩,⟨Z1528,Z3665,(R (R (R Z7231 u24 24) u88 88) u108 108),Z1528⟩⟩,⟨⟨(R u8 Z354 8),(R u37 Z2285 37),Z5596,(R u8 Z354 8)⟩,⟨(R (R (R Z719 u70 70) u80 80) u110 110),(R Z2829 u56 56),(R (R Z6486 u24 24) u88 88),(R (R (R Z719 u70 70) u80 80) u110 110)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z3262,(R (R Z6992 u70 70) u98 98),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u91 Z1590 91),Z3810,(R (R Z7377 u108 108) u110 110),(R u91 Z1590 91)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1735 u38 38),(R Z5012 u100 100),(R (R (R Z7509 u24 24) u88 88) u118 118)⟩,⟨(R u91 Z541 91),(R u121 Z2516 121),(R (R Z5768 u100 100) u112 112),(R u91 Z541 91)⟩,⟨Z901,(R u121 Z2943 121),(R (R (R Z6822 u24 24) u88 88) u108 108),Z901⟩,⟨(R u91 Z1390 91),Z3375,(R (R Z7107 u24 24) u88 88),(R u91 Z1390 91)⟩⟩,⟨⟨(R u1 Z92 1),Z1834,Z5191,(R (R Z7656 u24 24) u88 88)⟩,⟨(R (R Z616 u80 80) u108 108),Z2642,(R (R Z5983 u24 24) u88 88),(R (R Z616 u80 80) u108 108)⟩,⟨Z1035,(R u121 (R u91 Z3040 91) 121),(R (R Z6907 u70 70) u98 98),Z1035⟩,⟨(R u91 Z1430 91),Z3619,(R Z7157 u108 108),(R u91 Z1430 91)⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),(R (R (R Z2169 u98 98) u108 108) u110 110),Z5432,(R (R Z7684 u24 24) u88 88)⟩,⟨Z680,(R u120 Z2678 120),(R (R Z6356 u24 24) u88 88),Z680⟩,⟨Z1115,Z3178,(R (R Z6956 u70 70) u118 118),Z1115⟩,⟨Z1537,Z3726,(R (R Z7250 u98 98) u108 108),Z1537⟩⟩,⟨⟨(R (R (R u8 Z378 8) u24 24) u40 40),(R Z2353 u38 38),(R Z5715 u100 100),(R (R (R u8 Z378 8) u24 24) u40 40)⟩,⟨Z726,(R u120 (R u104 Z2893 104) 120),(R (R Z6491 u24 24) u88 88),Z726⟩,⟨Z1347,Z3268,(R (R (R Z7016 u70 70) u108 108) u110 110),Z1347⟩,⟨(R u91 Z1597 91),Z3820,(R (R (R Z7425 u24 24) u80 80) u88 88),(R u91 Z1597 91)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z1788,Z5026,(R (R (R Z7633 u24 24) u88 88) u98 98)⟩,⟨(R u91 Z550 91),Z2553,(R Z5780 u100 100),(R u91 Z550 91)⟩,⟨Z933,(R u57 Z2953 57),(R (R (R Z6826 u24 24) u88 88) u118 118),Z933⟩,⟨(R u27 Z1397 27),Z3395,(R (R (R Z7112 u24 24) u88 88) u110 110),(R u27 Z1397 27)⟩⟩,⟨⟨(R u65 Z116 65),(R u37 Z1970 37),Z5367,(R (R (R Z7669 u24 24) u88 88) u108 108)⟩,⟨Z647,Z2651,(R Z6068 u70 70),Z647⟩,⟨(R Z1041 u88 88),Z3074,(R (R Z6917 u70 70) u80 80),(R Z1041 u88 88)⟩,⟨Z1500,Z3635,(R Z7173 u80 80),Z1500⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z2221 u108 108),(R Z5454 u100 100),(R (R (R Z7751 u98 98) u108 108) u118 118)⟩,⟨Z685,(R u120 Z2691 120),(R (R (R Z6456 u24 24) u88 88) u98 98),Z685⟩,⟨(R u85 Z1186 85),(R Z3207 u110 110),(R (R (R (R Z6975 u24 24) u70 70) u88 88) u108 108),(R u85 Z1186 85)⟩,⟨Z1548,Z3745,(R (R Z7301 u80 80) u110 110),Z1548⟩⟩,⟨⟨(R u65 Z437 65),Z2404,Z5723,(R u65 Z437 65)⟩,⟨Z768,(R u121 Z2930 121),(R (R (R Z6719 u24 24) u70 70) u88 88),Z768⟩,⟨(R u27 Z1363 27),Z3276,(R Z7043 u98 98),(R u27 Z1363 27)⟩,⟨Z1629,Z3830,(R (R (R Z7430 u24 24) u80 80) u88 88),Z1629⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z1817 u97 97) u103 103),Z5146,(R (R (R (R Z7645 u24 24) u88 88) u98 98) u108 108)⟩,⟨Z576,Z2560,Z5816,Z576⟩,⟨(R u91 Z973 91),(R u121 Z2977 121),(R Z6864 u108 108),(R u91 Z973 91)⟩,⟨(R u91 Z1422 91),Z3441,(R Z7128 u98 98),(R u91 Z1422 91)⟩⟩,⟨⟨(R u65 Z126 65),(R u121 Z2106 121),(R Z5379 u100 100),(R (R (R Z7674 u24 24) u88 88) u110 110)⟩,⟨Z671,Z2661,(R (R (R Z6302 u24 24) u80 80) u88 88),Z671⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R Z3102 u108 108),(R (R (R (R Z6934 u24 24) u70 70) u80 80) u88 88),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨Z1507,Z3642,(R (R Z7195 u80 80) u108 108),Z1507⟩⟩,⟨⟨Z300,Z2245,Z5463,Z300⟩,⟨Z689,(R (R Z2776 u38 38) u56 56),(R (R Z6478 u24 24) u88 88),Z689⟩,⟨(R u57 (R u27 Z1258 27) 57),Z3211,(R (R (R (R Z6979 u24 24) u70 70) u88 88) u118 118),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u27 Z1560 27),Z3750,(R (R Z7338 u24 24) u88 88),(R u27 Z1560 27)⟩⟩,⟨⟨Z484,Z2436,(R Z5737 u112 112),Z484⟩,⟨(R u8 Z788 8),(R u121 Z2934 121),(R Z6757 u108 108),(R u8 Z788 8)⟩,⟨(R u91 Z1380 91),(R u120 Z3295 120),Z7052,(R u91 Z1380 91)⟩,⟨(R (R Z1656 u80 80) u88 88),Z3866,(R (R Z7438 u80 80) u110 110),(R (R Z1656 u80 80) u88 88)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11561 ok11561)
