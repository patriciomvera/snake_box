import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s14315 : Store4 := (node (node (node (node (node (lf 57349) (lf 11216124826914795126824) (lf 7449976939) (lf 864777999537930270)) (node (lf 96767761850508) (lf 138551351550132) (lf 16980582645) (lf 1135012667535654940)) (node (lf 33537319477269) (lf 16040845519) (lf 70927023743041) (lf 87970325725196)) (node (lf 1026919682362613922) (lf 69825364418591) (lf 3277117) (lf 1026919682362613922))) (node (node (lf 2483200005) (lf 846777897163456660) (lf 13429788193594314407980) (lf 864786795630952494)) (node (lf 83418980840616371656237074) (lf 70922862583857) (lf 16980598971) (lf 1144046255204073516)) (node (lf 86441664369572614550798358) (lf 134155184283796) (lf 141304224555201) (lf 87970862596116)) (node (lf 97318121824421) (lf 6510338081) (lf 3195229) (lf 97318121824421))) (node (node (lf 1155085) (lf 12416622761) (lf 110621361574202983892762670) (lf 1008889885857382424)) (node (lf 7895918115861830975622) (lf 7121298999747529801888) (lf 141304224653501) (lf 9298276011418640646208)) (node (lf 7010483411371519295630) (lf 6376104027) (lf 3162383) (lf 140747824168986)) (node (lf 33538393350157) (lf 7181492323) (lf 3309933) (lf 33538393350157))) (node (node (lf 113810124972175) (lf 1548349) (lf 141303419363565) (lf 1144001175226662940)) (node (lf 102265185853586) (lf 1794253) (lf 141304358887647) (lf 1212436)) (node (lf 123708011454609) (lf 12839492374438441861204) (lf 3244321) (lf 123708011454609)) (node (lf 131403519221903) (lf 16040911075) (lf 3383707) (lf 131403519221903)))) (node (node (node (lf 286739) (lf 864788446912512144) (lf 1941739) (lf 1116979578671136798)) (node (lf 10403094675) (lf 12953575599) (lf 16980549845) (lf 1144031961552699420)) (node (lf 51131384602653) (lf 14698602707) (lf 70926889525313) (lf 122055186694156)) (node (lf 1026919682362613892) (lf 123710025195735) (lf 3178821) (lf 1026919682362613892))) (node (node (lf 11074117765) (lf 1098981675319459988) (lf 9298240007368016167116) (lf 1080969473349779520)) (node (lf 810731505810817156) (lf 70922862567457) (lf 16846119099) (lf 7822284277342989189172)) (node (lf 122606352326811) (lf 14967038103) (lf 9482770506747171569856) (lf 122055723565076)) (node (lf 11879653541) (lf 70925010313249) (lf 3342685) (lf 11879653541))) (node (node (lf 9887652997285959254020) (lf 16711688377) (lf 9372026984762366017742) (lf 864774695634173976)) (node (lf 101715631349909) (lf 9445602264933327044768) (lf 139104664395965) (lf 9150666047623862812768)) (node (lf 8191210140627843072142) (lf 14967087323) (lf 3178773) (lf 122056528871456)) (node (lf 59927477723173) (lf 7852630117) (lf 3260783) (lf 59927477723173))) (node (node (lf 927837190414786694) (lf 68723570860085) (lf 17248952557) (lf 116553870049308)) (node (lf 981886983952621714) (lf 1925339) (lf 1153061709118554334) (lf 1441840)) (node (lf 11208532131) (lf 12839492374438441811996) (lf 3309861) (lf 11208532131)) (node (lf 16040583343) (lf 16040911075) (lf 1144037459110920203) (lf 16040583343)))) (node (node (node (lf 1204359) (lf 1482805) (lf 1925347) (lf 783718703803252776)) (node (lf 945840594210685075) (lf 12819325087) (lf 16443416757) (lf 9371954882630858309662)) (node (lf 51131384569869) (lf 6241820693) (lf 116061638510497148122693696) (lf 9445723834631716569100)) (node (lf 11745419427) (lf 9371954918371161194702) (lf 3342661) (lf 11745419427))) (node (node (lf 2617368583) (lf 1515671) (lf 1135037413930598604) (lf 1117024658647875696)) (node (lf 954862087250813060) (lf 141300197744817) (lf 70926889361469) (lf 8855301948771138011194)) (node (lf 122606352326799) (lf 712729) (lf 3547567) (lf 9445723839029763080212)) (node (lf 12483674274) (lf 141302345490593) (lf 3318163) (lf 12483674274))) (node (node (lf 13691388045) (lf 1531963) (lf 9372026984762097385646) (lf 7822284261949826400280)) (node (lf 101165808427158) (lf 15436792014) (lf 9445872513899808129212) (lf 9372063005305799114848)) (node (lf 10625612834976808796184) (lf 14967070931) (lf 3162395) (lf 122056797306916)) (node (lf 61026184060943) (lf 130307497681061) (lf 3482023) (lf 61026184060943))) (node (node (lf 97316511015053) (lf 95509714816837451367415836) (lf 1153054011731837104) (lf 954858784151683100)) (node (lf 51129505521691) (lf 15906480269) (lf 1148555359906676926) (lf 1933420)) (node (lf 1859747) (lf 1135030266232520916) (lf 3211569) (lf 1859747)) (node (lf 35737416622125) (lf 16711983273) (lf 864774701003046936) (lf 35737416622125)))) (node (node (node (lf 1089541) (lf 103916265447589) (lf 68727060930661) (lf 125353990062124)) (node (lf 46732801155093) (lf 17114325151) (lf 8523849851) (lf 1144019866924613676)) (node (lf 18144022421519) (lf 134705007206549) (lf 141304359002305) (lf 120955809267726)) (node (lf 26940786663461) (lf 6510338141) (lf 3260747) (lf 26940786663461))) (node (node (lf 1368199) (lf 104465954029718) (lf 110621361578709332567834670) (lf 83565836730392)) (node (lf 14429642899) (lf 141300197728417) (lf 139105067049149) (lf 9371954901322555981888)) (node (lf 105014032031887) (lf 991329) (lf 3244301) (lf 120956614574106)) (node (lf 128655344124066) (lf 1153045214564941984) (lf 3178861) (lf 128655344124066))) (node (node (lf 9961593105863866925062) (lf 16845873339) (lf 62129856946225) (lf 9150593950447406153752)) (node (lf 85232590957989897477251082) (lf 126458200178822) (lf 70927023726687) (lf 9372081032898448162936)) (node (lf 106113677910161) (lf 16846119067) (lf 3326235) (lf 140750105870396)) (node (lf 16040468655) (lf 134706081079461) (lf 3219847) (lf 16040468655))) (node (node (lf 87970662170764) (lf 139100906021045) (lf 137455329886418) (lf 1144013269854748700)) (node (lf 33537051025421) (lf 7449731087) (lf 70927023841345) (lf 81373255860236)) (node (lf 88253503491431971867082756) (lf 1826911) (lf 3522869) (lf 88253503491431971867082756)) (node (lf 35737416605737) (lf 136354878750888) (lf 105562780467228) (lf 35737416605737))))) (node (node (node (node (lf 155653) (lf 11216124835161333678124) (lf 16040960235) (lf 954849992085504030)) (node (lf 1204243) (lf 4362592303) (lf 16712114389) (lf 1144019866924613660)) (node (lf 51129505521685) (lf 14966972559) (lf 70926889590897) (lf 90169349013516)) (node (lf 1026913085091496068) (lf 105785658228184424664186958) (lf 3309885) (lf 1026913085091496068))) (node (node (lf 172037) (lf 1098981675520925860) (lf 13429788191944845590572) (lf 954858788178526254)) (node (lf 83418980840616371454885892) (lf 35738222010417) (lf 17114816747) (lf 8855301942174068244526)) (node (lf 88521357615255) (lf 1761367) (lf 141303956250849) (lf 90169885884436)) (node (lf 11342766245) (lf 70925010329633) (lf 3244381) (lf 11342766245))) (node (node (lf 1206980094170578948) (lf 12416622745) (lf 132507192058031) (lf 1026904284635299864)) (node (lf 1677910037) (lf 9445602264933595545776) (lf 141304224522429) (lf 9372062987713613070400)) (node (lf 8191075032088930599054) (lf 6241869851) (lf 3211535) (lf 90170691190816)) (node (lf 59927477755949) (lf 15504023779) (lf 3342701) (lf 59927477755949))) (node (node (lf 113811198713999) (lf 35738222026805) (lf 17248952559) (lf 954855485616750620)) (node (lf 119857371898002) (lf 1925325) (lf 141304358887615) (lf 1261594)) (node (lf 1008911880453079192) (lf 12839366271999406669852) (lf 3277089) (lf 1008911880453079192)) (node (lf 11745419407) (lf 1892579) (lf 3408255) (lf 11745419407)))) (node (node (node (lf 1106053) (lf 1080969475564880040) (lf 16040943843) (lf 1134993977180651550)) (node (lf 14161191059) (lf 12953575583) (lf 16980549813) (lf 1144037459110920220)) (node (lf 33537050976269) (lf 14430134419) (lf 70926621089889) (lf 129751768203276)) (node (lf 3154452519) (lf 123710025162911) (lf 3227973) (lf 3154452519))) (node (node (lf 11074183301) (lf 1396149973103722518) (lf 1135039063399416036) (lf 1116998270368809024)) (node (lf 954846693886673028) (lf 70922862469153) (lf 2072701) (lf 8855301945472603127860)) (node (lf 88521357582479) (lf 122060220809366) (lf 9482770506746634698944) (lf 129752305074196)) (node (lf 12416524453) (lf 8657838113) (lf 3162463) (lf 12416524453))) (node (node (lf 9664831620) (lf 12416524441) (lf 9372026984762366017710) (lf 954846689523761176)) (node (lf 828750302635278484) (lf 9445602263833815416992) (lf 139104127525053) (lf 9298240000213807661152)) (node (lf 8191210140077751713934) (lf 14832853203) (lf 3227925) (lf 129753110380576)) (node (lf 59926403915789) (lf 7315693605) (lf 3285391) (lf 59926403915789))) (node (node (lf 927837191354318991) (lf 68723839311925) (lf 16175177905) (lf 123151745122332)) (node (lf 18143888236565) (lf 128657491869900) (lf 1153061709118554302) (lf 1540156)) (node (lf 1351843) (lf 123709890928845) (lf 3375401) (lf 1351843)) (node (lf 16040452239) (lf 16040911015) (lf 83572547616792) (lf 16040452239)))) (node (node (node (lf 1335431) (lf 33538661720085) (lf 2056427) (lf 864783497096069160)) (node (lf 1220629) (lf 17114325179) (lf 17249018101) (lf 9372026945722454507560)) (node (lf 1302559) (lf 696341) (lf 116061638510494949099438144) (lf 84671925010446)) (node (lf 15503581351) (lf 8265145767599913156766) (lf 3162443) (lf 15503581351))) (node (node (lf 10134610055) (lf 1564839) (lf 1135039063399366860) (lf 1144046256412147824)) (node (lf 10671562903) (lf 141300197744801) (lf 68726792364093) (lf 8855446067257749012544)) (node (lf 122608365609119) (lf 794709) (lf 3383707) (lf 87971265249306)) (node (lf 15704899746) (lf 141302345474209) (lf 3342687) (lf 15704899746))) (node (node (lf 13691363460) (lf 12819341499) (lf 9372022478413690945710) (lf 8265096191712208519192)) (node (lf 101165808427156) (lf 14362984582) (lf 9335178535360133824700) (lf 9298276037806919712880)) (node (lf 10625756950164884652056) (lf 16846151899) (lf 3195163) (lf 120958090969136)) (node (lf 11879702695) (lf 16443613413) (lf 3252619) (lf 11879702695))) (node (node (lf 97317584773263) (lf 95509714830349899516968988) (lf 2056437) (lf 837768490630152220)) (node (lf 15944730714125) (lf 129757137707148) (lf 2105473) (lf 1949806)) (node (lf 1351717) (lf 1135030266232520908) (lf 3309873) (lf 1351717)) (node (lf 35737416622121) (lf 136355549855972) (lf 954846693550620696) (lf 35737416622121)))) (node (node (node (lf 1409392645) (lf 103916265447573) (lf 68726792429613) (lf 131951059927084)) (node (lf 46732801187861) (lf 1581121) (lf 17114833147) (lf 1008922871206674476)) (node (lf 52229017165839) (lf 134155184283858) (lf 141304358904033) (lf 130851414065166)) (node (lf 31339370061861) (lf 70925010329693) (lf 3293515) (lf 31339370061861))) (node (node (lf 106507) (lf 3825639465) (lf 110620845065368920025317422) (lf 810731499300290584)) (node (lf 10671546503) (lf 141300197695665) (lf 141304224719085) (lf 9150666030031676768320)) (node (lf 122606218076303) (lf 794649) (lf 3260685) (lf 122056126218266)) (node (lf 33538393350181) (lf 140752589668512) (lf 3195245) (lf 33538393350181))) (node (node (lf 9961593105864873598986) (lf 138001394393243) (lf 70926084202545) (lf 9372026936926361485336)) (node (lf 85232590957988797898440714) (lf 876635) (lf 14093889002893577404478) (lf 1146892)) (node (lf 123705863954577) (lf 9224371956933029675162) (lf 3440927) (lf 129757136912476)) (node (lf 97318524477583) (lf 1099008066820260004) (lf 3391869) (lf 97318524477583))) (node (node (lf 96766755192972) (lf 105565801365684) (lf 8389599349) (lf 864793387331960860)) (node (lf 51129237069837) (lf 1827023) (lf 70927023808625) (lf 9445399575458545303564)) (node (lf 88255274378863047984037892) (lf 69825498701911) (lf 3359031) (lf 88255274378863047984037892)) (node (lf 62125695672361) (lf 136355549855912) (lf 123154966773788) (lf 62125695672361))))) (node (node (node (node (lf 155655) (lf 97318524493969) (lf 15906726115) (lf 1008893187614048286)) (node (lf 1812111379) (lf 8523341855) (lf 16712114357) (lf 1135023662652096540)) (node (lf 33537319477261) (lf 16040714383) (lf 70926889590849) (lf 96766418878476)) (node (lf 8412526037914533249156) (lf 105784551419033653416149022) (lf 3350935) (lf 8412526037914533249156))) (node (node (lf 303109) (lf 1098981675520925844) (lf 13429788193594314358828) (lf 1080959577745129518)) (node (lf 83418980840616371656237060) (lf 35738221944865) (lf 17114816731) (lf 9371954891426951331886)) (node (lf 88521357615247) (lf 14967038163) (lf 141303419248833) (lf 96766955749396)) (node (lf 11879653543) (lf 8657838173) (lf 3277149) (lf 11879653543))) (node (node (lf 1206988890263601156) (lf 16711622837) (lf 140203907735727) (lf 810731499300421656)) (node (lf 2214797333) (lf 9445602264933595545760) (lf 139104664527069) (lf 9372081002112122585152)) (node (lf 8191210140627843104918) (lf 6376087579) (lf 3293455) (lf 96767761055776)) (node (lf 59926672416781) (lf 1053968771944571042) (lf 3162479) (lf 59926672416781))) (node (node (lf 783713206245908614) (lf 35738222026797) (lf 16175194289) (lf 1134999473395925020)) (node (lf 119859250970779) (lf 1794255) (lf 141304358756543) (lf 1310752)) (node (lf 1008911880453079184) (lf 12839492374438441861148) (lf 3326241) (lf 1008911880453079184)) (node (lf 16040452263) (lf 1958119) (lf 3211649) (lf 16040452263)))) (node (node (node (lf 1204357) (lf 1080969475564880016) (lf 16846282987) (lf 1144001176435408926)) (node (lf 10403111059) (lf 17114341567) (lf 16443547861) (lf 1144046255204073500)) (node (lf 51129237020685) (lf 1744981) (lf 70926621089857) (lf 130851279847436)) (node (lf 6912548903) (lf 140202699612375) (lf 3260741) (lf 6912548903))) (node (node (lf 1105927) (lf 1564857) (lf 1080994218402152652) (lf 1144019868133081152)) (node (lf 954862087250813074) (lf 96718788228421268019740704) (lf 70926889492573) (lf 9371810779537410097204)) (node (lf 122606352326807) (lf 794711) (lf 9482770504547611443392) (lf 130851816718356)) (node (lf 12416589993) (lf 141302345490653) (lf 3211615) (lf 12416589993))) (node (node (lf 112159850864772) (lf 16711622825) (lf 8855513644349823500462) (lf 1134990677302935576)) (node (lf 87971199107220) (lf 827477) (lf 9445872513900345131196) (lf 9372026976508780085344)) (node (lf 1318945) (lf 16846135515) (lf 3277077) (lf 140748226822176)) (node (lf 59927477723149) (lf 15906676963) (lf 3309935) (lf 59927477723149))) (node (node (lf 927837191354310790) (lf 33538661785629) (lf 141303419347121) (lf 138546786959388)) (node (lf 18143888236557) (lf 15906611405) (lf 1153061709118423230) (lf 1802332)) (node (lf 15235063971) (lf 9298167940976811344076) (lf 3457321) (lf 15235063971)) (node (lf 8781505959783715618958) (lf 16711999717) (lf 711652313672171544) (lf 8781505959783715618958)))) (node (node (node (lf 1335443) (lf 11363716799950966136852) (lf 1941613) (lf 1080956279210246184)) (node (lf 29139004497941) (lf 12819226783) (lf 17249018041) (lf 954858784151683116)) (node (lf 18144022454287) (lf 6241820693) (lf 141304359002361) (lf 87970459942926)) (node (lf 8486285992611741450374) (lf 9371954918371161129118) (lf 3195211) (lf 8486285992611741450374))) (node (node (lf 1171591) (lf 1564823) (lf 1957999) (lf 1144050654458658936)) (node (lf 14429659287) (lf 106115557171377) (lf 114852675792889672658288700) (lf 9150593972437638709312)) (node (lf 87421577519247) (lf 6510256153) (lf 3178765) (lf 90170288537626)) (node (lf 15704998062) (lf 140752589668572) (lf 3408231) (lf 15704998062))) (node (node (lf 1171471) (lf 105016045559963) (lf 1974385) (lf 8265105198911463276568)) (node (lf 85231410240267290920763402) (lf 15436726406) (lf 9445872510601273245884) (lf 9372063014101892137072)) (node (lf 10625756967207516225564) (lf 14967070875) (lf 3244315) (lf 130853695766576)) (node (lf 12819243183) (lf 15906676901) (lf 3449251) (lf 12819243183))) (node (node (lf 97317584773261) (lf 106115557187765) (lf 2007251) (lf 864790088797028380)) (node (lf 33537051025429) (lf 7449862223) (lf 70927023841401) (lf 2097280)) (node (lf 55528357437477) (lf 1135028616763703500) (lf 3326257) (lf 55528357437477)) (node (lf 62125695688745) (lf 1117024664420122792) (lf 92368640737308) (lf 62125695688745)))) (node (node (node (lf 2483134469) (lf 101716973625493) (lf 13429788193594314408036) (lf 136349106503724)) (node (lf 83417800140907063963435012) (lf 35738356260913) (lf 16980599019) (lf 1135030259721961516)) (node (lf 52228882915343) (lf 120960574963860) (lf 141304224686305) (lf 84672327663636)) (node (lf 1333096278779019300) (lf 53332690051105) (lf 3342667) (lf 1333096278779019300))) (node (node (lf 122891) (lf 4362543145) (lf 110621361578709332567638062) (lf 864774695634042904)) (node (lf 14429708439) (lf 141300197695649) (lf 141304224719069) (lf 9298239982621621616704)) (node (lf 122606218043535) (lf 991257) (lf 3293453) (lf 129752707727386)) (node (lf 26941055082509) (lf 140752589652128) (lf 3244397) (lf 26941055082509))) (node (node (lf 81605370723245044522893318) (lf 12819325083) (lf 70926084186161) (lf 963857187447488540)) (node (lf 102815008776339) (lf 1486246157188972554) (lf 141304358985967) (lf 130851279847436)) (node (lf 123708011454623) (lf 1810525) (lf 3178785) (lf 130856648556636)) (node (lf 105015240155279) (lf 1892455) (lf 3416479) (lf 105015240155279))) (node (node (lf 792721505079378060) (lf 1135012671898730676) (lf 8389566517) (lf 1135009369000722460)) (node (lf 51131384569883) (lf 1958095) (lf 70927023808577) (lf 84671790792716)) (node (lf 88255274414894044026257412) (lf 53332690001951) (lf 3424567) (lf 88255274414894044026257412)) (node (lf 62126769446953) (lf 136355549839528) (lf 131951059927068) (lf 62126769446953))))) (node (node (node (node (lf 286727) (lf 106114751783057) (lf 16846266603) (lf 1080950781652107294)) (node (lf 10134659219) (lf 12953575611) (lf 16980549861) (lf 1008923970718318620)) (node (lf 51129505521677) (lf 14430150867) (lf 70926889525345) (lf 120955675049996)) (node (lf 1026919682161262724) (lf 105785658228184424664121374) (lf 3375425) (lf 1026919682161262724))) (node (node (lf 10000375941) (lf 1098979476296204436) (lf 139104396091627) (lf 1008911879311720512)) (node (lf 117110136283269) (lf 70922862567473) (lf 17114816699) (lf 9372026949020989390894)) (node (lf 105014166282395) (lf 14430134423) (lf 9482770506747171700960) (lf 120956211920916)) (node (lf 101716705222821) (lf 6510321697) (lf 3293533) (lf 101716705222821))) (node (node (lf 1206988891270258698) (lf 12953526425) (lf 140203773452463) (lf 837753097467297816)) (node (lf 88520954929301) (lf 9445602264933595480224) (lf 139104664527037) (lf 9150593984532266614870)) (node (lf 8191210140627843104910) (lf 8255135771) (lf 3326223) (lf 120957017227296)) (node (lf 33538124849165) (lf 1876069) (lf 3211631) (lf 33538124849165))) (node (node (lf 927828394321764486) (lf 68723839311931) (lf 141303419363505) (lf 105557411594268)) (node (lf 119859250946194) (lf 1925327) (lf 140203773386943) (lf 1343524)) (node (lf 1008911880453030032) (lf 12839492372788973043740) (lf 3227941) (lf 1008911880453030032)) (node (lf 12819226767) (lf 1892519) (lf 3309953) (lf 12819226767)))) (node (node (node (lf 1335429) (lf 1080969475564830864) (lf 1958123) (lf 92368640770088)) (node (lf 14161240211) (lf 12819325103) (lf 16443547829) (lf 8265006123018195828766)) (node (lf 51131384569877) (lf 761941) (lf 70926084087873) (lf 140746884644876)) (node (lf 11745435815) (lf 122610245099679) (lf 3293509) (lf 11745435815))) (node (node (lf 1543626759) (lf 1515687) (lf 1135039063399416012) (lf 1144037460319125600)) (node (lf 954862087049461892) (lf 106115691421857) (lf 70926889492541) (lf 9372026952319524274228)) (node (lf 105014166282383) (lf 991319) (lf 9482761497348356702400) (lf 140747421515796)) (node (lf 828759099802173604) (lf 123710025212065) (lf 3277151) (lf 828759099802173604))) (node (node (lf 112159850864772) (lf 16711622809) (lf 9372026984762365821102) (lf 7084360455804573614104)) (node (lf 828750302635278484) (lf 178127595274244) (lf 9445872513900345000124) (lf 9298276029010826690656)) (node (lf 35736342749213) (lf 14832853147) (lf 3326229) (lf 120957285662756)) (node (lf 1433647) (lf 15369789605) (lf 3342703) (lf 1433647))) (node (node (lf 88520417992845) (lf 95507501207548606221221916) (lf 17248952497) (lf 139646432804892)) (node (lf 33537319477275) (lf 14832738445) (lf 1153061708313116862) (lf 1818718)) (node (lf 1368227) (lf 1008927827197329612) (lf 3178801) (lf 1368227)) (node (lf 1450033) (lf 16712081639) (lf 83572547747864) (lf 1450033)))) (node (node (node (lf 89070240841860) (lf 11363716797751741415444) (lf 68726792478821) (lf 105562780467244)) (node (lf 46731190542357) (lf 17114325167) (lf 140754200461496) (lf 954862082686615596)) (node (lf 52229017165851) (lf 121510330785941) (lf 141304359002337) (lf 90169483231246)) (node (lf 1384489) (lf 1843297) (lf 3244363) (lf 1384489))) (node (node (lf 1237127) (lf 1368215) (lf 62129856929839) (lf 756688302966538264)) (node (lf 10671546515) (lf 106115557105825) (lf 141304224768221) (lf 9298167925027583557696)) (node (lf 122606218076311) (lf 696345) (lf 3195149) (lf 96767358402586)) (node (lf 15704998050) (lf 123709958095008) (lf 3457383) (lf 15704998050))) (node (node (lf 9961593097067773902854) (lf 12685107355) (lf 70926084202605) (lf 9150548914451132366872)) (node (lf 85232590831888008332066826) (lf 15436791942) (lf 2089087) (lf 9372081028500401651824)) (node (lf 106113677910169) (lf 14698569883) (lf 3277083) (lf 140749300564016)) (node (lf 11879702671) (lf 16443547813) (lf 3187075) (lf 11879702671))) (node (node (lf 792721505079378060) (lf 139101174472891) (lf 2056403) (lf 1135006070465789980)) (node (lf 51129237069845) (lf 6375989263) (lf 70927023841393) (lf 78074720927756)) (node (lf 55528894308389) (lf 1135030266232471756) (lf 3473717) (lf 55528894308389)) (node (lf 62126769446959) (lf 131956832239784) (lf 9664036892) (lf 62126769446959)))) (node (node (node (lf 106501) (lf 103915996881045) (lf 13429734148749317144620) (lf 138548129792044)) (node (lf 83418980732527781374738436) (lf 35738356162593) (lf 16980599003) (lf 1144037459110920236)) (node (lf 52228882882575) (lf 134154714497172) (lf 141304224686273) (lf 9445426601454356086804)) (node (lf 1333096279248805926) (lf 8657838175) (lf 3178845) (lf 1333096279248805926))) (node (node (lf 221195) (lf 12953526453) (lf 110621361578709332299202606) (lf 954846689523630104)) (node (lf 14429642887) (lf 141300197630113) (lf 141304224653533) (lf 9372026958916594040896)) (node (lf 122608365592719) (lf 1794139) (lf 3326221) (lf 130852219371546)) (node (lf 59926672416805) (lf 6913040483) (lf 3260781) (lf 59926672416805))) (node (node (lf 96216999387271) (lf 1126004373065261210) (lf 16175194349) (lf 1008893184392282140)) (node (lf 120409073901723) (lf 1695949) (lf 141304358985951) (lf 1163278)) (node (lf 123708011454617) (lf 68725718605853) (lf 3211553) (lf 140752387571806)) (node (lf 131404458762415) (lf 196819494387750) (lf 3539325) (lf 131404458762415))) (node (node (lf 96767761850510) (lf 138551351550138) (lf 7852564533) (lf 954868679756480540)) (node (lf 18143888187405) (lf 1695887) (lf 70927023743073) (lf 9445426597056309575692)) (node (lf 810740302977712260) (lf 69825498701855) (lf 3473719) (lf 810740302977712260)) (node (lf 11215908654132681343016) (lf 1925227) (lf 86871082631198) (lf 11215908654132681343016))))))
set_option maxRecDepth 524288 in
private def p14315 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x21be0b883c4890b121443745db823a176a442c1d30365220e17b811d00b52206054849101552026250880890ff0ecc1b9487d880e21ee202847890f3123c1144877810a03cc2ea4875897e10ba439c4ab06c121c62ca85ac9063100c17e845f106121be122849690db00540c14821880620a2058c821044902b6058800d015921ae1a6834f04bd21a620481b290cf0d5c23c44bb897611e2432c2ed097e10a2278c293094e13c23cec3d30f3916de16f82e7085908ae2db822a8067019c01982388aaf155c16e4863878e10b2430c1d70bc1036e1a180da90930d04424485f8b22217629f804290b70a3c12f47bd89c21ef242cc4e10721215e013804a904b00941e5882490ab021407b80d690a712a440448518472213e05b80bb002d2136256845d0849212e03a8817001e012a20bc41706cd0b461f282d08ef30c043bc484987320d8a423c091002d2116014804a87c305b41f04825861e0b3a3bac775104905a60b4801681b30d0c06c4843821a006c0244841801e06ca2ecc3550bb120fe18a82ce905700ac415483d8b9a10ea41dc31106c520e61a18837810a036a41ac3430afd20ce20782fd10630f94226482f868a176a416c1c50f4d032606380c904710f861e783e10789078603981e1060a01aa3f4c06905ce06ca3e8c2ff006a01b23dfc2fd05a51e9e00f80448f4704742ea800500ad1dbe20081d10879179e01a85c48bbb0bfc01a80668b6b16d42d884b4857702cc15d45db80361e8a2ecc3010f7d175e18087e88bab00fc3d340d5807e035206dc03f01b5036601f80d881af00fc06b405b807a016a02ec03d00b9015e01e8056808700ec02140478076011a024c03b0091171617e876e8b0b0c043e8457d8baa15f22acc5850ab1153e2c2854e8a8f16142a345958bb216522d8c5dd0bb516ae2d885e68b0716c42c1457f8bae15fa2cdc5d70b8916662eb85aa85bb166416e45978b2e0b722cac59505b9164e2cd82dc8aff164c16e422b8afe08aa2bec57d04551ebe18587ae8ee30bf43b8477580e6075c092806b05ce161a2e5c073006a0bfc3ba45af8b9616ba3d1c03b01e602143d18048905708e4064821d015120a617e82ea8b430d342d048278f3e0b3a0edc1db047117362d885cc904b075c0b581b10b0e0b9c209880900d5208e26c843c904300ac0c1481f894206da40ec07510370bbc028481982d6205e20781d9036520562598364831306ac11c41818312003c0c04813826a08e22d0c34b08f1154e2ec85528abf157c2d04493892614ba29bc5d90a6d16962d285cb0b19204609287cc901f1294276480d896610823c2c7850405202e0f3823885830a2c16081488ff3091c3fc80ca90130a4412f4807881e06ca160c2310581201620682ea90070a94101480182d606da2bac5850ae91f0620787c08fff004c0c147fd81de040438e47fb874e0d8a3e5c13b0f951fe611a82c082af02cc0ab45d3818a027a2a5c5d30a9515462a885d70b111fde0b581848feb05c400b455d8aa2175c2ae45658b0a1592206c40d081611e23f9c2a502a91eae1a487aa8fe31edc11c84950a5d1fbe10e82388fdb0e941b047eb86aa03923dfc3b10f7d1fa62738394889f138422747e78052014a3f2c16b03611f863f0804c8fc70e6c1b247e185c2038a3efc00d01cd1f760b5817e8b03172c2c0453f8b0a14fa2b1c5cb0ac51f6e20781b48fb317642d047d7881e113a3eac40f05d51f461a484e10fa11f4e1a487d1875a0e523e7c40f0b0d133624484cc8f9b022426841b9881e06e23e5c0890f930d5407147c782d6005a3e2c2e305be0f94232844c8f87095c07245578b96155a3e0c16b03711efe27083948f7b0b8c16f846307ca11223ddc16b03051ee63b380448b4f10842e085a68f6f0acc15e82388ecf1d9c21045738b6215ca3dac00d0f670bc4029477f85da1dfa097c03b003603fc021412b825604bc11c45c18b6217023d8c2e705d20e4a3d7c0b9065515ee149857a8f5b08c4116814a8f570ebc1b9459d8b3a0b722ddc5d90b751ea6118822d02811e9e1a2811d01ad1e963cf80448f47035c3d0c76b0a691e7e29f85850b211e761e684788f370a2c16445d1852e11322bcc48b044d14c629885788adb126c27444878ba215b20a3c487099d050e0a18235028d1e6629b855f8bb2157a36ac48b099d16de2e885b68af7129c27645338a6615ec11546d3891e089a1dfc3bf07bd1786204858782d606ca2a6c58d09ab172c2a644d3860e0c7a268c34f01c50b2e26a847309a10ab624484d281a70a0c156822b0bc2161a066c0d304620332163c2cb045a0b1a35dc6bb0da613e436a479782521e5604480e285770344099823882af091c0ab80d085630aec15882388f270bc43c8c029009d16f62de858b8ba6162a3c7c23305851e361778321804e013218ec31d08ea0c823c5c47308ee0c6a3c4c01d037a01143c3c2010f0b14dc2ec85708f0714ec3c0c5cb0b491dfe20482ea8ad316c42b4477d84aa049c070477b83a201623bcc35505d5011601d80448eef120424b4059807a01623bac1d700d11dce22c841e8bc317842bd477180261dbe1f282d48edb14d42a0c5d70a811dae2eb85508ed3154c2ec85428ecf17042d8853c8acf14e42e985668ecb0a4c253825e8ec70c1403641ad816a0caa0d2c1ad034a08e23b0c03705b1) (q (ReplayFast.packedGroup 6 0x127a2e8c5d10891205601588148f3f007c3cf88e28ac3152c2b048b1837e22c248bc34f06e9245609487c89227094c0ea81b09223102412981b4921f14e42c5890d862600923c4c1d10f11038e17d82ea80cf038c172806692170bd42c948af861e21223f7c409115d129e0b487ee81d703ac253489d81d62272429c771102d1e5e1aa879681bf037c42948a9868222a2228c1bd0091112e22882e70895242604480e082d300e40b4463d89de15ec146827e842b11f410a4297852e13ba2bec01f0c79159e2b3817c806300bc018857c858b0a2c1624907848a08922c0c5810a752406265842e8b2f162c2cb47e1824a1f84026801105be019a0c9c19303d9235e27281330729233e2a385b2918b016c46282028a230a9c25885108403080411e8202911300744444433869e10ca264c4c908f11f0e1a787c2918708640d5817e917b2314100440d881a234a44fc2ef1179097625b8478823309740d84057805e046402b47ff80161ffa42ec1b1002a039a420c08d0246038a41ec2410441205610f817e8feb102436343d987b20f4423c47e985c2233a1dfc18d077d1f6e12b81b48f5b01c40eb87ad009e002c00787e88f5b075c16f82e31082230a3d1c2f100a11d8e084839d06822052363c16b04ae06da213c2ed05d2109c1ba46a9838a011232cc0bd0655195e1ea842a8cab041c328c3650c9f21742d4463d83961e94012463b80de04c42ee45e3898210aa16bc03905ad177e01b889e8b63058c29a45a181f2058a243c5371159085e0b581868137121c10b40998516051411882c4812f026404d8097012a1aa204dc09b0c79149e109863a8137193c04d86508a3f03b445644db806a0bfc16942d185fa0b42249c17502ee09ca0c2c00b0309110e18980a2813318f433a80990cfd0fce0e3804885330a6427743cd85de014a1a6c83d06550cee25e849285730ae414041ad88860b52053c0a706960d2417281ad05a10ce60f281e904710cc6261837082cf1d940db41638ed6150417b87a282970f342d040c18172005a053c0a703d60d3c17482e5036606d4009817100d21d8c0ac885309860a041b884910b41029e05380c1069e0d24174816310a606dc0da817103d2052c05e833082c70d3c1a482b909860a0413f837109220a440a580bb016e1fd42d040a786920d3c06087ad05d2003c40b81b710a60ae4261828102ce0dc4053849102c601ea198c5a1097a0dc42418226865b126426d84b50b62178a113c227065a195419c8656865b0cf419d86c6844f0cb419783310cb1034e0f9818b01a5058e17482e10fce089c0db828110a50306231851f06e203042418163069e0d3415c88db0a4e0fcc22387da87e7147c1b880c1091a120c1f9446188c2235a298c5310bbd030623180c091fb0ba41708053001e06da226c0f9008d0af601682d4856700dc16a40c182c623f41a7834d0572236c15982bd05d20b942268901018206da482c02b0151240e04380a892030d2c1a482e511ff0cac05f82d48ed3220c3b485d48a3f058c17482e5097a146428f88fd0891030600a8013001e030424f48fd87d2168247bc31111ed23ee0e28459084122fe45f853a91f3021447b809f8676027a47bc10d11c60dde3c1836286e30dc4170837691eb007c46441538ac6054a479c4d9070d23c62cc85888ecf1d9c02448ef89660d9a42ac34310a923b6188884891d716941b345598ab216a22a2c53d0a8a0114000805691d30b8c17088e784ae039c472c015036d238e00d810d0085238607d88ac882f007c18a810d008614d429c853b0afe162c3c08417059d237e044843384ae039a215c42b05c610ca24fc017032208e224ec49d093e0baa127c24f01a12376177836e91b70a1c12f48d9806a0bfc03444db8932136a46bc403085d235624d84ec8fc70d043f148d386920c0417548d1803a072c02247b182d60ba41a7834d0b0e06dc0ea825e8aef0dbc1bb833f095613ae2bf85b908410e4617387b107220a642754487890e15da45cc8b90f29233e174842c919b0d3c1b748cb85d20dba42cc3ad10b12326083804290b30c0442c42dd85ba1e041b0487b886610b424e887a916f21241a088b6885312fc1d9837305d210a2463c5c1083d16561a1859483c304c40f0414f829e080a462c5410add20f617d82d48b2720f42c948c1837e100446088b0918701c446141db83b604f403348c383ae013c03482e3002606ca460c5c10b25009601283cb059d22fe3c087fa917b009c02948bb83a2016a3bdc2f90ef5204e25683a906d112261b9836f0912127423c44a7810a204a149c4a7052613aa45cc29101cd22de3c082dc916b151c2d448b386861fee18787fa91630f2c3b948af85da10b23b9c4010ee522b600f804291570d243bf48a985ea15fa3acc2ab0eb1228600d88a1025d076e03381db00d1229e2a785a8914314e42a588a09017078c40541db852a076a452c08901cd204e08b834501ad15ae09c88128a670bfc3bf4185802606120cfc5330ad6067a2e9c3110ba5228e199833702a5228618985d2913f00e411c489d810a027a44dc0570eda010a3bcc40f0ef122660d981b7031e225e14781ec912b0e6c1b048938366003c029489185e21f9a447c2f1111b01d4028479f8f3e20fa26ac4d50a750b5e1f382d69117152c2aa4889837a0112443c4bf0eed) (ReplayFast.packedGroup 6 0x1b7c27186f305f2100419d801f02d6082c0e781d503a60114127853d0a6a14e43d885c10b9a15042c58059005a10e424a80b1078e0fb421182cf05aa12ac18682df06d910e629683fb09ae10e2271c1a907b711bc1ed444b83aa074c127441790ce03a21c9c1a900760e4c0e688190dbe1bb4379844b0dd60be420b834306821b8c37784478252111a1c9c1a908de007c01d88190dbe011429a86ed0de6100417c857f11520cfc1a186ef0dc60ec43cb81290dc21e7c1e383fd07ee125417d83e70726130e46b83290471093e1d9833b0986093c185852b04fe13c43f884d306921eac09682df0725112e375830b0dc111061eb848b03010f6e17e83e50b8a0fec1598039092a08e40efc1df09c6112a1e1c3fd07f60f0c1ed443987ba11021f7c03505a5068e0768117034504f610f890481231ba43788091027a179c00f88470b5d04f62f38091038a007c09e88550de504f604881c5027a007c3e386f308021164370803505fe0b541ee86a9105e14f40e785c10ae6173410188fb087610e414d84ab05ea135c27c86ef0dea0ec429583ef0a511f1e1e3802b006a0bfc169889d0f5e1f1a44ec035027a04c4015808782d6021a09ec6f10122007c0e286a90a7a170409e87730bce1bca09ec5e707960244372804101022274373801f0d5214d43b5853d0ae617040e286f311b217742008459039e078c49d813c913b0f2c37383c70122007c354853d0ae61b9402080810de6236422c892f039e129c375489386e2108a438c34f127d20be098806d0dde044c092882f0dc504f6438856b027a24f2438c56b047204fc49e48558ee6211e2e1853f0d51203622e89188f0f1e1c35447e1882606ca31dc125088d024604886db00de019c2f386f10de600d417f863b05aa236420083dd039e1bbc37187e108b21ba23f0c03f068a242a033c0670fc1161e17a85868baf0ebc1a485d682630c0c098806c888f1b1c12b82e901c91116222844707e9164e200859290171fdc2ac885482cb1edc0b2406780160034037812500cd1fde1a1831501ee0d8a043c1e703c6005c0438239031208743fb4803819202aa3f9c12509a11f4e2de84228abb1004454437189560dc2077c55d01dd1d8e1cb8392830f08440c345c986262272275c1c3096613aa25ec7630dd50a3614684ee817300ac05c440d897a10322ddc3eb05b11086200842086df00fc1a2887106dd14861d68370894f070c401430b82d62052077c11701dd05fe00a817e81df03bc3f940b98f9a022405781350272129a04bc1c31019024636d80970b1e170404886f10dd2179c2d740918de21ba401485e705fe00d416a83dd05a61b94379816b002e02e43d7830b0a4202422d7c6e711621bca2b7c3430add13ae200845909d5169e17788928ae30024051456f81e20d8a0d1c2ab074605520c4c1a30311025e36d86e9006a025c37285e70de61bc417f82d3064a0ca416a83dd0a4202442b786e7104a1bb2048c035005205ac2af8017101602440d5821d02fd15be1928329006a15bc3738025113e253a2b7c02902d6227c423452188b2100409d87df00da1bac0e781c3054a080c2b8856f0b76166c2108439096612bc26b86ed0fa61bd204bc6f1012e1ba206ec5c10845025e37782ff006a0b541ee82d30646179c379845908021b9404b8521039e1f4405e80dd11d1148617a843b0b9216bc37183a106df045c1a28384812f1b9417a840108b21f7c37581c3054a169c47e80bd065611d418483070fbe1bb4177836f113e0dd43f383bb019a08a43708521012d23f603681cf12a123a617a84010dce1b8c45885870b71169e3b184b30b4d1f7e12b88e911fa1f7c0294905811224124a9c34f01c924ee210820309560a6c15286eb04320a022c3c03f1275157e2c382e30fcd037601a802902d6037400b41b187ae11e20a2c3cb037e107a06ec7d103620a4406e8144873b04241ce87630abe1fca48fc2ef123d2546101843b0b3615ba4a7c3130dc122961a788a4929b0aa40aa494b820a042c390486d801a21b24a4c1a7043a06024a3c10502221d1a4a2c78300910d961a180fb06c9250e15b828092830b84174842e927f0494072442785da10ac213843086370c1c18d442d881210b2490c2df124124f637086e301d61bba49dc3450afd24e62358656925b069c496493786860d0439d49358812075c0da49338812075c3ed4581869e237a137c0490b0209ba433c35910cd216e0db885b036524c609280e18812038245fc2ed117d24be015821f042d05a60938169105501ae181813100d524b610c818082570b7c1738430806704ac019492b87760dca494c0bd0471208e17a8822924f0f1c255842a924b087c0c040d3847a034a41ac03f106918f62b6863c8bb70d142ed442985da10a23b7c4590edd235e1d888d6889b073422640a78766029a3bac0730ee920fe011883e8fc301bc3f0433180ea012a127c3b3066102d605a824e8bb304a42ec483981ee20e2491c2ef0fcd21be20488008823104443743e188160f82490c2e7085d24061768900816302c40c0491f869e20a248ec0b30291246e17d88aa92330aac1014917851207b2472c4cb122d22fe20484cb08611df622c843a893f1024217421b917e23d2070c25711ca0382091c0890efa0adc46f825705d224240db827b036a048c009800f0436))) (q (ReplayFast.packedGroup 6 0x12a442d41af846608b40d7408d8f9a2294046829082c703b40b185350a3d0abe0e583d6848320dc2ac87f681d300540744239848208e211bc3e30d760abc35f40d1845e08dc068404f85e2013a1f1c4d707c50dce176837287d30be43b743d1875e0fa206fc3d101bd125604488b8856b0bc415a448388da178a099c1330bad0c6e241831a89130ba4244448f810a03dc3b443e986922372140c2f7007a15fa0b6c1030ba5037e0b683e90501013e204804f05d6003c06f81b688eb05ac2c4446185f222ea046c037011a0b4c05e84d08833186c30f84190c31113e08883f2882b0c3c1d2869a87df0abc35d83ed855e0fb21f1c3ef0d760abc1f143ef89f6140427b86c087db142436c42af8a1a13f415743e389f613d435e42af8a0a1b5a10cc22d055e0a3c10c43d7803e209c02443d3803e217c16743c5917a01621e1c8e3021a1dda14cc3a309b2181414c862e86e712fc43f436f92820dca19dc09100f5038e1aa80e2866b009c3d9432b8a821dea04bc40108b2025a190c0cd0bd9076618081d8856b130423042b185620ad435a85010da10ad627f850f0d850ac6286850b09f61ae2140c405078907ae0f58830808703ec02141f78c2a184c0fb861084ff028c19a809c84bb0c04227424383520f540c0421185e201bc19041dd88060bb446941db8d0209a433d41d58156090c057415785da21ec262842a8273132c49c40ad83520f5449c818107fa131448340a988de0ca419283e307ce02b2036c1dd0db601b409c87cb0dc603b405486ed06860c3c3fd85a30b16009429486e6815300d417f82d507c60fbc192801f080202a40ea86e703960f2c024853d0a7217042c5841f004a115c18685210de904e6377840102ae04e43764157807622a429a88f482730bfc1f783230dde0bd4036840107420dbc10886e280db1bac03681cd020a00d417f801f00920fbc16a853d0a760ca419283e307ce17043c0827f0dea11bc15881390dda0c3c1d3813482730eb419d825d016901b637781cd020a00ec2008415003e012429e85350b82161c454827f0dc61bb437a846f00d904d608487d6815300d401581a9124a087c42383cf102a0c5c00a81d501520a0415a815703b6081c3e840b98276032a05ac52f0a5612542728238815b0ac41d6833b08f2137c1f6406d8f9a04d409c81a5006a0bfc1f782d506560f9c23a831700da02e41e180b5048a02b213fc1cd04fd0ace247847883bb077437086db0dce243c097421183ae16ba0eec40103ba1b8436d801b00760bfc01a83ef05aa0f9c09785350a72152c2c582110dda22a441f86ef078e0ca4496806d018a172437142118dc204bc29c854b006a0bfc16a83e707de03fc00d80cd129e03142e486e303520acc31f83d709a5077637581dd03521b8436d801b039a012429c854b0b16253c16780c5078e0294108818083bb252c08086f880db15ac11c81dd00d9052e1e9814a908f00ac0d4821f015e005440a483588d624e41ea83fd1292221a159c92d0ad60aca0edc30303b512e608b80eb068a12e2417c3031155207e12880e88fc7043c3ebc4b306d116be1a785ae8f8f122c11447b1821a210c3bbc78311d91d9e07c83f3803a0fca369c8350b3d159e0108101042602722a9c10b0426159c02444c983ae21a225cc5530b5a0e1a13ec6d304f9075625c84c88343069c0d082388233075408c471386860d9a2dbc237045e033a2d7c25710b9164607d81628b13207c42d4579803e04444a2855789621f8a296c1170e2513b60ea8910896f0d5446f44978fd20d5c3ce447789960bb4218444788d610e62048900884f11ac2db441d85f20d1408e88f28823132c2134291852205221f6c4b70a550e4e4a586ea859b1ddc24b848306e9076627081d90fad0ace43684d08197075c3e840b38166032a0c1c18300e60acc46c42bf822203e439c42b383ae060a13fc4af07d901ae03981d700d509ee0398775056e075c104424f87ca0b4415984490ba20cac23b84ec843309fc2bc827a8307214c00f82bf049e1bd40c183c70599060e1c981a9057e007c0b581830056086421c86ea87270afc127801f0dce0f2c166c0450de61bd429e840108ae231a15fc853039a1bac2968393043305ac489824f00761b7c37982bf129e1b8437a82f9083a086437684ad074a0b3416e86ef0686111c3714219882205ac48982b704321bbc2ab86e3069e1b1c12b82e701ce1ebc169455780760d142ab887684330bec16a82d307ce0c941948239043224b414083d7097211e220ec00b1186177a166c4ad080200ec1cd834111520b742dc82cd083910461e784108a5b14a41c9441187c61042294c1a9061513e62ef832905b1138e0d081d30411107620084570839112e044882a88731bcc15f86e108ae12bc0858766884308742ef43ed88ae10820b4c34f108200ac1a78795011205a21edc12904ae1faa15fc40110321bca127c24f0dbe0afc1c9c1cb0dcd0afe0ef803b0dce0e4c1d982bf0dda162441243938dce007c3d280250dce077c379840105f20e4c37683cb003e0c34022853d0b82224a1c9c3cb003e20941afc03b0b1e16242c885c10afe14fc211835f00910afe1d883b30de61bbc2ae86ec83bf11bc17e83e507b60acc0ef81a4849f0e4c271824f035211bc15f81cd0416112c375424f87260afc23781a90766) (q (ReplayFast.packedGroup 6 0x15ac0c041fb8fea0b240fd41f390de12041ea87ef03e6060212ac27704c5059e015892f02cd07de0d381a90cae1104121886f03e7128413c84ce82ef07dc0f985bb02ed07ce31481f30c490676176819c84670ba4119423185f608c20cfc1f3033d092622d83ea83eb00f4212417783ea18820b3c86f04d6085a093c2a70569037e0b3812705fa0f9418c849b08be100c2e883d501be05dc11884e103120fd42428481030a11fc23c417788be0bf420183e50ba20c641ea883101be235413d81770a32111412481ab03120c9c141412788be195c0b340e584aa049c07242d98c2214b438a42c985921bfc079871e82ff00340bf41fb8bee17f40fd85f48497092c16c850d0a0218d216cc63109fa18ca15fc0110f5e1efa11bc2370dd50ad635886ab04d21af2126c505049a1b3c28686b6849b142428385030d69076e0ed86730cee099c33a424b8c5218ac27d862c849314bc26e84ba83d707ac3754237846e1c1c08786f8846f0444085872683d70afc3608706835b1c1c3438708832f0f8c1f7823707da140c3614167832e059c20182fd035a065c0b38403123e0bc40f5882082cf065c178882105fa100c22f83e5063217440b382b50a160b420b3c167032d07f61288412835b0f34480800b001e06b443441eb8d1208ca0b3c1fd05e2208417e840307ca07ac18c801302cd07f6178882106ae0d6422f868483d70bf41f2831905b212941ad41978dce1b6c0f5885300f6065c0de86e8832f117c17e840307ca174437483e50c3617142ef824b032e07f41fd82490c2d092e307824b049a17bc19e861c86cb12c41b246d989ae23c41c340a5803a0c4405246d785120b1236ac3150d961e7a368c83f0b4a20ea2ebc1c10af116c618a85d6843f03ec2d888e08013084c0858008818f00ac10f80c7120513e608883f30f062122052c2130bc613e4052853880130024051449786b2125a365c92706d11b261d1894c8d8b007400d87228d8303f437e449185da08a424884c506e9148617687b3001e1482308c11b0c211aee09289088d3721a4344c00f0f650ea615583a902a91a1e1cd870e8d0b1e742ca4043808623243994365874a0d9228bc8e10dc5138e044801684f7145c46a41d781f61b8a0d3c3d50fdd00ce15b816b03ae244c13d84e30366069c17380328d030bb4472467d89e60eea203c26706cd0d4e2038352899310243ed420d810a03d40514069909e0522032c073126a13240eb8013041a01a403282b71242049440446598cb21fba001c2130216000a0b6c00502d919ee037881a8a43102448085208cbf01bc3c9465d82d61482148c3af0521112e420844a86a70d4c1754305860a1f5232cc14b0efd0a46180834905de234c18b8290898313043ab82a90dd5194611f82208c3f0f1c2ca46198426000a2cac2f1085913061528758828b13040a2403f807e1652233c0fb0e6506d612981e70369076623381d88c2b00143bd435186a21e72119c233036d06460db8295032116f623488648ae3222c06a452188121482269c4d307990a661a48858814b152c2b840a186f2046c14c4003814a000c050453184c6245a25ac02d1135085625a8531042910be3ef8142828b11a42174139804a16f40a2409b8476026a056c139015913e601084f887230ba41c845c98812239a0afc24702bd0fb628083ec871f03142e4430986120e3a1a6c2fd0699093e17e824e8aa70d2c49540ad88d602b227cc1c70aa508c611884f889130b8c24443ed88aa0fb2309c0ff114101b60a6806c8b93008c2e44611823a1cca13ac287047e09d4161426b89421b52131c22f0f1d05e62488228801300240bc41db83b6098c135867c8bc7042c1f940e98812095c07481b68baf23ac41f43c586261c9a000c459038a0f140e880010f0d174e0f488068b770a6c22a81fd03ed0fc61f8842a8507177c16c423d803a071c022419f8506062c11e819e8633100c22f8448862f0c5c18c88048b5f0f2c27f42b9843e0ae2079c0f30dc5141636486cb0a0a1aca214c37308d2052c214447788121dfc0a584768b3b1304234842a851308c4116814883730a1c14481b88b130d0425688948b0f05bc0f188688ad7122c112455980de1e8a266c49d09990e3e1c7865885170a2c0a442dd86820bd416e4551862a0d8c2cf85a30afe162c1ff8863107d152603a88448a5707143b985b90b86150429f877b00021aa21c6c34f0f9a12540a4435b86120e341ad45218b1210ba28ac40905e20baa209c8390aa220fa12cc41304b22002057c08b015d11fe19282d8815f00ac10f8317015d10fe00f8650832306440f643eb85ee074426c843e869b00e41f582d4833b11a443a41778a2a2352060c29510a102fe05f80c0813711fc0bb809b03390c1e183834c8a1f128c2b6842e86df132c1b7442588020be42ce43ef87c60fbc36243c583a20be41e243718a7a13fc2e0830d06e21092285c38d101d13fe00f87a5059d11c61ea847089eb15042a444e5823a202a164c2c901f603dc37d42c98e2203cc398415f82be149416443fd812201fa1c0c6eb021e03f438e437f80720bf42dd437d87aa0ff21bdc37b06fa1a1c1c0868a86fb0dfc1be868886f7197c32e837b0cc1137e259810f062a1a12269c00f102d12a608d84608947128c27442af87960aba0c7c18f03d90a4617188ca8467) (ReplayFast.packedGroup 6 0xb14341869904da1ab204cc6eb01be1ff416c81430141019602f8017012a019404c834f0a65026621c80df0dd61bcc26c82a905da0e8c279867d01be143c35c80990195019604a805f002e19f403240a185da143c330406581be10e437586f309b20aa417683a309e6143c35c8065024e1bda032c3a3020a1a2a02fc0950746005c27980df0772017c37582a90142019416380f3021212c407885570d6e0bc42d4856d0aca1ae415884d90902133c24e815705fe1c6a0abc11b0d9103ce3ae845b0ea503c615483a309e60d0425886b70ada1ae426c80f30e19028604a805f0dd60aa400b84f307720e8c06f80a105e2143c078875d09b21ae43d68719024f046c36b869081e313cc06f82f10a1e1bac15483a3068204242ab859f04aa136417a81a50bd21ae42bf84370d4a081c31740a1812a017c37586ed01420bd426c83a3068204242ab859f0b52166429f83870226046c0658109115a1bda050c3a301be1d743868341021212c421f405f802e13cc1dc80950746037c05080f109b20bd409382f1066a143c36685e908b61d4c02f8724824f025400b84f30772028406f80f109b20e8c093821f0d99049e27983b901e20bd426c83a308b61d4c3828341020e037c24385ad07060e1c19181130c7a0dea078c3a301be1d743aa834101e21c3408380f311ee23d4255872d0a76158c0d183a90e7e044c4a0879481e30d0406f83350e5a040c30f86d08143005c27983b9012a0e8c06f80a101e2136412a40f189e60694366829b0ada0a5c12683f10415028600b84f3012a037c05082f10a1e095407880710f4503c626c84f307720e8c07887df05b103c621786908143005c27983b9012a0e8c06f812704aa02840ab870709da24cc27786fd01e21a2a0abc3a309e6037c0ab84ed126613bc39c80ed0d15055e1d184f301be041c27684ef0d15028627983b90746037c27684ef01421bdc08d8691034e050a050c4f309de0ee41d180a10e32041c34540a189e601e405041278746136427b875d0e1a0d04079c01f0ca9025600b86e480cf0eec176836e80cb0b1c26086b280bf040c0cb40178dde03cc00b82ed04aa019422d81ef09b2056427980df00ce1fcc4088871011e0a4c34681270dd60a9c35f8275050e0b0c357824700be196c04a86f880bf1bac06f81c100bd049e340831f091a055a079c01705da0954032845b09e6037c07986eb0cba049c27784f1051a13a42b6822d02cd049e37582a708b6136435f863302c20e7c36640f38872005e03280f30dd60a9c00b825508b613640ac84f301be049c03381ad076a0692093c45b09b2049c2ac8706824f1bac1cd85110bca1f642ab81eb04220e02079c01700ca09540ac855909e606b422d84d902b9005e12a806508b613640ac84f301be005c37580f3030213bc278828d09d215b411686bb08e6089409341818dd6070435040f3802e1bac22d84d909e6037c07984ef09e20a34274856d045a21bc0b3c4730446049a079c04103d61a3200bc93108b6136427980df02ce10240da84ef0d4206f43a7868d01e6005c393416788b6136427980df081206d427786a1037a1a3407d80f30e6a1c7400bc0170c65057606f8409036a13bc0b3406582b20194374405f8a1e1a8200bc02b0bc205ac12c892f00be005c04583d882b31bbc0ae84f301be060412a84d903ee116c0ed84390dd60a9c34d82970f46148435f87b502b213420edc45b09b2076c0e7869a83b713cc06f81db0dd60a9c0f882970a621afa0f8c6a7051a1a8a0edc4f301be22440f8839b0dd9060636f825503ee06040ed845b05ea136427981d1023e10e437582a703762314375817301be044c08e86fd069e1f344a984910df20a4c12541db88b613cc10781d108721bac1538199028e1c0a0ccc1c103b506060fb825503f2066437582490e32060437b4249823e1b6a0ccc1f904aa07dc22d84d909e6037c0cc86f7037a1a8410fc4ef052e24420ccc1f903ee0954279811f035a06640d386fc8333047420e85b30a8e118208fc1d108b60bd426c81bd11121e2429e8535033606642b985cd0a82080c124843d08c20a841e083df023e08aa0fcc1f709e6083c0fc86eb028e1c0c2eb874e841f051c38b41f9828e1c0c3a781a7043e1cd20fbc15d0dd1056e0ad84d083e30bc43d181f70a1e1b34350816103e21afa0fbc2f10f460cd428786cd0d421a9c0b082190d7e063c0fc869283b71e143d341a58d9a0a34359415d911e05720cbc3410aa1057636d81f709e6051c0ae86e680070c4c2f184d50005057637786df01be065c37584f3028e095426c826302ba13bc278828d09d215b411688a508e6088c37180f903b5057606f819704aa136437581c704d61b8c1a788410f9a12540d2839f0d3e056c0ae820e84d7071c07c866e84c71b8437581c701be084c08585db0dc60d3c131849109e20a342b681da84c70d3c248867884ab037c379424b84261aba0fdc2130216028a0cbc4f30996240415b8943094612140cb41f789e6051c0fb86eb0dce1b6c0e386ed0af21bba0fbc6db01be1bb437786f30dbe0e6c0d385170dc614d42cc841c83e7233c20e41a7892e17220c0c1c70af1059e1da86cc828f22440fb80df0cae15b403d886f0bc20a3c0c781ed045e09540f9824b0eae069c43784a10302059c1858146830321bc25081fb028e)))) (q (q (ReplayFast.packedGroup 6 0x18e431b81750c8500860a6802100fe1e3437386e102361e8c3784021913e1b9c01086e10236111c37840218dce053406682ef0dd61ff40b881c90de211ac2168879004105c637580990dce05340668171044208a4116823f08e6122c12f81928237046c37141938c9a1924133864682e31ff40a680cd0041028606280a0823724342a6838e813b046c39d40218dc61b8408a80c50042084c0428171013a159c132857082e303140b8415d82d606920adc115071e13d402d41398dda02be05786e4814f116405340af8db604e436f888f05de10d43748429015e074437a86ef073e1ecc204801310361ed40078869036e057414786e303da064c1a7884102b60c1c16b41398de21b7c17781cf103a1ba422c81d105f200f420082ef037e04e4458830d0b720f442bb859b0dde0ecc41186f4839f1f9c373419582de0652054c2fb05aa02a416940f5842603d20a8c40d062e0db204ec1510ac202720cac3e703a6065206dc1c9062a043c06d41b586221f8a07ac08501ea09fa09fc13f03ce1f420d8c1c30d3901be45f806e816305ac20482ed117e10c426280b0835f21bc2f08013051e064c16a419b8faa0d2c1f282fd11fe0b420ccc3010335058615281988257147c08a8160802710240098039036e225c434408787aa021a037c40900de0b9409584750fe6210400681ae815f0bb417d834905d610141a983af06e602bc1c8406f90de17843bf828f10d5013e17f806f009d06be43785e10f76085c2c3828f047104ee09d85dc835b0c3405541a58fc21f9446d8208828f11ac49c84bf028d060e0c186f0834722b429d878107a6249c1b3415b82b62332027c04f0bb9066e27084630891021e01580870bc1065e2358050831b0bb4068418185e20d4c2ca83510a2905fe17788d308160bf41e883af0f5612242668325053102be192848880e7096449780af036100ce03980330ee905de0428021042603d42ea85550a96110a0b8c2130c890516235865881a312fc236849e815702ac0ea80d10575023e3e487eb011e05fc436825b0565048636382e911bd03a62048144802b10242648257036e00540b7817103da245c116829501d2105c17084c704fa10c206ec459012e07442e18575094d036e259803187960094018858f05b60372034c4f308c601a2018c8eb004900be0178005053a00c42ad81210686101c06d41678382070c3854165868603ec1bb88e080cb0d7c0124045838a019402241618eda11820aec1f31105019629e80650a690566042809f813e1fda0abc2a70331052619c87ce827b0c3c1e240f38a96027a064c2a3033607fa05bc01d08a102ce18981fa812b1f7c375406980761ba2033c3710f4d01962b985cd0a82019a02fc5a10a6a113201dc6f101e6017c1fe803b0dde019403482ef0f2101a6377805f012a1bbc01d805f01221b941a7806507fa02dc1448069019202cc370809901df17ac07f86da8193125448e813c80d3024414483fd0dca1bac16082a502d601a404c80b30be101a61a7802b092a01a205bc6e502361f3404c832080cb0ff440d8065012b1b9437181630db5019604a809107fa1b9408d80c90f86019405b843280cb052414581af00c9032637582a50c2e0b042ff40a7880204e2032c29502ed017e37a80910dbe00ec377806505de1f9c17782f7007a0ecc37381bf00be1bcc22c84010aee0c3409c40658dde00ec19d86db003e071402285350a8214f42e6857305ee0ecc03386f3014e20cc0e781e51106016c37181131082059201dc6f10dda03cc03283fd0dde00ec42283fd01221b9c37281bf01de046c37587df028617fa032c0910dbe0324377803b0dea0e64187834100ca1bac3ef855f0dc6073c441848f0a861b843ec88730571019618782f7007a0d0413081c309d61bcc17e83e500ca1b8418e8127821e19a2064c0c901e7024436f40c98076032437587df0dce1bbc1a0803d05ee230417b83410de61b8c20783e505fa0c3c1cc811d08921b6401240c98dde032437340eb821e16c2064c30f004a1694075403b80761b6c00f86a90a721bb42c588250dcd00ee377803b01221b6c00f86a90a6a14ec37687810dbe0d042c8828107fe1b8c36384bd0dc900ee17986ef01221b6c01d801f0d5214d437683410aba03cc01586df0de61644140834d05fa0f941f086e307fe17443ea80890192220443340f387861b82078c47d042903be08d839c81d70d041cc84b306c102860808526813303143704095837e07143814067838a116420081d105f214ac000877b07d21184100843b031a0efc01782850455019620787cf0fce200422485d103ca0b84225876480c3028c453836680bf0bf405387d480a31bbc00b84f3012a017c032809900ce0b1c050834f05da01443da807f09a2018428a40a189e6130437582ed074613cc06f850f113e028426c82f50d7e116c39b84b90e4902861d187550e7e1cb407780ea80cf13cc033409980ca017c04a801709e6026426c84390dd60b1c26082ed09e6037c28786bf08b61c1408286828133037c38680df0eaa026439f82ab09e6028437582c7020a070433340a185da132c34089010856154c246887c8133068c3cc851e80cb017c1768095002e13cc06f84390dd60aa403286f309b20264038805081330bb406f850f113e1bac04c834f0fce1ed424884d10512) (q (ReplayFast.packedGroup 6 0x24a4113405b88d601443a081630ebd000e0c6805b0006065c397405b831a11ac21c80510dd61cbc3a081770ebd001e00c802d0dce001c02d85810f9a1bac0898105047a14e429d858b0ac6228c01286f080b7006401686e7000e000c02d872a800703143098003010610cc375405b8032015e0e583cb129e13fa003c6e700ae1b8c0498019003e0d7401682f901da045428f889b0a7a14d400380050b8215a43b580d701aa0b6c1a386f1003e072c1e58423083e05ec0be8457047609a407840578032007c01682f900b603b408a84b500ad016e39e80a10e39015e00c801f005a0be4076811502c6147c44d853d0a6a00142e0876b0c26035c395872905b6072c1e580a9083e115c397403d805605ac3ee84e30232108200cc0190db6017404a8335012a00b41d3830f0052002417c86f10802003437187e705c20b8c3ca8495007a1b1c375403d82260e9c187800d0dc60224378835d007a09840848135096622dc2cf85a90dde15042b280ab026e016c02b81550f160ab40d0819f0cc90256016807586ba002418e86e1019a0264081830f0c7d017636d801900520f34376401980121b6c02e8019061e1b941d386e700ea0cd4378407585f21004012800d0b1a1b8c3c0813501290176004801906ba0c3c18e802d0dc2033404c81030c7d00b600486e48033015401086ec801b1b4c2b74009805a0c3c00c801f029a01540208009001a1bbc02c83c302221bac370812103ad01663278848807f1b8427286e2803300fc00c86db112200b400686ef07321ba41ae80190dce0c3c19a831d0dc2139437187df0dd606ec093403f8032223c36d402d8dda01540a68139008200b400c8009086a102443785e102d6226414781ed045e0f54058402d8dda01540a6813900320104004800d028d006600c802d0de201540a6804102720034377839906820c3c01e840103ea0b742a384b30dd61ba40e888830fbe1b8a016c0190a9200643788055029a010409c830f001a00f401f86eb00b20d0401686e680b31d4401687df126d00fe1878401096600fc3a8839905b900fe1e5802503921f4a00cc0b501461b6a009c1830db500360068055029a030c020813906ba10d4187801903de074400986eb066a1ecc44887b5063a1b8400786e7122a1b8c07b86710cd208640c784090cc606dc0ba81fc8027030c006833500aa0534061804102720064006835d063a07bc02a84350026224417d86e70302145416981bb08d20e2420a86f48033030c006888f0dd1003602a814d0186010409c830f05f200f400681d10de2100422c80a70dce1f9c16f80190f2e1b8c1a1803f0b26150c1ee82bd00b1006602a814d0186010409c80190dd60de4370802300ba056200cc055029a030c020813905f200f404b84eb0b7216fc19f83430b361e0437183e902521e5426b86e105f6034a006c6f100aa0534061804102721ba403a833110ae003400c86e1122a017437140d389660c4408781b506ce0e5c19f8343072a04a437140c988021df2061c14d00aa1b6c0048435018607bc05182fb035d028e00f80a28187053402a8009016a1ba41ea81a9048611ac3ff837d07ee109c3f482d3090a09141f384c2816b1b6c0c186e880e701cc1e7892e802b1fd400a406981be01a2052c343048100e601c8194807707bc01d409f82de2212032c23504610176200830f05f200f41a180f7010a07d42bf854f0b3e027a017c72b008a1c92016c2f9007a100402e401785f20c3c00e840103960f2c03240098dca005c37386db001201ec05286e9037a222429a854108c21bb4089830f09fe00b437580e103ae17da016c8890a6a15043bd802d08c214ec3c0876b0a7a160c2b981bd03a204440648849005e1bbc10181ff05f6115422d849305a60b5437a84ab06520f9c3db83b10169029600e80a4815f1d4c022875a814b1ba4051c0450de1002637386db001204040c180a3061e11ac09186e303ae047a051c46b003a1bac088844f0a7214ec2c58781061e0b3c45783c70dde10ac3cb84ab0e261b8a03ec7970ddd01762cb80248013005c05287430e421d1c380810d00121d1403e81bd0bed00260528701002e1d1c390874305f20024188810d00ba11ac47183d30a760f1c3c084830daa0e943a6405d814a005c3a187010e8e1c84188810d055e1d2a004c7210e8e0c44380810d003a1bac06881c7042614f429a85390f6215a42c185410a961d2400480af041a028c0618733010600141aa80e70f920944089827104de017425880d2814b005c36d80a50dc21b14376810d0622238c29a85390a82152c373811b0786238c29c854b062204340ac834311f1046e37582130146185437440a58dc21b6c36280170dce040408d80a508d60c4408681a70dc6047e1a181a2814b11ac188810d0dd602940e38213078e0c7434b87c70855046e08d810d0de2072c3d888430a7214ec2a58781023e056637783db0dc5047e188815882370c4408686eb01a2071c109853d0a721ec42c1854b041a028c37180830de21bbc1aa84b30252207c1384101802e1bb2068c23707e61baa057c2370c321baa00bc6e5015e005c37486e7003e0114378891b08521bbc08f86f4802f02bc0c1846b05da034448d80170de902860e583130b5d008609c86db0042227c3ef8099029a033437386eb0dc20284080883d10f2) (ReplayFast.packedGroup 6 0xde43708313081e056400586ed063a03dc334400b85de234a003c0010022003400189230dda001c37581c30966002c3cb86e301fa103c23a866c8017248c37686eb09660c3c014831d0dc2008c087800b0dc60d0c04280eb00c21dc41e381868017176416584de800f0004001800d1246002c00087e705c60b84376802906021b841f080150dc603dc400816b000e094409680bf0ec6029200ac129108203940c4808e80230004001884b0dd1003600180010022005c37786ed0dc60c3c17b83410732047401f801505be0b8c00c80690dea00342cf85a30b32162c15f83e5070a0e1c012832309ae1b9c1bf876108a607a44154019804e0cc200bc0010006004437786ed0732212c37480690dea0ed425687df0dd60b2c0d840158dde0c3c44680690dea16242d1858b0fce0094373401180060bbc17e819a801b12b43f6400b8056031c003c16b11860522001c0010db6001c378800d00061b9c2be830d069a17143b880110016174c401400380021b6c00380550de21ba403d81c5001a103c00f86a90a761e0400a82f30dda20a4187833f09fe0f1c49780030dd500561f2840f0126007c354853d0b0607140b480730dc61bac02f80f90dde06640328133075e1bd40c4845d054e12bc2fa806702ae09cc0c5809a801b1ba40e2801f0d5214e42c586e10626243427f86e7078e171417e83e5006e103c00681ab03120ce43e0845309ce01a42bd400d87ee0fe40c284630909001e36d81830001000e08888ee80031b9400480df0002000c3794005861e0592001c005001a001c00a8027000607bc02a807f0095005637683a70db60c3c0b286e2800f003400181ef00aa01fc42b8055000607bc03f800505e61bb41d386db020e17ec3bc83b6800b1bc4001800d03de015403f8007000a005437a83ab05560d24180845d002e006430286010c0e1f541b586030ee20cdc0dc815f0bd9006608a86e2802f000c00681ef00aa01fc0038005002a1bd41d582ab0f521e6c313838b05a1005602a83ad05321614194832502820a5400a846304b900160068055000e000c0f7807f0f1a001437a82ab0b021bac16381670c2d00161d687bd0009001e00181ef00aa01fc1ae8017000e0e841d580690ebd005e00680550f9a0e3405d80bd0f7d00561a4830105c60542003c0550286001c00180010c0a0eec279803b09e6015400381430c0a148c28e85250a36182430586010c1a11ec152829f06590036370800303de01541898017001a0bbc00181ef00aa01fc2e2800b0099003606686e1000607bc02a8077018a03ba001c6e90006002600086f28007002426980030db50016180800480131ba400186ed000200343798009002a009c02982e303be11941274015861e0e9c066831d01320edc32940098012009c180885700a60b8c1f285c50f8a0b4423285d10022177c10281d506360fea004c30f074e033418e80990011003600088530db9002632981d9077900161a783171199000e378800300021bcc40c86e88007001400186e70dc623442be80ed022a14ec199833702a5001602b86e68007000c00080550de6022437386ed05fa17142be87cd011a002c0d64003820e0c3c15786e6800300b4001807903a2006400682f90012001402080190002015401040098e72056c3934003800a0104017800100f2074400c800d0006002421a8055002a0c74393813d0dd60314448874f03761a54023864a800b01e400686db0256001438e807900321b6c002800d0002000c004843500aa102400a872707260bb445685350a82038c2548728805f006402a86db0002008644880208033003403a4017863a00ba006c001066a003403c86db02561b8a006c001000610d402a8017001a1b6c03c86eb020a22b429a854108c2044c3e686ec802f102412b84c903220382006c6db00f20e9c187801911ea041c29a853b0a821e0423087fb02260cfc3ca86e2800b04bc3098535000a0caa000c6f100aa000402080170dda000403c800300120c3c053800c805f01fc06680990be5003602a807f108a1b9a000c07908b210040e882f9001a0d7436d801f105a14ac0e2800102c21ee401c853d079203241f48573077e126440685b4801b000c006802f007a1b6a017c00d00f207440018009086a015401780810df2031402d402f80f2000c00f805d005d0036001800d0db6007c057400d80060024040840100f20be41d3830f01ba003405386eb012a1bf400f8044812b025425b83b6812b17ec08381210e05005e1ae801680f3000c374405d8036238c29a85390a82152c0b6877a80b70d74188831d0c4617cc023c5b703da08d411680ce807b1c9c00d80ae8073171c2e785cd0a6e15d42a2814f008d006608a856f116a118200bc2ef0fce0082003c1150139000e00380030352005c37888350159005e00c80550012010403c8003005a005c06686e1013203fc2f54017835200e40b5802b0a5200f43ee86eb02ba1b8c10e81cd022a03042ff400780aa002400c802d0006010403c86ed11ea041c1d3830f0a760f4c3c083c706d212ac49c86f11026106c20c846f0de9000e0018019005a1b9c376801d020e0e9c464853b0f02005c00386f0802f005c00c400788d60c3c36583d2800700b400c800900aa1b9c00382ed0812063448d809f0776000c02d834f0f9a0a2424a82cd123a))) (q (q (ReplayFast.packedGroup 5 0x42c1098679051a19d2001c0030dd21eb400040038002000c003400580020c0c004800500d622ac0484009802207840ee809080070024001800101be1b9433d80048013000400483cd0f46003c00c82e700c606ca005c0110002005c00e800d0015007600b801b8122000200bc01100061bac26582ed002e10440a58374802f000c3758011117e0c3400d83c7002a007437480030dd61b6c00b84ff07a61b840de80ed0dce0484371401d80020b9c00887a300c6169a00dc00300331bac23b8010802f03fc1e94015802a0042001c0010022000c048800300021eb4005c5e70015000e001834f0a660002001c01504c21b8c000882f0dde045c00082ff0efe20bc37784090dd205340a585bd09b61bd41dd82c70612000a00ac00105fe0512000c0010dbd001600080048023000437686df001202443d686db05e6004c372800b020e0c1419f821a8013000406f8004800f07bc04840058dbe1bb400287ad000a001c004800b8de201b437940098b961b92003c6db000e172c49986eb01721b9408383a7076e218400586e6800f1b6c2e586e3000e218449a80cb0dce0944089801d00861e8406c40058dda004404880050dca0054004813d063a0e9c06680990ca60ef407482f10db5001637280410102001200ac6e5066a020419a86db000b041c1d3801f061e001402c86e302761bba004c0910dd2005437286eb0212026400480cd074e0bfc28a801706aa0edc32040178d1208ca004c0810011005600a83350db5005637486eb128e070400f80490a761e0402088af0dca020437788b302761b8a008c6ed012200442ac86da8023004400a80170dc2043400d831110de18ec12886e31072029404280f30aa9005e063886f04b224bc2c3825307b2022c41540158dd20044373801512621b8a00ac30f037a0d0c07d83d7016e0f1c29d878106c60e942ce86f48023024400880150cbe1b6a00ac6ed002a1b8418886eb0dd20704088831d0cd1005601a80868023004402786da80231b9c02086eb0022034429c853b0a961e0400a801d038e1bb437186e10f62049405986ef01061f2200ac01d0dda1b8407a87f680231bac00886ed0dc601f418784f880231bac3b3853b0f0203e401a86ed06860d9418788af0dea0d9c3778469076212ac098813f09b6078c19487f0801b01c440d400b838e19aa004c6eb054a17e43fc85ea800f041c233400387460aac34740018012037c37880010022003400180070dce06fc005817f0dd61bb425980db061e00c437080fd0f2e1b8a005c0010022001c37383cb037e0034001800b004e0a44376830f004a163c2e08053109a1ef437a400b837e) (ReplayFast.packedGroup 2 0x5437480df0de6002c37280050dde0bd400881730dd610a437a84d908b60a9c00380090dc205e4328810b062619fa004c0030db6002c37280050dde00440048000800f1bcc00586e5000a1bbc37a84d900061b6c17a80110002001c370800990221b8c1a28767073e14f429a85ab0b32144c1978382800f)) (q (ReplayFast.packedGroup 1 0x4a000c001000b002c372400180220004204819c8003001c37380df0022000400286f5006601bc2388050800f0004008800705fe11da003c0030db6) (ReplayFast.packedGroup 0 0x180010035000e00280010006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14315 : (runProg 6 (evenMask 217) (s14315,get4 s14315 0) p14315).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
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
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  intro h8 h34 h36 h38 h44 h68 h78 h85 h86 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u35 := (R u44 (R u36 (R u34 Z1820 34) 36) 44)
  have u40 := (R u44 (R u36 (R u34 Z1829 34) 36) 44)
  have u52 := (R u44 (R u36 (R u34 Z1832 34) 36) 44)
  have u4 := (R u44 (R u36 (R u34 Z1833 34) 36) 44)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z5997 u4 4) u40 40) u68 68) u104 104)
  have u89 := (R (R (R (R Z5998 u4 4) u40 40) u68 68) u104 104)
  have u59 := (R (R (R (R Z5999 u4 4) u40 40) u68 68) u104 104)
  have u123 := (R (R (R (R Z6000 u4 4) u40 40) u68 68) u104 104)
  have u99 := (R (R (R (R (R Z6848 u4 4) u35 35) u40 40) u68 68) u104 104)
  have u116 := (R (R (R (R (R Z6859 u4 4) u40 40) u52 52) u68 68) u104 104)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s14315 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1224 u8 8),(R u37 Z2703 37),(R Z4773 u8 8)⟩,⟨(R (R Z405 u68 68) u104 104),(R (R Z1552 u78 78) u86 86),(R u121 Z2973 121),(R Z5146 u78 78)⟩,⟨Z683,(R u101 Z1998 101),Z3273,(R (R Z6938 u40 40) u104 104)⟩,⟨(R Z931 u86 86),Z2401,Z3602,(R Z931 u86 86)⟩⟩,⟨⟨(R u1 Z43 1),(R Z1354 u89 89),(R Z2777 u38 38),(R Z4815 u8 8)⟩,⟨Z482,Z1615,(R u121 Z3138 121),(R Z5505 u86 86)⟩,⟨Z747,(R (R Z2169 u98 98) u108 108),Z3306,(R (R Z7194 u40 40) u104 104)⟩,⟨Z1016,(R u44 Z2442 44),Z3743,Z1016⟩⟩,⟨⟨Z247,(R u91 Z1422 91),Z2832,(R Z4914 u78 78)⟩,⟨Z560,Z1653,Z3199,Z5750⟩,⟨Z771,(R u37 Z2278 37),Z3382,(R (R Z7376 u40 40) u104 104)⟩,⟨Z1109,(R u57 Z2499 57),Z3816,Z1109⟩⟩,⟨⟨Z335,Z1500,Z2887,(R Z5072 u78 78)⟩,⟨(R (R Z665 u69 69) u78 78),(R u101 Z1891 101),Z3245,(R (R (R (R Z6756 u4 4) u40 40) u68 68) u104 104)⟩,⟨Z823,(R Z2350 u38 38),Z3471,Z823⟩,⟨Z1184,(R u116 Z2621 116),Z3881,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R Z1248 u86 86),(R u101 (R u85 Z2736 85) 101),(R Z4781 u8 8)⟩,⟨(R u65 Z437 65),(R u91 Z1584 91),(R u121 Z2978 121),(R Z5171 u78 78)⟩,⟨Z687,(R u121 Z2102 121),Z3279,(R (R Z7011 u40 40) u104 104)⟩,⟨(R Z935 u86 86),Z2409,Z3632,(R Z935 u86 86)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1358 u89 89),Z2800,(R Z4855 u8 8)⟩,⟨(R Z506 u78 78),Z1622,(R u121 Z3150 121),Z5599⟩,⟨Z754,(R u99 Z2214 99),Z3313,(R (R Z7267 u40 40) u104 104)⟩,⟨(R u116 Z1028 116),Z2451,Z3749,(R u116 Z1028 116)⟩⟩,⟨⟨(R Z272 u38 38),(R u91 Z1427 91),Z2853,(R Z4955 u86 86)⟩,⟨Z603,Z1657,Z3203,Z5847⟩,⟨Z775,(R u101 Z2304 101),Z3412,(R (R Z7463 u40 40) u104 104)⟩,⟨Z1113,(R u34 Z2558 34),Z3822,Z1113⟩⟩,⟨⟨(R Z349 u69 69),Z1507,(R u116 Z2896 116),(R (R Z5093 u78 78) u86 86)⟩,⟨(R Z670 u69 69),(R u101 Z1901 101),(R Z3258 u123 123),(R (R (R (R Z6821 u4 4) u40 40) u68 68) u104 104)⟩,⟨(R u65 Z859 65),(R Z2355 u38 38),Z3495,(R u65 Z859 65)⟩,⟨(R u85 Z1189 85),(R u99 Z2632 99),Z4669,(R u85 Z1189 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1307,(R u101 (R u85 Z2745 85) 101),(R Z4785 u8 8)⟩,⟨(R Z455 u89 89),(R u91 Z1591 91),(R u121 Z2982 121),Z5297⟩,⟨Z691,(R u44 Z2130 44),Z3288,Z7026⟩,⟨(R u91 Z973 91),Z2429,Z3641,(R u91 Z973 91)⟩⟩,⟨⟨(R u1 Z100 1),(R u91 Z1381 91),(R Z2804 u86 86),(R Z4898 u8 8)⟩,⟨(R Z511 u78 78),Z1641,Z3174,Z5659⟩,⟨Z759,(R u44 (R u36 Z2232 36) 44),Z3339,Z7282⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),Z2471,Z3756,(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u78 78) u86 86),Z1447,Z2857,Z5003⟩,⟨(R (R Z616 u68 68) u108 108),(R (R u99 (R Z1812 u97 97) 99) u100 100),Z3208,Z5851⟩,⟨(R Z798 u8 8),(R u101 Z2313 101),Z3441,(R (R Z7541 u40 40) u104 104)⟩,⟨Z1158,Z2574,Z3830,Z1158⟩⟩,⟨⟨Z382,Z1525,(R Z2909 u104 104),(R Z5106 u78 78)⟩,⟨Z675,(R u101 Z1941 101),(R Z3263 u123 123),(R (R (R (R Z6860 u4 4) u40 40) u68 68) u104 104)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z2378 u78 78),Z3546,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1203,(R u116 Z2688 116),(R Z4740 u8 8),Z1203⟩⟩⟩,⟨⟨⟨Z35,Z1344,Z2764,(R (R Z4807 u8 8) u86 86)⟩,⟨Z475,(R u91 Z1598 91),(R u57 Z3106 57),(R Z5463 u86 86)⟩,⟨Z729,Z2162,Z3294,(R (R Z7146 u40 40) u104 104)⟩,⟨Z990,(R u44 Z2436 44),Z3666,Z990⟩⟩,⟨⟨(R u99 (R u65 Z130 65) 99),(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2828,(R (R Z4906 u78 78) u86 86)⟩,⟨(R u91 Z554 91),Z1648,Z3194,Z5737⟩,⟨Z764,(R u44 (R u36 Z2240 36) 44),Z3375,(R (R Z7371 u40 40) u104 104)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z2485 u104 104),Z3810,(R u85 (R Z1094 u69 69) 85)⟩⟩,⟨⟨(R Z323 u8 8),(R u85 Z1482 85),Z2863,Z5039⟩,⟨Z642,(R u99 (R Z1817 u97 97) 99),Z3219,Z5872⟩,⟨Z811,(R u101 Z2322 101),Z3449,(R (R Z7711 u40 40) u104 104)⟩,⟨(R u85 Z1178 85),Z2585,Z3868,(R u85 Z1178 85)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z1533,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R Z5126 u78 78)⟩,⟨Z679,(R u37 Z1974 37),Z3268,(R (R Z6909 u40 40) u104 104)⟩,⟨Z904,Z2382,Z3570,Z904⟩,⟨Z1212,(R u116 (R Z2697 u100 100) 116),(R (R Z4757 u8 8) u78 78),Z1212⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1225 u8 8),(R u101 Z2729 101),(R Z4775 u8 8)⟩,⟨Z406,(R u27 Z1558 27),(R u121 Z2975 121),(R Z5147 u78 78)⟩,⟨Z684,(R u101 Z1999 101),Z3275,(R (R Z6951 u40 40) u104 104)⟩,⟨(R Z932 u86 86),Z2403,Z3603,(R Z932 u86 86)⟩⟩,⟨⟨(R u34 (R u1 Z44 1) 34),(R Z1355 u89 89),(R Z2778 u38 38),(R Z4817 u8 8)⟩,⟨Z484,Z1617,(R u121 Z3142 121),Z5538⟩,⟨Z751,Z2170,Z3307,(R (R Z7207 u40 40) u104 104)⟩,⟨(R u116 Z1019 116),Z2445,Z3745,(R u116 Z1019 116)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R u91 Z1423 91),Z2839,(R Z4915 u78 78)⟩,⟨(R u44 Z569 44),Z1654,Z3200,Z5751⟩,⟨Z772,(R u37 Z2285 37),Z3384,(R (R Z7403 u40 40) u104 104)⟩,⟨Z1110,(R u121 Z2516 121),Z3817,Z1110⟩⟩,⟨⟨Z336,Z1501,(R u116 Z2890 116),(R Z5079 u78 78)⟩,⟨(R (R Z666 u69 69) u78 78),(R u101 Z1892 101),Z3246,(R (R (R (R Z6771 u4 4) u40 40) u68 68) u104 104)⟩,⟨(R Z826 u78 78),(R Z2351 u38 38),Z3472,(R Z826 u78 78)⟩,⟨(R u85 Z1186 85),(R u116 (R u99 Z2623 99) 116),Z3882,(R u85 Z1186 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z1249 u86 86),(R u101 Z2738 101),(R Z4782 u8 8)⟩,⟨(R u65 Z441 65),(R u91 Z1585 91),(R u121 Z2979 121),(R Z5177 u78 78)⟩,⟨Z688,(R u121 Z2106 121),Z3281,(R (R Z7013 u40 40) u104 104)⟩,⟨(R u27 Z941 27),Z2415,Z3635,(R u27 Z941 27)⟩⟩,⟨⟨(R u65 Z69 65),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R Z2801 u86 86),(R Z4856 u8 8)⟩,⟨(R Z507 u78 78),Z1626,Z3158,Z5604⟩,⟨Z755,(R (R Z2219 u108 108) u123 123),Z3314,(R (R Z7269 u40 40) u104 104)⟩,⟨(R u116 Z1030 116),(R u44 Z2454 44),Z3750,(R u116 Z1030 116)⟩⟩,⟨⟨(R (R (R Z294 u69 69) u78 78) u86 86),(R u91 Z1428 91),Z2854,(R Z4957 u86 86)⟩,⟨(R Z612 u68 68),Z1658,Z3204,Z5848⟩,⟨Z776,(R u101 Z2307 101),Z3415,(R (R Z7465 u40 40) u104 104)⟩,⟨Z1114,(R u34 Z2560 34),Z3823,Z1114⟩⟩,⟨⟨(R Z350 u69 69),Z1513,(R u116 Z2898 116),(R (R Z5095 u78 78) u86 86)⟩,⟨Z672,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z3259 u123 123),(R (R (R (R Z6831 u4 4) u40 40) u68 68) u104 104)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2366,Z3508,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1190 85),(R u99 Z2639 99),(R (R Z4733 u8 8) u78 78),(R u85 Z1190 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1324,(R u101 (R u85 Z2746 85) 101),(R Z4788 u8 8)⟩,⟨Z459,(R u91 Z1592 91),(R u116 Z3089 116),Z5414⟩,⟨Z724,(R u44 (R u34 Z2132 34) 44),Z3289,(R (R Z7060 u40 40) u104 104)⟩,⟨(R u91 Z980 91),Z2430,Z3661,(R u91 Z980 91)⟩⟩,⟨⟨(R u65 Z125 65),(R u91 Z1387 91),(R Z2805 u86 86),(R Z4900 u8 8)⟩,⟨(R u91 Z544 91),Z1642,Z3178,Z5734⟩,⟨Z760,(R u44 (R u36 Z2234 36) 44),Z3341,(R (R Z7299 u40 40) u104 104)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),Z2477,Z3757,(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),(R u85 Z1475 85),Z2858,Z5022⟩,⟨(R (R Z617 u68 68) u108 108),(R (R u99 (R Z1813 u97 97) 99) u100 100),Z3209,Z5869⟩,⟨(R Z799 u8 8),(R u101 Z2316 101),Z3443,(R (R Z7661 u40 40) u104 104)⟩,⟨(R u85 Z1175 85),(R u116 Z2578 116),Z3854,(R u85 Z1175 85)⟩⟩,⟨⟨Z387,Z1526,(R u121 Z2931 121),(R Z5115 u78 78)⟩,⟨Z676,(R (R Z1957 u98 98) u104 104),Z3264,(R (R (R (R Z6861 u4 4) u40 40) u68 68) u104 104)⟩,⟨Z883,(R Z2379 u78 78),Z3550,Z883⟩,⟨Z1206,(R u116 (R Z2694 u100 100) 116),(R Z4742 u8 8),Z1206⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1345,Z2771,(R (R Z4809 u8 8) u86 86)⟩,⟨Z478,Z1606,(R u121 Z3132 121),(R Z5474 u86 86)⟩,⟨Z733,(R (R Z2164 u98 98) u108 108),Z3298,(R (R Z7150 u40 40) u104 104)⟩,⟨Z1000,Z2438,Z3668,Z1000⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R u27 Z1396 27),Z2829,(R Z4908 u78 78)⟩,⟨(R u91 Z555 91),Z1650,Z3195,Z5747⟩,⟨Z765,(R u44 (R u36 Z2241 36) 44),Z3376,(R (R Z7372 u40 40) u104 104)⟩,⟨Z1106,(R (R Z2486 u104 104) u108 108),Z3811,Z1106⟩⟩,⟨⟨(R Z324 u8 8),Z1483,Z2868,Z5053⟩,⟨Z643,(R u37 Z1885 37),(R Z3233 u59 59),(R (R (R (R Z6723 u4 4) u40 40) u68 68) u104 104)⟩,⟨Z812,Z2325,Z3463,(R (R Z7805 u40 40) u104 104)⟩,⟨Z1180,(R Z2592 u98 98),Z3874,Z1180⟩⟩,⟨⟨(R (R Z402 u68 68) u104 104),(R (R Z1547 u78 78) u86 86),(R u57 Z2947 57),(R Z5127 u78 78)⟩,⟨Z680,(R u101 (R u99 Z1995 99) 101),Z3269,Z6916⟩,⟨Z906,Z2388,Z3572,Z906⟩,⟨Z1214,(R u116 (R Z2698 u100 100) 116),(R (R Z4761 u8 8) u78 78),Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1233,(R u101 Z2732 101),(R Z4777 u8 8)⟩,⟨(R u1 Z411 1),(R u27 Z1572 27),(R u121 Z2976 121),(R Z5163 u78 78)⟩,⟨Z685,(R u101 Z2000 101),Z3277,(R (R Z6974 u40 40) u104 104)⟩,⟨Z933,Z2404,Z3613,Z933⟩⟩,⟨⟨(R u34 (R u1 Z45 1) 34),(R Z1356 u89 89),(R Z2779 u38 38),(R Z4822 u8 8)⟩,⟨Z485,Z1620,(R u121 Z3143 121),Z5571⟩,⟨Z752,(R u99 Z2207 99),Z3310,(R (R Z7230 u40 40) u104 104)⟩,⟨(R u116 Z1022 116),(R u44 Z2447 44),Z3746,(R u116 Z1022 116)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R u91 Z1424 91),Z2841,(R Z4953 u86 86)⟩,⟨(R u44 Z578 44),Z1655,Z3201,Z5752⟩,⟨Z773,(R u37 Z2291 37),Z3388,(R (R Z7426 u40 40) u104 104)⟩,⟨Z1111,(R Z2537 u97 97),Z3818,Z1111⟩⟩,⟨⟨(R Z347 u69 69),Z1502,(R u116 Z2892 116),(R Z5086 u78 78)⟩,⟨(R (R Z668 u69 69) u78 78),(R u101 Z1895 101),Z3247,(R (R (R (R Z6785 u4 4) u40 40) u68 68) u104 104)⟩,⟨(R Z827 u78 78),(R Z2353 u38 38),Z3475,(R Z827 u78 78)⟩,⟨(R u85 Z1187 85),(R u116 (R u99 Z2626 99) 116),Z3888,(R u85 Z1187 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1251 u86 86),(R u101 Z2740 101),(R Z4783 u8 8)⟩,⟨(R u65 Z443 65),(R u91 Z1586 91),(R u121 Z2980 121),(R Z5189 u78 78)⟩,⟨Z689,Z2117,Z3282,(R (R Z7014 u40 40) u104 104)⟩,⟨(R u27 Z945 27),Z2420,Z3637,(R u27 Z945 27)⟩⟩,⟨⟨Z88,(R u91 Z1379 91),(R Z2802 u86 86),(R Z4858 u8 8)⟩,⟨(R Z508 u78 78),Z1631,Z3172,Z5607⟩,⟨Z757,(R u44 (R u36 Z2228 36) 44),Z3315,(R (R Z7270 u40 40) u104 104)⟩,⟨(R u116 Z1033 116),Z2464,Z3752,(R u116 Z1033 116)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R u91 Z1429 91),Z2855,(R Z4964 u86 86)⟩,⟨(R (R Z613 u68 68) u108 108),(R u36 (R u34 Z1726 34) 36),Z3206,Z5849⟩,⟨Z777,(R u101 Z2310 101),Z3417,(R (R Z7467 u40 40) u104 104)⟩,⟨Z1115,(R u116 Z2568 116),Z3824,Z1115⟩⟩,⟨⟨(R Z352 u69 69),Z1517,Z2900,(R (R Z5100 u78 78) u86 86)⟩,⟨Z673,(R u101 Z1939 101),(R Z3260 u123 123),(R (R (R (R Z6857 u4 4) u40 40) u68 68) u104 104)⟩,⟨(R u65 Z866 65),Z2376,Z3512,(R u65 Z866 65)⟩,⟨Z1199,(R u116 Z2675 116),(R Z4734 u8 8),Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1330 u25 25),Z2753,(R Z4795 u8 8)⟩,⟨Z471,(R u91 Z1596 91),(R u116 Z3096 116),(R Z5422 u86 86)⟩,⟨Z726,(R u34 Z2135 34),Z3291,(R (R Z7074 u40 40) u104 104)⟩,⟨Z985,Z2432,Z3663,Z985⟩⟩,⟨⟨(R u99 (R u65 Z127 65) 99),(R u91 Z1388 91),Z2806,(R Z4902 u8 8)⟩,⟨(R u91 Z548 91),Z1643,Z3181,Z5735⟩,⟨Z761,(R u44 Z2236 44),Z3372,(R (R Z7312 u40 40) u104 104)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R Z2482 u104 104) u108 108),Z3786,(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩⟩,⟨⟨Z300,Z1476,Z2859,Z5029⟩,⟨Z639,(R (R u99 (R Z1814 u97 97) 99) u100 100),Z3210,Z5870⟩,⟨(R Z801 u8 8),(R u101 Z2317 101),Z3445,(R (R Z7665 u40 40) u104 104)⟩,⟨(R u85 Z1176 85),(R u116 Z2580 116),Z3861,(R u85 Z1176 85)⟩⟩,⟨⟨Z393,Z1527,(R u121 Z2933 121),(R Z5116 u78 78)⟩,⟨Z677,(R u37 Z1972 37),Z3265,(R (R (R (R Z6862 u4 4) u40 40) u68 68) u104 104)⟩,⟨Z896,(R Z2380 u78 78),Z3551,Z896⟩,⟨Z1208,(R u116 Z2695 116),(R (R Z4752 u8 8) u78 78),Z1208⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1347,(R Z2774 u38 38),(R (R Z4810 u8 8) u86 86)⟩,⟨Z480,Z1608,(R u121 Z3136 121),(R Z5492 u86 86)⟩,⟨Z739,(R (R Z2165 u98 98) u108 108),Z3304,(R (R Z7180 u40 40) u104 104)⟩,⟨(R (R Z1013 u4 4) u52 52),Z2439,Z3670,(R (R Z1013 u4 4) u52 52)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R u27 Z1399 27),Z2830,(R Z4910 u78 78)⟩,⟨(R u91 Z557 91),Z1651,Z3196,Z5748⟩,⟨Z768,(R u44 (R u36 Z2243 36) 44),Z3378,(R (R Z7374 u40 40) u104 104)⟩,⟨Z1107,(R (R Z2487 u104 104) u108 108),Z3813,Z1107⟩⟩,⟨⟨Z326,(R u85 Z1487 85),Z2874,(R Z5065 u78 78)⟩,⟨Z656,(R (R u37 (R Z1888 u33 33) 37) u38 38),Z3239,(R (R Z6729 u4 4) u68 68)⟩,⟨Z813,Z2329,Z3469,(R (R Z7806 u40 40) u104 104)⟩,⟨Z1182,Z2594,Z3875,Z1182⟩⟩,⟨⟨(R Z403 u104 104),(R Z1548 u86 86),(R u57 Z2953 57),(R Z5136 u78 78)⟩,⟨Z681,(R u101 (R u99 Z1996 99) 101),Z3271,(R (R Z6924 u40 40) u104 104)⟩,⟨Z908,Z2389,Z3575,Z908⟩,⟨Z1219,(R u116 (R Z2699 u100 100) 116),(R (R Z4764 u8 8) u78 78),Z1219⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1235,(R u101 Z2734 101),(R Z4780 u8 8)⟩,⟨(R u65 Z434 65),(R u91 Z1580 91),(R u121 Z2977 121),(R Z5165 u78 78)⟩,⟨Z686,(R u121 Z2093 121),Z3278,(R (R Z7010 u40 40) u104 104)⟩,⟨(R Z934 u86 86),Z2406,Z3614,(R Z934 u86 86)⟩⟩,⟨⟨(R u65 Z66 65),(R Z1357 u89 89),Z2781,(R Z4852 u8 8)⟩,⟨Z505,Z1621,(R u121 Z3144 121),Z5583⟩,⟨Z753,(R u99 Z2211 99),Z3311,(R (R Z7266 u40 40) u104 104)⟩,⟨Z1026,(R u44 Z2448 44),Z3747,Z1026⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R u91 Z1426 91),Z2850,(R Z4954 u86 86)⟩,⟨Z592,Z1656,Z3202,Z5820⟩,⟨Z774,(R u37 Z2296 37),Z3390,(R (R Z7462 u40 40) u104 104)⟩,⟨Z1112,Z2541,Z3820,Z1112⟩⟩,⟨⟨(R Z348 u69 69),Z1504,Z2894,(R (R Z5091 u78 78) u86 86)⟩,⟨(R (R Z669 u69 69) u78 78),(R u101 Z1896 101),Z3257,(R (R (R (R Z6798 u4 4) u40 40) u68 68) u104 104)⟩,⟨(R Z829 u78 78),(R Z2354 u38 38),Z3491,(R Z829 u78 78)⟩,⟨(R u85 Z1188 85),(R u116 (R u99 Z2630 99) 116),Z3891,(R u85 Z1188 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1253 u86 86),(R u101 (R u85 Z2742 85) 101),(R (R Z4784 u8 8) u86 86)⟩,⟨(R u65 Z450 65),(R u91 Z1590 91),(R u121 Z2981 121),Z5261⟩,⟨Z690,(R u44 (R u34 Z2128 34) 44),Z3284,(R (R Z7015 u40 40) u104 104)⟩,⟨(R u91 Z967 91),Z2421,Z3639,(R u91 Z967 91)⟩⟩,⟨⟨(R u1 Z99 1),(R u91 Z1380 91),(R Z2803 u86 86),(R Z4888 u8 8)⟩,⟨(R Z510 u78 78),Z1635,Z3173,Z5649⟩,⟨Z758,(R u44 (R u36 Z2231 36) 44),Z3316,(R (R Z7271 u40 40) u104 104)⟩,⟨(R Z1036 u68 68),Z2465,Z3754,(R Z1036 u68 68)⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R u91 Z1430 91),Z2856,Z4980⟩,⟨(R Z614 u108 108),(R (R u34 (R Z1737 u33 33) 34) u38 38),Z3207,Z5850⟩,⟨Z780,(R u101 Z2311 101),Z3420,(R (R Z7540 u40 40) u104 104)⟩,⟨Z1148,(R u116 Z2571 116),Z3825,Z1148⟩⟩,⟨⟨Z381,Z1521,(R u116 Z2903 116),(R (R Z5101 u78 78) u86 86)⟩,⟨Z674,(R u101 Z1940 101),(R Z3262 u123 123),(R (R (R (R Z6858 u4 4) u40 40) u68 68) u104 104)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z2377 u78 78),Z3545,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1201,(R u116 Z2678 116),(R (R Z4736 u8 8) u86 86),Z1201⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z1331 u25 25),Z2758,(R (R Z4802 u8 8) u86 86)⟩,⟨Z472,(R u91 Z1597 91),(R (R Z3101 u108 108) u123 123),(R Z5434 u86 86)⟩,⟨Z728,Z2150,Z3293,(R (R Z7087 u40 40) u104 104)⟩,⟨Z989,Z2435,Z3665,Z989⟩⟩,⟨⟨(R u99 (R u65 Z129 65) 99),(R u91 Z1390 91),Z2810,(R Z4905 u78 78)⟩,⟨(R u91 Z550 91),Z1646,Z3187,Z5736⟩,⟨Z763,(R u44 (R u36 Z2238 36) 44),Z3373,(R (R Z7335 u40 40) u104 104)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R Z2483 u104 104) u108 108),Z3789,(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩⟩,⟨⟨(R Z322 u8 8),(R u85 Z1481 85),Z2861,Z5033⟩,⟨Z640,(R (R u99 (R Z1815 u97 97) 99) u100 100),Z3211,Z5871⟩,⟨Z809,(R u101 Z2320 101),Z3446,(R (R Z7666 u40 40) u104 104)⟩,⟨(R u85 Z1177 85),(R u116 Z2582 116),Z3866,(R u85 Z1177 85)⟩⟩,⟨⟨(R Z400 u68 68),Z1530,(R u121 Z2940 121),(R Z5125 u78 78)⟩,⟨Z678,(R u37 Z1973 37),Z3266,(R (R Z6893 u40 40) u104 104)⟩,⟨Z898,(R Z2381 u78 78),Z3568,Z898⟩,⟨Z1210,(R u116 (R Z2696 u100 100) 116),(R (R (R Z4753 u8 8) u78 78) u86 86),Z1210⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z1350,(R Z2776 u38 38),(R (R Z4811 u8 8) u86 86)⟩,⟨Z481,Z1614,(R u121 Z3137 121),(R Z5493 u86 86)⟩,⟨Z742,(R (R Z2167 u98 98) u108 108),Z3305,Z7187⟩,⟨(R (R Z1014 u4 4) u52 52),(R u44 Z2441 44),Z3742,(R (R Z1014 u4 4) u52 52)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R u91 Z1421 91),Z2831,(R Z4912 u78 78)⟩,⟨(R u91 Z558 91),Z1652,Z3198,Z5749⟩,⟨Z770,Z2276,Z3380,(R (R Z7375 u40 40) u104 104)⟩,⟨Z1108,(R u57 Z2490 57),Z3814,Z1108⟩⟩,⟨⟨Z332,(R Z1496 u89 89),(R u116 Z2886 116),(R Z5066 u78 78)⟩,⟨Z660,(R u101 Z1889 101),Z3240,(R (R (R (R Z6740 u4 4) u40 40) u68 68) u104 104)⟩,⟨Z822,Z2339,Z3470,(R (R Z7811 u40 40) u104 104)⟩,⟨Z1183,(R (R (R Z2618 u35 35) u52 52) u59 59),Z3879,Z1183⟩⟩,⟨⟨(R (R Z404 u68 68) u104 104),(R (R Z1550 u78 78) u86 86),(R u57 Z2955 57),(R Z5139 u78 78)⟩,⟨Z682,(R u101 (R u99 Z1997 99) 101),Z3272,Z6931⟩,⟨(R Z930 u86 86),Z2392,Z3577,(R Z930 u86 86)⟩,⟨(R Z1222 u8 8),Z2700,(R (R Z4769 u8 8) u86 86),(R Z1222 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14315 ok14315)
