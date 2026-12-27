import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s24620 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138548935098396) (lf 57349) (lf 57349)) (node (lf 128104984289417) (lf 999907976914124870) (lf 128104984289417) (lf 128104984289417)) (node (lf 13490512009) (lf 720657310414012436) (lf 13490512009) (lf 13490512009)) (lf 2023655)) (node (node (lf 10604372102) (lf 8265006121918684200988) (lf 10604372102) (lf 10604372102)) (node (lf 62125695688749) (lf 84671522357256) (lf 62125695688749) (lf 62125695688749)) (node (lf 12839492372788973043740) (lf 8781650062872800903194) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70926621089857)) (node (node (lf 1269787) (lf 9298276000423524368428) (lf 1269787) (lf 1269787)) (node (lf 12416622745) (lf 792718200033984524) (lf 12416622745) (lf 12416622745)) (node (lf 62129454243941) (lf 122058407919676) (lf 62129454243941) (lf 62129454243941)) (lf 3408169)) (node (node (lf 122606218076303) (lf 16576643084) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575599) (lf 666610815545278478) (lf 12953575599) (lf 12953575599)) (node (lf 62129856946257) (lf 140753461313646) (lf 62129856946257) (lf 62129856946257)) (lf 3457383))) (node (node (node (lf 106501) (lf 105565196386356) (lf 106501) (lf 106501)) (node (lf 3288702989) (lf 16576774224) (lf 3288702989) (lf 3288702989)) (node (lf 5302181903) (lf 1071938082557263892) (lf 5302181903) (lf 5302181903)) (lf 17114833147)) (node (node (lf 83417800140907063963435012) (lf 8855211866882985787432) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 864788446912544936) (lf 891787498379329544) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 139653010940118) (lf 87967104892960) (lf 139653010940118) (lf 139653010940118)) (lf 9482770504547611443392)) (node (node (lf 18143888236557) (lf 9298240000213807661152) (lf 18143888236557) (lf 18143888236557)) (node (lf 138001394393243) (lf 87968178241548) (lf 138001394393243) (lf 138001394393243)) (node (lf 132506789404901) (lf 127556637229126) (lf 132506789404901) (lf 132506789404901)) (lf 3506487)) (node (node (lf 10625756967207516225564) (lf 16577052686) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 96718788228421268288176160) (lf 8781370833098833657870) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 111225898279995991999184944) (lf 3441009))) (node (node (node (lf 13355786375) (lf 139654083887216) (lf 13355786375) (lf 13355786375)) (node (lf 7315234829) (lf 15972884590) (lf 7315234829) (lf 7315234829)) (node (lf 14295916691) (lf 8781370839695903424538) (lf 14295916691) (lf 14295916691)) (lf 140754468946108)) (node (node (lf 1237015) (lf 9150593959243499175976) (lf 1237015) (lf 1237015)) (node (lf 4094074901) (lf 999873890375925768) (lf 4094074901) (lf 4094074901)) (node (lf 17181712606) (lf 891809488611885104) (lf 17181712606) (lf 17181712606)) (lf 3195149)) (node (node (lf 51129237020685) (lf 806229004821676040) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860061) (lf 108857020432396) (lf 68723570860061) (lf 68723570860061)) (node (lf 909419) (lf 14898937936) (lf 909419) (lf 909419)) (lf 3227975)) (node (node (lf 3557138473) (lf 98416626106394) (lf 3557138473) (lf 3557138473)) (node (lf 7121298999747529801888) (lf 8191246159524894654478) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 2007219) (lf 3391869))) (node (node (node (lf 756688309476966532) (lf 9150341751067296202780) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7449600047) (lf 1044909887320064008) (lf 7449600047) (lf 7449600047)) (node (lf 1108007568553951382) (lf 9445624763136495632410) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9445881521099733975230)) (node (node (lf 31338296188937) (lf 9297969755648862617644) (lf 31338296188937) (lf 31338296188937)) (node (lf 1466519) (lf 78071499702284) (lf 1466519) (lf 1466519)) (node (lf 61029942616135) (lf 130853695766576) (lf 61029942616135) (lf 61029942616135)) (lf 3490073)) (node (node (lf 17044242358287) (lf 98415820259340) (lf 17044242358287) (lf 17044242358287)) (node (lf 139100905906333) (lf 14898937868) (lf 139100905906333) (lf 139100905906333)) (node (lf 110621361578709332567834702) (lf 140746079174736) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3424599)) (node (node (lf 11745419399) (lf 891816092325429308) (lf 11745419399) (lf 11745419399)) (node (lf 98530627489893313900199942) (lf 1044913185855602702) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16980582645) (lf 1135001672419401772)))) (node (node (node (node (lf 548871) (lf 98967589650476) (lf 548871) (lf 548871)) (node (lf 1044931881915957384) (lf 1153030368271532102) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 745551) (lf 8191147083631627206676) (lf 745551) (lf 745551)) (lf 141303956283625)) (node (node (lf 1204243) (lf 8486529180390187106332) (lf 1204243) (lf 1204243)) (node (lf 62126769446953) (lf 8781343808202534502408) (lf 62126769446953) (lf 62126769446953)) (node (lf 69825498701911) (lf 96767761055776) (lf 69825498701911) (lf 69825498701911)) (lf 141304358904001)) (node (node (lf 50031738707987) (lf 8855274923874838855732) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711688377) (lf 10334978060) (lf 16711688377) (lf 16711688377)) (node (lf 66528037642343) (lf 140750105870396) (lf 66528037642343) (lf 66528037642343)) (lf 3326251)) (node (node (lf 8191210140627843104918) (lf 135805256138764) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325179) (lf 8781316789903305113614) (lf 17114325179) (lf 17114325179)) (node (lf 70926084202545) (lf 1153049056546455644) (lf 70926084202545) (lf 70926084202545)) (lf 3178861))) (node (node (node (lf 1220741) (lf 105565599039546) (lf 1220741) (lf 1220741)) (node (lf 892973) (lf 753715) (lf 892973) (lf 892973)) (node (lf 53331750412361) (lf 9932996628) (lf 53331750412361) (lf 53331750412361)) (lf 2072701)) (node (node (lf 99516339626131) (lf 6862999535715749363752) (lf 99516339626131) (lf 99516339626131)) (node (lf 1080969475564880040) (lf 891787500258377736) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1843297) (lf 10738171936) (lf 1843297) (lf 1843297)) (lf 3252619)) (node (node (lf 33537051025429) (lf 9150666050922397696102) (lf 33537051025429) (lf 33537051025429)) (node (lf 9224227824150620029082) (lf 11811553292) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136904835915945) (lf 999907975236386886) (lf 136904835915945) (lf 136904835915945)) (lf 3440955)) (node (node (lf 106113677910173) (lf 806241100255068180) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691323553) (lf 96766553096206) (lf 106115691323553) (lf 106115691323553)) (lf 141303419314353) (lf 3473779))) (node (node (node (lf 13355901063) (lf 9371648634557661675544) (lf 13355901063) (lf 13355901063)) (node (lf 12617908397) (lf 127555362160732) (lf 12617908397) (lf 12617908397)) (node (lf 1531287650685304852) (lf 792718202986954778) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 70927023726687)) (node (node (lf 10671562903) (lf 9150611973642008690728) (lf 10671562903) (lf 10671562903)) (node (lf 846777897163571348) (lf 8781650052977196253192) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 7181492323) (lf 8560181059691454447664) (lf 7181492323) (lf 7181492323)) (lf 3326221)) (node (node (lf 103914654638235) (lf 98415418146824) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738221912093) (lf 1044943972181000204) (lf 35738221912093) (lf 35738221912093)) (node (lf 13429788193594314408036) (lf 17180917840) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3195211)) (node (node (lf 1315106069726691332) (lf 999897533902471194) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 680003) (lf 9530114062) (lf 680003) (lf 680003)) (lf 2056419) (lf 3383707))) (node (node (node (lf 900812294652502150) (lf 7084324429206577840156) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 97318524477583) (lf 78074452492296) (lf 97318524477583) (lf 97318524477583)) (node (lf 6241869907) (lf 1044919782925271066) (lf 6241869907) (lf 6241869907)) (lf 70927023841393)) (node (node (lf 84122774184073) (lf 9150449846254446313516) (lf 84122774184073) (lf 84122774184073)) (node (lf 1368215) (lf 1152999578522468364) (lf 1368215) (lf 1368215)) (node (lf 108203214755541699262988326) (lf 8560289146082511536176) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3293467)) (node (node (lf 86441664369572064459407374) (lf 98418102239244) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9298023808194401632412) (lf 17180917772) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 140203907735783) (lf 884828) (lf 140203907735783) (lf 140203907735783)) (lf 3277149)) (node (node (lf 2751782921) (lf 12617441340) (lf 2751782921) (lf 2751782921)) (node (lf 126458200129735) (lf 9445777878926756741134) (lf 126458200129735) (lf 126458200129735)) (lf 16980549861) (lf 1080987063388209219)))) (node (node (node (node (lf 1204357) (lf 123156845821996) (lf 1204357) (lf 1204357)) (node (lf 163831125229612) (lf 2023504) (lf 163831125229612) (lf 163831125229612)) (node (lf 876635) (lf 846758099980615700) (lf 876635) (lf 876635)) (lf 1153058410315186360)) (node (node (lf 82814444134824463330082835) (lf 8855473070163815612446) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11216124835161333678124) (lf 8560009900915381501960) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 69825364451359) (lf 103364830920736) (lf 69825364451359) (lf 69825364451359)) (lf 141304224686273)) (node (node (lf 10404369013426366930962) (lf 9298239976024551850036) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 9150449853405299277976) (lf 84669643309068) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 62129454227529) (lf 108857825820742) (lf 62129454227529) (lf 62129454227529)) (lf 3309873)) (node (node (lf 53328528793629) (lf 140749501890572) (lf 53328528793629) (lf 53328528793629)) (node (lf 1581121) (lf 84671925010446) (lf 1581121) (lf 1581121)) (node (lf 62129722695729) (lf 1071984262045859944) (lf 62129722695729) (lf 62129722695729)) (lf 3309933))) (node (node (node (lf 4764803079) (lf 123159664394326) (lf 4764803079) (lf 4764803079)) (node (lf 4094042157) (lf 14899634270) (lf 4094042157) (lf 4094042157)) (node (lf 1513262256791076936) (lf 8781695095570539806740) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 70926889361469)) (node (node (lf 117110136316053) (lf 7084387486198430908456) (lf 117110136316053) (lf 117110136316053)) (node (lf 483379) (lf 1044909887320621064) (lf 483379) (lf 483379)) (node (lf 70925010329681) (lf 130852622024736) (lf 70925010329681) (lf 70925010329681)) (lf 3514795)) (node (node (lf 51131384569883) (lf 9372081032898448162936) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738222026797) (lf 96764271394828) (lf 35738222026797) (lf 35738222026797)) (node (lf 132506789159081) (lf 999907976175927366) (lf 132506789159081) (lf 132506789159081)) (lf 3350935)) (node (node (lf 123708011454617) (lf 999897533499818004) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197728441) (lf 7305757407988951777294) (lf 141300197728441) (lf 141300197728441)) (lf 1007733) (lf 3375481))) (node (node (node (lf 9740061028098481635332) (lf 6346436651858344083484) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3288719399) (lf 1153057309192093790) (lf 3288719399) (lf 3288719399)) (node (lf 1761367) (lf 103364428267546) (lf 1761367) (lf 1761367)) (lf 141304358985967)) (node (node (lf 14429642899) (lf 9298275998224501112872) (lf 14429642899) (lf 14429642899)) (node (lf 516153) (lf 666610811518697484) (lf 516153) (lf 516153)) (node (lf 1876069) (lf 999895880608383024) (lf 1876069) (lf 1876069)) (lf 3260687)) (node (node (lf 103364831715482) (lf 999897532694511624) (lf 103364831715482) (lf 103364831715482)) (node (lf 68723570810909) (lf 655372) (lf 68723570810909) (lf 68723570810909)) (node (lf 13429788193594314358828) (lf 130849266434128) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3178833)) (node (node (lf 6912548903) (lf 98417028988960) (lf 6912548903) (lf 6912548903)) (node (lf 1646725) (lf 1071934784022380558) (lf 1646725) (lf 1646725)) (lf 1859763) (lf 12885450816))) (node (node (node (lf 147337511141389) (lf 9297933718055750565916) (lf 147337511141389) (lf 147337511141389)) (node (lf 131403519221903) (lf 6936642379230459625480) (lf 131403519221903) (lf 131403519221903)) (node (lf 53332555817045) (lf 122056126218266) (lf 53332555817045) (lf 53332555817045)) (lf 70927023808609)) (node (node (lf 101715094446217) (lf 8486403088396713525292) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825639449) (lf 846758097832804364) (lf 3825639449) (lf 3825639449)) (node (lf 128108608413863) (lf 1071953475720282160) (lf 128108608413863) (lf 128108608413863)) (lf 3211553)) (node (node (lf 122606352326811) (lf 135802974158860) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362592303) (lf 130849266434060) (lf 4362592303) (lf 4362592303)) (node (lf 139654084813030) (lf 14899052638) (lf 139654084813030) (lf 139654084813030)) (lf 3211615)) (node (node (lf 7046766601) (lf 1071960077420576828) (lf 7046766601) (lf 7046766601)) (node (lf 126458200121478) (lf 6493947549655459119124) (lf 126458200121478) (lf 126458200121478)) (lf 16443416757) (lf 123155503644696)))) (node (node (node (node (lf 872488965) (lf 136350985551916) (lf 872488965) (lf 872488965)) (node (lf 163834346553390) (lf 16576643152) (lf 163834346553390) (lf 163834346553390)) (node (lf 7449747535) (lf 9932767252) (lf 7449747535) (lf 7449747535)) (lf 8389615675)) (node (node (lf 14161240211) (lf 7084324435803647606824) (lf 14161240211) (lf 14161240211)) (node (lf 106114751783081) (lf 96766150443016) (lf 106114751783081) (lf 106114751783081)) (node (lf 105785658228184424395685918) (lf 108862389141536) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 9482770506747171700960)) (node (node (lf 102265051635858) (lf 9150666030031676768320) (lf 102265051635858) (lf 102265051635858)) (node (lf 8254873627) (lf 87966299193356) (lf 8254873627) (lf 8254873627)) (node (lf 66528037642281) (lf 1071965570347958342) (lf 66528037642281) (lf 66528037642281)) (lf 3359031)) (node (node (lf 53330676293661) (lf 891811142040076302) (lf 53330676293661) (lf 53330676293661)) (node (lf 70922862469153) (lf 6936696425724523053070) (lf 70922862469153) (lf 70922862469153)) (lf 70926084153425) (lf 3260783))) (node (node (node (lf 4764917767) (lf 139653010145376) (lf 4764917767) (lf 4764917767)) (node (lf 59927477755949) (lf 1466476) (lf 59927477755949) (lf 59927477755949)) (node (lf 5839167571) (lf 720660608143589402) (lf 5839167571) (lf 5839167571)) (lf 141304224768189)) (node (node (lf 7822230220957885309074) (lf 9371783751342576058408) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466531) (lf 127552476479496) (lf 1466531) (lf 1466531)) (node (lf 70925010313249) (lf 8781650066171335786528) (lf 70925010313249) (lf 70925010313249)) (lf 3211529)) (node (node (lf 33537319477261) (lf 16576544819) (lf 33537319477261) (lf 33537319477261)) (node (lf 33539064504349) (lf 103360267517964) (lf 33539064504349) (lf 33539064504349)) (node (lf 9150666052579047833768) (lf 9445777909713082318918) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3522881)) (node (node (lf 1008911880453079196) (lf 806241100657721370) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115288670369) (lf 8781496933888400261134) (lf 106115288670369) (lf 106115288670369)) (lf 2023669) (lf 3506553))) (node (node (node (lf 9740205152083657170948) (lf 7379454319987958022172) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 61026184060943) (lf 891787497707765768) (lf 61026184060943) (lf 61026184060943)) (node (lf 12618104419007622332438) (lf 891797394789285914) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 141304358756543)) (node (node (lf 7895918115861830975622) (lf 6862999537914772619308) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515687) (lf 846754799297871884) (lf 1515687) (lf 1515687)) (node (lf 15638241507) (lf 11811913776) (lf 15638241507) (lf 15638241507)) (lf 3391763)) (node (node (lf 18144022454287) (lf 1071931485487259656) (lf 18144022454287) (lf 18144022454287)) (node (lf 95509714830349899516968988) (lf 7248412684) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 69826572574823) (lf 1071978764487606352) (lf 69826572574823) (lf 69826572574823)) (lf 3342673)) (node (node (lf 11342766215) (lf 98418102599728) (lf 11342766215) (lf 11342766215)) (node (lf 125358554284164) (lf 127552879132686) (lf 125358554284164) (lf 125358554284164)) (lf 8389566565) (lf 702645109250031640))) (node (node (node (lf 1216014782356905990) (lf 9297969746852769595420) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1071961176731410598) (lf 8781316786604770230280) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 68725987057693) (lf 140747824168986) (lf 68725987057693) (lf 68725987057693)) (lf 70927023611969)) (node (node (lf 828750302635278484) (lf 8486529189186280128556) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8120705081) (lf 81370034634764) (lf 8120705081) (lf 8120705081)) (node (lf 9076843046387410583718) (lf 8560181066288524214332) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3227941)) (node (node (lf 122606352326799) (lf 1466380) (lf 122606352326799) (lf 122606352326799)) (node (lf 8523341883) (lf 1071984262045827084) (lf 8523341883) (lf 8523341883)) (node (lf 139654017630382) (lf 130857453863016) (lf 139654017630382) (lf 139654017630382)) (lf 3440993)) (node (node (lf 128104984289447) (lf 13289021510) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729259986953) (lf 693635712649740308) (lf 57729259986953) (lf 57729259986953)) (lf 974951) (lf 102265050841116))))) (node (node (node (node (node (lf 155653) (lf 94569274638376) (lf 155653) (lf 155653)) (node (lf 128105521160329) (lf 1044943977214443590) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147913) (lf 8781370836397368541204) (lf 128106595147913) (lf 128106595147913)) (lf 2023639)) (node (node (lf 11678113926) (lf 8855301932278463594524) (lf 11678113926) (lf 11678113926)) (node (lf 35737416622121) (lf 693629115579973640) (lf 35737416622121) (lf 35737416622121)) (node (lf 12839492374438441811996) (lf 8781695098869074690074) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304359002361)) (node (node (lf 50031738724379) (lf 9372062976718496792620) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622837) (lf 846761396367736844) (lf 16711622837) (lf 16711622837)) (node (lf 66527500755045) (lf 127555966140476) (lf 66527500755045) (lf 66527500755045)) (lf 3162411)) (node (node (lf 122606218043535) (lf 127550328561676) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114341567) (lf 81373390077966) (lf 17114341567) (lf 17114341567)) (node (lf 62129856946225) (lf 1044957166320730204) (lf 62129856946225) (lf 62129856946225)) (lf 3539303))) (node (node (node (lf 172037) (lf 123157382692916) (lf 172037) (lf 172037)) (node (lf 7315267629) (lf 130853897093200) (lf 7315267629) (lf 7315267629)) (node (lf 7449862223) (lf 9932865556) (lf 7449862223) (lf 7449862223)) (lf 16980598971)) (node (node (lf 83418980732527781374738436) (lf 9297933724652820332584) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8855301943827497320616) (lf 108860778528776) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 123160269340830) (lf 1044923081460154400) (lf 123160269340830) (lf 123160269340830)) (lf 9482761497348356702400)) (node (node (lf 33537319477275) (lf 8855473108646722584676) (lf 33537319477275) (lf 33537319477275)) (node (lf 138001528610971) (lf 846773490995822604) (lf 138001528610971) (lf 138001528610971)) (node (lf 136904835916005) (lf 13288439878) (lf 136904835916005) (lf 136904835916005)) (lf 3522871)) (node (node (lf 10625756967207516225560) (lf 98415820898318) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 96718788228421268019740704) (lf 9445453619753585475598) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 141303419363561) (lf 3482023))) (node (node (node (lf 10134610055) (lf 139654620758136) (lf 10134610055) (lf 10134610055)) (node (lf 59927477723149) (lf 16577839214) (lf 59927477723149) (lf 59927477723149)) (node (lf 14430134419) (lf 7305703371390492999706) (lf 14430134419) (lf 14430134419)) (lf 139105000128700)) (node (node (lf 2080579607) (lf 9298167911833444024360) (lf 2080579607) (lf 2080579607)) (node (lf 7852171285) (lf 1044909887320719368) (lf 7852171285) (lf 7852171285)) (node (lf 15101313184) (lf 108863462883376) (lf 15101313184) (lf 15101313184)) (lf 3244301)) (node (node (lf 51131384569877) (lf 806241099449761800) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738221977645) (lf 13288128524) (lf 35738221977645) (lf 35738221977645)) (node (lf 68727060930667) (lf 15570108496) (lf 68727060930667) (lf 68727060930667)) (lf 3293511)) (node (node (lf 6778363945) (lf 135800021450778) (lf 6778363945) (lf 6778363945)) (node (lf 9445602264933595480224) (lf 8560181040999756775438) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 2023651) (lf 3416479))) (node (node (node (lf 900803497552822404) (lf 9297915703657241051164) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7449468943) (lf 74774038544392) (lf 7449468943) (lf 7449468943)) (node (lf 1108003719927611542) (lf 10335420442) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 9408965512754617893054)) (node (node (lf 84626873552489231146975240) (lf 7084387488397454164012) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1564839) (lf 1044913185854963724) (lf 1564839) (lf 1564839)) (node (lf 61029808365639) (lf 140749300564016) (lf 61029808365639) (lf 61029808365639)) (lf 3162395)) (node (node (lf 52228882915343) (lf 135799215603724) (lf 52228882915343) (lf 52228882915343)) (node (lf 7084401006900703232156) (lf 15570108428) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 110620845065368920025317422) (lf 1153052355081388112) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3490135)) (node (node (lf 15503581351) (lf 1112497972228702268) (lf 15503581351) (lf 15503581351)) (node (lf 98531217785703672605851654) (lf 78072574083086) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16712114405) (lf 900825483422752832)))) (node (node (node (node (lf 548883) (lf 102266124582956) (lf 548883) (lf 548883)) (node (lf 1044936279962468488) (lf 655411) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 876623) (lf 792714905525813268) (lf 876623) (lf 876623)) (lf 141303956185273)) (node (node (lf 1812111379) (lf 9150666010240467468316) (lf 1812111379) (lf 1812111379)) (node (lf 11215908654132681343016) (lf 7305631303900850290696) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 53332690001951) (lf 792721501521838112) (lf 53332690001951) (lf 53332690001951)) (lf 141304224751857)) (node (node (lf 10404224882845128286226) (lf 9297996781644673400884) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12416524441) (lf 84668569567244) (lf 12416524441) (lf 12416524441)) (node (lf 62129454243881) (lf 103361341521980) (lf 62129454243881) (lf 62129454243881)) (lf 3440943)) (node (node (lf 8191210140627843072142) (lf 130849266098188) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819226783) (lf 6493947546356924235790) (lf 12819226783) (lf 12819226783)) (node (lf 62129856716849) (lf 130849266565212) (lf 62129856716849) (lf 62129856716849)) (lf 3195245))) (node (node (node (lf 1105927) (lf 123158187999296) (lf 1105927) (lf 1105927)) (node (lf 4094009357) (lf 1466460) (lf 4094009357) (lf 4094009357)) (node (lf 62128917192783) (lf 130851816718356) (lf 62128917192783) (lf 62128917192783)) (lf 68727732019293)) (node (node (lf 117110136283283) (lf 7084360464600666636328) (lf 117110136283283) (lf 117110136283283)) (node (lf 1080969475564863656) (lf 9127460872) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 53332690051153) (lf 122056528871456) (lf 53332690051153) (lf 53332690051153)) (lf 3293443)) (node (node (lf 51129237069845) (lf 9298276037806919712880) (lf 51129237069845) (lf 51129237069845)) (node (lf 1126004372998078618) (lf 96763197653004) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 132506789388457) (lf 108858899660870) (lf 132506789388457) (lf 132506789388457)) (lf 3522875)) (node (node (lf 106113677910169) (lf 98416223453204) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197744817) (lf 792711605917188110) (lf 141300197744817) (lf 141300197744817)) (lf 132507124957360) (lf 3539315))) (node (node (node (lf 13356032135) (lf 8855148807692109463576) (lf 13356032135) (lf 13356032135)) (node (lf 1540269) (lf 16576774236) (lf 1540269) (lf 1540269)) (node (lf 14295916693) (lf 8191147086930162090010) (lf 14295916693) (lf 14295916693)) (lf 115457138711704186634747998)) (node (node (lf 10268893319) (lf 8855473075661373751336) (lf 10268893319) (lf 10268893319)) (node (lf 1098981675520925874) (lf 1044909887589253128) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 15504023779) (lf 891809490490933296) (lf 15504023779) (lf 15504023779)) (lf 3162383)) (node (node (lf 103914386186389) (lf 12013600776) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723839311901) (lf 108858899480588) (lf 68723839311901) (lf 68723839311901)) (node (lf 13429734148749317144620) (lf 122052099670096) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3260747)) (node (node (lf 1315106070263595012) (lf 98416626335770) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 811075) (lf 78071500242958) (lf 811075) (lf 811075)) (lf 2056403) (lf 3441023))) (node (node (node (lf 900812294652502148) (lf 8264916049926136627228) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 131403519221927) (lf 8559928836122088685576) (lf 131403519221927) (lf 131403519221927)) (node (lf 8255152219) (lf 84669643751450) (lf 8255152219) (lf 8255152219)) (lf 70927023841377)) (node (node (lf 88520954929289) (lf 9298023798844391161900) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653869361316282518) (lf 693635708220506124) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 131407277777123) (lf 999895881548021808) (lf 131407277777123) (lf 131407277777123)) (lf 3326235)) (node (node (lf 88521357615255) (lf 96765009592332) (lf 88521357615255) (lf 88521357615255)) (node (lf 9298023808193998979228) (lf 122052099670028) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 132507192058031) (lf 15972810844) (lf 132507192058031) (lf 132507192058031)) (lf 3293533)) (node (node (lf 3288670217) (lf 16577429564) (lf 3288670217) (lf 3288670217)) (node (lf 117661167575174) (lf 1071934784022609934) (lf 117661167575174) (lf 117661167575174)) (lf 16980549845) (lf 85772107743256)))) (node (node (node (node (lf 1204359) (lf 125355869110316) (lf 1204359) (lf 1204359)) (node (lf 163834346455084) (lf 6174670899) (lf 163834346455084) (lf 163834346455084)) (node (lf 1486246157188972610) (lf 108861583835156) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 2056315)) (node (node (lf 10134659219) (lf 6420241649148895789096) (lf 10134659219) (lf 10134659219)) (node (lf 11216124835161333661736) (lf 720650714417987592) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 105785658228184424664186958) (lf 846764697050382368) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141303956250849)) (node (node (lf 837756402579759250) (lf 8855301948771138011194) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1531963) (lf 792721498568917004) (lf 1531963) (lf 1531963)) (node (lf 62129454227497) (lf 999907975236288582) (lf 62129454227497) (lf 62129454227497)) (lf 3326257)) (node (node (lf 53328528793625) (lf 1112473779885522958) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738356260913) (lf 8559982882616152113166) (lf 35738356260913) (lf 35738356260913)) (node (lf 70926084186193) (lf 1153049056546488424) (lf 70926084186193) (lf 70926084186193)) (lf 3342701))) (node (node (node (lf 1543626759) (lf 126458870415456) (lf 1543626759) (lf 1543626759)) (node (lf 3288702989) (lf 15570722920) (lf 3288702989) (lf 3288702989)) (node (lf 1513271052884099144) (lf 9445777882225291624468) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 68727329366109)) (node (node (lf 117110136348821) (lf 8264979106917989695528) (lf 117110136348821) (lf 117110136348821)) (node (lf 417811) (lf 74774039101448) (lf 417811) (lf 417811)) (node (lf 53332689952801) (lf 140748226822176) (lf 53332689952801) (lf 53332689952801)) (lf 3547567)) (node (node (lf 18143888187405) (lf 12013461516) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738222026781) (lf 1071953475719790604) (lf 35738222026781) (lf 35738222026781)) (node (lf 9150666052579048063144) (lf 8781650087062056714310) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3375425)) (node (node (lf 864779649745649816) (lf 98416223682580) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115557105825) (lf 103363622961166) (lf 106115557105825) (lf 106115557105825)) (lf 1007699) (lf 3408249))) (node (node (node (lf 9740205143286557491204) (lf 6641584557038233780252) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4228259887) (lf 1071984266676387944) (lf 4228259887) (lf 4228259887)) (node (lf 52232641470535) (lf 846761398515499034) (lf 52232641470535) (lf 52232641470535)) (lf 141304358985951)) (node (node (lf 10671546503) (lf 9372062974519473537064) (lf 10671546503) (lf 10671546503)) (node (lf 93696104730989123072213014) (lf 693632409685573644) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 7315693667) (lf 1044931877553176624) (lf 7315693667) (lf 7315693667)) (lf 3293455)) (node (node (lf 103364630364308) (lf 1044933528968298504) (lf 103364630364308) (lf 103364630364308)) (node (lf 68723570745373) (lf 6174670860) (lf 68723570745373) (lf 68723570745373)) (node (lf 1957999) (lf 140746079043664) (lf 1957999) (lf 1957999)) (lf 3211601)) (node (node (lf 6912598055) (lf 891811144321777712) (lf 6912598055) (lf 6912598055)) (node (lf 15369674953) (lf 1152999578523009038) (lf 15369674953) (lf 15369674953)) (lf 1728691) (lf 15033172035))) (node (node (node (lf 1206988891270258692) (lf 9371720694350722990108) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 131403384938639) (lf 81372987424776) (lf 131403384938639) (lf 131403384938639)) (node (lf 68725987057755) (lf 127553684439066) (lf 68725987057755) (lf 68725987057755)) (lf 70927023808577)) (node (node (lf 101715631349897) (lf 8412724198492798189612) (lf 101715631349897) (lf 101715631349897)) (node (lf 8120639541) (lf 891794094777597964) (lf 8120639541) (lf 8120639541)) (node (lf 131407143526599) (lf 108864268189756) (lf 131407143526599) (lf 131407143526599)) (lf 3277089)) (node (node (lf 88521357582479) (lf 12013142028) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592287) (lf 1044957166320730124) (lf 4362592287) (lf 4362592287)) (node (lf 131957436235950) (lf 130856782774366) (lf 131957436235950) (lf 131957436235950)) (lf 3277151)) (node (node (lf 57727649128457) (lf 108857020432435) (lf 57727649128457) (lf 57727649128457)) (node (lf 1646665) (lf 6936669407425293664276) (lf 1646665) (lf 1646665)) (lf 2023543) (lf 86871887822876)))) (node (node (node (node (lf 1409359877) (lf 138550008840236) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 122057803939920) (lf 1417261) (lf 1417261)) (node (lf 5436465167) (lf 81370035126292) (lf 5436465167) (lf 5436465167)) (lf 8523833435)) (node (node (lf 7748434236364146507923) (lf 7379472340983537303592) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030849705) (lf 7305757404690416893960) (lf 132503030849705) (lf 132503030849705)) (node (lf 140202833862871) (lf 891800693324169248) (lf 140202833862871) (lf 140202833862871)) (lf 9482770506747171700928)) (node (node (lf 102265185853586) (lf 9298239982621621616704) (lf 102265185853586) (lf 102265185853586)) (node (lf 94905178124558541550665754) (lf 10737680396) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 62129453998121) (lf 1153030364848586822) (lf 62129453998121) (lf 62129453998121)) (lf 3408183)) (node (node (lf 53330676293657) (lf 98415820800014) (lf 53330676293657) (lf 53330676293657)) (node (lf 96716463925156082222497824) (lf 87970459942926) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 70926084153393) (lf 3285391))) (node (node (node (lf 9597689991) (lf 131956831289446) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416781) (lf 974956) (lf 59926672416781) (lf 59926672416781)) (node (lf 6107619411) (lf 87971265249306) (lf 6107619411) (lf 6107619411)) (lf 141304224719037)) (node (node (lf 7822230218758660702340) (lf 9150449844055423057960) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466515) (lf 9127690248) (lf 1466515) (lf 1466515)) (node (lf 70925010214945) (lf 103365904662576) (lf 70925010214945) (lf 70925010214945)) (lf 3227913)) (node (node (lf 51129505521677) (lf 98415417589768) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570860085) (lf 999902477677985804) (lf 68723570860085) (lf 68723570860085)) (node (lf 9150666052578913616040) (lf 1071965570348187718) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3547567)) (node (node (lf 1008911880453079192) (lf 846775146571595802) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197695665) (lf 891790796914212878) (lf 141300197695665) (lf 141300197695665)) (lf 2056437) (lf 3187075))) (node (node (node (lf 92919001325703) (lf 8412471988117571960860) (lf 92919001325703) (lf 92919001325703)) (node (lf 3154436111) (lf 74772159496200) (lf 3154436111) (lf 3154436111)) (node (lf 122609976631495) (lf 8191246166121964421146) (lf 122609976631495) (lf 122609976631495)) (lf 140204578824415)) (node (node (lf 1253401) (lf 7084360466799689891884) (lf 1253401) (lf 1253401)) (node (lf 1515671) (lf 891790796242665484) (lf 1515671) (lf 1515671)) (node (lf 16443580645) (lf 122057602613296) (lf 16443580645) (lf 16443580645)) (lf 3227925)) (node (node (lf 52229017165851) (lf 1071955126732570632) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557187741) (lf 130849266335756) (lf 106115557187741) (lf 106115557187741)) (node (lf 62129856897071) (lf 127550597431376) (lf 62129856897071) (lf 62129856897071)) (lf 3375445)) (node (node (lf 15503532199) (lf 999897535378866224) (lf 15503532199) (lf 15503532199)) (node (lf 1630279) (lf 9530343438) (lf 1630279) (lf 1630279)) (lf 8389566517) (lf 864783491928686632))) (node (node (node (lf 1216014783430647814) (lf 7084387479601361141788) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 8781505959783715618958) (lf 5903651732698609958920) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12839492374438441861204) (lf 999883785980575770) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70926889590849)) (node (node (lf 828746454143238280) (lf 9150611975841031946284) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3825541145) (lf 1044916484389896204) (lf 3825541145) (lf 3825541145)) (node (lf 9076870068535266164902) (lf 891816087560699964) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309861)) (node (node (lf 122608365609119) (lf 974860) (lf 122608365609119) (lf 122608365609119)) (node (lf 4228243487) (lf 1153049056546455564) (lf 4228243487) (lf 4228243487)) (node (lf 1974385) (lf 140753058660456) (lf 1974385) (lf 1974385)) (lf 3514795)) (node (node (lf 128104447402121) (lf 108857825738803) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874249) (lf 8559982885914686996500) (lf 57729796874249) (lf 57729796874249)) (lf 974935) (lf 105563585773596))))) (node (node (node (node (node (lf 548869) (lf 131952670539816) (lf 548869) (lf 548869)) (node (lf 828759099802173576) (lf 108863664521286) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 15638012041) (lf 792714903646765076) (lf 15638012041) (lf 15638012041)) (lf 113643749955258445950943288)) (node (node (lf 11678236815) (lf 8855337961075482624028) (lf 11678236815) (lf 11678236815)) (node (lf 62125695688745) (lf 8191047997842755108872) (lf 62125695688745) (lf 62125695688745)) (node (lf 1826911) (lf 9445777885523826507802) (lf 1826911) (lf 1826911)) (lf 141304359002353)) (node (node (lf 32437673615379) (lf 9372080991117006307372) (lf 32437673615379) (lf 32437673615379)) (node (lf 12953526441) (lf 891797393312530444) (lf 12953526441) (lf 12953526441)) (node (lf 57731273498697) (lf 12617351228) (lf 57731273498697) (lf 57731273498697)) (lf 3195179)) (node (node (lf 122608365592719) (lf 127555362160652) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325103) (lf 8559955861018387841038) (lf 12819325103) (lf 12819325103)) (node (lf 62129856913489) (lf 1071978764487606364) (lf 62129856913489) (lf 62129856913489)) (lf 3228009))) (node (node (node (lf 10000343173) (lf 138550545711156) (lf 10000343173) (lf 10000343173)) (node (lf 499757) (lf 135805658841168) (lf 499757) (lf 499757)) (node (lf 6375989263) (lf 122055723565076) (lf 6375989263) (lf 6375989263)) (lf 17114816699)) (node (node (lf 99516071190675) (lf 9371720700947792756776) (lf 99516071190675) (lf 99516071190675)) (node (lf 1080961229026328744) (lf 891787499184635912) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 139653010940062) (lf 87968178634784) (lf 139653010940062) (lf 139653010940062)) (lf 3162371)) (node (node (lf 51129505521691) (lf 9150621013826612281444) (lf 51129505521691) (lf 51129505521691)) (node (lf 855787295844221082) (lf 891809487940616204) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 128108608659625) (lf 130855172161606) (lf 128108608659625) (lf 128108608659625)) (lf 3359035)) (node (node (lf 10625756967207516209176) (lf 1071955127135223822) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 96718788228420168508112928) (lf 7305703364793423233038) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 132507192074417) (lf 3391859))) (node (node (node (lf 11208351879) (lf 6346382606463792283672) (lf 11208351879) (lf 11208351879)) (node (lf 12617908397) (lf 17181335680) (lf 12617908397) (lf 12617908397)) (node (lf 117661972979858) (lf 792718202181648410) (lf 117661972979858) (lf 117661972979858)) (lf 140754468896956)) (node (node (lf 5838675991) (lf 8486529186987256873000) (lf 5838675991) (lf 5838675991)) (node (lf 93091568025198314593337364) (lf 8560289124092278980616) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 17181712544) (lf 891809489417191472) (lf 17181712544) (lf 17181712544)) (lf 3260685)) (node (node (lf 51131384569869) (lf 846775145363636232) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221977629) (lf 108857825738764) (lf 35738221977629) (lf 35738221977629)) (node (lf 68726792478765) (lf 884816) (lf 68726792478765) (lf 68726792478765)) (lf 3539273)) (node (node (lf 6778429481) (lf 12013748250) (lf 6778429481) (lf 6778429481)) (node (lf 9445602263833815416992) (lf 891790798793261070) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 2023635) (lf 3539325))) (node (node (node (lf 900812293645844612) (lf 6641602571436743295004) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 61027123585039) (lf 1071931485486940168) (lf 61027123585039) (lf 61027123585039)) (node (lf 1108007568553853078) (lf 84668570009626) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2105473)) (node (node (lf 10330428900450345598996) (lf 9297996777246626889772) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564823) (lf 78072573444108) (lf 1564823) (lf 1564823)) (node (lf 61029808136231) (lf 999895880608481328) (lf 61029808136231) (lf 61029808136231)) (lf 3195163)) (node (node (lf 52228882882575) (lf 98416625664012) (lf 52228882882575) (lf 52228882882575)) (node (lf 9298023808194401697964) (lf 884748) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 110621361578709332567638062) (lf 14898937948) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3539287)) (node (node (lf 15503515783) (lf 12616958003) (lf 15503515783) (lf 15503515783)) (node (lf 98531217821735768159698950) (lf 8781650056275731136526) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16712114389) (lf 1008911876090257472)))) (node (node (node (node (lf 1161964988953313284) (lf 105564659515436) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 8560118009301034123400) (lf 1466448) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 745539) (lf 8781442893991406600212) (lf 745539) (lf 745539)) (lf 9445854497302812360888)) (node (node (lf 1812127763) (lf 9297915704756752678942) (lf 1812127763) (lf 1812127763)) (node (lf 91882494649641645491191848) (lf 87970057289736) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 69825498701855) (lf 8191147090228696973344) (lf 69825498701855) (lf 69825498701855)) (lf 141304224751841)) (node (node (lf 10404368998033204142098) (lf 8855301945472603127860) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 16711622825) (lf 999883785980035084) (lf 16711622825) (lf 16711622825)) (node (lf 66527500754985) (lf 1044938474891575356) (lf 66527500754985) (lf 66527500754985)) (lf 3178801)) (node (node (lf 1318945) (lf 130853897093132) (lf 1318945) (lf 1318945)) (node (lf 17114325167) (lf 7305604285601620901902) (lf 17114325167) (lf 17114325167)) (node (lf 70926084186217) (lf 8781695136252470034526) (lf 70926084186217) (lf 70926084186217)) (lf 3244397))) (node (node (node (lf 1006706695) (lf 138551351017536) (lf 1006706695) (lf 1006706695)) (node (lf 7315365933) (lf 974940) (lf 7315365933) (lf 7315365933)) (node (lf 62128917192777) (lf 1153002877057990676) (lf 62128917192777) (lf 62128917192777)) (lf 70926889492573)) (node (node (lf 117108525703317) (lf 9150395800859894513704) (lf 117108525703317) (lf 117108525703317)) (node (lf 1466419) (lf 74772965359624) (lf 1466419) (lf 1466419)) (node (lf 70925010329693) (lf 127554087092256) (lf 70925010329693) (lf 70925010329693)) (lf 3318163)) (node (node (lf 33537051025421) (lf 9372063014101892137072) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548349) (lf 999895880608120844) (lf 1548349) (lf 1548349)) (node (lf 136904835899561) (lf 1071965570348056646) (lf 136904835899561) (lf 136904835899561)) (lf 3277117)) (node (node (lf 123705863954585) (lf 12013699092) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197744801) (lf 8560081961807954444302) (lf 141300197744801) (lf 141300197744801)) (lf 140753663541424) (lf 3342709))) (node (node (node (lf 1122313) (lf 8855301930079440338968) (lf 1122313) (lf 1122313)) (node (lf 12617908397) (lf 130853897093212) (lf 12617908397) (lf 12617908397)) (node (lf 16443416725) (lf 792718204060696602) (lf 16443416725) (lf 16443416725)) (lf 115457138711704186634747966)) (node (node (lf 14429659287) (lf 9150620980841263448104) (lf 14429659287) (lf 14429659287)) (node (lf 1098979476296319124) (lf 1071931485487726600) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15504007331) (lf 11811815472) (lf 15504007331) (lf 15504007331)) (lf 3211535)) (node (node (lf 103914654638229) (lf 16577003528) (lf 103914654638229) (lf 103914654638229)) (node (lf 33538661785629) (lf 1071965570347876364) (lf 33538661785629) (lf 33538661785629)) (node (lf 13429788193594314407980) (lf 127550328897616) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3293515)) (node (node (lf 1368103) (lf 98417028759584) (lf 1368103) (lf 1368103)) (node (lf 1745097) (lf 999877188910710798) (lf 1745097) (lf 1745097)) (lf 2056371) (lf 3506559))) (node (node (node (lf 147336437276676) (lf 8855211860285916020764) (lf 147336437276676) (lf 147336437276676)) (node (lf 105015240155279) (lf 639585921125171208) (lf 105015240155279) (lf 105015240155279)) (node (lf 6241869851) (lf 1153006175592775706) (lf 6241869851) (lf 6241869851)) (lf 70927023841345)) (node (node (lf 88520954912905) (lf 9371810775139363586092) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362543157) (lf 720657306387382284) (lf 4362543157) (lf 4362543157)) (node (lf 128108608643271) (lf 1044931877821808688) (lf 128108608643271) (lf 128108608643271)) (lf 3440927)) (node (node (lf 88521357615247) (lf 103366105989132) (lf 88521357615247) (lf 88521357615247)) (node (lf 1564735) (lf 127550328897548) (lf 1564735) (lf 1564735)) (node (lf 140203907735727) (lf 17180917852) (lf 140203907735727) (lf 140203907735727)) (lf 3342685)) (node (node (lf 7046832169) (lf 103366106251324) (lf 7046832169) (lf 7046832169)) (node (lf 126457260597382) (lf 9445804900524521013262) (lf 126457260597382) (lf 126457260597382)) (lf 16980549813) (lf 92369177608216)))) (node (node (node (node (lf 1335431) (lf 126455380754476) (lf 1335431) (lf 1335431)) (node (lf 1342130966965370924) (lf 12013240400) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 5436465223) (lf 891794096254402580) (lf 5436465223) (lf 5436465223)) (lf 8523849851)) (node (node (lf 10403094675) (lf 6641602578033813061672) (lf 10403094675) (lf 10403094675)) (node (lf 97318524526761) (lf 8781370829800298774536) (lf 97318524526761) (lf 97318524526761)) (node (lf 105784551419033653416149022) (lf 846764698124124192) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141303956250817)) (node (node (lf 86871888846994) (lf 9298239979323086733370) (lf 86871888846994) (lf 86871888846994)) (node (lf 4094124059) (lf 846764694902669324) (lf 4094124059) (lf 4094124059)) (node (lf 66527500738601) (lf 1044943972181082182) (lf 66527500738601) (lf 66527500738601)) (lf 3391797)) (node (node (lf 53330676293663) (lf 1112477078420455438) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738221944865) (lf 9445426598155821203470) (lf 35738221944865) (lf 35738221944865)) (lf 70926084186161) (lf 3162479))) (node (node (node (lf 2617368583) (lf 131956428636256) (lf 2617368583) (lf 2617368583)) (node (lf 7315267629) (lf 16577790056) (lf 7315267629) (lf 7315267629)) (node (lf 1513271053890756686) (lf 6936696432321592819738) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 68726792364093)) (node (node (lf 6641530511650192507012) (lf 9150422822457658785832) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482931) (lf 9127559176) (lf 1482931) (lf 1482931)) (node (lf 70925010313297) (lf 1044923081460252704) (lf 70925010313297) (lf 70925010313297)) (lf 3383707)) (node (node (lf 33537319477269) (lf 98418102820912) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723839311931) (lf 891816085010481164) (lf 68723839311931) (lf 68723839311931)) (node (lf 8855486620552901755048) (lf 1044943972449714246) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408193)) (node (node (lf 1008894837821505688) (lf 135799619026964) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 141300197728433) (lf 846754801445732366) (lf 141300197728433) (lf 141300197728433)) (lf 811091) (lf 3424633))) (node (node (node (lf 9740205152082650513412) (lf 6862945485923151052828) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3288719375) (lf 1153049059969204328) (lf 3288719375) (lf 3288719375)) (node (lf 52232641372183) (lf 891797393983979546) (lf 52232641372183) (lf 52232641372183)) (lf 141304358887647)) (node (node (lf 14429708439) (lf 9372080988917983051816) (lf 14429708439) (lf 14429708439)) (node (lf 1515699) (lf 720654007852449804) (lf 1515699) (lf 1515699)) (node (lf 7315726437) (lf 96764271657008) (lf 7315726437) (lf 7315726437)) (lf 3326223)) (node (node (lf 103364831715476) (lf 1112516660436992008) (lf 103364831715476) (lf 103364831715476)) (node (lf 95509714830349899919622172) (lf 122052099571724) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 62129856929895) (lf 1044957166320730192) (lf 62129856929895) (lf 62129856929895)) (lf 3244369)) (node (node (lf 11342766243) (lf 98418102501424) (lf 11342766243) (lf 11342766243)) (node (lf 15369576581) (lf 9530212366) (lf 15369576581) (lf 15369576581)) (lf 9224480056518695862450) (lf 16107044931))) (node (node (node (lf 1171471) (lf 6862999529118679597084) (lf 1171471) (lf 1171471)) (node (lf 131404458745999) (lf 666607517815701512) (lf 131404458745999) (lf 131404458745999)) (node (lf 53332555816989) (lf 10335649818) (lf 53332555816989) (lf 53332555816989)) (lf 70927023743073)) (node (node (lf 6789122479188201341064) (lf 8855446056262632734764) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362543145) (lf 81369229328396) (lf 4362543145) (lf 4362543145)) (node (lf 131407143297191) (lf 891816086486958140) (lf 131407143297191) (lf 131407143297191)) (lf 3293473)) (node (node (lf 122606352326807) (lf 16576544780) (lf 122606352326807) (lf 122606352326807)) (node (lf 8523358271) (lf 122053039210508) (lf 8523358271) (lf 8523358271)) (node (lf 139654084812974) (lf 140752387571806) (lf 139654084812974) (lf 139654084812974)) (lf 3318163)) (node (node (lf 89464347826477860678582280) (lf 108863664291910) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 57729796874311) (lf 7305604288900155785236) (lf 57729796874311) (lf 57729796874311)) (lf 991351) (lf 94568469331996)))) (node (node (node (node (lf 73733) (lf 123156980039726) (lf 73733) (lf 73733)) (node (lf 401453) (lf 127555362160720) (lf 401453) (lf 401453)) (node (lf 6375989319) (lf 999880487445594132) (lf 6375989319) (lf 6375989319)) (lf 8523833403)) (node (node (lf 1220629) (lf 8264916056523206393896) (lf 1220629) (lf 1220629)) (node (lf 132504104607919) (lf 103363220307976) (lf 132504104607919) (lf 132504104607919)) (node (lf 123710025162911) (lf 891800694397911072) (lf 123710025162911) (lf 123710025162911)) (lf 9482770506747171569856)) (node (node (lf 1286173) (lf 9298276011418640646208) (lf 1286173) (lf 1286173)) (node (lf 105016045559963) (lf 87967104499724) (lf 105016045559963) (lf 105016045559963)) (node (lf 66527500509225) (lf 13288308806) (lf 66527500509225) (lf 66527500509225)) (lf 3424567)) (node (node (lf 10625612834976808796184) (lf 9529876494) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 96718788228421268288241712) (lf 720654011879129102) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 62129454063665) (lf 3309935))) (node (node (node (lf 10134560903) (lf 136355548954736) (lf 10134560903) (lf 10134560903)) (node (lf 4094009357) (lf 15972810803) (lf 4094009357) (lf 4094009357)) (node (lf 6107586579) (lf 720660608948895770) (lf 6107586579) (lf 6107586579)) (lf 140754468946164)) (node (node (lf 7822230220957683957892) (lf 9298023796645367906344) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482805) (lf 130851011411976) (lf 1482805) (lf 1482805)) (node (lf 12987084341976450596896) (lf 846773494217146416) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3326217)) (node (node (lf 51131384602653) (lf 806222407751811080) (lf 51131384602653) (lf 51131384602653)) (node (lf 33539064438813) (lf 1044938474622779404) (lf 33539064438813) (lf 33539064438813)) (node (lf 7449976939) (lf 1153030364848816198) (lf 7449976939) (lf 7449976939)) (lf 3162439)) (node (node (lf 1008911880453062808) (lf 891797393312735258) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 141300197695649) (lf 108861181181966) (lf 141300197695649) (lf 141300197695649)) (lf 2007267) (lf 3219847))) (node (node (node (lf 92919001325701) (lf 8486258964412544385052) (lf 92919001325701) (lf 92919001325701)) (node (lf 7449468967) (lf 9126903816) (lf 7449468967) (lf 7449468967)) (node (lf 122609976533143) (lf 8560181047596826542106) (lf 122609976533143) (lf 122609976533143)) (lf 140203773386943)) (node (node (lf 18143619768329) (lf 7379508371979579588652) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564851) (lf 78070694395916) (lf 1564851) (lf 1564851)) (node (lf 134155989721314) (lf 127555160834096) (lf 134155989721314) (lf 134155989721314)) (lf 3375385)) (node (node (lf 18144022421519) (lf 1071931486091722760) (lf 18144022421519) (lf 18144022421519)) (node (lf 103916399599773) (lf 140746078945292) (lf 103916399599773) (lf 103916399599773)) (node (lf 69826572574799) (lf 1071984262045827152) (lf 69826572574799) (lf 69826572574799)) (lf 3359063)) (node (node (lf 11745419427) (lf 1044933531652653104) (lf 11745419427) (lf 11745419427)) (node (lf 56630687899719) (lf 130851414065166) (lf 56630687899719) (lf 56630687899719)) (lf 7852564533) (lf 1116985074618228776))) (node (node (node (lf 1216014783430770703) (lf 8264979100320919928860) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1450033) (lf 6936669400828223897608) (lf 1450033) (lf 1450033)) (node (lf 12839366271999406669852) (lf 84669643849754) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 70926889525313)) (node (node (lf 828750302635278472) (lf 8855473077860397006892) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953526453) (lf 1153002877057400844) (lf 12953526453) (lf 12953526453)) (node (lf 9076870067985174806694) (lf 12617121852) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326245)) (node (node (lf 87421577519247) (lf 2023436) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341871) (lf 130849266565132) (lf 8523341871) (lf 8523341871)) (node (lf 62129856946281) (lf 15972810860) (lf 62129856946281) (lf 62129856946281)) (lf 3408231)) (node (node (lf 101716705222793) (lf 108859637858374) (lf 101716705222793) (lf 101716705222793)) (node (lf 1477237857281687560) (lf 6936696429023057936404) (lf 1477237857281687560) (lf 1477237857281687560)) (lf 2040055) (lf 123155772080156))))) (node (node (node (node (node (lf 155655) (lf 95669054717996) (lf 155655) (lf 155655)) (node (lf 1044936280432255142) (lf 135802974470214) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 127556839325832) (lf 96766955749396) (lf 127556839325832) (lf 127556839325832)) (lf 13872528070710259417144)) (node (node (lf 95668115988614) (lf 9150485866255372320796) (lf 95668115988614) (lf 95668115988614)) (node (lf 62125695672361) (lf 693629116653715464) (lf 62125695672361) (lf 62125695672361)) (node (lf 53332690034775) (lf 792721500716531744) (lf 53332690034775) (lf 53332690034775)) (lf 141304359002337)) (node (node (lf 50031738740763) (lf 7084387492795500675124) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953526425) (lf 84667764260876) (lf 12953526425) (lf 12953526425)) (node (lf 57731273498665) (lf 130854501072956) (lf 57731273498665) (lf 57731273498665)) (lf 3309867)) (node (node (lf 7010483411371519295630) (lf 127551335628812) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819325087) (lf 666610817424326670) (lf 12819325087) (lf 12819325087)) (node (lf 70926084202577) (lf 1071984262045827164) (lf 70926084202577) (lf 70926084202577)) (lf 3309929))) (node (node (node (lf 1122437) (lf 139650057355316) (lf 1122437) (lf 1122437)) (node (lf 368653) (lf 140749501890640) (lf 368653) (lf 368653)) (node (lf 7449731087) (lf 127553281785876) (lf 7449731087) (lf 7449731087)) (lf 139654890217658)) (node (node (lf 117108257235091) (lf 6641611585233067819048) (lf 117108257235091) (lf 117108257235091)) (node (lf 1080969475564880044) (lf 8191246156226359771144) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 139652943757470) (lf 1153009474127659040) (lf 139652943757470) (lf 139652943757470)) (lf 3195139)) (node (node (lf 15944730714125) (lf 9150666049822886068324) (lf 15944730714125) (lf 15944730714125)) (node (lf 1126004373065261234) (lf 96762392346636) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 132506789404841) (lf 140750776959046) (lf 132506789404841) (lf 132506789404841)) (lf 3391803)) (node (node (lf 88521357631641) (lf 1112519959374577678) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115691421873) (lf 792711605111881742) (lf 106115691421873) (lf 106115691421873)) (lf 141303419363505) (lf 3424627))) (node (node (node (lf 13355835527) (lf 8855139800492854706200) (lf 13355835527) (lf 13355835527)) (node (lf 1441965) (lf 122057803939932) (lf 1441965) (lf 1441965)) (node (lf 1744981) (lf 96767358402586) (lf 1744981) (lf 1744981)) (lf 2089087)) (node (node (lf 5838725143) (lf 8855464068462118993960) (lf 5838725143) (lf 5838725143)) (node (lf 103916265447573) (lf 999873891315466248) (lf 103916265447573) (lf 103916265447573)) (node (lf 6913040483) (lf 8191246178216592326704) (lf 6913040483) (lf 6913040483)) (lf 3293453)) (node (node (lf 88521223397525) (lf 891811141637423112) (lf 88521223397525) (lf 88521223397525)) (node (lf 68723839311925) (lf 999907975236206604) (lf 68723839311925) (lf 68723839311925)) (node (lf 68727060930661) (lf 15972810832) (lf 68727060930661) (lf 68727060930661)) (lf 3162443)) (node (node (lf 1315079681447624708) (lf 98416626204698) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 581699) (lf 8781541969884674048014) (lf 581699) (lf 581699)) (lf 2023603) (lf 3359103))) (node (node (node (lf 7379454317793297612932) (lf 6862963500321660567580) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 91277957943850287122137102) (lf 5903597689503081414664) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6376104027) (lf 999883785980477466) (lf 6376104027) (lf 6376104027)) (lf 70927023841401)) (node (node (lf 88520954929301) (lf 8855301941074556616748) (lf 88520954929301) (lf 88520954929301)) (node (lf 2023615) (lf 1071934784021839884) (lf 2023615) (lf 2023615)) (node (lf 108203214782563847118798886) (lf 96764271755312) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277083)) (node (node (lf 86441664369572614550798358) (lf 96760446189580) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9298023808194401697948) (lf 15972810764) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 110621361578709332299202606) (lf 15570108508) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3195229)) (node (node (lf 1384489) (lf 12617932860) (lf 1384489) (lf 1384489)) (node (lf 127008023044231) (lf 8781695092272004923406) (lf 127008023044231) (lf 127008023044231)) (lf 16712114357) (lf 1080980466318344259)))) (node (node (node (node (lf 1106053) (lf 109962706092076) (lf 1106053) (lf 1106053)) (node (lf 1044936280432255112) (lf 974928) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 876611) (lf 103364025614356) (lf 876611) (lf 876611)) (lf 1121531563521933496)) (node (node (lf 5570256915) (lf 7084324430306089467934) (lf 5570256915) (lf 5570256915)) (node (lf 11216124826914795126824) (lf 720650713344245768) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 69825364451415) (lf 7305757417884556427296) (lf 69825364451415) (lf 69825364451415)) (lf 141304224686305)) (node (node (lf 10404369013426501156891) (lf 9298023803242437673012) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 16711622809) (lf 1044919782924828684) (lf 16711622809) (lf 16711622809)) (node (lf 66528037642341) (lf 13288210502) (lf 66528037642341) (lf 66528037642341)) (lf 3211569)) (node (node (lf 18144022470681) (lf 130849870561292) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114325151) (lf 693632413309550606) (lf 17114325151) (lf 17114325151)) (node (lf 62129722695761) (lf 1071978764487721054) (lf 62129722695761) (lf 62129722695761)) (lf 3260781))) (node (node (node (lf 1543577607) (lf 123158724870216) (lf 1543577607) (lf 1543577607)) (node (lf 7315234829) (lf 2023516) (lf 7315234829) (lf 7315234829)) (node (lf 12396716473473078771784) (lf 8560289130689348747284) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 70926889492541)) (node (node (lf 117108257235077) (lf 9297969753449839362088) (lf 117108257235077) (lf 117108257235077)) (node (lf 434227) (lf 999873890375827464) (lf 434227) (lf 434227)) (node (lf 53332690051105) (lf 10738303008) (lf 53332690051105) (lf 53332690051105)) (lf 3326211)) (node (node (lf 51129237069837) (lf 9372081028500401651824) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738222026805) (lf 1044931877552914444) (lf 35738222026805) (lf 35738222026805)) (node (lf 136905372803241) (lf 8560289158177139441734) (lf 136905372803241) (lf 136905372803241)) (lf 3309885)) (node (node (lf 123705863938201) (lf 98416223551508) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115557171377) (lf 792711606990929934) (lf 106115557171377) (lf 106115557171377)) (lf 140753663492272) (lf 3252619))) (node (node (node (lf 40134926082057) (lf 8855473066865280729112) (lf 40134926082057) (lf 40134926082057)) (node (lf 1433647) (lf 1044957171353976926) (lf 1433647) (lf 1433647)) (node (lf 134154714497172) (lf 7305757414586021543962) (lf 134154714497172) (lf 134154714497172)) (lf 115457138711704186634616894)) (node (node (lf 10671546515) (lf 9150666016837537234984) (lf 10671546515) (lf 10671546515)) (node (lf 1098981675319574676) (lf 9445804897225986129928) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 126459139874978) (lf 96763197915184) (lf 126459139874978) (lf 126459139874978)) (lf 3244303)) (node (node (lf 87971467575444) (lf 98415418245128) (lf 87971467575444) (lf 87971467575444)) (node (lf 68723570810925) (lf 1153030364848504844) (lf 68723570810925) (lf 68723570810925)) (node (lf 13429788191944845590572) (lf 7248511056) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3342667)) (node (node (lf 3154452519) (lf 12013797408) (lf 3154452519) (lf 3154452519)) (node (lf 1876169) (lf 78072573984782) (lf 1876169) (lf 1876169)) (lf 1859795) (lf 12080144436))) (node (node (node (lf 147337511018500) (lf 9150359765465805717532) (lf 147337511018500) (lf 147337511018500)) (node (lf 131404458762415) (lf 8781289765007005958152) (lf 131404458762415) (lf 131404458762415)) (node (lf 6376087579) (lf 10335518746) (lf 6376087579) (lf 6376087579)) (lf 70927023808625)) (node (node (lf 101715631349909) (lf 8412616112101741101100) (lf 101715631349909) (lf 101715631349909)) (node (lf 3825639465) (lf 792714901499052044) (lf 3825639465) (lf 3825639465)) (node (lf 131407277777095) (lf 8781695110963702595632) (lf 131407277777095) (lf 131407277777095)) (lf 3490079)) (node (node (lf 105014166282395) (lf 108863664209932) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592315) (lf 7248510988) (lf 4362592315) (lf 4362592315)) (node (lf 140203773452463) (lf 127558247841886) (lf 140203773452463) (lf 140203773452463)) (lf 3162463)) (node (node (lf 3825541129) (lf 135802303250492) (lf 3825541129) (lf 3825541129)) (node (lf 1035945575462789254) (lf 5903651739295679725588) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16443547829) (lf 94568200896536)))) (node (node (node (node (lf 89070240841860) (lf 131952938975276) (lf 89070240841860) (lf 89070240841860)) (node (lf 163834346553388) (lf 7986708560) (lf 163834346553388) (lf 163834346553388)) (node (lf 6376005711) (lf 8560181044298291658772) (lf 6376005711) (lf 6376005711)) (lf 8389615707)) (node (node (lf 14161191059) (lf 6862963506918730334248) (lf 14161191059) (lf 14161191059)) (node (lf 132503030849709) (lf 792708306576998408) (lf 132503030849709) (lf 132503030849709)) (node (lf 105785658228184424664121374) (lf 891800692518862880) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141303419248833)) (node (node (lf 102265185861787) (lf 8855473088855513284672) (lf 102265185861787) (lf 102265185861787)) (node (lf 4228341787) (lf 891800691847462924) (lf 4228341787) (lf 4228341787)) (node (lf 66528037642313) (lf 108858899562566) (lf 66528037642313) (lf 66528037642313)) (lf 3424565)) (node (node (lf 53328528777241) (lf 806241099852414990) (lf 53328528777241) (lf 53328528777241)) (node (lf 70922862567473) (lf 6493974567954688507918) (lf 70922862567473) (lf 70922862567473)) (lf 62129722499121) (lf 3211631))) (node (node (node (lf 4764852231) (lf 136354475212896) (lf 4764852231) (lf 4764852231)) (node (lf 33538393350157) (lf 884787) (lf 33538393350157) (lf 33538393350157)) (node (lf 1513271053890756680) (lf 7305631313796454940698) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 114852675792889672658288700)) (node (node (lf 7822122132367603810436) (lf 9297996775047603634216) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1532083) (lf 122054918258696) (lf 1532083) (lf 1532083)) (node (lf 53332555735073) (lf 87968178733088) (lf 53332555735073) (lf 53332555735073)) (lf 3178761)) (node (node (lf 51129505521685) (lf 108863664611398) (lf 51129505521685) (lf 51129505521685)) (node (lf 33539064504365) (lf 12616957964) (lf 33539064504365) (lf 33539064504365)) (node (lf 9150634525732254580904) (lf 8781695123058330501190) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3440961)) (node (node (lf 8265006124671624773784) (lf 1071955127537877012) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197728417) (lf 8560136005003482988558) (lf 141300197728417) (lf 141300197728417)) (lf 111830139851395718072385586) (lf 3449251))) (node (node (node (lf 9740205152083657170950) (lf 7084306414808068325404) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 7449485359) (lf 846751500762972168) (lf 7449485359) (lf 7449485359)) (node (lf 12618104422856248672278) (lf 108861986488346) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 141304358887615)) (node (node (lf 14429642887) (lf 6641611587432091074604) (lf 14429642887) (lf 14429642887)) (node (lf 1564857) (lf 792711602964119564) (lf 1564857) (lf 1564857)) (node (lf 7852630117) (lf 1071953475720052784) (lf 7852630117) (lf 7852630117)) (lf 3358995)) (node (node (lf 1302559) (lf 98415418376200) (lf 1302559) (lf 1302559)) (node (lf 95509714816837451367415836) (lf 127550328799244) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 69826572574827) (lf 122053039210576) (lf 69826572574827) (lf 69826572574827)) (lf 3293521)) (node (node (lf 11745435815) (lf 12013928496) (lf 11745435815) (lf 11745435815)) (node (lf 1876181) (lf 122055320911886) (lf 1876181) (lf 1876181)) (lf 8121131061) (lf 17046683715))) (node (node (node (lf 1215997190170861574) (lf 7084360458003596869660) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 855780697969049742) (lf 666607518889443336) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 68725987057749) (lf 130852219371546) (lf 68725987057749) (lf 68725987057749)) (lf 70927023743041)) (node (node (lf 720660063086346376) (lf 9298167914032467279916) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4362543129) (lf 9932275724) (lf 4362543129) (lf 4362543129)) (node (lf 9076870068535266394278) (lf 8191246184813662093372) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3326241)) (node (node (lf 105014166282383) (lf 417804) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228341807) (lf 127550597431308) (lf 4228341807) (lf 4228341807)) (node (lf 1144046262788341934) (lf 15570141288) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3342687)) (node (node (lf 97318121824393) (lf 108859637760070) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535120453641) (lf 84672327663636) (lf 44535120453641) (lf 44535120453641)) (lf 1040503) (lf 98966515908636)))) (node (node (node (node (lf 1409392645) (lf 102266661453876) (lf 1409392645) (lf 1409392645)) (node (lf 4094042157) (lf 135805256138832) (lf 4094042157) (lf 4094042157)) (node (lf 7449731143) (lf 1044916484390387732) (lf 7449731143) (lf 7449731143)) (lf 8255266875)) (node (node (lf 46732801155093) (lf 8412490009113151242280) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030833321) (lf 8781496930589865377800) (lf 132503030833321) (lf 132503030833321)) (node (lf 140202699579551) (lf 10738073632) (lf 140202699579551) (lf 140202699579551)) (lf 9482770506746634698944)) (node (node (lf 18143888236565) (lf 8486529204579442917448) (lf 18143888236565) (lf 18143888236565)) (node (lf 138001528627387) (lf 1044923081459761164) (lf 138001528627387) (lf 138001528627387)) (node (lf 108807456308923179341512744) (lf 122059079008326) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3473719)) (node (node (lf 10625756950164884652056) (lf 12013649934) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 96718788228421268288241696) (lf 8560009904213916385294) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 70926083956785) (lf 3342703))) (node (node (node (lf 11208302727) (lf 138554572243056) (lf 11208302727) (lf 11208302727)) (node (lf 7315365933) (lf 15973376110) (lf 7315365933) (lf 7315365933)) (node (lf 14430150867) (lf 720660610022637594) (lf 14430150867) (lf 14430150867)) (lf 1153060609606975676)) (node (node (lf 7822230220957885309060) (lf 9371810772940340330536) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3825639445) (lf 140746616209416) (lf 3825639445) (lf 3825639445)) (node (lf 141302345490593) (lf 8781496952580097933360) (lf 141302345490593) (lf 141302345490593)) (lf 3178765)) (node (node (lf 33537050976269) (lf 806225706286743560) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860077) (lf 103361341259788) (lf 68723570860077) (lf 68723570860077)) (node (lf 893035) (lf 753744) (lf 893035) (lf 893035)) (lf 3211591)) (node (node (lf 124256760676515) (lf 891811142845382682) (lf 124256760676515) (lf 124256760676515)) (node (lf 141300197630113) (lf 891790797719519246) (lf 141300197630113) (lf 141300197630113)) (lf 2007251) (lf 3375485))) (node (node (node (lf 110512261111941) (lf 8855193845887406506012) (lf 110512261111941) (lf 110512261111941)) (node (lf 4228243471) (lf 999873890375270408) (lf 4228243471) (lf 4228243471)) (node (lf 1108007568553951430) (lf 891797395863027738) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9445881521099734106302)) (node (node (lf 18143619751945) (lf 8264952087519248678956) (lf 18143619751945) (lf 18143619751945)) (node (lf 1466535) (lf 9529573388) (lf 1466535) (lf 1466535)) (node (lf 1892455) (lf 11812044848) (lf 1892455) (lf 1892455)) (lf 3424537)) (node (node (lf 52229017165839) (lf 1153019920025387016) (lf 52229017165839) (lf 52229017165839)) (node (lf 139100906021021) (lf 753676) (lf 139100906021021) (lf 139100906021021)) (node (lf 61030076833839) (lf 130849266565200) (lf 61030076833839) (lf 61030076833839)) (lf 3408215)) (node (node (lf 15503515811) (lf 1071955129416925232) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768226848834) (lf 140747018862606) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 112434676557187076642734132) (lf 1134999473396146216))) (node (node (node (lf 95668115988614) (lf 9297996768450533867548) (lf 95668115988614) (lf 95668115988614)) (node (lf 26941189365801) (lf 7305604282303086018568) (lf 26941189365801) (lf 26941189365801)) (node (lf 12839492374438441861148) (lf 8560289133987883630618) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70926621089889)) (node (node (lf 828750302635262088) (lf 9298239971626505338924) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12416622761) (lf 720660604922314764) (lf 12416622761) (lf 12416622761)) (node (lf 1908841) (lf 12617220156) (lf 1908841) (lf 1908841)) (lf 3375401)) (node (node (lf 105014032031887) (lf 12013240332) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341855) (lf 140746079174668) (lf 8523341855) (lf 8523341855)) (node (lf 70926084202605) (lf 17180917868) (lf 70926084202605) (lf 70926084202605)) (lf 3424615)) (node (node (lf 128105521225897) (lf 999907980940656710) (lf 128105521225897) (lf 128105521225897)) (node (lf 15638012103) (lf 720657309608706068) (lf 15638012103) (lf 15638012103)) (lf 2089207) (lf 131951865233436))))))
set_option maxRecDepth 524288 in
private def p24620 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c141094c9b84aa0a42647c8b7065e22ba630c3070781316e256847e98b337943c44c4f8812386261bc0ed00c52a2e127821294b300ec04146f5888e12021aac31506a91b2639886c883473a1452c8157082e10240d1817902da33dc73c8c5b19362d1a0d1ca5902ae3a1c20b840b034633dc67d8c8f030215346278b350812048470b41a39c8a29640ab8e87081606045458c5919320e5437a812318be31842a684bb0f161ef4378870f0ea6068c149804f086d1bd61ca840b0dea317c630854d09761e3c0d086f38f361bca37ac40b08121bd461b854c8deb0e5469e84bb03421bd4554c7750e223a2a545ce8714b2055c0c08a8b072a397c0918aa89cbf102c62f8a7f0a9a00ec3c580830f7a093c64ec70f05212aa61ca840b193a1534554803b0106093c74482910e071c0c3dd870c993b102461bce5f0f112a2e7438a59193a2a2c61b878900761eec3818e890105326e0968e1698b329640c08e970caa326c7418123027a3162741c3951d0e102c74d854d1a563a64741870f0ecf1ef43b34e9b872a1e3c3cd872d0ed20d54741831518b1326e52c81570812327461b8c9b0f1204c472f4e9985220a4c12781f31a6a168c2ba4e978832349274ac1e700c13a0e2048e829d2712fc72e4a599d0e2962748c60308c53a0e25b8e829d1f1e3c6ec847e9d1b15343c587bd0e1e3a2e0f582929d13102c127831504293a1e10f822319f53a1620d8bbc9d0704f423f4a598816348c20d8a5915b62ec47278bbe94b3102c6918e831cfe296454d8e4f15493a0e6918b431d0300647394e7f8076020273ec13900e139ee12780849cf3102c6988e7919ed32762058c9d191e39e611c854c9cef00640374e759c821d5a739c40b1ca539c630185ff094d128630185ff094139be16f85d109ed39b627785a50ae539ae03686bf0d821eec3de86e30d72043400380549cd3006402a4c3782f2060461b4e67824238e40458e148dcf1e6c3734e658b4e15d2731c0711cc31afc72fc7bb0dc60c540874e5d8caa129272dc02700cd396631c863b0ba9395e020840107d939560f68df09c2f1e243c887bb0eea1b8c3638e169ca7392c0374e4f8c6a393a728c029016d393e12181450a9a0ef66d08070875b0eb41de82ea9c9b0aec15c80169c9736842a64e499aca12dc6554e4781e6018a722c4171a3d37be00c81f31bdd390e27783ff07d939063ba87109c7f1d643b68431081211f271ec92907d938ee10180f100cd38e600f813300d903e60328063061603e271bc17302ee0baa71ac4b7086d38ce00f80731b42152a718c7750f2138be06884608cc317fc3304325856e0c92716c14d089d38ae589812f19151d3e3a784129c5301bc713c4311c4b1b243988758864b0e1c1924e2380de1b0c02a86bb8f5e1aea308c5fd0c21382e18280608f8f382c3e34e218d9a387e3de878a989304ec624431b85620c6a70ec7c90f8d386e237816302193866045810c9c2f01b4001810c9c2b0434709cda90d7d384621f84628d9f1d043d786ce8e2f1edc38b47258f921c9253dc12f14f510e6063843908b11c5638a82c48c1b17f4296860c8b13167c2ca85891abd383e1c685729c1b050c58542c5855e0b12705c7c90f61382639b87b58f6e1ed2167c2b5059d1c5638a87b297e704ac57f47a38b9218f239ccbf3025e3042359c6b30e711e063d187809c0f132c27c47198e6a1c563e187148d6b1ad438c82d29b7f03941698dbf0db91b7e36f87b70e6d2fbe09d8bee8bdf17bc1664e0581b20baa370c12f02423002358c6b10dc1233e15b88ce85970ad416542cd856a0b32701c22704522cc2467c625119d3806117853f0a991d763e4875c8c8b188432f42c9856a0b22320c6450b76190242bc85711560ce44584dff8c06033421f84609bfb17f42f18df49bf7172426e4df9856e0c92495c5fd125537ce2f5864287470dc41d182d31b7e1cca6d9c5fd1be50f1630081df099a13da07fc5bb0b96113a07bc0ff05b603da1e1c3c505ae0f0a496c41300e636cc3a3492b861a17943074919923224ac336892c8f0f025408a470b87760eac17546ad8d5a1e1a184c3090c21099e13382d30e161edc38e4df7860a0c2c0dd40fd819a03f2107c1db09f5082610482d9041d37d6186860e9be70c3c3074df1804208cc6f7c06f1bdb0a3c6f5c6c10f7a1c3a6f4c0810106019403180d507160c2c4944de787f2372a6f2c7bb0e05378e2338de1828a18d46efc0711bbb11fc6edc6c51bb31e6c3b44dd782b2375601b842100f1374e00e81f100a91c1e35687069ba303b405a46fb8eea1bea6e7c7bd0e09373612c807a9b4b369438246a980421aa26e5c03100a937262a082570425371e10080649b8b0c2c10346f98f861e92354c1c90df21aa4361806e8e7b1eec39e4dc38b06152a6e0c53f0a9536fe3e487189b7b00546ddc4ef07d936e606f819e9b6f01bc6dac7031b671eec35f4db1806e01ea478c4e111e136be03d840b042536b635f86cb8f761b2a6d5c0eb05d536a63dd86e29b4f1b946d2c7bd0d99368e13182129b431e443ba86c69b3f1ebc37c4d9d89aa152a6cdc43908ad24a630081db05d5233e1c4832a919b0e24312832889fb078c27e4513919e24a428988cc919f140428388ce9b33076c27b41ff819a11820fcc1ff03f20baa6cbc2ed065e0e726cac4c709cd) (q (ReplayFast.packedGroup 6 0x1b64048400d8d4e0032357c6af00191aae355800c8d4b1a940064d63884236c26aec4431c5d19162ff86448c1b0c343064d598c02381a184c5fd061134ce2fe8df4841f1804107432b856e0caa331c5ff0cc5197e2ff865e8c1f17f4307409b8576026a27cc60109f11e6e3008d9889ef180427b44fb8c0213ea0dfc2b9037d07fe30181fe88bf180c22f44618c061182232c60308c9171e2e38e6e8a5b14b46fe47738f361dca67dc127011638540394ca783fa07dc0b7816b82d60baa627c0ed0dde07f40fb8e37189e06ca650c26905d51e763ba879c89b3136426d85d4993b19242b24c4f9c6e0ea414c82eb008601fa586c3b9155106d635c86cd00a601e406d815703692aa601e8aa895ff0ea413782a89567137c29a4aa9807e0baa4f7c53d0ac927b600c89ec8d7b1cc435e49ed8f9a23363a9888f8d8201b2416c3f508651f361fb843280d70804034c069001e01aa37cc4090b1318d423f43c3806239a2080c101078633f227ec2d30b6e1be438d43c380b210542cb8cfa86ab01141398082824705f4175410180b204040918ea1020201640918d0e843f34cc20e841f1ab1048e20a84170b2e34c2080c0590202048c4668415083e16243208355043e09f4124881a824704040bc80810086011404281231d1212fc02c857b0f9a107c5118d5f144a16446ae84a5097e0eb40dd86590ca60bac7418df7061e190c2de85e909fa14ca091c10100b2105474487cc8203016408088cd082a27b41ca827d0786048c320882c8247016408088cd082a2c3457f410193de040408e877f0245040610f827d049204040c081510fe904064478655043e154c332827d15520e540804aa9911e19544f7821f15522acc25484a49873080c17549ef80b210544f74101890a01d412487f502a206040428275020130d638386e88517093c145472385a61cec3914b0d8c6218d46b04aff9a9e16546a946e58f7a1b92559c4091942377c58c4aa9994a18d46504123824604c409e8c38824732840918c6493df165c69145898b12358a4f6cca50b2a329a466c8cd1a2e167c69e48cd8b2a165c68d488f80b21f3420f84151a8d1f363e68d17083234ea3e6c5830b2e34623bfc1810efd1e963d28b151606049459c47a58f4a048409d8c528f4b324c0978c348f231ae4360c7bd0d811e3e4f689ef05d51e2e15b88cc8eff0c9c08a47698ed22dac0988b0c8ed304b40a28c7a8e5b18d42a64713803239aa388c24911fd1bbe01d8387804a0182194c2b7070e0ca2371c6e30272048c09e8b0a8dc71b8c0a2813115fd1b8e58e812d1879192e20584090c6a192a309c6311ad105a625c847e80b3016420a8cfd00b2108420a816917910d563888d4f0c621bba15ec7b70efd05a60b48059083a105415e815702f205b4633821f16aa04b42048e62857b016420a82bd023a0d545a9813102862c1c3c38af486ab0474096813f028a0d522b6c7310e250af673f8059082a102c2b68059082a087c20e82bd1a962d546ab86351d010af602c82bd082a087c371805902d20af4309821f08163a3420a87118c5e18d47448d528dc72aa45ac42bd9cfe016420a840b057a15b652d8aad1c9e2aca15ec059082a107420582bd00b205a43098415043e0e5c1c8856d0dc61bbe7448d608dc705a402c84151d023a245ae456d882a18a4371863516b2358400c84bf0caa01c434f86c10b461ef42b68d5a8dc710545a98d53003212fc32a80710d3e1b042d187bd1a9a15b635c856c8c27107c20a840b189e357a231c5a30c2505a602c816908c5192e747854c8c27182c34d456d83e6379a231c41519f90d663d285b686ab31943c38c1a864f004c040416980b2107420a840b02d20af66a58b551c9e355a0b4c05908421054205816915ba2f2c7278bce82d3016420a8711072a15b402c84150e2239841ca840b081208e40b481570302054419386350a9a1e243c5878f0f221eec3de879b0eea1b8c378872d0ed21b1c37a82bc864f2d4c1ac8c6482d3016420a841f08421c4464e82391cc20e5420e827d010a09d4124835502d20f0c32088eb0c5e18d46a941698cca195408088690d2e21b2080c15102aa040404a8e71094e046c15b83270b96184c23180c105b60f0444788ed06fe17dc32581690f9a1dec3774355882a107c3888c9d1cba0d52730c139027a2d4a64ec40b189f35447278b5a8e23102c6528ca11c9e2c622b6cb59046e39f436387750e220a44127808502ae06041ac8c6a86ab0e5420a840b047215b40ab8181189e18bc2a6878f0f221e6c3ba872d0d8e39f4583812306a9313e5ae835918d915b611c839504fa107c20a840b010a1294127856d0c5e15343c587bd193915b61e1856d1ac50d660918409046e398473e42bd881239f45838123189e04341ac819d15ea022415e80db01713a8620e8d409d3f032407c4e8b8ece1d4a0d1c78b0f7a1d4a02cc1a319e5015e02c800100ad068e6918e8b03453a7617283c09d371b1437981a48db71ebc36d47618f6e1d8274cc1d704f12aa60388aa90d8d3a5e15b83269d1718d468e46f78e621bda708c6031c213a260bc8e929d0b0e540d04e83875a0bac30586a29a67239c68c84231a25239e20c84171a6515b62b6824911cd068e0d18d0e9cf319742524e5f8b7a17243214e178caa15d267bc623064d1c3e38787058f7a) (ReplayFast.packedGroup 6 0x1e242a645a18b421e8415ec2bd0ec2139c2da84569f67074c1094fb182f206ea77dc5a51df53c7e00d8f1e9d1b11347464faf9f5a38947ca4fad80323eae09d806c9f531af42184fa788da3d9a7d2cecb0d6d3e8e236847c9f43051c0b887869dd3089c7744f9f82f202027cec17903713e6e3a986c1044e01ba7ccc3bf05553e5e36a87588d5f022c23686ae9f2708a47c94f8d89aa3e327cac4b708613e4e2c7853f09aa3e462a581c90dfb1bf43c94f8f8b1e00746f387a90d7b1af43ac46a78d4e1b5a7c3c2270d51140636386bf0df61cf41f1850b0a020722788c41500323e1c7888f8e8e831d043aa4f8f80621ae439f83e30a160f0a7c6c54b03461ea27c5c75708653e262a58da100dd3e1e00c87a91f0b38940374f8388da1c827c0c1791b293dfe00f806e9efb1b2c3864f7b89e20baa7bcc6cb1ba93dde00980669eeb1b543a74f7383021e1a79dc24f1e753dc606d80ba84cf0ddc1334f6f83ce0a92782c41f1e093db66508183830602027b5c53f0446152c718871e9ed307740df4f678a7e1c727b2ce1f0de13d8e29f87209ec3096403e4f5f8a7e088c1094dcd8a7e084a3d7c04107da1ebc1f54605884e3732179c2f30c093d760458df69eb718941c4865e9eb30e4415443dd905e20c41ee88329eaf10fc2274f559b4636946b147718dca1dc274fce9f00c53d4e0ac8d9a9ea3077c26681be9e9b00ec65087bb1e993d3e1758f4d81e21bba6e1c53d1b8530e60fd8c389e9705f42304f4988de3d1e211871c9943020465080829e8b09cc13a82ea9e87060c0c282ea99430e2c6504f4188863a4276ac4af1da93cfe12780829e7b1ae43608df49e77055c0434097812e116c2224f3986361cac2db4df782b611bc08646ff8a82084a0bfc41f1bed048e0bf81228da311b40ac86d102191ad635a86ff03e93cde29f822f042e36d40384f358caa1312799c7230ec93cc60ab80789e5f012c1754f2b884a3caa796c08b01453cae0af80789e5300dc210815902423c9e03c8dad00d93c96044811a9e47037c3f54de783e2379a790c02d00a53c7e06f80529b5f12b423d46ab84aa36ba27ec7070d550c5e18b831909f93c76119806e9e37058c3d64f19816a17c405b43298c460ca278bc1791cfd3c561aa8e371cfd3c4e17f82ca91fb138447e43df883e13841ef4f118d8201ba787c5f105953c361f1824f09be15ca785c2271b4715046d14f098d921d3a783c2211ced3c162a087209df3173c2304ef7884a3bda367c23303d63be41e140bf87c61b3c6b140b9817e004405c4f03846607ac780ce770f2239a277fc16d010d3bf63c8806e9df73654138835502ee05cc71b81f907720aa23a4c3850e9138660938e189df31e4473b4ef782c601e277ac6bf0d963b823b8c77109293b460138ed09de7373c6e44ef18076069c0bb81731ddf1eec0304eed9dc23bae36686c100e13ba63528ee78d7e01ca772c6a30d4218843314ee3899613da770c2551ac53b7e213826319f51c6e3c0871a9dbb36d41094edb8102010c1754ed9887e1182757c4271d5d104e37384129daf11b40884ed588ce11f26d5c0f31b553b4e364806c911f223c39f4ed1880201040314ecf8e0e084a766c08b02560432765c6cb00f11b4637386d100f13b262bd8ec783ce0aa2762ce1f1d8718b42ca85509d8313bc1f44ebf8c5a16542a64ebd9bfe0faa75dc4d103913ae629f825504251abe29f86af0e9d3ade0dd80db01453ac675882129d6b2aa40304eb3842631642a54eb18e121d3a757c02d1b993ab61df81b29d57390c1ff800f07b13aa60a387869d4f08041544ea588a20f92751c4670e9d3a86023824f010d3a3e236810e9d1b112c2ea4e7d877e169c1544e6f8282007c0394e6b8a9a398e208847e93db051c4f64e618bc6148c26584dc9c77195434f4e2f81d61eea70ac027008210040324dfd9b5211b46fe810c9c0f36a423681111bfb002c38e4df789c20f8a586c4df0c8e15821d4c3a9161937d600c806c870f03b41c34de984e2020a6efc4ef0ae536c623787ac9b3700b403c4d99847639da6cbc0e701de0baa6cac271010933ee016807a99ef011c04349ed812a02da473c06f000201ea10ac255042920b631283891d2d1f3612c8d628f93058c70d87c3800e01e2083c1070e391f0629e82590ac91ef60238e428f7707dc0fe82ea8f6f011c04047af807637a23d6c01f19f51eae20a89ec8f53105441647a7882a1f323cac0251c7510e62fd84388dc3049c37047858bf23652274c5f909d1139e2fc84e688af17ec22b46078bf6366a2fac5f50c0d18162fa860488b317ec22c464f8bee193a326c5f70c990f961e383e487bf0f1c1ef43e3878e0f8a1f0c3c707c11dee1b78d968e930adc67b421f843e1cee20a88e68e571cec39547318f6e1d2236cc7b70db11abe39886ae8e131cc438446fd8e621bf2375c7310dd51b5639886d48e431ef4390400d8f7a00323b1c77b0ec50d663e183588d4f1f0c35347758f861f02393c7c30e4d02463e480908e5f1dd4397476f8f5e1e123a0c7af0e811c763dd871c8d4b1eec352474d8f761e523a5c7bb0edd177e3d685de8b6f1eac2db47498f4e16da3a3c7a90b6d104e3a584128e431d24209471f8e9a104a38ec74708250b4e39082d28e371c7c16946d98e3a0b4a36bc71b05a5024636b80908d4f))) (q (ReplayFast.packedGroup 6 0xfc01e8dab0f7601a2866c17102920452865c4671fd930de0128c36a19308ec863d0771c4a421a6e3c027080a371a7dac59d1f6943163a98dcf218709547af50c1849e33ea0dac02d036942fe20b84ab086142ae20b90aaa17b00b479550bb88ce11fa7aec11f1eb93cb608f8f2ca1733f843d350b1803a42c285bc01d03d6417a85ac4190b0210ca7b7c24f1edd42ce1e38467083a1c72858c1f11f2542be3238570a15b07c41fd801d20c11aae0f5821d005a00743558054a15712cc21850a988363e52853c42500f11aae35b86cb0d72373c35550a588ce3d1a3d4c58f0f511e9601d8de88c6f186431b45dd8bba0b12371c6e30f4912361bc848ca14736d46e650a18bb60b1284fc6150c9d0cae1c2832a9d9705d40bd8eee8f67106c7658df48d5f008c35747758c6e1dd43d9504f84522d922b2c4270ac9384e236904f1c2601c284ec61d0c9d3cf600c802d1e7a01522f7c2ff0bdd426e110822b197542667128070891b1874246864ea12f179c84b4035806600d436c50978606183a84ac3030bce0b2a849d093187604bc6545093824204ec637509183461532847c02100d9423611780729ddb08847764e9f82562c22069c38b00c601940698e9f01e2075c175508b852637ac03850898cb205ec252430b86160baa843c13b00e13ed67da87a8a10b0a3c17a8290a10708dc0a28070a103018c2988060a0ff008478e507d83d608cc149402f805e014283dc047002d406621290189efb41347be828ea0f309541475077896e10d26dcc1371b71417e01883f720bd41d602387b707d6055c2288494a0bf417c3d342c986020b22839c1bf002d41c62a0822720cf158c83382128acf011c3ab85670f3a10442b045658aca01ea837c3150a82381a836c0db03493a2e745847ea0d709c47e3415d8066057403c4fa59f4a014a2b2c6d30f3a159200ac015078a0fb26f3c01d1bcd41a620f83e2a0cf1c243cf506580820fb2831c15701b612a40dd5061883600b4219905f8d7a015282ec3f70f4e1af41e1505b807607f40fb8e3700fd416612c86e99bda01c2206c16f03650446206800b081e044418a86e90e0e085a088c3150262044282bc13d1d0941560238dbaa0a7052c7b9436b829a0edc1b55051812603a405d504f825e0432826c25500f5412e7ec8fd08acf1d5c3a8879d0e96125c249815708a2021c1f8824f09be159a824c4ab208f105c21a5045804e0f62821c6350a7a392a820c1d1098e13a281fc4190b0210d27d9c4211f6540f63e5864e9e1b00dc365873d1e1a01ea38fc53f045a0c5438f87071fa540ee23681250219162609e84af08ce16227f8c13900e53f860d1854a9f671cf436580371fc201e42288ff08f0b3ecc3c243e380620f8a81cc23b00dd40de20582410a9540d611d8e72a06702040dd8043008a0eb2769c0d508c11db623f8ed30ed940c606d81bc888b0264222502f82f21eda816ce1300d908661278218905f1edc24e882ea05704ec6edcddb00e1099e1338216a05316746f7409f85e2027a797c019204501260248f2ea04f060408d50258b3210da811c02d08363ea67d480529c4f389c0365021808e0faa80fc4190b1610ca108cde5042120861988820a03b10847f0501b883610c280cc1631b35405e11e8072a02317ac31e40af87da3a42053c0af014e005a408c811085a203a483c349069a0cf448348d991b23434432832f10d1343646c83330672236a59fc22f04563432373c08b003e1b9c08848e5856a239459f88e106822192471c46107e1236643388d9068a238a59fc8e506760ce443848e5856e0ad447288d906a2219a591cb230c0f40443034b23967e08bc1168b22967f2cfc5985015844a405447588e1065e239280ad01511c60cec46d5015866a0d1c46c5013883601ea808c23b167d1f266d486cb084a1f22807c6c10ea610ca806c0d1002d32f627983f08dcf1b9c3628072967f08cc11e8cbc8c0f08d41188b3e819f033c00b44898912181a1d1c283039e0e8a805c41b08650bce2eb82f2a0131054219500793f20fd450650058c0217fc2b85003805a0152800c04907d93e2e14880591c823e2a7ffcfff20020fe455550019a1e3ffe1fa83fb1545386e3658d629b4f369c70d4ffd9552019a7fdc6bf00dd3fe629e84190e393fde2cb84349d9700b476586be9feb10dc2a583f309a20f62732c6551cc912660ab845109313fce11d85830a993fc60ab84a29fdf1f0c0864fed82823f446edcddb08f93fae23384170e413fa601b83e29fcf0e2c13c40d381a603240314fe58d921e7a725ce4b00e53f8e0bd81750f753f8601b83e09fbf05c42514fdd804e10043d74ecd88da3b327edc07f04d236aa7ecce2508693f5e0788fd5858e02d27e9c53f042d3f4600f814100d93f3e01883e09f9b15ac27bc1e309ed3f2e00b8e4d03ba0baa7c4c37d0c9934ce13a8177010924ae20180411b7514b6296892b07b11786350869f0bc234ca343c02109aa3e22310c6210d0e18f27e4c61d06353f1e02380829f8b0dd41cf4fc38b7616fc24d846105ca198204fc09f01c93f062cb87a69f7f106c2198f9700f5316e2338c5a9f7b00847ddc24100dd3ee620c858508653ede26a86a89f6b3e5c6b14743895610ba3a0c6550aed1ab628f86ad0e851c9e3a087a68e031c9c38047a1896a161c21745b58e3a) (q (ReplayFast.packedGroup 6 0x30c1bd8dbea303106c80d918100f147460908c7ca39f051c05a4fa5996e04bc61f419788060faa0c8c191032e3e927b7d00b0af63dba8c0c4a923013dbe8018f6f19f52a3e0978c6a94f729ec54751cd8d6e0f0a8e5c15f1ba9451e26f9146a39315ec2d48ee91aa53c362108f0c84d709ac8e4478782961e1a29cc6010bfa14e28e4c26f05d5471e6b1855b1fd129d609d813314e947160f881c8a38701bc36087530d7e1b2c20d87911b36064c80d51c18e7a1afa8dfc60b1e85063e20d87530ea21d5436086cb0d7637d46cd818f1e4146f63608fbaa3770efc2d48ea6854b0a9475351b982da046a8dbc149036546d60a2812d18c946ce3148364a28718bc8a151b1845e0b2a8d7c46f1d6146b68bc90e4a35729cc7d08a80a35313bc76090010ae2149423085cb0cc1469e3169142a34b35ec55f892b1a4d468e718918c92ab376424045e98bd218f24a9c95512a60baa8d0c58f2015467e29e857f0a9130ce684813f18653e960168fa4a33b17fc2bb4c2d827e0514616519b882211ea8ccc0ed00d5450e2bf9142854b0a941d9824a8f2339dc3c88f20a32f093c15051958ea6387c8c651938bfa17fc3505191883644028c7c22f1ced36ee2d484ef1b7640048c181f8a31b14f42c0854ca31714f42c0854aa313093c151518784c63b7676e806e9b7716a46dd50a3a14601ba496c46d12593ba60a28ee8a30b13bc3a04bcda14a2f326ddc4ef1b7614e4800804b0c160bac8c1c26f0cae15da8c0c157036d410609d81698c5a05a22fbc5f70bf21582165c5810832440206cc0d901d3117c2df843f01d241040a682caa2ff049c7a48ee6a17712bc85d4211862a08428bec221220145ee88e9008a2f3093c8975177876e05240db40fd812603f28bac14122e718b4725517182ae05b462a8db11a2545be60f8d551b6231a2896c41d21f140b689686c69bef048481681211bed458e3148e009bdb37b481c50098832458a7c2cf85201145b619a8290a2d7149c2d55169808e0fb47f3cfc703c63f9a8b3c62906cd45960bc8086a2c714f42b151619d22129a8afc1a3085d457611c86350aa1456e12b85411d6145663a990bea2af30e46d580688a3f138428f5155896a10da8a9c635026211fa3a1c4170e8545462c18d46a29f037c60c514d8a7a107c38e514b8a7a107c3905149895610bc7f58752a28f093c2bb51458a7e42ca180c31521b903f604a8188817b183405e80b7060203f2890c53f0446153282bd12120ad450e29e854c9cd708e431a813d1cd5450632d86269d433a840d04f1f9e3e2bda7b8c0891ee144fe254842ea27b191c2bc513b88da3fe289ccdcf1b99339625b8ce4a26f162c6be4e75886639d414740e9804a03a404980b6a26b052c08c513381920baa06cc0e901260362898c707225f14fc1148212a25b1e748874cef8b1e1604677512b8b1e3372894c58b0b3a3642893c59d1aed449662c8f5e9ef712cc724479588061e547bd83eca2470e1413c510f8a82443a890c2911d43055c7504285846a38c429f82851b81447e11c872c864f0604193811a9b83088c6e042858e0e1bec0e48285042544662369118a23b093c7e3511b8a7e072437e854e8b6b14f42c185b4a233049423e511784ea0614043511588da41dc7fc8750a22741dc6fe8750a2231d5c83b449582b611bc24a441388de104c7ae4fe78f6e3f9c7e3510f84ae158a61ec39905252fbe3a6870c8dc31b845f78133028230f25f7c6e117de2fe20c1c04303054436236812f08fd442e0c09109810e004c08d51078bfe180c0bc84a69927011c3db8173194130063008603008e0fc25fecc01028a05045fe4c01992604fc600510584da05dc03f4a8588da119c542510381da1bba880cf8508651ebe02f8fc704da09a43db803b004a42743778e4d01e23d3487180cf8c020fc202fcfc704da1edc3d2803b040207f4067805f07da0fac2e380d51251033e0fe82011f8e09b413487b70f4a00ec72687af21c60fc430083c5019d3b5609d8ed4a1ff10642c2842ea1fb107c7e750fb882e43e6237871c9e8f119c2a08f46a1ef11b42338c669edb00ec7b650f588de056c08750f385760adc08c50f1810205f465050ef83020202876c03b186d411e2599046a1d71b04874c7532091439e7ec806ca1cb05e40424edb812a046a71bce371db5438e30180d505d50a9e15282a7060a082a870c70b0545042e093810a993b108c64e40cf80761eec02f80cea13b03a4377508983ce3e1a837ce2520ed410e098906e9dd3090c82143a385ea0e8a709c0211dd11b4609286d091cf106c4734d0d825e384a483c9071a193c6e2378f1a8dcf049c373468784821a1a3d0c4190f411f062c187c0855f090c1575051897e42227f8c0191fe13f5e0128fd69e230fe4788409185660242820c02520a13fa62108fe886f30de484e45078a0e41027e4c3791f9135760b88e928c1b180c6ae45e38bc6183286fc2b121bb150410b50db87660aaa86cc5830ac5435e2338494a1ab010461b4ed7844e3ac24f6c44713d9383e0978e0e881b009461b80ed028e38bc1d4840c93db009407689ec9c1f0acc1588ed68a4b383c2b844cb899614943cd50d3896a10d26dbc4b708f90d5e0108db6855f0ac415781450c6a0d5a868c41507ee0f8a867c149063a05bc0894e2fa19e018c7178064a19f) (ReplayFast.packedGroup 6 0x38c64c417f825a0282071c7af18ae12cc01080c081b300e404980610216108c3d78c9718aa056c01c809300c200843d78c9718aa04842a082271a2237f477340c188de056c09084231bee01b400586bf0d821d2c87d8753092e155c8234093814600943d7803b220a440c62787bb03fa3bc406c40618072028c0308b610072028c0308cab0072028c085803b1b8e01846b7809307ea3ee43a987510d821cf40bf800100da048409d8c7a812700e4051810b00c2319c09080610072028c010810b18ce107c1e382270a8224b46a5406181262c6c085809301822d4425983f51612150403040c18076371c5b140a383063db416b8f4c8143008480b40938126028464f83f50181028608580930076371c24280390f5e1e9426180a1041e028a050c0390f5e00ec3d2909d01421214261818901460b8c27d40a180fe09a41368f4e812700ec6e38cad090a00ec6e383c7007200943d787a51a8612cc0d583f321561d4c07181f7098602841728093002e06fc2e785c908be198c4188839091e3c12050c7a5041e12143dd826d0141038e01d80e28357009403280630986083c7ed83dc821700ec01c805f80be038e377909d01e23282060c585078e32a48f387428147138405184b31065028e1e382271a7e008409d8f471dcd028665684c3083e0f1c6a184b323ca207441987530abe3fac6b34061878e43fc896875080bf07f401d90f0807300e402f8fdd1825017e3b7805f007202840308fdd1685018601d8083004600ec02f910504d236ac0138e2f1dde01841f98173053206cc0dd811d0952233487f40a1804600ec78b87770a82089c05080730d8e1c1c109824f1f8e45c403f40a1827e049c67e8b791fba315201ccbf900be009c3b7803915ee00ec8828e2f07e63c5c60c80a120b601848f0821b18521614270841f078e14f426a854b0f121cf43a6914d07be15842478c248143161427083db007644140c687a5009a09f41348dab09f63bbc03080c102e60a5414c829b112223ec48b884f047a0dcc17b839b0dbe038a01cc03b00be009c3b7803916a2028482d806123c2086c5b285850a7a3e32050c5850076441471783f309c2107c12782691b56150477780610ac605cc14c879d03761d5c89f40398076017c88284e107b62fe43d2803900fe09a46d584fb00c20a5411388148073008c01d805f220a38bc1f98b5709c2107c78b87a502ae05cc3dd8eef01b636ac5b981ab039a09a42bd82a1043623e45fd8c1718e2022c09387ad11be01cc20886c70d7e1b0c360879d1b521cf436d87530ac217dc08583df02fe028c050842f06fa0ac401c8489057e3cca60bc21b1b6231d25fdc4e1083e0f1c29e84d50a96475c3c481270e7a1d348a683df0ac2123c63848f98436008c1e391db09aa475c0938c628edf2fe447c876f17f2008402f8f1700762d5c7ee8c171a5e089c62e85411b62049c0ab807300fe1b1c1278ece91f3107c1e3803b00be441478b8bf90f4a009c5ab8c1f00fe093c1348dab00c20a640d9811d11f230bc5fd8afb08de150476b48f991f2089c5b148f98046107c1e38c6923aa23e2634d1d5161d307e01d910502e63bbc0798ca096af00ec8ef4b1780463e4a41dc3c5037e3be41f847779fba2d023b7cfdd1691017e02f876f16c91bae3758776902312ec21a476f844e20ec5fc876f14b23f743d2826909f62d8c5a185851021237e3d681270822237a41dcb510edf296412780210edd2046270883b052e20523c6c24f0edf44c4037451f8a82419a209c5110a36072202fc2290a7a2fe401d91af03ce07f40fb805f1eda20442be84d50826152c3c4878d1b5237946cf876f151601fc0918b570a3e2c145a38af31eba2c5a28fc3f50a3d2d5e01081c88827204426a857d0f4a2fe48d7805f03fa3db410f81f703ce14f401d8eb300fe048c5ab8b0716322bd45a0841316a92d5e0108f9090232fe48d788110076020c2c082950536205a408cbf9235e07f47b6805f03ee14f401d8b571a2a307c6aa8021078e45fc634812300fe093c40851af807646bc0418eb3849e13542be853d1d6546be013803b00ca0fcc041824f10222d8c2c0841900424402408cb5700422042479c4d52315237e0398fe50ac5227e26a889e913b237c44e81c511e53f6e066846497f300ec6e34b79876600ec882816d1fb646da5b9c03b220a36ac13491ae88270f1c20949b5845207224d9c9b513660baa47ec225166923ee2c288fc91f32dcc5fc8b78913f23e444f850d11f5314e0938c52a3a304ec8e851b782da46da8f3cf470ea1238e2e985c711c546be01d807f03560aa25fcc541235d1ce639c812d028a2fe27a7d09d1e9d47967bd8430a3c7048409d8c648217022c08551e1807601fc0d582a0a3bf05b404051dd823604540a48e969eb315ec7ac51db9abe355c635854122fd476624e8460a3af090429e857d1c65475603991319b6a1bfa408cd5b183e328c0998b9921191c06408881683eb1c040fa4d0b8276306a65bc34710e12ed67ec806e973b08bc8ea4b99a2621b1a541cb99173a04e45da4a7b94f604ec0908a8281f70b6407d47c382b21f0c81d4c95992a04e40a28cb6992b325409d8d0a86b70d6c08d4fcb838a20220f0cfcb03c20baa8eac22b1a0936fe17d802d1b7d2e6609d81451731474e0a683b3037936fe0f4807b00f2)))) (q (q (ReplayFast.packedGroup 6 0x6440a91e300da1b1c718804707fe0fb427684f12042116c22e80291c9a300436f8d4910630ed440ece590cb11b7e67e82431a92011c1ff83ed09e2408422e8e4d18021c2c32c86290a9e13441ec8df30ca61b7c2524815808e43ba2aec55d0fb3015c3d7c029008e0ffc81083ed0c1a13c427690728f4b05443fe46598d461a7c305865905d5048e121914280af0df401c805715460df402b812316861e8620c85811a3a1e368378fac88bf0e3c8234057824600e402b845f14b91c7e002913a88bf00e453980470b0200e471c86c70d821e743a9871f08bd1dde2c09047156d015e091805715ee006426d84b718451dbe81f87530d82463a26dd03f071f46f43a940578246015c3bb4185896e2d7a02bc76f007203dc0c285810832037c5b183fb08661d5435d81f100ad061602380df180216041ff902107da117422d84f109da06141c7811f0f6e06045844185897625e45b485a9030a1c2c26d477782461dbc3b8838f026e2d7a1c7d03f0eb21bdc06f838e8ee312cc5b0476f808e160420c8e390d8e1b043ce875308661c7e1f983ed09be45ea377c6ef1a81048e5a881230abb14f4188cd430afa1a1a0cec46101aa1eda091c039155630640918b50830b1c2c2d48185093e07e4188412386fa343c71c86c50de604cc06f8123084606741c784091c721b146ec81331a8215740b48d3e8abb00e407b80df1a9216a44238155029e0ed40c084db909a0654425419d8246108c2ae803901ee0ffc810813301be35043db849f0302053c4244123808e0ffc1f684df1c721b1437986c70f3a1b2409980df0a7a136c2b08563049e33dc0ab819f033a19e438f80df024616a46a444db808e04cc71c86c901be14f42bd857f0e3e048a188c2eb0c1614ec34d831109b63964167471f81be00e407b8d3f21de318c0a7846d0fb21d3a091cd411c721b1437986bf1b5204cc7ae81228ddf12bc69f41238aa6048c1c7c6ad033d048e1ff804707da13c460084a9141a3524631812305b643c2091c04718021c2c091860b1dca1a84136838f19ed07060e281c123151b7e8df86a08d5b055c3db412382460bac136808686fb00e41078a8d041e0df404e86df0d5a083c64f46df841e2c6a356c2270d4f00641fb8031083e0f1c711806f22021afc36186c10e7a1aec3a990d121fa014c2188555018a0bec38e80e50876121c36e875d08ad0b2e00c82ca84c344ec3a8420f841e0c0420f803907be2aec01c822f0b020984360875306e5198e3a986c1211d17b685a84e58ea61b047de4261804201ba107c41f041e098400c83f71f5e46c46b44261841e0df404e897716ca25ec1fb90b50ea21cf487e8753083e0f1c7b1843b21a213943aa86bb1b9e1604018801d045244bc86e905f00a61a9413081ef01ba0424353420f8a8200c41be841f078e083c5a882270bda353c7d6813b0d8e1afc70987070e3a022486e846d062644d463545ed80321504018841f078e3eec36386bf0e0e1c742f6813b08da00c41e390dd1c260c4c044913518c517b686e86a506260224084913518c9083e67e8b511a8a08ac7f886c70e0e1afc09c85410062107c1e3871d041e34fc6318f4705ca06046a0455f9fd61d4c3a1455b8452160425b8635232a10ba2abc181010d123e0c084a288bf42d455d437d86fa123c22f44fb8f42068c8d3448f891e13ec1138b1a89f713ec58d448f87ee123c11385570d761d541fb90b516c9123e27d83f70aae1ae46e786bb0eaa1adc39e90d1091e1e9a2abc0311e3d13ee1fb801d083e01bc88086c70d7e1c1c39e90d1091f156c37f445f88be327a244c08b1c25117e1be8b51078e34fc6a28fad0a7a090436386bf229a1c1c852846d1a82318c0c082e486fb0df418043df807229721bec03906fa29721eece3122210df601c8abb083e16041208a8d14ea42641b9d07715690c0601c8aaa85cb44bc7e9824f06264422164c4bb0b0e10d2150c22506010a660c08114852b060476d4269812a44d211ec46d024a05a2107d0dd0212384a0fec6351a110736270857d07f207c426a86ad20d106ae42282c910c9028e31a8482812717b416740398072024c3d28a42812700e44be802114b2089c3c6405f87ea06ea01cc03b01c6017c01c87a51fba349203fc3f320e9017e01c81cd00fe028c01c87a51ae6017c0d5803b00fe1e941ed80a3043e024c6e38039004232c463b8d79096604841fa8e2680bf00ec02f807e839b1e945b341bb8452073203fc07f0f4a00e45b341ab807206aa03fc0390f4a06ec615801f00762d5c3d28f17007207f46408227024e01cc36386bf0e0e36a4107807f049e44bc6c7420f9e2e1e940ab8ecd1b0907f601c803b16ae089c0fe8db102ae02020fec7a518ed07de23787711c3106ee01c87a5037630ac010803b0f4a07f465c90ef14b20204620824f02ae049c0fb41fd80761e9471c86c70e0e35cc8778a590102093c0ab8c77044e084c2088e6683ef089c03987ad0d8e104476741bb804200ec6e380390f4a06ec6188c2118060fd47cd90aa837700e40dd87a51961073629f84d50b1e3f8421741bb8076371c3d281ab1c721b043a990ab07ea35e20d5c7a51a8d00e601c810b8076038e0138e4c81b311b4088871e80c3410c3a840398072024c03080a30f5e347c01c809300c21ebc5a18039012601843d7810b01b2) (q (ReplayFast.packedGroup 6 0x3d5a065c8d9120e032c43a833110ed032e1a1833710f5032606480cb010129d659c8af102562c0a539ca731ada12ac6a44a73895a12c469f42e99aea350425a8d6481f70ba407d4a59a2721b32529c5931a11293e041838b01012816097806c831f00641fb818f0436470a501c3f7082a3eba4e3c44301a2026a4d7c02d214d1e4638482168e4f1c9c86845db85be0b7416a82e10bb6254a083c53f000a041c7e94301947209040108a03140a15ec2c98581133e01bc36386c10e0e1d4c1808a5514a644bc1278a49217e385c527436182ae3a4a180ca3f14720904010806f0d8e1c1c07a912f049e29644a583610766092c180436194720084120806f0d8e1c1c360875308361afc365912f049e03d452c894b0f2200b403c81570d861aec80181e701b64604151824b092a05341b08a45203612a434f8655135e42fc51849af938e26bc78d8a4694b308041524a05947209040109191133d280e51c89d18b1e00841208687081644024e7c04707d9272e01282b5057603b48e749b389be443a4add01f1de61d4a4abc41b19f524b60128dd091f30adc15d88f8922f07ac6f8490985720aec83d4495856e0aec24a48fb8a023e1247cc171023523ce1fd8dd2912307b44a947a1856e0aec0b684958292044a105c703051d064625590ca81eb0b7c16e82d505c2082c13e8191112227440858957092a39340148205136603d40f587a0892b22440c8810b12ae27444bc8047140a0fdc24a48df848e205a448c20b12f241fc360875311be22447e0894a912322440c88fc713f1237e08581909123082c4bc907f109b1b1c38391788333106c0cc88e700fa1b1c3608e410ea60a440ca843483331b3436986cb0d8239043a880710522066421a405d84ae213202dc05d00b6005a427c2df05ba0b541708a0307ee042c4a9484d84aa2692425c02d2099212601d8e4c908f0d14454483188361fb612a904d0fb3369489747b3a09a267a3d0c0df0fd91dde2cb905e8ee307ac4ad471f84aa3ed2368c347066a242232cc411090113f627e8fd28417082c0c8c9cf0322267a31bc01907f6163c880419192f2089c4bc8191024201c431b841b02b21afc365865900f118de0c8815912f204843d9894a832325e431b8191006e271420d82b7057643cc08e80710d7e1b2c33180788323089c4bc418f883600641fb818f060210c40c88df48c6f271431b897921e604744a582b705761ecc331c157023518de4bc86370d7e198c879811d211d198e7de89ca8c6f1b2c20d82b70576196403c81570c6e038e02080e28cb300ac0714637823626fa005c41b02b2366c36587510d9a1d9c01684b7024a11b4368907708fe002c2a187208c3f3de435f45898276198a180c01908361afc36186c10d961aec3a98f6e8417273c4eb8039129600e417082d505720aec1808047002e00a407a85890416390c51f80571471176e1fd8a32841728cc16f82d509fe082c0f887ec8b13037c4d643018b120c041fb89f88b1300e44a589f912f2125620a8faf1455056e24f8576818311bc0ad84b3082e00640608df70242002c047808d1bea1afc36286c11b521d2c87c86f30ea643d424a84970c3e0684855904706de19dc32683f70f961d8422c445f845a03621b9c029002d0c0601c894a833b007c71341858bb618da091c04720420fb430684f120e5015e1be8057024606140ce8b430b02106429e80390f422a9409d8e4f20ee2a6c3a9875120a61b0453f871f00d908666d0918a833b0614091837d1686160401c819d154e1394823419d8b0210643c6801908be34a20c2c37307be0dcc0ce83010246015c0c2903f0ea21d5435d855b04322d8c5af846d1066374a10cc2191611156e1fd8b628433061481f87531b9e14f40c08edb19ee0c4c10c43738602048c01c83730b0210643c680192362136e1fd8d66833b0c0402b8123033a136c5af86591611136e01c85530052011c04a8017002a0f141f983f109b6052c05e844b1e961eda26dc771207e1d4c70f87670832136c5b5855b1675136e59b8589047e23cc5b6419d8072136c3bb87530d82067453d86ac833b154c01c87770ea61b040148047012a005c1e283f1033a1ab6117807089b700647bd84da833b04740148039017a112c0ce43018246015c1ff83010fb2205441846598b02106429e86ad0cb120c6023818507da137c2c084190a7a40fc3ab879d2012093c67b815716122d7c32cc12522250c0602383ff07da13c427690210052393460080390602205422e845b0cb20dce27283728cb313942c084190f1a40fc16484a91ada424c2d4870b106237d432c8cff0d8e18a412191a286030c0402383ff07da137c81080290b0200e47bd903f0ea61d5c360879d1bea402408e824f017a33dc2258ed2906700247fc46df8e161a821b9c58108320dca180c4e500721dda091c12306fa343a091c12306011576268844707b10c4604a83212269048e0918b50814704f4051412380ae14f42ae8123062115fe7a180808247011c1ff90210afe211c00c881523c601b43628dd90d8e38c402383ff07da13b4278902108b611740148e4d024620cc2d485210dbe0f6422388490482469c69f48499aa63e8c6364833980220c441a86df9a9212e469f41238a7a33f409191c90dbd15fe02383ff204214f42bf8833108f127404048338af6) (ReplayFast.packedGroup 6 0x185e29f8686898f042c16a82df04fa10ec10684c7048e200a1a6c3c708420d32263c1eb05be0b7416a82e1112110ee2bd85a5109228e421d861713aa25cc4a484c71335185e4bc89d70efa185c00c8e770d821d4c7e08c171331185e49e8947006e185a3bece430056185c3be841b133d1df673b86bf0d961eca30bc8311279131e00c8c16887728e42a987bd141a13fc156888712d225bc499893b078e105401883f70e4e1e9c29f87530ea242e470f8dcf1ec61cf43c284c72242185c1f0877d0bb210ec1ac4887910e252c73b86c10ea63f044fc488793a6221c4a1488b80324402443c3f700323e12442c3c70a9a1e24859871d13b611b447c89b890bf068c7fb4849925616940138859147221247de86c70e0e267c86189d690b328e44b4896f0216258428ec2550fb23b8228cc02d083601bc64b88cb1e01145e28b8861110e146c44545178a32216428b885e8a33147428c8884921732344858c8a93df312c0938c088dc308a45bb411f8dc227bc5858af9023e2c72539c5c5089d294e316887093df27bc5f98aec93df04dc0928aea924f04ac5804925846a380a491c6970b5d243e8e88fa49113106c6a9485d846608d45b7485b844e413a28acd0b17fd143657b8e9f16bd140e286885b0a062172286c50d0a2a2222485c4af0956321a3e3c7c706f11da671b8ca88e7332ec0a2813116011a663b48d0085d329cc174412982521a6439c814118a51a660948a748bfb14f461845139a0a294c67e450b8bfa17fc34c41298a1604a4575813115f104a60948e0c8a1704fc39c45098a12144c493850b1249236e121863510e107665d98cf31cc62a720eac1d903a9236630e8e1d04ae3e22465c6c30d761afc3658019184923262a190ba862f18b462d408f811e0c5a2aac55507c515967d6813b1d350c2e20d90c51fed032601d835500c6019452780c906150d3e1a78a7f0aca231e2028a9c869f0d3c20c84150836341c67987bd176523161ff89ce869f12dc64886c10ea61b146ec86c71c621afc25a8d09095634041a78e0113d6279c2bd842d0b02165c6838cbb1a523e0467980bf1765159625b812f00e229fc7e8823b081f324454e8c0f233232ea1a7c34f1f4e34121a7cd050c5618cc25584b5095204bc002840f078e0f2c00483c900da1b1c35f879d1b5223146fe8e071c1e10cc0ab856509fe0d3c68389e90e621d1c3e5878106f227bc2b0825d09d115966848d011cba340c68389e907f61cc454e87cb1cfe0de45d982630ac92316682846d0b1e16042a1871d078e340c683834f89563404679892b025e2a746fa83ff0d7e41543658bb308da2314016807902ae32447498d09096a0d3c88648c59b521b2c20d8c0283ab075400b488f843201c243fc01d00a121e661a8fd28b7716ec6fd48758ece387c46c4791803a47123bdc53f0f22153a38ccd05062a30fa285c50b1191143e0af815918fd1426284850f118e140c465450f8a2a143449145098a32142428788c48bbb0bb43bd832f0e3217721f3c60d002e0f9c06b84648f231e443c946fd936a1bf46e046eb8032223c7f44613849e37420cec14103390e9676686eb21ad0d4e0188c7a869b00dc3574345868a0e941a9834d121d0e961a288eb06a2236a1a2c34906960d1447043a18a463b8a17fc2b505fe0baa168c3a505a20e821a7c34f1a0a18b467f434f8c5e184a19fc33f066e0d3c1a6887e867f0cfc43a835312150cfe19f833d10f11c562eb871505e5382670482f2997f165c2c08cbe9cc72cdc7318e6b844e39da731c3f70d7e1b043a98bf90f4e391e683857b1e1938f62cb8d049b9700740f58dca9c77009c200804100cd304609d8133182119a63238668830b0cec0c2420f831a083a71cc597225133be2cb8cee9c6f06347bd4c939802324a3e0c4270f81389e10e8dc89c47042c7ee40d181a23d024e6c0f513990c5e15883169c43012471e45678846159a70cc16d0f6d37de2c59058817f00dc32a85750ae2093c26f80be9bbb1094365871d00123caa6e9c3551a6638da6e8c58120111e5602087949b7714f421190d89b430f1c8a64d9f9bb61b1c36084471c621d4c7fa4d85847642647fb4d758076391c78a49b39366273a6a9c4330d7a3c82694c3ff1b7532e61fd91a099431d4c239903e992f00648e1477783d61dda63dc41507ee3ea2636c5cf09b931a671087cc84ef149413b4c5d8a7a3fca62ac2591ca9313e2e785bd089d31062138f60986308bc8c34931a0023b62497c04108023c4c72d41fd8c5a07f248ecc5b0ed638c48904813902e206c2a38812836703b40a681b2923305046ee8e6e8d030514050467d8d022464340867c8cd319a448c8681186119a633786770cd2247233ec67d12611a063408673125d30c63378667123524be33d892e985f00b402a8c259b7e3c82610c2711cf9307e2bc85730caa16ba60bc23b04aa428a601c15902423fba5fdc6cb0c09132e02083ed099601925fcc6cd0e7e1d4c8e3900a96f31e443a74b73a1de06041938045224602125b6c53d0b06447a5b5c59321a52cee0c084a4960712fc71d4aa5896e165c83b87530ece387c7354a9b8476421c36386c51c62376475f8411208129fe0978df494f7162c20c8434899b077c26684f8920f01c436386c51c62376446cce630a9d21ee10e915a81d303a423248778bca))) (q (ReplayFast.packedGroup 6 0xb2c4c842d5807213ec4a782cb12fd073615c805d039a0a5c7e382d5143a0d444fa42d5820e0ae402e81cd052e3f1c2e3803903520b5423c82df07f60fd44a342df8b82174426e839f08ea138448f42d585be0b7416a82e107a911e602e82b90072073414b8fc7080d11d64b782cb128d0e7e27c82cb09aa26121b7c0571399073602e82b9007206a408382df05ba0b54170836f01ea0e7c0e683d5909e254c1658984839b041c15c836f01ea0e7c02e803903520f5449d81cd12dd0f5608385c700ba0ae401c81a907aa11d44a383fb059511d61fa88f087ab017415c8039080d0e7e1708047205e238a1b7c05d0572041c2e385c105aa28741a889f512123f1c4e7829b07aa183c44f435180ba0ae401c8949039a06a21a3c2b7056a4234700824b023a459a1a0cf0b1b4a3b7a179c2631f7d0ae60d48979133e008403786c70e0e368a13dc4731b4108168bc8fc6838300b40f581848353041c51f418584b2109c7be405d830a041c2bd82df05aa16b42d5916b0a5614bc29882050b82174c02e809d089e411202eca39035214f433284ff05be0b7415c82b50576042c13d906500b6091c42c88070fde202440c805d05e21c5472789d8835306a4010898c8353277c51c810b134a305c4c64185820e06144eb81a9141a0bcc0e0810b147226944c68339803e305a0e0c10b05be0b7413d81c10f121e4c6f286c9067101f620c853d0f121d342fb87930ada1b2c12c87c10c0a01f4148908506ea20cc24880350c3640f219ccf7f1b4625820e0c1c11efe0be636387071c4d070651c82b512c209640e0824711ad0bce4eb818503d6252a146c03717f506a650689d7030a041c2bd85ad0b5626b451c80f505be0b7416a82e103520a3408e814d028e27c43c7896d13760d3c0388e2514f50a360d480f505a20a343b842d1856a0aec496428d947203d417982d10c520a348c642f383d62512168c2b7056a0edc1b3428d8f261b2483f8978835306a451c8a4d131a091629f8e4e835328e419682b5035225fc122811d111e09347e542458b9a17041968643048906a651c853d0b9a170419686430c6a447c3c48e4f0352091612688e4835328e407a814712ca44ec12687e0830b041c2bd82df05ba0adc15a84c70cca06144ef89d5083203d451c853d035232ec1db89d9048a0d9c314918d0f12379413c8da3110a265c7e389d2848b32ec51c853d01ea063449a82ad023a05240a68969137226a42368e6f1c66007c37386bf1c9644ec2ec861907960f243ed83590e6a0b420d4c107030a28e42d584ff098e17342e0832d13b2190c31a81a8830b131c083857b141a16ac27f8185048a0cb4126828c83530d1c19c81a911790a3615b82b5112e2254197833b11320ce40d4424581ea0a3417983b7029a091451c82b7056a095c4c689b7048e007c8d98e5285e7095c4f8428d85be0b7413c82471125091629f8a38830b13fc51c82450a7e0612122c2b7056a123442b86950352091419d834110a5091615b82b511520d4442a418589fe199415b82b505f2061445888a910aa1a2434a86910d2e22e445a88b7116618542eb82f308f21dd20c2c2f909fe28e407a81070af60dbc1cf8245030a0ddc387828c848b19942bd86290d221a14345854d0fb622fc45d87891f920bcc87d87c6830b0be408380f506de0e7c27f8665056e0ad423a818505e61ec42da889906ce09122dac665020e15ec1db868913e216d412288a48b6b236471387030519061633281070af622ec3ee818511a20edc34487bf0c3227c44698e1d11b20c6c84f828d1e921c3223ac2b7056a1a543c2439f89fe199415b82b50e521cac3da87c505e6061434a868b0f09061645d86910cca22ec43088d10d2e061423c88c086df0ad445583b706de27c217cc4ff01ea063415b82b5072211d445482f90f090dbe16f82dd056a095c13c88a685f30dbc332868b115a0be41cf87370f6a17d223ac39109fe03d40c68a390cca15ec176866106de0e7c39b87330e2e1ed43928e1d05e611d431486850d1615343ee88d30f123f2487d837888eb28e408382df05ba0b5417082b7056a0d9c4f884190f1e11d430c90a1048a0c6c095885088eb1f7c43188d10b6a1a4c23a88c28cc30e4415b82b501ea063427f86610f0b0d9c4f3466185da1994342868b117222d47048fc4891b0adc15a848d0666211a246c2b7056a214c197885486731a5434588bc83530cb433282dd05aa0adc15a86890d221a5c1e088d5116e22bc46888c306720bcc43187b103523874246888c868f0adc15a8c8f056e0ad419a83471151131e08385ac887700ac7264107898e267c083857b087625e43308255147214fc60b800104261df66d290128cc3198450e4107898e10ec2bd81070efa27544cb89dd12d2250c20d83fb11151df60838a39098e10ec2bd877d12e624ec85889848efb28e43c283010a7e1a1c2ed41079472131c21d857b020e1df44bc47858c2e28723beca390a7e10ec2d38a390af61a1c0108a551ca618b4524410793aa265c4ee896901ea106c07189d307ea1ea47c287530ea2007c6e786cb135237544e581071371198612a8e5489f30b7c16e82d505c213544a944c78216131c51c843b0efa13e44a190b113b913e607a843b0ba2173416f82dd0b4e09c47c08fc70cc213e42bc477d947210ec2bd8a1d12e6) (q (ReplayFast.packedGroup 6 0x93c84d902883b3024420a8cf30832341c20d8bb3082e34042048cff1f0209c46488cf71f5a04ec25b815703021afc36286c918a205446d486f31c7e0434733819f088e022460780db1ca1024667f80191f5e324418084a9096a342417d8cbb0122314453f86bf053a36a460781531d9a055c18140919f5e32440488d01060212d468481d91aba3864683834117650bee13e8e3d213644020ecc04d05f60762181c3bf03710a7636186bb0d7e1b2c0488d011f5e324400c89e913ca027414e8bb302f21edc17dcfaf192202446808179060212a417d84a2860302446808faf192200640ce8431181e1d4c7d086c1140a314217dccf3003211440688fcf0e7e1b040368a05023a045462840919f5e324400c89e913ca12ac85f819d0ea61d443aa86c10d961cf435d8a05053a31445d98e1919e60f1c0188c7b1f9e0f0c17d845308aa039436e809100190b8636084a903690b76682841505ba32ec59b82df825e0d3c6c242dd9a0a01340c6827d069a103a16ac3f51a0634141f9804d031a27ac4f38b3705aa09f41008dc7081e0ea47e886c70e0e092c8cb912e85ab2cdc6828037083632ec16685971a023e846078fd120961afc25a86cb1a1218147498d06859b341465d85971dc21b2c3a8904919fd062652781888583012c27a83ec856f40b478e420b8416389a116c53f045a1cb215ac58f21590ab60108efd1bcd0a9625a9024853b106c617429b84423722069c0d30101086e236853d207e1d4c3608721000a2812102cba31a522e7a0eac38b2265073601381d51cb506a60cd83750cf203943278e1d0db9062e2f383030599035e06b900c815f10fc057415b87f63ee20acc4190b0e434a083c22521b9040e081803f007a455a081c06300ca07ec6d540e38a7a109c3a7407793ae01dc035ca0d007225e402e80f50602038c1f99007146608040358103049e041c86d821b14720d5c897410792f200e418083f3147203d402e810704960aac0d887008207080402e82a480ef28e44bc824112f201dc506802101ea28e40e6815900de1b1c3838103040a056a0c3c53f09be10642c08562820728e407a89790d8e1c1c8d686c70e0e1afc20a83c7147214fc7e990fb0e3a254408481030062384a0adc9d701ea063451c805d055a0ad449b8fbb0a7e1b1c35f8707225e3f4c1278377062a0c6487289e113fe0ecc87d82a90fa20f2c1e487cf03ce0bb41cd86a90e6e135c398415981ea28e44a0806f0d8e1afc383873d0a7e44bc12790e51f8e27244df8417078e0fdc38e8fcf090e38a208cc2b70576409a03bc9d7053601dc4bc815b023225244cd8a3911f2286c00c8a150b9a170415b82b5057606a403786bf0d9626bc0ab8113092a051c67e8643135618d4160411991f225e415b82bb0042061c14e81190cc6062a08cc2b70576046451c88f90b9a170415a81470292041c3218159057234044d882c18582092c47042b988ce12ac3b6429d947201b43628dd911f20adc15a894f12a2119c25583170eda257c3148635077e25140a48366830f28e415b82bb023a044c0ab8187127a253c20d8fbd02821afc49f86cb005210ec03c41879472267c0c38a30831728e44d18a47030f3ef46d689ae82b70a6c03b8979141a056c4e2812f1455056e4eb897906020a6c2ed818702b628aa0c3ca2b12f200840368187129625e418083f713f225e418082b7056a0ecc31483670d821d4c35f818b085210b423984770d7e28e402e85c10ba614fc38e8e2d0fcd062e3658a39207e267c20d8cfb049e39b451f418792f2008403686c51bb21b1c7188301138a25e4886842d12f2380451c415b92f200844bc8301138a11b42e685c11472190c02e81590eda10b441f41598c6a279a03bc97901ea25244cd8a1d030e056c4e680f51382056408e802d0032017450a8fad08da3ca435f86c513ea1b2c3e48dd900ee3d4c50d8a39049e109c8208a23230a289a0adc0f51336252401689cd00ba0b74170829d02ae062c50a8fad0d7e1b2c03b8dd500f2093c4fa842707fe288c76084ef02b50a7615b82bb0235061e07a899b139a0b7417090f31382061c09081590fe50a6e4bc8a0d14720a5e2c78616839b0adc15d91b8835309044b9405d947208a402e4107848208fc4b6405d9472017415c8039035215ec0e685a9068e041c14b8947053625ba14bc05d039a16a42e085cd020e0cb431f82b9056e0ad47e3829d052e405214dc01d0a7a394c3178a44820f0d1c0d482d508320a6c1f982b90af6041c4f08fc7139e093c26f851e820f0d1c02e81a90572073416a841901ea0b742e681070b52197c29e83b30f420b7c14b8fc721ca28244b789bf13fe19242378fbd0fae3c221a3c05d05720a6c16a803907ee252a16ac05d057206a41b7805d057200e40e68949003a16a40d4853d020e15ec16a8cfd07661e8416f897313820a5c7e390e513ea087c50d83c7068d0b5601c8949003a0d444b9429b80ba06a415c81cd0b520b544b9805d057200e40e6857b035216a416a8949003a0a6c67e83519dd2285214dc05d057200e40e6857b035216a414d82d5129200744fa837d083e0f1c29e83b30f42270416f829721ca286c1a3d0f90f121afc1a342df8b9a170415b82b50c7a0d9214dc05d0572073415a83ff1f8e273c14d82970a42226c46e81c511dd0b5601c82d512be) (ReplayFast.packedGroup 6 0x6ae71b86ee832f01040cb40f38b26161c67840af848208fc59e409981da03ac06d8027002603cc0d781ad036212fc03281d703ce02641ec844101fe313c808844f0be2179404d811707120c741c284a7015e0b9c3cd8575092a0a7c0d58b9d07061b820d5c3511a120d144348cb703550b9e1008527049a216c1a78d0905770d143fa4099804e004c03281e70bde178c04c809b138e16fc2e784a70c420e241b3812909ba0804126885b0fe9026626882e70576045c04c832307120c7426c824b0c820bec1c18b9d06a234246168865196e21a21c1c38315fa2dfc58b8b5c8707092c42d835085f7092c17d8afb167a2ddc5bd8023044a18bc88d42fb8c822cfc1a88d891866364c46d8d0881e7004c076802701e605ec8288e79094a128c1c18389071a03444e38443073a0fb4320806509960f64627844f0be21e6c17d8ea704922c8c80a870119f903ce25082bb002603b407580f3004e01940818e2101a23f7c04d85bf0b9e110426e83d883af0aec00980eb01e6009c032892903ae129c83280d083af03ac15d80f3004e004c0328929097e03b42ff849b1b5638bc08181d7183e10ec32f85bb07b110ee25184a7097e03fc32f439d829205c408b42ed905a2cea09ac479087604e409e813515f10b1633b82ed073a1cdc39987171c3a0b142d8864e84df09bc73241858b0608ec0c28259000237b224acfc30b5e15d2248c3ff1d81123670f8767096a18b48cd8ebe890f0dbc4938b2a80fb160c03e918c88f32ff421d8aed02862c7223ac6230c8510ee23a8c1108762ce223acbfd162911661178212870333745ec803915710c1e66f8bdb03ab00e455d40cd860e0e040ea82eb019a129a22ac0d523b10c6629f831888a7403c03843658a1a0dbc1b2443b826e04f457843718d8e1c1c7af42f5899a005a0e7c371039e0bd435a43c38b2e18b425a83c288530e5409c908a881f08ec12a8c170a7e00041098da520990d5e19d886486a30d5c1a843fd896a217c76143e982f206da1eac41b17690f0e81a839a87533f6483f439f8ad21a721cdd0391c4a3fda004c6cb0a7a1c7400486048717180c30083e886ef0fec4e8436f824e05046374365984604bc5fb435786ae23ac33388e886af19cc336890086a32414476867b12050d3e334867d11d90d1e29f82290a950ce6233862d1b5d0c66387828e85af10541fb8f94841b0b8c16b820c85f7149c3cd42df9c3a1d7432685b308b10b5613182291ea901a659b8cfd01222a7418c8d0305aa341c4958cf300d233fa16ec5a504022bfc08142d599fa024454e80391a0a2ecc166c53d045e098c76e80010efa37320ccc241055902d611d8dc30f121e4c36586c90c0a000481c406999fa024454e80b503322ecc1668cbb0632340c100841b027612dc4638d0500d21ab406d86bf0d8a1b0436586f30ea6358c0d28435049e3d62166c41b1c7a4324682419999fa02d40488a9d007232ec0cc8d030b3a024454e8027027612dc11990870d8e1b143608e311bb21d4c21a8409081611f42238ff51a09066667e8091153a00e465d80b5096e341411d90870d821d4c7fb8a7b020224ac68340b5833202d4682419999fa0c6468140b599fa32440488a9d13d6279c4638027020602d45d980391c4643b46998f17181e1cec65f8d010956412a05ac091118e324454e80b5181e3f4435f86c1059a33cc020892b1b8e32fc1208198859b1d4c365841b01222a744638dd502ae0b7462882d517f2391c21940b588363244048809d016a103c16f8c50816b3e846808091153a03b40a38025012a02d478c8405125e46641668cf2833334141ed8cbb01222a7459b841b003e3dfc88086c70d8238c4720879d0ea610d417d8d0307fa24ac3a28d070d6609643e08c5d03320a44842866b1f890bee59b834719e632ec2ce8d0505f60ce460742fb88362cdc65d8d0504760bec3608753086a1b1c7208091153a33fc25b8c9101da38ec0f39078868f1c7c65d4319966e0c6467983f513a2341218cc091153a10040138041166e019468281e7062f09047db43018b1241da17dcb371f7a3412048c091166d0a766e78e2684370fdc36741d9a0c621fa048ccff01220fcc1fb83fb19e6340c0ec829d0d8e1afc360879d0d961d4c10d8d0506022ecc20d802d00f201ec0ab824f05f60c045d9841b13d6279c2c0853d207e056482484a9069e34246808c510b523f7c82884a508ba116c0fc86470ca6158426c8ab2843733fc10d8c0f02820134648815501ee3c8a10dccff01220fdc67983fb1a06076414e86c10ea627ac4f38d050436324425b903f1a0e16946948d09060713142c98834843702441fb8cf307f6340c682829d0d8e1e741f9821b17660c064e7905509be341c3098fc6843702441fb8cf307f6340c6828cff03b20a7435f86cb083600b403c807b02ae093c7548c51069e086c17dce6d1a0d0a7600c8fbb1a09076667f8019197638f40ec8d0120921d4c36090391a09076665d8e3d19fe00640ec8bb3083600b43c68c91053a1afc36086cb0ea6181403c84351a0e055c25a8e931a110a765028fd118a23e8460741d981220fdc67983fb1a060fcc67f8019139e41547e384df1a0e093c0ec806d140a3f4408e8c511ee6303a0ecc6c70f3a374468240918122106c20c84151766341c67980471c86340c0ec8cbb1f8e))))) (q (q (q (ReplayFast.packedGroup 6 0xf1c1fb8389003206d408e8df51e7a1bac79386bf0d861b042fc86cb0e7a0acc35d87531f9e014c218848b0326183c2448dbe836b0e241708553036a086c67341b580320fdc01b841507b6280c101827f050242fc21884a9096a06d467186c1140a01b430781450d6e32ec02983b720610a0650185ba84ff0f6c501820300320fdc01b841504fe0a042d88431095206d43608a051cee183c14391cc8b631d4c3aa86c10d7639dc1438e68850342fc25587511c521b2c140807a84ff00641fb841520ba1e9c880875104fe386a1c4c2e116620fdc35542e185c20e2454c82e10712186c52e4389823a00dc20a83f70c3200646fa87ab0bb23c9c35f86c10af6164c39e85b10ea6338c80e84310caa0e22170c2e114ba2a6430dc415081d0b861ed83f705c2063402a8241192d0b861fb841507b6080c30c801904820b847de461984a62ca22ecc23b0bb10b861708e288c2b00dc20a87ec8c27119c2558e8b2091183e365873d018d132626490be8bab1ea43a98e1f0b0b14fc11485d4857b163c2c28cf083a712dc101416797c200e456140c79baa358c7f4901d06f6074c0638167057a1bb22e9c0370ba518262558bd68bff19740bd84a68be3479c85f45898b4e1d021a9c5930496205a16bc59316d10b2612388f484a700743bb4055840601545b28b5f05ae094c5b0853f0be1094e1648253049e399420a8b69045214fc13342c980ea12dc16442d780aa09ec5b241c38c5a070c8cf42d5847e18d409e887484f70b545b342678b2618b4848907684a71f646b1405595be015401c8b2904062d7c5b284b7082a2a944bd897704a5015656f820316be2d94133827b14ba154c25b83c707ee00c416b87530ea21d546e7873d0d7643442fc801d06a6015407080dd03d217fa133c4b70b1209f41be8a651316263c1fb803105ae00743a987510eaa0d4c6e7873d0d76038406e90d100aa074413345d78bae41da069c03b01a5094e20a83c70b2e3fdc12987528bff0acc13345f1882a0f1c2338f752395094e6e78e1f046a14fc6e09121225e3d8c7e98f8309a6135c315825308d23ce219cc447067117be2d18ce285630ac410b401180223dda2c4cb2904f709ec52e420b8b16082a2bfcf51002d0a7614e8a7a84f70b5c35e84f4840709ec64c41fb807603d410181fb0afd14c612085d4868b00dc01083f5082a089c47d806e84f709ec2988b1b007232bc1138415078e00847de86bf173600dc654853f068a1a9228ec41500de38a435f84a91f650f8615c90b30a864122132c59304c9024e40080930fed0d1604483c70d96379438e8dd5042e11b40ab8313023630ea132c4b521cd098629e8581006e10541e390b504c23efc8a487530ea209941a286cb0e7a11a46ea83e1018e16240b3427b991214746448b1b04f632bc0108415078e0e6c81c84a90d7e32a41e184ab196632ac32a8b3b1f4e30ea13dc27b1911179e29e8581004209047de8e530d7e1b046508da084f732bc58d8cb1044232a4010853d0b2e10541cd90391ca609ec35f45e58a7e44bc62c85d48bc719542614319846a0c620d1d1a7034605622edc235082a0f1c713887b0e0e37943ab87891fee11cc8c645d98b2e44022ebc1a304590d6e1ad81148bab163c6ce45d39b4e3bda130c261216914765cd851d195d17460f68f928b83119c255847e853b0a743a94531951a32646578f8f195a32bc00e8531193210541fb85c10b4a174458d82411f7a440435f86c10b261d4c1fb8ca9173632cc85f85b10caa32aa2e8cc990a6232bc2e08553003a09f4018841507ee0f1c03a8b1b04823ef423c8f010d8e1afc36185f903d217360f787070e7a0acc2e3c6bb1f9e014c06282668b8332bc64c83f7196217b458d45bb803a00c41e3875105661d44264873d0bf243422dac6012339139e1138f1089930074018841507ee0f1c3a987510eaa1b2c39e86bb1ac637548688fcf00aa074c1bd80c703de1b6439186ed0f06139c26487211fd611b40b345b39e6a129a2d8c0310d961cf4809914721a11626376876108ad14c664485310b2e32ba298d0b71931099e114853f04ce44ba297c6bd217d147e2c9862d096a3a0421a443d8b264552061c6350a9a192c8af400d805a106c00e9061111210cc7df81e903de1d4c3a88e1f1b9e1b2c03c80c306f61b5c114853f1fa615342a586190bb2134c1ac83c9001a10f47b1450d84c61df46d1420b84ae07ac10e820a86e702541b942b385661a920b1c163084a04bc79344fb81222a721c6c46d1ccd048e4e784ed02450c2e223904485932ca45b2830b15bd079646682c883bf077c0f2801683c30e340f044f98d0619121d0c1e3074113d61fb8dca89c304847758dd689bb13740908c4889bb38ac61d439f873e1a8a266c0471f8e093c0c383f0898f163c1fd8e34894307ac0f88ce8892b195c2ba4479a1a2470473b444f8272090c03842fb82760bea220cd6919b2165c69f443b85b63a72206ccaf01be30a21c4c48b19b50e16239871c81a7034c04143838c121752079c59f01e502fe21080be85cb08a417243678b0244521a8c01f22e90d3e4179020859310641644057831a015a1a2c3c722950c8e4e5840c85f7057c79342e78a8642ca167c421081d0a7e2368da083af162c88041b18d961cf48e341af8be20b3a0d6c7bb21c100f6020803d1d21) (q (ReplayFast.packedGroup 6 0x1cf420a816717c20fdc21983e3041e38a4855857b09be361c25d8d8304e215dc32a8d88818f089c1ed820300c6008408280c71ace06c455c83f302b235bc6bb802100de1afc3658d63049e018c2f3818b1af239946bd4159946a00dc0b18c730646309c1738d76820b01bc36087530d861aec13e84151ace2f641c083f70062014c71490bf01b612a425a8d6f1af60efc7d840c5818a089c082806302b200847d586bf0d96358c1278415027600dc793815f02ae3ca40c7836d1576018c01b810500423ca40ac841502763c9c0ab815f1f561b043a986bf0d96358c12790a907e60db436286f30e7a12dc873857b031a0f1c63a8d710a1a384c6be8089091a046c08a84c51afe0754196835d03dd0db60108fab0d821d4c20a85e7094e00847d586bf0e7a1b1c383813b078e0db47098fd301120c4c08d8c71091a31e21b6cc770617384c161c3fd1fa50a6e09d8635014609fc48341598042089c0c78037082a01bc55a86c70d7e1b0410084051c621e74365873d0ea635a46b18dd52396129c12781571aca35b42d4848d1ad6462c81f85810a7a13442548535161a1292082c0630536089c1ed8203018e008403786bf0d96358c12786c10ea6041455d840505ba46ec6be81591afd0416010806f0d7e1b2c6ea81571ac6093c3638707006e0f1c2f3818b05861a947e980890626041408d8a808587101416e91bb1b010a6e11383db04060a6c55a80c787ee031a14dc063080a0b74010806f0d8e1c1c7858d6a83df09f403b8201004e341429c82a307220e9c1d781e9834a036c7fe41d59a0a092c320863111ed062e25a859307a90316031827d00ee07541f084790616089c501803107ee0084031827d082a0f1c0378f01220238a435f86c30d92079c0f781e90af612d4255873d05661aec1f18fcf00a6137c2fc80c50b42154c353829b09c6156404e846b08d211cc23884570ebe1d943b183590e461ee4161836d0bea177c26885330316209427c882686170f6c501820300620fdc010841504823c048808e2903ce0c2c2c984ab18423bec7c08a5088f309f403b8d6907ee008420a824108f217b48808e2909be28bc6b5857b0b2609c477d8d6d0aee19543b443e197aa2f6c01883f7004209f420a82411f7a179c23c8f010d8e1afc36185f903a226740f787070e7a171a0eac27d00ee15542d881d50072008420a83db1f7a179c35f86c10ea62af44a682711df6080c09d84a707c22afc7328ab68b6300e455a455597b62f54010841507b63ef42aa86c70d7e1b04383875314d2101416e82030276129c1f08bdf17ae44bc1278e648aab179c5ee451d8b4a1552244c04d060d06c620a8e2900de1afc39e901d0d963754245851d1add049e3658dbe818f00dc0108415078e01bc71491010d7e06c4365873d056637547f4901d0bf2122c28c80c7024e122216ec5a504fa01dc10080270a720b72185c031004209f420a83c704823ef42f684791e021b1c35f86c314820c2a2aac2710b6a3bea185c1d10b990a6e1e3829a815b35ac2558d7280c702b40318b2885c33fac8744063815a018c67080ad19be179c66c429b8e3a1cf42aa40ad815a41fc36387071c4e0a6a081c03b02050a6e05680631afa35ac01084150736165c83f86bf0d8e38c41e383848437373c14d41fb896e04ec87341b58c6a19647274103949e040a056c06316ca2d9c2ed8b5e80c706d403180ad03f633740108415078e0f6c66c821b1532016c101830702763eac36386bf0d821c1c3a983e119b614fc79b912f0e3a0c4c127846d2216311a10dccdf07b610541fb8faf0406008412091011c52164c2558ce31d12336a0fdc0ad036a2ea2056c063061641fc3638e310d7e086c010841507b60b840858027015a359c51a8d77046600842cb85d9218e0fcc6ba8202815b00ec013907f0d821d4c3628dd90de61b1c38386fb0466008402d8405040616c40568d691ae2111425b813b218e35fc144857b0392134482284471b6e385c2088a8a815b101402d803b004e41fc36382330042165c1cd90c7095206ac25d8a2f03f635b403385a30caa2cec123909310da0a140a784d1015a41122d8c03b004e41fc36087530d8a376437986c70df608cc01084b3208e110409d8ed50512111c75d904485c310541e38ab505c22aea185c063036a008483f86c70d7e38c420a83c717aa2f6c170c597070a0e6a129cbd517b6165c8244063836a2ca45b183db00aa2b7c02d82e104a60c2a02dc027080a00ec5ab8e7f021635d4876817306aa018c03285c30b8a026c0df805a85c30b84129c25314b913d68bc8e16894f164c408428983ce0a248368066888b167c86943858a7e0e14700430b94c62b945ba81eb003a05e482f859f1d262dfa170cb6f14c60fdc29784f4836b06d41708cd90c3635a20dac30b19ba0c2c17081b519be00dc20a8fbd0d7e1b04365873d0ea601ec6ea824f02ae336c222848d8b4619542bb84df1d4a129a222cb6b19c50ff61898f24836b0c2c17081b50956119c01b83db19be00847de824105ce058c35f86c507aa301c62386cb216637642a191cb08f627b410142e78956119c20a801f02823f44825876d05ce1afa1c4c44509b10c2e14082e1965218545b24287896a3fdc3a983fd091a09fe268830a836b06d454c827f05033bd483f427f94ba06d601b8553082a) (ReplayFast.packedGroup 6 0x2f42164cb51030e0b248a88405004e17140858a110191177e5058a0f179200cc6a345298082101429483ec8b87170c20742c996a2061c16485c597921096212840e864304bc19042c98592061c20290ed00b6388c11a8d3f16a2343c6a38c1908ce368435f8e6e8593061c2e2823509860b222e2c5c5193d061e66d81871ae1128612388a0830f35042cb85e3030e177c1048597158a128440245e780a62a9c1fd85e68bc735046b885e30bc9179e02989d1168d17965eb841b081e2d822f1c0531c46347a2efc20903da20122edc41b081d17566ff9044830f061c66d4507849e377a18cc24f03d60c62201c3ff09de24c424841879ae2141c6a0818708060ffc5eb8b61016a35cc2e9c4ef0ba5100e0238402892b0a3c5f78dd088072d842cb8ab703d63cfc6f841879ae235042838495030e2f5a05ac18503ce02d20c3c92b0806061a05ac259047602d4268853509be37443cb879f0d821b544734495925612520c3cd7304b22d8483f80b5030a1b1c26881e70f3a061c29a45078a0e35022b1c2591ba1141e0298d1e86ff08ec46f41d18986143c41a40338476160c29e8259084e02d40c286050f821f3462090850ac60744283803306fe1c6a2e9c2c104ed159e00a83e6842b1c1c720823b0a7e159c12a916d0429173636a80e28adb08e411687930ada326a2b3d12104aa4492258c2390c6a1c4224cc4d503da164401086fc8847011c324841709621d4421185670e96093c26f8cf709320fc22e3c4090ed916ee09790e68b0f086c3cb457fa1ee11bc6324495880645a2211c0470b0e12c421186490eae1d442b3879d0e96137c64e83f1082212521fcc9c70afd08760f5821c85f30be483f43a780420fe21b7c053074d045e0a48116825704ac2dd836f18290d262e38349107a19c442045c7907220dc337883484c333bc13041d78832075a2e2c48503550c2e1fb830a85bb101416e451984521792285c5a723050d1620a834485ef006428c42c58a163a0a0d4c2f703510a0e1ba82c4839f0a0c0e74429846e10a21b3c41906cd116629f8458839b08a43bd403f807e07322e1c3451a2610945dd45bb825604bc1b78bf4815302a40a945b182f245820e1cb2503863312095cb4515e604ac58245a18082033c1608dab00cd15de0c0835a8ab3242c2598ce48aab20f44208667107d13e641588350cee20e21a4c67f0cea210a19ec6a30bc61a6a198c33109f20d2419e882889f3202c199880c86631fe43fa83310ff50d5e009860d07d50cde19b84f886770d5c489890d0676246a28dc2c10a350d0e4e38016819f180c067433786860cdc4104343903e0d0c41443578da224441978914826304c467e413f827e2d4c0a18af4827f051409f8c1a826346d40988b52867f0cfc438835710cd14ce32a84bf0d4114be43e886b0662220228dd0e300920faa288cce3096a3362287ce4909561da227cc80910160cbc40641278ea2049c83044e79c4a29fa271c2212051132620b802120fe08cc35f8e2907e61d2c24a8ec0897704bc236871288f300841138e771c5211e4363449588a2124a246c4b7163511e62058ece85f700b417d447391e60fec29741898312020203fc07f217d11c620b83a589560e9215ec4b70b3e0af222bc74b00fd113e875907e86db24ac1b643fd8af64122003c0071e4d0fe611983d4835b12540d643e3844e38a41ea85110a361aa21f0c22711f90f7e0a290e6875f106c56f43a78962347a1c0ce3b040e0b6c230436d88023b4470a82c11b890d1620b841b17810c8e0f68a608643174c3e480031dcd04c60988b0686170fe46a143079f423112173c17b1cf10b5e5028fab18750af609d90870d8e1b1472086f307320a4479d81a085670824401421d84aa08747be429b812a005a13bc2770ae509ee13d8ab104f607b454b427b83d607c46694261857a33b2107c44f0d821d4c3628dd9048612dc7ca83f3053507be26187fc83ab165c11d84528387051465d418f8442256a0b3c221218d057e7cb9048820b11b48a940c582920c8408b406387ea2d8a029c06316ca1754029406380a6139c029834500a60fd44e8841500c60c1a05fc5e11f31018e010859d22f901562c9800c80a7057c0318053020a0f6c0628055031a075405f82d716c902fe06283db00aa0634082805300c6063c0ea857b07ee02fc5b3406380a604141fb83db018a01540c68b6504c22d7a029c18f00c60f6c062805500a62b7c7c08b6680a7063c082806307b6031402a8b65003a00c41fb8581216a417c3a987551c3e1aec02980db04fa01dc56f897d02ce05e425f9032831f063c0628b61020a0f6c0628055031a070c1fb897712f613245af41d5803a00c41fb83c70e4e1e9c2fc87510b760acc0068b6e831f04141ed80c500aa018c56f8b6104fa01dc0c781c387ee0f1c2f88b5e8363130441a418f92fa3bec5b3416796d22d7c0e191a682bf03145b141599b563812082c105018a2d92082c063018a0f7c062810516c6101452e4105818a2d8c03183db018a015456f8a5d05ba09ea063cfd71551031611380c5018e04140ac8d77082a008403786c10ea6129c2f3813b0d7e1b2c6ea81571ac6093c79480370d8e1c1c03183c702be0c2c6418e651909057e0ab830b0a1d05660628d66820b0084063806304fa04145018380820b01bc36087530d7e))) (q (ReplayFast.packedGroup 6 0xb4400381db0645001e07684bf029a0edc0db817b02ea055c8c982d11f423c5c00381db8082100471d879507d6127c2f0400780a62d0c029823b177a014c20d8533000704bc6868003000d061620d8f2680fb061403e8d6c830b00d403e8d7f0c8234242cb84b080fb00d40ac8fa101da3c5c029807d030a28e46828d2b18fa2dbc5258be31c7604b411b84bd03ce37dc6c5418580fa00d4029815901da3c5c2cb818513022ce44bf8ae1168a08e472b8e3b097a137c0f38b7104b212520c2c07d02b2076c0768e3b03ce01040678f1717aa28ac0c284bd1ad5076e0ac803500a601f42cb8f17177e0164207407d806a056403e8a391a0a12fc7d080ed064601042008e571c760fac06781db08ba12f41d69051187238e43cd8e5f067501f601a81590a8a2cdc11c8635051e01040678f1712f22b7c4bb84bd00fa2d9a2a2c03502b203b40ea85451c76079c02080cf1e2e2ecc4f38185097a341a0eac5970c6a420c0a28e4f0d8e1b1420584111c6237640ea848122ba0fcc13f4033806634b2299cb8d160a176c62f434387d600541a1438389da0e0a19dc69f0d461e2c84b833a860f05040978307180900d601a8ccc8a530edc25f81b8897b12fc200821b05820b9c6d54035806a2d4210dc92b0caa010425f84011c760fac16085e108ba0eb201acd4902b23c5c5e480350436351a0dcc171029206e21c9c5290a590e0635f86cb0d8e1e747208d1913e627dc01942af9e2e0a4667e8145047617340384035806a34fa10ac3810429095611d8d5d1a1e318c5e4812d0b0500d60ac8655097e17b44958035076e14cc58185e10c7636cc71d40359a8a056478b8bc919fa08dc0ac8d5d026217b44958485031a01c436386bf0d8a390439786cb1bb20abc12a8237141e318c6a181050b2212f47278291210a1de42058393006917b66ae8f170bda2f3c68b85f198d604bc77645ed8bda0b3c68745ed9e2e2f220dec0ed0379160e1b084b2869709642c182370d9a1b4c70f8e4118ba0d2c14845cd8b9a357c68c82cf17a1178e2e680708bb331a45b645cd8d7e1b2c3638e3116da2f3c3e68d168b8b353c6678d11179610842e245b999c6358468d8b5d059e2f4a2a2c05319e5141e0298d1c87db014c692421b84b21504110821b1dba1b341f644e580a62d3a259c61f00e105660ac80ad19bd0b1666a80531995081e1fd8cdc830f04ec2598417218e439c3098545000905660568b29040e05642dc8187015a336416284ab082e141c3de84e519c1141e11785cc89cb139481f436b8a7e00147dd42c595320b1400c84ab175200b4120918f07aa1afc2c086cb19c2141c80942c597520ad466e42078b7202b42df41598b7202b40ac41d180a62c920b5c3b7036605b4881803b029a0d54123820701060b1c1b583630c720caa0acc2c50b7d03a676880410802009c49581d107d500fe0a680ed012a03a48678fd7007e2aa40b581588bab33744958ce0837b05340de45d199122a6406f8c068b9b337431b8a9887df18041f745bf80a6330a1fac3f5198515f62be8ee88b7302b466644c992562cba250c467095637820e1c053197633140e186350c2511961f9844f89be273a220ce410f3a1b2c0194369848e233c1b44035806a01ea1f6c0010c09012602483ec887f03b460c43818b22160c6a6892b1aa108262e687cc83ff2f546b58a29145a00ca056c209015a07fc191c0531a450bee6bb83fb1575082610482fb125607fc056818706462dbc5be84ab05390c8e4959137089e35a217dc1df04110b8600c82fa84130c8c10480ad05c22d940ff80ad030e1104233858b1afa13bc85784c8864707fc0c38417015a0b841d48b64841307fc0569127015a0824191880486ff08845b2432383d607b456542e183fe02b40c384ab1ad10b262dc8a72800b001417040b580a612ac68e40ad83fe02d414780ad058b01042008ed11d7a178a147c0531685074626585d4815b07fc056859703a102d60ff859706fd02b60568b6903fe02b40298187157e349c20b8d99051e1b1c1ff879d058a2f7c05a91a91b010b161ff85ed20aa3602147c0190bb20fec6bd40ad83fe061c0568a5d00a62d0c162859716be08d40f590490eae3904147824f0faa377c1c042c58b2e08241648235094105de8588b62815b02b42cb841704a60ea2056c323082e00641cd84ab095217641f98d990d8e3904718823b00a6165c68e81eb051e093c0bb8ddf015905de51587bd139e33dc6b584f102ee05cc62e862905890c8e1918ab900421742191c41700320e6c255832287032d7c5b3853d05c1094e2558ab4815b105c6cc80190d820e6c0568753016a094a191c417156a006426d85d8859307ac19141ff85923512074c46505b603a20efc4010082009c1f58e570c1a077c0ff843f0b7e41120ffc1ff0701036669f80d918c516fe2df8c6c863b05bc18e81168b8b17145a945e3804e10041ec836d099512be7ff8d4285932d4416484991a851096233813b095e376a164cb510bc6061c21282c88bdb0ffc4e784df0be110966cc86bf07fe17d42f685d3084917b636585ed1d5e2f2a2facd990d8e1e741ff89cf0f7a137c6a385f1808e3cfc6dd42c985922aaa2f6c5830a7a1f5485245e38592061c2f18d0f16a2366435f91451a7d178e52d8aa120fe1afc8a28aac8b8b103c5e54425884a) (q (ReplayFast.packedGroup 6 0x19429583d90592040a02cc00300b216aa050c1430e861d4c36080a1165103660298b4480b3000c0198f171c4615ec06c82c500b2333206cc03304922d5c30380d90252054c3fa40d98066000c3038e23020200ec041824f0af643b488180d907e6079c73a8cfc81b300cc71181010076020c1278d3316ae37e4001857b21da092430383f301b204fc5b1851916c904fe229880b06663e2a06cc03316ae03646a24033827e00cc075c92b01d500ce00185ab000616bc09f80331976017472b8569036904fe01985bf0066333202cc0530386331a019c03301d600cc02c800300ba24ac2d78e570ad206c40a28bb280b300cc02c80eb8802009c001805d0b5616b409f8e3b01d6395c300852102e20f640cb90511bfd016602c80330006017449585af1cae15a40da8d050bb62cda0dac1b1028b395c02080cf08020fac160892b004e077c12684bf1aba1174252815320a20eb42d082ff0726032c194839e80b300cc67e805915ba2f2c2008027000615ec5e78145046e01c436386c51c6237640da41d587261a7209fc5271cad016667e8033000615ec0ea8d4516a208e409f805883ab00cc0d8c40121a90166200802700e21b1c3628e311bb206d410a403380b209540d880531d0e0c8c67980531686014c0ea83af1a5a00cc00080710696181212ac255179609545e78cfd00b22f445b6878917760f1c29e8add055e2f3212ac05904aa345c68882911681095602c8cfd04aa2d6c5a985d916b1095667e822104aa353c6af81450bc509561108cfd0522285c5098d510f9a0d441a5807080b3096402c81b184aa2b7c0298bc503aa2efa02cc2590362000c2bd80590b46014c2028e87050e10140298e8706860e5c69e8d2b088a38948414397880a014c74385db068509665e481b104b2000c2d1848b16a5096612c8cfd027e000c0d88405004e15ec110849484b306c412c8cfd0006168c5ae839716b22d4c2bd856c84b306c41108cfd0006168c20280270af60964098849580e21b146ec86c71c6234fc0da8d4484b33e841748d3f1a8a378c6a041b1800606c42d5425580a62ec20d8c1b1051e2d440d8c1b100a609545d885db1a0909560298d2300a6075412c41b18b8a33f400185af0af635146a18bc91a1e09540d88d40836b05148ae855d03690d0e0298b4f06862d2a245ccfd046219045ac824d0c6a206a143ccf51a120a1c682447b80a62d22220c35120fd10fe11a823316b10f963068461002e173c0df40098836412423380090ea10ebe695903900671afc36586c70f3a39044fd80331a550e9e01d802501da42021a8c6c708821afa0d8c467084200dc11d81451bc201c425986c70d7e122c718873d07ca4574282901c800706c466f800303620d441d78b651c462f6c21f859f074d10fe25a8d68875f0d440d8832286a306c46a242b797aa176c5af406380c62d0a061c0c30c961044745842e8363000c1a882b70cca06c428883af1656388c56b841b0b2610d43a98e1f124a18b42c981a30aa22ccc26a84c8875f0d4415b80030cca14440d88e230b26090401083d5175618b401082411f7a39cc7ec41b186a20adc0e88351056e000c33285110b26090401083d5000619942888053174a3c5c0d84351999a0ade1a882b7000610fc711823516be10041d78286887f08d41a882b7000610fc1f98405046a014c5a28b49087a13547628752887f0d4415b80030687009c0298b4512de25c40d183431aea2d321a8c495056d0d0e029828708362b6a15bcd3f046a000c15b8343056e000c11a831116a10d0e2028b511cde1b1c6a18e3109aa3b0a188c595068639bc22386c7208a38c42688ec2856f10fc0018595046a0d4460c862d0b2a009c33283110c5a16543328b5118c604bc15b4393804e0e4a13fc62d0b2a008483f8e530d8e1b142088e311bb211ec13f8ec286a3199467e862f049a0d4224ac0030476167c46f43518c8223fa1a1c1410c5a39bc1a886c508222552188c14d1f42025418882e909823c6431e89208677119c7b3878922410ade3ff883f029a190210dca8f16b100d60298bbc8007000c66f8003006a05645948ce31e2e2ea42df89d70082033c25e82cd19c1000e001803502b20adc51c8b65064635fc200804107d6117472b84df019e3c5c25e905102e238e419d8b8704362faa19dce391afa31546bb42b7806a000c0ac82b7051e2da45af8f1715be0cec200905100820fac22e8e5709be033c013897916ce05c42b187970686387c2948b6d166d0cee02080cf12f212f215bc03502b23c5c2ed8bdf02b200d400185db1e2e076c15b8e5709be165c5c1821b17b90ade02080cf1e2e267c25e421b8832007c15b41db80a63c5c5de417189e230e46d58e3a806727f4019407da3262072003c17122ed000e0038cd9006a05640038ce300fa337c07684bf076e05340db817b02ea055c8c989d71f423c5c0ed8053174a310c592841b045e000a03ec00719be001c0ac803519c63e8439c80ed1652014c65d863513ae08bc03886c71c6246346618041019e086c6704007806a056403e80071afe2da478b85db17bd0b460298d26800f053416880ed097e0edc8c981b702ea05ec02980070676076c695433b80a603b425f814d076e06dc0bd817523260b440ed8f17168a09662ed8bbe800f03b425f814d076e06dc0bd81752326) (ReplayFast.packedGroup 6 0x106c05a81411fa200fc13286bf0d821b2c3a98cfb1972093c65685a50b6a34a465940b59636006c20d84b701be04dc81183f307f60e2c05a84a702032d8c6948b68816b00b43a887550eb21b2c35d86f7202601440d2824f03ce0e4415485a516c501260298077016a11b4080810315ce269c5d08b89178e00640978a7f096e030401486c50d821db45f28dd90ea618a431686352232131c5f68bb9088e2f9c2d483b5012e0ffc1ec84d90ca61a6c313860b1cc20c7c024410380a62ef40808077016a051453f86c70d8a1b047188dd90ea608bc28f813f024a12dc0838103020a2eda092c9950409040e53f86c10ea6147c3628dd90d8e1c1c718812f003211b425b91190eda111c0838b8517d200a42d383b50a7e44bc7fa824f0a8e4224154410197ba00d403b8100816b040c05a8bdc81d718d4051c0a30aba241a05ac035016a2b4c61d89931f5a1b043a984c7172634a45ca822f0a3d02d6075832d016a2a0c6fa8243025502d631a832d15aa12dc09e823f016a2b8c09285a506a503ae11480eb028a39dc09d86c1132a1d4c858851f040905164b18ad5096e42c457181250b4a34a418140eb845203ac6fa812b8d8e1b0471887530a3e04ac09fc637081614c2095cbd9020f268408340eb92c62b545688ad9096e052c3fe90b101d62b8a092c96315c634a457441079a522f7a081cbdd00a62ef4080c09d15be2e6c4d080f7096e02dc06f87f117b203ae69484c481c700b4114850c819f119c6ee40c3844a041c37f83351d4102de7de86c10ea61b1c718858f09aa40dc83b404f9f5e07947d686c50de61b1c38386fb027600642a08227042643741278cf702ae06846dc819f009e3e1c2ee81c6816b0fec2c780c2811b14f42c08e4e80bb18d437c842b1ce5016e2c08ee880b31d6437b87530dca1d9c09291192076067c2238f70807f12dc06f856507223f4436087530d861aec35f86cb003e00b420d895700a241dc1278ec8806708bc20d863680231994004c5a302b1000e04680eb000600240e88b268013000c04680eb051e000c04680eb1682002478b8add084200dc3f68b5880070044001808d01d616fa001c01100123c5c04680eb080a00cc01380030af6330466a8ccf174e008412083c7060e01cc36386c50d9238c46ec803d0c5a338c2d1852919ae311423680e2807b15442a684d108221bd41ec401180120234075812b002202340758d0e802302340048f17080a00cc001843f00220a0401f401180123c5c5e4808d00123c5c0758011007a1712008c033029a03b40468405004e000c02e85ad00b20edc25f81b702ea05ec61c8ffd00223f5a01ec0091f4217c4001808d006605340768405004e284401e852b00220f5c05b403d811a101401383d9089a112c00185a30012108401b8fa10066053421f8f1701d601742bd803d03ce149c7be824f0af2196c31e82470206294c2dc403d829a03b40138e5b002200f47eb85ff1ff900fe5e78bcb019e2e042d185291cde2f445c7829f0d7d002604680eb00b602d40e880b5011a016c075803f000604042bd8053001102d604680eb000615ec01f821f00b616fc02983a9016a347a02dc08d01d600fc001810100b62c9c5ac8b4116a62d5456e8b5b078e119c104405b8006023401f810101d6016c6608cd5199e335c668853d004209048598ffa82031014013805d0076040202dc08d007e03ac02d8bc920fe1afc14686bf0d961b1c3ce8e410bbe357a02dcd1717760e0483f40598be628945108939088100fe02c8b2900b200fc001808d0b4603ac202816a80b3023402d80eb007e0d1400185a305d216fc2bd83a8807f000c04685a300b603ac2bd8145000602342d1805b01d610140198ccd087e00fc0678281027d00fe02e803f1a1e01646a0403f942200fa004cb47168a2b6c5a58009169905ae0298b4b046a0d0a0a2cb5d164e2d645a08b5316aa2b7431683c708420cea09fcd171a22344c68d84ad04fd033e5c08bcf17960c445e9408d800600cc09f808d0b5e0a3c06785aa811b000c04685aa82570c8c2ed81da811b00cc00185af019e023409f80531992332c1fa89d0819f01040678196811b04fc0298233000616bc01980270af6023401d8b5702d6091c0418e7f02561fd412781a71d2a1ba2046c13f00a608cc01980030b5e0edc2bd8145090a12fc6ae86551a3a023409580710d7e36a46098c5706c23b32046c05304660274076814d036e055c83f86bf1b52091c299812f1a1a3a3c422887310d621a4046861d0351051602983451a46179405a83a8827f000c2d5813f006605145a080030b5e25d40cbce5709e615a4200804107d60edc013805d03be12fc22d84a51cb20b9c28d839f061a168209fc145027e388c687413f999a000c2d58197028a04fc0d8836d0932345a0d8c0030b5e195425f814500660edc013805d1a2a287c020840107d6395c22d84f305ce39640ea85a0832f051424281df1776170c68b414596a2051466641719ece1afc8464145800616ac00185af0066051478b8b57044239fc0ab81711a96319c87b87ad02d630720b8c145078e107478b8b570afe39fc0ab8221000616bc019857b02d645bc6a284d51ed505166a282cf179104fe6ab84991aa9040e10d812f059e2e3a02ccd3f17920c846314033806600ec013800300ba01642028101874e)))) (q (q (ReplayFast.packedGroup 6 0xb6c8178029008e027c05480171ea2231441d40a98152092c19b409f84960cc204bc44b012d01e602a83db00f2027c0518adf0ab6160401682f28147106411786370115027e03c805509fe0f6c04580e315bd022e2c0853d083200641178fbb1ca6068c36386bf0d8218cc3158e310f3a1c1c3a985f721be10d4824838507960f2410990dd0e621d1c12e87cb0f020de4274856080f32d9402dc34117b5015602d83f700f2022c02a809f06fa0f1c2c0853d0832157c5b090e5049e09b403f80a2813f016c03c808b00aa0df41e385810a7a106404f817901024394009824f219a028e1148eb108da2c2204fc3c707ee027a02dc05b00f1027e2af8b60811701545b2407f82f202040098183064e477441685cb0b61016e5a1805580b60c8c00c805480b70c8c00c805b09f6015c10183b30b02014c20c876f095212d42558d1f1a4e05e47ce8081037216a40a6802b18ae1f543578c1280fb150473d821280f30c8c03c805301c62b6a03cc079064501561c7805480f3014c1668bbc80ab014c0ad8d20807b139c0ad400b8016015403f8b67007a35f46588fad0d821d4c2638d79007a35f403b8cb11f5a01e47d686c51bb21bcc3638707003204ec00684b700fa30ac6dc815722f233da03ec02907fe273c2789021027612dc6008d731b0211742d4870b048201f407584fa80fb0ffc810845b08ba00a44e784ed09e230048298e5900fa31dc24e849b0116446203cc6c10ea61afc3a58078811733dc34d844707420f6203fc3ed00ab002c835828f001600f410181d300aa09c403b807f040609c400c813b001a014c68f8e651a4d021e0c082e480ff3eb400c813b0d8a1bcc36087531bb21afc3a5800d00a6105c23380c11daa42ac0c382b9088e0fcc2bd86330c56150c2da871d07960f2403f8157010e004c007804507b215d42b986471ab2124c22885fb0872022c3af89bd06b1022e08d8625071101fe233841700a636e40cf81a1007e125c22480dd06ea0b7c3ad4055a0d60c8a01ec03d16ce01541f68fc7049e2e647354079882e12ac233807e80ab01541fd8079205e1edc70c81571cd61b043a990bf190207c425d407980a634ea02ac05300aa34dc8178fc71b1a093c73584170956119c35f845708f101561f68047205e1edc1ff83eb02ae114473586bf0e96363c01fc4170956435a01ec077007a2d948588077007a14745b1403d8a3a3e04835803d00a6089c73b86c10ea634841fd90bf0bcd00f60298d9502da3e048358a071a62317c77d8a7f1a6a1b041fd91588017002c01f8055147a2d9c00c8d7d00a600b420d818d00ee00cc6bc8d251482290c7de824107fe1b1c35f86c30d8a062c71886cb0d7637646c08cfb00f20efc2d48157013e12fc01e80a318ee058407280531a4a290c6c080a318ee11b41df8fbd0d7e0ffc1208a41031a022c0958f668117014c6928a43014631dc0458141097e0efc7de86c30db61b1c7188019085a380423b8eb681cb11b47de86c51bb21b1c37d86bf0482412c88685470a861c743f283a30391028e25f85a907fe3f7c82884a508ba116c0fc865309b214ec1c18534807b00640c58d81097e055c520802d18560bdc0148fa118ee04bc0b080a3029a341c31a8105085a00f2051c18d036e036c02883a3110610b4440409f883600b47de86bf0d9601e467d837b049e0064120818b1b020efc520818d1ae6059412d8ec7013d0156005807700aa028c19180491aee0394093802d08e635c2072c18d0201027e73b86c30d761b1c37d801900a2071c17882d30d62039404f81908147015400c8053005a106c00580770066028c09282271cee1b1c35f87070d9633ec03c824f02ae399468f81630942315c6798fd30626045a051c019005a106c02481071f7a090436386bf0d821c1c365875319f601e412781571cca35bc0b184a1217e31cc68183f302923f4c1898357022501260518048820f0904083412b8fc60e8c78041279aba31d420d8a7f0d7e1b2c8608e64820328dc51d81011afd049600c8053045e062c69341078032062c6bd410187f6006420d84b50b320a94797819d024d02d6117818a80ab02d45b2805300ee0ad402a866502022d0a02ac07700aa012414740559306261c2ad805516f501261ff838b009102d65b2805300ee0ad45b18b43014716941ff849109de0e2c22e845b0ae2149432d81f909b214d201fc00b17b62f74029807715be0ddc01f8bd9177a2684024c5a507fe34a48d4403f807e00640298bd917062ef44d08d291f422f7c5c8812f001900fe00c8053028200345ec81071779003625a862d0b8e0992005c00b17b632bc6be84b70836014c5b280191f5a04ec7d786bf21ce0bec69186cb0af643046ef400b80920034658800b096e00b420d8b67003200fc7d78fad02760fcc3628f271bb2055c63b8c2b00521e1c68386350486028a006c0490836014c006820303a60a3c00c82e11f5a04ec35f826521ce1b2c2bd8cfb049e347c70b8d26801b01dc02480b5001a04940198cad0b4a089c73b884d1bbd049600c802d083612dc0058faf1f5a04ec87383f307f61afc793857b05821b2c0ab8cfb049e377c1538c2718e61e1c125400d963601dc25b82b5020219942c984c5106a16944c189870ab60032081c5a50b4e2dea080c97d020102d602980b5040600fc5a140b58036) (q (ReplayFast.packedGroup 6 0xe74062809f22460b6407d81e3000e338c7ad86110a1217a42aa409b81362bbc60680a3803215f2045c16d008e3bfc2d58cef02b2199425a862d014619040a4808b09ee16f43d140a38cca1304490403d9c322cc46788ced007a3132050ccdd19c2056c3a986c10096121c5f88a7f15dd027e1068e98806709840194007897e001a04dc14300961b04670875302b5022e02383f1009f183408a404b9bea2ca2019ccdb082e12ac0508aef00320f7a002c00b0009002625b8c88800b00140278b29003200245d78b971f5a04ec360800d0ea6338c2638bad09de168c2b8865502b10026016841b003232247d78fad03f60fec35f857b0d9601ec1278ddf19b90016002804f00962ca45d48019083600b40048cdf188e04bc0c2826502ae3a4c6714009883600646758c4b006604bc13280088097121420b84ab009600640458baf171602442dd408b80960064242802d02c6027c626404b890a2b5c5808b31203202440af4005809e001459480191752012c675803307fe08bc2e9818b0bdd012e00c8d5d19c602d466f40098012338a019cceb006633a2002c4170956119c00280a3005a026c721849109de012c228808b04ee1d441fe40a3890a027c5d7409b890a026c04fc091013d026e25580bd19d9001623384ab082e12140c68ad7166200b404890490ea61d44365807b135e059429f8f63000a1f4c051849109de026a051c7d512d6259c59785af12460fec33287d10746418204dc451011502462bd859302b1022e365874b00f6124c127913c80f315ec0798158809f2ca467083411751002e005804f00a62a8a027c00b009e41ac005804f00ee2af403c8abb00ae2a3203cd02f192638647e387b705b6055c03c808b013611440488a79159211c45444091a05e38643db8157192601e40458fc705b6026c22884190122271c127804708c2028c2e787570f3a3744060844e814740bc70c87b702ae324c03c808b1f8e0b6c04d8451083202442c0824f002a10bc1f989cf09be37443cc8773007e41c452f4091958e2a1c1d28a768117011c8828c93205e02e203cce19205e01e45648a89153e105c22f8acc80f338643db8157205e2a1420c808b025201e42c080150122295c53e8a71045e1eb2048c63508fe1dac718822c811710647e3824f05b20b6c70c902f150a011c03c853d00c213340488797045e1c1203cca631a0a2a1c2a0822b062a04445bc404f80ee013c0458a5d00f2012405b80a30b1e012455c40a38092028a05bc0a301c6299c05b8a6a81c7106c30b8a91045e431a051ca6d15262b2c25b80bc80f3297403c895d12b229bc5668a95083612dc09d80a30af6164c56783b5004209047de86c70d7e1b1437d87070d9636a46ec815d0f862a248978f37049e096c12f8313055209a40f38a791f0e071c2a384d709a60afc23f872308d211ac2db40c39192033a051c41b0601022e03b804f0116028a05ec41b00420f8a051c077009e01e452e8abd14d20ecc55d80a31f7a02f436385a7160638c48b140bd804209040c58abe81472aec55b809fa0921d4c360836a80f301e4045cabd00922aec2c78ab880f32a7452e82451575013e0278a5c80ab12dc546404f95760b34534401589562ada005c00b00f2015403b801500ee015403c808b07b6028c03b805500f2027c027808b01ee011c877811f029e10343f5404f80ee015403c808b07b6028c02a807900ee022c02784b7195d013e02a8079013e414c03b808b083232bc5b28019121e013a051c05701462c6a04fc07700aa01e404580bd00ae1edc0ab809f195502f603b805500f2022c261850f0aa6024c07b840d0fe1024e0238a4f0f6e00a407e8017017a062406a8092817b052c0be80bc811740bc64982db0aa638647e38047220a02e404d84610b9e1edc306815707b6030c04f80c1139e13dc27f808b16c1026e023902107e20ffc27b83c50b9e026c1e88016818740bc6498e19008e441405c87b702ae10642288b651ae231d461484ab03ed030616c83d120e502e616c82db008e30040a682c71b2e018405c83cd204102462c084cd20421e741f987570e862d82030c02907c9005600a80570f6e055c0488060817b011c7b983730152024e81083f107fe0f12048c0470aa640bc6498e19220a0ee46fc809f1a021a6404881530125027e2c090490eae1d443ce874b099a114401f4091a05e027c680406189f6023458d40158122005403087b702ae2d946578c29071a31d2030c091026a05543db8181017900560488047180200a400a81510dc601841ff89cf20423414278812308ba116c3db8325093a127c7a18f51002e0304055824b01960cfc1dd864081830f64291852109b2189c36f864080c3024400a86e302a200a4023855301821edc0ab80c3002e022468282fb00c22c8461d822b1a19018620c8faf1f2a018458840c3864a011c1e283f1093a1ff43fc84b70e3103063718151017b143c0f740a9805202f42258460802b024400a8d05192a04f45904015808e0dcc00a83ff1ea2273a00ac04721de011c1b98553002a0fcc20c80910a1e10c43a986c11bea34142a9801507e6106428784310eb21bdc3a98dcf0ece2dd459080c30b81024670c8047220a37e464983b9012204a40a984fb01271fec3fc832f066a024a048c5531926024404fce19008e44146fc83b905b2) (ReplayFast.packedGroup 6 0x421c09d8d9e800b00ac0298aa30056005420d806f00ba00f400287bd081601642cb86871571005600a806100790056029802b1546020c0158015156a00f40028fc7049e020c02a8059047601fc1b8807081070164002803d1fee1d4c6e78fc7049e116202ec02b00ba020c20c808c810700f402e8061800a0164207806e80bb018402e407f805604bc0a091aa80c3014c0158aa3007a0184002406f805629a202ac02b00a901760158abc807b00ac52e403396be12ac5b0402b800a022c02e807f1c8600ac002806f006601642cb803d15bd01fe0378033000a01642cb8b6715be08d40e0406f80ba0014049805880bb00cc147403d88360872019c03d003200cc029800500b2305c5de403d807a001402c823b003201bc36087530066014c13e807f06de056416885a31a4a095c02e407f800a014c02c8e451fed00f601e803300b200141f6801900a6165c48b824f1a3a0f0c69385a31c2d00f6019803c80bb165c48b403d800a01646cc86c10ea629ec254823b007a134416583f30d861aec3638e410b2e07ac48b907d049e0174041820280bb05e48b2800f00860f6470884a280670164002803300ba01fc6cc86c30d761afc36586c71c8238c411d80190b2e02442018eab09a2152c20589170736093c17485a31bbd02466b98bdd217a0244658407f80ba00cc00280591b321b043a98a7b0d7e1b2c75785530d8e1e74720860903fd0176002803300b201741ff838b1b321b0c35d86bf0d961b1c720823b0032165c03f84ef092236f422d8917049e025c04d841b07aa366c07a80090af2196c26c8eab099e3a3443b853703ce0a4c0ca8ca9031632ca04dcd990d861aec35f86cb0d8e390411d80190b2e025c048c1eb20fa0e44048409789de2f541e1800917bd01fe00c8bdd08360f546cd81eb20fa06541c88091196100ce01980051f8e093c3de80590b2e01fa019c059008e00146cc8f3f0065024e7e385970631024600e841b005a366c0ec83d48107020c0cd802b10fd016602c8322811b106c537405980b22aea030c58700c1016602c800517b6106c42586cd0d823c1c5b2408b84fa216c12381eb0565016602380591c8600147e3824f1aee0dfc2ce8def16c901660028fc7049e011c13e8a4f22d23a641f983ff0b5638e4045880503e60162045cb7d09c6364202ccb770032016203fc91716cd018620c858b00c2063a03dc6c11b3101e613e857b0b3e02b2030c3f31365015602a8ab480bb082c002405b872a415a02cc22103ad005600a8058801319542d18570800b00240028cd88097012c0bf4009800a002455a405984a62b02027ca5900f500260028507000a35a40048059000a013c3de84db13a2359a02cc009000a013c2838077009235a426d80191ace163c117919117a9013e004828f00ee01240bb8b64809736d41504009800a0024283403f82da01f2004c009000a35a46b58b5f00323f1c1278fbb00671b1c360879d0ea6374423290b4801300140198008807b086473b403396be2f541668d6a8017180c1f7400996ca016c6be40058016001454c4007a19a01fa002c00b0b7e002c002804f0012001c3de8207008e300403b8fc70f6e0d541278157006643bc1a78f430136012c04e8029012e0b1c01f8b29086210dc00c84dd081215ec16b876d0d7e1b2431480591b5238fc1f884470ade017467184c5007901761638029008e43bc3db815707621a6c18783cf0176022442d8247021a204c62640598af60cb42428455093e208c41c8283007a20ac1d88ce2807f1d4c360803f09ba37d201fcb1300b22c02019c009040e130c01987510e9600fc22883f10ad615bc01e8158807f00fc66d404fa05e013a025c20719761ce40258753165237d484d86bf00ba44ac1088c4c80bb37d43628dd9003210cc02e8cde80971b0439c804a809f001c3de8207009e00cc3a986c1165200647e88fbb1815013e7e3800704e61ef402387b702e6018465e83f11f9a15bc0ac8665096a130401ec66506920c2427c4033806642fc0488cea800f001c02783ff139e137c8108fc70f6e093c06a8093007a01e404681350115024e3db80092042060424e87d31912311c670836719bd02360548079023a022a027c00707fe408422889cf09be011c027808d19c2024c8b2824f16520d9466f8df51fca3742049cce10126093c03c875701161e742438dd11815024e67b815700f21d4c3a886c10e96012c01f89ef1659023600380471f3e1eba045c7530eae1b043ce8df516663744598404f87fe273c2789021008e05b477f808b1976052402791230739022e6708b29011a337a03cc0790067412466d4007800e00cc0458009008e1edc04d809704c216ac41a84550125026e0a7811f01ee17443f540939fce0fc2045c00709861564019803d0e721e92019c04721de001c019803d8ab2024c26180f70ba21fc2019ccbb008e293c7e382070066011c1b981dd04f1001e01e80070116081c04d80a1008e45942d58cef180201dc04f8ce30c5a10f43a98e1f0a7e24942a6409f829a00a425f83b707d203bc073809f0c7618e46d9832b0d420784052824706c5027e1db84bf029a0da434f409b99762ca467080a319b9022e2d58159096a1994677820719ba338426090ff08461fa43a8913b1895001e01e85ab19de011c0b68eff01163e8466e809b1976))) (q (ReplayFast.packedGroup 6 0x117400582c100a6005488b82eb00be395c2798035004e41fc11986c70d8a0af472086f31b2619540308d05072a3a1402d815705120a2c67b406188b639641d8869d0d3612740304055800a00d402a848880d300d46b44063806a0c8a00ac03500aa00545e2405f8802009c296805e80c33f3467b4035802a0014006800304060a3c029803500e2347202ec1810b66123a02ac015064601d4015805900aa01c415b405580ba0014006803d00c2154c2ea858f00a901860068cd880ab016402a802a80bb0164029841b001a103c6614059802a0a3a01ac053001a330a015c005001a000c1018015807a00141b6800d800a005401c800d17b5008e1d981b3029a03b40bd808d1d9500560028015007a24ac01a800d005612dc011402b8056003465740239aee02f40114035801a35a2015c005007a00cc00ac0531a46003600a805d0046001401c803d004e08bc01a8401008224ac1f580331cae2f845cf80210a7e3ef47a8813b001a1b1c5f487070426005c06b824f088600aa01ac005007200d400ac0610046014c02e8005007a009c0268015080201041f58e57004209047de8f5103161b1c383801701ae110c897824f234a00ae200804100c60faa00ac02300c2014c1138059040600542c98d2700c201641018023007a014c11390870d821d4c85483f3002a15ec002805d0b261b1c38386bf02761b146ec80c300d2080429c853f0562106c3658da90f86057437986fb03a600ac196806b004e01341da806f09a2241c314833d0c16148c2858ffd01b606948978f87049e073c2c48a0080df09f40269045088e11f4241846b0a8e00848978f871e6e072c12f825b05de07d418d40699a7213d4697406180c2008c20d805d000a00f401385070802010449583eb1cae32d401082411f7a14fc7a88edd0d82093c3a984a701ae005c6c4844300c7169c70b846080c3001401e80590067100402082c107d6395c279803280b3001401e82dd00a60174690402b8046001401c803d00561004020892b05820fac72b84f300c2018c59f803300de2edc5cf8069096e0162037c0630046001401e802b12561004160804107d6395c279803300c2106c6818069800a00f4495820f1959018e2c780610046091403440618056001401e892b007201745f08005007a008c015892b08020b0402083eb1cae13cc019805d167e106c005806b004e092c0df8cb500423ef429f8edd0d82035c1278753094e36242d381ac80bb0a5c0114033808210040138ed1037e01ba015c023000a00e401e850700a600cc0158bb1178608bc16e820303a6083c02cc4091bc100ae011803300a6141c002806b007a009c117824b005615ec2c9806119f2278c02e851305ba101410080210d8a14fc10181d31dba1bcc09d805923110186011841b007a001410784a104060b7469c80611a5d00ce2c780530a0e33cc1228022805708bc12588170b4e19040fe881a80472d94002803d004601ac024828e8047001403f802300d600e401e80270056100402082c107d6002c72b84f316be3d4406b801707ce110c0198b1f15c608a420d853f04ce2dec08183b504de39643dd82eb067a017e1878e3a8067001401c8adf0b1e106c58d83dd0b0900ae0028023005600e4031847b0066017c56d4033883606ea011c00500fe01ac01e80270046100402082c107d63b440058c371cae36ac18e83f88047001401c8adf006602245af800500fe018c1d9806b0836020c4c48b49078e00dc0118afb1fc606ca019cb63000a00cc01c834500c606ea044cb5f000a01fc03183b300d600e4049898915c62d2420d83c7006e008c0488afa804708a401186af161e0e748668313011213f2049c00500722b7c041c41b010606ea048c14d03660e1c0bd808d8026031a041c07f076600142548b43037206f4584834d15ed017e20a805e80ff2d9403f802b007a092c002806b004e023402484050402169410180d9010614e431a809300a60f84048809709a214ec84a868d1139025e29f8635027a0b542a786f10f1201646f291790545024631a813d000a21c44518155012213440e2904501662382048c635027a0014035803d004e0b540e686f10626016480a9095067902360348005007201fc0158b5f007a0234020840107d6009c72b8f5107ce035c125806b0c6a2c6c09e80970c82131447b8091015d025e20080410016169c732826f04d61eec71d80f1061e055428b8b62812703640e98641098a24842c984e48123163c58d8adf0836175a046c0050072080c06c808300a62b6c5a4841b0b1e175a041c053166901fe0028027051e10040208ed107d6395c7a8806f802e02641f340618b4e0efc32a84bf017d00f6029803d1a3a014c030806e80e3165c11d801480c3014c01e8061000a01c401c807f0832000c180820280ff162c2c08cca80e300f403080050072001400181d3053a2c92037c03d1a49018601e83ed007a0c8c029803d177a014c01e82cd168501767de8b3480b30e441d583bb03d100f601e80050802010400580270006371c0358e2f186e38541718e571dc61e6c627904480ab08bc00a403d807a015400280410802009c72b856707d501560748004807b0014200804107d6117472b80271ea23b4426580f9014e411200ad0870d821d4c25b84350812102c00a402b891a2d7a00ac005004e) (q (ReplayFast.packedGroup 6 0x1c02e80450302021413a8017004600b40c183270f6e1dfc7488005080e172c407835d1d2d00b60268009014a016c24c8070804700cc02280070302021402e8e7102321ef40688299023a00b401180330c16060c7a2402d8066001c0228181010a01743de80d10532046c02b827304ea39c408c804b167613142d1869b019a0d6c1e082fd005a055470880290175015e1af8748809700cc003805d008a1ef40688299023a19540114045806600040c08d9480873d94890403f809a022a01bc22f009500be06e802e8043165461e4007806600047cf80131f02008474480371a66001a010cd331f02005c7448fa1007e02e40108056807f3e047448f9f220e3e840218045001e004c1758d9701ce00fa02bc07700d228e404d80b3025e1654025c53f22e500fe06a8022807b002c015812f016900de1b2802380de028400a85950142002c015862d0045005e00b804a805b15dc21d4023845e0ef470040038046000a013c0eb00460232012c04d01ed008e01c803280130104004800b00f200ac01f818d01ae008c3628dd90d8e1c1c01b8025088e028476a8033010e0242012c037088e00ac03c80b51fa211b41c6801f00ad008e0138fd110b900260058041006600e400480178442008a004c02d09520104019803b004a393401b84470072005c05e8001005600540d580a1015a04ec8438a9b20a61afc362806f016a36a46ec865508da120431484a502ae043c18984992282017c74684eb001100b60208033006e111c00b80bd005a414c01e80bf018211b4815403d808200dc0c680330076009472683cd01a500b60208037088e00ac2128090804f01cc843801f0111005e0208017006e111c01640178002063403e84c50caa00cc013803b007200dc196824d012a00f42f5868f1be611d407f82950ae205447a880cb0156005a01ec03300720cb4126803d00ca195401d9117031a009c01b8075089a027c0a882bb10d202c484a8f0f1e2602ac1ca886f08c6019c71d82f500c20f4c281409f80760a6c14a85571d2e17247b440958076445c0138039065a0f046308305079a019a03ec001006600ec88b818d004e00e4196807d07823184705407d831a00cc0008039006e0cb404a86410bd637cc328847501fe2cec371803d049a0544297886900fa032a04ac18d006600e401b832d00ea027c196818d0dc600f412681510129027e1768294812b0aec434886b00fb02c40cd884480eb00cc01c8037065a06bc0aa803d049a0aea032c139027a027a01ec227046200f202bcfed0d86064c06d404b807a088c05b401d82820312000c001003900de00080330216009c01d801d00ae0f6402580c9006e019202bc03300721014024404b806600e4024c0150142002c24c805e807f00cc01c8014806f14ac80240358b3616340514033800200d2016c02b0142002c048824108490006000800a804708bc05140018142008c00080748047008c050401d806a00b401c8041003a00ac03a800b014214f402b8241001a00cc05e8037016a38640b6814900a601f43bf83c7083e1c247518090806f04bc236908d0d8e1afc3838da11b9a44740294033844e1a0402586c7016a1c1c01f402d801601d417c80148047002c011885b002a03947de4023804609f403b800b045e010429f8021231e00b436386bf0df61c1c36580d9042e017c0248053078e10846ea86a51ece055c08480f50169008e13e80770016009c1178021019e0034078803300be014c26a8421006e03ec010802b015a39bc340807300f202f409780ed004602d48e980950981033e29f802b001608bc13e8077210e03e409d86c70d7e1b140298e310e0e033c6ec80490426024402f824f09aa038c732806e81f71b1c71886fb068e104c28040f9806e10841e380211f7a138436386bf016a1c1c3658f3101eb0b0c35240e382d21044071404f82b2013c079c57b0b2a0562078c2dd000503ae001808c81d314fc1178e52812b03b40a38ead0b4e0efc0b7809501da09f403b8ca71d6a0aac12580e7829a3f52072c6c70e0e3ae2071c62d0b1a152206dc6db1e59036626a82290f21013e2c680608003109c13185fd045e000402740d782660312003c815000d001600284ae81ab001409840c7800a09ea062c0050a29030e002914e818300144e140bf800a286205ec00519f902e60028972816f00145ac40b5800a318a059c005144d02be0028b18815b001450840a9800a356a053c0051a2d02960028ca48147001466a40a1800a351204fc00516a502760028d4e8137001450a4099800a353204bc0051a95024e0028b54812300146a0408d800a2aba044c0051835020e0028af480ff00145ff4079800a306203ac0051a8d01c60028c8680df00146a4406b800a283a034c0051381018e0028c6480c30014669405f800a350a02dc005194501660028b4080ab00146884053800a343a020c005155500f60028b26806b00145e4402b800a34fa00ac005199900360028c9e80172d44002c00500b201a4015805500f2002c20b81668017001401a8d70800b00f403180051cae13cc020840107d6117400582c11256003402c805300d200d400180f5002a445c175805f0056015402d859d046607b415e84291afe341432a806080b7015402c8069005604ec25b800500c600f4495800d000603d4020840107d6) (ReplayFast.packedGroup 5 0x3001200640c68001006600940038017000a00f43f540078006063400c8009004a00cc26181ab0fe1000e0058003001a001c0078001002201ba007c00d10b6003c04e80990026013402a8199007600e2009c031000e025c0ab802d1b62018a007c00d001e00ec013803902ae00b4010885b1b6202d2007c003001a000442d800700c2011c007802300be0664029400f80260034003800f1cee1afc6d4802100be00d4127805700b6055c76680b4800700ac05080150c5a006c017823b153600a429f8002803700542ca8019003600fc057801f003a00da01fc62d002a165409b84b900120e6406f80430349006e31680150b2a001c42d801b095a119c48c803f0a7e448401e8789005a42cc02680588037001c0138093003603a201fc015016e024c2ca891c8047168c011403b80760102001c003002900d66f78014806700640614027800e009a018c019011100be00c80828053006403f402180f2006600c8053009200cc000400f8af6013c054857b001e018200cc00b002a00a40068009003200c41e381eb046641fc36386c30e0e1aec017805101c200d400080a1005601ac010813b00de004400280b5050a44bc7098f3709a6135c128808e806b00a40068009007e0052001c0030082006400380651ca500a60058029006a012c001804500ba0c5a01ac00300520174020803107b60c2c734803500f61ae201ac233004500a605080010052001c008803509a200ac00180410062001c7de86c51bb2005478183f300de024419c83d8806b000c020803503d6005201acfbd0d8e1bec0018041003226d2010cd991bd60082007c00f006901260078048809f003c0274065801e03ca008c00f00210186007815880bb003c06340338f7a00ca02dceff0065015e67b8032809b1edc019404b801e028a023c00f0b5d00560078014808b003c030403b807600ca01cc081006500b60b680328027011c019400f801e004c0038090802700b405a800d00660284005803900820064090806d0d8a376400780910002004c037823d0055004e01982711cc9003e019800b014200e40208019009a11bc0078013078e1074006812102e1004e0228052801f0004019804d08de09f403b800b014237a46ca8013001e055c117804b1b6202f405680791ba603bc073404d805a02d2025c12d062a21e40874045806641ac000402d806600040168045007201040508091001600340158fad0d8e1afc37d853f2166014c3de80d900bd00b6019816d1b2a0002011c0b701520ab40534017800e053c022800516e600ca002c00b0066))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24620 : (runProg 6 (evenMask 217) (s24620,get4 s24620 0) p24620).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h38 h44 h72 h82 h85 h98 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u104 := (R u102 (R u101 (R u98 Z1932 98) 101) 102)
  have u110 := (R u102 (R u101 (R u98 Z1936 98) 101) 102)
  have u118 := (R u102 (R u101 (R u98 Z1937 98) 101) 102)
  have u70 := (R u102 (R u101 (R u98 Z1938 98) 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s24620 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4766 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1034,Z6583,Z1034,Z1034⟩,⟨(R u98 Z1848 98),(R Z7196 u110 110),(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z5141,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1205,(R (R Z6772 u44 44) u108 108),Z1205,Z1205⟩,⟨(R Z2354 u38 38),Z7390,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3282⟩,⟨⟨Z618,Z5506,Z618,Z618⟩,⟨(R u91 Z1423 91),(R Z6920 u70 70),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2648,(R (R Z7713 u44 44) u108 108),Z2648,Z2648⟩,Z3509⟩,⟨⟨Z765,(R (R Z6080 u70 70) u110 110),Z765,Z765⟩,⟨(R u91 Z1584 91),(R Z7045 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2862,(R (R Z7832 u44 44) u108 108),Z2862,Z2862⟩,Z3789⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R Z4827 u8 8) u72 72),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u21 Z1098 21),(R (R Z6620 u104 104) u118 118),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1971 37),(R Z7270 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z3132 121)⟩,⟨⟨Z480,Z5323,Z480,Z480⟩,⟨(R Z1248 u72 72),(R Z6848 u104 104),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R Z2429 u103 103) u109 109),(R (R Z7462 u104 104) u110 110),(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,Z3315⟩,⟨⟨Z673,Z5848,Z673,Z673⟩,⟨Z1483,(R (R Z6943 u70 70) u118 118),Z1483,Z1483⟩,⟨Z2674,(R (R Z7778 u44 44) u108 108),Z2674,Z2674⟩,Z3578⟩,⟨⟨(R Z801 u8 8),(R (R Z6144 u44 44) u108 108),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1630,Z7080,Z1630,Z1630⟩,Z2881,Z3828⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4900 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u18 Z1114 18),(R (R Z6647 u44 44) u108 108),(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R u121 Z2100 121),Z7305,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R (R Z3208 u110 110) u118 118)⟩,⟨⟨Z512,Z5400,Z512,Z512⟩,⟨(R u18 Z1324 18),(R Z6869 u110 110),(R u18 Z1324 18),(R u18 Z1324 18)⟩,⟨(R (R (R Z2482 u104 104) u108 108) u110 110),(R Z7652 u104 104),(R (R (R Z2482 u104 104) u108 108) u110 110),(R (R (R Z2482 u104 104) u108 108) u110 110)⟩,Z3373⟩,⟨⟨Z689,Z5966,Z689,Z689⟩,⟨Z1510,(R (R Z7001 u70 70) u104 104),Z1510,Z1510⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R (R Z7798 u44 44) u104 104) u108 108),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3645⟩,⟨⟨(R u18 Z894 18),(R Z6262 u104 104),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1653,Z7140,Z1653,Z1653⟩,(R u121 Z2934 121),Z3874⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5085,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u21 Z1163 21),(R Z6727 u70 70),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R Z2219 u108 108),Z7369,(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3260⟩,⟨⟨Z582,Z5441,Z582,Z582⟩,⟨(R u91 Z1385 91),(R (R Z6895 u70 70) u110 110),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2600,(R (R Z7671 u44 44) u108 108),Z2600,Z2600⟩,Z3437⟩,⟨⟨Z735,(R Z6030 u70 70),Z735,Z735⟩,⟨Z1546,(R (R (R Z7017 u44 44) u70 70) u108 108),Z1546,Z1546⟩,⟨Z2827,(R (R Z7816 u104 104) u118 118),Z2827,Z2827⟩,Z3719⟩,⟨⟨(R u91 Z979 91),Z6498,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1787,(R Z7159 u110 110),Z1787,Z1787⟩,(R u121 Z2973 121),Z4363⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4800 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1038 u82 82),Z6598,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u37 Z1879 37),Z7233,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z3089⟩,⟨⟨Z406,Z5178,Z406,Z406⟩,⟨Z1219,Z6777,Z1219,Z1219⟩,⟨Z2388,(R (R Z7427 u44 44) u108 108),Z2388,Z2388⟩,Z3299⟩,⟨⟨Z637,Z5594,Z637,Z637⟩,⟨(R u91 Z1427 91),(R (R (R Z6925 u44 44) u70 70) u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2652,(R (R Z7717 u44 44) u108 108),Z2652,Z2652⟩,Z3525⟩,⟨⟨Z773,(R Z6088 u70 70),Z773,Z773⟩,⟨(R u91 Z1592 91),Z7051,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2868,(R Z7839 u110 110),Z2868,Z2868⟩,Z3810⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4838 u8 8) u72 72),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u21 (R u18 Z1102 18) 21),(R (R (R Z6629 u44 44) u108 108) u110 110),(R u21 (R u18 Z1102 18) 21),(R u21 (R u18 Z1102 18) 21)⟩,⟨Z2016,(R (R (R Z7275 u44 44) u108 108) u118 118),Z2016,Z2016⟩,Z3158⟩,⟨⟨Z491,Z5340,Z491,Z491⟩,⟨(R Z1252 u72 72),(R Z6853 u118 118),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2435,(R (R (R Z7468 u44 44) u108 108) u110 110),Z2435,Z2435⟩,Z3322⟩,⟨⟨Z677,Z5863,Z677,Z677⟩,⟨Z1496,(R (R (R Z6975 u44 44) u70 70) u108 108),Z1496,Z1496⟩,⟨Z2682,(R Z7782 u110 110),Z2682,Z2682⟩,Z3593⟩,⟨⟨Z806,Z6186,Z806,Z806⟩,⟨Z1640,(R (R Z7111 u44 44) u108 108),Z1640,Z1640⟩,Z2903,Z3839⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4920,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u118 118),(R Z6658 u110 110),(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,⟨(R (R Z2141 u34 34) u44 44),(R Z7337 u110 110),(R (R Z2141 u34 34) u44 44),(R (R Z2141 u34 34) u44 44)⟩,Z3219⟩,⟨⟨(R u91 Z544 91),Z5405,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1354 u82 82),Z6876,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R u57 Z2499 57),Z7656,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3380⟩,⟨⟨Z700,(R Z5998 u104 104),Z700,Z700⟩,⟨Z1514,(R Z7005 u70 70),Z1514,Z1514⟩,⟨(R Z2774 u38 38),(R (R (R Z7802 u44 44) u104 104) u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3663⟩,⟨⟨(R u18 (R Z906 u17 17) 18),Z6274,(R u18 (R Z906 u17 17) 18),(R u18 (R Z906 u17 17) 18)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u121 Z2939 121),Z3881⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5091,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1180,(R (R Z6741 u44 44) u108 108),Z1180,Z1180⟩,⟨(R u37 Z2281 37),(R Z7373 u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3266⟩,⟨⟨Z593,Z5461,Z593,Z593⟩,⟨(R u91 Z1390 91),(R Z6900 u70 70),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2618,Z7678,Z2618,Z2618⟩,Z3447⟩,⟨⟨Z750,(R Z6054 u70 70),Z750,Z750⟩,⟨Z1550,(R (R (R Z7021 u44 44) u70 70) u108 108),Z1550,Z1550⟩,⟨Z2837,(R (R (R (R Z7820 u44 44) u108 108) u110 110) u118 118),Z2837,Z2837⟩,Z3746⟩,⟨⟨(R u18 Z992 18),(R (R Z6507 u44 44) u108 108),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R (R Z1812 u97 97) u103 103),Z7169,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u121 Z2977 121),Z4659⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4806 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),(R (R (R Z6604 u44 44) u104 104) u108 108),(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u37 Z1885 37),(R Z7242 u110 110),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z3103 u108 108)⟩,⟨⟨Z429,Z5303,Z429,Z429⟩,⟨(R Z1225 u8 8),Z6789,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2398,(R (R Z7437 u44 44) u108 108),Z2398,Z2398⟩,Z3305⟩,⟨⟨(R Z643 u5 5),Z5648,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1446,(R (R Z6929 u70 70) u118 118),Z1446,Z1446⟩,⟨Z2659,(R (R Z7770 u104 104) u110 110),Z2659,Z2659⟩,Z3550⟩,⟨⟨Z781,(R Z6098 u70 70),Z781,Z781⟩,⟨Z1606,(R (R Z7061 u44 44) u108 108),Z1606,Z1606⟩,⟨Z2872,(R Z7849 u118 118),Z2872,Z2872⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4876 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u18 Z1106 18),(R (R Z6634 u44 44) u108 108),(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R (R Z2033 u8 8) u38 38),Z7288,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,Z3174⟩,⟨⟨Z501,Z5352,Z501,Z501⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6859 u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2443,(R (R Z7472 u44 44) u108 108),Z2443,Z2443⟩,Z3337⟩,⟨⟨Z681,Z5872,Z681,Z681⟩,⟨Z1502,(R (R Z6979 u70 70) u118 118),Z1502,Z1502⟩,⟨Z2692,(R Z7788 u118 118),Z2692,Z2692⟩,Z3613⟩,⟨⟨Z822,Z6214,Z822,Z822⟩,⟨Z1645,Z7119,Z1645,Z1645⟩,(R u57 Z2915 57),Z3858⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5073,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u21 Z1149 21),Z6688,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2170,(R (R Z7346 u44 44) u108 108),Z2170,Z2170⟩,Z3239⟩,⟨⟨(R u91 Z554 91),Z5415,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1363 27),(R Z6884 u70 70),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2541,(R Z7662 u104 104),Z2541,Z2541⟩,Z3386⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z6010,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨Z1519,(R (R (R (R Z7009 u44 44) u70 70) u104 104) u108 108),Z1519,Z1519⟩,⟨(R Z2779 u38 38),(R (R Z7806 u104 104) u110 110),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3689⟩,⟨⟨(R u27 Z945 27),(R Z6338 u118 118),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u102 (R u98 Z1751 98) 102),(R Z7150 u104 104),(R u102 (R u98 Z1751 98) 102),(R u102 (R u98 Z1751 98) 102)⟩,(R u121 Z2943 121),(R (R Z4007 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z5100,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1184,Z6753,Z1184,Z1184⟩,⟨Z2330,(R (R Z7378 u44 44) u108 108),Z2330,Z2330⟩,Z3270⟩,⟨⟨Z605,Z5468,Z605,Z605⟩,⟨(R u27 Z1397 27),(R Z6906 u70 70),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2630,(R Z7685 u118 118),Z2630,Z2630⟩,Z3470⟩,⟨⟨Z754,(R Z6068 u70 70),Z754,Z754⟩,⟨(R u27 Z1558 27),(R (R Z7025 u70 70) u110 110),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2853 u103 103) u117 117),(R (R (R Z7824 u44 44) u108 108) u118 118),(R (R Z2853 u103 103) u117 117),(R (R Z2853 u103 103) u117 117)⟩,Z3752⟩,⟨⟨(R u18 Z1005 18),Z6526,(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R (R Z1817 u97 97) u103 103),Z7176,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u121 Z2982 121),(R (R Z4744 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4810 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),(R (R Z6608 u104 104) u110 110),(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨(R u37 Z1961 37),(R (R (R Z7265 u44 44) u104 104) u108 108),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u65 Z450 65),Z5316,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1232,(R (R Z6822 u44 44) u108 108),Z1232,Z1232⟩,⟨Z2407,(R (R Z7454 u44 44) u108 108),Z2407,Z2407⟩,Z3311⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5747,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u21 Z1467 21),(R (R Z6938 u70 70) u104 104),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2665,(R Z7774 u104 104),Z2665,Z2665⟩,Z3572⟩,⟨⟨Z793,Z6134,Z793,Z793⟩,⟨Z1626,Z7071,Z1626,Z1626⟩,Z2876,Z3822⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4888 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1110,(R (R (R Z6642 u44 44) u108 108) u118 118),Z1110,Z1110⟩,⟨(R u57 Z2067 57),(R Z7299 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3188⟩,⟨⟨Z508,Z5362,Z508,Z508⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6865 u44 44) u108 108),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2451,Z7481,Z2451,Z2451⟩,Z3352⟩,⟨⟨Z685,(R Z5922 u104 104),Z685,Z685⟩,⟨Z1506,(R (R Z6986 u70 70) u110 110),Z1506,Z1506⟩,⟨Z2698,Z7793,Z2698,Z2698⟩,Z3619⟩,⟨⟨(R Z827 u72 72),Z6246,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1649,Z7126,Z1649,Z1649⟩,(R u121 Z2930 121),Z3863⟩⟩,⟨⟨⟨(R Z167 u8 8),Z5078,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1158,(R Z6722 u70 70),Z1158,Z1158⟩,⟨(R Z2194 u44 44),(R Z7364 u110 110),(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3247⟩,⟨⟨Z560,Z5431,Z560,Z560⟩,⟨(R u91 Z1380 91),(R Z6890 u70 70),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u98 Z2570 98),(R (R (R Z7667 u44 44) u108 108) u110 110),(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3403⟩,⟨⟨Z726,Z6021,Z726,Z726⟩,⟨Z1526,(R (R (R Z7013 u70 70) u104 104) u118 118),Z1526,Z1526⟩,⟨Z2811,(R Z7810 u104 104),Z2811,Z2811⟩,Z3696⟩,⟨⟨(R u91 Z970 91),(R Z6470 u110 110),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R (R Z7154 u44 44) u108 108),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,(R u57 Z2951 57),Z4051⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z5125,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1196 u85 85),Z6762,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2345,(R (R Z7382 u44 44) u108 108),Z2345,Z2345⟩,Z3274⟩,⟨⟨(R Z614 u108 108),Z5494,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1401 27),(R (R Z6911 u70 70) u110 110),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2644,Z7701,Z2644,Z2644⟩,Z3491⟩,⟨⟨Z759,(R (R (R Z6074 u44 44) u70 70) u108 108),Z759,Z759⟩,⟨(R u27 Z1566 27),(R Z7032 u70 70),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2858 u103 103) u117 117),(R (R Z7828 u44 44) u108 108),(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩,Z3760⟩,⟨⟨Z1022,(R (R Z6574 u44 44) u108 108),Z1022,Z1022⟩,⟨Z1828,(R Z7182 u110 110),Z1828,Z1828⟩,(R u57 (R u27 Z3014 27) 57),(R (R Z4756 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4784 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1035,Z6586,Z1035,Z1035⟩,⟨Z1854,Z7200,Z1854,Z1854⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z5144,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1206,(R Z6773 u110 110),Z1206,Z1206⟩,⟨(R Z2355 u38 38),Z7393,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3291⟩,⟨⟨Z628,Z5507,Z628,Z628⟩,⟨(R u91 Z1424 91),(R Z6921 u70 70),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2649,(R (R Z7714 u44 44) u108 108),Z2649,Z2649⟩,Z3517⟩,⟨⟨Z768,(R Z6085 u70 70),Z768,Z768⟩,⟨(R u91 Z1586 91),(R (R Z7046 u44 44) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2863,(R Z7833 u110 110),Z2863,Z2863⟩,Z3792⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z4831 u8 8) u72 72),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u21 Z1099 21),(R Z6622 u104 104),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1972 37),(R (R (R Z7272 u44 44) u108 108) u110 110),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z3138 121)⟩,⟨⟨Z481,Z5325,Z481,Z481⟩,⟨Z1249,(R (R Z6849 u44 44) u108 108),Z1249,Z1249⟩,⟨(R (R Z2430 u103 103) u109 109),(R Z7464 u104 104),(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,Z3316⟩,⟨⟨Z674,Z5853,Z674,Z674⟩,⟨Z1489,(R Z6971 u70 70),Z1489,Z1489⟩,⟨Z2675,(R (R (R Z7779 u44 44) u108 108) u118 118),Z2675,Z2675⟩,Z3579⟩,⟨⟨(R Z802 u8 8),(R Z6146 u110 110),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1631,Z7081,Z1631,Z1631⟩,Z2890,Z3830⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4902 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1115,(R (R Z6648 u44 44) u108 108),Z1115,Z1115⟩,⟨(R u121 Z2106 121),Z7334,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R (R Z3209 u110 110) u118 118)⟩,⟨⟨(R u27 Z518 27),Z5401,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u18 Z1327 18),(R Z6870 u110 110),(R u18 Z1327 18),(R u18 Z1327 18)⟩,⟨(R (R (R Z2483 u104 104) u108 108) u110 110),(R (R Z7653 u44 44) u108 108),(R (R (R Z2483 u104 104) u108 108) u110 110),(R (R (R Z2483 u104 104) u108 108) u110 110)⟩,Z3375⟩,⟨⟨Z690,Z5982,Z690,Z690⟩,⟨Z1511,(R (R (R Z7002 u44 44) u70 70) u108 108),Z1511,Z1511⟩,⟨Z2755,(R (R (R Z7799 u44 44) u104 104) u108 108),Z2755,Z2755⟩,Z3649⟩,⟨⟨(R u18 Z896 18),(R Z6264 u104 104),(R u18 Z896 18),(R u18 Z896 18)⟩,⟨Z1656,Z7141,Z1656,Z1656⟩,(R u121 Z2936 121),Z3875⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5086,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u21 Z1164 21),(R (R Z6728 u70 70) u118 118),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2220 u108 108),(R (R (R Z7370 u44 44) u104 104) u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3263⟩,⟨⟨Z586,Z5443,Z586,Z586⟩,⟨(R u91 Z1387 91),(R Z6897 u70 70),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2606,(R (R Z7672 u44 44) u108 108),Z2606,Z2606⟩,Z3441⟩,⟨⟨Z739,(R Z6032 u70 70),Z739,Z739⟩,⟨Z1547,(R (R (R Z7018 u44 44) u70 70) u108 108),Z1547,Z1547⟩,⟨Z2829,(R Z7817 u104 104),Z2829,Z2829⟩,Z3722⟩,⟨⟨(R u91 Z980 91),Z6500,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1788,(R (R Z7160 u110 110) u118 118),Z1788,Z1788⟩,(R u121 Z2974 121),Z4515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4801 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1039 u82 82),(R (R (R Z6601 u44 44) u104 104) u108 108),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u37 Z1880 37),(R Z7235 u118 118),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z3096⟩,⟨⟨(R u1 Z411 1),Z5187,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1222 u8 8),Z6784,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2389,(R Z7428 u110 110),Z2389,Z2389⟩,Z3301⟩,⟨⟨(R Z639 u5 5),Z5596,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1428 91),(R (R Z6926 u70 70) u110 110),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2654,(R (R Z7720 u110 110) u118 118),Z2654,Z2654⟩,Z3539⟩,⟨⟨Z775,(R Z6093 u70 70),Z775,Z775⟩,⟨(R u91 Z1596 91),Z7056,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2869,(R (R Z7840 u110 110) u118 118),Z2869,Z2869⟩,Z3811⟩⟩,⟨⟨⟨Z88,(R (R Z4852 u8 8) u72 72),Z88,Z88⟩,⟨(R u21 Z1103 21),(R (R (R Z6630 u44 44) u108 108) u110 110),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z2019,(R (R Z7276 u44 44) u108 108),Z2019,Z2019⟩,Z3166⟩,⟨⟨Z495,Z5341,Z495,Z495⟩,⟨(R Z1253 u72 72),(R (R (R Z6856 u44 44) u104 104) u108 108),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2437,(R (R Z7469 u44 44) u108 108),Z2437,Z2437⟩,Z3325⟩,⟨⟨Z678,Z5869,Z678,Z678⟩,⟨(R Z1499 u85 85),(R (R Z6976 u70 70) u110 110),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2686,(R (R Z7784 u110 110) u118 118),Z2686,Z2686⟩,Z3596⟩,⟨⟨Z809,(R Z6202 u104 104),Z809,Z809⟩,⟨Z1641,(R Z7112 u110 110),Z1641,Z1641⟩,(R (R Z2908 u104 104) u118 118),Z3841⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4933,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R (R Z1146 u70 70) u82 82) u85 85) u118 118),(R (R Z6664 u110 110) u118 118),(R (R (R (R Z1146 u70 70) u82 82) u85 85) u118 118),(R (R (R (R Z1146 u70 70) u82 82) u85 85) u118 118)⟩,⟨(R u98 Z2152 98),Z7338,(R u98 Z2152 98),(R u98 Z2152 98)⟩,Z3232⟩,⟨⟨(R u91 Z546 91),Z5408,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1355 u82 82),(R Z6878 u118 118),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u121 Z2516 121),(R Z7657 u118 118),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3382⟩,⟨⟨Z703,(R (R Z6002 u44 44) u108 108),Z703,Z703⟩,⟨Z1516,(R (R Z7006 u70 70) u118 118),Z1516,Z1516⟩,⟨(R Z2776 u38 38),(R (R Z7803 u104 104) u110 110),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3666⟩,⟨⟨(R u18 (R Z908 u17 17) 18),(R Z6282 u118 118),(R u18 (R Z908 u17 17) 18),(R u18 (R Z908 u17 17) 18)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z7146 u104 104) u110 110),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u121 Z2940 121),Z3883⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5095,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1181,Z6744,Z1181,Z1181⟩,⟨(R u37 Z2284 37),(R (R Z7374 u104 104) u118 118),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3267⟩,⟨⟨Z596,Z5462,Z596,Z596⟩,⟨(R u91 Z1393 91),(R Z6901 u70 70),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2621,(R Z7679 u118 118),Z2621,Z2621⟩,Z3449⟩,⟨⟨Z751,(R Z6055 u70 70),Z751,Z751⟩,⟨Z1552,(R (R Z7022 u70 70) u110 110),Z1552,Z1552⟩,⟨Z2839,(R (R (R Z7821 u44 44) u108 108) u110 110),Z2839,Z2839⟩,Z3747⟩,⟨⟨(R u18 Z1001 18),(R (R Z6508 u44 44) u108 108),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z7170 u118 118),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u121 Z2978 121),(R (R Z4733 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4807 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),(R (R Z6605 u104 104) u110 110),(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z7258 u44 44) u108 108),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z3105⟩,⟨⟨(R u65 Z434 65),Z5313,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1227 u8 8),(R Z6790 u118 118),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2403,(R Z7438 u110 110),Z2403,Z2403⟩,Z3307⟩,⟨⟨(R Z665 u69 69),Z5659,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1447,(R Z6934 u70 70),Z1447,Z1447⟩,⟨Z2660,(R Z7771 u104 104),Z2660,Z2660⟩,Z3551⟩,⟨⟨Z784,Z6108,Z784,Z784⟩,⟨Z1608,Z7064,Z1608,Z1608⟩,⟨Z2873,(R Z7850 u118 118),Z2873,Z2873⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4884 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u18 Z1107 18),(R (R Z6638 u44 44) u108 108),(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R (R Z2034 u8 8) u38 38),Z7289,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,Z3175⟩,⟨⟨Z504,Z5356,Z504,Z504⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6860 u104 104) u118 118),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2444,(R (R Z7473 u44 44) u108 108),Z2444,Z2444⟩,Z3339⟩,⟨⟨Z682,(R Z5879 u70 70),Z682,Z682⟩,⟨Z1503,(R Z6980 u70 70),Z1503,Z1503⟩,⟨Z2695,Z7789,Z2695,Z2695⟩,Z3614⟩,⟨⟨(R Z824 u72 72),(R Z6222 u118 118),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1646,(R (R Z7121 u44 44) u108 108),Z1646,Z1646⟩,(R u57 Z2924 57),Z3859⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5075,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u21 Z1150 21),Z6694,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨Z2181,(R Z7347 u110 110),Z2181,Z2181⟩,Z3240⟩,⟨⟨(R u91 Z555 91),Z5416,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1377 27),(R Z6885 u70 70),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u18 Z2548 18),(R Z7663 u104 104),(R u18 Z2548 18),(R u18 Z2548 18)⟩,Z3388⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z6014,(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨Z1520,(R (R (R Z7010 u70 70) u104 104) u110 110),Z1520,Z1520⟩,⟨Z2806,(R (R Z7807 u104 104) u110 110),Z2806,Z2806⟩,Z3690⟩,⟨⟨(R u27 Z954 27),Z6458,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u98 Z1752 98),(R Z7151 u104 104),(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R u121 Z2944 121),(R (R Z4023 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z5101,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1193,(R (R Z6757 u44 44) u108 108),Z1193,Z1193⟩,⟨Z2332,(R (R Z7379 u44 44) u108 108),Z2332,Z2332⟩,Z3271⟩,⟨⟨Z608,Z5488,Z608,Z608⟩,⟨(R u27 Z1398 27),(R Z6908 u70 70),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2632,(R (R Z7698 u44 44) u108 108),Z2632,Z2632⟩,Z3472⟩,⟨⟨Z755,(R (R Z6070 u70 70) u104 104),Z755,Z755⟩,⟨(R u27 Z1559 27),(R Z7027 u70 70),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2855 u103 103) u117 117),(R (R Z7825 u44 44) u108 108),(R (R Z2855 u103 103) u117 117),(R (R Z2855 u103 103) u117 117)⟩,Z3754⟩,⟨⟨Z1008,(R Z6569 u104 104),Z1008,Z1008⟩,⟨Z1818,Z7177,Z1818,Z1818⟩,Z2999,(R (R Z4751 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4811 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1095,(R Z6610 u104 104),Z1095,Z1095⟩,⟨(R u37 Z1962 37),(R (R Z7266 u104 104) u110 110),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z3117 57)⟩,⟨⟨Z455,Z5317,Z455,Z455⟩,⟨Z1234,Z6830,Z1234,Z1234⟩,⟨Z2414,(R Z7455 u110 110),Z2414,Z2414⟩,Z3312⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5748,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1470,(R (R (R Z6939 u44 44) u70 70) u108 108),Z1470,Z1470⟩,⟨Z2666,(R Z7775 u104 104),Z2666,Z2666⟩,Z3574⟩,⟨⟨Z796,(R Z6138 u104 104),Z796,Z796⟩,⟨Z1627,(R (R Z7075 u44 44) u108 108),Z1627,Z1627⟩,Z2877,Z3823⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4894 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1111,(R (R (R Z6643 u44 44) u108 108) u118 118),Z1111,Z1111⟩,⟨(R u57 Z2076 57),(R (R Z7300 u44 44) u108 108),(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z3197⟩,⟨⟨Z509,Z5370,Z509,Z509⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R (R Z6866 u44 44) u108 108) u118 118),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2455,(R (R Z7636 u44 44) u108 108),Z2455,Z2455⟩,Z3353⟩,⟨⟨Z686,(R Z5954 u70 70),Z686,Z686⟩,⟨Z1507,(R Z6987 u70 70),Z1507,Z1507⟩,⟨Z2699,(R Z7794 u118 118),Z2699,Z2699⟩,Z3620⟩,⟨⟨(R Z828 u72 72),Z6250,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1650,(R Z7137 u104 104),Z1650,Z1650⟩,(R u121 Z2931 121),Z3866⟩⟩,⟨⟨⟨Z175,Z5082,Z175,Z175⟩,⟨(R u21 Z1160 21),(R (R Z6723 u70 70) u104 104),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2207,Z7365,Z2207,Z2207⟩,Z3251⟩,⟨⟨Z565,Z5432,Z565,Z565⟩,⟨(R u91 Z1381 91),(R Z6892 u70 70),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u98 Z2581 98),(R (R Z7668 u44 44) u108 108),(R u98 Z2581 98),(R u98 Z2581 98)⟩,Z3415⟩,⟨⟨Z728,Z6022,Z728,Z728⟩,⟨Z1529,(R (R Z7014 u70 70) u104 104),Z1529,Z1529⟩,⟨Z2813,(R (R Z7812 u104 104) u118 118),Z2813,Z2813⟩,Z3707⟩,⟨⟨(R u91 Z971 91),Z6474,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1765,(R (R (R Z7155 u44 44) u108 108) u118 118),Z1765,Z1765⟩,(R u57 Z2953 57),Z4271⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z5127,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1199,Z6764,Z1199,Z1199⟩,⟨(R Z2350 u38 38),(R Z7383 u110 110),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3277⟩,⟨⟨(R Z615 u108 108),Z5496,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1402 27),(R Z6913 u70 70),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2645,(R Z7702 u118 118),Z2645,Z2645⟩,Z3495⟩,⟨⟨Z760,(R (R (R Z6075 u44 44) u70 70) u108 108),Z760,Z760⟩,⟨(R u27 Z1570 27),(R Z7033 u70 70),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2859,(R (R Z7829 u44 44) u108 108),Z2859,Z2859⟩,Z3763⟩,⟨⟨Z1025,(R Z6577 u110 110),Z1025,Z1025⟩,⟨Z1837,Z7184,Z1837,Z1837⟩,(R u57 (R u27 Z3015 27) 57),(R (R Z4757 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4795 u8 8) u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1036 u82 82),(R Z6590 u118 118),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u98 Z1860 98),(R Z7230 u104 104),(R u98 Z1860 98),(R u98 Z1860 98)⟩,Z3074⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z5153,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1208,Z6774,Z1208,Z1208⟩,⟨Z2382,Z7394,Z2382,Z2382⟩,Z3292⟩,⟨⟨Z630,Z5508,Z630,Z630⟩,⟨(R u91 Z1425 91),(R Z6923 u70 70),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2650,(R (R (R Z7715 u44 44) u108 108) u118 118),Z2650,Z2650⟩,Z3519⟩,⟨⟨Z770,(R Z6086 u70 70),Z770,Z770⟩,⟨(R u91 Z1590 91),Z7049,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2865,(R Z7835 u110 110),Z2865,Z2865⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4836 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 (R u18 Z1100 18) 21),(R Z6624 u104 104),(R u21 (R u18 Z1100 18) 21),(R u21 (R u18 Z1100 18) 21)⟩,⟨(R u37 Z1973 37),(R (R Z7273 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z3144 121)⟩,⟨⟨Z488,Z5326,Z488,Z488⟩,⟨(R Z1250 u72 72),(R Z6850 u110 110),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R (R Z2432 u103 103) u109 109),(R (R Z7465 u104 104) u118 118),(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,Z3317⟩,⟨⟨Z675,Z5854,Z675,Z675⟩,⟨(R Z1494 u85 85),(R Z6973 u70 70),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2677,(R (R Z7780 u44 44) u108 108),Z2677,Z2677⟩,Z3589⟩,⟨⟨(R Z803 u8 8),Z6162,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1632,Z7109,Z1632,Z1632⟩,Z2892,Z3835⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4906,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R Z6650 u44 44) u108 108),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R (R Z2112 u97 97) u109 109),(R Z7335 u104 104),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,(R (R Z3210 u110 110) u118 118)⟩,⟨⟨(R u27 Z522 27),Z5403,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1330,Z6874,Z1330,Z1330⟩,⟨(R (R (R Z2487 u104 104) u108 108) u110 110),(R Z7654 u110 110),(R (R (R Z2487 u104 104) u108 108) u110 110),(R (R (R Z2487 u104 104) u108 108) u110 110)⟩,Z3376⟩,⟨⟨Z691,Z5986,Z691,Z691⟩,⟨Z1512,(R (R Z7003 u70 70) u110 110),Z1512,Z1512⟩,⟨Z2762,(R (R (R (R Z7800 u44 44) u104 104) u108 108) u118 118),Z2762,Z2762⟩,Z3660⟩,⟨⟨(R u18 Z898 18),(R (R Z6266 u44 44) u108 108),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z1658,(R Z7142 u118 118),Z1658,Z1658⟩,(R u121 Z2937 121),Z3879⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5089,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1168,(R Z6729 u70 70),Z1168,Z1168⟩,⟨(R Z2221 u108 108),(R (R Z7371 u104 104) u110 110),(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3264⟩,⟨⟨(R Z588 u44 44),Z5452,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1388 91),(R (R Z6898 u70 70) u118 118),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2613,(R Z7673 u110 110),Z2613,Z2613⟩,Z3443⟩,⟨⟨Z742,(R Z6038 u70 70),Z742,Z742⟩,⟨Z1548,(R (R (R (R Z7019 u44 44) u70 70) u108 108) u118 118),Z1548,Z1548⟩,⟨Z2830,(R (R (R Z7818 u44 44) u108 108) u110 110),Z2830,Z2830⟩,Z3724⟩,⟨⟨(R u91 Z982 91),(R (R Z6505 u44 44) u108 108),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1791,Z7165,Z1791,Z1791⟩,(R u121 Z2975 121),Z4527⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R (R Z4802 u8 8) u72 72),(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨Z1040,(R (R (R Z6602 u44 44) u104 104) u108 108),Z1040,Z1040⟩,⟨(R u37 Z1882 37),Z7236,(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z3100⟩,⟨⟨(R u1 Z417 1),Z5206,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1223,(R (R Z6786 u44 44) u108 108),Z1223,Z1223⟩,⟨Z2392,Z7429,Z2392,Z2392⟩,Z3302⟩,⟨⟨(R Z640 u5 5),Z5604,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1429 91),(R Z6927 u70 70),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2656,(R Z7727 u118 118),Z2656,Z2656⟩,Z3545⟩,⟨⟨Z777,(R Z6094 u70 70),Z777,Z777⟩,⟨(R u91 Z1597 91),Z7059,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2870,Z7844,Z2870,Z2870⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4857 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1104 21),(R (R (R Z6631 u44 44) u108 108) u110 110),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z2028,(R Z7282 u110 110),Z2028,Z2028⟩,Z3172⟩,⟨⟨Z498,Z5349,Z498,Z498⟩,⟨Z1254,(R (R Z6857 u104 104) u110 110),Z1254,Z1254⟩,⟨Z2438,(R (R Z7470 u44 44) u108 108),Z2438,Z2438⟩,Z3326⟩,⟨⟨Z679,Z5870,Z679,Z679⟩,⟨Z1500,(R Z6977 u70 70),Z1500,Z1500⟩,⟨Z2688,(R Z7785 u110 110),Z2688,Z2688⟩,Z3602⟩,⟨⟨Z810,(R (R Z6206 u44 44) u108 108),Z810,Z810⟩,⟨Z1642,Z7114,Z1642,Z1642⟩,(R (R Z2909 u104 104) u118 118),Z3849⟩⟩,⟨⟨⟨Z141,Z5008,Z141,Z141⟩,⟨(R (R (R Z1147 u70 70) u82 82) u118 118),(R Z6666 u110 110),(R (R (R Z1147 u70 70) u82 82) u118 118),(R (R (R Z1147 u70 70) u82 82) u118 118)⟩,⟨(R u98 Z2163 98),(R Z7340 u118 118),(R u98 Z2163 98),(R u98 Z2163 98)⟩,Z3233⟩,⟨⟨(R u91 Z548 91),Z5409,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1357 u82 82),(R Z6881 u118 118),(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R u121 Z2529 121),(R (R (R Z7660 u44 44) u104 104) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3384⟩,⟨⟨Z709,(R (R Z6004 u44 44) u108 108),Z709,Z709⟩,⟨Z1517,(R Z7007 u70 70),Z1517,Z1517⟩,⟨(R Z2777 u38 38),(R (R Z7804 u104 104) u110 110),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3668⟩,⟨⟨Z936,(R Z6318 u104 104),Z936,Z936⟩,⟨(R u102 (R u98 Z1749 98) 102),(R Z7147 u104 104),(R u102 (R u98 Z1749 98) 102),(R u102 (R u98 Z1749 98) 102)⟩,(R u121 Z2941 121),Z3885⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z5098,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1182,(R Z6745 u118 118),Z1182,Z1182⟩,⟨(R u37 Z2285 37),(R Z7376 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3268⟩,⟨⟨Z602,Z5463,Z602,Z602⟩,⟨(R u27 Z1395 27),(R Z6902 u70 70),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2623,(R Z7682 u118 118),Z2623,Z2623⟩,Z3463⟩,⟨⟨Z752,(R Z6058 u70 70),Z752,Z752⟩,⟨Z1553,(R (R Z7023 u70 70) u110 110),Z1553,Z1553⟩,⟨Z2841,(R (R (R Z7822 u44 44) u108 108) u110 110),Z2841,Z2841⟩,Z3749⟩,⟨⟨(R u18 Z1002 18),(R Z6510 u110 110),(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R (R Z1814 u97 97) u103 103),Z7172,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u121 Z2979 121),(R (R Z4735 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4808 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z6606 u104 104) u110 110),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1959 37),(R Z7259 u110 110),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u65 Z437 65),Z5314,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1228,Z6791,Z1228,Z1228⟩,⟨Z2404,(R Z7441 u118 118),Z2404,Z2404⟩,Z3308⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5703,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u21 Z1455 21),(R Z6935 u70 70),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2662,(R Z7772 u104 104),Z2662,Z2662⟩,Z3564⟩,⟨⟨Z787,Z6112,Z787,Z787⟩,⟨Z1620,Z7067,Z1620,Z1620⟩,Z2874,Z3818⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4885 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u18 Z1108 18),(R (R Z6640 u44 44) u108 108),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R (R Z2035 u8 8) u38 38),Z7296,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z3178⟩,⟨⟨Z506,Z5360,Z506,Z506⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z6863 u44 44) u108 108) u110 110),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2449,(R Z7475 u110 110),Z2449,Z2449⟩,Z3341⟩,⟨⟨Z683,Z5907,Z683,Z683⟩,⟨Z1504,(R Z6983 u70 70),Z1504,Z1504⟩,⟨Z2696,(R Z7791 u118 118),Z2696,Z2696⟩,Z3615⟩,⟨⟨(R Z825 u72 72),(R Z6224 u118 118),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1647,(R Z7122 u110 110),Z1647,Z1647⟩,(R u57 Z2926 57),Z3860⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5076,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u21 Z1151 21),Z6698,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2188,(R Z7362 u104 104),Z2188,Z2188⟩,Z3245⟩,⟨⟨(R u91 Z557 91),Z5417,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1378 91),(R Z6886 u70 70),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u18 Z2554 18),(R (R Z7664 u104 104) u118 118),(R u18 Z2554 18),(R u18 Z2554 18)⟩,Z3390⟩,⟨⟨(R (R Z723 u70 70) u110 110),Z6016,(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨Z1524,(R (R Z7011 u70 70) u104 104),Z1524,Z1524⟩,⟨Z2807,(R Z7808 u104 104),Z2807,Z2807⟩,Z3691⟩,⟨⟨(R u91 Z964 91),(R Z6462 u104 104),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u98 Z1754 98),(R (R (R Z7152 u44 44) u108 108) u110 110),(R u98 Z1754 98),(R u98 Z1754 98)⟩,(R u121 Z2945 121),(R (R Z4035 u8 8) u72 72)⟩⟩,⟨⟨⟨Z300,Z5115,Z300,Z300⟩,⟨Z1194,(R Z6758 u110 110),Z1194,Z1194⟩,⟨Z2333,(R (R (R Z7380 u44 44) u108 108) u118 118),Z2333,Z2333⟩,Z3272⟩,⟨⟨Z612,Z5490,Z612,Z612⟩,⟨(R u27 Z1399 27),(R (R Z6909 u70 70) u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2639,(R Z7699 u110 110),Z2639,Z2639⟩,Z3473⟩,⟨⟨Z757,(R (R Z6072 u70 70) u104 104),Z757,Z757⟩,⟨(R u27 Z1560 27),(R (R Z7028 u70 70) u118 118),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2856 u103 103) u117 117),(R (R Z7826 u44 44) u108 108),(R (R Z2856 u103 103) u117 117),(R (R Z2856 u103 103) u117 117)⟩,Z3756⟩,⟨⟨Z1014,(R Z6570 u104 104),Z1014,Z1014⟩,⟨Z1824,Z7179,Z1824,Z1824⟩,(R u57 (R u27 Z3003 27) 57),(R (R Z4753 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R Z4819 u8 8) u72 72),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u21 (R u18 Z1096 18) 21),(R Z6614 u104 104),(R u21 (R u18 Z1096 18) 21),(R u21 (R u18 Z1096 18) 21)⟩,⟨(R u37 Z1969 37),(R Z7267 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z3118 57)⟩,⟨⟨Z459,Z5320,Z459,Z459⟩,⟨Z1236,(R (R Z6832 u44 44) u108 108),Z1236,Z1236⟩,⟨Z2415,(R Z7458 u118 118),Z2415,Z2415⟩,Z3313⟩,⟨⟨Z671,Z5750,Z671,Z671⟩,⟨Z1476,(R (R Z6940 u70 70) u110 110),Z1476,Z1476⟩,⟨Z2667,(R (R (R Z7776 u44 44) u108 108) u110 110),Z2667,Z2667⟩,Z3575⟩,⟨⟨(R Z798 u8 8),(R (R Z6141 u44 44) u108 108),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1628,(R Z7076 u110 110),Z1628,Z1628⟩,Z2878,Z3824⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4898 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u18 Z1112 18),(R (R Z6645 u44 44) u108 108),(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨(R u57 Z2083 57),(R Z7301 u110 110),(R u57 Z2083 57),(R u57 Z2083 57)⟩,(R (R Z3205 u110 110) u118 118)⟩,⟨⟨Z510,Z5371,Z510,Z510⟩,⟨Z1307,(R (R Z6867 u44 44) u108 108),Z1307,Z1307⟩,⟨(R Z2460 u44 44),(R Z7640 u118 118),(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3359⟩,⟨⟨Z687,Z5958,Z687,Z687⟩,⟨Z1508,(R Z6988 u70 70),Z1508,Z1508⟩,⟨(R u37 Z2703 37),(R Z7795 u118 118),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3642⟩,⟨⟨(R Z829 u72 72),Z6257,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1651,(R (R Z7138 u44 44) u108 108),Z1651,Z1651⟩,(R u121 Z2932 121),Z3868⟩⟩,⟨⟨⟨Z181,Z5083,Z181,Z181⟩,⟨(R u21 Z1161 21),(R (R (R Z6724 u44 44) u70 70) u108 108),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2214,Z7366,Z2214,Z2214⟩,Z3257⟩,⟨⟨Z570,Z5433,Z570,Z570⟩,⟨(R u91 Z1383 91),(R (R Z6893 u70 70) u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2589 u82 82) u118 118),(R (R Z7669 u44 44) u108 108),(R (R Z2589 u82 82) u118 118),(R (R Z2589 u82 82) u118 118)⟩,Z3432⟩,⟨⟨Z729,Z6023,Z729,Z729⟩,⟨Z1534,(R (R Z7015 u70 70) u104 104),Z1534,Z1534⟩,⟨Z2814,(R Z7813 u104 104),Z2814,Z2814⟩,Z3716⟩,⟨⟨(R u91 Z973 91),Z6478,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1773,(R (R Z7156 u44 44) u108 108),Z1773,Z1773⟩,(R u57 Z2955 57),Z4303⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z5131,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1201,Z6768,Z1201,Z1201⟩,⟨(R Z2351 u38 38),(R (R Z7385 u110 110) u118 118),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3279⟩,⟨⟨(R Z616 u108 108),Z5499,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1421 91),(R Z6916 u70 70),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2646,(R (R (R Z7705 u44 44) u104 104) u108 108),Z2646,Z2646⟩,Z3496⟩,⟨⟨Z761,(R (R (R Z6076 u44 44) u70 70) u108 108),Z761,Z761⟩,⟨(R u27 Z1571 27),(R (R Z7034 u70 70) u118 118),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2860,(R (R (R Z7830 u44 44) u108 108) u118 118),Z2860,Z2860⟩,Z3786⟩,⟨⟨Z1032,(R Z6579 u110 110),Z1032,Z1032⟩,⟨(R (R Z1842 u34 34) u44 44),Z7191,(R (R Z1842 u34 34) u44 44),(R (R Z1842 u34 34) u44 44)⟩,(R u121 (R u91 Z3029 91) 121),(R (R Z4761 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4799 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1037 u82 82),(R Z6592 u118 118),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z7231 u44 44) u108 108),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R Z3077 u44 44)⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z5154,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1214,(R Z6776 u118 118),Z1214,Z1214⟩,⟨Z2383,(R Z7426 u104 104),Z2383,Z2383⟩,Z3293⟩,⟨⟨Z634,Z5587,Z634,Z634⟩,⟨(R u91 Z1426 91),(R (R Z6924 u70 70) u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2651,(R (R Z7716 u44 44) u108 108),Z2651,Z2651⟩,Z3524⟩,⟨⟨Z771,(R Z6087 u70 70),Z771,Z771⟩,⟨(R u91 Z1591 91),(R Z7050 u118 118),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2867,(R Z7838 u110 110),Z2867,Z2867⟩,Z3799⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z4837 u8 8) u72 72),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u21 (R u18 Z1101 18) 21),(R Z6626 u104 104),(R u21 (R u18 Z1101 18) 21),(R u21 (R u18 Z1101 18) 21)⟩,⟨(R u37 Z1974 37),(R (R Z7274 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R (R Z3155 u109 109) u117 117)⟩,⟨⟨Z489,Z5327,Z489,Z489⟩,⟨(R Z1251 u72 72),Z6851,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2434 u103 103) u109 109),(R Z7467 u104 104),(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,Z3319⟩,⟨⟨Z676,Z5857,Z676,Z676⟩,⟨(R Z1495 u85 85),(R (R Z6974 u70 70) u104 104),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2680,(R (R Z7781 u44 44) u108 108),Z2680,Z2680⟩,Z3591⟩,⟨⟨Z804,Z6164,Z804,Z804⟩,⟨Z1634,(R Z7110 u104 104),Z1634,Z1634⟩,Z2894,Z3837⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4917,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R (R Z1144 u70 70) u82 82) u85 85) u118 118),(R Z6654 u110 110),(R (R (R (R Z1144 u70 70) u82 82) u85 85) u118 118),(R (R (R (R Z1144 u70 70) u82 82) u85 85) u118 118)⟩,⟨Z2117,(R (R Z7336 u44 44) u108 108),Z2117,Z2117⟩,Z3211⟩,⟨⟨(R u27 Z531 27),Z5404,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1345,(R Z6875 u118 118),Z1345,Z1345⟩,⟨(R u57 Z2490 57),Z7655,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3378⟩,⟨⟨Z698,Z5994,Z698,Z698⟩,⟨Z1513,(R Z7004 u70 70),Z1513,Z1513⟩,⟨Z2764,(R (R (R Z7801 u44 44) u104 104) u108 108),Z2764,Z2764⟩,Z3661⟩,⟨⟨(R u18 (R Z904 u17 17) 18),(R Z6270 u110 110),(R u18 (R Z904 u17 17) 18),(R u18 (R Z904 u17 17) 18)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7143,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u121 Z2938 121),Z3880⟩⟩,⟨⟨⟨Z191,Z5090,Z191,Z191⟩,⟨Z1173,Z6733,Z1173,Z1173⟩,⟨(R u37 Z2278 37),(R Z7372 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3265⟩,⟨⟨Z592,Z5460,Z592,Z592⟩,⟨(R u91 Z1389 91),(R Z6899 u70 70),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2616,(R (R Z7675 u110 110) u118 118),Z2616,Z2616⟩,Z3446⟩,⟨⟨Z747,(R Z6053 u70 70),Z747,Z747⟩,⟨Z1549,(R (R (R Z7020 u44 44) u70 70) u108 108),Z1549,Z1549⟩,⟨Z2831,(R (R (R Z7819 u44 44) u108 108) u110 110),Z2831,Z2831⟩,Z3743⟩,⟨⟨Z989,(R (R Z6506 u44 44) u108 108),Z989,Z989⟩,⟨Z1811,Z7168,Z1811,Z1811⟩,(R u121 Z2976 121),Z4607⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4803 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1041 u82 82),(R (R (R Z6603 u44 44) u104 104) u108 108),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u37 Z1883 37),(R (R Z7241 u44 44) u108 108),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u1 Z424 1),Z5211,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1224 u8 8),(R Z6787 u110 110),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2394,Z7435,Z2394,Z2394⟩,Z3304⟩,⟨⟨(R Z642 u5 5),Z5606,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1430 91),(R Z6928 u70 70),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2658,(R (R (R Z7769 u44 44) u104 104) u108 108),Z2658,Z2658⟩,Z3546⟩,⟨⟨Z778,(R Z6095 u70 70),Z778,Z778⟩,⟨(R u91 Z1598 91),(R Z7060 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2871,(R Z7846 u118 118),Z2871,Z2871⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4861 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1105 21),(R (R (R Z6632 u44 44) u108 108) u110 110),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z2032 u38 38),Z7283,(R Z2032 u38 38),(R Z2032 u38 38)⟩,Z3173⟩,⟨⟨Z500,Z5350,Z500,Z500⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6858 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2439,(R (R (R Z7471 u44 44) u108 108) u118 118),Z2439,Z2439⟩,Z3327⟩,⟨⟨Z680,Z5871,Z680,Z680⟩,⟨Z1501,(R Z6978 u70 70),Z1501,Z1501⟩,⟨Z2691,Z7787,Z2691,Z2691⟩,Z3603⟩,⟨⟨Z816,(R Z6210 u110 110),Z816,Z816⟩,⟨Z1643,(R Z7115 u118 118),Z1643,Z1643⟩,(R (R Z2911 u104 104) u118 118),Z3854⟩⟩,⟨⟨⟨Z161,Z5047,Z161,Z161⟩,⟨Z1148,Z6674,Z1148,Z1148⟩,⟨(R (R Z2166 u108 108) u110 110),Z7344,(R (R Z2166 u108 108) u110 110),(R (R Z2166 u108 108) u110 110)⟩,Z3234⟩,⟨⟨(R u91 Z550 91),Z5412,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1358 u82 82),Z6883,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R (R Z2537 u97 97) u117 117),(R (R Z7661 u104 104) u110 110),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3385⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R Z6006 u110 110),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z1518,(R Z7008 u70 70),Z1518,Z1518⟩,⟨(R Z2778 u38 38),(R (R (R Z7805 u104 104) u110 110) u118 118),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3670⟩,⟨⟨(R u27 Z941 27),(R (R Z6322 u44 44) u108 108),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u102 (R u98 Z1750 98) 102),(R (R Z7149 u104 104) u118 118),(R u102 (R u98 Z1750 98) 102),(R u102 (R u98 Z1750 98) 102)⟩,(R u121 Z2942 121),(R (R Z3999 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z5099,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1183,Z6746,Z1183,Z1183⟩,⟨(R u37 Z2291 37),(R (R (R Z7377 u44 44) u108 108) u110 110),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3269⟩,⟨⟨Z603,Z5467,Z603,Z603⟩,⟨(R u27 Z1396 27),(R Z6905 u70 70),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2626,Z7683,Z2626,Z2626⟩,Z3465⟩,⟨⟨Z753,(R Z6066 u70 70),Z753,Z753⟩,⟨(R u27 Z1554 27),(R (R (R Z7024 u70 70) u110 110) u118 118),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2850,(R (R Z7823 u44 44) u108 108),Z2850,Z2850⟩,Z3750⟩,⟨⟨(R u18 Z1003 18),(R Z6512 u110 110),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R Z1815 u97 97),Z7173,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u121 Z2981 121),(R (R Z4736 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z4809 u8 8) u72 72),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),(R (R Z6607 u104 104) u110 110),(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R u37 Z1960 37),Z7261,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u65 Z441 65),Z5315,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1231,(R Z6821 u104 104),Z1231,Z1231⟩,⟨Z2406,(R Z7453 u104 104),Z2406,Z2406⟩,Z3310⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5743,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u21 Z1461 21),(R Z6937 u70 70),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2664,(R (R Z7773 u104 104) u118 118),Z2664,Z2664⟩,Z3566⟩,⟨⟨Z790,Z6122,Z790,Z790⟩,⟨Z1621,Z7070,Z1621,Z1621⟩,Z2875,Z3820⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4886 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1109,(R (R (R Z6641 u44 44) u108 108) u118 118),Z1109,Z1109⟩,⟨(R (R Z2037 u8 8) u38 38),Z7298,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,Z3181⟩,⟨⟨Z507,Z5361,Z507,Z507⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6864 u44 44) u108 108),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2450,(R (R Z7476 u110 110) u118 118),Z2450,Z2450⟩,Z3351⟩,⟨⟨Z684,Z5919,Z684,Z684⟩,⟨Z1505,(R (R (R Z6985 u44 44) u70 70) u108 108),Z1505,Z1505⟩,⟨Z2697,Z7792,Z2697,Z2697⟩,Z3616⟩,⟨⟨Z826,Z6226,Z826,Z826⟩,⟨Z1648,Z7124,Z1648,Z1648⟩,(R u57 Z2929 57),Z3861⟩⟩,⟨⟨⟨(R Z166 u8 8),Z5077,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u21 Z1152 21),(R Z6720 u70 70),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z2193 u44 44),(R (R Z7363 u44 44) u108 108),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3246⟩,⟨⟨(R u91 Z558 91),Z5418,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1379 91),(R Z6889 u70 70),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u18 Z2559 18),(R Z7665 u104 104),(R u18 Z2559 18),(R u18 Z2559 18)⟩,Z3401⟩,⟨⟨Z724,(R Z6018 u118 118),Z724,Z724⟩,⟨Z1525,(R (R Z7012 u70 70) u104 104),Z1525,Z1525⟩,⟨Z2808,(R (R Z7809 u104 104) u118 118),Z2808,Z2808⟩,Z3694⟩,⟨⟨(R u91 Z967 91),(R (R Z6466 u44 44) u108 108),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u102 (R u98 Z1755 98) 102),(R (R Z7153 u44 44) u108 108),(R u102 (R u98 Z1755 98) 102),(R u102 (R u98 Z1755 98) 102)⟩,(R u57 Z2950 57),(R (R Z4047 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z5116,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1195 u85 85),(R Z6761 u118 118),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2341,(R (R Z7381 u44 44) u108 108),Z2341,Z2341⟩,Z3273⟩,⟨⟨(R Z613 u108 108),Z5492,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1400 27),(R (R (R Z6910 u44 44) u70 70) u108 108),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2642,Z7700,Z2642,Z2642⟩,Z3475⟩,⟨⟨Z758,(R (R (R Z6073 u44 44) u70 70) u108 108),Z758,Z758⟩,⟨(R u27 Z1564 27),(R (R Z7031 u70 70) u118 118),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2857 u103 103),(R (R (R Z7827 u44 44) u108 108) u118 118),(R Z2857 u103 103),(R Z2857 u103 103)⟩,Z3757⟩,⟨⟨Z1021,(R Z6571 u104 104),Z1021,Z1021⟩,⟨Z1825,(R (R Z7181 u44 44) u108 108),Z1825,Z1825⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z4755 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4826 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u21 Z1097 21),(R Z6616 u104 104),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1970 37),(R Z7268 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z3123 57)⟩,⟨⟨Z475,Z5321,Z475,Z475⟩,⟨Z1240,Z6837,Z1240,Z1240⟩,⟨Z2427,(R (R (R Z7461 u44 44) u104 104) u108 108),Z2427,Z2427⟩,Z3314⟩,⟨⟨Z672,Z5774,Z672,Z672⟩,⟨Z1477,(R Z6942 u70 70),Z1477,Z1477⟩,⟨Z2670,(R (R Z7777 u44 44) u108 108),Z2670,Z2670⟩,Z3577⟩,⟨⟨(R Z799 u8 8),(R (R Z6142 u44 44) u108 108),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1629,Z7078,Z1629,Z1629⟩,Z2879,Z3825⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4899 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u18 Z1113 18),(R (R Z6646 u44 44) u108 108),(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R u121 Z2093 121),(R Z7304 u118 118),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R Z3206 u118 118)⟩,⟨⟨Z511,Z5372,Z511,Z511⟩,⟨(R u18 Z1321 18),(R (R Z6868 u44 44) u108 108),(R u18 Z1321 18),(R u18 Z1321 18)⟩,⟨Z2471,Z7641,Z2471,Z2471⟩,Z3372⟩,⟨⟨Z688,Z5962,Z688,Z688⟩,⟨Z1509,(R (R Z6989 u70 70) u118 118),Z1509,Z1509⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R (R (R Z7797 u44 44) u104 104) u108 108) u110 110),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3644⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z6258,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨Z1652,(R Z7139 u110 110),Z1652,Z1652⟩,(R u121 Z2933 121),Z3873⟩⟩,⟨⟨⟨Z183,Z5084,Z183,Z183⟩,⟨(R u21 Z1162 21),(R Z6726 u70 70),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z2217 u108 108),(R Z7367 u118 118),(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3259⟩,⟨⟨Z576,Z5436,Z576,Z576⟩,⟨(R u91 Z1384 91),(R (R (R Z6894 u44 44) u70 70) u108 108),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2594,(R (R (R Z7670 u44 44) u108 108) u118 118),Z2594,Z2594⟩,Z3434⟩,⟨⟨Z733,Z6026,Z733,Z733⟩,⟨Z1536,(R (R (R (R Z7016 u44 44) u70 70) u108 108) u110 110),Z1536,Z1536⟩,⟨Z2819,(R (R Z7815 u104 104) u118 118),Z2819,Z2819⟩,Z3718⟩,⟨⟨(R u91 Z977 91),Z6486,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1786,(R (R Z7157 u44 44) u108 108),Z1786,Z1786⟩,Z2972,Z4307⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z5136,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1202,Z6770,Z1202,Z1202⟩,⟨(R Z2353 u38 38),Z7388,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3281⟩,⟨⟨(R Z617 u108 108),Z5504,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1422 91),(R Z6917 u70 70),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2647,(R (R (R Z7712 u44 44) u108 108) u110 110),Z2647,Z2647⟩,Z3508⟩,⟨⟨Z764,(R (R Z6078 u70 70) u110 110),Z764,Z764⟩,⟨(R u27 Z1572 27),(R (R Z7035 u70 70) u118 118),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2861,(R (R (R Z7831 u44 44) u108 108) u118 118),Z2861,Z2861⟩,Z3787⟩,⟨⟨Z1033,Z6582,Z1033,Z1033⟩,⟨(R u98 Z1847 98),(R Z7194 u104 104),(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R u121 (R u91 Z3038 91) 121),(R (R Z4764 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24620 ok24620)
