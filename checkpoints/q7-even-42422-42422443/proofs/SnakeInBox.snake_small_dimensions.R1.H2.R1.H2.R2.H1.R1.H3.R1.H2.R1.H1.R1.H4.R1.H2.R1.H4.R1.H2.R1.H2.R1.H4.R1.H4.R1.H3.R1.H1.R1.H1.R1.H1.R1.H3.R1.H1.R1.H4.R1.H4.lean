import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s21860 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8265105201110486532124) (lf 57349) (lf 57349)) (node (lf 828755251310133384) (lf 882780298319052808) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7449862223) (lf 1062937480237760544) (lf 7449862223) (lf 7449862223)) (lf 9445854497302812360888)) (node (node (lf 352267) (lf 8412724198492798189612) (lf 352267) (lf 352267)) (node (lf 11363716799950966136882) (lf 7674566187574735667212) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1826911) (lf 1062958370958917674) (lf 1826911) (lf 1826911)) (lf 9482770506747171569856)) (node (node (lf 85232590957988797898440714) (lf 9150621013826612281444) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723570860077) (lf 7674539167076483022862) (lf 68723570860077) (lf 68723570860077)) (node (lf 130307766132963) (lf 9445732879214366670928) (lf 130307766132963) (lf 130307766132963)) (lf 3195211)) (node (node (lf 123705863954589) (lf 108863664209962) (lf 123705863954589) (lf 123705863954589)) (node (lf 1153027620231151776) (lf 107764756545596) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 1957999) (lf 7822284261949826400280))) (node (node (node (lf 1089541) (lf 900814494748737576) (lf 1089541) (lf 1089541)) (node (lf 33538124898317) (lf 8117459179931387346952) (lf 33538124898317) (lf 33538124898317)) (node (lf 5704933445) (lf 9445669802431304302624) (lf 5704933445) (lf 5704933445)) (lf 114852675792889672121417788)) (node (node (lf 10805698701) (lf 900822192135553076) (lf 10805698701) (lf 10805698701)) (node (lf 1466519) (lf 999876089398771724) (lf 1466519) (lf 1466519)) (node (lf 6510338141) (lf 8560172059089269456956) (lf 6510338141) (lf 6510338141)) (lf 3244301)) (node (node (lf 33537319477261) (lf 990890333708189708) (lf 33537319477261) (lf 33537319477261)) (node (lf 103916399665325) (lf 7674737325460087685134) (lf 103916399665325) (lf 103916399665325)) (node (lf 131407277777123) (lf 8707908159957497610334) (lf 131407277777123) (lf 131407277777123)) (lf 3342685)) (node (node (lf 2885984291) (lf 990900781685899334) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276696404100) (lf 140750642741316) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1007733) (lf 7822131141761518780444))) (node (node (node (lf 4764803079) (lf 1144024267790204968) (lf 4764803079) (lf 4764803079)) (node (lf 129754989961356) (lf 78074720927756) (lf 129754989961356) (lf 129754989961356)) (node (lf 1108007568553951382) (lf 8117414159328276348964) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141304358887647)) (node (node (lf 14161207443) (lf 1008916280579457088) (lf 14161207443) (lf 14161207443)) (node (lf 12416622761) (lf 9445624755439914237964) (lf 12416622761) (lf 12416622761)) (node (lf 6510223393) (lf 8560280149878373056580) (lf 6510223393) (lf 6510223393)) (lf 3277089)) (node (node (lf 86441664369572614550765582) (lf 1466410) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 9298023808194401697948) (lf 9445777878926756741134) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 8121032805) (lf 3375481)) (node (node (lf 99517413531813) (lf 1112518865902731368) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912455614601) (lf 140752387571806) (lf 114912455614601) (lf 114912455614601)) (lf 8389599349) (lf 6862963500321660567580))) (node (node (node (lf 1188972292462395396) (lf 8264952087519248678956) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 4362461225) (lf 122055186694156) (lf 4362461225) (lf 4362461225)) (node (lf 1549304248956256280) (lf 8707908128071660404772) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 8658067521)) (node (node (lf 2214797335) (lf 1144031966519083094) (lf 2214797335) (lf 2214797335)) (node (lf 138001528627387) (lf 9445777877827245113356) (lf 138001528627387) (lf 138001528627387)) (node (lf 7181492323) (lf 8191345269503022563398) (lf 7181492323) (lf 7181492323)) (lf 3350935)) (node (node (lf 8191210140627843104918) (lf 806234503990509600) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819226783) (lf 127554087092256) (lf 12819226783) (lf 12819226783)) (lf 8255283307) (lf 7084252369413516525592)) (node (node (lf 15503515811) (lf 90169080578056) (lf 15503515811) (lf 15503515811)) (node (lf 1810641) (lf 7674737332057157451802) (lf 1810641) (lf 1810641)) (lf 9298276040562678857908) (lf 9297969746852769595420)))) (node (node (node (node (lf 286727) (lf 9371954881531346681884) (lf 286727) (lf 286727)) (node (lf 1044936279962452104) (lf 1062924286098227208) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 6510223439) (lf 7674728328156437577760) (lf 6510223439) (lf 6510223439)) (lf 8523849851)) (node (node (lf 1206988891270258698) (lf 8486529189186280128556) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 846777897163571364) (lf 8707583855704349605900) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 69825364418591) (lf 1044949469739221034) (lf 69825364418591) (lf 69825364418591)) (lf 3195139)) (node (node (lf 837756402579759250) (lf 12013600776) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723839311925) (lf 8117306060842591354894) (lf 68723839311925) (lf 68723839311925)) (node (lf 130307766132901) (lf 8781713142954398154832) (lf 130307766132901) (lf 130307766132901)) (lf 3178833)) (node (node (lf 123708011454623) (lf 140749501890602) (lf 123708011454623) (lf 123708011454623)) (node (lf 581699) (lf 122058407919676) (lf 581699) (lf 581699)) (lf 17047609518) (lf 1008916277895102488))) (node (node (node (lf 2483134469) (lf 900815594260381736) (lf 2483134469) (lf 2483134469)) (node (lf 3020201997) (lf 8781587002582412951560) (lf 3020201997) (lf 3020201997)) (node (lf 1098999269653364932) (lf 8781641058972081029152) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 141304224719085)) (node (node (lf 14027071631) (lf 9298023803242437673012) (lf 14027071631) (lf 14027071631)) (node (lf 2023591) (lf 7305757406889440149516) (lf 2023591) (lf 2023591)) (node (lf 6510338129) (lf 7674737355146901635140) (lf 6510338129) (lf 6510338129)) (lf 3162383)) (node (node (lf 103914654638235) (lf 12013649934) (lf 103914654638235) (lf 103914654638235)) (node (lf 139100906021037) (lf 8191291195521168441358) (lf 139100906021037) (lf 139100906021037)) (node (lf 128108608413863) (lf 9445804950002544263272) (lf 128108608413863) (lf 128108608413863)) (lf 3514795)) (node (node (lf 1017911383462019235) (lf 1112518863621029958) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12027736546106338197510) (lf 129755660517446) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2007267) (lf 9371657643955939688476))) (node (node (node (lf 9597689991) (lf 8265105207707556298792) (lf 9597689991) (lf 9597689991)) (node (lf 7449468971) (lf 8117206980551277395980) (lf 7449468971) (lf 7449468971)) (node (lf 6510272597) (lf 8191237164420267802660) (lf 6510272597) (lf 6510272597)) (lf 140203773386943)) (node (node (lf 84023517438318590189256710) (lf 8265105220901695832128) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953526425) (lf 8707800028486463782924) (lf 12953526425) (lf 12953526425)) (node (lf 141302345490653) (lf 8560289157077627813956) (lf 141302345490653) (lf 141302345490653)) (lf 3195179)) (node (node (lf 122606352326811) (lf 13959299123) (lf 122606352326811) (lf 122606352326811)) (node (lf 1564735) (lf 107762474844186) (lf 1564735) (lf 1564735)) (lf 128108608659625) (lf 3187075)) (node (node (lf 99517413499013) (lf 76974940848136) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107132035209) (lf 130857722298476) (lf 128107132035209) (lf 128107132035209)) (lf 7852564565) (lf 8264916049926136627228))) (node (node (node (lf 13490004103) (lf 9297996777246626889772) (lf 13490004103) (lf 13490004103)) (node (lf 368681) (lf 140746884644876) (lf 368681) (lf 368681)) (node (lf 6376087579) (lf 891816085010481194) (lf 6376087579) (lf 6376087579)) (lf 8657838145)) (node (node (lf 88520954929289) (lf 1144037464077221984) (lf 88520954929289) (lf 88520954929289)) (node (lf 9224227824150620029082) (lf 90169483231246) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 126459139874978) (lf 8707863110767084290118) (lf 126459139874978) (lf 126459139874978)) (lf 3178821)) (node (node (lf 18144022470681) (lf 891811143248035872) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362575905) (lf 108862657576996) (lf 4362575905) (lf 4362575905)) (lf 8255266859) (lf 6346391613663047041048)) (node (node (lf 2751782921) (lf 114358336749576) (lf 2751782921) (lf 2751782921)) (node (lf 1941701) (lf 8707800036183045177370) (lf 1941701) (lf 1941701)) (lf 2040055) (lf 9297996768450533867548)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9298275991627431346204) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884532266470469812234) (lf 7305793433487435923464) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15101206729) (lf 8781532972581023940640) (lf 15101206729) (lf 15101206729)) (lf 17114816699)) (node (node (lf 9961448981879698046982) (lf 8264979110216524578862) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93696104730989123072213014) (lf 7305649320498383061004) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202833862815) (lf 1044956066809085994) (lf 140202833862815) (lf 140202833862815)) (lf 3383707)) (node (node (lf 102265185853586) (lf 806234502648332300) (lf 102265185853586) (lf 102265185853586)) (node (lf 33538661785629) (lf 936826793187688462) (lf 33538661785629) (lf 33538661785629)) (node (lf 130307497435301) (lf 8781650099156684619868) (lf 130307497435301) (lf 130307497435301)) (lf 3162451)) (node (node (lf 15100813469) (lf 891820490371940420) (lf 15100813469) (lf 15100813469)) (node (lf 1459212463387459588) (lf 140750105870396) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 909393) (lf 8265096191712208519192))) (node (node (node (lf 11074084997) (lf 7822284270745919422504) (lf 11074084997) (lf 11074084997)) (node (lf 7315234829) (lf 8707854069482969071624) (lf 7315234829) (lf 7315234829)) (node (lf 1761367) (lf 8707908125872637149216) (lf 1761367) (lf 1761367)) (lf 139104664527037)) (node (node (lf 14027071625) (lf 1144024268595511348) (lf 14027071625) (lf 14027071625)) (node (lf 4362543157) (lf 8117450174931155845132) (lf 4362543157) (lf 4362543157)) (node (lf 53332689952801) (lf 8781541999571487998020) (lf 53332689952801) (lf 53332689952801)) (lf 3326223)) (node (node (lf 990879889489084556) (lf 846775145766289422) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 139101174472885) (lf 8191345238716696985614) (lf 139101174472885) (lf 139101174472885)) (lf 9076870067985174806694) (lf 3506535)) (node (node (lf 55528894341157) (lf 1044949470746050640) (lf 55528894341157) (lf 55528894341157)) (node (lf 126458200129735) (lf 129756331606096) (lf 126458200129735) (lf 126458200129735)) (lf 2023651) (lf 7084306414808068325404))) (node (node (node (lf 10134610055) (lf 9150593959243499175976) (lf 10134610055) (lf 10134610055)) (node (lf 131404458745999) (lf 87970325725196) (lf 131404458745999) (lf 131404458745999)) (node (lf 6510272537) (lf 8117459195324550135844) (lf 6510272537) (lf 6510272537)) (lf 8658083961)) (node (node (lf 14429659287) (lf 9371954901322555981888) (lf 14429659287) (lf 14429659287)) (node (lf 16711622809) (lf 8560280119092047478796) (lf 16711622809) (lf 16711622809)) (node (lf 141302345490593) (lf 8781695121958818873412) (lf 141302345490593) (lf 141302345490593)) (lf 3375413)) (node (node (lf 122606352326799) (lf 14765416540) (lf 122606352326799) (lf 122606352326799)) (node (lf 8523341855) (lf 127553684439066) (lf 8523341855) (lf 8523341855)) (lf 136904835899561) (lf 3416479)) (node (node (lf 8412526040113757855906) (lf 8190984947447971807240) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 745551) (lf 7674566195271317061658) (lf 745551) (lf 745551)) (lf 16712114389) (lf 7084333436405832597532))) (node (node (node (lf 11342651529) (lf 9150449846254446313516) (lf 11342651529) (lf 11342651529)) (node (lf 434227) (lf 7674539165976971395084) (lf 434227) (lf 434227)) (node (lf 12839492374438441861204) (lf 936856480001851434) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304358969537)) (node (node (lf 101165338640520) (lf 1144052857240010876) (lf 101165338640520) (lf 101165338640520)) (node (lf 35738222026805) (lf 108861181181966) (lf 35738222026805) (lf 35738222026805)) (node (lf 59930430971973) (lf 9445795924111591833670) (lf 59930430971973) (lf 59930430971973)) (lf 3293509)) (node (node (lf 53328528793625) (lf 891811143516471332) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115691421857) (lf 129753378816036) (lf 106115691421857) (lf 106115691421857)) (lf 7315693613) (lf 8264898033328603856920)) (node (node (lf 7046766601) (lf 129751499767816) (lf 7046766601) (lf 7046766601)) (node (lf 1941645) (lf 9445732849527552720922) (lf 1941645) (lf 1941645)) (lf 2039929) (lf 9150449837458353291292)))) (node (node (node (node (lf 1204359) (lf 6862972508620426952734) (lf 1204359) (lf 1204359)) (node (lf 3020251149) (lf 8560172030501967134728) (lf 3020251149) (lf 3020251149)) (node (lf 14430134419) (lf 8117504229121800667168) (lf 14430134419) (lf 14430134419)) (lf 70926889361469)) (node (node (lf 81605370723245044522893318) (lf 1144024268192858158) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1515671) (lf 882782497342308364) (lf 1515671) (lf 1515671)) (node (lf 139653010940062) (lf 1062977062656868394) (lf 139653010940062) (lf 139653010940062)) (lf 3260681)) (node (node (lf 51129505521691) (lf 891811141905858572) (lf 51129505521691) (lf 51129505521691)) (node (lf 95509714830349899919622172) (lf 8117450176030667472910) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9003074083391570215076) (lf 9445777921807710224476) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178845)) (node (node (lf 123708011454617) (lf 1044942873676283972) (lf 123708011454617) (lf 123708011454617)) (node (lf 15369576645) (lf 122058944790596) (lf 15369576645) (lf 15369576645)) (lf 893009) (lf 9150593950447406153752))) (node (node (node (lf 1105927) (lf 1008916278968844328) (lf 1105927) (lf 1105927)) (node (lf 130303739076749) (lf 8707863076682223829000) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609976631447) (lf 990882084149346340) (lf 122609976631447) (lf 122609976631447)) (lf 2089087)) (node (node (lf 114359947870344) (lf 1135017069743407162) (lf 114359947870344) (lf 114359947870344)) (node (lf 8120705081) (lf 7674737324360576057356) (lf 8120705081) (lf 8120705081)) (node (lf 70925010313297) (lf 8560226106682844512324) (lf 70925010313297) (lf 70925010313297)) (lf 3277083)) (node (node (lf 1302559) (lf 1071955127135223822) (lf 1302559) (lf 1302559)) (node (lf 139100905971885) (lf 9445723835731228196878) (lf 139100905971885) (lf 139100905971885)) (lf 57731273498665) (lf 3391859)) (node (node (lf 99517145063587) (lf 1112518865097424988) (lf 99517145063587) (lf 99517145063587)) (node (lf 114912455614661) (lf 129757136912476) (lf 114912455614661) (lf 114912455614661)) (lf 1859795) (lf 8486258964412544385052))) (node (node (node (lf 13356032135) (lf 7084333445201925619756) (lf 13356032135) (lf 13356032135)) (node (lf 130854635823246) (lf 107761535320076) (lf 130854635823246) (lf 130854635823246)) (node (lf 8120868889) (lf 8781587017975575740452) (lf 8120868889) (lf 8120868889)) (lf 70927023611969)) (node (node (lf 14429708439) (lf 1008922878186094676) (lf 14429708439) (lf 14429708439)) (node (lf 34638576050203) (lf 8560289126291302236172) (lf 34638576050203) (lf 34638576050203)) (node (lf 9445746397716005126304) (lf 8560226107782356140102) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3522871)) (node (node (lf 122606218076303) (lf 15973376110) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114341567) (lf 107762877497376) (lf 17114341567) (lf 17114341567)) (lf 1117020816129196200) (lf 3441023)) (node (node (lf 8412526040113757855876) (lf 7674485120582419595272) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 876611) (lf 8117414153830718210074) (lf 876611) (lf 876611)) (lf 16980549813) (lf 7084360458003596869660))) (node (node (node (lf 7379454317793297612932) (lf 1144024268058640428) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1466531) (lf 9445426597056309575692) (lf 1466531) (lf 1466531)) (node (lf 12839492374438441811996) (lf 1062957271447273514) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304224555201)) (node (node (lf 32437539397651) (lf 8412724221582542372950) (lf 32437539397651) (lf 32437539397651)) (node (lf 33539064504365) (lf 127552879132686) (lf 33539064504365) (lf 33539064504365)) (node (lf 59930162274341) (lf 8781641085360360095824) (lf 59930162274341) (lf 59930162274341)) (lf 3227975)) (node (node (lf 10625756967207516209176) (lf 1044933530847346724) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 141300197728417) (lf 13959299114) (lf 141300197728417) (lf 141300197728417)) (lf 139104127590573) (lf 8264916047727113371672)) (node (node (lf 101716168319113) (lf 7674566185375712411656) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436465167) (lf 882793492458586144) (lf 5436465167) (lf 5436465167)) (lf 141303956283625) (lf 1117002669220626460))))) (node (node (node (node (node (lf 286725) (lf 9371909845535072895004) (lf 286725) (lf 286725)) (node (lf 1044936279962468516) (lf 936823494652805128) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 6375989263) (lf 8117414157129253093408) (lf 6375989263) (lf 6375989263)) (lf 1153058410315284664)) (node (node (lf 1155085) (lf 8486511174787770613804) (lf 1155085) (lf 1155085)) (node (lf 103916265447589) (lf 8117288045344570212364) (lf 103916265447589) (lf 103916265447589)) (node (lf 69825498701911) (lf 1153030364848504874) (lf 69825498701911) (lf 69825498701911)) (lf 1157564759124213952)) (node (node (lf 85232590957989897410068490) (lf 9372081032898448162936) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 68723570860061) (lf 8707583856803861233678) (lf 68723570860061) (lf 68723570860061)) (node (lf 128108474425509) (lf 8707908152260916215888) (lf 128108474425509) (lf 128108474425509)) (lf 3260747)) (node (node (lf 10805829785) (lf 122057803939882) (lf 10805829785) (lf 10805829785)) (node (lf 1153027620231119008) (lf 108864268189756) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 140203773452463) (lf 8265006119719660945432))) (node (node (node (lf 872488965) (lf 7822194198753371848744) (lf 872488965) (lf 872488965)) (node (lf 59927477723179) (lf 8117504215927661133832) (lf 59927477723179) (lf 59927477723179)) (node (lf 6241820741) (lf 8191345248612301635616) (lf 6241820741) (lf 6241820741)) (lf 114852675792886373586534460)) (node (node (lf 14026924173) (lf 8264979113515059462196) (lf 14026924173) (lf 14026924173)) (node (lf 1564839) (lf 1062926485121482764) (lf 1564839) (lf 1564839)) (node (lf 53332690051153) (lf 8117459208518689669180) (lf 53332690051153) (lf 53332690051153)) (lf 3260685)) (node (node (lf 51129505521677) (lf 1044933529236733964) (lf 51129505521677) (lf 51129505521677)) (node (lf 103916399665309) (lf 8117459183229922230286) (lf 103916399665309) (lf 103916399665309)) (node (lf 128108608643271) (lf 9445777922907221852254) (lf 128108608643271) (lf 128108608643271)) (lf 3162463)) (node (node (lf 2886000675) (lf 999907980940656710) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 114362497499206) (lf 1630279) (lf 1630279)) (lf 111830139851395718072385586) (lf 7895918118056491204636))) (node (node (node (lf 4764852231) (lf 7896161319033439420456) (lf 4764852231) (lf 4764852231)) (node (lf 1433647) (lf 7231763265011608305676) (lf 1433647) (lf 1433647)) (node (lf 1108003719927611542) (lf 8707709969688055742500) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 141304358887615)) (node (node (lf 14161240211) (lf 1117002671636545600) (lf 14161240211) (lf 14161240211)) (node (lf 12416622745) (lf 8117504218126684389388) (lf 12416622745) (lf 12416622745)) (node (lf 8657838113) (lf 8707854102468317904964) (lf 8657838113) (lf 8657838113)) (lf 3227941)) (node (node (lf 88521357615255) (lf 12617932860) (lf 88521357615255) (lf 88521357615255)) (node (lf 9298023808194401632412) (lf 9445795893325266255886) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 7047258153) (lf 3408249)) (node (node (lf 95119098552453) (lf 1153049059969204328) (lf 95119098552453) (lf 95119098552453)) (node (lf 128106595147913) (lf 129757942218856) (lf 128106595147913) (lf 128106595147913)) (lf 8121131109) (lf 7084324429206577840156))) (node (node (node (lf 1188972293469052934) (lf 9297969755648862617644) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 385065) (lf 127552744914956) (lf 385065) (lf 385065)) (node (lf 6376104027) (lf 8781713118765142343716) (lf 6376104027) (lf 6376104027)) (lf 8658034785)) (node (node (lf 1677910025) (lf 1026943873765376096) (lf 1677910025) (lf 1677910025)) (node (lf 138001528610971) (lf 8781713105571002810380) (lf 138001528610971) (lf 138001528610971)) (node (lf 15504023779) (lf 8707854103567829532742) (lf 15504023779) (lf 15504023779)) (lf 3408193)) (node (node (lf 8191210140627843072142) (lf 98417028448288) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325167) (lf 129753110380576) (lf 17114325167) (lf 17114325167)) (lf 7315742763) (lf 900805697581842456)) (node (node (lf 15503581351) (lf 9127149576) (lf 15503581351) (lf 15503581351)) (node (lf 1941713) (lf 8117459189826991996954) (lf 1941713) (lf 1941713)) (lf 991351) (lf 7084387479601361141788)))) (node (node (node (node (lf 286739) (lf 8486529180390187106332) (lf 286739) (lf 286739)) (node (lf 90067113590792198824411146) (lf 1152996279987814408) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 184724396580942) (lf 8117450185926272122912) (lf 184724396580942) (lf 184724396580942)) (lf 8389615675)) (node (node (lf 9887652997285959254020) (lf 9150611975841031946284) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 9002857885867424759972) (lf 9445453618654073847820) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 105785658228184424664186958) (lf 1062963868517138474) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3252619)) (node (node (lf 86871888846994) (lf 9127780360) (lf 86871888846994) (lf 86871888846994)) (node (lf 35738221912093) (lf 8191093037137563779086) (lf 35738221912093) (lf 35738221912093)) (node (lf 134705812644005) (lf 9445795929609149972560) (lf 134705812644005) (lf 134705812644005)) (lf 3211601)) (node (node (lf 10805813401) (lf 882808893070671932) (lf 10805813401) (lf 10805813401)) (node (lf 680003) (lf 127555966140476) (lf 680003) (lf 680003)) (lf 139654017630382) (lf 1117002668952191000))) (node (node (node (lf 4630618117) (lf 900818892795314216) (lf 4630618117) (lf 4630618117)) (node (lf 7315234853) (lf 9445669789237164769288) (lf 7315234853) (lf 7315234853)) (node (lf 120960574963908) (lf 9445723845626832846880) (lf 120960574963908) (lf 120960574963908)) (lf 141304224719037)) (node (node (lf 10805682313) (lf 954873084245606452) (lf 10805682313) (lf 10805682313)) (node (lf 2023575) (lf 8117414146134136815628) (lf 2023575) (lf 2023575)) (node (lf 8657838175) (lf 8117459212916736180292) (lf 8657838175) (lf 8657838175)) (lf 3211535)) (node (node (lf 121506840682651) (lf 806229005224329230) (lf 121506840682651) (lf 121506840682651)) (node (lf 139100906021021) (lf 8560226076996030562318) (lf 139100906021021) (lf 139100906021021)) (lf 131407143526599) (lf 3375461)) (node (node (lf 1351717) (lf 1153030368271532102) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 120960238452816) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2007251) (lf 6346436651858344083484))) (node (node (node (lf 10134560903) (lf 9150548923247225389096) (lf 10134560903) (lf 10134560903)) (node (lf 7449468943) (lf 8707502790911056789516) (lf 7449468943) (lf 7449468943)) (node (lf 8120885333) (lf 8707745998485074772004) (lf 8120885333) (lf 8120885333)) (lf 9445881521099733975230)) (node (node (lf 10268893331) (lf 8486511185782886891584) (lf 10268893331) (lf 10268893331)) (node (lf 16711688377) (lf 8781587004781436207116) (lf 16711688377) (lf 16711688377)) (node (lf 123710025212065) (lf 8707863109667572662340) (lf 123710025212065) (lf 123710025212065)) (lf 3309867)) (node (node (lf 88521357582479) (lf 13960110160) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592315) (lf 108861986488346) (lf 4362592315) (lf 4362592315)) (lf 136904835915977) (lf 3219847)) (node (node (lf 125906229502117) (lf 7231754255613330292744) (lf 125906229502117) (lf 125906229502117)) (node (lf 936859236700815496) (lf 140753327095916) (lf 936859236700815496) (lf 936859236700815496)) (lf 7852564533) (lf 9150359765465805717532))) (node (node (node (lf 92919001325703) (lf 900825490133614636) (lf 92919001325703) (lf 92919001325703)) (node (lf 532525) (lf 5903651734897633214476) (lf 532525) (lf 532525)) (node (lf 1810525) (lf 990895278289027114) (lf 1810525) (lf 1810525)) (lf 141304359002361)) (node (node (lf 101715631349897) (lf 1117018065336205412) (lf 101715631349897) (lf 101715631349897)) (node (lf 1126003273486450842) (lf 9529802766) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1876069) (lf 9445732873716808532038) (lf 1876069) (lf 1876069)) (lf 3195205)) (node (node (lf 35736342749213) (lf 1112503467907874848) (lf 35736342749213) (lf 35736342749213)) (node (lf 8657575997) (lf 114360215797796) (lf 8657575997) (lf 8657575997)) (lf 1941613) (lf 6346436649659320827928)) (node (node (lf 2751766537) (lf 120955406614536) (lf 2751766537) (lf 2751766537)) (node (lf 1613965) (lf 8560280126788628873242) (lf 1613965) (lf 1613965)) (lf 2089207) (lf 900825489059872796)))) (node (node (node (node (lf 1106053) (lf 9372062967922403770396) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 7674728314962298044424) (lf 1417261) (lf 1417261)) (node (lf 102157552558725185994768402) (lf 7674737335355692335136) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 139654890217658)) (node (node (lf 9961593097067773902854) (lf 8412580084404233699374) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1515699) (lf 7674584201973245181964) (lf 1515699) (lf 1515699)) (node (lf 140202699579551) (lf 1071977664975962154) (lf 140202699579551) (lf 140202699579551)) (lf 3178761)) (node (node (lf 1286173) (lf 98415686270988) (lf 1286173) (lf 1286173)) (node (lf 68723570810925) (lf 990869989521440782) (lf 68723570810925) (lf 68723570810925)) (node (lf 134705543946405) (lf 9445732885811436437596) (lf 134705543946405) (lf 134705543946405)) (lf 3211609)) (node (node (lf 123708011454621) (lf 936856486645727300) (lf 123708011454621) (lf 123708011454621)) (node (lf 1459221259480481796) (lf 108864805060676) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 8657936489) (lf 9150539907251877609496))) (node (node (node (lf 13221568645) (lf 8265006128515753967656) (lf 13221568645) (lf 13221568645)) (node (lf 33538124849165) (lf 8781641045777941495816) (lf 33538124849165) (lf 33538124849165)) (node (lf 6376054855) (lf 9445777888822361391136) (lf 6376054855) (lf 6376054855)) (lf 9445872513900345000124)) (node (node (lf 87970460827784) (lf 9298167918430513791028) (lf 87970460827784) (lf 87970460827784)) (node (lf 3825639449) (lf 8191237151226128269324) (lf 3825639449) (lf 3825639449)) (node (lf 6510321745) (lf 9445624786226239815748) (lf 6510321745) (lf 6510321745)) (lf 3227927)) (node (node (lf 8117414157133615939724) (lf 882803942785318926) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557073053) (lf 8560280120191559106574) (lf 106115557073053) (lf 106115557073053)) (lf 1908841) (lf 3309933)) (node (node (lf 88255274378863047984037892) (lf 1062963873282097232) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117661167575174) (lf 130855843250256) (lf 117661167575174) (lf 117661167575174)) (lf 2023635) (lf 900812294920142876))) (node (node (node (lf 11208351879) (lf 8486529186987256873000) (lf 11208351879) (lf 11208351879)) (node (lf 104465350049934) (lf 90169349013516) (lf 104465350049934) (lf 104465350049934)) (node (lf 8120885273) (lf 8117504231320823922724) (lf 8120885273) (lf 8120885273)) (lf 70927023808577)) (node (node (lf 10671546515) (lf 9298276011418640646208) (lf 10671546515) (lf 10671546515)) (node (lf 9150449853405299277976) (lf 8707854071681992327180) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 141302345474209) (lf 9445777908613570691140) (lf 141302345474209) (lf 141302345474209)) (lf 3391797)) (node (node (lf 122608365609119) (lf 15570722920) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953575611) (lf 140747824168986) (lf 12953575611) (lf 12953575611)) (lf 1117020816129425608) (lf 3539325)) (node (node (lf 8412490009117514285188) (lf 8707493781512778776584) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 876623) (lf 8117288053041151606810) (lf 876623) (lf 876623)) (lf 16712114357) (lf 9150368772665060474908))) (node (node (node (lf 13490135177) (lf 9298023798844391161900) (lf 13490135177) (lf 13490135177)) (node (lf 483379) (lf 8117261023746805940236) (lf 483379) (lf 483379)) (node (lf 12839366271999406669852) (lf 990899676335603754) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304358772929)) (node (node (lf 828750302635278472) (lf 8265105231896812109908) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 35738222026797) (lf 114358739402766) (lf 35738222026797) (lf 35738222026797)) (node (lf 59930430971941) (lf 8191345275000580702288) (lf 59930430971941) (lf 59930430971941)) (lf 3342661)) (node (node (lf 53330676293663) (lf 936838887815667748) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197744801) (lf 130852890460196) (lf 141300197744801) (lf 141300197744801)) (lf 68726792429613) (lf 7084324427007554584600)) (node (node (lf 92919941079177) (lf 130851011411976) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436465223) (lf 8707908122574102265882) (lf 5436465223) (lf 5436465223)) (lf 8658034805) (lf 9298023790048298139676)))) (node (node (node (node (lf 1335431) (lf 8264925058224903012382) (lf 1335431) (lf 1335431)) (node (lf 7315234859) (lf 8707745983091911983112) (lf 7315234859) (lf 7315234859)) (node (lf 117661972979858) (lf 8560226086891635212320) (lf 117661972979858) (lf 117661972979858)) (lf 68726792364093)) (node (node (lf 11745353871) (lf 8265096203806836424750) (lf 11745353871) (lf 11745353871)) (node (lf 2023609) (lf 891789696731267084) (lf 2023609) (lf 2023609)) (node (lf 1144037465621446814) (lf 1153049056546455594) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3326217)) (node (node (lf 33537051025421) (lf 936825693676134412) (lf 33537051025421) (lf 33537051025421)) (node (lf 95509714830349899516968988) (lf 8191237152325639897102) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1892455) (lf 8781713149551467921500) (lf 1892455) (lf 1892455)) (lf 3195229)) (node (node (lf 15101075617) (lf 1062957276212330564) (lf 15101075617) (lf 15101075617)) (node (lf 125908377215173) (lf 127556503011396) (lf 125908377215173) (lf 125908377215173)) (lf 1056873) (lf 6346391615862070296604))) (node (node (node (lf 1006706695) (lf 1026930677478359080) (lf 1006706695) (lf 1006706695)) (node (lf 130304812884109) (lf 9445777875628221857800) (lf 130304812884109) (lf 130304812884109)) (node (lf 118211661586583) (lf 999889283538305060) (lf 118211661586583) (lf 118211661586583)) (lf 115457138711704186634747966)) (node (node (lf 114359947853960) (lf 1144024268998164538) (lf 114359947853960) (lf 114359947853960)) (node (lf 8120639529) (lf 8117459182130410602508) (lf 8120639529) (lf 8120639529)) (node (lf 53332555735073) (lf 8707800059272789360708) (lf 53332555735073) (lf 53332555735073)) (lf 3293467)) (node (node (lf 18144022454287) (lf 1153019920428040206) (lf 18144022454287) (lf 18144022454287)) (node (lf 139100905971869) (lf 8781650056275731136526) (lf 139100905971869) (lf 139100905971869)) (lf 8121032807) (lf 3424627)) (node (node (lf 125905424130211) (lf 1071977669606621276) (lf 125905424130211) (lf 125905424130211)) (node (lf 128106595147973) (lf 130856648556636) (lf 128106595147973) (lf 128106595147973)) (lf 1859763) (lf 9150341751067296202780))) (node (node (node (lf 1122313) (lf 900815594528817196) (lf 1122313) (lf 1122313)) (node (lf 3154485289) (lf 108861046964236) (lf 3154485289) (lf 3154485289)) (node (lf 8120967193) (lf 8707854084876131860516) (lf 8120967193) (lf 8120967193)) (lf 8658067577)) (node (node (lf 14429642887) (lf 1144030867007455316) (lf 14429642887) (lf 14429642887)) (node (lf 67623924883483) (lf 8707863078881247084556) (lf 67623924883483) (lf 67623924883483)) (node (lf 1153045214564843680) (lf 8707800060372300988486) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3359035)) (node (node (lf 122606218043535) (lf 98416625795098) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819325103) (lf 108862389141536) (lf 12819325103) (lf 12819325103)) (lf 1117020815994978472) (lf 1008923970718318603)) (node (node (lf 6912598055) (lf 8117206978352254140424) (lf 6912598055) (lf 6912598055)) (node (lf 876635) (lf 7305793443383040573466) (lf 876635) (lf 876635)) (lf 16443547861) (lf 900818891990007836))) (node (node (node (lf 106507) (lf 8265096202707324796972) (lf 106507) (lf 106507)) (node (lf 1466515) (lf 720652909012058124) (lf 1466515) (lf 1466515)) (node (lf 15101305045) (lf 1153029265336860714) (lf 15101305045) (lf 15101305045)) (lf 141303956119745)) (node (node (lf 85231410240267290920763402) (lf 9150593984532266614870) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 33539064504349) (lf 129751902421006) (lf 33539064504349) (lf 33539064504349)) (node (lf 64328208785445) (lf 9445723872015111913552) (lf 64328208785445) (lf 64328208785445)) (lf 3260743)) (node (node (lf 88521357631641) (lf 1071955128611618852) (lf 88521357631641) (lf 88521357631641)) (node (lf 141300197695649) (lf 14764703786) (lf 141300197695649) (lf 141300197695649)) (lf 15906676909) (lf 9150359763266782461976)) (node (node (lf 128105521160357) (lf 7231862342004387381256) (lf 128105521160357) (lf 128105521160357)) (node (lf 6375989319) (lf 936836688792338464) (lf 6375989319) (lf 6375989319)) (lf 136905641238713) (lf 1135017067730141212))))) (node (node (node (node (node (lf 90119) (lf 9150593952646429409308) (lf 90119) (lf 90119)) (node (lf 1044928033423917192) (lf 990866690986557448) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7449731087) (lf 8560136014899087638560) (lf 7449731087) (lf 7449731087)) (lf 1121531563521933496)) (node (node (lf 1206980094170578948) (lf 9150593961442522431532) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 134702591025317) (lf 8191075021639542636556) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332690001951) (lf 990906273405468714) (lf 53332690001951) (lf 53332690001951)) (lf 1157564758855778496)) (node (node (lf 102815008792731) (lf 806221308240166920) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738221977645) (lf 7231862345302922264590) (lf 35738221977645) (lf 35738221977645)) (node (lf 130307497681061) (lf 8781695128555888640080) (lf 130307497681061) (lf 130307497681061)) (lf 3293515)) (node (node (lf 12953329823) (lf 127555362160682) (lf 12953329823) (lf 12953329823)) (node (lf 1153027620096901280) (lf 114361826410556) (lf 1153027620096901280) (lf 1153027620096901280)) (lf 17047609574) (lf 954873082366558232))) (node (node (node (lf 2483101701) (lf 8264916056523206393896) (lf 2483101701) (lf 2483101701)) (node (lf 59926403964941) (lf 8560226073697495678984) (lf 59926403964941) (lf 59926403964941)) (node (lf 7852499029) (lf 8560280130087163756576) (lf 7852499029) (lf 7852499029)) (lf 141304224768237)) (node (node (lf 10805698697) (lf 9297996781644673400884) (lf 10805698697) (lf 10805698697)) (node (lf 1564823) (lf 1152998479011069964) (lf 1564823) (lf 1564823)) (node (lf 70925010329693) (lf 8707755018878469062716) (lf 70925010329693) (lf 70925010329693)) (lf 3293453)) (node (node (lf 51131384602653) (lf 1071955127001006092) (lf 51131384602653) (lf 51131384602653)) (node (lf 139100906021045) (lf 8191246159524894654478) (lf 139100906021045) (lf 139100906021045)) (node (lf 131407277777095) (lf 8781713156148537688168) (lf 131407277777095) (lf 131407277777095)) (lf 3277151)) (node (node (lf 11208532131) (lf 1044943977214443590) (lf 11208532131) (lf 11208532131)) (node (lf 12027736550504854511682) (lf 120959567364166) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 2023669) (lf 8264852999531353325596))) (node (node (node (lf 4764917767) (lf 8265096200508301541416) (lf 4764917767) (lf 4764917767)) (node (lf 3154468903) (lf 7305550241306580729868) (lf 3154468903) (lf 3154468903)) (node (lf 1108007568553853078) (lf 7305793448880598712356) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 141304358756543)) (node (node (lf 945853788618670227) (lf 1144024269400817728) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 16711622837) (lf 8191291194421656813580) (lf 16711622837) (lf 16711622837)) (node (lf 70925010214945) (lf 8781641078763290329156) (lf 70925010214945) (lf 70925010214945)) (lf 3309861)) (node (node (lf 88521357615247) (lf 13154803780) (lf 88521357615247) (lf 88521357615247)) (node (lf 9298010295745849426076) (lf 87971265249306) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 66527500738601) (lf 3449251)) (node (node (lf 125906229469349) (lf 1153051258992459884) (lf 125906229469349) (lf 125906229469349)) (node (lf 128107132035269) (lf 130857453863016) (lf 128107132035269) (lf 128107132035269)) (lf 8121131061) (lf 900814493943431196))) (node (node (node (lf 1188972293469052932) (lf 7084387488397454164012) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 532527) (lf 129751768203276) (lf 532527) (lf 532527)) (node (lf 6241869851) (lf 9445795905419894161444) (lf 6241869851) (lf 6241869851)) (lf 8658034753)) (node (node (lf 2214797321) (lf 1117015866312949856) (lf 2214797321) (lf 2214797321)) (node (lf 855787295844221082) (lf 9445795892225754628108) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15369789603) (lf 8781641079862801956934) (lf 15369789603) (lf 15369789603)) (lf 3522881)) (node (node (lf 8191210140077751713934) (lf 1112492472791433248) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325151) (lf 130852622024736) (lf 17114325151) (lf 17114325151)) (lf 7449960491) (lf 7822122132363240767512)) (node (node (lf 8486285992611741450374) (lf 107761266884616) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1712269) (lf 8117504225823265783834) (lf 1712269) (lf 1712269)) (lf 1040503) (lf 900822190524940316)))) (node (node (node (node (lf 548883) (lf 9150611967044938924060) (lf 548883) (lf 548883)) (node (lf 90068884478223274941366282) (lf 7231970428395444469768) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712329) (lf 8191237162221244547104) (lf 1712329) (lf 1712329)) (lf 17114833147)) (node (node (lf 11611119757) (lf 7084360467899201519662) (lf 11611119757) (lf 11611119757)) (node (lf 1098981675520925874) (lf 738667307521572876) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 105784551419033653416149022) (lf 1071971067906097194) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3318163)) (node (node (lf 102265185861787) (lf 891811141637423112) (lf 102265185861787) (lf 102265185861787)) (node (lf 68723839311917) (lf 8707601871202370748430) (lf 68723839311917) (lf 68723839311917)) (node (lf 128108474179749) (lf 8560289170271767347292) (lf 128108474179749) (lf 128108474179749)) (lf 3244369)) (node (node (lf 123705863938201) (lf 891816092325429308) (lf 123705863938201) (lf 123705863938201)) (node (lf 1613893) (lf 129754989428796) (lf 1613893) (lf 1613893)) (lf 139654017630382) (lf 1144024266716463128))) (node (node (node (lf 4630814725) (lf 900822191330246696) (lf 4630814725) (lf 4630814725)) (node (lf 4094009357) (lf 8191345235418162102280) (lf 4094009357) (lf 4094009357)) (node (lf 134155184283858) (lf 8560289137286418513952) (lf 134155184283858) (lf 134155184283858)) (lf 141304224653501)) (node (node (lf 14026907785) (lf 1008916279774150708) (lf 14026907785) (lf 14026907785)) (node (lf 9076653869361316282518) (lf 7305793435686459179020) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6510338081) (lf 8191246189211708604484) (lf 6510338081) (lf 6510338081)) (lf 3244303)) (node (node (lf 103914386186381) (lf 806232303759261710) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557138605) (lf 8707800029585975410702) (lf 106115557138605) (lf 106115557138605)) (lf 131407143297191) (lf 3391845)) (node (node (lf 29140078370853) (lf 990906279244038224) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023060679) (lf 122059750096976) (lf 127008023060679) (lf 127008023060679)) (lf 2007219) (lf 6420223628153316507676))) (node (node (node (lf 11208302727) (lf 8412724196293774934056) (lf 11208302727) (lf 11208302727)) (node (lf 61026049810447) (lf 9445372553860781031436) (lf 61026049810447) (lf 61026049810447)) (node (lf 5839167513) (lf 9445615761434799013924) (lf 5839167513) (lf 5839167513)) (lf 2105473)) (node (node (lf 10671562903) (lf 9150593972437638709312) (lf 10671562903) (lf 10671562903)) (node (lf 12416524441) (lf 9445669791436188024844) (lf 12416524441) (lf 12416524441)) (node (lf 141302345490641) (lf 8781650085962545086532) (lf 141302345490641) (lf 141302345490641)) (lf 3326251)) (node (node (lf 122606352326807) (lf 13959618640) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362592303) (lf 114359544709146) (lf 4362592303) (lf 4362592303)) (lf 136904835915945) (lf 3375485)) (node (node (lf 125906229436549) (lf 7674476113383164837896) (lf 125906229436549) (lf 125906229436549)) (node (lf 1044949476249731208) (lf 140753461313646) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16980582645) (lf 9297933718055750565916))) (node (node (node (lf 13490004101) (lf 8265006130714777223212) (lf 13490004101) (lf 13490004101)) (node (lf 532521) (lf 6936669403027247153164) (lf 532521) (lf 532521)) (node (lf 53332555767837) (lf 1071960072789655594) (lf 53332555767837) (lf 53332555767837)) (lf 141304359002337)) (node (node (lf 87971199107208) (lf 1144039663100477540) (lf 87971199107208) (lf 87971199107208)) (node (lf 1126004372998078618) (lf 103363622961166) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 59930162520133) (lf 8707908146763358076998) (lf 59930162520133) (lf 59930162520133)) (lf 3227973)) (node (node (lf 53328528793629) (lf 1062947929088426016) (lf 53328528793629) (lf 53328528793629)) (node (lf 8657575969) (lf 120957285662756) (lf 8657575969) (lf 8657575969)) (lf 7315742821) (lf 7084306412609045069848)) (node (node (lf 7046766629) (lf 122054918258696) (lf 7046766629) (lf 7046766629)) (node (lf 1941725) (lf 9445723842328297963546) (lf 1941725) (lf 1941725)) (lf 2023655) (lf 7822284264148849655836)))) (node (node (node (node (lf 1204357) (lf 8264898036627138740254) (lf 1204357) (lf 1204357)) (node (lf 3020251173) (lf 8117450172732132589576) (lf 3020251173) (lf 3020251173)) (node (lf 14430150867) (lf 8117459193125526880288) (lf 14430150867) (lf 14430150867)) (lf 2072701)) (node (node (lf 9961593105863866925062) (lf 954873083842953262) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1564857) (lf 8117306059743079727116) (lf 1564857) (lf 1564857)) (node (lf 139653010940118) (lf 1153042459476590634) (lf 139653010940118) (lf 139653010940118)) (lf 3211529)) (node (node (lf 18143888236557) (lf 135799081615372) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723570810909) (lf 7305793436785970806798) (lf 68723570810909) (lf 68723570810909)) (node (lf 9003074085041039229092) (lf 8707908158857985982556) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3227993)) (node (node (lf 12953329817) (lf 990899682174271556) (lf 12953329817) (lf 12953329817)) (node (lf 11953940565910645915652) (lf 114362363281476) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 893033) (lf 8265105198911463276568))) (node (node (node (lf 11074117765) (lf 954873083440300072) (lf 11074117765) (lf 11074117765)) (node (lf 103915460010125) (lf 9445723832432693313544) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839052823) (lf 882795691481841700) (lf 5839052823) (lf 5839052823)) (lf 9445872513899808129212)) (node (node (lf 114358739894408) (lf 8265006138411358617658) (lf 114358739894408) (lf 114358739894408)) (node (lf 8120639541) (lf 8707745985290935238668) (lf 8120639541) (lf 8120639541)) (node (lf 8657838173) (lf 8117504248913009967172) (lf 8657838173) (lf 8657838173)) (lf 3162395)) (node (node (lf 990895282651873420) (lf 891811142040076302) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139101174472861) (lf 8707854072781503954958) (lf 139101174472861) (lf 139101174472861)) (lf 7047274597) (lf 3285391)) (node (node (lf 88255274414894044026257412) (lf 999920075568562268) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 126457260597382) (lf 140751448047696) (lf 126457260597382) (lf 126457260597382)) (lf 2056403) (lf 8264898035527627112476))) (node (node (node (lf 13355835527) (lf 9150611973642008690728) (lf 13355835527) (lf 13355835527)) (node (lf 130854635823270) (lf 9395585036) (lf 130854635823270) (lf 130854635823270)) (node (lf 8120967253) (lf 8191291207615796346916) (lf 8120967253) (lf 8120967253)) (lf 8658083937)) (node (node (lf 14429642899) (lf 9372062987713613070400) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 8781641047976964751372) (lf 1531963) (lf 1531963)) (node (lf 1153045214564942032) (lf 8117504250012521594950) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3522869)) (node (node (lf 87421577519247) (lf 15839158380) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575599) (lf 10737762336) (lf 12953575599) (lf 12953575599)) (lf 1117020816129425576) (lf 3359103)) (node (node (lf 8412526037914533249156) (lf 9445363544462503018504) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 647179) (lf 8560009910810986151962) (lf 647179) (lf 647179)) (lf 16980549861) (lf 9297942725255005323292))) (node (node (node (lf 13490266249) (lf 1008916279237279788) (lf 13490266249) (lf 13490266249)) (node (lf 1482931) (lf 8559982881516640485388) (lf 1482931) (lf 1482931)) (node (lf 12839492374438441861148) (lf 999906875724562474) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304224751841)) (node (node (lf 101165808427144) (lf 9150548947436481200212) (lf 101165808427144) (lf 101165808427144)) (node (lf 35738222026781) (lf 120955809267726) (lf 35738222026781) (lf 35738222026781)) (node (lf 57731139018789) (lf 8560280156475442823248) (lf 57731139018789) (lf 57731139018789)) (lf 3162439)) (node (node (lf 53330676293661) (lf 936838890433151012) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557171361) (lf 13153894442) (lf 106115557171361) (lf 106115557171361)) (lf 13429788191944845590572) (lf 900814493674995736)) (node (node (lf 128104447402149) (lf 140746616209416) (lf 128104447402149) (lf 128104447402149)) (node (lf 6376005711) (lf 9445777885523826507802) (lf 6376005711) (lf 6376005711)) (lf 8658034793) (lf 1008916278163537948)))) (node (node (node (node (lf 1335443) (lf 1144024267119116318) (lf 1335443) (lf 1335443)) (node (lf 24741897609229) (lf 9445615746041636225032) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 8707800039481580060704) (lf 1744981) (lf 1744981)) (lf 114852675792889672658419772)) (node (node (lf 95668115988614) (lf 9150593962542034059310) (lf 95668115988614) (lf 95668115988614)) (node (lf 1564851) (lf 936825693676060684) (lf 1564851) (lf 1564851)) (node (lf 139652943757470) (lf 7305793462074738245692) (lf 139652943757470) (lf 139652943757470)) (lf 3178765)) (node (node (lf 51129237069837) (lf 936847138179645452) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557187765) (lf 8560172033800502018062) (lf 106115557187765) (lf 106115557187765)) (node (lf 108203214782563847118798918) (lf 9445795936206219739228) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3277149)) (node (node (lf 8265006124671624773784) (lf 1071964475467087940) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 15369674949) (lf 129755526299716) (lf 15369674949) (lf 15369674949)) (lf 860241) (lf 6420178592157042720796))) (node (node (node (lf 1543577607) (lf 1117002670025932840) (lf 1543577607) (lf 1543577607)) (node (lf 103365704188044) (lf 8781713103371979554824) (lf 103365704188044) (lf 103365704188044)) (node (lf 122609976533143) (lf 1062939679261016100) (lf 122609976533143) (lf 122609976533143)) (lf 115457138711701987074490430)) (node (node (lf 1812127763) (lf 9298167921729048674362) (lf 1812127763) (lf 1812127763)) (node (lf 8120639513) (lf 8191246158425383026700) (lf 8120639513) (lf 8120639513)) (node (lf 70925010313249) (lf 8781587035567761784900) (lf 70925010313249) (lf 70925010313249)) (lf 3490079)) (node (node (lf 52229017165839) (lf 12013797408) (lf 52229017165839) (lf 52229017165839)) (node (lf 7084401006900703232156) (lf 8707908115977032499214) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 7047274537) (lf 3539315)) (node (node (lf 99517413499043) (lf 1153042462899437660) (lf 99517413499043) (lf 99517413499043)) (node (lf 110514274869385) (lf 140752253354076) (lf 110514274869385) (lf 110514274869385)) (lf 1728691) (lf 6420241642551826022428))) (node (node (node (lf 9740061028098481635332) (lf 6862999537914772619308) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 4362461229) (lf 114358605185036) (lf 4362461229) (lf 4362461229)) (node (lf 1549304248956272724) (lf 8781641061171104284708) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 70926889590849)) (node (node (lf 7895918115861830975622) (lf 1008923977697722454) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 94905178124558541550665770) (lf 9445732841830971326476) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1153045214430625952) (lf 8781587036667273412678) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3178813)) (node (node (lf 122608365592719) (lf 846775146571595802) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325087) (lf 114359947362336) (lf 12819325087) (lf 12819325087)) (lf 7449976939) (lf 5829873772398985314328)) (node (node (lf 11745435815) (lf 8707502788712033533960) (lf 11745435815) (lf 11745435815)) (node (lf 12175328519692063621130) (lf 7674728324857902694426) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 16443547829) (lf 8264952078723155656732))) (node (node (node (lf 122891) (lf 9150539918246993887276) (lf 122891) (lf 122891)) (node (lf 1482805) (lf 6936696424625011425292) (lf 1482805) (lf 1482805)) (node (lf 139103053717661) (lf 936857579513495594) (lf 139103053717661) (lf 139103053717661)) (lf 1157564759124410592)) (node (node (lf 85232590831888008332066826) (lf 9298276029010826690656) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723570860085) (lf 130851414065166) (lf 68723570860085) (lf 68723570860085)) (node (lf 107598678076773038304280644) (lf 8560289163674697580624) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3342663)) (node (node (lf 10805829789) (lf 1153019921904435236) (lf 10805829789) (lf 10805829789)) (node (lf 869299194305118368) (lf 15838576682) (lf 869299194305118368) (lf 869299194305118368)) (lf 16980484269) (lf 7822203197156533583896)) (node (node (lf 128104447385737) (lf 8117306057544056471560) (lf 128104447385737) (lf 128104447385737)) (node (lf 7449731143) (lf 990879885126090784) (lf 7449731143) (lf 7449731143)) (lf 141303956185273) (lf 1144024266984898588))))) (node (node (node (node (node (lf 155655) (lf 9298167905236374257692) (lf 155655) (lf 155655)) (node (lf 1044936279962468488) (lf 1044909887320309768) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1712209) (lf 7305793446681575456800) (lf 1712209) (lf 1712209)) (lf 1153058410315186360)) (node (node (lf 1206988890263601156) (lf 9298167914032467279916) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 134702859460773) (lf 8560009903114404757516) (lf 134702859460773) (lf 134702859460773)) (node (lf 69825498701855) (lf 999913472794427434) (lf 69825498701855) (lf 69825498701855)) (lf 1157563659344150720)) (node (node (lf 102814874558611) (lf 9127223304) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738221977629) (lf 7305649321597894688782) (lf 35738221977629) (lf 35738221977629)) (node (lf 134706081112293) (lf 9445777915210640457808) (lf 134706081112293) (lf 134706081112293)) (lf 3342667)) (node (node (lf 15100813471) (lf 130853897093162) (lf 15100813471) (lf 15100813471)) (node (lf 565315) (lf 120958896275516) (lf 565315) (lf 565315)) (lf 16040902830) (lf 963880281621315608))) (node (node (node (lf 4630585349) (lf 8412490009113151242280) (lf 4630585349) (lf 4630585349)) (node (lf 4094009381) (lf 8707800026287440527368) (lf 4094009381) (lf 4094009381)) (node (lf 7852433477) (lf 8707854082677108604960) (lf 7852433477) (lf 7852433477)) (lf 139105067180221)) (node (node (lf 14026924169) (lf 8265006135112823734324) (lf 14026924169) (lf 14026924169)) (node (lf 1368215) (lf 7231970430594467725324) (lf 1368215) (lf 1368215)) (node (lf 53332690051105) (lf 8560280145480326545468) (lf 53332690051105) (lf 53332690051105)) (lf 3326221)) (node (node (lf 51131384569869) (lf 1153019920293822476) (lf 51131384569869) (lf 51131384569869)) (node (lf 103916399599773) (lf 8117504219226196017166) (lf 103916399599773) (lf 103916399599773)) (node (lf 131407277777063) (lf 9445795942803289505896) (lf 131407277777063) (lf 131407277777063)) (lf 3318163)) (node (node (lf 15235063971) (lf 1062958375723958342) (lf 15235063971) (lf 15235063971)) (node (lf 12027664488512300269574) (lf 127556637229126) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 2056437) (lf 9150296715071022415900))) (node (node (node (lf 4765048839) (lf 9150539916047970631720) (lf 4765048839) (lf 4765048839)) (node (lf 3154468879) (lf 7674485122781442850828) (lf 3154468879) (lf 3154468879)) (node (lf 9076798001593970114710) (lf 8117450188125295378468) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 140204578824415)) (node (node (lf 2080579607) (lf 8265096213702441074752) (lf 2080579607) (lf 2080579607)) (node (lf 12953526441) (lf 8560226075896518934540) (lf 12953526441) (lf 12953526441)) (node (lf 123710025212113) (lf 9445723865418042146884) (lf 123710025212113) (lf 123710025212113)) (lf 3162411)) (node (node (lf 105014166282395) (lf 13289021510) (lf 105014166282395) (lf 105014166282395)) (node (lf 9298023808193998979228) (lf 103364428267546) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 8121032745) (lf 3539321)) (node (node (lf 125905424130181) (lf 1153052358504087662) (lf 125905424130181) (lf 125905424130181)) (node (lf 128106595131529) (lf 140753058660456) (lf 128106595131529) (lf 128106595131529)) (lf 8389566517) (lf 7822194192156302082076))) (node (node (node (lf 11342520455) (lf 900822191598682156) (lf 11342520455) (lf 11342520455)) (node (lf 4362444841) (lf 130851279847436) (lf 4362444841) (lf 4362444841)) (node (lf 8255168603) (lf 882808885621522474) (lf 8255168603) (lf 8255168603)) (lf 70926620958785)) (node (node (lf 3825410057) (lf 1135030264822464608) (lf 3825410057) (lf 3825410057)) (node (lf 1126004373065261234) (lf 87970459942926) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15504007331) (lf 9445723866517553774662) (lf 15504007331) (lf 15504007331)) (lf 3547567)) (node (node (lf 1318945) (lf 882803943993278496) (lf 1318945) (lf 1318945)) (node (lf 1581121) (lf 140748226822176) (lf 1581121) (lf 1581121)) (lf 7181459499) (lf 8264843990133075312664)) (node (node (lf 1384489) (lf 108860778528776) (lf 1384489) (lf 1384489)) (node (lf 1810629) (lf 8560226083593100328986) (lf 1810629) (lf 1810629)) (lf 974951) (lf 8264979100320919928860)))) (node (node (node (node (lf 548899) (lf 9150620974244193681436) (lf 548899) (lf 548899)) (node (lf 90068884532267570048622602) (lf 8117414143935113560072) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1843409) (lf 8560172043696106668064) (lf 1843409) (lf 1843409)) (lf 16980598971)) (node (node (lf 1171471) (lf 7084387489496965791790) (lf 1171471) (lf 1171471)) (node (lf 1098979476296319140) (lf 7231862344203410636812) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 140202833862871) (lf 999920069864292394) (lf 140202833862871) (lf 140202833862871)) (lf 3547567)) (node (node (lf 102265051635858) (lf 12013633548) (lf 102265051635858) (lf 102265051635858)) (node (lf 68723839311901) (lf 9445471634152094990350) (lf 68723839311901) (lf 68723839311901)) (node (lf 134706081079461) (lf 8707863122861712195676) (lf 134706081079461) (lf 134706081079461)) (lf 3342673)) (node (node (lf 12953329821) (lf 1071960077420576828) (lf 12953329821) (lf 12953329821)) (node (lf 1459221260487139394) (lf 130854501072956) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 909421) (lf 7896161310237346398232))) (node (node (node (lf 9463472261) (lf 900825489865179176) (lf 9463472261) (lf 9463472261)) (node (lf 7315365933) (lf 8560280116893024223240) (lf 7315365933) (lf 7315365933)) (node (lf 134155184283844) (lf 9445732852826087604256) (lf 134155184283844) (lf 134155184283844)) (lf 141304224522429)) (node (node (lf 14027071629) (lf 1135017069340753972) (lf 14027071629) (lf 14027071629)) (node (lf 1515577) (lf 7674728317161321299980) (lf 1515577) (lf 1515577)) (node (lf 70925010329681) (lf 8707755023276515573828) (lf 70925010329681) (lf 70925010329681)) (lf 3293455)) (node (node (lf 121508719763613) (lf 98415820488718) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115557138589) (lf 8781587005880947834894) (lf 106115557138589) (lf 106115557138589)) (lf 9076843046387410583718) (lf 3408231)) (node (node (lf 55528894308389) (lf 1044949469739221043) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023044231) (lf 127557308317776) (lf 127008023044231) (lf 127008023044231)) (lf 2056439) (lf 6641584557038233780252))) (node (node (node (lf 13355786375) (lf 8486511172588747358248) (lf 13355786375) (lf 13355786375)) (node (lf 131403384938639) (lf 84671790792716) (lf 131403384938639) (lf 131403384938639)) (node (lf 8120967255) (lf 7674737337554715590692) (lf 8120967255) (lf 8120967255)) (lf 8658083965)) (node (node (lf 10268893319) (lf 9298167925027583557696) (lf 10268893319) (lf 10268893319)) (node (lf 16711622825) (lf 8191345237617185357836) (lf 16711622825) (lf 16711622825)) (node (lf 123710025113761) (lf 8707908145663846449220) (lf 123710025113761) (lf 123710025113761)) (lf 3309873)) (node (node (lf 105014166282383) (lf 16577593424) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362592287) (lf 120956614574106) (lf 4362592287) (lf 4362592287)) (lf 128108608430249) (lf 3391869)) (node (node (lf 6641602578041397330052) (lf 8117197971152999383048) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 647235) (lf 6936696432321592819738) (lf 647235) (lf 647235)) (lf 16712114405) (lf 9371720694350722990108))) (node (node (node (lf 92919001325701) (lf 8486367059599694495788) (lf 92919001325701) (lf 92919001325701)) (node (lf 1369129474180087848) (lf 7305604284502109274124) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 68725987057693) (lf 891820483057057834) (lf 68725987057693) (lf 68725987057693)) (lf 141304359002305)) (node (node (lf 101165808427158) (lf 1144050658216755320) (lf 101165808427158) (lf 101165808427158)) (node (lf 1548349) (lf 107761669537806) (lf 1548349) (lf 1548349)) (node (lf 55531981545509) (lf 8781713137456840015942) (lf 55531981545509) (lf 55531981545509)) (lf 3260741)) (node (node (lf 35736342749209) (lf 98417296883748) (lf 35736342749209) (lf 35736342749209)) (node (lf 96718788228421268288241696) (lf 127554355527716) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 8389501029) (lf 7822176175558769311768)) (node (node (lf 57727112224777) (lf 127552476479496) (lf 57727112224777) (lf 57727112224777)) (node (lf 1810573) (lf 8560289133987883630618) (lf 1810573) (lf 1810573)) (lf 2023639) (lf 8265006121918684200988)))) (node (node (node (node (lf 1335429) (lf 6420241643651337650206) (lf 1335429) (lf 1335429)) (node (lf 4094009387) (lf 8191237149027105013768) (lf 4094009387) (lf 4094009387)) (node (lf 14295916691) (lf 8707755003485306273824) (lf 14295916691) (lf 14295916691)) (lf 70926889492573)) (node (node (lf 9961593105864873598986) (lf 1008916279371497518) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1515687) (lf 8707601870102859120652) (lf 1515687) (lf 1515687)) (node (lf 123160269340830) (lf 1044957166320730154) (lf 123160269340830) (lf 123160269340830)) (lf 3227913)) (node (node (lf 33537319477275) (lf 846775145632071692) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723570745373) (lf 7674728318260832927758) (lf 68723570745373) (lf 68723570745373)) (node (lf 9003056068993060733092) (lf 8781695135152958406748) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3277145)) (node (node (lf 15100813465) (lf 1044942872669356083) (lf 15100813465) (lf 15100813465)) (node (lf 14295834821) (lf 120959433146436) (lf 14295834821) (lf 14295834821)) (lf 1056877) (lf 9150548914451132366872))) (node (node (node (lf 13221798021) (lf 963880282695057448) (lf 13221798021) (lf 13221798021)) (node (lf 130304812884133) (lf 8560289124092278980616) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609976631495) (lf 936838887815594020) (lf 122609976631495) (lf 122609976631495)) (lf 9445872510601273245884)) (node (node (lf 114359947870348) (lf 9298023806540972556346) (lf 114359947870348) (lf 114359947870348)) (node (lf 4362543129) (lf 9445615748240659480588) (lf 4362543129) (lf 4362543129)) (node (lf 6510321697) (lf 8191291225207982391364) (lf 6510321697) (lf 6510321697)) (lf 3195163)) (node (node (lf 990895282853224588) (lf 1062947927880466446) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 103915996946589) (lf 8781641049076476379150) (lf 103915996946589) (lf 103915996946589)) (lf 66527500755045) (lf 3359091)) (node (node (lf 95119098552483) (lf 1044956071842349148) (lf 95119098552483) (lf 95119098552483)) (node (lf 126458200121478) (lf 127558113624156) (lf 126458200121478) (lf 126458200121478)) (lf 2056371) (lf 8412471988117571960860))) (node (node (node (lf 13355901063) (lf 9150620980841263448104) (lf 13355901063) (lf 13355901063)) (node (lf 130853629116558) (lf 103363488743436) (lf 130853629116558) (lf 130853629116558)) (node (lf 6510256153) (lf 8707800041680603316260) (lf 6510256153) (lf 6510256153)) (lf 8658083905)) (node (node (lf 10671546503) (lf 9372081002112122585152) (lf 10671546503) (lf 10671546503)) (node (lf 33539064422427) (lf 9445723834631716569100) (lf 33539064422427) (lf 33539064422427)) (node (lf 1013431976714698912) (lf 8191291226307494019142) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3408183)) (node (node (lf 105014032031887) (lf 16577822828) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575583) (lf 103364830920736) (lf 12953575583) (lf 12953575583)) (lf 1049465172316979368) (lf 3383707)) (node (node (lf 8412526040113556504708) (lf 78074452492296) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 745539) (lf 936833390257455130) (lf 745539) (lf 745539)) (lf 16980549845) (lf 6862999529118679597084))) (node (node (node (lf 110512261243017) (lf 1117002670294368300) (lf 110512261243017) (lf 110512261243017)) (node (lf 1532083) (lf 8707556834106585333772) (lf 1532083) (lf 1532083)) (node (lf 12839492372788973043740) (lf 1044942872669356074) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304224751809)) (node (node (lf 32437673631771) (lf 9150593983432754987092) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723839311931) (lf 122055320911886) (lf 68723839311931) (lf 68723839311931)) (node (lf 64328745918533) (lf 8707854109065387671632) (lf 64328745918533) (lf 64328745918533)) (lf 3211591)) (node (node (lf 10625756967207516225564) (lf 990890335318802468) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 141300197728441) (lf 13288128554) (lf 141300197728441) (lf 141300197728441)) (lf 16980484325) (lf 7822194189957278826520)) (node (node (lf 128104447402121) (lf 9445426594857286320136) (lf 128104447402121) (lf 128104447402121)) (node (lf 7449747535) (lf 7674584212968361459744) (lf 7449747535) (lf 7449747535)) (lf 113643749955258445950943288) (lf 1026930676673052700)))) (node (node (node (node (lf 89070240841860) (lf 6862963506918730334248) (lf 89070240841860) (lf 89070240841860)) (node (lf 59926403964965) (lf 7674737322161552801800) (lf 59926403964965) (lf 59926403964965)) (node (lf 6241820755) (lf 8781587015776552484896) (lf 6241820755) (lf 6241820755)) (lf 114852675792889672658288700)) (node (node (lf 9597722761) (lf 7084387492795500675124) (lf 9597722761) (lf 9597722761)) (node (lf 1466535) (lf 990868890009813004) (lf 1466535) (lf 1466535)) (node (lf 1843297) (lf 8117450201319434911804) (lf 1843297) (lf 1843297)) (lf 3195149)) (node (node (lf 51131384569883) (lf 936825696293617676) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557187741) (lf 8707745986390446866446) (lf 106115557187741) (lf 106115557187741)) (node (lf 108203214782563847118798886) (lf 9445804943405474496604) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3293533)) (node (node (lf 1335331) (lf 936857586157355078) (lf 1335331) (lf 1335331)) (node (lf 15369543813) (lf 130855037943876) (lf 15369543813) (lf 15369543813)) (lf 1056849) (lf 7084261378811794538524))) (node (node (node (lf 2617319431) (lf 1135017068535447592) (lf 2617319431) (lf 2617319431)) (node (lf 129753983254668) (lf 9445795890026731372552) (lf 129753983254668) (lf 129753983254668)) (node (lf 1108007568553951430) (lf 7231970443788607258660) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 141304358985967)) (node (node (lf 10403111059) (lf 963880284305670208) (lf 10403111059) (lf 10403111059)) (node (lf 12953526453) (lf 8707754992490189996044) (lf 12953526453) (lf 12953526453)) (node (lf 8657838161) (lf 8191345268403510935620) (lf 8657838161) (lf 8657838161)) (lf 3211553)) (node (node (lf 52228882915343) (lf 12013830180) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298023808194401697964) (lf 8781695092272004923406) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 66527500754985) (lf 3252619)) (node (node (lf 125906229436579) (lf 1044957171353976926) (lf 125906229436579) (lf 125906229436579)) (node (lf 128107132035271) (lf 129757271130206) (lf 128107132035271) (lf 128107132035271)) (lf 9224480056518695862450) (lf 6641602571436743295004))) (node (node (node (lf 1188963496369373188) (lf 7084360466799689891884) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 385069) (lf 120955675049996) (lf 385069) (lf 385069)) (node (lf 1549291054145634328) (lf 9445723847825856102436) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 8658067553)) (node (node (lf 1253401) (lf 1117010368754810966) (lf 1253401) (lf 1253401)) (node (lf 105016045559963) (lf 8707908114877520871436) (lf 105016045559963) (lf 105016045559963)) (node (lf 6913040483) (lf 9445669823322025230406) (lf 6913040483) (lf 6913040483)) (lf 3309885)) (node (node (lf 7010483411371519295630) (lf 882803943590625306) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325179) (lf 120957017227296) (lf 17114325179) (lf 17114325179)) (lf 7315742819) (lf 6346382606463792283672)) (node (node (lf 15503532199) (lf 87970057289736) (lf 15503532199) (lf 15503532199)) (node (lf 1712325) (lf 8560172040397571784730) (lf 1712325) (lf 1712325)) (lf 16443416757) (lf 9150395794262824747036))) (node (node (node (lf 221195) (lf 8265105209906579554348) (lf 221195) (lf 221195)) (node (lf 93091568025198314593337380) (lf 7305631306099873546252) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1135030266232471708) (lf 990900775847247914) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 1157564759124410560)) (node (node (lf 85232590957989897477251082) (lf 9372063005305799114848) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 33539064438813) (lf 140747018862606) (lf 33539064438813) (lf 33539064438813)) (node (lf 107598678076773038304280612) (lf 8707863116264642429008) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162443)) (node (node (lf 106113677910173) (lf 103366105989162) (lf 106113677910173) (lf 106113677910173)) (node (lf 1153027620231151800) (lf 15972810794) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 138554371768492) (lf 900818891721572376)) (node (node (lf 128105521160329) (lf 846751500763217928) (lf 128105521160329) (lf 128105521160329)) (node (lf 5302181903) (lf 1044923081459843104) (lf 5302181903) (lf 5302181903)) (lf 1153058410315284712) (lf 8265096193911231774748))))))
set_option maxRecDepth 524288 in
private def p21860 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a9c65e87270dc20f1c01987330e4236fc2ba4c8197b20f445e78641190238a46098df319aa0da40928de91bc2383424c849f1c1f11d438d80e50e961afc0bc4e0d827205647074de99826049464083d11572383435386e10e4237a2713c59717692f665ec8cef07e6389a714c5991751389e5da85971761337660e859718412f6666e8bd89c4b00c40fe81d89c1f304c5f08c7d06d203fa677ccef19b6167c6784cef8b2e166466f4cdd8c823754601c09b0b112f667078bce879f0fcc1fe8d09159602ec1ea83d301121a9439387330dbe0f3c18d857504fa13ac27c8c59006207f45ec43cf80560f3c2b7868a97b309040ec4bcf979e336c1fb8cee979f163c2cc8cdc94db2f3c53e8a6d02322aaa5e7cbcf022a048c5ec4bcf980604745e74e2383e2018a710c6951c3f1d2c34f4e1d86da2e42709c0231c25386e38e87350ddd2f4e22b847686af190c128858882c70d5c70d816294e7039402f4a6b94d6048408b812514e529ae5e98127023e29aa5e9ca8302362f4a07fc2d701fd0ba613b82e89c370a641be4e1994ba049c5d546dd845e1b7270bc4150b7d3856106800300bd384e0f88d488e731ce42d140ff87aa0f4407f4e11824a2eaa394c01b03a51af639486bc8887030c05f84428dbb085c64540ff863203fc35a86dc9c1f0ff41f98bb29c1b0f540444dd387fa0fcc60f8dd31595382e1fd83f31759382639a86989c0f00ac278868a9c0b12dc2394e0383e21a5e072806280cb1cfc34b806380ca00040314e01884636626ffc2a506f937f63518ddd02f137ee341867d05960df26fcc6eb0d7d0b9e13b82e69bef0b441564df582a237ba6f9ccdb0c3633526f8c36902ed37be2688dc69bdb192424c4deb8c821622307c60f05cd37a625b84749bcf0b241be4de5894a11d26f1c2c706fd37661ea83d31bb1378604f80a3143d377e37086a69ba70f546e94ddd8e6a1b026edc5ef0885376616b820e9baf027402480ba9bab1904264849899033204652821b18d1320611782171901374e09080889ba3008c0434dcf8bde17ac24e4dcd8bde17ac24a45fb8bf616fa6e5c02300c11ae639a86b89b9312cc2608c0a9b8f190424c4dc5806601e26e1c78d08b623ba6e0c1e304a936fe23b84eb083a0e826dec37306f60ab26ddc27b04f2007a6dcc4b30982308a6dbc52507760ed2680c4bf198d1b3e39386ce895712ac68084a90966344a680c4ab19f6128468044ab895612fc25a8cf2829f052c0a782ac9b6b1c9c3994db3806e0e82079c2cd01e536c606a84409ae317ac1af8d708c9717ac3254daf859e081a6d6c27505860a32172c27705c91aa635487490d25059614c829502c936ae01d8da9810e1a7c3a5869500bd1c1e38383dc9b4f1bac3854da58056368e043840b1b431a9c370870e85cb0d7417246038bd2180a6cfc73f0d2d181e2f486069a8b17a46a24d9d85a2351207ec469027e03f26cdc18f07011bae3a586ea9b330e1c6cac02b1b2a02126cbc387010e36561c88d938d4e1b843794d918df21cfc3564d8f8e461d2438446e58dca1b9c3a946db8eae1b6a6c6c36104a52d2608e8b488a0314042df4d6f8bd20b3c6b74d8b8bd235ba6c4c5b50c65361e1b1858697170d641bf46d5824e2e2a347c68f0da90a0613882809b0b09d419882bf0bb20a326c1c29704a5360613b861105d935fe13a82bf051935f636987429af71d2c35f4b47968e04745c34d798bb218ca6bbc68f0dc935d65f58ad1022a309239bc5e90ba60b1430046918d221cdc2d14d7389c614ba369c7510da535c6308864a9adf17343004b4582462d122dbc5b7055935b606e82ac9a67047408a8b5e84b309dc12c42dd84ee17ac30885be851709d4145428f84ea0a3a139c60b04e60b7212cc6111a65095e12b82a304b135ae1668d688ef71dec22a87769ad3034407841e5834a079231bc1470286043c13b82e70b5e0ab2144c275051118d631b85a70c690bae13b860f05d5359e2f780d1082a11022e7c5e90b9e1e526b2c27705c9211e2f48846870b169c2da842c81eb108c57a40ed81ea0a640764381870a0a541c04d63859a081a376c73f0dd9212e163820705460dfa3ccc2cb0c0d1c4e375874b0e2510be2f482cf0c0d10ae21585ab085d1e5e2d385b50851082613d80d31a690816102829704111e5616786048f271e543c9879708921e62424c2d10c0d211e16886049087210c42588510892211a421c8431092112c4224843889e115442147958f1e1e5422587908f1f113c22a878e9ac3173c2ff4d5f81020832363c7490d8d35761c384f1004e0e4a345c0870d421a2c37683929ab7022423a8d598d46355e39a871c9aab0e1c27c802d07251a3634686ca9aa71bc4362c7270d8935463a586c89a9f092c04a4d379a6e1b22361c0290d86021e03d80869a9b00b46a5c1eb1a9301040304d478aca09241064d458b9a180a04ac07d0129350e16483829a831d4439c46f58e921bd269fc6c70e921a7269ec043012934ee040809507a6083269cc7490d5103a607482ac8d6b1d2435a4d378e961aaa361c1b30d421cfc3614d358bda077c1564d3386be0bb20e3c1bb038e007a42bc2cd01a2110c078804f00ee0ed2298c5eb0b06078c29845358a6a150c42b4d3183be153c1d6852e9a5f062c09b4d2d81a21102695c4df0a3d06de0db81c3003d) (ReplayFast.packedGroup 6 0xab26f9c403027a024a6f4c35d05cd37861ae860e9ba700ac2788dc79ae6021269dc247034234ea6dfc2d905b609f26d8c5250aad367611480869a63174c6984d679ace1afa382c4230e093666201813f012d3656015822909ea021c6b9cd930725359e3558e1f010d358613f8d5b8486146c2c34d4788660e9a6a0c07b043215946e88ddf0e0d34f60f380609a630b143014d2d803a074a677c22903d633bc18c4d2b858a0a32685c27f1b221afa684c22903d61cbe6e88e211b951b9e0a2809c89ff1cbc37384fe9a0b0d6c3074cef9c42374266ec6290b7d1c46352869d0d1a34e43884ca580120252640cd3f0bc92f665e786ab1c3e02225e8c69d0115141e0be809c8a03141c2804bcf848e1afa515c66b0c6528a620a84408e9710143a54a278bbe36b2074c0eb01d1288e21e80dc8f1f118c3c749f99bbe021237dc4f50725120624684810df525ae2eb863290af1bd434948498d1a357a06bc6410929034e06980d7003d1e6e35580928133026469b8d5e8f3306846af47958a4a0ec23c7c4a108e51d5e027801e8eab359c1d94751848e1b0435580948d83354403e8563048e1b040078d5e8e9f1a4c37a83a68d9b357c36687068e9700ec6a74503834e140a37fc6ff0e5d1d26015874588460e4239fc1a5003d1cf632086828e77008c042473980560e4239ac4330e2d1cce29285868a4308c46e845038a061484274472d80760252393c05501391c9603983b28e47021c00080948e3f158c123820e86bf18441af82e681fb04fc07e800701251c7629283b48e3701546db471780860e9a38ac03b0d3a34e404a4711812a00246af470580f63652381c41510ad1c0603d8e008dc30e1c703463b80f6366207ec07f01f917de22d878e841702041054211810208422f3c5e71a5514762f3851c8a3f179c28f4391870e0e42107c081041d17960408d46872b0e1c1ca438f870e0e3a1c9c3870725178e2f185f68757179431d43a987120eaa081c07f020503ee03f80fa820301fc08043a587120e9213fc3890751025e03e809684e309c413f409180fa024204cc07d0131024e03e8092874f0e241d3408580f60212044c07b0111022e03d808a8c1f09dc30746c98e8a1b22366c6e10d991ac637086b08d831d2c36040118e96004237fc7510e711be63a8874e8dcf1d4439646df8e4e1b7a36ec7350e2d032639f80c88db31cfc38a46d78e7e1be2209c74908251a263a486888d971d2439145a38e7a168a364c73b0b45104e388841287bb1c0c1ee46c18e020f72359c70507b91a2637f83dc81931acc06440118d12004235fc3ff00fa34f235bc5e91b391a9e20c8db08d3f17b46b9469b8bd22122345c5e91ac119ee2f487988cf317a43ca42ed84ee0bb2302c5e90c0918062f486008bff17a42ff40c584f60312146c275051914be2f6852e835309e40d4463d8bde34c231ac5ef1a5910fe2f7843e888f17bc22344418bde1102222c5ef0889173e2a885ce89031cd439244438dd61a521fec43307ba0e9c380874b0ded0136025804c87ab146c2ab404d809a0ab21e7c44d00bd0dae370869a863301046e5429181ca12dc0bc422f808229ca02ec05d045e2e1213ec2910b46350436b422f87e6166465241d983f60ab20e8c27d0482005e0ec801703a10836015868a80bb0174705805d17460fcc1fa859919d105de0ff82ac81ff0a4437386d880bb2f6407f80a1014a05dc31a8cef07e60c6470c83cf0dba017412087cd031e21ca02ec3f3079e0f541e8826d06d62b34515808900460104353869f0dc21d2c390869508ea11dc22b805c82ef03fc05280a102a22f642218e1902ee37bc1fe83d507a633e46848acb145208bc30d808900461a9434f87270e961ccc36586df0d2a15d42758d4903ce098c13681eb0636316413e83d507a63234120820d033e07420bbc15102ed110e07f815107e605de6f78bce81ff2f6407f8cef07e633741b486dd06320f3c09283810c6a21cc0bb808d0fe50f3e30c861b1a150c6667b859719f505de1c08241026e1f0a07fcbd919020fcc6df83cf0c82371c24f8c8107e61b745ec83d10902027c31e867b063204e40ac80ff088605dc38d847481ff2fec07f8bd0863319ec1f98679063118f6320863c8d331d2c35b467987e6110c68289e888870fcc511867901ca098c0bc80631c121b0218cc3d112d6306423a871f0e4e1b7c18c82d517f60b5c5e881110886127233dc3f307aa0f4c1e8826d04ca0da460c89f908ea010438f871d0e4e1cd4365869900c2000c1068bfa8c7b0fcc36e8dd306d2162412183f307aa0f4c33c861b144e18f4645467987e60f541e98c85144618f602080e502f21afc360874b0e6a1b2434c8e14890332041f986dd17b202ec2408159013604cc12087bd04c61eac03a87c48903371c24f8c8107e60f3c36e864107fa2f646eb82510482120431e8369026e1f3433c87c28c7b0f541e88c191ab62a02240c2410c9a12046e98369026e1e6c3e787c30bca0d4431e867b06fa1d543e582af058e1d5c2e087ab0e82151c2fb4dd3983a186c60c4dc7879e19046018dc7079d36fe7088b5c9af70b1c1be43cf99020ff41f98bd919f2307c684861b06d204941e7809f145234161e884b71c1d1c6e6bd871a879f0ff41f98d090b2a34141178c1f024a0da430d83d307a202ec6e983cf0d4a)) (q (ReplayFast.packedGroup 6 0x3a721e7c3cf074d3c561fa84a308153c4e20e88fa9d6f0fd475b4f118be2156a787c1230e013c3611886e09afb07c46be8d5c9e17009c74e4e7d87a2102a710c3f31cf9384e0118e131c423b6a344c38908c60fec3444f099b3e1c347524f07808229aa782c0410d3a1bd45354e578806395a780c6e90de634e41b5809504c601826a9cd53072534ee0f582150076009469d80609ccb107439c4d3b8d2634e434a8d511a7535f673286f29a8f105421f43298652341223dc47b072e10aa536cf011afa392a39fc0590e7d29ae1fd8d468c3f034407745cb8c16187a140c5cb0501170e5358a6c8577170c2a282bb0bc53c0e2e382808dcb0ae42e082f70c160dbc372861c9e031714138428b8bb20a2a77fc5cd0bfd1b1e1ad858882031b1c35a820f04160f6c0058100851f0b042ee81c5051d3bf61df871c858b174c16286048d670ffc3594efb8bbe35fa5ecc22501152e2e10c8bd88ce30b2c3388b8a8407077c1014e6788c6399a77cc12301113bde018828303f2073a77ac1a10bc936760148d9c9de70a0c0fd81ce98f33b9463c4ef186d204941484eef859a0802776c2a704011ca61238c788d7710c41db43d981be05e21ebc0130e51084602783b4801b0f5c00683d91dda0b5c35d868d04213bb616b811f02013bae05f8143021537c60928df09dd3015438e4ee783e606940e74ee5848e0252771c50f0a0a16fa770c1870139358601983a09a93009c38587090e1a1bac37a8d9f1a920e4a38bc3ff0e2d1ae610c80868d67010c69c86f51ac202521eec1d3002e069c14385be80ff01fc2b1822305ae0f7435986b90d1a04040058ea09cb71cd40218e5b0df93b7e01383909d5312fc2054e5788c61b2c69c84a71be604f401c8e568e2f1bd469c80430e2e024c2188ea89dbb010413f4b8f83d601824fccb8f17660f844fc4edb8462021a717c023024638ba766c5090afd27e65dd8ecd179227e45338b8f17663b6c756c4231d5927e65c783e517651c8623a89f90e413b6e1ef8b9e9db310dc76ac0c308353b365c783e317652f1608e8700971f3b545338ecd042608c4116859d0b3e08a45e48b8f178a2f345b985091daf18b42bf4ed58b320fc45e44ed3973e3b462cc83e917913b3e091847388e60222766c59917923b341f48b9e9d9b23ec21183ed17753b2e5dd83ed1d9316645e44e0180ae3802079c07101e53b1e0ac81109d8b1f9c3f782f10fb93b0e442845910f53b0602a83b29d7f004c7074da98076008c6d44de9821e37a40854ebd87e63aee260840a9d7300740ea4eb78962102a75ac3ff0e2d3ace1fc840a80cb01943504eb1876a376a757c4410bed371e185831105fe227a42ec85d10be1efc17887c290bf217417a82fb10bd21ce1fa84a9081521a6292858704a6015422083b690bb1f0442e830710c90d0613b82750681218e6e3887310c60bc44344dc79b8e219417e885e9b8f0bdc184885c819f033c065801e9887009c02f48df8056021a097c12f0c5e11fa1a0c12f06f218bc1a040fd8d6a34e420180fc91bb00ac6e348b981aa007a3c5c5df051d1e1e11682291885114e3c384530f12113c3c5445388a61144472478791ba1e1c22d88de862b0c5417d88b89d5b08c447d4e4b8b8a392a6cbc68f0ea523ee0158d9691ef17b42f5858491eb00ec03048f380ae0ed23c9cd390d7d17de3c985f711e6114422688f691e723d422b88fa8bef11642fb845311e53aae026807891d73aac2a1854711d53aae41e854110753aa609c84969cbb397435144739ab211ca753c04304fd3a96259840a9d0f00ac743412b8256042a751c149092d3a062b7856d1d01386e1c88e1b08e53a862b182109d3f01041d34e9d8966108c2058da707213a6e01580849d3315441014e978026006c0eb4e958786013c38e4e938d0a1a0c2e68678841b0e1c10643ab8c120eaa748c34f06dd3a3e19d8dac9b1f363c2454e8d8c1a192a6f2c4631bc915c627986c2899315c41c940d78992035a745cda11cf13a260118e878246021273ec0231cf93a161f984c11d0708bc73b840a9d030f746ab84709cff17a42aa4e7d810e39ee70f8e7b0e16102a73dc0410d3a1a8437a8d9f00be11441d3470f8d621c3a73cc4bb081539de1b5870e9a93352413f4e758c1e04420d9c1a1036539ce36b870c9ce3054424c4d498a723522737cd391cbd39b600c80788e8b009c3a24e6b87261bc437986c506d606cc734c00900c1399e219848c9aa7354c0d94e6586d60182731c4651c0939862b186889cbf010c1ff80929cbb355c7024e5b8d6237ca72cc6410b09395e24684310765395612580969ca7158c10d8d5e9ca3091c727c5631abd37860878de1021539360fe81d49a9f10146a74e4b856a178a724c2a704a9391e20a842c8f3711241d3401180fe0e24021813b00221e6a702c4231c0939160f084e70351390e219887e9c830364222471387221c4c22f417783ee05da2eac5d50a2938fe20086889c7b35cc0454e3b86b60b9a71cc1230e0938de1278251055938d60ad8e3382ba0ab2718c4191bb538be717822e8e9f08bc02083fb08661d3a717c6951c3e1cea716c439083538ae21b841a9c5306fc00f4e1580a2014c156470587121c12707c01b03a934fe2b18225042234fc0444e0d893a125c705c64109b93826710822e9c0f10ec20d4e0180b2) (q (ReplayFast.packedGroup 6 0x2f2064c1eb00ca367205ec05d017a020c05d40bd825e017401580bd01c2032462b8d731b3903860978bb1025e02f427c8b6a817b04bc05e8c61063502f602e831b046202f410640c98462083205ec12f16ba0c6c2788031009204bc5d78e9503fa15bc2b6859700ba08c447d842300563b6c35086ed0d3a1b2c37a86a50dbe13b427884eb0b0204bc0418ba3129225345d58b79176a038409c80c91d7602f40e840e18d421bb434e86f50d4a1a346eb8dd504862eb42648a6a817b00ac76d86a10dda25344a4823111f6108434e86cb0dea1a9434684ed09ee13c42758581027202f45d680c987f60e9a05ec139129e25344a58949046205640ad8b4d1c660abc14181d5033e393c69f82451b7e011405e80e1086a032218dc12f176107465c2836903a20c6a097c5990dfe166402e8f79138a00ac2cf8e690d421bb439c841d08462f2c114878718b604bc6324bcb9ef62efc0a88def1795271602e8f7917e627142c88ec8938b16647b3859f014a00ac1c6808711f61a74350842708461bd46cf86ed072627147bd8bbe938b16040d5853302a2373c68a8edd19c601540ae87271352093c4e24ce399c617ec6784d15946228fe2fd8a3e938b37bc4e28e2b1a392fce2cc8bf31a4932660ee8dae97e7166402e8bf30b3a34841fa84a9193236925f9c05d1ef2167469385fb1e5a34545e28bf29ef3166402e8f671ef22d8a7bdc3f5095236927bcc05d1ee213046d283f307ee020c5d48f759d2a02ea7b8c5991eb53dae0fc8d349ecf08645be436d89820fcc6d2417986da05e279fc1a7003d3aee08a8bad02b22d32741c3570559326610c8c989cd31ae46ce8c3c9cc30afc1564d278b3e16746934e3f8452086461e45e78a360e9202ec05d0142179a715c5250a06132c21e84370932191c285c5bf0a160a422f3c5e714b938460a8809c9c0b160c2aa45e780ba02842f34d559ce629aa6a4c4f5042a3cfa5e4c0811cc117ee0a88dd485230ab40ec85fb0aa904ae0a2812a846b0d541bf405d979201747b58b5d176227a44e080ed16d603941c683ef085633b43778ddd046a2e141b48e11052108d611a8bab08462de410d877685230a445d54ced8e8a2eaa630c58f176527060138d5509f208ac0f586f31aa60dac734405d979201747b549b99c0a0f4474e49a987660edc29283cc8e27130401383f31d051aee29683b680bb166402e45b18e161bac76f870d1b3e1c2437a83f31d3e113462145198dd61d12246c02705530fcc74e405d96c63dc402e8f450b3217a42d885a505520a6c2f6838d1352123410085190b3a15544e0448d804e06ac2c883ef137229cc38587090e1a352437586f51b3e3b7c1c985c91db901767b8805d07de166435d848d00aa1c4c0f58f770de60dac34b47138b22009c62d8c63097616743898c60891b123475d46bb8e1a367c35d870b0dd61d1462d4ce99c5616fa35dc1eb0d2d01762cc805d0dfd10260408e3e80bb3dc401383ef0b3a3de475b8ebb07e6102435d8f7500ba01545dc8ced0e2714941db843101ca3d9a35dc0271a1e348467480e50846015429286bb0e253dd611a8035177233b42818ba900aa05742928dbb076e10f421b81d91c660a0c00b850b0b7e191c2c24ced804e0e3467683cd01ca108c02a8f7507653de638586eb1eef1d145dc411785ae045c3f14f7588621c4a76ec3f300823b7403081e909fd3dce378868d0f313dc62cc89f09edf191c3094f6d803a075a28fc3a5008e13fe26f84ff0a3d3dae05d8bc9813e2f22719ce37013a07947194bc9979229727b4c42b0bed39261528e489ecf108c3894f65817e007a7b1c27504f20752144c1c105820cdc1444bc9813e179a37fc591179112361f98ba888cf00b474e43a7891a10cc23383a68bcf166453243a7874a0e9c000804707260e442f385c908421bfa7b0c1f903e60ab2264c009000213246af4f5f819a0ab27aec563043e1e6203fc465023e01fa692c5910b3a34927adc59d17853d661ad82549eaf00740e7415d82ba3d56128872683b307d40ec4f53817e04420f2c52703c934ce02480311b752d166998b45169d38a60e68e289a5b00546964f5184ea09e40eb4f4f8242049c60c4f4d9ab2022a7a5c465023a11d27a4c1591e8f027400c81109e8b17b42f78055076d3d0e0a2810c96af2d7c0938b569b27022c6c983909e83108c4a84c2f894612e46174f3f8342354a79ec5ed076d35261f980411a9138fe23185651c7d3cee13d8277021d0fde1fb89f89a2712c42628d129e73108c47d4f379b261ae279ac3f51d3917662ec828c9e670f341da4f318506005a06cc5ef01b20ab2797c33f020a0d1a773c62d1d1939fe2f68e7e9cb7048c46e4da78726369c78a4d53805a354a008c3ff00211b0610d86c08e470fe439146e58cba1b926e3c3ff1cb5217e6e3885e94e70fcc73c4a6d804e29ca381c5ef0e05288e15a8a6c801b003c006473587fe1cd2209c05714450e2e1c584128e3f086c38f4ea780623b9a269c3ff1d4d04be269812e9e5b05246f74f2b82ba0d8c04e478b85861e2a747c5d91d1d1a9e2f786a69e5313047594e5d824639747434d879b0e1612793c02b1e4b0fe474e4f238a1a36ca621c04118853c861f98edc9e3f04a416f814702111236256843307f6123278ec70b1e313c6e77582ac9e330fe47524f178056) (ReplayFast.packedGroup 6 0x23c14f829d05260a8404c893f0b1606bc12380691302222c74a8d951309162e04c857985b2243a269c0ab002112c62ce898487a316744a9436d880e02d212ac3e912a904ee114821912dd004614f829d05260a8400885991225024e38587091c3e34e4391406f880e02da034c13b0492092c4974067811e02da008c011127a167c2c8859d00d2271c4e1873313560fcc1f689bd1d16019a034c3ed0b22024c49e80670d46355c03489bb00de0fa44ce406f824600ac4dc40698b3a004403483f507e6162432089bf0e66268a034c0671c3e1c2c49e8e7900d101ae037806b003d01a60338e1f0e16004449e840b096237ac4da4067812601a403380891b3a044c4bb82370ec100461e8801107da0fa44ca401187a2167c00883ed1379004614f829d04aa16741e884d300ce24f400880f907da26841b6892089a70fb44db43d180ce24f400884d307a21c2c70f8ef9121d134e2ce859f053e0a7412a80670022101c1f984d312a60a7c14e825507d203e448c8f39132103e614f829d0b7a0a8407c44d393863dd44d543d19cf224f20b8c41f0d9104ee49c8247130d01a60088069047a101c09d8d33016d04ee008812d880e02ea08bc03b1dc901a6034894281f3149472c886880d3101c008893d00ce0a74149837d06d201a405d409981320864116897e81330a7c14e82930542222c10b891680cf019c049c011121d02361e88e1a80cf08644a0402f846e1424712401182e23a840088963130200bc04f892e805f0fcc14f829d011e010c129802f0d5a34e436b870909a63adc2c8851b0b3e260c4c3858b0c822622017c27704f6024c7598892802305c4008806712c200bc2cc896c80cf05c4008808d127e00be017827904ea08e40e780671b7502360b8809f1d4202342cc89a6811b24342cc8936802305c404f83eb02e20264096802d1d4200444b4892d07e6010c5e786ab0d5a34e437586d70e120e443cd840a80230a7c14e825307d605c404c812d005a08540d08ea10af2045c1238011011a06ba008c29d05260df4150827704ea3cec0af801106d2223c44682fb0fa1004613b898d12ba04ec008881901f21e7208bc29d0526085404c81710af20df4498836900d2023413b8f3b022e24aa034c06910d515e614f829d04a605c411d8929048e06be034885a825b0854750829f053a0a844b38991013e24cc1298247104e1afc35786cf035e04b411d815f102d06be4b3829d052609d41be898b06d209bc44681af0af102660b88ea107d6256c4b3899b1322158c1f98099013e24ca04cc2150342091c41380430131256e203805d0b3225b44d38937121b39bc5e74171880e02e41f881708ec30a74149827704ea0cf41a2862d070505c61f5840700ba2512096c12d1e7505b669b8f5c82d305b40b881690fdd05b63c1816d0ec1224e77280930276256a42cc90d03d625c22bcc27704ea21644478893111a02342bc82fb00d93ace09c81109d4300bc3ab4e6f9a721c24794495f9cde1a72413c27704f604e409d811112bd1146228840a8eaf09e413d87568fe70124413406d8fe60bf43f1406980d201b46dd4e7b811a04da734c2d718e1398634386830bfa19141564e338d46355c25b84789c571a84713cd9f14d936fe0ac809c9b63056424b4dab93fa021a633c1a11eba3a8412182d51e8d255e0ac810a922b387c3858ebc904f00cc6dd44f389e6209a119c0d10889088e1118233044230d2111cc3f043a319a07dc22301f5244e4ab89550559222e48a8913055922262118a5e904f2224413853f111536861a38f2f026136262d58d88968f2d1c08d8127169d34fe3cc83d309ed17ee2fd8a729a4f0444085812905cd344e25d8d128b6f048c5d545af8b5e16da692cd251aca2172692c7bf021e1f0c3078d2186121f324bbc961024625da68ec4231771108600b8d2d084134562118bb699e30c7c0884ced88ca2f9a671c3f3081532960918b8698cb108c5d54c57824e1c025f9c0e516c52f9618487da898f131c38b46378c6e042a5e8c02b024e3d3430c8de497970f2c2ad49fd87e639ea1eac4eb07a90b6601582d8938b1c4475942458aca091227cc8fb005636ac1fc84f893531984460494f88b21f2a4a6c3c30765252616880ee8f0f0d642c4471188923ad236fc5ed0bd21562122c02b04891b56176833e8bf7368474345dd821e030c2df456d84ea39820f2c05303c903ee16b8ea1001603ea27cc4571b4913de2608da489db049c08d8be4899317746d644359c0210f41db44278daa2eda210c325021d0f3e0938bbc874f108c4fe431b877e36c216dc42317490b6604383f900861a746d288fb0dea1e6a157c3ad0bed09362f485eb0d0908961128b78848b101412681d18e22021a0d1c0870d4a1a743468d39194a393a097c60f06be1a0a095c3f509463692080c4231909039e2118b3681c70b5c08d810117a102461218139012103862118b5e817b01041e7405d825e2ec409780e103a2017411880bd00560e3412282af00aa26a435389e91ba223ec10686e10d4a1a842138423084213b43468d9f175e25244a68bab0a4a04ac5a6858704862de42b18e4f041e00240d182db05b2017c2d180e701c603fa157c9e91ba21a745d186f51e0e2eb2122c0bd025e03840e8805d00563b6c35086ed13d233b42fd8e2683a304bc63040e1814a)))) (q (q (ReplayFast.packedGroup 6 0x1c546e8492580623d8a07cc7f301f1248e2b589218042252a48cc05d0fe6264a07cc05d014a03e20b6c24702da2f3a48bc21919290e6e1cd842a92271fe42a387b29023086c1188a988f4720443d188049023198c32f88108a7f14fc1148219187124461ac864a92132d1442a8a5e8b6716cc21641d38062074a480c0a700b921565288119149d203e115880e90a72e5c0918b588bcb1794569822b1529203e10d8a8c901708a47bd41d383e6074a401cd75100629d40918bd49007200c6ba45b78b6e2d72401c119023a2a1a3dccb530bea2d422a2cbbd023a29a229fca95042a2a7a29bc10d0471121e29b8487101914de29f87b70a6e1ee229fc53f0a8a202a400c4a91b711ea65c88b89095e2e12071c22101c51aee02c86ba8f47196c3d141d3834a074a244cb470912295a3d2c5090ab51e8e4088663100d17ae5ea8bff150e301416b82210f8114ee2f585470a761ee22f5c7bb0a7a203a2b6c49b09062e2229ac5eb06b215b2244cb47149e047c52f43cf879e29a2243c80f0a721eea242c8530a6a215448044838906121440084891011121624384851005120e3d287a309061ea2482c5951735240e2cc858f197923fe16680f300e23bb2253c2cf1d310d0609e84a708c60d02479c0291b4523460168f248e1f3c94000870e914b12ec44fc1230119224e2328bd31e95185e30b8de48e9f009c3a7488f9b0e3a32446c0271ae63742445ce89024637f239ec13d0e790a2e0e0828a90e339043538110811b108c0468e9c88130e1c20446458c8a0d8424c485f83da07ac51744e589ca06a242ec8b305e2233a42cc2cb0c09215629e885490a7151c29d854110a5188e353801f075e036c2224621804e35f22d0c5890b0a078c297431784a20272145c2c105150c4631085a10c450c0613a82c105590bfe17f82f906260c443f442ff85fe1f5c18b88a485ff0c0417f87e0907f0c4c180889e907b066c1be42f385e60c3418288a48e1f3adc3878df29077015470880ba906f00946a5483580660ef4027807883eb07ac0f88b6e83cb07d40f2482f897630ba372c34b0dc9141610a8ef4834f14140d3482d81aa38c2415c02113651b3604086cc87bb3d8c1ee475184361d42414c9a911cd11ce25b84728e77008c4fe873a8e231bd43884827808619042c485850486146c68544e787f2139a28bc4a90a2d206670f8f1c8eab08644ff452b877a013c0fe850d1b8a1d546b044e9804a2e3a0d3c1a70a5613a240bc2191e7114562dc85148fc7361c12945198e961464355479d8846048c7198e868ec316e42d4842c8e7b101472a472391e628a238ec2311c7d1b266c88eb48d5f04745a546558c72122a328cb49172d1796114823118b5178e4448a588b7719942dd45bd8ca2195c32788d28b77198448145ad854216f4220458b8ca2195c43845799c4e1ab228bcd550815139e254840b1ce61cd20d1c231048e068a269c05d016912f609b810c8963056424c448189a21cf2214c0231c123b6a1e8c023011507860f084e70a5d0d06201843309023ad217dc5d11c8d0ad60cc82c90c3d0a7e42e885f053e1f5c17987d8853f0c1417c87e285030a043ee429d853a0a7c466865711fd0a7e32a866911a90a7633286630ca22342140c2f906221f9a13ccb61176e048c53142558062383c03c40378a2200dc0e9404d8062074c1608f61009a3d920bcc4bd02f108e620c80d5018904ee10c8ef881f300444c9409980aa0ed2010c02104aa2512030c0030bc900d60168f348043255412a802100c2167c2c8859d013204ec01a802707e2249449383ed12423a741f980f9123100d614f8293040e00d4491413b87e2241204cc59d0b3e255412a802100c204ec04c88fb07da3d0204cc0830426086404c857f0c5a262209dc02b09d614241c98f3713090186484813b05260a7c10084070b3e164403083cd04f207ac4ac8027002216b414987330a4a161407c86031c0a13ac1c986f31bbe0dac11c88f5124e028449d427992fa03e44bd40618b3a16442cf80110b7a0a8413c806112fa25ec3ca85251cb21102030c591004e07ac14084eb07261bcc1b58061001200e46a9871d042a261a140c277105a09d441580110b5a0a4c2de855b0aae180c2928281131e0d0421489bb084620d2140c2f105fa20bc33b883e84f316ec2d6829304ee09d428b860512f207ac415882d107620f427d82b50bc61d0c369828105e20bec417818f0f6504ee149829f0402101c2dd85ad0b7a0a841e58ddb0276145c30288eb12f226940f583f30b6220dc41e844f081504ee09d8293053e08040088279053a353449f429d804e1a5434986eb0dea0e4c1ea8f2084f30a4c14f8201053a216448c80a11302094c49a8247105104ee2de82a11bb6009c149829f040204ec11c88fb0d3a1a8437a86ed072613ac2ab851b1e4225c442c80c9089a20da122c6030aa908e609d8086835f07b46a4403584f209d401a8239039d01a610c8244804325540348021035e24a41fc8e9d07da25420d7c0a5002101a60088069014a24a2034c95509a60a7c14e8293054201a41e884b11222222c10a81ae89630f44269813b035f1d5c0d743d189a609e413a8237005e075c275890f00560e4c3798ddf00561ae4258406992aa01a41e8827904ea142472641af8af2251a034c29f011e0a7412984d3047a) (q (ReplayFast.packedGroup 6 0x11a409f8d990d561a646a8800b0205207e1f783f1103e21042cc8c171e321c2469c8bcf1801207e40f886490fb34e43848f1890cb166458148418b32309a005c00b041501fe23184a308e90036006807e903f207c04f89de907f223c2c2483d9c161272413ce3512d10f561f98ea48727009c02d84070e161c2437586f507263c841e583d4903f166440f8b6288a3114474f481f87da207c2cc8b62903f2d6c1f8881f104e008c528482787e6294432c893c903f2a0c01186591b5507a60f4893e903b3c2441b469f8b222d922a4ce771e29077e259842312861d120b7c62519b905ae0ef85490d3d05a60b4817302de05ac3b345db8bb6385a0bac17514b9113e46188c1089e22fa1fec38908c60ff23fec3bd1d8114e644188810a7220923f4c30905610cce0c783331cf51efe0ee858684f309e446e8a628f2716645dc478d853237fa3c5c075040d1dee02182711405171e5c28da514ad0ac62e382b11b2e1872151c297054620f23a9ca65043629523a8c0711ddd1d1e30685cd14551d0e0cc8d428e8300ac71e470784960924588443585320a9c10342a1854210d2381c3590e0d1be6186883e8b77195c2dd46e380560e4a36dc2d11ad1079612781e4851f1734147404d84ea0132369c2ef1a4909361268e608d1f0ffc413421f843e319a21ac29908691a0602e80b886a70d4c15f831d06fd19de193835e8ccf065c26e461f882e2dd22ebcb9d0b322e521aac3550f0d172e4088b9c8b8b194452c4573970a39a45ee447d98e6091c58c446f8042264a158c2b112510d1663782191559089e0c783448447088c5538227151d116e10c8c8288ab086401582471acd105e1ff800286df085c552434d8d661c221a4c02b072223ec374825f0f250cde19b8b90867316742c88d28866f315c59c41c9837a072400f4329809e2532178c16d153d01b603682f106121fa2192c7bf1a421f0a191c41708590c86215841a862304a40a4810c861f18fc309430b859a37a2183c0271b4d0b3613d80c31dc50aee10c8b7885730a5c1468ea68503050c7a9422585021f22092c50914c504860898de10911041611281050242049452f428f8cee24b2145cc6517290a261168b9084e7207c136886484e3100c231875084cf0eec3ca4261832a379a112cb5714a1080e3bd845708b621f20bdc21b14f505d61128bb0820b04146528961155504165ab8a7c8097012c7b240f385920d5449582ad01a21272078c45711f5033646280cd116203cc0ba887901e20bbc08288f1061e0bdc3fe88bb1b5a0a242d3884104c238ec44c41059d1e0a2c3fe884105ea0ca2078c17510f2033445880f311de23a40788339144e0412078c17510f223bc06688b101e21d0c37c88c511d2199c47886810b822e44190833711761ff423785ca82eb03cc47780cd116203c43a38d770e861be43a086db118a23a433382b902f605d447886810b822e4410187fd064622ec1a5860b04e6086c30e420388de0c44133857310820a3c476417582f60b0c13a8e8f0ffa05d4497836f103a0d341a58267113222ec4208953064a060c4b2417b861a0c2c4788e8f0ff903ce6e188e881e323a44bb88c511d2199c079884101e2099c43c40f3889e03cc47040cd91de23a4066810588aa236a079c0711ad5033647788c511d2116c3c68667019a113c47080d11c960c1c2e282b902f61b4c34786e30ea604140b38175096e1ff415d80f311e21a0442085cb1722099c45d832710f105ee2998271035607b442082cd04061c0a082c8c508b61e34183866705723a441b7881d06920d3444c81830136360c30f40cd91de2314474845b0f1a0c1c33382b90e8e35dc08287fd125e2074066818301e605ea082c8ef05720c1c3a38d7708b61e34333810502ce22e40bdc26d10810416748836f103a0d241a6834b02f6033444c88bb020a026c0af4307860e0c243fe88f10577115446d844f08fa175c4b840f188aa0aec46d88ed03961e2a035c2cd019e01ac078428b86720a2a4bbc45b0f1906c62a081b1144525c6216841511c1187e22d844f0f1a187c47041ad8a8e06b4511432d857e0cb41be432984c222ec194889892df38041db496d976e297c4f58e13174925a670a809c85670acc7814967832a350a2f6c2bf065a0dfa0f1c5ed03c60ab24b1c58503c616224b0c12514ad07860f0801e83471aa447a40038462091c0d18563000600046af8d371dc925761238c34901f203c38e8aa3042a2a5a4adc2fd0f7d203e38e880e92b31a9c2fb495584523ce24a9c1dd125525460158eda92970de424048739c3e1c2c43943b18bde17b41d844438886388a4a3c0271cd525161518295040d06ce27a81b292871bbc3768d570e1a39f42384941804a3a12409c03b07f2009c7804201858e07741004809886e0eda32cc21916a9194e32988130cb22012329c6530cce2022310c03b0c410ed602c852d076924fe2c884ff1e4124f62598da280c3086403086b89277108c49cc739126f1bcc6ef893580561ae45aa49338c4e16fa498c4d71bd61372335c66b1d1924be0b58e90925b0b2c300492b86c23d7a494c5c7061209c247fc33b1af122e616688ff00e203cc0d582a7144614cc10347078cde0cc41bf45d38ba634aa06dc0db117115762ae84050e0d09de13b827b1d8d235e2de85bb11ad249e02a8f328e2b) (ReplayFast.packedGroup 6 0x207613f8591117624f41f983a31b4a0b642cf881d11be1a7437a88fb07e600ac073892f1d3a317a49fc0a515f124f61f982291b3a36942cf869d0dea0e8c40e82d911f60fcc01580e7125e029474e8b38925f029446dc8fb07e636942118f7b08922cc446d83a481cf029407348bf9d3a1b6245dc27f11760fb42cc838d080e24bc22a8c3c917709fc2cc822905b2258240ec4c1071d1c7674e84cb827e14fa13fc591099609fc5cf45e58c4a19fa265c59104fe3b42178c591027e299a13fc2f107e60e8c13f85e50e3a00a4114881d117e0fb42cc84ca903b0bc438e822919de00a413f85e507e620746d180a51b9120761f9893d14291c76178827f0bca1c741f6859918951c761f983a3188e12cc205870b1c3e1c74052893f071d1c7662384b307e622ec4fd45e587e60e8c38e80290452207445f8d9d1c3e1c2c1148cef00520fcc1d185e51d5216646d184c1071e0fb451f8a38903b1c741148cef00520fcc1d1881d117f368c2608837814a0e3a40ec3f30b32368c25983e914611c761f3813f07e60e8c38e80a507d20e3c260840b0e16387c40e8c5b101e3be240ec2311df22db238ec3e913c2008c4fe871d1ba109fe178827f07e620745828029045216646d18b1f09660fb458c481d85e209fc1f38ae9005208a41f983e90b32368c2598b348bcb0fcc45f42f184fe04fc1d1846705e2290c547881d0bca2ac240ec13f07e612cc205870d1b3e20dc05289ca85e30f9c1d184671282029409f834d05e220744e4813f07e620dc6cf870d0b3e3a9456b481d9bea04fc1f98acf103a2742178c59907d20bc242bc3f3106e215c74f4941827e0fa42cc8a4a927f04ec61a46558862195245dc0231b46152610c8c348997312c6778a1a87b3079c13683d900f10bc609f8ad313a6152441b427f85e222ec1f38599074609fc1c78f290e16387c6ce83ed189509fe49f84cb0e2e167c34e8d9d04fd24fe2738c491b3a1a7469c859f179e01ba45dc2f1027e0f9c2f2c59907da2ad21b6c13f06d90d3609f8a5285e30d341788043011e0fcc2f28c471b3a1a7469c847d012917961f4813f0bca166462d84e7005222ec687490d90323672178c13f069a2ac454a83e905e22b4a1a6c34d1e31240604780b491e31c2c3868e1f1b3e22066e8885584d2372a389c59f15fd1b664a08b348a2f19242c4413f87de04fa230c59f161d09fe3478c4c827f04fc1f583f10b322e7209fc083074600442cc890d091a0fc405589f0825b0fcc28b40df81be338a092c4f1027d037e40988f080231674008406f98ea1a3c63d401188ce0e3c49f897b025a00445318407016e14341e38d61083a07f40248dc501be29cc38686d909763c442304011825a0e3c4bd84670e2624fc531806f07e639e42cc827f024a004213fca4b12022ad2008c01103fa12ec203827f046e00bc2f38ed70676108426c88550f931ed413487c884ff12ec2038137020a10ac26b85e30ffd004638486f507e600445218e9d000209fc28d85850c82167c526401183fa39fc281801103ca260411b802f0bce34b414382830c4e16fc4408e3708720c824c0c7090dea07f425d83f3080e04dc08289810a3609fc00082a914b126062aa85850ce2190426e897f91de1fba096c93f025925f65e78a9e92f724fc52f49718b0619fa49fc599071e25c448683f107e639e43848d39127d25c64b883f115f525c61f583f1080e25c2486c3f117711c4e389890d071e164453987091a722bf45e78b7e921b0e3c2c88b37121a324a4bcc2371dad25c602e8b9c9283017466147138e2624a62c88a668e27166438983f107d62e72389c09f071e1c4c494446788ce25042cc897092ef167c55b497187da29924b2c3ed00b925861f68953880e253602e8afa82ef15346c381769287017459e494187de119a494c59113e51e4e2c88bcc88cf24a4233879300df023c03749298b32119c3c98a4b15be24a455a859115c6250c1c78ad3152e25044e983c70976101c551823f101e06844a6838f15a612ec1f9840702b2375c1218e7910ea1c2c26e8d510c82082c24e82d5105a04424a6c4d710e9250e1c78ad3152e25044e98a77101e04641e3823f02621f12494c40700b91e4e2cc8793125221f643e893f979e2df2494c929013e2bea497cb0d00ba312a05cc08f017124a62cc838f13e216644a08b7091e33b7c41b87110d25231600a8e6c88cf119c1f883e914b11ace2cf8d1888cf0fcc35983f108cd1ace4628a5f071e3af438989eb013e1aca462c8f11189119e2338a5291e30fcc233859116e523161c78ebd0e1635444628bbb0a0a2dea1c9c70d1b3e0e3402080271a7a0e4a477c3691c3923b62cf8ba091c3164466246b38e121acc57a48db8a363962462c59118b9230e54a8d4d139d0e3e1c78b5a917f12a46d148bb87e6021c6d1869d093e1c5a45cc6f7075122c625988f29133162404d8498911f139406d438f8b320e3c1f48b629107190426b438f8b320e3a440c011080e38d46eb486599e2042a234c82f18550e3e5b1838f07da11a45ac45e7846e3b32234c5e708d121060608ee2903f167460743d58112387c38583d48d3324ec61245e7926a1a7437a865911f600ac1f98da30b3e24ec1f98c2b1002190422485e70b0911a62c8893b18510e3e40f8a50827f108c1c7410389ba125a005c24705ae))) (q (ReplayFast.packedGroup 6 0x13f60148b6a89cf047c538448d8c7e19f223fcd3b153911ce08d8b4c88cf0474449444987da1122159cef911be30220dac1531bd905e60918d9d0d463774352868d0d8a068401482190f32038c2b385690d221b44395874d09fa18740da82b302f111260088bab08920044233846d87d22e52233c01105763ce2228c4a51599112600883f114b908861108c7087e70d7c2c443d59e722e521d3c12308e50e8e1148219186d0db63e2818f10d50d2603687f10e6e1f6218cc60d0cda18ca16cc66d1d1909fe37e86b108cd08363f1858683df13d40f7894680df01bc56341e98f6e15043dd41af94aa06bc529413f8c82133424c40df842a2a72037c1af153900462cc801101be04fc1f38bb880230044037804107e623c4752406f8b3201bc4f8813f87d2037e008813f004627f409f801100461ae45ba859901be023c037836c81bf037c09f8011041a387c46f827f03d108361f986950dee1c2c2288c4283d308b45c640df802208341f6813f0082037c0d5840700ba16740f4859f04d223c42738b430632338c089862f0d2a127c23f86eb1cc904fe2fd840705b2023c09f806f01690b66037827f080e166436b427f87da0836106827f07460b642cf83a711c10b660218011069223c416c8ce304d21c44349831887470e8c13f848d0b32194a1d1c01104fe1ab4246865084ff0834037827f142a00440378455140909fe037827f13c908360378011074608341ea8c9f142a08b471043d5841a00441d186510d5a08341d1806f00222854506822d07a9083610683a3091a004406f81ab0b3a20740f4420d8a3e0e8c2cc801100de037c1f9846d141e08b446f88fb1b4a083434e86f5089111b6093875508d9147e2cc80111d36387c3858ce30d3a1bd446e863b01be11262e481ab07e616442ce879b0892147a36bc05d13b90e8e2cc83a30ca7037c5ce82370b3a2e6c2848ed711d90e8e32980df080e0e8c36c82370dae1c142bf862d0e2614cc00880df035607a42cf89168e27167435947058082004427586e30de6377c1b588808daf037c11b806f0022281410c820d0b6213ac76b43a3802201bc1f9846d091a0e8a236c8fb08da3692329c6530bf61ab639d80108ca7004474d86a11b3e1a7437a806f0c7600ac1f980bd0e0a27aa2fdc06f13c916c62cf8a3489cf004474d86a11b3e010442a44cb8b3a28ba1d1c21913c5018670f8d5100c101be2cc806e84ff09fc008406f8b2201bc1f383a300de0fa443e8bb8874701bc1f3806f07d200441f983a309962ee457d8b7d014a08641c78e8b0111132e5dc8afb024620da19bc59f17210bc60918bba81cf194c3f7406f81ce01bc5ce40e7866e101c4a6806f87da039c5ce80e7173e16c407382f100de167c1d3ccc70d1e0e9a037c01109ce132c3288b8b0bf619340374651824e2e022fdc0111716167c63d44cb81be14240fe8011046e00bc2f3833b084219445c58b7485e30e8c38e801107e62e5c1788e7881cf0cdc20380e7002200ac1f988be81cf039c19bc01105b20d2412f86bf0d5a34e436b87091389039e2d8833700220e8c2fd84cb071e039c116821918d9039e07388fa8997245426545fb81be14241d182371dae17ec1c780a515f917ee00885fb0b3e347a19bc5b1002200ac1f983a30e2622ec1c780a50b3e0cdc74e881d11be1a7437a88da866f0cdc00848bb8e2600441f985fb09ee2076116821918d51c4e06f8509046e3b5c1d1881d071e0294389481d802217ec2cf8bbc8b6316c442b471d903a0e3a2d8c5b10e3a0fb4008845516f91c762d8840707da167438e45b18b62215e2ce8b9a8b6316c400884551e4e2dea2d8c3a30b620e3c2ce893e903b029457745b18b3a16c238ec943199d16c600883f30b62330463b8e8b027516c600883f30bf6324410c84f685e31c2c70f82f08997004401585fb0d72324a178cb7502762e5a008c011103904b65e78aa080230fb41d1812d02ce0042096c599099604b4178813f0b62139c56d80d70b3e2b922d8c3ed0259132e2cc85b1025a04fc20383ed099516c61f3812d825a04fc17883f309ce16c4567868f15ae1c7475445b1825a3c643848d39025a04fc233cbcf14a904b609f885705e20e8c1c783f308ce010409688bb14922ac456785b11d5237d456b48bb827e123452c4467827e0e8c1c784671391215e1f4881d8b3224ba38ec7091a7225f2265c4cb15691c362ce8a628d93005475c4467814a290206bcdd501ae04e421886c91cbd037e2ce80de874f139c65f43938946368a1a6c365062d0aa60748d6c84ff00ac15440df874e0d3413f83a708ce037c1f6802d07e60e4c34a8d9f0dd61c341c88ce31d3a04fc4e7844910ad0e4e016813f07e6230a06fc599027e101c1d18adf13a6132c1c980de88cf164413f859907460e9c233892f0b3e00b409f83f30e3a0fb445d84e7127a1a3c40e493d9d3a2b3a45dc13f07e622ea38ec02d07da04fc1f980a50e3924be09f8a6491873a7446148bb9d3a2b5240ece9d15ad1c7674e8a488997017452543a784fe0fcc0158e9d04fe1c7445d881d099623ec1d381e991be1a846cf869d0dea23ec10685c90b3207a418c481d84fe0fcc11483a3103a13dc1c7481d84fe0fcc015822905b21c7445d85911d3a08a42cf8cef1466276c51a8f7b1bea28b238ec81d04fe22ec1f9802b0e39) (q (ReplayFast.packedGroup 6 0x92063c025018e00ec68440c78b3a00b4037802502820324102821d1076090c29f8dd10d4a1b3c063849f01e21acc38d8d00843b343438d8cbe840b0fa458c40c9805a01bc01281410192031a078c0290c821614258852517d6217c64880e304de329c1b3862d0d05032611480f10191031e10280c7166614942c286410b3e2ce2063c83b0486031c64885250b3e16143208c94840b34343998243018e323a0a0c02d028202d20fac677022106be1fa80550a4a16141db86390862363c2054141804a06bc012806f005a16740fa82051076090c25982050052050429285850c82367411486a51b461a341e987990b3e282a0a0c029140e36741148140840b28dc114871b1e72285a0fac4b300de00942ce802d03ea20ec12180bb0136081438d8def018e08a42cf8f3918f508161218205018e07ac114859f193613442fd823d104907d603780250b3a07d4121821d018e325a10ec71b018e255463a41f5805a1c9c39980bb030e05f40a2820503ea2fbc08e87b482831a94346879907a6368a063c029034208746e88da308da1a92012ca5f004a118c25183f50b3a01bc21280551e2a1c243658a630a4a12ea012c4b307d2107c0f5806f084a16742b58021083e00b401284c102ce3d1402a808f0892160426d87330a4a090c12782510b0a0edc27a81511bea0a84323848f086e38dc28084f7102a213c2aa884d05960b4426f88330ee214741a780c70e621af40a044f78ea208040ce8113011a25da27ac02515422acc10a893d0e8a0f4c7b944db95b208141e688390b3e134457044c1805a02ea25dc5850caa0eda236c3d31091109601680b4883f00b44e4406f80de11245d2406f8976255425d841f096600b403784491b3a1a94346822903d600a46d1872f0b3e0f4c00483e9195a32cc6f582431abe31ba20fc4bb035f128c1fa86ac823308a46d1406f88922554037409390e63672037c3e9142100b6037809f07da107c0d78119005a2dac74a8093175d107e0168a5c835f00b42364179823a2f5a08cc449174600b601681191d2a19b208cc44916d200b6037809f035e00b408c84db02f2059c0148e951b3a08a435286a11c3e1a34376870b0df6107c1f68803084a13dc2cf83d31a3237ac1218799192110960148704883f3adc79c83ed1a1905e608c84db005a06bc0148e950ad60fa46ce82291c3e1c2c2ce8bdf1332265c08a8eb7098233241f68cc108ca167c1d3872119a6109420f8deb048605e463b44db823200a40168e9500de136c05283ed1b3a1a8437686fb0d31136e0168e9500de02941f4881e823300b474a870c805b01bc22484db071e1a4408c86d712ca00b46ce86a50d1a08a41c684f507a6167c6738deb04861942016c691005a046426d88a5071d0466348802d00de136c1c781af089229bc4b2811915751a4622486c489b7029403744bb8892296a0d7c06f089202941f686910da200b425d81591bae090c26d8e95035e1b6429f88df0d4a1a8434686ed0df634fc64844db84860fb426d8a5b1b3a1a9434684f71e720f4c328c79918fd12ee368869107da1b5c74a859d0976343456883f50ca112ee01684bb113e3a540168f3515b11c1625d808c8daf0fb434886d10dae08a4224838d0db233841fa84f48db312ec016889e8daf0fb43688449005a2af479a8aba8da311241f486c51d2a215a362c3e917251ab611488f28d2301bc1f680a5071e3a541f4881f0b3a1a645434651898208a46d244bd89320d7c25e411989760464046406f87e201ba27acabb09ee32aa26dc229042a2a6a1cac38109b625fa037c06f016d06ce0d98b1480df02ac03741b3993a31bc5ed800b1959024e0f682290056367435286a10d8a1bb4049410199ea341c5e88cfc812713d40d98101072901be04986ad0ca23a540378b6b1d2a36545d7406f80de2a4a328c3e901262e52111cbf50e3a046c5c8409387da1ab41f486d101263a54382874d1d2a1c1439d8e950e0a3654574409384461b4435680931d2a3c9c2ce8b6f04523dec2cf8d0d0bf634622a4c6bb0559024e36886ad1d2a0fa436c809304521522049c6911e32257404942238da21ab474a83e90e56088c328871084473a5436b82228e3b2fd407e8d228daf00ac1fc8f270e3a237c70f870b0b3a329c5f58f7b1d52343468c8deb0486038c648422384461b5a395c6ad0da21c443958e950ca319443a6cb091b2a2cca328c6510e7725545b746518ca208a4574465195d21944576472b87f23a543958f270e3a237c70f870b0b3a3aa468c472b9d2a3cb4793871d0b3a3dec686471d845208b462047118da21ab474a83e904461b5c382c59d16391b5e74a86d70db3167466046d79032021c0448029024e30fa368c3e90d5a3a5452c8a4114a600b42ce8f2515a11ab61f6844907d21ab46278ca908922ae41148f3919a91ab622483e90da21b5c01586ad08920fa436886d708921b644aa82291ef6167c67085fb19cd1b6601584490452237c70f870b12aa2c8c65183f91ef63aa46708ce71e5a37ac5f1824301c631fa36bcb15188a243465546d1948a2ab455d88d115211ab65838f2518a11a461fc88b08cdb16745b7465387ea0fe459241af835e298a328c1270ca1034e06982ac82e310940b8465189ea1d0230ec37909a917ee316894a8b9308dc79845679ab201fa28fce750afd) (ReplayFast.packedGroup 6 0x99413187b089eb1eb413687d088a301b42188481004a15fc1098031009e36ec1f48451091213bc2738b85171212a425c44ef86be1b1c6b244b9970a2e241fa840b0e16387c04485c7154d1146240804f097e3bac22886830c860d7c7b086c9021d11467758187021a042c35380c90d921aec17181f90b5d10c62bf804f004a00c408280b70862174c0e08687069201e2218c3570c9a00942bf8031009e36ec25f81ab0ad60c4c6b284e7170a10c41a4806f0c82200440387ef0fba1f9c30587e88863013c12a8ec1047206da1a4c4d71262190404d821c862705541af85890b0a026c08586c9017e3daa0aac10d021e0554080cf610d91038e3e687c10f961b943e1406d804a02d47a280550176069c2bf83e9042601b413a85d3039207040718313069204d46cd8507017e041c0618e37050a16fc3098f6f0b0612145e3810105cb0b9447e8665119d04063d484b902010d262e981c30f4612240a28f4306a60672189c5d30d0e19f40c7818506be14dc01f40e380aa06440cd81871dc2038c0e1820506be160c0868239076d070e5c883cf03d22f1a071c0551dc210c433f406d87d202d402a80bb038601b46cd817d0322141c0718c99046a10c414e42e58cc2197c32d88cc846b2f1c2ce8bb481c7015418b813507d2009436481111a4e0d7c2d385850bfe038a08fc8ad1156115c3bf40e3840a00fc1d688eb178d01b60e183e9004a02d405d811f00da061442587270d92090c11a810b059612240f487a301c501b605a80bb02ce15ac0ce809b028a161c24482e50a5a0c4c2f88daf08a213bc03683490cc21f82277c59f170911465c8806d069209b43d7411f83860fa42bf8025016a015405d81670ad6066c0c38ee1062e11440db8c9909de359411c811f076e160c10244ef87d23d0c1af820517220f3c1e684e98ff62f943f544518d92042c27741c3804a02d402a80bb06ae070c09a818f02fa06442838687025e32643648110838702ec05a8df506ae0fa42bf802500aa13a427a81b7086a070c13d845107a636bc34344f5804a02d42bf83e906ae02ec6fa84e909ea0614364810b091235941e684f709f31fec3f282fd0fb513de1e68b85171212a43fa44f5816a02ec0ce814509df1224276c3cd09bd13a605a80550176066c0c383cd1d821a9c0db810b0912137a273c06d0fae1f8417b87d889bf1ecc13687ea89b702d40c18f5483b7076c27f436f8ebe253c3e3430989560c22144cb9105120dba265c02b1b2512e625784b90b3a3432260c41309a9055e0ab8316897f17bc79e40e781ce2e1219bc337170912ee2f28cdd0cfd126e25f84b31a3101fe03f830902021c4c2cf84a31a4501fe5c28b89172201fc25789a888ff013c47b820d075a0aa2184c30910ba22f2184c47f06120bf445a447f91460bdc453407f970a01fc653446d86c20444234c2e3019111860e4857e88b3239446c84590f11114614b81a5069e0752071c0e3172110c62c1892681c72fd464d8a3b19a62b8401380e2884b258c1298588883f0d2c5c24101958e040465c42238d0e18fc66e407f80fe167c38c8ae104462d0217fc2ff17090f6e15683cd07690d3e21a834f040d0c361b982350f0d047e5c8811f06190f561b0864904390d861b283610b110f4e47b8de306f636f41a7cd350f7d047e1a7811f15ad0d3e093811b17d90d2e343833686271a1c3d18b91061b01b43ef87d90fc21b943eb4221996a088465b8619094a221a182c6870f462ed217fc4ed09ce2b0a17ccac308a22b12110c221155d0bce17f87cd12b61f0215bc64109a21a1213ec29f17220f34137c7eb0cca1fe208fc11f14f107a60f485470a862032073cb89172212bc073423d91ee00742bb8f6f19d108762c283ad093908563ae87a108b21e9a0d7c1af10c61be445482f9116d082e10588dd1741082e56e8ab715ae0c1c4ea42058b7a235c2dd865b11a907be102820b11660c1446741eb83de07ac56788dd197d082e189830d114d08164308887061221b20f7c4af0946331c46e8ad683d712e45e041df9bc215fa0d7c36705e6218a0d0c7ff100a11643b341419a2611a2078c105026e1e8a06fc03b080623d4354809481930d7c36382e680df0d5c6fd406382a6192424d405980b2083201fc3cd076500961f88024805b083415384410d750096016802516d500f662b8b84805b00942248ba3004a00b406489cd007a11fc523403d80de0fa401280c9155e246c48f802d139a1494399824300aa0fb41db8a9d158610c40f587450846068410a86f10dd21bcc6a986cf0d1a0dac27d84ef0f32082c1ed856903d613a41378063000e00f401f82b706960e2c13e40c987d200941f6822907aa2eaa037c3e900dd031e02a86e7017501be03780251729024e3508d9f11e901be012802d00de2b1c06f81ef139901be6ca8baf004b0fb4016802513c200945b6802514a600942248b69005a02d403780250126128c23181af0cd9024e33683e90a4a31242c286410b3e3132037c02500463cd403780930cda008c29285850c823c9423040939616024c27c406f80de19b2049c219187501be7a280550ad600842928585076e01bc32384370a023ce4109857f0c2a077a037c81718750096016806f004a050404980c70a66132a063c0c7145a0fa44058a14818f28bc29285850c8216c2049c0c70126))))) (q (q (q (ReplayFast.packedGroup 6 0x4bc24c84aa818f07bc12781110502218c1128e370df20b3c06383d3051109be03680b5004a23dc4918145026a15dc1b980550176141c0c8817d03d22e14137812f066d09be0888281044a38dc167834a844b00547ab4209861e3b8a0efc945058e0d3a0a2c1e9004a01b428880bb016a01540a2820903be38a2104c02500da07a405d80b5028a122427782090aee066c012850f0a220bcc1128b91125a1e8a112c19b1bea13da104c02500da07a405d80b5028a122428883cd03871fac13587c4828b143c0a28f430aee3bac085835f02fe005400e82090ba607146bf82050cfe070c14482158f5609b43e14209839e0b3c16382050cfe070c1448325172107a62bd806c83bf08e401f41c3879e2e420bfc0c90c220b8c4b185ae81cf0d8410440c79b5e01fe343867d02fe0d7c0888f5304f636f2036c0c700da34bc012807f01ce01c403981df09121adc0e181950429070e03680e700e2009403f8d2f03be122406380730d6e0e0410a40e780fe01b469780bb016a136c0ca81830c1e1c9c1278d631e86122426f83e9079901fe47b80c700da34bc012857f07d2084c0738031009e01c40398757076a0ecc33381c3032a060c07580a501d21a6c6f688eb0c6a1a9c11285b508c218dc064807e838701cc6978381020a1a6c10a40e787d2031c0368d2f017602d40cb81830e4e093c6b1869b079a070c47582250f45031e036802501ce031c3148dad03d201c418a41e9818e009405d80b503061c9c1278d630629031e47b802503d200c4027875700e608441da83b301a2031c06c41e9817602d40cb818300aa1c9c34186870b061b6c1db4165804a069c05d80310605039e130819506ae02da06cc6830d0e190c6fb40c781a2065c15a894912e224c2036c0d9026a04dc0be806d004a031c01880a501ce15f40fc85d903ae00741a940e7804a04d407385d90afa0a54696851e818f23dc06c813702fa04d40368025016a031c1b9824f0c1e059421a83010afa147c00a8f6c82cb00942be8d2d0221039e18a802481b30594036802503d235bc13e81f900ea036405b80e7061a0dfa073c0e7066e0f3c2cf8e18844b109c53140e7804a00c40fc85d91ade15f47a8845105d60a7c1378b9081b3013c03a83b3042200940fc85d903e634cc05283731a6a03641c081050c1e10f406a84c109563a340db822501cd09f6036816503d235bc2b580bb016a2514425860f051e12242be83e912420d3c160827c851f25143078f42842b09bc3fb87f90a822f1a0f4c16500da00940d386290c4a07a4018804f03f201d40f985d904220ecc181848904720c4c05b82150e8e0a3c33a85891b1a067210ac625004a00c4064804f076607cc314864d11ee069c3ab81b70b7e10ec6de829f04290c4e0fc88f71a660dcc2df843b1a690c0e3ab831283d301b43268165004a069c2b580bb016a251430781e9091215f41f48921069e0b04163829f059e0f3410ac7db0f8a1fdc0d887f883d30c4c0a2827b0211059603681651dfe0594012806d060600c41f4804f00f210ac25c85d91af20a5c14a860d0b12161412983ad014a13742fb4165804a01b418181df0c5212e42e985d91b0a0a5c14a81e9014a0adc0b28253033a0c642c441e9804a0c0c1f4804f006201e4036892503be122425c85d303d2176414a82991b0a23dc31481a70c4a16fc175842b016e15f469685eb08360d240b4843702c2085225cc025062a01b20efc57d1a5a077a18ac57d002d0c4e47b86290c4a03242ee430380da009405d80b506e6183c7a1848907d215f400b8d8509d90bf62c587ce84bb230412e8896838307043e8825b0f61070612e87d30cba1f52080c4f9062a228418188ae80db01b4027802500620fa42bf8dbb02020c4c05282fd026a366c0be819106a612e42e981c100f213fc17284ab092e0eb4242849b096a33d227fc42b178e0abc24244b9826a02fc02784bf0d9201d47b083b308d337b435343d38cc619a446943538e7e04441af80c90b120b8c12942fd86260404012857f00da013c01883e905fa174c23081c100f20d4c244823903d20edc5e387a3033608142c184f486a7174c0618149030a0d4c08641499dd605240ce810d09aa0d7c10e41498856061c0a48eae85fb01b418980a5004a15fc018804f1b76114427f80250afe01b4018804f1b760c4c052845109de1224080821307d201e4364873f041a0eb41e9819b030a125c25582fc88a3013c25f80311dd60fcc3648f6106c211a408643f38216043c39f8d8d07e50c4e080857f00da00940828137016e0c4c2e981c103d22f1c26e80f086270dcc1c080250062013c6dd84bf062610c627783d389ce0cda1b9c3611ea90406012806d0062013c6dd84bf06e604dc09a818f02fa064434386830ba6190c1af863f1a4e0a040804373804a15fc0368031009e36ec218845106e6066c0c2837b1bde0f4c2e984611df625621e9c185014a013c1e984b909ff06dc03a8239076512e6027803100f21b2439f847e87a73bac08583d30d91114621880250afe084c0368031009e36ec25f83e9020a02dc3c6835706fa3d8419682cb00f20c4c0f4834909de01bc32082fd10022eba17ec8070fba1f9c17e84b8886300942bf806d009e10c4052848108a2174c23081c10cfe1a1c321835f030e043435384890d7613ee12984f589ea) (ReplayFast.packedGroup 6 0x1aec103817c807f0604012806d046e0a0c74b829b12460fa407181a70afe18c431385bf086e00fa0c0c0250a22018c0718577124623dc0c08355035e06340df41af80da018c1ba837709b9060647b8025124615dc288806301c606040c681af037f380401f41af86c2192424e418d91ee0094288848f086e06bc2c48ee306b63dba0c0c3f1017601b42bb8025046e0a0c1a3833f0a1e144403180e3034e17ec094818d03021a2c1e682d3085606fc24e83b305ba006420d41bf891e08e42c283af038d06c616385c882bf3cbc0af406387e2018c05d41af887a0f6a0d6c737085e005a031c02500da06b449180e31b9a0fa411b81a70afe18c431385bf086e1aec24b8063029a0ab41418e97007d06b61f881ad0175034e14181bf039a034a0d6c02500da248c0718dcd033a19243238ee3086e1aec24b814d055a0dd4036802501c6248c0ce86491b9a191c77184370d76125c0a682ad05063a8c2bb82370da906764b184990b1239c46c6418983e22e6a083c189020e2eb20c4c4c5105e12bc6114107894a2eaa071c02500da08dc07186270aee18b408383311222005c4b182c7040d041e03680e30c5a0fc40838e8d06e602d2083c0e300da18b426a810682fb34b41eb841b08f60eca083c3f1017601b4071802507e2248c3168577046e05f46c58107002e0cec21084ab03070a7408f87c882fb038c2bb802500da08dc1418e9712c617246b1862d1ade069c1f885850b120fa417780b50136067408984ab053a07bc0b2863d007d059645688e5036221d20a0cf1f1e35041e4a28435040e34d40ee858c81c70fa4012806d046e23dc2bf80e304ea0a0c0df81cd020e0c7419783551c02007c0a08149070600fc11c81850219050647b89630c2621041564107804a01b411b857f01c607340df828304ea13ac47b83e907e2041c0a081498c7e190c7718e01003e030420c8548828301b4012823707e20fa42bf84eb01c60a0c0838d710e6e0d0c08984d509d607bc25582e4820f23dc4b185890176041c162867e820f09d439b8205020e044c2a28343176a0d6c1568eeb0b8a2d3c4fb830717e1047e2a28b5281c7009403682370afe13ac1f483f11246038c0ef8945069e0d1c19f82cf0226041c6b8814503221a1a083c67f020d038e1f880bb004a01b411b8225124615fc28783e905de038c1b8837506f2180408f8d71044d047e47b8963055a047c0c487430981047e1e68e01076610ac2558d69023e20e4474887511ca239c32781ac81c701b40128237068e04a419f80e304b2064434140e380da00941f883e901c5041e10281ee81c708dc1a38191046e0d1c089857f09d6038a073c8c111ce22b441482b081c712ac34582e503dd01b61f8806c818f097443a40c582822ed2036c0c5004a01b42878859004a01b4063850f018a35fc1aa826101c602940c280e70912066c0c781070af615dc0f582f30f462e42083c02500da031c062835504c2038c2878d7f014a06141bd810703e61e2c49181ba820f013c01880790eae15ec753822508fd039e01887570af606ec03a820881c703141aa8261004a01b42878d7f018e013c018851109d6069c09b83810f1a0df405b857b052607e416581cf00f20e6c0718d65047a135c0b0872701ce19bc157858481cf04dc08282f30cfa160c29d82791941038e01280b7009e12fc0b2830b06921232062c0c700da039c0be8025038a013c01884c900f20e6c287828d0532174c25f80c5026a0644714857701860b340838f6f1d5d03160528167004a07140278031099201e4287828d052a0a640e582b90ba609d425f856b1c52060c0a48489018a16d431982e901c6094c0e082888293009428880c30291060e0128295034e060c24484fa8307030c166863f097505f609b810500da039c2e9826f09ba15dc07883050b3a2f1a073c0c7009e12fc012806d0a1e06bc0738d2f108e01c4039819703060ed41d9817d0af6248c112857701d2042c6f684ef044105f615b86850b5a190c07440e7818e06bc052804f004a00c403681e901ce04d40be81910eae15ec1048075038e0ecc23481ba841308941a940e7804a013c25f857b124608240fc8075038e08441d981bb0832039c11c8ee305c60432104c025006208942bb83f3091210c20f4c1af004a01b428781e9026a05f40c8857b0aee1a1c34186790c7e190c1128d2683d3031c0d780a5009e009403681e91246082403a85cf038e0ecc15b86a68413009475385110856013c25f803100f2089410683ad0aee0fcc20d84ef041106be063802500da143c0828137016e34cc1b981af0376211c0388913175e09bc26e849b0fe909be2bb8144835f02dc1b98025026e0414063806d00ea06bc34584dd0af615dc11280f117220a2436941af80da15dc063806d073601d405b8373004a34cc09b81050062143c0d3857b039e0d2409787c9035e08f44008b848377013c25f803100f20ecc0dd80db1ec10886184841e84170a7c5c241458d0e220c33f40c7828a031c0c780ba83df082c5da41eb86be1092063c1e9028a044c47b802500da144427580bb016a064402a8507049e04d42bb80c70ba638a403f8107059a3dbc20f81eb176a0b9411088dd05f107ae0f582e50415031e03680b5004a23dc4918145026a15dc1b980550176141c0c8817d03d209bc0f780c706be)) (q (ReplayFast.packedGroup 6 0x112400e8ba70b3a2e8a066c355014a0332031ca5b0b8a018c075c2db11f5039e22d8ac081c73a341b283631bad034e010899e819b0e040d88382818f0e3c6094077826a2e0c24487e50ff60bdc3f5400b957a2a6c522800b14dd00f6364803c80db2ab40938caa80c7296c10c8b76809b0134554821918d1013610b822d153500b620c802c807b0424244402d81b6111a00ec0250ad6007401689210a4a16143068d8711ee14240d3803d054219040ec85551a62173475f88090b7d00f62928d870b0a23dc2848733034e3a3416c866b0cde381411181fb03b210ec4b7402d803a00941f883e90ad6179c1f6802d004211bc48e803d135900b600e80250a1214942c28d8711ee0fc474a81a7005a0a84320864703b215546988ebf076e10dc14881e5016900b600e80250a123b3429285851b0e23dc1f88e95034e00b431f80b50a4a01540f283b70d4e06dc2aa85fd0bf20ab421d85be805b14946c3864b0b6a169c01685251b0e01540f283b710d21a9c14c81b7048900fe1aa8424803b0fb4012806d007e018c4bc801d009a01dc0d88355070501de012897909ba00c411b8f51009e12fc0d380770c92031c06685bf086e1252066c237050e18c419f835d093101de012807703f200c411b8f5103a6013c25f83e9034e0ab42bf86310c4e05242df4077804a00c411b8f5103a6172469683f1009e12fc05b815d1c6a0ab4209843d0e49013600e804d06e60fc405b404d80da018c01f804d004a00c411b8f51009e12fc7b081a700ea01dc1d9404d804a01b411b803f00c6074c02784bf00623d442e482ad009a0344392404d804a00fc1f4806300da00c411b8f510856074c02784bf0b920ab40268979003a13642fb8063004a01b411b803f00623d440d3807788760632026c02500da08dc031897903590076012803f006201b411b80631ea225e402784bf07d2069c00e842b035a034c02680770c92054c06385bf086e1272063c62705c23dba03bc031046e3d440e9804f097e03a4156814d087a104c1d980751a59007600e80cd004a00fc018804f097e018c036823707d2074c0fc8f5106e225e425584d50cf603a43c5842b08b10076012806d00c625e426a801c809b0a1c31885e0803b0094036803f009e12fc03180cd003a25e42558076803b08dc094801d0372013416f8147021900760948031046e3d440eb833d003a0b7c08581431ec101de07180cd004a00fc018804f07d2031c0dc801f04720ecc03b8f68818f009401f806300da08dc06380e3019a0bbc03a816511c5031e01f802500da08dc03181d3014a033407180e700ea031a073c25306c60a72071c025019a01b40318979085d0336012803f0062013c25f80a500da08dc05580631ea2074c4bc83e9035615ac2c085c9002e34b439b84d5095610ac0718371063a0cbc06680e904a6043c0c282a9075a0684079811f01d6039a079cec30ef1039e07385f30f7203cc12d884d03b6213a079c81b01ee2242075c5390bea039e428825b1139038e012806300da08dc69685c9007e00c47a881d3009e12fc07181290281038e012803f07d2018c0368031085625e425584d5046e005c39b82871a5a013c25f80ab1ea2069c07580e70c4e0cec2df8d870306106c1d6836311d613d4071811e81d7009401f806300da029411b81d304a6039c773858881cf0094036823700c615fa062c1070189033602784bf076a03a403c4063804a143c01f804f097e00c403685771b76018c06680e712621374320896301d618140a2835501e606ec10e8e351b1903ae031803f019a009403685770062013c6dd80e709ba190411b8299052a0a0c1bb814505a206ec10e834902bd039e2878237034e17ec34580d30336039c0e28191068d039e02784bf006206440cb8187068e0d0c03c821d1c520b741ea848f01821522069c1f905060dd407582d2819b00fc031802500da033406980e6829310f4060832081cf0094018804f1b7612fc1f88025016e22643238ee3086e1aec71a849681a70094036803f00c60334018804f1b7615dc1f8850f07d208dc0d3829503f23bdc141822501a602dc06c88990c8e0bb4215823c81b3056443240d3868e0cfc2158da10262126476c82dc819b00c40278dbb097e17ec0da819d0d16191c77184370d76125c07480d3029a3d84156837505a5018e0368063019a187426b40cd804a143c066803f0c0a018c1aa8031009e36ec2bb84bf07d2039c1c1867d029218fc06c40e780da018c1bc82350b36038e2cf8bae819b018c1f4806d06ee0dd41f880e30b3608d2031c025007e00c40278dbb0aee143c25f83e900c6181406684d50cfe052431f864301b310ac00e81a51dc6381c15640cd804a143c03186050aee1a1c25582e50469018e2bb802500da08dc141834700c6064426b4063804a00fc0368577046e0a0c1a3833f03f20a5414b82990062013c6dd83f1097e0fa4031868301b2184417681291e5e038c05b87270b06033421580e704d609b43b584571045039e073876d08ae20c2073c2690a7a21ba066c0cd04da09ac4124063804a00fc03682370aee0a0c19f81f905de06ac2b58d7109561a2c169807300c5038e275827917350336419853d1195018e07380cd0c12239a01fc03f004a069c03682370302248c071806302fa063647b857f0c6224ca0bec237086e) (q (ReplayFast.packedGroup 6 0x153c031815d06d900be01e857d01ee002c00e856b0892034c47b83ed004a00f4284802f12f2140c1f4803f009207f406187471c0a027472086290c4a16fc6968320818703dc005801d0ad6112406988f707da009401f81fd005e142405284d7006200f4314862512f203241ab81e507e216142c486850bfa152c75581e3125608cc0658dad1a5e04842b68ec50906200466b403f803a15ac22480d3007a00bc07b800b11ee0094284897906ae0fb41f483f1007e15f402680bb0e8e079428180c303f607640a78051013a0f2c298855281871d1c69683d71c0a141c09087c304ca1ef201fc03d0afa00fa03bc1d900a206da01fc0f7004a007422483f10a1200bc4bc804d007a189406483ed07d200fc34280bb0796050c435886703220bd43e2403f81ee00bc2c28025003a11241f8850912f201342a6854b10d609b4410402f807a03dc005801d08920fb401283f1007e029406280c709b2038c0178137020a0e52017c1fd07e2142411b862702a600bc47f8421030500fe01e800b01ee009400e844907da0fa41f88509007e01dc02680c301ce18347468d79069a15f474b40e7807a15f4005803d0b12094430783f1003a112405d83ed053a064404d804d05fa04342cf82fe80ef00fc01e800b01ee20fc012801d08920fb41f483f10a1208dc3138077079612ac26a829d01ce21d203bc0e31d1a0d3400c83d71d2e3c7c2a788ff038604245d2403f807a03dc41f801d08920fb41f483f10a9600fc0268747018615f443c865710d500fe07b803d004a142411b811e807b009407b8503001600742b5844901a623dc1f683e903ca0fc42848ecd0bce00fc1ab8077009202940fe814509ae17f42fc8683025e0ab431f85bf0182072407482550a96161c04d8137007a139c5c140e9846605fa03bc0f7007e009400e83e901d21a1c1e587a503f601da074c0f7001600fc1ab80251d9a084c2f38503003a15ac22480d311ee0fb41f481e507e214242fe85f90796050c156805100ee1a0c097863f0b7e03040e481b70202155c05d85830a0d01de005801d0ad6112406980f711ee00fc1ab802503ca0ab42f383ed07e2135c0c88eeb00db359403b403f804a002c07b85e700da3b34109801d08920fb41f483f1007e012405280c5018e1364477834d0c9616d42d3879702fa10fc46388c905ca180c168844d0f0500fe01280f71d9a084c00e844907da0fa41f880c3079600fa061ccdf158232cc673812b19d501b601280f71d9a084c00e844907da0fa41f8806d040a05f2036c0f70b0a152c0128ecd003a11241f683e907e2084c0be803f89561354414400b87d20fb407b800b00da0d5401283f1089200742b580d30a1200fc3208647018601340f5867107020dfc14c82c7057e0b24074896b1b12066c6ed85f681d30e040c7819b01d1030e32088f706aa140c28482370bce06c40c680c30706005c74b81d9087203040a6849703320372005c06d0016043c337803e821f002c036803f06b23a32016c3cb0f49005600a802c820f17bc2ed40fd87c603da061c2bf0e05023603e855c80ff12cc046400b80da009407b850907e2112400e85e71d9a084c01f835511ee19c41af80c30ce603f40fe85550a4e002c08386c9021e044403f8162820f00c40de804b0a6903f6036802501ee3b3401f8449003a15ac06983f10bce0d5447b835f042603f46bd81d90502002e00581b281fb009407b801d0a1201b42f3803f0ce22f2a061c35f0ce2084c2f68de307021b240618d9b01d306140be803d0f45030e24f8193021e051a036c3e907da0fc40af806d0c8210940838deb018619d432240c387e2120405b406d8892007401280f702920fc4284815f12f201340fe8e7f0a0615ac06980c30c7e0d7c07486150c5201b42df800b10e20592005c181009a03f40058f3919aa12a4670400b809a002a074c02501ee0524284815f12f2030c1af863f0c8607f409a85550a4e39fc28183f10ad6112400e80d30d0e051424f80e9028e21c414082ad08560b4c1428140828f060402680fd0365030e224801d030203dc0128509029207f409a83f102be25e40268e7f0a0615ac069867f0bca1a1425d8615093e135c03680c9084a03f40618147022106063298cd708062c820b2c0c3064103f6026800b11be369434e8cd716422f8417f80fc826b03dc0128509029207f40af89791cfe140c2b58449003a034c2fc81350a961614321863f0b7e161c12982a7088a05fa09ac449003a03dc01283f1029207f4284815f12f215ac0698e7f0bfa155c29381650c860a9422281350a0617e431285bf02ff174c21586c9083501b66548cab155a3274656806d0ace02220b2c1fd00623aac07480b6826b03dc012850902be25e40a485fd026a17e4224801d07e201340fe8e7f0a0615ac06984250d06184c15284d70b7e11140b281b3032e05fc005c00b155105fe4628f1308350596061846c82bf112400e83f102be01340be8165089200741f8804d01d703ac52d417d99ce2b0479c8cb282cb167c654415f81ee0094284814903fa112400e83f1046e179c017833b0842018c10a815d80c60d1452d82db0c75054e2848237023e179a0a4c3f10169050e5548c9d1e72328a0a0ced50b7d04d60f584ef054a05fa094c0c11c59047e6988d4503f6005a084c6af14b5041e15b80b681ef) (ReplayFast.packedGroup 6 0x91c366800904e101de02e801d007a03c43bd8a1e805f0e1c017874a809b00f402e801d00ee188402640778b2a289200ec015172a00745d5403f8b2a163c67a8e9519f1007601f805d003a00f4055807708c6165405f8e950806030409e8097011a3232060c58f183d025e1c38096817f100c2318c1b027a023464440778b2a2cac74a8076812f00bc39e403f9756017400e803d08c600fc0c08b210156031c09e8c7d011b1b0412386ab012d00fe01e805d007e2bcc021827106822fea01fc0ab003b166401f803d003a01740718231003a017401f803d11be1a7437a808d1d5a007600e803f002a00f465a8aaf19520fec05f80f3162d02fe118807b014a0acc34e86890ac631c201fc599003a00fc74a8c60807f005401e8b9500ba02fc2ca8ac6803b005401e803f003a03044e6401d8212007476d86a10dda03ac3a280ca82132abc58b840301e7000c638403f802a01745ca4015807e03cc00a810580222ea201fc3eb007d040e74a86fe807f0f9c01f81051d2a0054079803d0206164457141039d2a14ac1fa859118c6346c0148229072500fe05d80150b2204140798103007a0fd405a83bb1dd22b8c51e803f004604646314105802a03cc7ad4103802a12a401e41018b4a16ca07bc01114b503ce2cc8015802a2ec206ecb8b1915005600a80dc809b33d4595804d191103c65d58af3009a2de2060ca4700760302075cb2708060312006ccd517c2003463e40e9814a2bca073c5ab0a29038e5238ab90086030656180c1148d03160628ac281bb16545d740d3867a082a00ac3eb0029013601d8270807f0eec1d8850d1b66013401f8ec0819b118c1d34015819a005405a871b18c1032e4ec84030195033600a803d13d229740648ba28197000c50140c5818a2c9a064cf050a4103061388a9c80ef163c597401587d60f1c01e801507ce143429581fd0aae358428d841d00ee2ae4561838907f6118c6a384a10866030426b80a5148e2a7402186c11171030647c875b1d0101de00a803d018201da062c003190901de11883c70a1a358420e83e71756118c1d38b5c802b163c01e8077002a3a5462c8acb018a0294061cb2f0806030a062c58f1d2a2b2c60f80b71b3a1a8c6ee858f1d2a12b4014804f00660f1c3fe809907ce188c67c819f08c6048c39083d90ade1b0a00ac0c515262ae400a80a5148e05b454e40c5802a00f463084fd1db61a745d186f51a72029457984030866010c35f8d5b0751030e0018c8c802b0f9c05b801518c20f1c03882330066246406180c9018a09b426b80ef05920b4422740c9878e1b7c2ab8d610ab6149c2e882d11d06180a062c01500e20f1c01980c309ae08cc07782d1073a210a061c2a7019e13947228556802b02dc48c8c6107ce0f1c019804900f2135c00a8d4708a617a42a685d102ee161c04d832301b900561e38033009201e40fb83a10aa2139400f80150bed030605280bf95e6100c0018b78811b335439a8b2680ef08ac1188a9280df08c40f6857080db090c399404d877614943918266807f16b42868db3082a110414c82a5029639244b4403d977e16645d6402f8d620232016c00b14cd009610180f2803b008c0158a128017112400e80f7004a142400583f112f201341f683e901d62e4a005c0170016007422483ed07e200b4026802f018e0e0447784dd007a00fc031c159097900fe09985c30afa1f0a01ec0f7004a1424005801d0ad6112406983ed005e137401680c711de0e041f8804d002e0fa405d817d01e207f444c803f11ee07942818d31007a01cc16885570a62209a01ec1fd04aa152c2c3809b097a04dc2e181690f3d00be017857d005e002c00b80a5005a03dc01f8025003a15ac22480d311ee0fb41f483f1079600f46f1807703b202fc036403d803a112401280f700160fb41f48017014a14241e5815107e200b402687a50aae34c43648ebf1c22160c738814303360644274810b00c500be0058017014a03dc012801d08920fc4016804d007e0fb41f485091d9a047c1e587a510ee07ec1bf886b0cca05f2016c0f70016005c01f801d0ad6112406988f707da00940f285030a1208dc0c6802d007a00ba01fc2510a2d00f60ad8439020500be28482ad03b21722016c02501ee1424281801d0ad611240698237001606342f3801711ee0fa40f280a502a20f2c08f87a50aa607ec01686490b06209a016c589093a094421c81e2802f03dc0128509005e0d5400b8979005a00f41be82c7057e0c5201ec01d0ad611240698017005a189407b800b11ee009428186290b7e0fc42848979009a00bc1b383ed07d207940528dbd01820f2c2be812106d900b607b8025003a15ac22480d300160fc4284801712f200bc1aa88f707da3b34016837d0f1a35ec19682cb1d7e135c037835f1c0a027405d816106660552016c0f7004a142400b801d0ad61124069800b12f200bc1aa88f707d20794052837b1b7a053c028818f033602747758d65005a19c42c183cb0aa500b6005805101ee0094284801d0ad6112406983f112f2013428188f707da0fa433e86130796050c2fc81010b7e0304230401781ee002c0178355004a00741f48509019a005c1bf82c7059600b200bc01d0ad6112406980f7004a1424017800b06aa0d9c47b83ed07d207941f882370bce06c419a8331107e0e0c1568eeb002e)))) (q (q (ReplayFast.packedGroup 6 0x2de20a1c011175905060088bb2827b00445da4135802232f2099c01119f104be0088c208257004460c412180222d3208fc01119f9046e0088c1a823300444d7410f8022280a084c01118f904160088c868207004464440fb80222fea07bc011174503ce0088c4e81e3004466c40eb80222ae2074c01118a9038e0088bf681bb004461b40cf8022314a065c01116d5031e0088a92818b004456340c380222bca060c011164d01fe00889e8807f00445d5403d80222d72016ca5d002300b4060802b007a00fc2c884070022002c178807f018500b600883f10022164401640c38b220044203800b1d950306203801100161644769403f87da004201ec011080e00fc005869e802300f47b880110b32040a05fc42308bd02d60b88758811b056441e8db0809b3aac27280ce807f0044203800c80231664008803f009a2ea201fc03f07d6101c05a804d007e01540468db71eb5025e5be821914c9023602686fe80ef03945b2404d87d200fe01f8b9d007e101c005808c807f166403b8599007e101c04b803f009a166401f895280ef27c401fc59100ee00fa016c407005901de1f680768157097c13481a30e5901de2c88077080e002c5dd4077804e101c0058076814b3cac6e0409787de134a03bc3f71d3901b60728a50809f15bc23c403f880e002c4f9403d8b320412017cbc90d3a2f62010c01f0b7206a200bc03516e90036006859f014a2bcc00b80ab005e297200bc0170b3e003200bcbb10b2e0036055800d007e005c0058792802f00fc1f4800d007e002c4948017007e00342b5802100da00f40058076807b013c25f84d1007901de03b80a5017e164404b40bf87da1644015859d1e4a345a04bc59d167d01b600680f7001a004401f800b014a2bc41fc8591002232c40158e9d07da339201fc00d007e04142ce8103178500fe2cc800d8156003201ec3c3065200f4108400d94ba0034052802f15e500f621e84370a4600f2017c00b005d00f62948dbd02de0932006ca5d176a0034074802f976600d45bc400d9762003400b802f007a0de4240862f007d00f600b800d005e3a541188f2d014a2e1401e8b2716022cac08d809707ce2c5a01ecb85002e08c4796803d0d4a11cc044403d801a005c0178b85007a1a3403683e7007d01b600b8f2d018100f674a8231002e3cb401e811b0dc22f9a01ec23111be1a7435a86a50d1a3a5400b8f2d1ba633d45f38dd5027203ec644402f814a00bc1bc84810c5e00f2017c0a500da00bc579409789e21d02017cb85046200bc044406d970a3cb4239402f8d3a1ad4352868d04623cb40178cd517c2375409c80fb18f9003600b8f2d0c8213440068e9500da0de415b84811d2618ac4238835012e2fa45e28cba812f08c479c8595197101b600b800d1d2a013c2358f2d0c8213446e68b8505fe08b4036882b17d21c0465d83bd076610f41da8dbd048213bc6458e9305ae09ca036c017001a3a54052806d170a186c116846b002e3cb417f800d1d2a022435286a30d1a355c1208097017e119c06083bd0eea062c3e240c198e215cc38f40bf8b2a2f9a04bc4231ba633b423b400d9e5a02940068b2d19b62fa408e80dc801b003405f8097174502fe1bc84810c2a08c479680a51602119408e80bf162e2c4404485630d4a1a8c6da8d570aea11dc2ca84eb083a2cac1e38d60817f108c265409784623cb420b8179005d0036118846b1e5a02945c282ff012e2c845f080890d4a1a340068c7d048e376204bc46b1e5a0bfc11880a515e600be01781391bdd00f667b8cd5164e0ffc06240178156005a018c3e90029005e00a83e9002a00c401e8017125100f652e8031814a00c41f68014806300c400a8017007a025c58d8ccd006a31d204bc02b0b2234447928b3a807b00c400a8017007a02362c88b9e80ef16442ce8cd0807b00c41fa8015005601dc7bd8e9d045a08a45de8b87007a2db203bc031002a01dc00b833880ef00ac1fa84a91ef63a7420582130e161bac37184eb0afe18b440e403d8c5a179a018c0a50062005201ac24b080a159410c806103a21aac01a403187da005c5d98031164e2c5c59484230e721ba42048b108063005c5d98b9500d22de2017c95f0111005600a802e803b000c6374015802a0fbc269803d003a00c4081801d0062041201ec01d1eb600c62cc801d97620074340801d007a017457980770b2a163c0188bae80ef2d746e38ba280633a545d9401d802a0fbc269801d007a00c402e858f00ee3a54061407795e6100c001802b0462021c34e86f50e6a31f200ec01d00ba01b62ca8b2a803b00f400e80318156297200ec40300063c346444015802a00745ce801d00622ee2026c8131eed00c602e801d15f600c401e804d003a1c3c5b140358002353a018c03d009a0fd402e801d006200d41fa8f150e161c243758d390e8a3c940008ee5141100d678589dc806302ac01e804d07ea017400e8015006a01b403b804f0062128c2ce808d03fa0f0c03c8197032a10ac68e88c704da2112046cf2715bd01b6008806c806b007402e803d009a0fd401a80779e2e292a01ac0351e4e2a5a036cf17157d013600e8bb0805f00542eb401d8b3200545ca8bab00ba007401e802f01e22762017c03d08c60e1c00e8403009a01dc0468a03007600bc64687450dd234e40368094811b100c23185630436) (q (ReplayFast.packedGroup 6 0xe00b89f9033a000c00e80af02c6007400180af0006005404780b70c8237bc0348dea803b01f41ef8057173a015c049807d003a00e430f8b928073023c02c401d8126015c048801d0072019c5cd401d8086015c0498091003a025440885210d46355c3508d9f004600ec0018f2d1b52019c5ef8467034a18544a58ca0812b165450c404380fa015c049808f0086045c02c81928087015c04980910b96010c3508d9f13ca00ec0c48dca808737444f240399432164c50e401d8126015c01c8091003a0254665401d8086007439a86f71c3e105c2908a00808732bc20180430e6a1bf43588c78812b0494656401d8806007201cc09300ae01f408b80951dfa00e45ce8e9513ca037c5cc827116e9037e0478cbf0462100c23e8714812b04cc04a8a19199e3324660803b04e231da04ac133012a04cc06f40959436025466540df80ce279204ac1f100461ca406f409394b2015e03e8057030201f40498057012a0f840964095812a06061f080ab9a3a3d9c47d4095804e18841188edb11f6223435084eb1b3e23d40f3831b07c2345202bc09300fa015c04a80ab0006133c52d87170dd21d1452f40ab804e296c1ff84c70d261ba41c8827f01790256049805701562afc56d8f070dfa1ac404a40ab80ae024c08b8a5f01561d1208bc3e100f902ae37480ab1a721bd42018f07022e2a6a02bca6500ae024c4e08a5280af015c53240958806045c5514057812601f40c08503077e3bf42928795076a0ec402b8095086e065c2c28647121e142a04ac03b07c2009c52f87450dd21bcc69c836b11ea098c04a840314c10606049862114c5024e04889f10122024c03e8231032a0f8479c8180832b08c4370808f00b227ba0c0c195140904ce058800281272724048c003016201f603e805b120101f60d580038006068a033c0230a4207c4049400382660f7c09983e50005016629280591df9000e0dd800307c604ca001c08f016604cc0c0806700fa06f40018e950122108c033893881232ff422a8c14800730c45ff8659126a000c352869d08061a3469c8c2d0b2e39446198009012106f6033893b0302019c2ca8c2680fb0604033807d150629ec54485630b2a2a1c74a8a7f0086069c542868f0b2e2a2a0ddc06716b1068e033801716c906061f08132826b21ac132885a826700f4033c06707e2019c1f48067034606ec1f18017030204d4787813283770fb403341a3833a019e033801713f1065e324840f06c212620cac9cf082e2882034c9631b19019e03383e500ce0f7c034808f173a296430f8b9301663a54482406780d205241f58066832732ac20b8c7282ab12b425b8154824b105c63a40d78b2e27d205cc59513dd01a605c83e500d102e605c8069015a035c0b18595024a06ec34780b6824b03dc74a817081af01a405681630b2a05c474a80f71b8e050c06b80b78b2e04f2034c08f00d202cc05b81251d2a04b45dc8e39175104b61188f39174a105c5bd4125824a08c43708bb70f3a15bc72d41259e1e2ee205bc38d085600b4532888914be12dc05b8a610b2a298c1e488d9099a165c53440b7805a0d0452d83c11d2a395c53186e90249024626686411bd6024424c4069811e02cc0348e9507c203dc0168163082e051a034c0b707c201a205bca630b2a2992055c6e90de634e46ef8951025a2af2034c1631e1a05c201ac0e51391005e05580b7006a064c00b806916a9063e1ef8b58806b065401a80ad016e063a0cac0b7032e02ac4ef4035816e02ac0ca8a51016e02ac32c803507be3ce45fc4195834605da05bc19507de06fc0ca80b7032e06f20dfc195016e0fbc01f41bd815a27aa0cac0b7032a005c03481bd07da2dea05bc0b707e206f205bc017071a11ac2158423049616040478257015602dc25b889b082222520dec1bd037e163c0568162837f163c532858f002e01a45be41b98436051a00bc017037e06e40cb80ad13c9005e0dc801714b106fe0a481b987d606e20dec1970b1e27c20ddc143068200fa0dcc3df0156019a0cbc197037602ac202824b0a3206e40c94197832e06ee0dd83f1037a163c5ce41b7836e1e420dec3eb0377016c04780ab016506e632c8714836f10443c241b581ca12dc445415d898612dc0ae41b39e1e05220d8c42b0f09063e055803c821f0fac0a440ab821e0fc4055410f815602bc0cc40ab8342023c0c7810f00d2278c015824b080a02aa087c08f031e092c08781a1080a00d45008023015702ac38a41af97e627c20d6c3fb1ccd069e1fd83fc831f043c0ca81a114b214644e4410f87be069c202800d021e063c0c68714821f00d408741ab801a01fa0d3c3df0059069630d846700bd068e2c7816507d2052c03480fa834302c4006419d87c6002a0cdc0e500fd06662c78162832f00ec2bc874a8327064c5af8193032a02bc01f419594be064e1f783e100590046008828a81a70044069419180220e8a0bac01102e9063e0088706831b004415d418b802216da0c3c0111e9d061600889b0830700445c2418180222b2a0bfc011159105f6008897282f300444ba417780222a020b8c011175d05be0088d0282db004466d4169802233fa0b2c0111839058e0088bb082c30044561415f802233d20aec01119f505560088cf282a70044562414f802232ea0a6c011196d052e0088c08829300445ca41478022) (ReplayFast.packedGroup 6 0x27c403ac3e300fd01c603a807e809b272401ac01f014601fa00ec46b096e00d42f18790802302cc005c071001600c4005801d00220fc4021c06f084623ec10c8020803b002c01d801d00e2002c018801100861d143798ddf0a420132038c3df00850136057806e803b010c00580b1003d0046038800b002201bc00e821900990076005801100de01e400e800311f50046057801080f3002c1ef801080e30f84021c067001702a4005804300160524038805c801705446f780a9001604f42cb816280eb02a400f404980aa3bf2023c159027d00160028748808b190444c403f80b603b201cc039146500ce2218d5c800f02b4033400588660fec21184a108c61ba437786f50d961b746ab8a6b074a06b4245845d017e11c40028007008a011c1a886090b820af4344838b01fe13842d1401787be00c2007c07f00ce005c03d800b00ba05241f38067009201d40ab8167001601740a4803301f2003c20e8761070a04040c5803f02c608c404480cd0d4a050c3468159011a36fc0a38415020e090c10f842d0196177c03c407580ea002c007841d007e04840b184b708ca08c4767407580ce002c03a407b80fe010c0a48017001e10740c688fa80870fa40214017802e01fa03cc563041e394c16a819f1ea63d840ea401580ae005203ac05d07ce0522039c56b002901c61f6800c8007000c07a406f80062902034c00315fd01860018af680b3000c573404d80062c4a025c00315e100c60018aee805b000c57c402980062bf2010c00315d5007e00189d6803b000c58c401180060302007c00100ce0044006800107da003c0334017805a027c03340118016003e02e8148801b000c00740018002005c0b883e90b2a058a000c00300ce0f9c00780011806007a000c003003e012c1f38067001e00841e383bd000212442498641013e000c007800b001a08fc407801d0022057425a812a803b21fc43d844d08961de434d88848003000c007800b0b02019c00684d7088a027c11f880f009a000408480fb00620412000c00d010200040be80e302f2033c07980e9018e048c02c813a8003158c04080010b2a019c006801d030a046408d80f1018a047c091806080030004014816101d6069c0a9404d82ca05b40b4803182aa390a010c0310006019c00f803307ce003c04d800b013e08fc1d08365009600340248159092619046c087fd004201e44b380ef02620b0c069402182d6161a00fc00307ce003c02583e70066019c006804900160274127801f07420ef4037882d0042376a00fc0670092027412784e50732019c0248033003e0134005804b07ce1fcc006807900d21c6c416806f9c1a0052034c06700920274005800d11ee38dc16482d1002a01a4706404d80ce012404e824f062e002c02587f3006601d41d084a7009a07fc163801500ce012404e83e7001a383401983a100960f9c034c00b01ce019c00680491d62160c27188990baa051426e404d91ee0ab2025c00307ce019c019800d054e01ec007803102b6012c03a83a1111e3832025c00300e6019c04f83e7001e002c03d823f101e01c41538033001a0134272804b00d204c41b7404d8006019c03d83e7001e01341e38071106a01cc018809f0016056c11f880f05560a643f982a5054e209c1218033001a012470680d501b607840cf807d0116022435284850d1a01bc0b7408b80ce027c0ad800d0226042c034407d818a05fc27980c680df393c081806f01b901ce001806707ce003c018815b00f60a9c14c8033001a01cc02683c70c0a16a40d480db1c1901ce01985cf00ea0e82038c07300e2013615582a7054a0a643f98033009a0e8203dc00307ce003c1f38067001a00c40ad8e0d0062019c3f9815b00f60a9c04f8129002e0f9c019800d0092035421e8f3f0a5e01f403a83990116023c0858069090e05c2047c08f1ea604c2047c2ab054a0b9c19383dc8117191c2d0407d81a2035415582a5053200cc1d081c71d5501ee00b82990066181430385a90a2619041d083bd0b4101a601e802d022a0482033c0030185018603d808b00b30fec21984a108c61a7435186cb0d12355c0d6848b0abe15843c7861708ea0d4405a83aa80af000c005800e8077000c57d403993d600dc05380030b02003a01bc00315e90076053815e80230574097400f818600fc007814103320fa401b803d003a00e4008842b096e03b40cd87910076137431685e700ae1ddc11d802c80af09ac134825f0f021dbc100877c80770f343c2403787d206cc01e401d806e017400e802d07d6240c0a74037803a00dc01cc09f005900de01e8183007201fc7788df90e8900760218183006e007407b8e3900730fa40a4401d98ae007201bc183030e08b404486a31aae3774041813707d210ac01e84b706d237c40a481390022398c39387ff0fda04841518f59021900761f4814a801f00fc021801d028200ec02b800d001e01fc11b8023028e159412482190d72018435286950d1a357c004819f1b96079c01b400f801a01fc0118039028e1594124800f04321ae435286a10d1a1bb4107874505aa0c440a640398072048202bc00d00fe06446e886a50d1a051c28280ca8073047401c403b8076010e0cc814080770284016803f03060fa409380398e02052200ec0a10059005e1e38f22801f0864011840108c6350435c800f1901))) (q (ReplayFast.packedGroup 6 0x1a84376801700061d1401b400b800e15ac013800b00120044001800714a23ab401a400b8b2a001a004c0070ad60024013800e80130064001c01b0012001c2b5800b0042003407280028017005400480070b2a08c402688fa8013001c008800b001200a4009858f00950026005801f0056001c00d800b005a14843508d9f0d4a1a3411880090029007e003856b0046004c00d8015001e148400b86a50d4200cc3468d9f001329b434b800904c6393a00bc58f000d0056005802f000e165401d80130b1e011a005c007002a005c01e800b003600e42148048802f001c2b58015002e009c0208001008638ac290401780220054000803e802b001c2b58027002a00441fd801f001a196400b401f8e9e0056003801b01920122001c01f004900060018001002901360018d148027004c00a404b800630a2024c003003e2ac2023c003003e3312022c01f1819010e0018ace807f000c611403d803e000c65f403b8006007c66040398006007c6054037803e304201ac01f181d00ce0018c928063007c603402f8006007c655402d80062aea015c00318fd00a60018c148043000c568400d80520052003c00d000d00460088014800f001c01080030155008600f8b9c800f009c003801d802a000c0104007802a001c00e401f87be005600f80030029003e001800e804b000c558803315a5003e00e800e80430044010400d800606741f1800c803f002c00f4021801e294200fc01f004e009200fc00300ad006e1f8802680070f84001800500360fb4013400387da000c00f83df001601cc1f68003003e0f7c0b140038022000a00fc01102910016002801f004100a60088a50804f001c001810e8047008c00381b902c5008e3a98231012d003e0b38023001e007c072800f003e0f7c21585e3007e06da007c01b001d008e25b84ad159d0076005801d0046003a00ec001003a0f84011c00b00350076005801f001f003c0bb401b80b602ea002c1a10009004e1df8012802f009c6e888fb0d3a1a8437a8d9f0179000e02e800280273ba400140018006028c0018013001600044848131014e03b4002806d07be10ac2f187648027005c009800b031d005e0018017014e001400cc1b501ca048c00c40178002005a00cc26b04da01941e840178006002c0098b97014e03b4002808302622d14072876307720f144b683e31771004e0018017002600ac00580e1126e0e42009c00b00b603b400080e50056020c5a281310c763a6c3b186a11b3e08bc70182db077e3452000c003014e002c07683e107be0f94215840f0002297c00e8a508003000c000840f096210340ac801300aa1c9c05280988027103c00980030016029c1f083e507c603b4002800102b236c44168957022204dc193802d081a1dd403b858f035d004e00180a7000a002c076802f00460f841ef842b07c600c40098853010a1a846cf805f00822e4a009c0231a3a08c404386a11b3e310c16d40018006002c0ce8001014e0f84009801b00320f7c1f280290b9603b4215802f006222241188d1c806310343c24029800200a420780030002004c00d8159096236c441681f512ad00a6001800b0002029c1f08013003600641f2802f01da05642078db100c600a441680d8805f0394002401b8006006c20680988037000c2c1840f09610066001800b033a0064041801b105a255c00083e1026e00b40ac8111064e029c023840d01da1dd401781ae8037000c000840f1b610066000800b07ca2942009c00302b2027400c89570002028c02880530036004c7a4872707c206746e782770016103c20681970b12161c6d8806312d219dc6ed831f0b7214bc779880f026900be2cb8b66805b2d8c118817a80531de43b481730ee50006001819d00ba05241f38003033a01740a483eb00520674000817f0b2a0312014c00b0106009605d805b0043003c01e400180060674005808d00ba052401082fb000202ea010c003001605646eb808d033a01740a4871b105a255c0888025004212c426e867f10ca04da012c32b1a090086001800b011a067402e81490e3620b44ab81590222375c0ba824f091e19dc2c180210aa615641ce839f0a1a1394035802480430f1c1cb80ed0049007e0018017814e0012008c0a90005001e0518003806e0084005805900ce005c00180070009000e00f802d01ca019c010801100d2133402d800b01da12dc3c4800300620ee40258e2f00de0fc401a400380520e34001842b0f21004600f802100b600442c980fd0075007e00f8005005e001e01880070085007e010800b00b2019c00f804b1c5e00e200fc0210016016c076805901ca00a403383bf07be007c0d8402180ce008401cc3e500dd008601c80370056011400280210e8901160338039006e01842318e5d0162016201bc029006d00e60178030806b165401d4017871a005a017c3df00cd00863798ddf0d720082014c3e100cd007e0018030802300441f880290b1e00ea002c01f000a27941ef807e800b01d44f880b9000a00d44f6804513d6118c4f1804d00560e1c01c89f3080200ba002c07f120e00d44f6890b008a27ac02680050092279a022c3e100fd00e601c812300e2277a01ac04d00f208c400589df001e00d403d84cd07be0f844f280b3008a237c01c86a31aae002c4ef812313ca01e421184b7009e396a03dc0d700f3) (q (ReplayFast.packedGroup 1 0x400d801d0012000c003823100323ce400580110061002e0018019000e148434e86f51e0e00440224009800e15ac004800b0026009c0088a510a42) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21860 : (runProg 6 (evenMask 217) (s21860,get4 s21860 0) p21860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h24 h36 h38 h44 h56 h72 h74 h85 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s21860 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5165,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1036 u88 88),(R Z6808 u85 85),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1972 37),(R Z7420 u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z3100⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z5488,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R Z1330 u10 10),Z6938,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2382,(R Z7602 u85 85),Z2382,Z2382⟩,Z3313⟩,⟨⟨Z643,Z5854,Z643,Z643⟩,⟨Z1509,Z7060,Z1509,Z1509⟩,⟨Z2568,Z7811,Z2568,Z2568⟩,Z3663⟩,⟨⟨Z807,(R Z6414 u85 85),Z807,Z807⟩,⟨(R Z1656 u88 88),(R (R Z7238 u10 10) u74 74),(R Z1656 u88 88),(R Z1656 u88 88)⟩,Z2806,Z5003⟩⟩,⟨⟨⟨Z35,(R Z5317 u36 36),Z35,Z35⟩,⟨Z1103,Z6850,Z1103,Z1103⟩,⟨(R u44 Z2119 44),Z7467,(R u44 Z2119 44),(R u44 Z2119 44)⟩,Z3182⟩,⟨⟨(R u72 Z381 72),(R Z5588 u36 36),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R u91 Z1385 91),(R Z6966 u85 85),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2436 44),Z7693,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3375⟩,⟨⟨Z685,Z6078,Z685,Z685⟩,⟨Z1531,Z7137,Z1531,Z1531⟩,⟨Z2621,Z7843,Z2621,Z2621⟩,Z3749⟩,⟨⟨(R u1 Z836 1),Z6578,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R Z1762 u97 97),(R (R Z7256 u10 10) u74 74),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u57 Z2915 57),Z5064⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5381 u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1145 u85 85) u88 88),(R (R Z6884 u10 10) u74 74),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R Z2219 u108 108),Z7516,(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3245⟩,⟨⟨(R u65 Z447 65),(R Z5710 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1422 91),Z7008,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2453 44),Z7755,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3472⟩,⟨⟨Z749,(R (R (R Z6182 u10 10) u74 74) u85 85),Z749,Z749⟩,⟨Z1549,Z7169,Z1549,Z1549⟩,(R u56 Z2658 56),Z3858⟩,⟨⟨Z920,Z6692,Z920,Z920⟩,⟨Z1851,(R (R Z7286 u10 10) u74 74),Z1851,Z1851⟩,(R u57 Z2947 57),Z5090⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5436,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u24 Z1206 24),(R (R Z6912 u10 10) u74 74),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z7561,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u56 Z3279 56)⟩,⟨⟨(R u44 Z572 44),(R Z5767 u36 36),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨Z1477,Z7033,Z1477,Z1477⟩,⟨(R u57 Z2499 57),Z7782,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3613⟩,⟨⟨Z773,Z6294,Z773,Z773⟩,⟨(R u91 Z1596 91),(R (R Z7198 u10 10) u74 74),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u37 Z2708 37),Z4910⟩,⟨⟨(R u91 Z977 91),(R (R Z6750 u10 10) u74 74),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u102 (R u101 Z1933 101) 102),Z7362,(R u102 (R u101 Z1933 101) 102),(R u102 (R u101 Z1933 101) 102)⟩,Z2998,Z5125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5177,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1041 u88 88),(R Z6815 u85 85),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u56 Z2019 56),Z7445,(R u56 Z2019 56),(R u56 Z2019 56)⟩,(R u57 Z3106 57)⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z5494,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1354 u74 74),Z6943,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2401,(R Z7608 u85 85),Z2401,Z2401⟩,Z3319⟩,⟨⟨(R Z665 u69 69),(R (R Z5962 u10 10) u74 74),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1513,Z7089,Z1513,Z1513⟩,⟨Z2580,Z7815,Z2580,Z2580⟩,Z3689⟩,⟨⟨Z813,(R Z6446 u85 85),Z813,Z813⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7243 u10 10) u74 74),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R (R (R Z2856 u103 103) u117 117) u120 120),(R Z5014 u36 36)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5330 u36 36),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1107 24),Z6861,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z2164 u108 108),Z7477,(R Z2164 u108 108),(R Z2164 u108 108)⟩,Z3195⟩,⟨⟨(R u72 Z388 72),Z5606,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R u91 Z1391 91),Z6983,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2440 44),Z7733,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3382⟩,⟨⟨Z700,(R (R Z6102 u10 10) u74 74),Z700,Z700⟩,⟨Z1535,Z7147,Z1535,Z1535⟩,⟨Z2630,Z7851,Z2630,Z2630⟩,Z3763⟩,⟨⟨(R Z878 u85 85),Z6592,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1788 u36 36),(R (R Z7262 u10 10) u74 74),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 Z2932 121),Z5072⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5390,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1152 24),Z6895,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u44 Z2224 44),Z7526,(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3257⟩,⟨⟨Z534,Z5725,Z534,Z534⟩,⟨(R u91 Z1426 91),Z7013,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2464,Z7759,Z2464,Z2464⟩,Z3519⟩,⟨⟨Z754,(R (R Z6201 u10 10) u74 74),Z754,Z754⟩,⟨Z1553,(R (R Z7178 u10 10) u74 74),Z1553,Z1553⟩,Z2677,Z3866⟩,⟨⟨Z926,(R (R Z6714 u10 10) u74 74),Z926,Z926⟩,⟨Z1863,(R (R Z7290 u10 10) u74 74),Z1863,Z1863⟩,(R u57 Z2954 57),Z5095⟩⟩,⟨⟨⟨(R u72 Z174 72),Z5452,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R (R Z6916 u10 10) u74 74),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u37 Z2291 37),(R Z7579 u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u56 Z3284 56)⟩,⟨⟨Z596,(R Z5773 u36 36),Z596,Z596⟩,⟨Z1496,(R (R Z7039 u10 10) u74 74),Z1496,Z1496⟩,⟨(R (R Z2537 u97 97) u117 117),Z7788,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3632⟩,⟨⟨Z778,Z6314,Z778,Z778⟩,⟨(R u24 Z1620 24),(R (R Z7206 u10 10) u74 74),(R u24 Z1620 24),(R u24 Z1620 24)⟩,(R u37 Z2720 37),Z4922⟩,⟨⟨(R u24 Z995 24),(R (R Z6756 u10 10) u74 74),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u102 (R u101 Z1937 101) 102),Z7374,(R u102 (R u101 Z1937 101) 102),(R u102 (R u101 Z1937 101) 102)⟩,(R u121 (R u91 Z3029 91) 121),Z5136⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5190,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1067,Z6839,Z1067,Z1067⟩,⟨(R u72 Z2055 72),Z7451,(R u72 Z2055 72),(R u72 Z2055 72)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z321 u8 8),Z5525,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u27 Z1377 27),Z6950,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2418,(R Z7619 u85 85),Z2418,Z2418⟩,Z3341⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z6046,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1517,(R Z7099 u85 85),Z1517,Z1517⟩,⟨Z2586,Z7835,Z2586,Z2586⟩,Z3697⟩,⟨⟨(R u72 Z818 72),Z6534,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z7247 u10 10) u74 74),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u56 (R u24 Z2869 24) 56),Z5022⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5364,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1111 24),Z6871,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2170,Z7483,Z2170,Z2170⟩,Z3202⟩,⟨⟨(R u72 Z397 72),(R Z5616 u36 36),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R u27 Z1395 27),Z6995,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2444,Z7739,Z2444,Z2444⟩,Z3390⟩,⟨⟨(R Z719 u74 74),Z6126,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1539,Z7158,Z1539,Z1539⟩,Z2646,Z3791⟩,⟨⟨Z901,Z6615,Z901,Z901⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z7269 u10 10) u74 74),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u121 Z2936 121),Z5077⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5400,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1194,(R (R Z6902 u10 10) u74 74),Z1194,Z1194⟩,⟨(R u44 Z2230 44),Z7533,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u56 Z3269 56)⟩,⟨⟨(R u91 Z548 91),Z5737,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1430 91),Z7023,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2471,Z7764,Z2471,Z2471⟩,Z3563⟩,⟨⟨Z759,(R (R Z6210 u10 10) u74 74),Z759,Z759⟩,⟨(R u27 Z1572 27),(R (R Z7184 u10 10) u74 74),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2688,Z3875⟩,⟨⟨Z931,Z6726,Z931,Z931⟩,⟨(R u37 Z1879 37),Z7299,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2975 121),Z5104⟩⟩,⟨⟨⟨(R u72 Z184 72),Z5461,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6924,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2350 u38 38),(R Z7589 u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3297⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z5788 u36 36),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1501,(R (R Z7044 u10 10) u74 74),Z1501,Z1501⟩,⟨Z2553,Z7795,Z2553,Z2553⟩,Z3639⟩,⟨⟨Z784,Z6366,Z784,Z784⟩,⟨Z1635,(R (R Z7212 u10 10) u74 74),Z1635,Z1635⟩,(R u56 Z2766 56),Z4945⟩,⟨⟨(R u24 Z1008 24),(R (R Z6761 u10 10) u74 74),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u102 (R u101 Z1941 101) 102),Z7391,(R u102 (R u101 Z1941 101) 102),(R u102 (R u101 Z1941 101) 102)⟩,Z3052,Z5145⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5223,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1098 24),Z6844,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u121 Z2106 121),Z7462,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3174⟩,⟨⟨Z326,(R Z5550 u36 36),Z326,Z326⟩,⟨(R u91 Z1381 91),(R Z6961 u85 85),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2432 u103 103) u109 109),(R Z7627 u85 85),(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,Z3355⟩,⟨⟨Z675,Z6066,Z675,Z675⟩,⟨Z1524,Z7131,Z1524,Z1524⟩,⟨Z2592,Z7839,Z2592,Z2592⟩,Z3742⟩,⟨⟨Z822,Z6555,Z822,Z822⟩,⟨(R u102 Z1750 102),(R (R Z7252 u10 10) u74 74),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u56 (R u24 Z2875 24) 56),Z5039⟩⟩,⟨⟨⟨Z88,(R Z5375 u36 36),Z88,Z88⟩,⟨Z1140,Z6875,Z1140,Z1140⟩,⟨Z2209,(R Z7495 u85 85),Z2209,Z2209⟩,Z3211⟩,⟨⟨(R (R u72 Z404 72) u88 88),(R Z5670 u36 36),(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨(R u27 Z1401 27),Z7001,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2449,Z7744,Z2449,Z2449⟩,Z3446⟩,⟨⟨Z724,Z6162,Z724,Z724⟩,⟨Z1544,Z7162,Z1544,Z1544⟩,Z2651,Z3835⟩,⟨⟨Z911,Z6664,Z911,Z911⟩,⟨Z1845,(R (R Z7280 u10 10) u74 74),Z1845,Z1845⟩,(R u121 Z2942 121),Z5083⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5420,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1198 u85 85) u88 88),(R (R Z6907 u10 10) u74 74),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u44 Z2239 44),Z7544,(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3274⟩,⟨⟨(R u91 Z557 91),(R Z5754 u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1461,Z7027,Z1461,Z1461⟩,⟨Z2485,Z7772,Z2485,Z2485⟩,Z3579⟩,⟨⟨Z765,(R (R Z6226 u10 10) u74 74),Z765,Z765⟩,⟨(R u91 Z1586 91),(R (R Z7192 u10 10) u74 74),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2698 u120 120),Z3883⟩,⟨⟨Z935,Z6740,Z935,Z935⟩,⟨(R u37 Z1883 37),Z7347,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u121 Z2979 121),Z5116⟩⟩,⟨⟨⟨Z191,(R Z5472 u36 36),Z191,Z191⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6931,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2355 u38 38),(R Z7594 u85 85),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3306⟩,⟨⟨Z624,Z5817,Z624,Z624⟩,⟨Z1505,(R (R Z7049 u10 10) u74 74),Z1505,Z1505⟩,⟨Z2560,Z7806,Z2560,Z2560⟩,Z3645⟩,⟨⟨(R Z803 u8 8),Z6386,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1648,(R (R (R Z7219 u10 10) u74 74) u85 85),Z1648,Z1648⟩,Z2797,Z4959⟩,⟨⟨Z1029,Z6785,Z1029,Z1029⟩,⟨(R u37 Z1962 37),(R Z7413 u85 85),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z3089,(R Z5154 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5171,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1037 u88 88),(R Z6810 u85 85),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u37 Z1973 37),Z7438,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R Z3101 u108 108)⟩,⟨⟨Z247,Z5489,Z247,Z247⟩,⟨Z1344,Z6940,Z1344,Z1344⟩,⟨Z2388,(R Z7604 u85 85),Z2388,Z2388⟩,(R Z3314 u120 120)⟩,⟨⟨Z644,Z5872,Z644,Z644⟩,⟨Z1510,Z7079,Z1510,Z1510⟩,⟨Z2571,Z7812,Z2571,Z2571⟩,Z3666⟩,⟨⟨(R u72 Z808 72),(R Z6430 u85 85),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R Z1657 u88 88),(R (R Z7239 u10 10) u74 74),(R Z1657 u88 88),(R Z1657 u88 88)⟩,Z2850,Z5005⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5318,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1104,Z6857,Z1104,Z1104⟩,⟨(R u44 Z2128 44),Z7474,(R u44 Z2128 44),(R u44 Z2128 44)⟩,Z3184⟩,⟨⟨(R u72 Z383 72),Z5591,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u91 Z1387 91),(R Z6968 u85 85),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2437,Z7699,Z2437,Z2437⟩,Z3376⟩,⟨⟨Z686,Z6086,Z686,Z686⟩,⟨Z1532,Z7139,Z1532,Z1532⟩,⟨Z2623,Z7845,Z2623,Z2623⟩,Z3750⟩,⟨⟨(R u1 Z842 1),Z6582,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1765,(R (R Z7257 u10 10) u74 74),Z1765,Z1765⟩,(R u57 Z2929 57),Z5065⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5382,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1148,Z6891,Z1148,Z1148⟩,⟨(R Z2220 u108 108),Z7519,(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3246⟩,⟨⟨(R u65 Z450 65),(R Z5714 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1423 91),Z7010,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2454 44),Z7756,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3491⟩,⟨⟨Z751,(R (R Z6190 u10 10) u74 74),Z751,Z751⟩,⟨Z1550,Z7171,Z1550,Z1550⟩,(R u56 Z2660 56),Z3859⟩,⟨⟨Z921,Z6698,Z921,Z921⟩,⟨Z1854,(R (R Z7287 u10 10) u74 74),Z1854,Z1854⟩,(R u57 Z2948 57),Z5091⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z5441,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R (R Z6913 u10 10) u74 74),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u37 Z2278 37),Z7564,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u56 Z3281 56)⟩,⟨⟨(R u44 Z574 44),(R Z5768 u36 36),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1489,Z7034,Z1489,Z1489⟩,⟨(R u121 Z2516 121),Z7784,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3615⟩,⟨⟨Z775,(R Z6298 u85 85),Z775,Z775⟩,⟨(R u91 Z1597 91),(R (R Z7199 u10 10) u74 74),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u37 Z2710 37),(R Z4911 u36 36)⟩,⟨⟨(R u91 Z980 91),(R (R (R Z6751 u10 10) u74 74) u85 85),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u102 (R u101 Z1934 101) 102),Z7364,(R u102 (R u101 Z1934 101) 102),(R u102 (R u101 Z1934 101) 102)⟩,(R u57 (R u27 Z3003 27) 57),Z5127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5178,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1063,(R Z6817 u85 85),Z1063,Z1063⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7447,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z272 u38 38),Z5496,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1355,Z6945,Z1355,Z1355⟩,⟨Z2403,(R Z7609 u85 85),Z2403,Z2403⟩,Z3322⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z5963 u10 10) u74 74),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1514,Z7090,Z1514,Z1514⟩,⟨Z2582,Z7816,Z2582,Z2582⟩,Z3690⟩,⟨⟨(R u72 Z814 72),Z6494,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z7244 u10 10) u74 74),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R (R Z2857 u103 103) u120 120),(R Z5018 u36 36)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5342 u36 36),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1108 24),Z6862,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R (R Z2165 u74 74) u108 108),Z7478,(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,Z3197⟩,⟨⟨(R u72 Z390 72),(R Z5608 u36 36),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u91 Z1392 91),Z6986,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2441 44),Z7735,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3384⟩,⟨⟨Z701,Z6106,Z701,Z701⟩,⟨Z1536,Z7148,Z1536,Z1536⟩,Z2632,Z3775⟩,⟨⟨Z883,Z6598,Z883,Z883⟩,⟨Z1791,(R (R Z7266 u10 10) u74 74),Z1791,Z1791⟩,(R u121 Z2933 121),Z5073⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5394,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1158 24),Z6898,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u44 Z2226 44),Z7528,(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3260⟩,⟨⟨(R u91 Z541 91),Z5733,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1427 91),Z7014,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2465,Z7760,Z2465,Z2465⟩,Z3524⟩,⟨⟨Z755,(R (R Z6202 u10 10) u74 74),Z755,Z755⟩,⟨(R u27 Z1554 27),(R (R Z7179 u10 10) u74 74),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2681,Z3868⟩,⟨⟨Z927,Z6721,Z927,Z927⟩,⟨(R Z1866 u108 108),(R (R Z7291 u10 10) u74 74),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u57 Z2955 57),Z5099⟩⟩,⟨⟨⟨Z175,(R Z5454 u36 36),Z175,Z175⟩,⟨(R u56 (R u24 Z1216 24) 56),Z6917,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2329,(R Z7582 u85 85),Z2329,Z2329⟩,Z3291⟩,⟨⟨Z608,(R Z5776 u36 36),Z608,Z608⟩,⟨(R Z1498 u85 85),(R (R (R Z7040 u10 10) u74 74) u85 85),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2541,Z7790,Z2541,Z2541⟩,Z3633⟩,⟨⟨Z780,Z6320,Z780,Z780⟩,⟨(R u24 Z1621 24),(R (R Z7207 u10 10) u74 74),(R u24 Z1621 24),(R u24 Z1621 24)⟩,Z2753,Z4937⟩,⟨⟨(R u24 Z1001 24),(R (R Z6758 u10 10) u74 74),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u102 (R u101 Z1938 101) 102),Z7384,(R u102 (R u101 Z1938 101) 102),(R u102 (R u101 Z1938 101) 102)⟩,(R u121 (R u91 Z3038 91) 121),(R Z5138 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5191,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1095,Z6840,Z1095,Z1095⟩,⟨Z2086,Z7453,Z2086,Z2086⟩,(R (R Z3155 u109 109) u117 117)⟩,⟨⟨(R Z322 u8 8),Z5536,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1378 91),Z6951,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2427,(R Z7621 u85 85),Z2427,Z2427⟩,Z3351⟩,⟨⟨Z671,(R Z6050 u85 85),Z671,Z671⟩,⟨Z1518,(R Z7101 u85 85),Z1518,Z1518⟩,⟨Z2587,Z7836,Z2587,Z2587⟩,Z3726⟩,⟨⟨Z819,Z6538,Z819,Z819⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7248 u10 10) u74 74),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u56 Z2870 56),Z5026⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5366,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1112,Z6872,Z1112,Z1112⟩,⟨(R u44 Z2175 44),Z7485,(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3207⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z5636,(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨(R u27 Z1397 27),Z6996,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u44 Z2446 44),Z7740,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3425⟩,⟨⟨Z721,Z6130,Z721,Z721⟩,⟨Z1540,Z7159,Z1540,Z1540⟩,Z2647,Z3816⟩,⟨⟨Z906,Z6618,Z906,Z906⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z7270 u10 10) u74 74),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u121 Z2937 121),(R Z5078 u36 36)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5403,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1195 u85 85) u88 88),(R (R Z6903 u10 10) u74 74),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u44 Z2233 44),Z7540,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3271⟩,⟨⟨(R u91 Z550 91),Z5750,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1446,Z7024,Z1446,Z1446⟩,⟨Z2477,Z7765,Z2477,Z2477⟩,Z3564⟩,⟨⟨Z760,(R (R Z6218 u10 10) u74 74),Z760,Z760⟩,⟨(R u91 Z1580 91),(R (R Z7187 u10 10) u74 74),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2694 u120 120),Z3879⟩,⟨⟨Z932,Z6728,Z932,Z932⟩,⟨(R u37 Z1880 37),Z7301,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2976 121),Z5112⟩⟩,⟨⟨⟨(R u72 Z185 72),Z5462,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6926,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2351 u38 38),(R Z7591 u85 85),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3300⟩,⟨⟨(R Z616 u108 108),Z5789,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1502,(R (R Z7045 u10 10) u74 74),Z1502,Z1502⟩,⟨Z2554,Z7803,Z2554,Z2554⟩,Z3641⟩,⟨⟨Z787,Z6369,Z787,Z787⟩,⟨Z1642,(R (R Z7213 u10 10) u74 74),Z1642,Z1642⟩,Z2771,Z4955⟩,⟨⟨Z1018,(R (R Z6762 u10 10) u74 74),Z1018,Z1018⟩,⟨(R u37 Z1959 37),Z7392,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u44 Z3064 44),Z5146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5228,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1099 24),Z6845,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R (R Z2112 u97 97) u109 109),Z7464,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,Z3178⟩,⟨⟨(R u72 Z334 72),Z5552,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1382 91),(R Z6962 u85 85),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2433 u103 103),(R Z7629 u85 85),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3359⟩,⟨⟨Z679,Z6069,Z679,Z679⟩,⟨Z1526,Z7132,Z1526,Z1526⟩,⟨Z2594,Z7840,Z2594,Z2594⟩,Z3743⟩,⟨⟨(R u72 Z823 72),Z6558,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1752,(R (R Z7253 u10 10) u74 74),Z1752,Z1752⟩,(R u56 (R u24 Z2877 24) 56),Z5058⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5376 u36 36),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1141,Z6880,Z1141,Z1141⟩,⟨Z2211,(R Z7496 u85 85),Z2211,Z2211⟩,Z3233⟩,⟨⟨(R (R u72 Z405 72) u88 88),(R Z5671 u36 36),(R (R u72 Z405 72) u88 88),(R (R u72 Z405 72) u88 88)⟩,⟨(R u27 Z1403 27),Z7003,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2450,Z7745,Z2450,Z2450⟩,Z3447⟩,⟨⟨Z726,Z6166,Z726,Z726⟩,⟨Z1545,Z7165,Z1545,Z1545⟩,(R u56 Z2652 56),Z3837⟩,⟨⟨Z913,Z6666,Z913,Z913⟩,⟨Z1847,(R (R Z7281 u10 10) u74 74),Z1847,Z1847⟩,(R u121 Z2943 121),Z5085⟩⟩,⟨⟨⟨Z141,(R Z5421 u36 36),Z141,Z141⟩,⟨(R u24 Z1202 24),(R (R Z6908 u10 10) u74 74),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u44 Z2242 44),Z7554,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u56 Z3275 56)⟩,⟨⟨(R u91 Z558 91),(R Z5760 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1467,Z7028,Z1467,Z1467⟩,⟨(R Z2486 u108 108),Z7773,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3589⟩,⟨⟨Z768,(R Z6242 u85 85),Z768,Z768⟩,⟨(R u91 Z1590 91),(R (R Z7193 u10 10) u74 74),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2699 u120 120),Z4621⟩,⟨⟨(R u27 Z954 27),Z6742,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1885 37),Z7353,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2980 121),(R Z5117 u36 36)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5474,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6933 u85 85),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u102 Z2366 102),(R Z7596 u85 85),(R u102 Z2366 102),(R u102 Z2366 102)⟩,Z3309⟩,⟨⟨Z639,Z5820,Z639,Z639⟩,⟨Z1506,(R (R Z7050 u10 10) u74 74),Z1506,Z1506⟩,⟨Z2561,Z7807,Z2561,Z2561⟩,Z3647⟩,⟨⟨Z804,Z6394,Z804,Z804⟩,⟨Z1651,(R (R (R Z7221 u10 10) u74 74) u85 85),Z1651,Z1651⟩,(R u102 Z2798 102),Z4963⟩,⟨⟨Z1030,Z6796,Z1030,Z1030⟩,⟨(R u37 Z1969 37),(R Z7415 u85 85),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z3093,(R Z5155 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5175,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1038 u88 88),(R Z6812 u85 85),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u37 Z1974 37),Z7440,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R Z3102 u108 108)⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z5491,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1348,Z6941,Z1348,Z1348⟩,⟨Z2389,(R Z7606 u85 85),Z2389,Z2389⟩,(R Z3315 u120 120)⟩,⟨⟨Z647,Z5954,Z647,Z647⟩,⟨Z1511,Z7085,Z1511,Z1511⟩,⟨Z2574,Z7813,Z2574,Z2574⟩,Z3668⟩,⟨⟨(R u72 Z811 72),(R Z6434 u85 85),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R Z1658 u88 88),(R (R Z7240 u10 10) u74 74),(R Z1658 u88 88),(R Z1658 u88 88)⟩,(R (R (R Z2853 u103 103) u117 117) u120 120),(R Z5012 u36 36)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5320,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1105,Z6859,Z1105,Z1105⟩,⟨(R u44 Z2129 44),Z7475,(R u44 Z2129 44),(R u44 Z2129 44)⟩,Z3186⟩,⟨⟨(R u72 Z384 72),Z5596,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u91 Z1388 91),(R Z6970 u85 85),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2438,Z7702,Z2438,Z2438⟩,Z3378⟩,⟨⟨Z687,Z6094,Z687,Z687⟩,⟨Z1533,Z7140,Z1533,Z1533⟩,⟨Z2626,Z7849,Z2626,Z2626⟩,Z3754⟩,⟨⟨(R u65 Z859 65),Z6586,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1786 u36 36),(R (R Z7259 u10 10) u74 74),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u121 Z2930 121),Z5066⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5383,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1149 24),Z6892,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z2221 u108 108),Z7522,(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3247⟩,⟨⟨(R Z455 u74 74),(R Z5716 u36 36),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1424 91),Z7011,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2455,Z7757,Z2455,Z2455⟩,Z3495⟩,⟨⟨Z752,(R (R Z6194 u10 10) u74 74),Z752,Z752⟩,⟨Z1551,(R (R Z7173 u10 10) u74 74),Z1551,Z1551⟩,Z2662,Z3861⟩,⟨⟨Z924,Z6706,Z924,Z924⟩,⟨Z1856,(R (R Z7288 u10 10) u74 74),Z1856,Z1856⟩,(R u57 Z2950 57),(R Z5092 u36 36)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z5443,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R (R Z6914 u10 10) u74 74),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u37 Z2285 37),Z7565,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u56 Z3282 56)⟩,⟨⟨(R u44 Z583 44),(R Z5771 u36 36),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1494 u85 85),Z7035,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u121 Z2523 121),Z7785,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3619⟩,⟨⟨Z776,Z6308,Z776,Z776⟩,⟨(R u91 Z1598 91),(R (R Z7200 u10 10) u74 74),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u37 Z2716 37),Z4912⟩,⟨⟨Z985,(R (R Z6754 u10 10) u74 74),Z985,Z985⟩,⟨(R u102 (R u101 Z1935 101) 102),Z7371,(R u102 (R u101 Z1935 101) 102),(R u102 (R u101 Z1935 101) 102)⟩,(R u57 (R u27 Z3012 27) 57),(R Z5128 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5180,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1065,Z6829,Z1065,Z1065⟩,⟨(R u102 (R u72 Z2050 72) 102),Z7448,(R u102 (R u72 Z2050 72) 102),(R u102 (R u72 Z2050 72) 102)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u72 Z287 72),Z5510,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1356 u74 74),(R Z6946 u85 85),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2404,(R Z7610 u85 85),Z2404,Z2404⟩,Z3326⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5994,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1515,Z7092,Z1515,Z1515⟩,⟨Z2583,Z7833,Z2583,Z2583⟩,Z3691⟩,⟨⟨Z816,Z6498,Z816,Z816⟩,⟨Z1712,(R (R Z7245 u10 10) u74 74),Z1712,Z1712⟩,(R (R Z2858 u103 103) u117 117),(R Z5020 u36 36)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5353 u36 36),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1109 24),Z6869,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R (R Z2166 u74 74) u108 108),Z7479,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,Z3199⟩,⟨⟨(R u72 Z392 72),(R Z5610 u36 36),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u91 Z1393 91),Z6992,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2442 44),Z7736,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3385⟩,⟨⟨Z705,Z6110,Z705,Z705⟩,⟨Z1537,Z7149,Z1537,Z1537⟩,Z2639,Z3776⟩,⟨⟨Z894,Z6606,Z894,Z894⟩,⟨Z1799,(R (R Z7267 u10 10) u74 74),Z1799,Z1799⟩,(R u121 Z2934 121),Z5074⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5397,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1164,Z6900,Z1164,Z1164⟩,⟨(R u44 Z2227 44),Z7530,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3264⟩,⟨⟨(R u91 Z544 91),Z5735,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1428 91),Z7015,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2469,Z7761,Z2469,Z2469⟩,Z3525⟩,⟨⟨Z757,(R (R Z6203 u10 10) u74 74),Z757,Z757⟩,⟨(R u27 Z1558 27),(R (R Z7180 u10 10) u74 74),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2682,Z3873⟩,⟨⟨Z929,Z6723,Z929,Z929⟩,⟨(R Z1870 u108 108),(R (R Z7292 u10 10) u74 74),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u121 Z2973 121),Z5100⟩⟩,⟨⟨⟨(R u72 Z180 72),Z5457,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z6921,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2342,(R Z7586 u85 85),Z2342,Z2342⟩,Z3293⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z5778 u36 36),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R Z1499 u85 85),(R (R Z7042 u10 10) u74 74),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2547,Z7791,Z2547,Z2547⟩,Z3635⟩,⟨⟨Z781,Z6338,Z781,Z781⟩,⟨(R u24 Z1626 24),(R (R Z7209 u10 10) u74 74),(R u24 Z1626 24),(R u24 Z1626 24)⟩,(R u56 Z2754 56),Z4941⟩,⟨⟨(R u24 Z1002 24),(R (R Z6759 u10 10) u74 74),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u102 (R u101 Z1939 101) 102),Z7387,(R u102 (R u101 Z1939 101) 102),(R u102 (R u101 Z1939 101) 102)⟩,(R u121 (R u91 Z3040 91) 121),Z5139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5201,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1096 24),Z6842,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u121 Z2093 121),Z7455,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3158⟩,⟨⟨(R Z323 u8 8),(R Z5542 u36 36),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1379 91),Z6953,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2429 u103 103) u109 109),(R Z7622 u85 85),(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,Z3352⟩,⟨⟨Z673,(R Z6052 u85 85),Z673,Z673⟩,⟨Z1519,Z7128,Z1519,Z1519⟩,⟨Z2589,Z7837,Z2589,Z2589⟩,Z3727⟩,⟨⟨(R u72 Z820 72),Z6546,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R Z1737 u38 38),(R (R Z7249 u10 10) u74 74),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u56 (R u24 Z2872 24) 56),Z5029⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5373 u36 36),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1138,Z6873,Z1138,Z1138⟩,⟨(R u44 Z2179 44),(R Z7491 u85 85),(R u44 Z2179 44),(R u44 Z2179 44)⟩,Z3208⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z5656,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u27 Z1398 27),Z6998,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2447 44),Z7742,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3441⟩,⟨⟨(R Z722 u74 74),Z6134,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1542,Z7160,Z1542,Z1542⟩,(R u56 Z2648 56),Z3823⟩,⟨⟨Z908,Z6654,Z908,Z908⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z7271 u10 10) u74 74),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u121 Z2940 121),Z5081⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5405,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1196 u85 85) u88 88),(R (R (R Z6904 u10 10) u74 74) u85 85),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u44 Z2235 44),Z7541,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u56 Z3272 56)⟩,⟨⟨(R u91 Z554 91),Z5751,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1447,Z7025,Z1447,Z1447⟩,⟨(R Z2482 u108 108),Z7770,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3570⟩,⟨⟨Z761,(R (R Z6222 u10 10) u74 74),Z761,Z761⟩,⟨(R u91 Z1584 91),(R (R (R Z7189 u10 10) u74 74) u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2695 u120 120),Z3880⟩,⟨⟨Z933,Z6730,Z933,Z933⟩,⟨(R u37 Z1881 37),Z7303,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u121 Z2977 121),Z5113⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z5466 u36 36),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6928,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2353 u38 38),(R Z7592 u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3302⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z5793,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1503,(R (R Z7047 u10 10) u74 74),Z1503,Z1503⟩,⟨Z2557,Z7804,Z2557,Z2557⟩,Z3642⟩,⟨⟨Z793,Z6371,Z793,Z793⟩,⟨Z1644,(R (R (R Z7217 u10 10) u74 74) u85 85),Z1644,Z1644⟩,(R Z2778 u38 38),(R Z4956 u36 36)⟩,⟨⟨Z1019,(R (R Z6763 u10 10) u74 74),Z1019,Z1019⟩,⟨(R u37 Z1960 37),Z7394,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u44 Z3069 44),(R Z5150 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5276 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1101,Z6847,Z1101,Z1101⟩,⟨Z2117,Z7465,Z2117,Z2117⟩,Z3180⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z5569,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u91 Z1383 91),(R Z6963 u85 85),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2434 u103 103) u109 109),Z7688,(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,Z3372⟩,⟨⟨Z680,Z6070,Z680,Z680⟩,⟨Z1527,Z7133,Z1527,Z1527⟩,⟨Z2615,Z7841,Z2615,Z2615⟩,Z3746⟩,⟨⟨Z826,Z6562,Z826,Z826⟩,⟨(R u102 Z1755 102),(R (R Z7254 u10 10) u74 74),(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u56 (R u24 Z2878 24) 56),Z5059⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5379 u36 36),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1142 u85 85) u88 88),Z6881,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨Z2214,(R Z7498 u85 85),Z2214,Z2214⟩,Z3236⟩,⟨⟨(R u1 Z417 1),Z5691,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1404 27),Z7004,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2451,Z7746,Z2451,Z2451⟩,Z3465⟩,⟨⟨Z733,(R (R Z6174 u10 10) u74 74),Z733,Z733⟩,⟨Z1547,Z7167,Z1547,Z1547⟩,(R u56 Z2654 56),Z3841⟩,⟨⟨Z914,Z6670,Z914,Z914⟩,⟨Z1848,(R (R Z7282 u10 10) u74 74),Z1848,Z1848⟩,(R u121 Z2944 121),Z5088⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5431,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u24 Z1203 24),(R (R Z6909 u10 10) u74 74),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z7555,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,Z3277⟩,⟨⟨Z560,(R Z5761 u36 36),Z560,Z560⟩,⟨Z1469,Z7030,Z1469,Z1469⟩,⟨(R Z2487 u108 108),Z7774,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3598⟩,⟨⟨Z770,Z6250,Z770,Z770⟩,⟨(R u91 Z1591 91),(R (R Z7194 u10 10) u74 74),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u37 Z2703 37),Z4904⟩,⟨⟨(R u91 Z967 91),Z6745,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R u37 Z1888 37) u38 38),Z7354,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u121 Z2981 121),Z5120⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5478,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1307,Z6935,Z1307,Z1307⟩,⟨Z2374,(R Z7597 u85 85),Z2374,Z2374⟩,(R Z3311 u120 120)⟩,⟨⟨Z640,Z5850,Z640,Z640⟩,⟨Z1507,(R (R Z7051 u10 10) u74 74),Z1507,Z1507⟩,⟨Z2562,Z7808,Z2562,Z2562⟩,Z3651⟩,⟨⟨(R u72 Z805 72),Z6398,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R Z1653 u88 88),(R (R (R Z7224 u10 10) u74 74) u85 85),(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u102 Z2799 102),Z4970⟩,⟨⟨Z1031,Z6800,Z1031,Z1031⟩,⟨(R u37 Z1970 37),(R Z7417 u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z3096,(R Z5156 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5176,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1040 u88 88),(R Z6814 u85 85),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2011,Z7444,Z2011,Z2011⟩,(R Z3103 u108 108)⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z5492,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1351,Z6942,Z1351,Z1351⟩,⟨Z2392,(R Z7607 u85 85),Z2392,Z2392⟩,(R Z3316 u120 120)⟩,⟨⟨Z650,(R (R Z5961 u10 10) u74 74),Z650,Z650⟩,⟨Z1512,Z7086,Z1512,Z1512⟩,⟨Z2578,Z7814,Z2578,Z2578⟩,Z3670⟩,⟨⟨(R u72 Z812 72),(R Z6442 u85 85),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7242 u10 10) u74 74),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R (R (R Z2855 u103 103) u117 117) u120 120),(R Z5013 u36 36)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5321,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1106 24),Z6860,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u44 Z2131 44),Z7476,(R u44 Z2131 44),(R u44 Z2131 44)⟩,Z3193⟩,⟨⟨(R u72 Z386 72),Z5601,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u91 Z1390 91),Z6982,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2439,Z7719,Z2439,Z2439⟩,Z3380⟩,⟨⟨Z691,Z6098,Z691,Z691⟩,⟨Z1534,Z7146,Z1534,Z1534⟩,⟨Z2627,Z7850,Z2627,Z2627⟩,Z3756⟩,⟨⟨(R u65 Z866 65),Z6590,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1787 u36 36),(R (R Z7261 u10 10) u74 74),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u121 Z2931 121),Z5070⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5387,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1151 24),Z6893,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2222,Z7525,Z2222,Z2222⟩,Z3251⟩,⟨⟨(R u27 Z518 27),Z5718,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1425 91),Z7012,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2463,Z7758,Z2463,Z2463⟩,Z3517⟩,⟨⟨Z753,(R (R Z6198 u10 10) u74 74),Z753,Z753⟩,⟨Z1552,(R (R Z7177 u10 10) u74 74),Z1552,Z1552⟩,(R u56 Z2665 56),Z3864⟩,⟨⟨Z925,Z6710,Z925,Z925⟩,⟨Z1860,(R (R Z7289 u10 10) u74 74),Z1860,Z1860⟩,(R u57 Z2953 57),Z5093⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z5444 u36 36),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u24 Z1212 24),(R (R Z6915 u10 10) u74 74),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u37 Z2290 37),(R Z7578 u85 85),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3283⟩,⟨⟨(R u44 Z585 44),(R Z5772 u36 36),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1495 u85 85),(R (R Z7038 u10 10) u74 74),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u121 Z2529 121),Z7786,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3620⟩,⟨⟨Z777,Z6310,Z777,Z777⟩,⟨Z1606,(R (R Z7201 u10 10) u74 74),Z1606,Z1606⟩,(R u37 Z2719 37),Z4914⟩,⟨⟨Z989,(R (R Z6755 u10 10) u74 74),Z989,Z989⟩,⟨(R u102 (R u101 Z1936 101) 102),Z7373,(R u102 (R u101 Z1936 101) 102),(R u102 (R u101 Z1936 101) 102)⟩,(R u57 (R u27 Z3014 27) 57),Z5131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5184,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1066,Z6833,Z1066,Z1066⟩,⟨(R u102 (R u72 Z2052 72) 102),Z7449,(R u102 (R u72 Z2052 72) 102),(R u102 (R u72 Z2052 72) 102)⟩,(R u121 Z3138 121)⟩,⟨⟨Z300,Z5521,Z300,Z300⟩,⟨(R Z1357 u74 74),Z6949,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2414,(R Z7618 u85 85),Z2414,Z2414⟩,Z3339⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z6034 u10 10) u74 74),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1516,Z7094,Z1516,Z1516⟩,⟨Z2585,Z7834,Z2585,Z2585⟩,Z3696⟩,⟨⟨(R u72 Z817 72),Z6526,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z7246 u10 10) u74 74),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u56 (R u24 Z2863 24) 56),Z5021⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5363 u36 36),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1110 24),Z6870,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R (R Z2169 u74 74) u108 108),Z7482,(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,Z3200⟩,⟨⟨(R u72 Z394 72),(R Z5615 u36 36),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1394,Z6993,Z1394,Z1394⟩,⟨Z2443,Z7738,Z2443,Z2443⟩,Z3388⟩,⟨⟨Z713,(R Z6118 u85 85),Z713,Z713⟩,⟨Z1538,Z7150,Z1538,Z1538⟩,Z2644,Z3786⟩,⟨⟨Z898,Z6613,Z898,Z898⟩,⟨Z1811,(R (R Z7268 u10 10) u74 74),Z1811,Z1811⟩,(R u121 Z2935 121),Z5075⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5398,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1193,(R (R Z6901 u10 10) u74 74),Z1193,Z1193⟩,⟨(R u44 Z2229 44),Z7531,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u56 Z3266 56)⟩,⟨⟨(R u91 Z546 91),Z5736,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1429 91),Z7022,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2470,Z7763,Z2470,Z2470⟩,Z3550⟩,⟨⟨Z758,(R (R Z6204 u10 10) u74 74),Z758,Z758⟩,⟨(R u27 Z1559 27),(R (R Z7182 u10 10) u74 74),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2683,Z3874⟩,⟨⟨Z930,Z6725,Z930,Z930⟩,⟨(R u37 Z1878 37),Z7296,(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u121 Z2974 121),Z5101⟩⟩,⟨⟨⟨Z181,Z5459,Z181,Z181⟩,⟨(R u24 (R Z1222 u8 8) 24),Z6923,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2345,(R Z7588 u85 85),Z2345,Z2345⟩,Z3294⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z5787 u36 36),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1500,(R (R Z7043 u10 10) u74 74),Z1500,Z1500⟩,⟨Z2551,Z7794,Z2551,Z2551⟩,Z3637⟩,⟨⟨Z783,(R Z6350 u85 85),Z783,Z783⟩,⟨Z1629,(R (R Z7211 u10 10) u74 74),Z1629,Z1629⟩,(R u56 Z2764 56),Z4943⟩,⟨⟨Z1005,(R (R Z6760 u10 10) u74 74),Z1005,Z1005⟩,⟨(R u102 (R u101 Z1940 101) 102),Z7388,(R u102 (R u101 Z1940 101) 102),(R u102 (R u101 Z1940 101) 102)⟩,(R u121 (R u91 Z3041 91) 121),Z5141⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5208,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1097 24),Z6843,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R u121 Z2100 121),Z7458,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3172⟩,⟨⟨(R Z324 u8 8),(R Z5544 u36 36),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1380 91),Z6956,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2430 u103 103) u109 109),(R Z7623 u85 85),(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,Z3353⟩,⟨⟨Z674,Z6058,Z674,Z674⟩,⟨Z1520,Z7129,Z1520,Z1520⟩,⟨Z2591,Z7838,Z2591,Z2591⟩,Z3729⟩,⟨⟨(R u72 Z821 72),Z6553,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u102 Z1749 102),(R (R Z7251 u10 10) u74 74),(R u102 Z1749 102),(R u102 Z1749 102)⟩,(R u56 (R u24 Z2874 24) 56),Z5033⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5374 u36 36),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1139,Z6874,Z1139,Z1139⟩,⟨Z2207,(R Z7493 u85 85),Z2207,Z2207⟩,Z3210⟩,⟨⟨(R (R u72 Z403 72) u88 88),Z5661,(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,⟨(R u27 Z1400 27),Z7000,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 Z2448 44),Z7743,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3443⟩,⟨⟨(R Z723 u74 74),Z6158,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1543,Z7161,Z1543,Z1543⟩,Z2649,Z3833⟩,⟨⟨Z910,Z6658,Z910,Z910⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7279 u10 10) u74 74),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u121 Z2941 121),Z5082⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5409,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1197 u85 85) u88 88),(R (R Z6906 u10 10) u74 74),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u44 Z2236 44),Z7543,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u56 Z3273 56)⟩,⟨⟨(R u91 Z555 91),Z5752,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1455,Z7026,Z1455,Z1455⟩,⟨(R Z2483 u108 108),Z7771,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3574⟩,⟨⟨Z764,(R (R Z6224 u10 10) u74 74),Z764,Z764⟩,⟨(R u91 Z1585 91),(R (R Z7191 u10 10) u74 74),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2696 u120 120),Z3881⟩,⟨⟨Z934,(R (R Z6731 u10 10) u74 74),Z934,Z934⟩,⟨(R u37 Z1882 37),(R Z7324 u85 85),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u121 Z2978 121),Z5115⟩⟩,⟨⟨⟨Z187,(R Z5470 u36 36),Z187,Z187⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6929,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2354 u38 38),(R Z7593 u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3303⟩,⟨⟨Z621,Z5799,Z621,Z621⟩,⟨Z1504,(R (R Z7048 u10 10) u74 74),Z1504,Z1504⟩,⟨Z2558,Z7805,Z2558,Z2558⟩,Z3644⟩,⟨⟨(R Z801 u8 8),Z6378,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1645,(R (R (R Z7218 u10 10) u74 74) u85 85),Z1645,Z1645⟩,(R u102 Z2796 102),Z4957⟩,⟨⟨Z1025,Z6778,Z1025,Z1025⟩,⟨(R u37 Z1961 37),Z7403,(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z3074,(R Z5151 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5315,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1102,Z6848,Z1102,Z1102⟩,⟨(R u44 Z2118 44),Z7466,(R u44 Z2118 44),(R u44 Z2118 44)⟩,Z3181⟩,⟨⟨(R u72 Z380 72),Z5587,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u91 Z1384 91),(R Z6965 u85 85),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2435,Z7691,Z2435,Z2435⟩,Z3373⟩,⟨⟨Z681,Z6071,Z681,Z681⟩,⟨Z1529,Z7134,Z1529,Z1529⟩,⟨Z2616,Z7842,Z2616,Z2616⟩,Z3747⟩,⟨⟨Z830,Z6570,Z830,Z830⟩,⟨(R u102 Z1757 102),(R (R Z7255 u10 10) u74 74),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u56 (R u24 Z2879 24) 56),Z5062⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5380 u36 36),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1144 u85 85) u88 88),Z6882,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R Z2217 u108 108),Z7512,(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3239⟩,⟨⟨(R u65 Z443 65),(R Z5709 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1421 91),Z7006,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2452 44),Z7754,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3470⟩,⟨⟨Z739,(R (R Z6178 u10 10) u74 74),Z739,Z739⟩,⟨Z1548,Z7168,Z1548,Z1548⟩,Z2656,Z3854⟩,⟨⟨Z918,Z6674,Z918,Z918⟩,⟨Z1850,(R (R Z7284 u10 10) u74 74),Z1850,Z1850⟩,(R u121 Z2945 121),Z5089⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5432,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R (R Z6911 u10 10) u74 74),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z7556,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u56 Z3278 56)⟩,⟨⟨Z565,(R Z5765 u36 36),Z565,Z565⟩,⟨Z1476,Z7031,Z1476,Z1476⟩,⟨(R u57 Z2490 57),Z7775,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3603⟩,⟨⟨Z771,Z6254,Z771,Z771⟩,⟨(R u91 Z1592 91),(R (R Z7196 u10 10) u74 74),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u37 Z2706 37),Z4906⟩,⟨⟨(R u91 Z971 91),(R (R Z6749 u10 10) u74 74),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u102 (R u101 Z1932 101) 102),Z7358,(R u102 (R u101 Z1932 101) 102),(R u102 (R u101 Z1932 101) 102)⟩,(R u121 Z2982 121),Z5124⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5481,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1329,Z6937,Z1329,Z1329⟩,⟨(R Z2378 u109 109),(R Z7599 u85 85),(R Z2378 u109 109),(R Z2378 u109 109)⟩,(R Z3312 u120 120)⟩,⟨⟨Z642,Z5851,Z642,Z642⟩,⟨Z1508,(R (R Z7052 u10 10) u74 74),Z1508,Z1508⟩,⟨Z2563,Z7809,Z2563,Z2563⟩,Z3661⟩,⟨⟨Z806,(R Z6406 u85 85),Z806,Z806⟩,⟨(R Z1654 u88 88),(R (R (R Z7225 u10 10) u74 74) u85 85),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R (R Z2801 u117 117) u120 120),(R Z4981 u36 36)⟩,⟨⟨Z1035,(R Z6807 u85 85),Z1035,Z1035⟩,⟨(R u37 Z1971 37),(R Z7419 u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R Z3099 u108 108),Z5158⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21860 ok21860)
