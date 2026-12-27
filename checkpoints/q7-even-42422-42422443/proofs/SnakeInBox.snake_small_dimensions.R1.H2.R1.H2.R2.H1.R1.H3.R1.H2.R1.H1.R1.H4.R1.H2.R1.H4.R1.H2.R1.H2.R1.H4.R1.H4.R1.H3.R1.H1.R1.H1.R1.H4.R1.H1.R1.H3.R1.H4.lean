import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s41221 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8658067577) (lf 13153992772) (lf 57349)) (node (lf 34636831121423) (lf 1144021520621748288) (lf 34636831121423) (lf 34636831121423)) (node (lf 12416524441) (lf 9372081002112122585152) (lf 12416524441) (lf 12416524441)) (node (lf 68725718556701) (lf 6493974566855176880140) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 9740205152083657170950) (lf 3522841) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 8265006124671624773784) (lf 105562780467244) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12953575585) (lf 1112485875318915098) (lf 12953575585) (lf 12953575585)) (node (lf 17248821409) (lf 8117360104038119899150) (lf 17248821409) (lf 17248821409))) (node (node (lf 14161191059) (lf 3342667) (lf 14161191059) (lf 14161191059)) (node (lf 10920724719606218145800) (lf 837755296490553372) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 876611) (lf 120952453726259) (lf 876611) (lf 876611)) (node (lf 7449747505) (lf 1071938082557263892) (lf 7449747505) (lf 7449747505))) (node (node (lf 10805780631) (lf 3219847) (lf 10805780631) (lf 10805780631)) (node (lf 105564995960976) (lf 7822320299542938452008) (lf 105564995960976) (lf 105564995960976)) (node (lf 134705007206549) (lf 8117288043145546956808) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153058410315284664) (lf 990879885126402080) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1597587) (lf 141304224751809) (lf 1153030364848586822) (lf 1597587)) (node (lf 88521357582479) (lf 1144031966183538774) (lf 88521357582479) (lf 88521357582479)) (node (lf 16845889723) (lf 693629112828510216) (lf 16845889723) (lf 16845889723)) (node (lf 69825498701911) (lf 8781442889593360089100) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 1206980094170578948) (lf 3195173) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 29140078370853) (lf 1008911879311720512) (lf 29140078370853) (lf 29140078370853)) (node (lf 565315) (lf 990879885126164512) (lf 565315) (lf 565315)) (node (lf 15369789605) (lf 120955809267726) (lf 15369789605) (lf 15369789605))) (node (node (lf 83418980840616371454885892) (lf 3490135) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1523886) (lf 9150422815860589019164) (lf 1523886) (lf 1523886)) (node (lf 5436465223) (lf 16577691740) (lf 5436465223) (lf 5436465223)) (node (lf 2007267) (lf 90170288537626) (lf 2007267) (lf 2007267))) (node (node (lf 85231410240267290920763402) (lf 107212988088350) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416622741) (lf 1116988373152940076) (lf 12416622741) (lf 12416622741)) (node (lf 14430150857) (lf 96766150443016) (lf 14430150857) (lf 14430150857)) (node (lf 14020102025499227619420) (lf 96768029491236) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 15972810832) (lf 11074084997)) (node (lf 8191210140627843072142) (lf 783712106733486108) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 138551351525532) (lf 1112477078286237708) (lf 138551351525532) (lf 138551351525532)) (node (lf 140202699612375) (lf 1071933684510752780) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 96216999387271) (lf 3473717) (lf 96216999387271) (lf 96216999387271)) (node (lf 125906229436549) (lf 1144031962760986710) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670172896167502018) (lf 12013830180) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1108016365720846502) (lf 7231844334202947633172) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1677910035) (lf 3391845) (lf 1677910035) (lf 1677910035)) (node (lf 16040468655) (lf 7379454321087469649950) (lf 16040468655) (lf 16040468655)) (node (lf 1071978770998018190) (lf 6051162634893771505672) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8389566565) (lf 8117459189826991996954) (lf 8389566565) (lf 8389566565))) (node (node (lf 15944730714125) (lf 1135014318682636312) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564857) (lf 1144030862041055276) (lf 1564857) (lf 1564857)) (node (lf 16711950489) (lf 1071931485487497224) (lf 16711950489) (lf 16711950489)) (node (lf 2072821) (lf 130852890460196) (lf 2072821) (lf 2072821)))) (node (node (node (lf 4764852231) (lf 3211535) (lf 4764852231) (lf 4764852231)) (node (lf 123705863954589) (lf 1008893187614048286) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953575583) (lf 792714901700608020) (lf 12953575583) (lf 12953575583)) (node (lf 53332689952801) (lf 7231817309306648477710) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 88520417976457) (lf 3440961) (lf 88520417976457) (lf 88520417976457)) (node (lf 15503532199) (lf 7895918118056491204636) (lf 15503532199) (lf 15503532199)) (node (lf 8486466154191170060422) (lf 13153894451) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523735143) (lf 8781442893991406600212) (lf 8523735143) (lf 8523735143))) (node (node (lf 1253401) (lf 3482023) (lf 1253401) (lf 1253401)) (node (lf 35737416622125) (lf 864783491727196200) (lf 35737416622125) (lf 35737416622125)) (node (lf 51132995625029) (lf 7231790284410349322248) (lf 51132995625029) (lf 51132995625029)) (node (lf 991351) (lf 8117306070738196004896) (lf 991351) (lf 991351))) (node (node (lf 14832345243) (lf 138551552344108) (lf 14832345243) (lf 14832345243)) (node (lf 3825639465) (lf 9298167918430513791028) (lf 3825639465) (lf 3825639465)) (node (lf 14832853203) (lf 7231790286609372577804) (lf 14832853203) (lf 14832853203)) (node (lf 140203773386943) (lf 1071953475720052784) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 286727) (lf 8658067521) (lf 120959433146436) (lf 286727)) (node (lf 34636696870927) (lf 1026930679290298440) (lf 34636696870927) (lf 34636696870927)) (node (lf 1531963) (lf 9298276022413756923988) (lf 1531963) (lf 1531963)) (node (lf 12839492372788973043740) (lf 87970325725196) (lf 12839492372788973043740) (lf 12839492372788973043740))) (node (node (lf 110511187435657) (lf 3277083) (lf 110511187435657) (lf 110511187435657)) (node (lf 1335331) (lf 123154966773804) (lf 1335331) (lf 1335331)) (node (lf 141300197744801) (lf 98416626106394) (lf 141300197744801) (lf 141300197744801)) (node (lf 7181492323) (lf 7305793436785970806798) (lf 7181492323) (lf 7181492323))) (node (node (lf 7748434236364146507923) (lf 3260753) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716705222821) (lf 1116978477548273692) (lf 101716705222821) (lf 101716705222821)) (node (lf 1794253) (lf 135804584968272) (lf 1794253) (lf 1794253)) (node (lf 1657395038999150640) (lf 9445723839029763080212) (lf 1657395038999150640) (lf 1657395038999150640))) (node (node (lf 10805780629) (lf 3441021) (lf 10805780629) (lf 10805780629)) (node (lf 483379) (lf 8265096200508301541416) (lf 483379) (lf 483379)) (node (lf 12618104422856248672278) (lf 9445453616455050592264) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615675) (lf 1153009474127659040) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 872488965) (lf 1157564759124410560) (lf 122059079008326) (lf 872488965)) (node (lf 122608365609119) (lf 1135032463510175844) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953542813) (lf 891787497708085256) (lf 12953542813) (lf 12953542813)) (node (lf 69825364418591) (lf 8191237151226128269324) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 85771571798148) (lf 3408169) (lf 85771571798148) (lf 85771571798148)) (node (lf 55528894341157) (lf 963880281084444744) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630403) (lf 12013797408) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 9445732842930482954254) (lf 15369543845) (lf 15369543845))) (node (node (lf 99516071190661) (lf 3244381) (lf 99516071190661) (lf 99516071190661)) (node (lf 164929965760548) (lf 9150539909450900865052) (lf 164929965760548) (lf 164929965760548)) (node (lf 6375989319) (lf 14899142750) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 792718202181648410) (lf 2023635) (lf 2023635))) (node (node (lf 102815008792731) (lf 109960827043851) (lf 102815008792731) (lf 102815008792731)) (node (lf 16443154597) (lf 954865381221548076) (lf 16443154597) (lf 16443154597)) (node (lf 16711950551) (lf 8117450172732132589576) (lf 16711950551) (lf 16711950551)) (node (lf 17249050875) (lf 8781532974780047196196) (lf 17249050875) (lf 17249050875)))) (node (node (node (lf 13221601413) (lf 3178761) (lf 9445732885811436437596) (lf 13221601413)) (node (lf 35736342749213) (lf 900805697045331996) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362592315) (lf 135799081926668) (lf 4362592315) (lf 4362592315)) (node (lf 140202699514015) (lf 9445723834631716569100) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 113811198828687) (lf 3473719) (lf 113811198828687) (lf 113811198828687)) (node (lf 8412526037914533249156) (lf 1144037460319125600) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670172895966150788) (lf 891809491229130800) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8255299691) (lf 8781370836397368541204) (lf 8255299691) (lf 8255299691))) (node (node (lf 5838659603) (lf 3408231) (lf 5838659603) (lf 5838659603)) (node (lf 131404458762415) (lf 9371702681051725103134) (lf 131404458762415) (lf 131404458762415)) (node (lf 5839167571) (lf 8781280757807751200776) (lf 5839167571) (lf 5839167571)) (node (lf 7852564533) (lf 10335420442) (lf 7852564533) (lf 7852564533))) (node (node (lf 51129505521685) (lf 900827138461597726) (lf 51129505521685) (lf 51129505521685)) (node (lf 1564851) (lf 1144037459110920236) (lf 1564851) (lf 1564851)) (node (lf 1117015867253227672) (lf 9445723832432693313544) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 70927023726687) (lf 8117450194722365145136) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 11208302727) (lf 3391763) (lf 11208302727) (lf 11208302727)) (node (lf 123705863954577) (lf 92368640770088) (lf 123705863954577) (lf 123705863954577)) (node (lf 17114325179) (lf 81369229582356) (lf 17114325179) (lf 17114325179)) (node (lf 70925010313249) (lf 6051252710184853962766) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 720655664502898824) (lf 3195205) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 15503581351) (lf 756690502258327580) (lf 15503581351) (lf 15503581351)) (node (lf 40136939708425) (lf 1071964475467087940) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324327) (lf 107762072190996) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 18143619751945) (lf 3473779) (lf 18143619751945) (lf 18143619751945)) (node (lf 35737416605737) (lf 1144006672784916520) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544308434414017740820) (lf 8191020976244990836744) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2040055) (lf 8117360113933724549152) (lf 2040055) (lf 2040055))) (node (node (lf 10805813389) (lf 1026927929504596020) (lf 10805813389) (lf 10805813389)) (node (lf 4362543129) (lf 9298113878533520130106) (lf 4362543129) (lf 4362543129)) (node (lf 16846151899) (lf 81373255860236) (lf 16846151899) (lf 16846151899)) (node (lf 9445881518900173848766) (lf 122057602613296) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1106053) (lf 70926620958785) (lf 8781650085962545086532) (lf 1106053)) (node (lf 86441664234464075638292494) (lf 1144024269602144328) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1414197357163462682) (lf 9298276029010826690656) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 139103053717661) (lf 738667310071709708) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 7379454313395251101828) (lf 3440927) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15235063971) (lf 900818891184865332) (lf 15235063971) (lf 15235063971)) (node (lf 12953460897) (lf 10335182874) (lf 12953460897) (lf 12953460897)) (node (lf 15504007331) (lf 9445615749340171108366) (lf 15504007331) (lf 15504007331))) (node (node (lf 46731190509587) (lf 3391829) (lf 46731190509587) (lf 46731190509587)) (node (lf 6789194545579406164104) (lf 7379481341585722294300) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 119860593524930) (lf 2023504) (lf 119860593524930) (lf 119860593524930)) (node (lf 974931) (lf 130851816718356) (lf 974931) (lf 974931))) (node (node (lf 101715631349897) (lf 3383707) (lf 101715631349897) (lf 101715631349897)) (node (lf 1532083) (lf 9371900844932887904296) (lf 1532083) (lf 1532083)) (node (lf 14430134471) (lf 8117306057544056471560) (lf 14430134471) (lf 14430134471)) (node (lf 16980599003) (lf 9445723845626832846880) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1409392645) (lf 1157563659344150720) (lf 9445804931310846591046) (lf 1409392645)) (node (lf 122606218076303) (lf 1144052856904466556) (lf 122606218076303) (lf 122606218076303)) (node (lf 16980074653) (lf 135798813491208) (lf 16980074653) (lf 16980074653)) (node (lf 105785658228184424664121374) (lf 891789697402585100) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 112160656171140) (lf 3457325) (lf 112160656171140) (lf 112160656171140)) (node (lf 88255274414891845003001860) (lf 1135017066924834888) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55531042054213) (lf 1112519960582537248) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808365639) (lf 6493947549655459119124) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 117110136283269) (lf 3211615) (lf 117110136283269) (lf 117110136283269)) (node (lf 34637904994319) (lf 9371909845535072895004) (lf 34637904994319) (lf 34637904994319)) (node (lf 6375989263) (lf 15973376110) (lf 6375989263) (lf 6375989263)) (node (lf 2056371) (lf 8781442897289941483546) (lf 2056371) (lf 2056371))) (node (node (lf 981871590655615122) (lf 123158389719136) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 516153) (lf 1144016568389681196) (lf 516153) (lf 516153)) (node (lf 15101239497) (lf 891787498379329544) (lf 15101239497) (lf 15101239497)) (node (lf 16980599005) (lf 990882084149657636) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 7231862348606289805445) (lf 3326217) (lf 140752387571806) (lf 7231862348606289805445)) (node (lf 53328528777241) (lf 1026906486611935260) (lf 53328528777241) (lf 53328528777241)) (node (lf 4228341791) (lf 9396215820) (lf 4228341791) (lf 4228341791)) (node (lf 9371954918371161129118) (lf 140746884644876) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 927837191354318991) (lf 3391803) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 2751782947) (lf 1144052853481914492) (lf 2751782947) (lf 2751782947)) (node (lf 98530627489893313900199942) (lf 990888681219186736) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2064612) (lf 8117306064141126238228) (lf 2064612) (lf 2064612))) (node (node (lf 10268893319) (lf 3539303) (lf 10268893319) (lf 10268893319)) (node (lf 12819226767) (lf 9297942726354516951070) (lf 12819226767) (lf 12819226767)) (node (lf 14430150867) (lf 7305550239107557474312) (lf 14430150867) (lf 14430150867)) (node (lf 16712114357) (lf 8781641055673546145818) (lf 16712114357) (lf 16712114357))) (node (node (lf 88521223397517) (lf 900812289282998283) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564823) (lf 1144050653250650156) (lf 1564823) (lf 1564823)) (node (lf 1794139) (lf 140746616209416) (lf 1794139) (lf 1794139)) (node (lf 115457138711704186634616894) (lf 891809488611885104) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13355835527) (lf 3227925) (lf 13355835527) (lf 13355835527)) (node (lf 106113677893777) (lf 900812294115098664) (lf 106113677893777) (lf 106113677893777)) (node (lf 1581121) (lf 9932529684) (lf 1581121) (lf 1581121)) (node (lf 141302345490653) (lf 7231862345302922264590) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 792721505079361672) (lf 3162439) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 26940786663461) (lf 7379454319987958022172) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490512069) (lf 108859637760070) (lf 13490512069) (lf 13490512069)) (node (lf 140203773255855) (lf 8117459186528457113620) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10330428900450345598996) (lf 3375481) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11215908654132681343016) (lf 7379508369780556333096) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 121510330785941) (lf 7231817306008113594376) (lf 121510330785941) (lf 121510330785941)) (node (lf 2039929) (lf 882793493264105504) (lf 2039929) (lf 2039929))) (node (node (lf 121506572181645) (lf 1144021519816441908) (lf 121506572181645) (lf 121506572181645)) (node (lf 8120639513) (lf 8265042170506912530496) (lf 8120639513) (lf 8120639513)) (node (lf 9224371956933029675162) (lf 6493947545257412608012) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658083965) (lf 891820483728162884) (lf 8658083965) (lf 8658083965))))) (node (node (node (node (lf 1204359) (lf 141304359002305) (lf 990900775847329862) (lf 1204359)) (node (lf 88521357615255) (lf 1135023667417153620) (lf 88521357615255) (lf 88521357615255)) (node (lf 1532059) (lf 9372081023002843512934) (lf 1532059) (lf 1532059)) (node (lf 9298167940976811278492) (lf 792710505600253964) (lf 9298167940976811278492) (lf 9298167940976811278492))) (node (node (lf 106507) (lf 3211553) (lf 106507) (lf 106507)) (node (lf 24741763391523) (lf 1008908580776837178) (lf 24741763391523) (lf 24741763391523)) (node (lf 141300197695665) (lf 1112485875721568288) (lf 141300197695665) (lf 141300197695665)) (node (lf 64328208785445) (lf 8781541969884674048014) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 46732801187861) (lf 3359063) (lf 46732801187861) (lf 46732801187861)) (node (lf 828759099802173576) (lf 9150368772665060474908) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1810637) (lf 140754065293392) (lf 1810637) (lf 1810637)) (node (lf 811059) (lf 87971265249306) (lf 811059) (lf 811059))) (node (node (lf 6789122479188201341064) (lf 3506559) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363716797751741530148) (lf 9298275998224501112872) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 122609976631495) (lf 9445471630853560107016) (lf 122609976631495) (lf 122609976631495)) (node (lf 16846119099) (lf 130852622024736) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 1153042459476590672) (lf 4630683653)) (node (lf 7010483411371519295630) (lf 1008889889079164952) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16980025501) (lf 12013600776) (lf 16980025501) (lf 16980025501)) (node (lf 123710025162911) (lf 9445624755439914237964) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 9961593105863866925062) (lf 3457327) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 125905424130211) (lf 1135023663994601556) (lf 125905424130211) (lf 125905424130211)) (node (lf 97926681115941660810297348) (lf 98417297195044) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407143526599) (lf 8117261028144852451348) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7822230218758660702340) (lf 3375457) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11142328850567662002214) (lf 9298275991627431346204) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 13893165199) (lf 5239505895649074839560) (lf 13893165199) (lf 13893165199)) (node (lf 8389599349) (lf 107762474844186) (lf 8389599349) (lf 8389599349))) (node (node (lf 1286173) (lf 878307490654584856) (lf 1286173) (lf 1286173)) (node (lf 417815) (lf 1008922871206674476) (lf 417815) (lf 417815)) (node (lf 14295834777) (lf 9445624753240890982408) (lf 14295834777) (lf 14295834777)) (node (lf 17249050845) (lf 120957285662756) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 2617319431) (lf 3260685) (lf 2617319431) (lf 2617319431)) (node (lf 10625756967207516225564) (lf 756691608480841758) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8523341855) (lf 12013649934) (lf 8523341855) (lf 8523341855)) (node (lf 53332690051153) (lf 81373390077966) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 97316511015053) (lf 3211583) (lf 97316511015053) (lf 97316511015053)) (node (lf 6912598055) (lf 9150395792063801491480) (lf 6912598055) (lf 6912598055)) (node (lf 127008023044231) (lf 12013928496) (lf 127008023044231) (lf 127008023044231)) (node (lf 1957999) (lf 792714903646765076) (lf 1957999) (lf 1957999))) (node (node (lf 10671546503) (lf 3539307) (lf 10671546503) (lf 10671546503)) (node (lf 131404458745999) (lf 9371954882630858309662) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430134419) (lf 9445372551661757775880) (lf 14430134419) (lf 14430134419)) (node (lf 16443547861) (lf 130852219371546) (lf 16443547861) (lf 16443547861))) (node (node (lf 10537361557) (lf 1135014319756378152) (lf 10537361557) (lf 10537361557)) (node (lf 2023575) (lf 9298194936729743179822) (lf 2023575) (lf 2023575)) (node (lf 6241869851) (lf 8781289767206029213708) (lf 6241869851) (lf 6241869851)) (node (lf 141304358887615) (lf 8781541988576371720240) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 40134926082057) (lf 3408153) (lf 40134926082057) (lf 40134926082057)) (node (lf 123708011454617) (lf 1134999474738790440) (lf 123708011454617) (lf 123708011454617)) (node (lf 11806492703664705568800) (lf 1153002877057654804) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 141302345490593) (lf 9445471634152094990350) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 5570256915) (lf 3375433) (lf 5570256915) (lf 5570256915)) (node (lf 26940786647049) (lf 9150341751067296202780) (lf 26940786647049) (lf 26940786647049)) (node (lf 110514207752328) (lf 13288128563) (lf 110514207752328) (lf 110514207752328)) (node (lf 139654017433774) (lf 9445624759837960749076) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 88520954929301) (lf 3473785) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751733905) (lf 7379562412976084877352) (lf 106114751733905) (lf 106114751733905)) (node (lf 16443416773) (lf 84671522357256) (lf 16443416773) (lf 16443416773)) (node (lf 1693423836756623416) (lf 8781532972581023940640) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1302559) (lf 954870336271843392) (lf 1302559) (lf 1302559)) (node (lf 16711622837) (lf 9298167925027583557696) (lf 16711622837) (lf 16711622837)) (node (lf 68725718605909) (lf 8117261023746805940236) (lf 68725718605909) (lf 68725718605909)) (node (lf 70927023808609) (lf 8781541999571487998020) (lf 70927023808609) (lf 70927023808609)))))) (node (node (node (node (node (lf 155653) (lf 70926889590881) (lf 1071964470836330564) (lf 155653)) (node (lf 52229017165839) (lf 954873085252239432) (lf 52229017165839) (lf 52229017165839)) (node (lf 16711622825) (lf 9298167929425630068808) (lf 16711622825) (lf 16711622825)) (node (lf 12839492374438441861204) (lf 720652911562194956) (lf 12839492374438441861204) (lf 12839492374438441861204))) (node (node (lf 9740205152083657170948) (lf 3162395) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 8265006124671624773776) (lf 109960827043884) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 17248559295) (lf 891797393312735258) (lf 17248559295) (lf 17248559295)) (node (lf 1153045214564941984) (lf 8191147080333092323342) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 10403111059) (lf 3178833) (lf 10403111059) (lf 10403111059)) (node (lf 97318121824421) (lf 954848888547016732) (lf 97318121824421) (lf 97318121824421)) (node (lf 12175328519692063621130) (lf 135804450734160) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 8657707057) (lf 1153002877057892372) (lf 8657707057) (lf 8657707057))) (node (node (lf 10268893321) (lf 3375485) (lf 10268893321) (lf 10268893321)) (node (lf 864788446912512144) (lf 8265042157312772997160) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 9003002017000365523092) (lf 8191075019440519381000) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056315) (lf 999887084515360800) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1597603) (lf 141304224555201) (lf 120959567364166) (lf 1597603)) (node (lf 122606352326807) (lf 1117015865977405536) (lf 122606352326807) (lf 122606352326807)) (node (lf 138001528610971) (lf 720650710592782344) (lf 138001528610971) (lf 138001528610971)) (node (lf 53332690001951) (lf 7305793435686459179020) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 1206988890263601156) (lf 3227941) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 24741763391493) (lf 1116998270368809024) (lf 24741763391493) (lf 24741763391493)) (node (lf 581699) (lf 1112510064977739808) (lf 581699) (lf 581699)) (node (lf 125909316706469) (lf 8781641049076476379150) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 83418980840616371656237060) (lf 3539287) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1523874) (lf 9297996768450533867548) (lf 1523874) (lf 1523874)) (node (lf 6376005711) (lf 1153042459476590643) (lf 6376005711) (lf 6376005711)) (node (lf 2007251) (lf 8781388854094412939290) (lf 2007251) (lf 2007251))) (node (node (lf 85232590831888008332066826) (lf 13087408172) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 101716973625493) (lf 1135002771930857516) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711868629) (lf 8781442887394336833544) (lf 16711868629) (lf 16711868629)) (node (lf 1711438235534573660) (lf 8781442902787499622436) (lf 1711438235534573660) (lf 1711438235534573660)))) (node (node (node (lf 13221568645) (lf 3358983) (lf 17180917840) (lf 13221568645)) (node (lf 8191210140077751713934) (lf 810733704497758236) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 138550948823196) (lf 792710503654096908) (lf 138550948823196) (lf 138550948823196)) (node (lf 122610245099679) (lf 1152998479011381260) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 96217938927759) (lf 3359031) (lf 96217938927759) (lf 96217938927759)) (node (lf 810740302977712260) (lf 1035951069262037088) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7822338331541218279556) (lf 11006828580) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108012517094375590) (lf 720657309608706068) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 2080579607) (lf 3424613) (lf 2080579607) (lf 2080579607)) (node (lf 97318524477583) (lf 8486258965512056012830) (lf 97318524477583) (lf 97318524477583)) (node (lf 6510223439) (lf 7305541231908302716936) (lf 6510223439) (lf 6510223439)) (node (lf 8389566549) (lf 108861986488346) (lf 8389566549) (lf 8389566549))) (node (node (lf 51129237069845) (lf 1144021517937393688) (lf 51129237069845) (lf 51129237069845)) (node (lf 1515687) (lf 1135024762163740716) (lf 1515687) (lf 1515687)) (node (lf 16711753881) (lf 8191345235418162102280) (lf 16711753881) (lf 16711753881)) (node (lf 16980549853) (lf 140748495257636) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 79187223900077411688054791) (lf 3244303) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 88521357598865) (lf 1116979578671136798) (lf 88521357598865) (lf 88521357598865)) (node (lf 17114341567) (lf 792714906264010772) (lf 17114341567) (lf 17114341567)) (node (lf 70925010329633) (lf 693632413309550606) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 97316510998665) (lf 3522881) (lf 97316510998665) (lf 97316510998665)) (node (lf 11745419427) (lf 8264852999531353325596) (lf 11745419427) (lf 11745419427)) (node (lf 8486466157489704943750) (lf 13154803780) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449927727) (lf 7305793440084505690132) (lf 7449927727) (lf 7449927727))) (node (node (lf 18143619768341) (lf 3359091) (lf 18143619768341) (lf 18143619768341)) (node (lf 3288719405) (lf 954855485616783400) (lf 3288719405) (lf 3288719405)) (node (lf 64327672045637) (lf 7305577260705321746440) (lf 64327672045637) (lf 64327672045637)) (node (lf 1040503) (lf 90170691190816) (lf 1040503) (lf 1040503))) (node (node (lf 88521223348365) (lf 878307492533633076) (lf 88521223348365) (lf 88521223348365)) (node (lf 3825639449) (lf 9371954894725486215220) (lf 3825639449) (lf 3825639449)) (node (lf 16846135515) (lf 7305577262904345001996) (lf 16846135515) (lf 16846135515)) (node (lf 9445881521099734106334) (lf 8191345257408394657840) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 548871) (lf 70926889394241) (lf 8781641078763290329156) (lf 548871)) (node (lf 52228882915343) (lf 1035937878545055816) (lf 52228882915343) (lf 52228882915343)) (node (lf 1414164371814629402) (lf 9372062998708729348180) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12839492374438441811996) (lf 8781370831999322030092) (lf 12839492374438441811996) (lf 12839492374438441811996))) (node (node (lf 110512261177481) (lf 3326235) (lf 110512261177481) (lf 110512261177481)) (node (lf 10699552943005363372067) (lf 136349106503724) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 12953526449) (lf 135800021450778) (lf 12953526449) (lf 12953526449)) (node (lf 7181459491) (lf 882783597659455502) (lf 7181459491) (lf 7181459491))) (node (node (lf 1220629) (lf 3342673) (lf 1220629) (lf 1220629)) (node (lf 97318121808009) (lf 1134992876326191132) (lf 97318121808009) (lf 97318121808009)) (node (lf 1695939) (lf 655411) (lf 1695939) (lf 1695939)) (node (lf 1007733) (lf 122055723565076) (lf 1007733) (lf 1007733))) (node (node (lf 101715094446217) (lf 3473789) (lf 101715094446217) (lf 101715094446217)) (node (lf 417827) (lf 8486457129393218813992) (lf 417827) (lf 417827)) (node (lf 12618104419007622332438) (lf 6493992579054663139336) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8523833403) (lf 8191345248612301635616) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1409359877) (lf 9482770506747171569856) (lf 9445732873716808532038) (lf 1409359877)) (node (lf 87421577519247) (lf 1135033563021803622) (lf 87421577519247) (lf 87421577519247)) (node (lf 16980123835) (lf 1112497968739041288) (lf 16980123835) (lf 16980123835)) (node (lf 105785658228184424664186958) (lf 107761535320076) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 918820095555379332) (lf 3457321) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 88253503491431971867082756) (lf 1008916277358231624) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1728707) (lf 10738393120) (lf 1728707) (lf 1728707)) (node (lf 134705543946405) (lf 130851414065166) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 117110136316053) (lf 3277149) (lf 117110136316053) (lf 117110136316053)) (node (lf 164929965760524) (lf 9298113862040845713436) (lf 164929965760524) (lf 164929965760524)) (node (lf 7449731143) (lf 16577708126) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 8117360110635189665818) (lf 2023603) (lf 2023603))) (node (node (lf 120409073885339) (lf 109964250185800) (lf 120409073885339) (lf 120409073885339)) (node (lf 16443154581) (lf 963872580610506796) (lf 16443154581) (lf 16443154581)) (node (lf 15101255833) (lf 107761266884616) (lf 15101255833) (lf 15101255833)) (node (lf 17249050875) (lf 9445615761434799013924) (lf 17249050875) (lf 17249050875)))) (node (node (node (lf 11074183301) (lf 3211529) (lf 130856648556636) (lf 11074183301)) (node (lf 53328528793629) (lf 954848892573876252) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362592287) (lf 1112510063635562508) (lf 4362592287) (lf 4362592287)) (node (lf 9371954918371161194702) (lf 122055186694156) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 783713206245908614) (lf 3506487) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1026919682161262724) (lf 1135033559599251558) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630279) (lf 1112497971423395888) (lf 1630279) (lf 1630279)) (node (lf 1630370142700265570) (lf 6493992585651732906004) (lf 1630370142700265570) (lf 1630370142700265570))) (node (node (lf 5838725143) (lf 3424615) (lf 5838725143) (lf 5838725143)) (node (lf 131403519221903) (lf 954849988058644510) (lf 131403519221903) (lf 131403519221903)) (node (lf 5704933395) (lf 9445363544462503018504) (lf 5704933395) (lf 5704933395)) (node (lf 7852433461) (lf 1071941381092147226) (lf 7852433461) (lf 7852433461))) (node (node (lf 51129505521677) (lf 1008893184392585246) (lf 51129505521677) (lf 51129505521677)) (node (lf 1466535) (lf 1117019159478976556) (lf 1466535) (lf 1466535)) (node (lf 1117010369560772760) (lf 122054918258696) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 69827243663455) (lf 8191237171017337569328) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 13355786375) (lf 3522835) (lf 13355786375) (lf 13355786375)) (node (lf 123708011454623) (lf 783718703803252776) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819226783) (lf 98416223453204) (lf 12819226783) (lf 12819226783)) (node (lf 70925010214945) (lf 720654011073822734) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 792713258540826760) (lf 3227973) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 15503515783) (lf 6420223628153316507676) (lf 15503515783) (lf 15503515783)) (node (lf 44535120453641) (lf 1153057307447263300) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076833839) (lf 8781532965983954173972) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 31337759285257) (lf 3506547) (lf 31337759285257) (lf 31337759285257)) (node (lf 3288703017) (lf 7822203205952626606120) (lf 3288703017) (lf 3288703017)) (node (lf 14832804051) (lf 81372987424776) (lf 14832804051) (lf 14832804051)) (node (lf 2089207) (lf 8191147090228696973344) (lf 2089207) (lf 2089207))) (node (node (lf 121506840682637) (lf 1035935128759353396) (lf 121506840682637) (lf 121506840682637)) (node (lf 8120705081) (lf 9298194943326812946490) (lf 8120705081) (lf 8120705081)) (node (lf 14967070875) (lf 8781316788803793485836) (lf 14967070875) (lf 14967070875)) (node (lf 9408965512754617893054) (lf 8781650074967428808752) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1204357) (lf 8657838145) (lf 9445732872617296904260) (lf 1204357)) (node (lf 86441664369572614550798358) (lf 963886881576763476) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564859) (lf 9372063005305799114848) (lf 1564859) (lf 1564859)) (node (lf 9298167940976811344076) (lf 90169349013516) (lf 9298167940976811344076) (lf 9298167940976811344076))) (node (node (lf 7379454317793297612932) (lf 3490079) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1368227) (lf 1008905282241953844) (lf 1368227) (lf 1368227)) (node (lf 17248559281) (lf 16577151002) (lf 17248559281) (lf 17248559281)) (node (lf 1035953273856082082) (lf 8117459183229922230286) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 46731190542357) (lf 3424597) (lf 46731190542357) (lf 46731190542357)) (node (lf 828759099802173604) (lf 7822203199355556839452) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14832738501) (lf 130853897093200) (lf 14832738501) (lf 14832738501)) (node (lf 1007699) (lf 140747421515796) (lf 1007699) (lf 1007699))) (node (node (lf 10805780617) (lf 3408255) (lf 10805780617) (lf 10805780617)) (node (lf 1466531) (lf 9298167911833444024360) (lf 1466531) (lf 1466531)) (node (lf 14967038151) (lf 8191093033839028895752) (lf 14967038151) (lf 14967038151)) (node (lf 16980598971) (lf 122056528871456) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 2483134469) (lf 3162371) (lf 999920069864292432) (lf 2483134469)) (node (lf 122608365592731) (lf 702645114417414168) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953493661) (lf 1112510063367127048) (lf 12953493661) (lf 12953493661)) (node (lf 105785658228184424395685918) (lf 8117459182130410602508) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 1171471) (lf 3359023) (lf 1171471) (lf 1171471)) (node (lf 88255274414894044026257412) (lf 1144024266179592264) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953940565910847266882) (lf 1153009474127421472) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 61029808136231) (lf 7231817312605183361044) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 6641530511650192507012) (lf 3277151) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 61026184060943) (lf 9371954881531346681884) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449731087) (lf 16577839214) (lf 7449731087) (lf 7449731087)) (node (lf 1859795) (lf 7305793443383040573466) (lf 1859795) (lf 1859795))) (node (node (lf 981886983952629915) (lf 136352529252472) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 466967) (lf 900825483422728236) (lf 466967) (lf 466967)) (node (lf 16711950549) (lf 8117459179931387346952) (lf 16711950549) (lf 16711950549)) (node (lf 17249050869) (lf 999889283538616356) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 1105927) (lf 3178765) (lf 9445804944504986124382) (lf 1105927)) (node (lf 53330676293661) (lf 1035913685866692636) (lf 53330676293661) (lf 53330676293661)) (node (lf 8523341883) (lf 16577036300) (lf 8523341883) (lf 8523341883)) (node (lf 9371954918370892693662) (lf 6493920524759159963662) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 927837191354310790) (lf 3440955) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 3154452519) (lf 702645107706527768) (lf 3154452519) (lf 3154452519)) (node (lf 98531217785703672605851654) (lf 1112510066051481648) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1867980) (lf 90169885884436) (lf 1867980) (lf 1867980))) (node (node (lf 14429659287) (lf 3359083) (lf 14429659287) (lf 14429659287)) (node (lf 16040583343) (lf 8265042151815214858270) (lf 16040583343) (lf 16040583343)) (node (lf 14698586323) (lf 8117206978352254140424) (lf 14698586323) (lf 14698586323)) (node (lf 16980549861) (lf 9445723842328297963546) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805813403) (lf 900827139132686376) (lf 10805813403) (lf 10805813403)) (node (lf 2023615) (lf 1144052852273938476) (lf 2023615) (lf 2023615)) (node (lf 6376104027) (lf 6493893502061884063756) (lf 6376104027) (lf 6376104027)) (node (lf 141304358985967) (lf 8117459201921619902512) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 13355901063) (lf 3277077) (lf 13355901063) (lf 13355901063)) (node (lf 123705863938193) (lf 963862688898400296) (lf 123705863938193) (lf 123705863938193)) (node (lf 35738356162593) (lf 12013699092) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025212065) (lf 8117306060842591354894) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1204243) (lf 3211591) (lf 1204243) (lf 1204243)) (node (lf 22542605918217) (lf 7822176177757792567324) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 135802974240838) (lf 110514274869385) (lf 110514274869385)) (node (lf 139654017630414) (lf 8191246162823429537812) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 10330428896601853558792) (lf 3408249) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106114751783081) (lf 7822257249148155150376) (lf 106114751783081) (lf 106114751783081)) (node (lf 14832804037) (lf 7305604282303086018568) (lf 14832804037) (lf 14832804037)) (node (lf 1693423836756623476) (lf 8117450185926272122912) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 14832345237) (lf 900827140340645946) (lf 14832345237) (lf 14832345237)) (node (lf 12953526453) (lf 9298113881832055013440) (lf 12953526453) (lf 12953526453)) (node (lf 1810525) (lf 7231817308207136849932) (lf 1810525) (lf 1810525)) (node (lf 70927023841377) (lf 8117459212916736180292) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 1335431) (lf 141304358969537) (lf 999907975236288582) (lf 1335431)) (node (lf 88521357615247) (lf 1144030866671910996) (lf 88521357615247) (lf 88521357615247)) (node (lf 2056379) (lf 9372081032898448162936) (lf 2056379) (lf 2056379)) (node (lf 9298154428528259072156) (lf 8117360102938608271372) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 122891) (lf 3277089) (lf 122891) (lf 122891)) (node (lf 29139809902627) (lf 1116994971833925690) (lf 29139809902627) (lf 29139809902627)) (node (lf 141300197695649) (lf 891800691847618592) (lf 141300197695649) (lf 141300197695649)) (node (lf 1603345245797105732) (lf 990869989521752078) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 83417800140907063963435012) (lf 3408215) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 828759099802157192) (lf 9297942725255005323292) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14832738445) (lf 14764703795) (lf 14832738445) (lf 14832738445)) (node (lf 679987) (lf 7231862351899992031258) (lf 679987) (lf 679987))) (node (node (lf 1269787) (lf 3539327) (lf 1269787) (lf 1269787)) (node (lf 11363716797751741530132) (lf 9372062974519473537064) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 118211661586583) (lf 7231916385199915925512) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144052860663316666) (lf 140748226822176) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 4630814725) (lf 3326211) (lf 14898937936) (lf 4630814725)) (node (lf 8191075032088930599054) (lf 711654512695427100) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 105565599989916) (lf 9127780360) (lf 105565599989916) (lf 105565599989916)) (node (lf 140202833862863) (lf 990868890010124300) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 9961593105864873598986) (lf 3506479) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 125906229436579) (lf 1008923973939626070) (lf 125906229436579) (lf 125906229436579)) (node (lf 11953940565910645915652) (lf 90167940087844) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 127008828350631) (lf 84672327663636) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7822230220957683957892) (lf 3440993) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702695) (lf 9372062967922403770396) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 5460866824533992112136) (lf 16040845519) (lf 16040845519)) (node (lf 8121131109) (lf 8781532969282489057306) (lf 8121131109) (lf 8121131109))) (node (node (lf 18143888236565) (lf 900827138058944536) (lf 18143888236565) (lf 18143888236565)) (node (lf 974871) (lf 1035944469373550636) (lf 974871) (lf 974871)) (node (lf 16711852185) (lf 990866690986868744) (lf 16711852185) (lf 16711852185)) (node (lf 2105597) (lf 8781641061171104284708) (lf 2105597) (lf 2105597)))) (node (node (node (lf 4764803079) (lf 3293453) (lf 4764803079) (lf 4764803079)) (node (lf 10625756967207516209176) (lf 837756401773658142) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 96114251527134608856825886) (lf 16577052686) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 70925010329693) (lf 8781316789903305113614) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 88520417992841) (lf 3350935) (lf 88520417992841) (lf 88520417992841)) (node (lf 11342766243) (lf 9298167903037351002136) (lf 11342766243) (lf 11342766243)) (node (lf 8486466157489772093634) (lf 11812134960) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449960551) (lf 8117360107336654782484) (lf 7449960551) (lf 7449960551))) (node (node (lf 14429708439) (lf 3285391) (lf 14429708439) (lf 14429708439)) (node (lf 8781505959783715618958) (lf 9298194927933650157598) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698569875) (lf 5682263782215928414216) (lf 14698569875) (lf 14698569875)) (node (lf 16443547829) (lf 140747824168986) (lf 16443547829) (lf 16443547829))) (node (node (lf 121506572230805) (lf 107214463729708) (lf 121506572230805) (lf 121506572230805)) (node (lf 9076653869361316282518) (lf 9298276001523035996206) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8255168603) (lf 5682263784414951669772) (lf 8255168603) (lf 8255168603)) (node (lf 141304358756543) (lf 990888681219424304) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 9740061028098481635332) (lf 3424537) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 123708011454609) (lf 95667175669804) (lf 123708011454609) (lf 123708011454609)) (node (lf 11806492703664705503264) (lf 1153057304226037780) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 17248821469) (lf 7231916388498450808846) (lf 17248821469) (lf 17248821469))) (node (node (lf 82814444134824463330082835) (lf 3162443) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31338833158153) (lf 9297915703657241051164) (lf 31338833158153) (lf 31338833158153)) (node (lf 745551) (lf 13289021510) (lf 745551) (lf 745551)) (node (lf 1144045712428351662) (lf 990873288056635412) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 84122774184073) (lf 3506553) (lf 84122774184073) (lf 84122774184073)) (node (lf 864788446912512144) (lf 8265006128515753967656) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14295802005) (lf 9445426594857286320136) (lf 14295802005) (lf 14295802005)) (node (lf 17249018101) (lf 9445615759235775758368) (lf 17249018101) (lf 17249018101))) (node (node (lf 18144022454287) (lf 963877535526600768) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953526441) (lf 9371954901322555981888) (lf 12953526441) (lf 12953526441)) (node (lf 68725987057749) (lf 84671790792716) (lf 68725987057749) (lf 68725987057749)) (node (lf 70927023808577) (lf 9445624786226239815748) (lf 70927023808577) (lf 70927023808577)))))) (node (node (node (node (node (lf 286725) (lf 70926889590849) (lf 1153029265336959044) (lf 286725)) (node (lf 52231030448159) (lf 963880284506996808) (lf 52231030448159) (lf 52231030448159)) (node (lf 16711622809) (lf 9150621005030519259220) (lf 16711622809) (lf 16711622809)) (node (lf 12839366271999406669852) (lf 8117288045344570212364) (lf 12839366271999406669852) (lf 12839366271999406669852))) (node (node (lf 92918464454791) (lf 3195163) (lf 92918464454791) (lf 92918464454791)) (node (lf 8265006124671624741008) (lf 116557896908844) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115691323553) (lf 1112497969947000858) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913040483) (lf 96766553096206) (lf 6913040483) (lf 6913040483))) (node (node (lf 14161207443) (lf 3211601) (lf 14161207443) (lf 14161207443)) (node (lf 92919941079177) (lf 963856087935975452) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695949) (lf 122052099571763) (lf 1695949) (lf 1695949)) (node (lf 202318730346544) (lf 120956211920916) (lf 202318730346544) (lf 202318730346544))) (node (node (lf 88520954912905) (lf 3391869) (lf 88520954912905) (lf 88520954912905)) (node (lf 105564995911824) (lf 9150485872852442087464) (lf 105564995911824) (lf 105564995911824)) (node (lf 1761367) (lf 87970057289736) (lf 1761367) (lf 1761367)) (node (lf 8523849851) (lf 10738073632) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 873787397950718084) (lf 141303956119745) (lf 8781641079862801956934) (lf 873787397950718084)) (node (lf 105014166282383) (lf 1135030264486920288) (lf 105014166282383) (lf 105014166282383)) (node (lf 16845856923) (lf 792708304630841352) (lf 16845856923) (lf 16845856923)) (node (lf 69825498701855) (lf 882782498147827724) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 1206988891270258698) (lf 3309861) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 55528357437477) (lf 1135012668878323776) (lf 55528357437477) (lf 55528357437477)) (node (lf 680003) (lf 1112511164489383968) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 122055320911886) (lf 16443547845) (lf 16443547845))) (node (node (lf 99516071190675) (lf 3178845) (lf 99516071190675) (lf 99516071190675)) (node (lf 12483674274) (lf 9371783744745506291740) (lf 12483674274) (lf 12483674274)) (node (lf 7449747535) (lf 1153057309057876060) (lf 7449747535) (lf 7449747535)) (node (lf 2007219) (lf 7231916395095520575514) (lf 2007219) (lf 2007219))) (node (node (lf 85232590957989897477251082) (lf 107214464483380) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 134702591025301) (lf 954862082686615596) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430150809) (lf 7305793433487435923464) (lf 14430150809) (lf 14430150809)) (node (lf 1711436586065756252) (lf 882795692287361060) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 122060555403356) (lf 10000375941)) (node (lf 1318945) (lf 837755302262030364) (lf 1318945) (lf 1318945)) (node (lf 138551351476380) (lf 792710508217499660) (lf 138551351476380) (lf 138551351476380)) (node (lf 140202699612319) (lf 8191345237617185357836) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 113810124972175) (lf 3408183) (lf 113810124972175) (lf 113810124972175)) (node (lf 1026919682362613922) (lf 1117015862554853472) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 8412634141899923931268) (lf 16577232932) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365720617126) (lf 8117288049742616723476) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1677910023) (lf 3457381) (lf 1677910023) (lf 1677910023)) (node (lf 131403519221927) (lf 9150341752166807830558) (lf 131403519221927) (lf 131403519221927)) (node (lf 6510223433) (lf 8117197971152999383048) (lf 6510223433) (lf 6510223433)) (node (lf 8389566517) (lf 990876586591518746) (lf 8389566517) (lf 8389566517))) (node (node (lf 51129237069837) (lf 1116978477548142603) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515671) (lf 1117015860944044076) (lf 1515671) (lf 1515671)) (node (lf 1117015867253227720) (lf 120955406614536) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2072797) (lf 7305793455477668479024) (lf 2072797) (lf 2072797)))) (node (node (node (lf 9597689991) (lf 3260687) (lf 9597689991) (lf 9597689991)) (node (lf 106113677910169) (lf 1134993977180651550) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819325103) (lf 1112485874916261908) (lf 12819325103) (lf 12819325103)) (node (lf 70925010313297) (lf 84671925010446) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 97317584773261) (lf 3547567) (lf 97317584773261) (lf 97317584773261)) (node (lf 15503515811) (lf 9297870667660967264284) (lf 15503515811) (lf 15503515811)) (node (lf 1646665) (lf 13154312260) (lf 1646665) (lf 1646665)) (node (lf 8523735087) (lf 882786896194338836) (lf 8523735087) (lf 8523735087))) (node (node (lf 13745439023113) (lf 3391859) (lf 13745439023113) (lf 13745439023113)) (node (lf 3288719401) (lf 1008898681950535720) (lf 3288719401) (lf 3288719401)) (node (lf 51132995510293) (lf 666607517010395144) (lf 51132995510293) (lf 51132995510293)) (node (lf 974951) (lf 8781388857392947822624) (lf 974951) (lf 974951))) (node (node (lf 10805813397) (lf 900827139937992756) (lf 10805813397) (lf 10805813397)) (node (lf 8120639541) (lf 9298059835337991585850) (lf 8120639541) (lf 8120639541)) (node (lf 14832853147) (lf 666609716033650700) (lf 14832853147) (lf 14832853147)) (node (lf 9445881521099734106302) (lf 120958090969136) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 548883) (lf 8658034785) (lf 9445723865418042146884) (lf 548883)) (node (lf 52228882882575) (lf 1117002671837872200) (lf 52228882882575) (lf 52228882882575)) (node (lf 1414197357364863026) (lf 9372081013107238862932) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 123709890977949) (lf 6493992581253686394892) (lf 123709890977949) (lf 123709890977949))) (node (node (lf 6198790635083801870468) (lf 3359007) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11208532131) (lf 138548129792044) (lf 11208532131) (lf 11208532131)) (node (lf 12953526433) (lf 990876586591281178) (lf 12953526433) (lf 12953526433)) (node (lf 15504023779) (lf 107761669537806) (lf 15504023779) (lf 15504023779))) (node (node (lf 15944596496403) (lf 3342675) (lf 15944596496403) (lf 15944596496403)) (node (lf 101716168319113) (lf 1144000075715149852) (lf 101716168319113) (lf 101716168319113)) (node (lf 1794255) (lf 1466448) (lf 1794255) (lf 1794255)) (node (lf 958547) (lf 8781650059574266019860) (lf 958547) (lf 958547))) (node (node (lf 10268876937) (lf 3539325) (lf 10268876937) (lf 10268876937)) (node (lf 417811) (lf 9150539916047970631720) (lf 417811) (lf 417811)) (node (lf 12618104422856248573974) (lf 7231862342004387381256) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255266875) (lf 120957017227296) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 2483101701) (lf 1157564759124213952) (lf 130855172161606) (lf 2483101701)) (node (lf 122606218076311) (lf 1135043458626453624) (lf 122606218076311) (lf 122606218076311)) (node (lf 12550840477) (lf 74772159815688) (lf 12550840477) (lf 12550840477)) (node (lf 105784551419033653416149022) (lf 8781532961585907662860) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 112159850864772) (lf 3391789) (lf 112159850864772) (lf 112159850864772)) (node (lf 88255274414894044227608610) (lf 1035937875122503752) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1859779) (lf 16577200160) (lf 1859779) (lf 1859779)) (node (lf 1099004218327990436) (lf 140747018862606) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 117108525670533) (lf 3342685) (lf 117108525670533) (lf 117108525670533)) (node (lf 1433647) (lf 8265105201110486532124) (lf 1433647) (lf 1433647)) (node (lf 5302181903) (lf 1153057309192093790) (lf 5302181903) (lf 5302181903)) (node (lf 2056419) (lf 8191147086930162090010) (lf 2056419) (lf 2056419))) (node (node (lf 102815008776339) (lf 116561319952468) (lf 102815008776339) (lf 102815008776339)) (node (lf 9002839869819446395028) (lf 1116994970222805036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711868617) (lf 8781532959386884407304) (lf 16711868617) (lf 16711868617)) (node (lf 16980599005) (lf 891802891542118436) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 13221666949) (lf 3227913) (lf 140752253354076) (lf 13221666949)) (node (lf 35736342749209) (lf 963856091828633628) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523358271) (lf 9395658764) (lf 8523358271) (lf 8523358271)) (node (lf 8265145767599913156766) (lf 9445732841830971326476) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 927828394321764486) (lf 3522871) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1026919682362613892) (lf 1135043455203901560) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 56630687899719) (lf 96762392371248) (lf 56630687899719) (lf 56630687899719)) (node (lf 16980418765) (lf 7231862348601457147924) (lf 16980418765) (lf 16980418765))) (node (node (lf 10268893331) (lf 3457383) (lf 10268893331) (lf 10268893331)) (node (lf 11745419407) (lf 1116979577059901470) (lf 11745419407) (lf 11745419407)) (node (lf 5839151123) (lf 5460875831733246869512) (lf 5839151123) (lf 5839151123)) (node (lf 16980582645) (lf 1153006175592775706) (lf 16980582645) (lf 16980582645))) (node (node (lf 51129237020685) (lf 107213658357800) (lf 51129237020685) (lf 51129237020685)) (node (lf 1466519) (lf 1135033558256893996) (lf 1466519) (lf 1466519)) (node (lf 1117015867253129368) (lf 8781650052977196253192) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 69826438225983) (lf 107763951239216) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 10134610055) (lf 3178773) (lf 10134610055) (lf 10134610055)) (node (lf 88521223381137) (lf 810740301567524904) (lf 88521223381137) (lf 88521223381137)) (node (lf 17114325167) (lf 81371847065620) (lf 17114325167) (lf 17114325167)) (node (lf 12987084341976450596896) (lf 87970459942926) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 792721505079378060) (lf 3260741) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 8486285992611741450374) (lf 6862945485923151052828) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120437257) (lf 108857020432435) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438324271) (lf 9445615752638705991700) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 31338296188937) (lf 3539315) (lf 31338296188937) (lf 31338296188937)) (node (lf 4362477613) (lf 8264925063722461151272) (lf 4362477613) (lf 4362477613)) (node (lf 14295916741) (lf 8781316786604770230280) (lf 14295916741) (lf 14295916741)) (node (lf 2023655) (lf 96767761055776) (lf 2023655) (lf 2023655))) (node (node (lf 14832378013) (lf 1116999922052169780) (lf 14832378013) (lf 14832378013)) (node (lf 3825541145) (lf 9298276008120105762874) (lf 3825541145) (lf 3825541145)) (node (lf 14698569883) (lf 9445399575458545303564) (lf 14698569883) (lf 14698569883)) (node (lf 2105473) (lf 130853695766576) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1335429) (lf 141304359002361) (lf 130855037943876) (lf 1335429)) (node (lf 86441664369572614550765582) (lf 1035944475614822484) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819325083) (lf 9372081019704308629600) (lf 12819325083) (lf 12819325083)) (node (lf 8265136760400524181660) (lf 7231916387398939181068) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 7379454317793767399558) (lf 3522847) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1859747) (lf 900822189719748666) (lf 1859747) (lf 1859747)) (node (lf 17248559265) (lf 1153006175592538138) (lf 17248559265) (lf 17248559265)) (node (lf 1876069) (lf 8191246159524894654478) (lf 1876069) (lf 1876069))) (node (node (lf 46732801155093) (lf 3473749) (lf 46732801155093) (lf 46732801155093)) (node (lf 792726454291169416) (lf 7895990175650529263644) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1679557) (lf 135805658841168) (lf 1679557) (lf 1679557)) (node (lf 1007667) (lf 9445804903823055896596) (lf 1007667) (lf 1007667))) (node (node (lf 12416458905) (lf 3441023) (lf 12416458905) (lf 12416458905)) (node (lf 1466515) (lf 9371954888128416448552) (lf 1466515) (lf 1466515)) (node (lf 14967038103) (lf 90169080578056) (lf 14967038103) (lf 14967038103)) (node (lf 17114816731) (lf 8781650066171335786528) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 4630618117) (lf 3195139) (lf 14764703824) (lf 4630618117)) (node (lf 122606218043535) (lf 756688309945958424) (lf 122606218043535) (lf 122606218043535)) (node (lf 16980123829) (lf 999873890375589896) (lf 16980123829) (lf 16980123829)) (node (lf 140202833862875) (lf 108861046964236) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 9961448981879698046982) (lf 3408175) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 88255274414894044227608580) (lf 1008922874427998292) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 11953868501719538221060) (lf 792723702357032996) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13208400242012121219110) (lf 7305604288900155785236) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 7822122132367603810436) (lf 3318163) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 61026049777679) (lf 9150620974244193681436) (lf 61026049777679) (lf 61026049777679)) (node (lf 14966972615) (lf 17181335680) (lf 14966972615) (lf 14966972615)) (node (lf 1859763) (lf 882790194729222170) (lf 1859763) (lf 1859763))) (node (node (lf 981886983818403986) (lf 139651064135806) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 516147) (lf 1008911876090232876) (lf 516147) (lf 516147)) (node (lf 15101239449) (lf 108860778528776) (lf 15101239449) (lf 15101239449)) (node (lf 141304224719069) (lf 11006509092) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1006706695) (lf 3195149) (lf 140753461313646) (lf 1006706695)) (node (lf 53330676293657) (lf 1116978479159509020) (lf 53330676293657) (lf 53330676293657)) (node (lf 4228243487) (lf 1153057303689166860) (lf 4228243487) (lf 4228243487)) (node (lf 9371950412022486253726) (lf 7231790287708884205582) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 79724190736521) (lf 3473723) (lf 79724190736521) (lf 79724190736521)) (node (lf 6912548903) (lf 7379454317788934766616) (lf 6912548903) (lf 6912548903)) (node (lf 98531217821735768159698950) (lf 999895882286219312) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2064588) (lf 7231916391796985692180) (lf 2064588) (lf 2064588))) (node (node (lf 10671546515) (lf 3391851) (lf 10671546515) (lf 10671546515)) (node (lf 16040452239) (lf 9298113863140357341214) (lf 16040452239) (lf 16040452239)) (node (lf 14295916691) (lf 78074452492296) (lf 14295916691) (lf 14295916691)) (node (lf 16980549845) (lf 122056126218266) (lf 16980549845) (lf 16980549845))) (node (node (lf 121506840682651) (lf 954870334661230632) (lf 121506840682651) (lf 121506840682651)) (node (lf 1368215) (lf 9297996778346138517550) (lf 1368215) (lf 1368215)) (node (lf 6241869907) (lf 639588118269378572) (lf 6241869907) (lf 6241869907)) (node (lf 141304358985951) (lf 8191246178216592326704) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 13356032135) (lf 3326229) (lf 13356032135) (lf 13356032135)) (node (lf 123708011454621) (lf 1008898685172187176) (lf 123708011454621) (lf 123708011454621)) (node (lf 70922862469153) (lf 9933086740) (lf 70922862469153) (lf 70922862469153)) (node (lf 17248821471) (lf 90169483231246) (lf 17248821471) (lf 17248821471))) (node (node (lf 1812111379) (lf 3227975) (lf 1812111379) (lf 1812111379)) (node (lf 26940786663433) (lf 8264898035527627112476) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490512009) (lf 1112510067527876678) (lf 13490512009) (lf 13490512009)) (node (lf 139654017630382) (lf 108861583835156) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10330428900450345598984) (lf 3424633) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 97318524493969) (lf 9150422822457658785832) (lf 97318524493969) (lf 97318524493969)) (node (lf 16443482325) (lf 693629114774667272) (lf 16443482325) (lf 16443482325)) (node (lf 13872528070710259515448) (lf 8191237162221244547104) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14832345229) (lf 1135014320964337722) (lf 14832345229) (lf 14832345229)) (node (lf 12416622761) (lf 9371900858127027437632) (lf 12416622761) (lf 12416622761)) (node (lf 53332555817045) (lf 7305604284502109274124) (lf 53332555817045) (lf 53332555817045)) (node (lf 70927023841345) (lf 8191246189211708604484) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 1597575) (lf 141304358772929) (lf 13288210502) (lf 1597575)) (node (lf 105014166282395) (lf 1117010368419266646) (lf 105014166282395) (lf 105014166282395)) (node (lf 16845856923) (lf 135798813253640) (lf 16845856923) (lf 16845856923)) (node (lf 9298167940976408625308) (lf 8191147079233580695564) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 221195) (lf 3326241) (lf 221195) (lf 221195)) (node (lf 55528088969251) (lf 1135009370343440442) (lf 55528088969251) (lf 55528088969251)) (node (lf 141300197630113) (lf 87966299349024) (lf 141300197630113) (lf 141300197630113)) (node (lf 1603345245797105700) (lf 9530114062) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 83418980732527781374738436) (lf 3424599) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12483674274) (lf 9371729701549977747484) (lf 12483674274) (lf 12483674274)) (node (lf 1679501) (lf 14765416540) (lf 1679501) (lf 1679501)) (node (lf 111830139851395718072385586) (lf 738675006653104154) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 17044376608787) (lf 107212585435160) (lf 17044376608787) (lf 17044376608787)) (node (lf 93091568007182266614972436) (lf 9372080988917983051816) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9076798001593970114710) (lf 792708306576998408) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 9445804910420125663264) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 1071978764487606352) (lf 9463472261)) (node (lf 8191210140627843104918) (lf 756690508969213980) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 138551351525556) (lf 16577003528) (lf 138551351525556) (lf 138551351525556)) (node (lf 123710025097375) (lf 999876089399083020) (lf 123710025097375) (lf 123710025097375))) (node (node (lf 81605370723245044522893318) (lf 3309873) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 125906229469349) (lf 1117010364996714582) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377215173) (lf 1112510065246175268) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143297191) (lf 9445426601454356086804) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7822230220957885309060) (lf 3514795) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819243183) (lf 9372080982320913285148) (lf 12819243183) (lf 12819243183)) (node (lf 14966972559) (lf 5682227753418909384712) (lf 14966972559) (lf 14966972559)) (node (lf 8121131093) (lf 9445615755937240875034) (lf 8121131093) (lf 8121131093))) (node (node (lf 18143888236557) (lf 954870333587488792) (lf 18143888236557) (lf 18143888236557)) (node (lf 93696104730989123072213014) (lf 1117009263874179116) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711950537) (lf 999873890375827464) (lf 16711950537) (lf 16711950537)) (node (lf 17249050845) (lf 122056797306916) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 1543626759) (lf 3326221) (lf 1543626759) (lf 1543626759)) (node (lf 88521357631633) (lf 900806796556959774) (lf 88521357631633) (lf 88521357631633)) (node (lf 12953575611) (lf 806232304161914900) (lf 12953575611) (lf 12953575611)) (node (lf 53332690051105) (lf 9445399576558056931342) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 97316511015049) (lf 3375425) (lf 97316511015049) (lf 97316511015049)) (node (lf 11745435815) (lf 711654505984540700) (lf 11745435815) (lf 11745435815)) (node (lf 7896134315035445444742) (lf 16577331248) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8523735147) (lf 8191147083631627206676) (lf 8523735147) (lf 8523735147))) (node (node (lf 14429642887) (lf 3441009) (lf 14429642887) (lf 14429642887)) (node (lf 1450033) (lf 9372080983420424912926) (lf 1450033) (lf 1450033)) (node (lf 8043744303020015894674) (lf 5903624711100845686792) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443416757) (lf 7231862355198526914592) (lf 16443416757) (lf 16443416757))) (node (node (lf 10537361549) (lf 109964249595948) (lf 10537361549) (lf 10537361549)) (node (lf 1515577) (lf 8265006135112823734324) (lf 1515577) (lf 1515577)) (node (lf 6376087579) (lf 5903624713299868942348) (lf 6376087579) (lf 6376087579)) (node (lf 140204578824415) (lf 999895880608383024) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 9740205143286557491204) (lf 3473689) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7084274890716363292816) (lf 98965710602284) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 11806492703664302850080) (lf 720660606197432346) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 15101304993) (lf 7305703364793423233038) (lf 15101304993) (lf 15101304993))) (node (node (lf 10134659219) (lf 3195211) (lf 10134659219) (lf 10134659219)) (node (lf 89462576903014139050622984) (lf 9371702679952213475356) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 647179) (lf 13288529990) (lf 647179) (lf 647179)) (node (lf 8657952849) (lf 999880487445594132) (lf 8657952849) (lf 8657952849))) (node (node (lf 10268893333) (lf 3539321) (lf 10268893333) (lf 10268893333)) (node (lf 105564995961000) (lf 9150449844055423057960) (lf 105564995961000) (lf 105564995961000)) (node (lf 16443416725) (lf 7305631303900850290696) (lf 16443416725) (lf 16443416725)) (node (lf 16712114361) (lf 891800692518862880) (lf 16712114361) (lf 16712114361))) (node (node (lf 52229017165851) (lf 1116999922857476160) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953526425) (lf 9298276011418640646208) (lf 12953526425) (lf 12953526425)) (node (lf 53332555767837) (lf 9445426597056309575692) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658083937) (lf 990899676335702084) (lf 8658083937) (lf 8658083937)))))) (node (node (node (node (node (lf 155655) (lf 8658067553) (lf 8191345268403510935620) (lf 155655)) (node (lf 17044242358287) (lf 1008916280780783688) (lf 17044242358287) (lf 17044242358287)) (node (lf 9150449853405299277976) (lf 9298194957620464107604) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12839492374438441861148) (lf 8191075021639542636556) (lf 12839492374438441861148) (lf 12839492374438441861148))) (node (node (lf 92919001391241) (lf 3244315) (lf 92919001391241) (lf 92919001391241)) (node (lf 8265006124671490523280) (lf 117657408553004) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 141300197744817) (lf 84667764465690) (lf 141300197744817) (lf 141300197744817)) (node (lf 6778806307) (lf 8781442890692871716878) (lf 6778806307) (lf 6778806307))) (node (node (lf 14161240211) (lf 3244369) (lf 14161240211) (lf 14161240211)) (node (lf 97318121824393) (lf 1008892084880769052) (lf 97318121824393) (lf 97318121824393)) (node (lf 1679555) (lf 122057803939920) (lf 1679555) (lf 1679555)) (node (lf 202317522141232) (lf 8781641052375011262484) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 101715631349909) (lf 3416479) (lf 101715631349909) (lf 101715631349909)) (node (lf 434227) (lf 9298059825442386935848) (lf 434227) (lf 434227)) (node (lf 52232641470535) (lf 8781370829800298774536) (lf 52232641470535) (lf 52232641470535)) (node (lf 8389615723) (lf 1071944679627030560) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1089541) (lf 1157564759124410592) (lf 9445723866517553774662) (lf 1089541)) (node (lf 122606352326799) (lf 1144037463741677664) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953542837) (lf 1112496869227397128) (lf 12953542837) (lf 12953542837)) (node (lf 52232909938719) (lf 8117450174931155845132) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 9887652997285959254020) (lf 3375401) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 55528894308389) (lf 1144019868133081152) (lf 55528894308389) (lf 55528894308389)) (node (lf 1614019) (lf 10737836064) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 8781650056275731136526) (lf 16443547813) (lf 16443547813))) (node (node (lf 117108525670547) (lf 3195229) (lf 117108525670547) (lf 117108525670547)) (node (lf 26941055082509) (lf 9298059818845317169180) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465167) (lf 14898937907) (lf 5436465167) (lf 5436465167)) (node (lf 2023651) (lf 7305703371390492999706) (lf 2023651) (lf 2023651))) (node (node (lf 85232590957988797898440714) (lf 107215269789760) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12148056213) (lf 1135006070465789996) (lf 12148056213) (lf 12148056213)) (node (lf 15101255881) (lf 882780299124572168) (lf 15101255881) (lf 15101255881)) (node (lf 1711438235534524508) (lf 107763145932836) (lf 1711438235534524508) (lf 1711438235534524508)))) (node (node (node (lf 11074117765) (lf 3424519) (lf 8781650099156684619868) (lf 11074117765)) (node (lf 18144022470681) (lf 864776900026302492) (lf 18144022470681) (lf 18144022470681)) (node (lf 1564735) (lf 98415686582284) (lf 1564735) (lf 1564735)) (node (lf 140202699579551) (lf 120955675049996) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 113811198713999) (lf 3424567) (lf 113811198713999) (lf 113811198713999)) (node (lf 1026913085091496068) (lf 1135030261064368224) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8412670170696942895236) (lf 891809487940640816) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449960547) (lf 87970862596116) (lf 7449960547) (lf 7449960547))) (node (node (lf 5838675991) (lf 3359079) (lf 5838675991) (lf 5838675991)) (node (lf 105015240155279) (lf 9297915704756752678942) (lf 105015240155279) (lf 105015240155279)) (node (lf 1513262256791076936) (lf 76974940848136) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 7852564565) (lf 999883785980477466) (lf 7852564565) (lf 7852564565))) (node (node (lf 18143888187405) (lf 1116978477548462108) (lf 18143888187405) (lf 18143888187405)) (node (lf 2023609) (lf 1135030259721961516) (lf 2023609) (lf 2023609)) (node (lf 1008923978503880856) (lf 8781641045777941495816) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2089087) (lf 882802289357127728) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10134560903) (lf 3326223) (lf 10134560903) (lf 10134560903)) (node (lf 106113677910161) (lf 1144001176435408926) (lf 106113677910161) (lf 106113677910161)) (node (lf 12819325087) (lf 891794094777851924) (lf 12819325087) (lf 12819325087)) (node (lf 53332555735073) (lf 9445426598155821203470) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 97317584773257) (lf 3178821) (lf 97317584773257) (lf 97317584773257)) (node (lf 11745419399) (lf 9371657643955939688476) (lf 11745419399) (lf 11745419399)) (node (lf 44535120453701) (lf 16577495108) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449731119) (lf 8117450179329202356244) (lf 7449731119) (lf 7449731119))) (node (node (lf 18143619768329) (lf 3424627) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362477615) (lf 1134999473395957800) (lf 4362477615) (lf 4362477615)) (node (lf 12544308438262509879316) (lf 8117233999950018412552) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 974935) (lf 792721500716531744) (lf 974935) (lf 974935))) (node (node (lf 121506840682645) (lf 954870335466537012) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362543145) (lf 9150539925943575281722) (lf 4362543145) (lf 4362543145)) (node (lf 14967070931) (lf 8117234002149041668108) (lf 14967070931) (lf 14967070931)) (node (lf 9445881521099733975230) (lf 8781641067768174051376) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8658034753) (lf 122058944790596) (lf 77978150488493595035746308)) (node (lf 52231030431759) (lf 1135017070347386952) (lf 52231030431759) (lf 52231030431759)) (node (lf 11585104751532957909018) (lf 9372081014206750490710) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 139103322218653) (lf 7231862344203410636812) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 7379382255801213173892) (lf 3408159) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1351843) (lf 139647641436204) (lf 1351843) (lf 1351843)) (node (lf 17248559289) (lf 1112511164086730778) (lf 17248559289) (lf 17248559289)) (node (lf 15369789603) (lf 8781532962685419290638) (lf 15369789603) (lf 15369789603))) (node (node (lf 46730922074131) (lf 3375445) (lf 46730922074131) (lf 46730922074131)) (node (lf 101716705222793) (lf 6862972507520915324956) (lf 101716705222793) (lf 101716705222793)) (node (lf 1794243) (lf 974928) (lf 1794243) (lf 1794243)) (node (lf 958515) (lf 9445732846229017837588) (lf 958515) (lf 958515))) (node (node (lf 12416393365) (lf 3359103) (lf 12416393365) (lf 12416393365)) (node (lf 1482931) (lf 9298113868637915480104) (lf 1482931) (lf 1482931)) (node (lf 14967038163) (lf 738665111048454152) (lf 14967038163) (lf 14967038163)) (node (lf 17114833147) (lf 8781641058972081029152) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 4630585349) (lf 1157564758855778496) (lf 140750776959046) (lf 4630585349)) (node (lf 105014032031887) (lf 1144050657881211000) (lf 105014032031887) (lf 105014032031887)) (node (lf 16980074677) (lf 74774777298952) (lf 16980074677) (lf 16980074677)) (node (lf 105785658228184424664186910) (lf 9445615748240659480588) (lf 105785658228184424664186910) (lf 105785658228184424664186910))) (node (node (lf 112160656195725) (lf 3440941) (lf 112160656195725) (lf 112160656195725)) (node (lf 88255274378863047984037892) (lf 1117002668415320136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 1071944680231256096) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 5903651739295679725588) (lf 1892455) (lf 1892455))) (node (node (lf 117110136348821) (lf 3162463) (lf 117110136348821) (lf 117110136348821)) (node (lf 26941189316623) (lf 9298122869240100470812) (lf 26941189316623) (lf 26941189316623)) (node (lf 7449862223) (lf 15972810803) (lf 7449862223) (lf 7449862223)) (node (lf 2056403) (lf 96767358402586) (lf 2056403) (lf 2056403))) (node (node (lf 837756402579759250) (lf 117660831580246) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 466995) (lf 1135009369000722476) (lf 466995) (lf 466995)) (node (lf 16711868569) (lf 9445615746041636225032) (lf 16711868569) (lf 16711868569)) (node (lf 2072827) (lf 108862657576996) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13221798021) (lf 3260681) (lf 130856782774366) (lf 13221798021)) (node (lf 53328528793625) (lf 1008892088102420508) (lf 53328528793625) (lf 53328528793625)) (node (lf 4228341807) (lf 12013633548) (lf 4228341807) (lf 4228341807)) (node (lf 9371954918371161194654) (lf 130851279847436) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 927837190414786694) (lf 3359035) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1368103) (lf 1144050654458658936) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848834) (lf 135801497845808) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16913301708) (lf 738671708118220820) (lf 16913301708) (lf 16913301708))) (node (node (lf 10671562903) (lf 3506535) (lf 10671562903) (lf 10671562903)) (node (lf 16040452263) (lf 1134993975837818910) (lf 16040452263) (lf 16040452263)) (node (lf 102157552558725185994768402) (lf 7231763262812585050120) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712114405) (lf 120956614574106) (lf 16712114405) (lf 16712114405))) (node (node (lf 88521223397525) (lf 878300894658461736) (lf 88521223397525) (lf 88521223397525)) (node (lf 1564839) (lf 1135043453861691436) (lf 1564839) (lf 1564839)) (node (lf 1117015867118911640) (lf 130851011411976) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 115457138711704186634747966) (lf 8781532981377116962864) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 11208351879) (lf 3195157) (lf 11208351879) (lf 11208351879)) (node (lf 123705863938201) (lf 864783497096069160) (lf 123705863938201) (lf 123705863938201)) (node (lf 17114325151) (lf 135799618797588) (lf 17114325151) (lf 17114325151)) (node (lf 15101321437) (lf 8781370833098833657870) (lf 15101321437) (lf 15101321437))) (node (node (lf 792721505079378056) (lf 3342661) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1384489) (lf 7084306414808068325404) (lf 1384489) (lf 1384489)) (node (lf 1477220814650114056) (lf 108863664291910) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 140203773452463) (lf 891794095449096212) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10330320810210796666888) (lf 3252619) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 4362477609) (lf 9297942731852075089960) (lf 4362477609) (lf 4362477609)) (node (lf 14295916693) (lf 9445399573259522048008) (lf 14295916693) (lf 14295916693)) (node (lf 2023639) (lf 8781442900588476366880) (lf 2023639) (lf 2023639))) (node (node (lf 10537312397) (lf 1135014320561684532) (lf 10537312397) (lf 10537312397)) (node (lf 8120639529) (lf 9372080998813587701818) (lf 8120639529) (lf 8120639529)) (node (lf 16846119067) (lf 5903651734897633214476) (lf 16846119067) (lf 16846119067)) (node (lf 70927023841401) (lf 140749300564016) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 1597573) (lf 141304359002337) (lf 140750642741316) (lf 1597573)) (node (lf 86441664369572064459407374) (lf 1117009268907638868) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16845889723) (lf 9298276032309361573990) (lf 16845889723) (lf 16845889723)) (node (lf 9298167940976811344028) (lf 7305703363693911605260) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 7379454317793767399556) (lf 3178785) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1351717) (lf 963872584503050298) (lf 1351717) (lf 1351717)) (node (lf 106115288670369) (lf 792721498770374688) (lf 106115288670369) (lf 106115288670369)) (node (lf 55531981545509) (lf 108861181181966) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 46731190509573) (lf 3490133) (lf 46731190509573) (lf 46731190509573)) (node (lf 828755251310133384) (lf 8486285986010308657180) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13758931085) (lf 140746078945331) (lf 13758931085) (lf 13758931085)) (node (lf 811091) (lf 8117288053041151606810) (lf 811091) (lf 811091))) (node (node (lf 12416393353) (lf 3473791) (lf 12416393353) (lf 12416393353)) (node (lf 1482805) (lf 9298194933431208296488) (lf 1482805) (lf 1482805)) (node (lf 14430036119) (lf 8781388844198808289288) (lf 14430036119) (lf 14430036119)) (node (lf 17114816699) (lf 9445732852826087604256) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 2483200005) (lf 3227907) (lf 1071977664975962192) (lf 2483200005)) (node (lf 122608365592719) (lf 83572547747864) (lf 122608365592719) (lf 122608365592719)) (node (lf 16980123805) (lf 9127223304) (lf 16980123805) (lf 16980123805)) (node (lf 123710025195679) (lf 8781541968785162420236) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 9961593097067773902854) (lf 3440943) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 99517145063587) (lf 1117009265485086804) (lf 99517145063587) (lf 99517145063587)) (node (lf 11953940559313576148996) (lf 90165322604580) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13208400242012120989734) (lf 693635711844433940) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 7822230220957885309074) (lf 3342687) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 61027123585039) (lf 9298194926834138529820) (lf 61027123585039) (lf 61027123585039)) (node (lf 16040714439) (lf 17181892736) (lf 16040714439) (lf 16040714439)) (node (lf 9224480056518695862450) (lf 8191237158922709663770) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 981886983952621714) (lf 878300893584719896) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 417831) (lf 1135017065582231596) (lf 417831) (lf 417831)) (node (lf 16711852233) (lf 8781541966586139164680) (lf 16711852233) (lf 16711852233)) (node (lf 17249050869) (lf 1071946878650286116) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 1543577607) (lf 3244301) (lf 1543577607) (lf 1543577607)) (node (lf 10625756950164884652056) (lf 1134992877669023772) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8523341871) (lf 9529876494) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 666610815545278478) (lf 1843297) (lf 1843297))) (node (node (lf 88520417992845) (lf 3522875) (lf 88520417992845) (lf 88520417992845)) (node (lf 6912532515) (lf 1134990677302935576) (lf 6912532515) (lf 6912532515)) (node (lf 127008023060679) (lf 11811577904) (lf 127008023060679) (lf 127008023060679)) (node (lf 16913301708) (lf 7305703368091958116372) (lf 16913301708) (lf 16913301708))) (node (node (lf 14429642899) (lf 3441003) (lf 14429642899) (lf 14429642899)) (node (lf 131403384938639) (lf 9298167906335885885470) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698602707) (lf 8781289765007005958152) (lf 14698602707) (lf 14698602707)) (node (lf 16980549813) (lf 9445732849527552720922) (lf 16980549813) (lf 16980549813))) (node (node (lf 86322065875085) (lf 1026927928699289640) (lf 86322065875085) (lf 86322065875085)) (node (lf 2023591) (lf 9150539919346505515054) (lf 2023591) (lf 2023591)) (node (lf 8255152219) (lf 78074720927756) (lf 8255152219) (lf 8255152219)) (node (lf 141304358887647) (lf 108863462883376) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1122313) (lf 3375385) (lf 1122313) (lf 1122313)) (node (lf 106113677861009) (lf 1116985076229275688) (lf 106113677861009) (lf 106113677861009)) (node (lf 11806492703664705568816) (lf 16577101844) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15101321377) (lf 8781388847497343172622) (lf 15101321377) (lf 15101321377))) (node (node (lf 1812127763) (lf 3342663) (lf 1812127763) (lf 1812127763)) (node (lf 31339370061861) (lf 8486258964412544385052) (lf 31339370061861) (lf 31339370061861)) (node (lf 13490495625) (lf 999907975236206643) (lf 13490495625) (lf 13490495625)) (node (lf 131407076245678) (lf 8781541973183208931348) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10330428900450345582600) (lf 3449251) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 106114751783057) (lf 9297996775047603634216) (lf 106114751783057) (lf 106114751783057)) (node (lf 14832803989) (lf 8117261021547782684680) (lf 14832803989) (lf 14832803989)) (node (lf 1693419988264583224) (lf 107762877497376) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 8117288054694580748428) (lf 900827140743299136) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12416622745) (lf 9150593972437638709312) (lf 12416622745) (lf 12416622745)) (node (lf 53332555816989) (lf 693631313797922828) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658083961) (lf 108864805060676) (lf 8658083961) (lf 8658083961))))) (node (node (node (node (lf 1335443) (lf 141304224751841) (lf 1071965570347958342) (lf 1335443)) (node (lf 122606352326811) (lf 1135024766928781398) (lf 122606352326811) (lf 122606352326811)) (node (lf 12819325083) (lf 666607515064238088) (lf 12819325083) (lf 12819325083)) (node (lf 1826911) (lf 96766418878476) (lf 1826911) (lf 1826911))) (node (node (lf 1155085) (lf 3391779) (lf 1155085) (lf 1155085)) (node (lf 55528357404707) (lf 900825488254632000) (lf 55528357404707) (lf 55528357404707)) (node (lf 9445602264933327044768) (lf 135800424103968) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15369789637) (lf 1071934784022380558) (lf 15369789637) (lf 15369789637))) (node (node (lf 83418980840616371656237074) (lf 3473751) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1425570) (lf 7822257242551085383708) (lf 1425570) (lf 1425570)) (node (lf 1695823) (lf 14764925020) (lf 1695823) (lf 1695823)) (node (lf 2056437) (lf 8117306067439661121562) (lf 2056437) (lf 2056437))) (node (node (lf 32437673631771) (lf 107212853870620) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416622757) (lf 954858784151683116) (lf 12416622757) (lf 12416622757)) (node (lf 15101255893) (lf 8117360100739585015816) (lf 15101255893) (lf 15101255893)) (node (lf 1711438235534573684) (lf 7231916400593078714404) (lf 1711438235534573684) (lf 1711438235534573684)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 1153043558988234832) (lf 10000343173)) (node (lf 8191210140627843104910) (lf 85771571003420) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1135012671697354908) (lf 1112470481216372748) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 140202833862815) (lf 9395896332) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 87420906365063) (lf 3391797) (lf 87420906365063) (lf 87420906365063)) (node (lf 125905424130181) (lf 1135024763506229334) (lf 125905424130181) (lf 125905424130181)) (node (lf 125908377247941) (lf 11006271524) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720846534) (lf 6493974571253223391252) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1237015) (lf 3375461) (lf 1237015) (lf 1237015)) (node (lf 11879702671) (lf 756691601769955358) (lf 11879702671) (lf 11879702671)) (node (lf 16040714383) (lf 5903588682303826657288) (lf 16040714383) (lf 16040714383)) (node (lf 8121131061) (lf 891797393983979546) (lf 8121131061) (lf 8121131061))) (node (node (lf 51129505521691) (lf 1116999920173121560) (lf 51129505521691) (lf 51129505521691)) (node (lf 1515699) (lf 1135023662652096556) (lf 1515699) (lf 1515699)) (node (lf 15101141145) (lf 9127460872) (lf 15101141145) (lf 15101141145)) (node (lf 16980549853) (lf 8781650068370359042084) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 2617368583) (lf 3162383) (lf 2617368583) (lf 2617368583)) (node (lf 106113677910173) (lf 963857191340261406) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575599) (lf 1112477078823108628) (lf 12953575599) (lf 12953575599)) (node (lf 70925010329681) (lf 6493947546356924235790) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 97317584773263) (lf 3408193) (lf 97317584773263) (lf 97317584773263)) (node (lf 11342766215) (lf 6420178592157042720796) (lf 11342766215) (lf 11342766215)) (node (lf 8486430125394151096454) (lf 1071953476324278320) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960495) (lf 96766955749396) (lf 7449960495) (lf 7449960495))) (node (node (lf 7895918115861830975622) (lf 3457393) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 26941189365801) (lf 837761893560320040) (lf 26941189365801) (lf 26941189365801)) (node (lf 1744981) (lf 6051198663690790535176) (lf 1744981) (lf 1744981)) (node (lf 9298276040562678857908) (lf 738678305187987488) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 121506572230797) (lf 125357412614188) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362543157) (lf 9298023803242437673012) (lf 4362543157) (lf 4362543157)) (node (lf 14967087323) (lf 6493920523659648335884) (lf 14967087323) (lf 14967087323)) (node (lf 140204578824383) (lf 11811815472) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 9740205152082650513412) (lf 3490073) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8264866511433774596240) (lf 102264245534764) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12953575601) (lf 792718200235491354) (lf 12953575601) (lf 12953575601)) (node (lf 141302345474209) (lf 792711605111881742) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 10403094675) (lf 3244363) (lf 10403094675) (lf 10403094675)) (node (lf 10920724719606218145828) (lf 783712100156801052) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 745539) (lf 16577511494) (lf 745539) (lf 745539)) (node (lf 8657952817) (lf 9932767252) (lf 8657952817) (lf 8657952817))) (node (node (lf 88520954929289) (lf 3187075) (lf 88520954929289) (lf 88520954929289)) (node (lf 97318457376912) (lf 9371810772940340330536) (lf 97318457376912) (lf 97318457376912)) (node (lf 121510330671253) (lf 720650712538939400) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249018041) (lf 108862389141536) (lf 17249018041) (lf 17249018041))) (node (node (lf 18144022421519) (lf 1135014321366990912) (lf 18144022421519) (lf 18144022421519)) (node (lf 16711688377) (lf 9372062987713613070400) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057693) (lf 6051252709085342334988) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658083905) (lf 999906875724660804) (lf 8658083905) (lf 8658083905)))))))
set_option maxRecDepth 524288 in
private def p41221 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fc09d51ef80360b1a8f6c01b058547561aa91d4912724f4449484f92b6213a8f5c01d0a214656493890490df08c48ca4083930221ba040c083000202028f4c46f0fcd479e42c91a504b54796090887192de21c28f1c88312fe239a48ec977123947862568510a3bf0a5401251dd910625fc44b51db80ca035406751d986aa1be28d0c7d7234145062ef9140913b236c44e51d7844e45da8eac3250036034a4b1c4a7008613dc262491192c624428e9c21f232547462f48510a39f079c30a51cd82c204d28e5c409064547262f581b2a38f0a5419251778cf245da8e2c7d70df1470e02380b0a38314448dfc4ad0e6d44b60e8912d015546f632d8606a3770e5c15a51b9874604e28dbc489050946d60c583daa25b14240d844fd89fa13ec89651b3830a023a8d8c013036946be02391ad851e0b0a8d5c55f0271217646d885ca35315cc30a51a784b246964ad889a924f260449351a38aee18528d0c6750ca1467e03280f0a33b0d5485c519b80ca0354066519981fe42c28cbc06501b603328cac0ff232717ac0d851918052028a8c7c5090a0a46363b7876b0c95462e11b846d01a5462614780248e6b0f2c39a86c0a1bf1dac3bf90dea30f0284429885512fe2604441884b0346001c03f518583da0a1a8c1c0df23030d2c067517f805201fa8bec419036545ee0de915101ea449a444c95b111145e62c9864aa2ef1f5c32851758086024a8b9c7ab0f6e1cda8b8c06b09e6137a8b7c77f0b9945b60c4916b8af604d2244c48909360f6a8b4c50722cf0e541c98024a2cb1254418516388421e6a8b0c191011d457e1778092a2bb0d5406749358efe172245ec9351179456e485892d0a8e13ec3025123806a448a8acc01322af14740585155809a144c2bf84c2a2a714642885151813200c40e380a0a29f088411283daa0af0b5482b46538a2e02c2327c6530a1a193a86cc76b08d243623f3c76b0fcd131e02184f7098d45362018318a2971e143b187f10dca1f3a8a4c5770c35451e03e885f90be25fc42451459c0207147b45143878a0f0412151418ce61862480c9010a0544fe4748904a27b00d489dc0a32273151c89bc85d11b6242a89ac85700fe21364b7884ca267072c795440f8712067c20751318712103a4c7c991131d1e063b484030f0144be2ee820b034544b607a81a2a2574484051512990c223a64c088e8a24f068c892d06d10a5448e05084b52243217446d88eea23f23d44b78862a23b24bc4bf8902a2371d9482b48e391c623944c64eb3831a023a1cdc1150735233e4c888ce917f0714759483d907a22fc1cd5119829615242c5511787a20e6a88ac7690f01444e0c9808ea1ab1da486a51118b261932887c193050144362b58736a1e31d841f290f0a217062409951098ed2100c86a50ff88da1bda48cc7610e7a419c3bb90ff123141ee17f83bd20f6229a883c7570759427610983bd213a22421cdc387073544163b5878f0fc5440e4c38910a20343e40b950dd8eda437287fc99112e143de1f7876121ed43f687a83009157258445550fb91c225d64bb8974a1f320fc4bd50f786021ddc87ac8ab12c225e2879c3ef0ec20e1c39f82a121e31ddc1cc83d1a1b625ca11fc577027508ee11d83d1047d37be0e18deea1df095c42a89811131210642088e2a1db118c24f50eb9e9e391c0de8f8c90f725dc43d50e9821605c248fc91f129b25844a650e78ed21d3c86e83c30f0143963b4875107f21e024b1c98710f1211642289630e39438e85f8876a1c3436c43c50df87860f043f2872d0d81437634686c2a1b7261c45f50d98f2e1f9a461c84511860ef24a3c991128d435e0b883bd20f621da86ac74d0f01257e4b0895e9d5f072c75750d38f1e1cda868c75b0759433e3b5846d0fce1fa4398834507b543360c98092a19707140de8ec490ff1d9c37184cd0d6d20fe41f887ea1930e443b587970e6d0eb61c783aca18f063404950c5889e430e3c4840ca183251c4c888a6a17f264448c50bd8f1e1f9285dc67d0312079c14350b9851e0c7a85bd0b3023942d614682eca16723b4439c95b10e542c62f281b091bb0ef483d88dc96ff1db417286910d812df65bf8b7b0ff22df2857c21f215b03fc0d850ab809202aa854c4010631429e0f190a5808a02aa24cc499090e0f6a851c59309b9428628e909f808e02b2475c96f11d516363b3858ca0bb012482e509d92ee231a26fc4a909bd426e0248517015922e64b088b886370b843624315862a0f0c18d509985d21a343605097819a033c048808f02b611ac2009062a12b0d0437b48398146215c41c88eb096d424e42c909192b624aa847c2950e6d42360c28132914b24d4452508b8bce1cda20ac415043a06ba844c3330171421e2f58510a0d300cc83480a38132028a842c03b05f213a4841c05b00fd02e604d80b8a1030cfc067507f87fa127a4b2c5890e3a246c4c3896491e325fc478507d91422604425507b9322230a83cc30b012141de0b48256a0eb018405c506588de1e3c832507390a641c64bf885ea0df05fc1ed506d92fe220a835c88513022182834c2af10ae228e4b788a2881b0e2420650678a921622832c76b0c7e205c3f350638eda0b841ed50618a7e034a82fc2b9057e009282ec5170989416e17086c0a0b31a1434e50578d0a1ad23b9c7610ee52b661ef83e915b1) (ReplayFast.packedGroup 6 0x15ec94452af91e6215405052ad91e2212294ad295254d4aae279806b011d4aa63eb864aa54f03d40e181a2a54b0f6c951c15502b20092950d071016d4a7e4448865016d4a7607a81a287070bbc1c1529b90c202da94cc67d0c314a5e3ac8582a52b478c92d52938032023a948c47105014a3e47385d9113d421e29d9086a51b1394945c57b09854a2627b84c2a50f0c4c046528580d60092941c59309b54a0607a85d90136221c19680b910c2221400792510512472a443c31f06420a242048837110e069a93fc861017149f692084b6a4f713a425a52798326025293bc9250c0949d6072909aa157145c855527380aa4222938c3410df149be24e80e7050949b60e790aca4d719dc32652698df6193c357858509a9499e2e98900851b0a3401252658bb20692931c49d0705266e46b899aa4c3073401880a6a4bf0134264525d839e449a355c015063d1a8e35186ab0e6d496e2b284baa4b31f5c416525782fe432a921c04b248549562af8604a4a741b42ec81a7001a227a928c5d9249f03d40d3524d80820c2c04651f781ce47da913c485244d487601480a0a40f144c026857f099147f62ee896ca3b3015405b51d782f2061c1ed51d58a6e13728c4c0df069614fc068517b80aa02e28bbc53900e24572897c53900e2034a893c0ff0269448e1999074a233082c4ab9111800e02da878c01f0265432e183830f07b5428e29c80710199425e2ee81a6a0cf01544299057a0e202e24c2c5351309264603584a92311261e29f91d4930b177c8884981805248724bfc065212d25de04c912292df02748bd4839806a20e24b6c031224d25ae39f90f092d314fc8fe49678a7645da4b0c53f23ad25663b3911892af027489749558eca415a4a9c1c12195251629a90a28d6f1d9435b46b58eca1ad225ac4a1096912e625084b88977128425d44b3894212ca25bc4a1096d102e1c4840a8b131d9c2c449438ece419a3bcc7610ef11dd63b087748eef1d843bb458b8ece162a3e8c7630fa11f3e3b187ce89ab128c26a4411871210420d0c09d0341069e04e81a6834b02740d244cf8946133a269c4a309a5068e04e81a28177026c05d4399870e0e621cec387073902d604d80b4817b026c05e40b7813602da268c4a309a1028604c80a0814b026405240a78132029a49ec53f23b1239629e920681f7239407d48d791ca235a44ac8e511292206472888091f725dc47d486992ee21a241ac9771069244e4bb894291b725dc489483b91b620ea445c8db111521d646d887490cf236c43348c593022312007c981001d22864c088a0924324f44904917927a245a4a0c961128922c64b088b0918f261c463428b930e0a2a421c987108524be4c38984921b261c4a048d1930e2342456c9871159232e4c888ca80c7264403148b3932222ca446c991111920de4b7883691eb25bc47a489f92fe227a419c97f106523fe4bf892e8e3b25b438e48fd92d61c7247dc9670e3923664b4871c8d97256436548cb92a61b2a464c9570d95231e4aa86ca8a9f24342a7450391fe140a462c8fd0a05227e47d850288b7236422d43bd91960ef2435c8c9077921a646383bc908f23141de428b913e0a2a07dc86b01f5210e43480fa80c7210c0314835908e018a007c835001d20ee41d800e906f20dc00748339066003a83ac52d013641d2908c0430989131e25384c6a297115c8a550bd8ed642f284cc76d21310c6e3b6831a89c712a427144db8952136a3f1c76b0fc52b661f58ad88fd71dac3f547e58ed61f922aec4ab0ab9130e25384c28fd31dac3f44109872a0422361c76d0d851afe3b686bea0b71db482d46c18eda1b02362c76d0d89138625484e089bb12a426e4693895a1a4a260c4a70981132625384c8898b129c262459d8ede167239ac53f24211cae3958734a2ab129c8aa505d894e4172925c55f0c29492606f895b80e214e4840493392b624ca893c099038203d489380a685db1af4176524780d6061401f924589ea023a921c3db030e0e8c099524191d2212a91fc5e5235319f48d4523d8a6e1442466c5e3119948ee25484f122a946260209188a4730c3c183821d04320f6a8d4c513235148de29a9110a46b0d0c85a523381be086c85882830032040c2428497019648c61a183daa45f144c14dc4a70ae6132208dc29b023548b629f834b0ded460629f9180a457010c28984a70ae613dc261522981ca146c057521b830a486a913c497243d489604d884b10c201f405b816103f209fa90fc067243d488e07292218a3607ac057521981c2486290fc06907b5486e90d8134a43b45fc03e83ed20f522de1de88c712ee22dc19c521b80320232860d0c105fd486628d81eb242f00f4055485191b6214290ac58502c2171a04bc1d52161025604a8011012d484e1a0831e859b016c8bf42c5859a0054162521180de0d5c067422b84560f6a466c5e10e6d226e1de88e5119922164c08884909f213c44d520f803e04e2906c3db00de0d3406952078bd608c4903520b909621564c08854a413129c02784c4925724ac4ad88eca40f06c4902c0190199480e3ca87e6a30f00a48c3520197322e4c3fc8b9ca3ff0d441ed51fd8fb20d6437c51fb86aa41828fcc355063d220e441811d12fe21b28fbc193050947d61478322929725dc4a551ed802247b28f9c5510e6d468e33791a2a3e3)) (q (ReplayFast.packedGroup 6 0x149ca2e8546a8bf219c485545d920641c48ec529b81ea4a6aa2dc1fb016d51663338546a8af21444854847801e210c42354558fae193aa29c55d27d9514602d931380524c4aa27c7b90c25513647a8906a6770d2c29f873526761b4aa25d137014146568ca860aa89314f432654478bb223129b0d3610e6d51163388618a88714c410180baa88317ac120543f805e14b427491d9225344a425b543d81fa0f6aa1dc18f026950e634a92eaa0fb41f415754378a3a02b2a17c0d9285d50d6177837ea867214403f5431846a0332a17c33f019e50b600d831ea8571a3439b54298bd2179c9f6542780c214b405b54258b2e1372a10c02f096a508403e541d8bae175401784e909a201f40a3941ca847197496182572843157c8e6541f919e1032a0ec4b5096e134426985630d0a25928d1c5df03e2468aa0dc7d70de54f7e2bd93dea337466c23591daa83318b42c284dca82f0ccc05d541580d612a427a8944a82700f49ee50898a664222a08c56525e6503e49592c2a81b0f943ba540b8b261b0427154098c5a23fc492540791da23bc4398851280b0474003807ca80703d49e054018f2e11a43f253ff89ca25129fec05500724dfc92092f2a7f7119c0da52f380724bca9fcc8ff0c592b0e5558abb099a2b0a9fbc92f0f3d4fd6212879a91bb237423b53f3909e095a9f8c6c109b54ea6101865d27514fbe2f785ed27db1a7c3528736a7d74b0c9f4d39b10ce24b24bfc0d512fd4f9e02a84fca7cb00ac02a937f10962124442907109f94f8e0fd91d8a7c315cc9efc4f109854f7607180aca5370274251806103f6003c94d53db8cde184a9ecc1f921594f3683693c0a103019484041978086129c28a921109861a7c9e692c68307065c0c183daa7af21548a851c18f5a470293bc5d9278219748369276a7ab177c8a953d38a5e227a918c0cd2462033a9e8c87512590d5e1ab835907b54f3e2ef866f0c2947fe1a691fe846f08d411b83daa46311ac91852c38cba4b0a9e6c5ef0a21420606e9080a797076c07f81b4a793212c42a921ca78f215c90e53c593061e7a9e1c2bb00494f060fe85dd0345046e08d8832a627071c989937ea373063c8dc53bf8b2e0f6a9c4c06d00de0f6a117c515271108ae117822a91fb245c47e49158a921a142b3869d128224529dec5490b12159c881891aa777145495853b9809a4ede28a928aa76b226c49185891286175430253b38bb207ec0d191dda3ba095a9d8c5d903f64a7c0d153af831e4eb60be83daa47b12a491e53ab8406095a9d4d39b04ae4e9e8d28864a74b063489350c7807e431a9d1c1db224d4e86020808f01260c2c076539f80ea0f6a9cdc531273513f60fd84fd016d4e7607a811ca737080c05b539981fe4e5e01f857727254e5601f9393831a04d29c8c58f0ab94e3e030852d03f606f49c6c0b720e602829c5c28f058d160628c87bf0b02186a9c4c6a90da54e1e00f831ea70b1aa4903538380aa01f29c0d34f01414dfe0b4807ca6fb0c7c19182dd26f711941ad46538092194a9bcc03d01c202aa9bbc51d23854dd606b8a70a6e7147407280aea6e3448492d536f864e028a9b6c2950d254dae105896ca6d34d3483a536786760c7a9b2c531041602ea9b1c0ff02660adc012536182661d7409a535f918621dc0ba535d844e14f48cb535b81b614fc39a914f232d4d6606d806522bb14fc8ae53578aee04da9aac67f0c314d4e29f9182a6a3028c9a7d121096d4d36430885501454d2e28c86d2a6931e742e88608a68f03d40e08956a68b484c9a1c2950d594d063dc86d4a67f134c19686af0ded46ee2af84b1237604da09ec13d05554cf625385150a214cee86e86f6a2d701348b552098a2a4822984c53126114ce62c881010ab94cde00f82c6a4131aa4904530f864e0be498782cca66b41c4999d08f20e94cc6269911f20e904f61cb8137827a004c09b532f864e0be4996d191241645fa995c32d063d4ca60ca8286a64f1eb439b53258436034a991c5150d3e1a94990c8cd0a214c7e1939190a63b17b439b531b8d0a0b5435a874726332524486869ca62f086c936531583824a72989d20b01414c461939085261f482c8c8530d839a15944bb530b91d2213495cd2b9232145b6026916ca613082c05b522f809e1aa491753078a3a00f4982c0e101594c0e29f919aa5df131426192ef0a214c062f48736a5ff100c18952fd8aca047297dd07320e94aae02192aaa5f314643dc86cea5ef145427986a924214bd6073804303264aaa979c56509694bc6430885501494bbe2f4869f258d4bb63408830a5d71e7436752e9809e1aa426452e7906220bc972c78f0fd54b8e067825d01a54b8623487970fd54b7e96984b6a5bb1a3436048d98d3a250446c494d8a0a1b4a435c94d10d54b6e18a8a68a5b3033403683daa5af15ec26452d5852a0c8a939c53324e54b4e34a86d2a5a3128402d84e9107623bc25a52cfa48212d2966c19301194b2e07981a6a5930cfc85c52c78ada15e439b52c58bb2069a961c5d30c0941be0c8906ea58323bc95fc85d01414af642980a0a577165c0af52b9806a13a416692b7854a12da95ac04309e601ac95584c50986024434f905b0b4a1382847c32d217106ae0d585ed0bde423c19152b38a2a1a9436b8755099105fe24e867907020e1419e90cb02fe088c93752b18086) (q (ReplayFast.packedGroup 6 0xa024b0c1c50bb2068a104c97f1ec6258428c8fb923063ef4a8a8208a307460c76985191f7215942e98659298a508e0e6907b27ff424c302496192c225fe4bf8667299d25fe8c18ed3284614647dc897f1f5e4736a7084e7215f241447492f292ff508c8c18ed30a323ee44bf8fbd239a42bc79093ff00e201ac73a8d9509da4ff29ffd1831da6141c9ff81dd1c254ffe25093ff2619508ea6785050a4e39d42908faf00e2148c7de90af1e4208c406684fb23063b4c01c856529a21814494892d11d6217497994b709da3652857d1831da6141c0dd90af09f6149c29185211cea3ef47d780710a323ee42b28605125223ac9ff92f2a15f508c7de90af2306066c12285190a3a07daa11d1831da625fc2ee81fd1f7225bc28d8e12a307460ca6753f98cc217740fe93f910a5460e8c184e71f5e13b46ca94151f7a148c0c6803f09ca01ac047942310aa53647b180e11c26545c0e294daa847460c2738faf09da3654a0a8fbd0cb2174c272806b0a0a13742c28523126218b4a118f63239a07f40ec8f20a84707e42848505232e49b473a820b1e41460ea8385270a4639d47de94230a3221bc7dc8f21298e22648c181bf12c325847b154c7aa0e508c28c8fb90a463ef42938e7510de531c7905423aa0e06e4a118899299e460e2908faf0a4a3f042918fbd0a12460c7e186752a1d460e4b08f630a1254642908faf0a4e39d403885251f8213ec3818fa10a3a0d2c709906127ce07e442c82592122202430349618a423ebc2938e7500e214947e085231f7a1424282896123063f0c3818fa0aa3314947e085231f7a149c73a86670cca3d8c4b08fc2a84706e442a93e72845541ea679507120a2154a8b851d1c265304a6dd4db1e41545e42a93e7298953668e69503284707bc70951cda15e3ef44bf8ed329b23c84a1191cd2a0d508e8578fbd12fe3b4ca6c8f2103fa174c33394d10a0a139427684e71b2a3ebc01f806b09ba16143168931126e249c442889d278203cca11497f8ba6199ca68850519821594a08860509ca13b42738925125a36547d788ff10ba01aca8184dd09be384c2c2803d0c5a25fc1018e74a9a314240dc81c9037e5342857d0af2a2b13b42739514a9cb174c29188c4a39b241447492f31da6242c44e8885124e215432e81bf298207f496193c11c26095c2af80f329ca4732857c5191f72541c48288e925e63b4c42a90af2989259e03094151f5d0826a83890320e208244b381f9044e39d405b806100aa54567d79513a82a3652857c5191f7214249f394c103963c848578f62aa23124407390baaa1f164c9545509893a064ca84550d8b461372a85c06109a5542607382868c3b538c8c846178c2e142430e55078412151a9f2c1bb27c954160e28f20aa0700d4a3b5501811e024416e8182a9ff424430553dd807a4f72a7ec7c90c6153ee0fa80aea9f3004c05554f7867e53d62488380a9e7018426854f18bd6087c32652a78bb24a9aa77c92b0c1153b63408495050d53ae445892ca9d312d4a73c92b0c09539602280491da64bcc7d354e3805201548bd80b722fe01f422a814306be0b4c4c054e189ce5162a6fc18b29bb0e8409954db8372536628494bca9af1424a6ac419036a534e00f8322a9a33b4ca5e8f2092cf259ca67c5191f71259e4b394cd8a2a3e9a83dc031039a02824b3c50920f63c849368ed325e623ac4838966a0f7531c48289678a8e3ed2104c6651f86199c7b186591f7a195c250850920f63c8404e85d904123654a0a935d03263ebc73a806112ce07e405b886110c6231447a84d109a6161436d92a91f81259e4b3926f1f82532e3808fa08413142428294c7041223cc73a82270c9a16142c98faf2993016c268507b8cce3d8c32c8fbd0942142410f926d1da64c34a62420980aa00bc6618cbf298e212c430807d00fe02e405b83ed05a60d94103820920f5531e42a94c1298b147470954c3a27e12d2a60c1c527cf00d4050486d82d206ec07a811d10da41c483693e6a97f023c048814f219552f607f94bb883206d29eec51d27b952e627a80930b5e1372a5bce7501aa028470954b58e761dcaa59c2e90d8152c6012916705c60f6a0bac143049e05d2a57c7910a214ede02684f1276d52b6008801b059508961ac822501a152ae2738546a9531e2c89854a78e8618043d054a580e214e406754a38f0a1f3aa50c06b09ba16ac04750f98e7a05c487c877488f31fd42268478a93f04540b850fba1f611e2a4ec78f0fcd46f600884de915b174c8de48a985fe0ca445688a8a937177ca4cc53b0a21525e46687ad0c2552563d693eca9270004050548b8a8e0bcc0a3948aa897072ca259458a92311bc3f5548f8cf6513aa46c79d0da9522e32c866529131c144ae94879296247435a87170b11507602d85d328395216153839905fe22ac46053fba7f642b2a3fc2ff28fe1a72989c05b262600bc250884b11e6241403e84d10a8e059c3308251014225dc42b93bd11d61d1c25b548381be089c142523383aa48caa40c5df289151fe48688a8a8fb43ec23b41f1808a07c4058537f80564dfaa3dd479226e5162a3cc02928ef072c0505475a8ae151aa39c19503020f6a954c53b255151c69508848a8df073c857546d906e215aa35c53d044e0332a34c2270505519e10f8282a8cb12741c25463a542240aa30c66703f6) (ReplayFast.packedGroup 6 0x595e3308546acab01242b9958eabd3080c298865d0ba657a2b29c5930b8d59462939458ac9f14c405b5433a86623ba9e9c5d327a5593603280dd2301592e19380a6ac9314d429d86beac6b114c3c5840d13361f3a1e8d63507a25032b23c0ff035d0a3625480750519591628a86ac897f12fc28c8582ac871fa486c846308815906378851091c70d0485c44798f0a238c23c47a18f121e82b1fc62302ed58f616c86e322351cee39d963b87de1dd2b1cc3ef0ef158de39c877491c7238c3cf56358e7e0e62b19c98f29451f463c287d0ac63202423e562f8a4e4a86950921cac5b24bc4b9562b8f5a571ab14c7bd0c31589e3c587d0a79300a402a93c900fd58961fa875b057a0eb29e3c837278d588e34a9380828b0514b11533f8a5a4cfab11c1432c0213ec05b56218f761b52b0fc84d00f558763e286d4a25b26c401240ab8436074489680ab00321414066550188d65402759c03f1d65586e174835aac331f6c1148650ac2f1d3c3c055e9abd218b2b0ac867126d584ea798902ac2301041cf830d0585549e0359526ac1f07d48e1560d83be02c2b05c03326dd52ee2f294baac13416c26f560789c6168426f56058f861cda8bec5e503c245f2b01c419035d580607b8143034552f60ec94bcabff165c35e83daaabf14c4aaf55fd83ea146c02280b0a59710249655077839241daafdc2dd063157e63a4883ca50714d494155898b265622afbc0e724f157d62c284e2a96f12a4a5b405d80ba07fc05b5471a8e201f28f8c04b0aee0e9c8f851ef802247baaf9c01b16fe137aaf8c52b2b4d57be020938aabdb01ac26f55eb8d1a1afaaf4c93710ce02daaf3c31d003e06d2af2c1610101578e0b08657050957862ec81fb0349577e0db801f063957768a780caabb7218442a907aa30b12448c2421d843a09f290bc51b03be485a05ac1fb04b2226444b888520e202ec05a84fb2bb3001c0d155d7820608640d855d583d202a2ae9c3a7058557462f591a18a764682ae7c1d910dd57360f284950889572e07e817b0271572618580e70709571e35386a10e6d571629e80cc84c309cc13090a2ab87034c13480cea627148498955c18a121b4a100c20123b156fe29f80710d72137aadec419064153ce29694f2a42b215c426885311e2016c295807d242a1342addc6a70d42233246cc6c911b156e628c949b2b6f480c288533f80c241c4478933f017150be06c833f285e1aac056542f8a0a50baadac51d015d56ce2ec81bf03454a2601e8517251156c601784ed0969476e03280d523b6466ca8055af806a12d2a0cc5d311fe41c432e939b0406014ca0c54f391e241c403094f3016e1614a6255ad80aa538c152917eab570a3cad4c4190645569e02d84d2a49706e492555a587f60c62ad1c4b51256180aad0c0cd050a01b403784888e431c842c1559f83964afe30392bf125956760b08286ab3717ac2cc9599820e1572acbc4a909e22512acad1250141564e245837cab231eec368544f89160c241c253ff8bbe19c4a274639a14618e455540a5a7fe0292a47c519291d527e1f1949e82ef052c4a1416f82ee0ecc0b7539f8052560a039c073273d563e28b84c2ab1b0f5418c558ba232214aac4c5df0a6a192aac3c4ed00aa149c429885720e2213405c80b700fe55240a1845505a60fb486b558580921322ac1c0550a4e51d6a3a807cab03016c274807caaff14ac268557d803e005409c520f8096483c165557b85fe43d43bb5579851e0b2aabbc5490acd55d64848546a27344e4050557380aa149c8ec885f2a9155c60de93e6aadf01c429c84dcaadb13c4260556b89da151a0d0c1fb034155a602184c8aacf14b4a7955659466290c08a8a4aaac7149c2a3556180120aaaaafc20b23b1557628984c0aab707cc09b55598e7a1dd2aabc46f0fd1555628d81f50161554e351804f099154e602a947100fd08fe1c78395047d2e9607a80312a72069a3a2d553177e1d145d255538e961d0c5d341318f7a04c2aa8cd1109ce33fa8b2c02f24fa55224bfc12b12fd04c60989164aa9f3a5c1058f42829b05440a68024aa9b487c012554b896e44fc2a3554989da00bc03e5547806a028aaa2c5270171451e29385bb80aa451c05c4131826216ecaa05543869e0d4c1ed554183da54fe3de8616a23341b48388531223104c60f68130a70300d49c0553d91d612da8efc157004904c68ef8130aa771ae4271553991122164053552d8eda1dac37d51df86aa1784286831f0642006c1c98295019e418413387bd088a185c3ae88cd21921da4415497f8eba0eb2098c13112fe17942ef850f092a1ef422284410c2e0e3c3ae846704860f640ac815523be2332098c5df0bca25fc8a18015242612543de8445050e185c098875d2a5a0eb402080eaaa6f3bfc2738ef4aa6b015405a55338f0a528c3d0892f132554c62ba88ccaa5f149c05d552d8a12470c1d68444aa571424367540d8e7e5032a94c8cf1305549e27a84deaa4b00d489584b4aa471434a90c76d0ed61bcaa8fc02d2a3b015403f551b8a1202c4a8cc0150645545e03984deaa1f012c0994839894220e2a83d2412109536e8389074a9b34d944abd06b12ad534690f8092a99f004c008815ea99b167426b85cea54301549508852a98f074ca6b4209a99a08247da54c583f21932a5bc0711289460e0f2897f892a)))) (q (q (ReplayFast.packedGroup 6 0x43e61f890f8a94313d4a505277837e49daa05c53528150f461f283d0ab0b06fcaf055418cf25862a6fc8012c6d21b6015886c8cff00fca6f41318cfe04c2986c4a1261903ee1c680fa85170e2c1454843871a210a2a7c4a50a9d496e01c925a92d70e1c4b5487f85b221faa9dc03f2b9502ae06b80aaaa1714b4a8554dd88a6589aa69c5372a7552a633f9540a7bf146ca7d53d988a652a2112c53f04494e462f39390a347146c8d15399809a4f7a928c1c324a1462e29e918aa6df146cb074d278092563a685c5172b0925fe1fb897e856700d415942b198460ac2568cacf154e20145684cf981ce33de248838499db44fc25b4c9b83724f62638c1db27310ac61588d1a986b117c1ad4c298f8a5042159d36f064e216c45282b298471464b0e4c218ba618b2463c5eb29791bb6376863085630ac44634c1f8832534c0d7494590a623fc31848c7a3ca31c245ac6e50c61140e36f80b88563342c4a285031a5e14cc01a809f013602cc1c58387116a063460f82452a06072c33388c710b6216442a8ced218e2294848890527420bbc2a38cf9197e50541588d2709624b0a60fc8b5190633e46538c91183b01ac27a90c7095200fc07f802505b633da4a2c94523ca31a4b578c1e928b140c69785330942026c6108c2d183a22d4a8181cb0cce30a4429885510ba51b42549071120a014c2a384e5128a30d42e9820312021b7c05d4c219906140c6978533006a128404d838d07160154b57883728da321c43181b901fe580a60ed4dd1936320c6168c21184622d461484a9183a5aa607f84150922073c20c9647064610ec1908219003600541d094b0a9bb140c69780350942537461685030e0234baa6ec09b071a0e2c02a9273278b20dc4314c9b999a5abc6124c678cb653f261bc55f2d5924fe0e296aa8e33063ca6e4503990632448f28c711a1622d461b809b0a06231c38c48cb89522512463c4a100a601aca3681cb193522d629380350942026c1c6838b00c2139c419946d11ce240c25a85fd0a8d1c66685852718ce329c67c9503095214dc4a288532832349a281cc371a16149c63386d9006a128404d87150e1e1c640c296ad28de073c2af850300a601848d980e719ae22d442c885d2122349c32c85d30c06240438188cb278922d601f809319ae4dbc67c84a926c632fa281c527006a128404d838d0e2a0edc1da870f0e320e2c419883710a6239c43184bb017202dc0fc926d0ba2140c46588c7127e22d434e936f067130de68596af19064794b548c1f186e3082b57c527006a128404d838d07160154419946d11ce240cb5756a99a16149c01a84a101360e341c596a9106651b447389030396308cb57d5b10bfa55aab54cd0b0a4e319c029806100aa30a461184a90a6e540c4a28853283230d261bcd0b006a30dc0e780ff0a4e128404d838d071620dc4319603816e07e4b014cf7807e03fc8d98185039e039c049813307ea4d8c1894c83838a530489296aa843b00fc8d98185039e41bc913821c98cf5aa4b5781cb038a07340dc84e5006a128404d838d07165acc67b95af0abe17f4ab18905001e01846338c83274b00fc9d24cf789ca026c1c6838b11ce23ac419890700c259c46338c8301fe13d464d968d19ed5aceb5496af039607140e681b909ca32746348c87030a00fc07f96ad0266157c1d39525196e0c9c66696b1868256f2b57c1c5039a06e427280350942026c1c6838b186e20cc429884911ce240c05195af096e17f4ab18c69190e30b407f942100fe012c1528cb6986f015461b56a989ca128404d96a928da4f9c8f2805510a621546168c1f20da2414293967128b25aac61a8c2328de3082b54d6a919db1394b57950310aa2414b2884f519d95abe27284a112ee4f9c8f2855f10a641b4b558c8318ce5ab427a8c9a98cf13d463356ad807e061492e4c8389ea320ab55c38d07124b12b54c4a101360184a36c38d071600d4a3693e6a1ff43fc37956a78d1a416a339c6730c295a9627a90c6a3cb00d41c6838720f615948f255d38096574a9b8c03526e241eab51d1d72a1d0ace1c5838700660aca8f2c1cd23ca215a925d5af24964f9ab50c4a112ed4a2e026928aad3f199c302519983b64662b4ec4f324215a6e2d29174ad33178c9f6569780b65522b4ad0af28b15a4e29084eb2b4d4f6e2ef93daa82317940f0861aa4af0724a08441583a61052837d06f011e495c048506f80d2019c83790cb01295a46215843104f95a3610f968cad1f104c19e831cad1b17ac0e981b0ad17104c19056898cba5a1e2e99422ad0b24b442e907aa36700fc8d95683830a493283cc04120f15a0685c926188ca47d2890d12124c159fe0c18092a227019406d9112acfb25d4469567b8a6a1442b3cc1b10a1a0332b3bd6350c6159d69058080a44b01549125673824a0092b38c5230cb2151ab2bc5232cad59be02a939aacdb174c30351bf895646faa01c1bb280559ae9758606acd313ec2a348758cce13b4017856502d207248ad885110ea50129cec1bb27390abe00482aeaccf01c4acb5435865a50d2b32c4a30ba614a444f52d7809a4b5aa37c5eb28dd598e2f281d5235159862e98608aaeb181429190912ae9597e2989418a5d31454974565d808613cc26153e18a264f82a2ec52728ba5162b2dc8e711de41c442880b906ca01fab2cd2f302e1) (q (ReplayFast.packedGroup 6 0x5a5c0a3973691b31b1c46c57558fae164c32743b5808206441da57538ed21732ba8d1b11e51213e427825aae9f1284478941d113d5d3600f950e92cb158c2b08964ae9724842c45407805e05a497985650392501aba4d2f3216742cc97e574788c61fa2b9cc56f2e715c1e2bb9706ae8b14947f650c192aa0b540b690c0ae870cb437a5741a5e615940e494ffa9fe23b2b9fd36d0e6d5cf6a2b956aae771af4271531b80b6148401789051206241c47488f1109a56c425b95a7263601fab9cc10127215cde4a1891f12a90ee629f8355127a0ee40695735a3fe0c7ab99c2f907a15cc614886928f6b1ed4309572f85ea4c62b96c6591b0551162ef9444ae5301c4b9448fd8a9223f4abb572b8e02373ab94c59309c5356e8d88d5aae4f04ecb92c01f05955c8e0878832a6331a1498c86b4ae431c047274917922e253ab8fc53f0ed61db41aa86faae3b040c01250f5a1ea1dd2b8dc6671fc55c6600195b282f700fc0bd80fd02695c5e03291faaab7062c1d0955aae2b0c3418283daa357181407991aaae2707640da57119242250ab87c28f2ba55c3601280fd23fd5c2e0bd80fd02bd06b60aa81acadcf010418696e6ae13007c1615707874e556ab82c359225d5b3629c96ccae071f5c49e52fd837e00bc0b480f525f9481629e8231240a06dab80c40924c94a760dd929cadf31764b7c56ff89ce38d2b7ec6310f8e24f2b7dc51b03be470ab7cc1bf0c095bde0a7810321615bd628d960cade711d43318258ade300fc0c696ef81fe5bb60ec8134add30a3cb7456eb873e0b0ab74c41906395b9e1d182c2adcb05a4a0181bb01ea220aa8dc1fd0bba18b28d8c41903ba535ca8d91b101615b7e0e496deadc703fc0eb8134adc303fc0ec950eadbf159496141b38bca06ca64bc09d192d5ad62f596b4835b119c0d6823cadbb40742748dbe8f8754c430a87c3119954c630c95310c2d4f2e2f293caadb7019402091669d5f3d14a018efa92a7254c75781c7039a3c5a757c9531d5e3ae29e1c2c127854cde0099336adb30e3c1c982caadaf0c241d182c4a86301b4a1856d58bb2071430356d3874e0794b6849ab895213e44d556d189221112b67c5090da948c606f80712146088491856cd8eda1dbc03884e2a9cf1594a7392f2ad974bcc8f192a6ad9314942919046ad8f1bf482656c58cb2199469656c389ce408a398cfb90aca3b4a0acc0df06965afc112853f0df205641c08731093a1f9a890d12125e536266c486651b01583e6c386fd1b1108d631f86470b9105f603682350b2a03f40be815e9f2f19643328f96a6433e340e68ec6a4831db427151e589ce3dfa8d9c5192641348e4658dca9a37072c9614d178a321b3a682c5050da9340629594c899a314f41a591c4999b33b4b2b4cb79aca35d4a018dbc9967148c64bc5dd113d324618496b6991b17642e98f46990f17740fe81a499070cfc1904c7f8c0e182c27d84b10a8d31f619f95bc98f30e3c1c8844298af0e541c881b4984b1494788490f82aa053ca87483589da012c16282cb05de007ca87813b02c2157c04092412b611c6e330866b20911c3e3408280877307e43e38630814b157c052406380c6583a1dbc5e529790ed6186808c856703fc0ec82b2875f03fc159c04b074e04ea158c5ef2639018e6118062842f019406d91b280c7018c64e8c911906346a031cc23076a315c1598c7918fa32340318d011906321a031c695006a028442b88eb09764e0404c84a128da0ac41dc83b709da139c41a8063131221dc487821723ca346a10bc035014221648d2871b07720ebc38a870f0ace05cc333821704b611d43cf42b3876a1a5462b8c25199a0accad58cb6984b1a5462b8c25056656ac65f4c25806a334464b8c7f2a06072c07f81d910ae4e0447584ed097630942af9394993b074c10d8c1e98ff31848f28cd098f331fc6418cd098d3139446543b58da257043e283b518f2340464191e5190e4c5c6344c798da21eecae08c57193a320c8f28c78992b012c1d3957898f3325498b8c610e0631e264acc7f0e06325264ecd230da10ed63dd87c50f3a0ed468b8d01193a320c8f295030396321c634885903b2424443788ad1a090ed63dd879d18ae0ac469183b5042f540c0e58667042e2164276947b212213ec30343b5992e1c0c6594217a3ca320c1dc83af076e0ed425080992a06072c333885910aa51b48d29091120a181ca7085d3106a018c4488877042e05cc12b4d238f761f1466887031a455b062c88736ad7f14f411380d0ad7b005c01182c2ad7714f406956b9a70206e422256b7873e0b12b5ac0ff036d5ace28286d6ad5f1c7c39686aca5b3453c96c4159869614fc91691810df20dfc1c080d102b211bc1fd9062ad571dbc0ad83daac8710f40d4844499431eeca4e431786fe0e041fd831698fb31f46418ca0991b072c0de8c8cac6f0c8c8fa9342a68b238c9a2561d8a321f140f6914098af308c1588c571a36320cb0e5627acca240ab0ec33f2b7a3242b0cc4b7227f44fcb38560f8562315ab01c6952bc31e7436855cb874e0b1210ec0e7043941be073906e88f31fd423c529b8a5a4a6a27ec1bb09f94b4601792d0a76306fc9d8529580724a529b1c04b26c54ece0df93b2a4a70274929558fa20a590aa70c52129c145962769164a97301aca5c536b8bba4daa5d2c1c11749) (ReplayFast.packedGroup 6 0x5a8a131c3a7006a027c07481e52da6124421d87932f6a1eec3e28263075f16ec6df90352fd630cc177884b279223a40e284b51e92157c1d745bb83ca0e9c01a85bb0d2a12dc47788eb10a2241cab19817186700d4bf582ef2a3916ee02582cb003e0624a874263813e03a40258d551d3a316c75088352b8e1a5408093812a1e04ec0e282630aa642b4732419d806a0674af285bb096e4e0447388ef20e221446198f85301e3612619c8ef10a2239c83881b9006a124461997a51b7d16ee34a8d911f0a36147b1829f054a4f240dc85baabcb12bc6aa8e7518b639b40f2849113565aa473295e52702071485d8ea0833b00d4250809f013203a40f298131b2212dc9c088e711de41c44288c331a223ed46df97bd00aa54747a48299038a20cc81a819d0f8a146405b91410a6240ea619c8eb120e23bc42888e720e2079424897b5006a558c6118c3306fa56f4177951d302a3712a82d3830a4e558c05b81610cae5e8a6c8c6951b2234447da8dbf2f7a0a947a493c92696071481a4d918d2a12440f28035269654140508855120a558c368879d0f76364415293c9302f37143328dd0aa0b1a540f2934b2a0a0a7c15285bb187a3714bde9815838a35e22ddc5270b761b42a82ccc51f725ef4a825813813e03a40f28d551cea316cbde8e652bca4e04c08c1c518463a82af2ce650d2a0a949a58ea1038a57943685435aa3a50d48bd580f80aa5474293943501715b163ce84409867195c293832d06760cf48bd80bb03f20a048eb882f18665d9cb6245bb806a16eac06c4912175579601a84a1014225dc42b855f109a5794c045535854a4f226c8c0350142215448295351b32363c6c886652ac554d601a80a110aa241442c909110ae2134429907127924e0ca9a82ef02c207e41be8281065a195c8bd956309f6181c7d8553580aa54d403f97b9865a0bbc1be52cf90920b322ddc0550b7601fc2af92ce8b7760240b080350942026402a93830b76212c196800f06420c7c079842f2f71602609b842f0646007cc0454fd8a66177410594fcb0172e543ff8b7ab013005409a58078406509aba1c6af2e8558fea859567284e41d416c911b123e58fabffc4630df10d161a297feaeff0e54bbf580583b242b2c01c38f07260b0ac00c53d04620332bffc34907b55ff6185970eaff73ec49868eceaff35944bfbd1372a0552ee0f094baafeb41d4371950aafe7072c0e38d66afe337140de81c71af20edc6b557ef91c63e62bf6c14727795dce1c79772afd700d4ae583a72ba61a5400f84b72a1e23bc0b0885127055fa67328ea1076e3962bf3c2ef2b9548d603883030d7a48d2bf2c67525515f8e3eb9270afc3028c42a890510a641c429397b323b2093cab157df867e44ba123c527120a240c483885520e2213490e91d9048e4e0abbbc49307015b76bbb96dc99f734342738cfaafbb23c4a6456bf87220e4c19254f781be53daa41c0df2d7e0d1c33b82272ece51ac037853d290555ee1f7957aa90751cc96c849729055f6e06f833f2d7d5f6606f8491067e0deabebc21f246d441e220910708755f56298889eafa71ae49b657d180365f42a1ec309060650f2be8c015011d5f3e03584e0af9b039c83c57cb885e0c8aaf7c30b2bdd5f266b591211b89461633e819301ce4612947d28f25e55f1e61e8c3907b55f16332976ead07039cb4157c383ce5e32bd2c055270645fc0b082ef04fa5e941bd547180aa51c2be0c76b0de95efe2e98602af7b52f428796a8ab5b23a44818907096e41c442695acaf77007cbdcc01502755ede425886129c55dd633e9774ae235c444a757b5871e0e4421d56a388ca5a8abd9d19124164e0abd8c55f24b94d4634a9350af5f139c7d7527981ce0c2c93c482f8ed21dac41757ad843e074c20c91c8930314cc02a885310ae41c442680b70172260403e55ff8a6e20c4416877f0fb201cc26e95ff09bd5eae03988caaf530ac40db57a783f249babd2c1f9065a54d2bd1c1f9050126060a18455066a2602925c85511d2492a8f4c4a9247a1be4a4d85e323d15e860c7857d0b9d44362ba910caf3f06f40fe96f2af3b17940f08618af3735b42b28dc6adc30e9cb704cf5ad9a33d2bccc1c1014104f6004813caceb0be4b3a960aaf2f40d41db8f48acdb1974b3643b580ca036c1da935aaf2b1a04416579383aa06cabc8c49503a60a02bc7c0f122ed5e3633e85770c2d5e2e0f38616af075e0c77f5789886a04dabb1c1890aee5d8abc3c4e905995c8eb91807caf0b3bfc81d91fd1e9146e602591b8af0740747c294511b7d5e06115912eab2b06f4aca977a84b711d412d577f871e04e2a2ac67528a9176e36485db113d5df617486c4aef706f49e054cf8b2a533abbcc6dd0c555dde27384ed1b694c6e0c69706a6172414483930b26355dd60f68616aeab1a04baa577387e60f6a94ac5d92529575602395d4acf30e8409b40abacf202aabb8c53d044e034aa75d76b29d64a9abb7d2f312565daabb6c58503f23082b3cc0110026035c10d81d12cf15dae2ec8565038618128dbc681236d5da62928dccaecf1dbc3b5864eaecb01c44658e4a9103248c4409658aec7079c09a5761844e5d7e1aa912eaebb1abcb9f5755844e5d52badc1892eb307941d38136ae6f016cb9b5757909a4212b9bc02f2e6e01fa48bd577122e2552b9bd4c909a6))) (q (ReplayFast.packedGroup 6 0x39649868ea0acb30a244195601a82a3c2a985cd6b18ea4c2aaf3c4b70d2a1b42ad6c7b921ad54f629094aaaa6b041c0da5505a9620b9c1ed54f3883210ea168c0350942028ca9288572a7a1d1c0518857109a214c04c82d0833b00d4250819c84a300d4128543583f2307a9a8c16f09694c2e01a95ad1209435e28c86d12d9e54d430c4cfd8a4255ac578c521006a02644828903120e2154474884d25724c2c25b84b515a75d3c3a3856111b128de20c95e690770cec0c142d1af660154a8e83ed2e460a74168419da70225dc0508857109a214c3a3809900aa4f249c19723054a0672086c055006a128404c88ef11d22144bdb93832a3a0a64086883a833b05ac168416f80aa239c47788eb20e221444839504828b00d40ce8ad3028a4d440b7487d838a44620b7c063006a05bc051952510a6215c42c88eb212212dc9a58845206a3e140e58d0f11e241c4af786d31f6a141428486d10d2e1e74b36903b282a4074296956729e6017432b89650bae181a422c0350146215448286870e0e5944b388f7f282a3e4a383cf8d2046595c57845f580d613d404987810b9d05be01a80a310ae23ac25b80e7248e4d2c0c2824500ee018c085835d2bde1b4c1048a370d2e05bc43b887d12be17d4383901c8beb549401a80a310ae23ac25b874710a6128404c85270d0e44f48118cfd0bea19942b08845113e1b243824c338dd625942eb889e8e0f06141228077021600d40519525146e214c2af816f20e223c4b568877284e559c7a490bf041605da0a2c19d006a4d449a58ad3033a00d4051952510aa157c48281451b7e37142938687227a594433296711b6a195c6c28dd11b96062429a85930b921b4c28486d1102a192a0a2c10b033a2b4c9a580350146215c426885320e2018c04f835d077640d40a280e92a3a0bbca1a837f0a660d04820414586ba042c03183bb006a028c42b884d10a641c4bd98d0f2a3a0fb4475906d048a1c442998531207651bc7a481c5028a596443e895f0e0d0eee01a97e107751c461f6805522f602dc16990d68777549401a80a310ae23ac25b8747109a214c8388527227a128404c97b32a3a5e5c8bd83ed07761c440b8887d10f2257c88185670cca17d438286df113d2b4e0ce80351d3a028c42b885910aa23ac8488905096e1a545698e6d2c023a840e58c32ac03067401a80a310ae23ac87cd1f1096d2b4e74e819d006a028c42a890510ae23ac25b869510a641b4a92818921f23a84b388ea528de19dc73281c5048a157c08581e52b2204dc8728ad2a1f354942af85190cfa19ccbc58ea50f72148c756865f227919ce2ef81e70ce52b4e2ec8b0715a62c24332960121f1594e33b9652ae6f1484b4997370db65d3abd1c1fd1cc53a9e2928ea68d0f00d4051885711d612dc42a890510a623c483895251b22558a168c2d10d0e51fabcbd191006a5f84ac350d78286115486b49118ace24440b856a990122fc2b51c56f0ab90ebe01f80e7030a0ebaaf2c53128e154d60dc9622a727106436a87c12c6d316607f85bb839e04ca125c295029e4d820cec19d0b76316401a824b272606e40ec80a11e92214c9c79119203a535ea0a903aa727092c01f84a1215a40d40e5950312ee214c2af906d031a04d407980ff1e9207ecad950ada15a486e9c091f18d2a4d2a125c0352ff2092c0dc81d903e602847a78853271e44648118af1a82a4112125d7f9006a12846118d1d1a42092c5788f4f037a54d2578d4bd29ae17ac36990450d2a3332125cc232ff2092c9c086952b962bc47dc424b98465fe401a81bd1e9e47c447388eb20e2241cb2b9563208a092ca139415204547c607f803f096a157c9c95127885e04ea62cc5bb18b206726c8d7f52c7d316601f8c591a1a34447c281e501ce061424882871b220e0419e90cb20de16c40bd4d91830a00fc90d85b1012931662508c59195232b48f891271b2254d64bb855f02f6432c9c3c33d2d1547c601a81b903b24e040508f190d2a214c42a9119120a3e4cab194150cae3dfcae0894d29e5449eb878f631b224e04578c2a515e228f26c8cd9111d6241c6118f8d038a59c478c88c71f25364601f8035096e12d434a855f26963e340e2818d224e3c6262cc527007e00d40f280e7030a124413e828703f2195cab18905120623a483884b50176157c1969387026916ee08585bb18b12bc6250938112ee1a5415482a50abe1b44578843908622dc419180892af92bc6c04808915e131660ce8e6d01ce07940c28491050e195c62d8c59006a5ef47329811301a3a842ec8cf907020cf4865817b0abe53a21d7c08d244e0e12128d38101424f2442a82a52f6d067604f819d048a03a46c882511b7e0ebc8f8938127921a54bf351f1837206f40e58f4923e240d21d7cfb5075e42b60de81cb2f2d09461288527006a4e04050869510a6215c42a9071109a2414b28934b286a3712128c1cb04a25fc26c8c19d021616ee74e80350b764e04050869510b221549a59091120a3a84619c667106b578463f45bb837a072cbf442518a4e00d4123956b04960944a3843afaa6a4e02131c17110ee22cc19c419d806a067414b83a704c639b47c28d851956329c29397b710aa23a405084b703721a5441a426384c60e9c01a81e52da6124421d97b50f761f141d787931aaa3a7462d88352b8e0e141c081010606) (q (ReplayFast.packedGroup 6 0x22a6354851525ad1c7601483a70096016c166807d05de05842b3d0f12ba503eea17802f09d2046c085835d01f61c74b029451303e4c4c19488e9115e56c425b891311b61d1c34e87170acd1c7696484e900b614ac87c8e4728b2241448388e9109a56c4b4b855f02c2320ca48801f002a55f421694208d670c7c190801f002a0a4c209813b026a0e849d640fb89d212bc08d852b09464b2438e809900c61accc1080fb28f2072c65d885310ae25dc9c0884d11d62b4a359c4af09d200bc02d852b06ba1f14bc595e7109623cc477917f00fa569c42e816d0d66028c85688a8a1f312bc87c88ef10a25a5c0b0934b2922608e14a94c6a1f313a401790f88e3b1c747085707805e13a402d807d02c25c1ac10d0ad1f6147062ef866f231a177c28c85772e724f6c3df91c0b03f00bc27480a310aa4c4ac0ec55f1a4d606e8568fa4af6f03748568d8e823750bc08d54498f3a209a9ffd7b710ad3b462f58231289136363ce860a82374b2406e811b1b1a3b447678f5f1b1e444c7084ed19c2603747b18d952c0a00d4273911326263b4490dc8e921f1363608d84af215a046c6c6921b01ba139c2958d471bd2016cb4a937f1c8e212c426851911d2241cad886fd2cae157c72893ff1c95486e7048d8d82363634a2880dd1ad6581427381c727021bf434a921b2f9356446e45451ac0a0264273803b0946016ca28931310aa23a405192b92b6212dc424884d0d320a7c478890710663404b2b814982924ef26c6c11b01ba36346c253c78a3250d26c6c03b1d8e016c273852b09464c346c687c521ae3c5ebc58657120a55aa6c6c099292231f41448f1712a64f1a08dc11b1f6a03746ca8e1309d63d8ca288ed282373634c0d811b2f923824016805b09460264763949118fa0a2478c81c1278f03d49e357c989d6016c29597c909d614aca3d945118463c12be4cc531bd2313c9bf884d120e516437e8e471ca2345e2b987b9291e345cb4cc5e12d31046e7c2811b1c7d4c2e0fe94030bba5f2208dceff1b1a606cc0e930b013200b402d84a302d240d4a3c885310ae2134438807b023603d463e8f48b03b3bfc2b98513013200b402d84a3038e1f14a0893db1e9240ec07a85dd067e221ac0dcd8d21020374c0cc6fd302f1454b108dd0af071024641574f8a7a4f52b26c6611965383e06e8d469b1b0374b268d8d1f4a3b347ae94bf1c1d5936b2690ad1c563ddc27594511dd1593606e8daaa97f13aca28511389d25142856d42f0e3b400488990ad210238fc7c280fb80c6026402d84e9021600ec29584a3206a51e40e5885310ae4e044bb88f111fe213447586990d2e1584ad38d0100fa01fc3b2974f283a1ba40b3829d0d922594419871d0cba03ec9c9c1fd0c6142b68899001210238fc7c284e92159444e800908109d2132c06e91132f06380a889ce3f09d2514477f508181ba36fa51bc0ff2e250dfe2f281e1146d03761bf80dd19d3010c27b911281bb037467490811a55037630f80dd00ca33a41e983d9067e032c63e823c86ff33a41bf8ce699d30dfc032964d297e4e4cc098ce892b7256c7fc5811a85e382abf5d7eb28054e4e9c994bf06fe593480a54bfb02252fac09c4a70086459ac08c391190532ce2ee81fd037a026429795950142003442988ff19661b74318580d89ee3acabfbc04309ee41babf5d51b1117222c49b54bf86fe019406e97eb067e032ca5f97772fe31bf480b57eb86fe40049c9c33f09ee4e4a4efc04309ee277aa5fc4f7008652fc233832093bf060c04749db93b60a9c4ef57e9806600c476657e7af5e3ed2bf0c4e7205950c629e9430a10314f4840437f86fe4202be4c885126218c21bfc37f061612bc4a68d050ea61ab4347949086ff0cfc06e837eaf6f23ac25d56ffadfe38fa703c6670cb2381abd2c6fd1ca15e76222964303ed49be0c9868124dd4e5e0f99396ae4f1f1428c9726af1700d447495e6a437071c90d53cf8a324f3ab93d4110b6250d2b5cd0d108795a960ad84e28193143406481b6ac0b5fdca7056018aee523aa63c6ad0eb61d64abe5491867e0c7aa1ac7c52f394e4e03280dd0196320c18f8467002a52fa3d8c7b12c091c6e333871aa6a319a4819530b838e473e0e58efaa22307941d3843a9a3f15c4080813484a30e9c1284c758a32473a128c04b04a121160f287c52f191c1e03596a4877751040da430386120c0c1ed42d183f64444ad94251896e12d434a855f2e4d04360a28c232f1604341ae83bb04a244841688dc5108a40d21ddc35d04a244841688dc501ce40d4343902309ea2a0a128c06306ba3bfc78280350146215448283bb0d0e59c4be496011de90436bc58c23028a04320ced4c727261b4a086c10d033a4c3481a419d9dfe0436250835d0a4e0944986810d1b8a06747c681c722a24e044bb885310aa41c447889050e0e36442a3419d84a24c341ae8527021a3714073849119f20e041a0904b2d8e56443dd86952c4a5ae2086d30d1a3e018c01a819d037207040868f4f096a044ca1a947084a33c14bfc8ec700c60944073819318e631dc257849119f257241c08341067a3c4486586fd1e261a04ac887bb050a5abc41682232921094678297f91d8e31d429380351ad64c2c128956b037217f42489350af17308c0a2978aabc74bcc476909110e61594b6580f52ed607e4af1811caf17) (ReplayFast.packedGroup 6 0x41ec4299071268a3f041048cc51982139426184c528521a7c288853d0a6a39d47da8faf224641d47d0832d2f4e0c8496384251e41014676988e51c2641ec429906d20e25d7c0088015214a39d40288fa7008636548bd832d063a102492884191e41014676988e51c2612bc98680512b8b5054bf354138a6a5f9a859d3710d2a41ec42c9091039a0824c4050a591ca384c83d885320da6004ae28f2103f203d44b048e584124294769941311ca3c84c4281e903ea3d8c7dc909b015a3e9c01e988b21663652472c1dd11c9504e9a2941329f746c479054139cea3f04104941329f63ee2a09c209214a3b4ca0981fb1ec607a40575413a82641ac953588d8abe1cc49448fa6a8275d7c10480bb016e0ccc02a8fa128263652c45c049007a3e9c6ca873130f562262729654812f087c04b5887837208248a0c7c5228161fec3f8f62b10b08240575883ab2e00449f0587780522154c2657a7841213942758d9501ba010c91592b11cea130c7dc8ed30abe176483d80312846214c9c786570cca41c47b18fc3284e064cbd35345b0ee3e841048cc519821b4c36a87530a7661b49a257e38a765f8ac40d2eb0c1161fe0e281cd1e4251bc769587d88124942c3dd5b11f69496633c9258a857179c2f4853b0fae1b5436986f30f6650aa852c1ef214961e69158d94b0ef3ed4c3b87031f8561de1049620aebf5d7c73a85271f6961be2af8d1aaebf5d7cc378faeaebf5d7c7de85231f695d7e7da851f041214947e09177a47a45dcbaf80c330eb191437c58739f4e3b4cc38d2b11b2961be2908fb4b0db50a499e5869838a48724c3c0dd2995069e0e285d92daa2494496906d10ba613400080030052069c4b08d95081207e47da98691cea03747d0898730d71c047e05869881241c429380b9065a0c82c33c029014d5c360ee91c2ad770194b5d469185ca1a4436153cb83f6509a893c1f301fe449c9e55081851e5c324bbc1c501321284a60897721024e02c32c0dd0219618e1f181150739618668286f8b0bf617cc308bf70ffe304ac30c7fd10262ffac2fc80f101a1fdc5fd585d80960e9c1654151829e0544066585b8fde2a92a86c5b72a196166067846b01994c86c2b93211c11615ec2b8e47038e3c12c2bc1c9039637a2c2ac78b081918ee31d86350a21614e28c9340b0a3078c9bc584f83c603ba918c539246161360e280a0b09713ac290947a84b719a412d41578ab2055c08456298cf658a2b27c0552c9d29be537836714d56126038853909bd611e0f3818926ad16ee01f85baa14f145c85345bb871e0e540c285bab08b07a49bb51eb8a7e47ac8305843865a6106293917aa11b00fc846583f901e0f428e2c53b238960ee2769525006a464442b88eb096e1d1c426885311e260ecbc355f9abf221e2a28c1e92b6907560ea9450b07b1464a4d5835872247d21e5c3cb077e0e4c1c79834ad0f1964b434aad955a1b845594a3582d228d2052c6670bb202928cfc53f20c2467c068583bae5e5a4ab4ac66700725a542b284fb29d15e5e2769796b0730184a2958378a424732c1ac319058560ce275937eb063129c0249166b05f15ec693582da0e64f9ac15c4e7021960a601e9284b04f1454a20c04309850f361e483cd07220e540d7944118ad60964048258b0430e4c1c88322b03713b408657c790aa23a442892b8af6f146491e4c978bba07f43308523005232ccaca81bd001a03e407b921d10a6216442a906d11fe325c8d28905190e546c318878d04b2595c22487ff0f9e13ac4cac995123a162ab93c1d902755c4e1e583c9077e0f34be35139806244e2942c393072a12a494252058bd64812aa5c0653025531e1d8840ca8a703d49d854518bca315a9f9d3f30101508644b8256a75b03fc20e97129107220c95353238eb61cda856d0390cba40fa08dd42f01f6037408d8d8491b71aa496b411b81f6046c46d851519531bf436a87bb1f35236e07d8f848933174499e411b81f6046c46d84eb1c123ddc6568cab194e32a46118f8d15e21bf4b388f9b1f2614f40be833f2592524400d8293052a034c24c9591046e0df420094c6a103214c3a3856111b2227a768c6571da1236e96480fb215a3d7a07dd42f0236236c07d8e0f89ca4ee207dc8db01f6046c29580dd2102383c9918dc50396516428a890525ae215435480a100663652991cc3d187222ba840c0fb2101236e61180fb01ba236c7078dab2c0a371287cc6952a95236e07d92c92f6d08fe18d95eb16fe0b1a07dd42f023614ac46d84eb01f643e428a823f28f6485637e9621209908fe02691550afe48540dc81bd047e22bcb938c92a42b00a404c84eb00b614ac251921d0dfa214c42b885511e22134482969300fa595c36d8161113e5dfc2e890f12c02414287cc0fb11b613ac02d811b0a56145496b86a921f2384c0168e4728b2241c426807d02c215ec6419491003e55f4216916aa3831a940d5842528a543e66278c53115d43c629e91c095a7249c6c640fb91b613ac07d811b0a56132c06e84f91c5651ec80485770a322b4c0de8c291e712b4e01484eb243a1bf490a867b202d236e07d805b02362b4c0268e3f0052320ca48801f11b640d4a3c8857109a4ee42bd84e500fa058409c842d0269236e68888da95a74b24c0d48db83e61f1463c88af8a2a129c0f987c50afe481c991850d0c35))))) (q (q (q (ReplayFast.packedGroup 6 0x32fc79081c52f323ee44228ed2997f47347b18581120a21543098e13243a06e401480a3120e2134481907111d25d7c1048cbf198647847dc907b1da6062407f916b1f4e13b4ad784b729c6157c34a8e75026e1b5c10d842f2c8d47868e68f630b02241442a86131c2648740dc82090cfa17948d48fa709da492a8e6c581120a21543098e13243a01447de8209192e45440e58f211da63ee4614c5771851184e10486131f421c0c9a251a380565c8a309c581120641c448288e90412184c7d384ed005e4b7a309c0511f7a49d484d8f6301b259bc73a458180a23ef41048cc51982160427284ed09d63e9c7d793991da6184c7e1865f0dfa3f048e68e1323463ee42b984c10d4a1a7c466923ca39b349c91e856d0daa1e449f6905ca34701447de85d3041241ec0e6885921224296a4686068c274294709858109da3e9c2728209198a33048d18fb90cf615cc3dc86132d3213028d1c58109da3e9c10484eb1f5e4e6476980511f7a41ec2e98659039a216484886070f3a082436a50a58b0213b47d3820909ca33146608d2720ba15b49f689018f521b522c0c0511f7a59c46118fb8828b037c1a5926280a33ed40a28fa700a23ebc27880511f5e330466282090a6a565c0b7c4a700224bba028c5811e4205bc42c909110a641b41048cc51982014427284eb1b2a010c90892b12456130ca1486a50d3e3b4c7dc855f0ada1cdc0e192510bb2182430284090f3a19943cd87d51f8501460b7885300a2468c73a405182de2154482885311e20144baf8209198a330429e933d0bbe17a42f394291f7251642a38f630cca036c7e186cf1b2a1eccbae9692828b3ed40b78855120a215c426885300a2429408589011f5e5f9c0a28fb929c23d8c8d18e7501b6037c06b8d951f42384c166870106d660ea8d1c8f120e241d4a8597f5065a1abc7e090b38a761bda0a2c051041233048d190f10aee384c0a2867301d9240610484a90a6a144425085811e4202740b78855120a215c475885d2ebe32fc66185d10bbe24047dc94151b2a00bcab595b109da199c33285630ac212dc7b195871f86236473a97551f8142967da816f10ae23ac1048ed3214a12a429a85110bbe1cc4ad89512a14b00e40b7885711d60824bf392de8b033ed48528e7504621602852c20904b63ebc0b789ab90a641c4338d0750c7b0cb4ade45818b023ee4338863d1ec519c602882092d1a037c01091e11f4118f62f5816f10aa2414baf94590cce18f47e195d11f82261c6ca956b21663e9a31ec2090dfa1c0c7e08fa1069647aa2c0c5eb041250d40f0867103623ed47e18021210e160212dc5eb095259ea0b7c20902de096c7dc863d1c2641ec01a802930e518f60b7802700a2082405889ab1ec603840f1863c935705bc01382090162096c7dc800300020144baf89ab1e424ec473a80d51b2a00ac0f78ed2935705bc01382090162096c7dc81d71da600ac7da91cd1b2918f66ca802b1da5096e0b7825b1f4e00d401c8e132bfa3b4a12dc16f04b6384c014987884b757f4769802b30f105be0b78fb904b6384c7da81f50c79259e02291568c7b08243e29555288a005c7e1949b0b031bf47e0425b82de3ee42ef8209198a330405081b9310e3d8c8a881bd1da63c842c09805275a50d48df863d0a2105be0b78e1328ee61fc050416f9f6a17cc028820904b63d8c06b80e11cea36544b38f2103d2194c0588fa7008a1cc42768ed32b625dbc0b78665092a3f0a4bbc04503c6455a4b3c5eb043e07448ac81b084b70144baf89ab03ba07bc7908ed301ea096c6ca80d51cea259c9d8425b935607bc76981dd1e4203d42ec89771f6a199c028820902d242949d98e7501b23e8412d9345ac423f0a8e6c05101c63e84baf8209282a3ebc8e68fa7094e4786843986a935708244d580b1007a3652852d75f1132469449389090c0a151cab590a4a283221483882d0a14b13942af8d271f4d26ae10480b10ca600440228fa71da6501c27284e911963eba4bbc2090372072405880451da52396032980080a32394709820923c23e9c0288fb912ee3c844d593e7037206f48a08f62935701447dc85df1f6a47847d395152f4e42944d5915292ef01447dc85df299501467da91e11f4e54544728e13006a01449a28fc12ebe32fc66189771e4251bca258f62a51b00d425080990bb24a324bbc5d912ed532ea5e8050a3c3082402891e130e1504e43088f32fe947868f0805111ca384c10480292826143429e85352f4e39d47d794bd1e4261349c78fb91ec615fc339541380a2013425382090af613242888cc5198250a2946c89f10a661328f0c051009a082494650b3841213942758faf2b2e4a0c008807525ba1312852c8e51c264d148528fc080a33b4c0288fb9216661e48f088e51c26621401891512f323d8c790821f22f947867da84eb31063eba859cfa7216636548f084ed1f6947867d390b30bbe239470993451f823ed44d594cb021a14f48a950b391ca384c9a28fc11f6a4296ae298652995014676988e51c264d1410485f320f6215c4758051214a3e9c986873109ca504cbf3987b216636542e8806b23c2582404850a59da62394709907b214a6216bd398849303214c8389273130162161048cc519824cf4a1486d2af4f214c4789071268a3f0429e85351cea5fd47d750a5894e014476988e51c26) (q (ReplayFast.packedGroup 6 0x455ac3dc2dd06b5533e3ae82caa44f14fc28850ef838643ba8cac667232a5162142c1932bee0c3c18382850452088cb55975321950a16afb819301ce5d9c1429227090a023ca6790ca856b4fdc4b942ad805a01ea002c2b5000a0ab2c3cc05130e73f9417c8dc496bb1ccc39685f096a32d443728b5cb0e3080c0fd8f54b0d71e2c3e7499792be265a153c2a700a1259e0f78966b0c750a4ae058558a4e4504b28584783de194ac0fc035309a5d7eb50938110aa5d7cc0f583ba84e517ca9e581f920a54f2339c5770ce54abe01492af2a155fa629d933cafbb1454b2e57d78436465abd7d65f10a651e2bd3c1bd2f4d32ce330803519655e9e88c88532ae14d1e0309698a0d74d1c835955eaf4317ac91b5799839a44e2bc6c6770bd65f5abb1c05b23d55d7e42988f120e23642baec65d28455d562ba93daae47007c0db570b812a0244034818286b30d6483056ed83f24a9a898d84d038a562a3d3c7890f3e54a489847a38f461c2c3d356e5871e0fd41ed52e588c209ac12050c388da4b9223ec451218511ee23e83b108f55aee2128324a22f14343cd473f8e7e445ca0656a980c24e6c838890309ca595ab4cd65728be4e6ab3dc071294a5dc40785083805a0be4841563f808613cc0358092ac3f0be402851dd83fa477224dc68109351fe63fd87f88413147410441a78a32069ab04c0312f3103ee12280faabc71df4bd055c580565b927cbc6671f2d48c6b669230a60b1a8498253fb81fe4feaaabc74b30c5547e2299854aa2b1474b105513806a5fa2a7dc0672e15537e1f794dea503070c9404887813a221a934c53b24d146ee01d91baa30f02748c3540580565012989d6052625300eb548c02a9c72184a65c8552c15530e0b48fa0a95703d40e194d8a9270be4014960b20d2215c004961ea8335064af488532925526e10d80df214551d62d58654a34317ac11891a0a8c701340c4857b24b9511683888f12c7d51060fd9410a86b00d49c7541789ea3acaa08c52700aa518cab553ff81ca078c02280a8a66301843eb853b0df21bcc19686af266114a627585290bba5e6439888530c465f72994c531013641c444f800b27354776a018661037605a48ee449b89364ca29ebc233083e5ad29d6c35504625aea9d4c49d2f294586032935b01b64582343c4e70d0d4de627b9208a6ab03548505141920a45044815345807a455a99dc02d05f201fa98ac4b71256181a982c2910d721a4a977d84b303d4b063dc96cf034d4ade17c951ea5274604038933aa4c74cac05c524b805e213447592b72a3941f6016907d2a3947ae29084eb28e9476e37990ff240547362b684c2a293139498651278a66505a883c04309ee023a877c0392bc52fd6009929297e72fcc5fa880918192fce3f887ff17e53f0e91382849f8311941914fb9901e3ee27dec7f70ffe1fc45fe4fb99012306a3fcc7ef0ff22fe27dac3c1090211948834faf806a4b0425d4fa78a3a492a7d0c1c927513d8e10592a720d6509a028c0511f691c4603f871127053c869eb88609da7198c3e48a612aae2b2273ac48d050d384e2f281db0c29365668d81cb27d624b40008cc590ba51da660c5ef27591cc60189315224a5e62309c1c721de45422bfc57f224e5042104c1df009202c20d3c7b926a9014610486131b2a069c79087310bca0144709921703be038c7d087032c523f0a028c6131b2a1cc49158fa7006a33047b181a71e4217941048cc500a2241442a80a122a206e48a48ed280a3184c6ca873124563e9c01a80511f7a33047b18661034e3c842f2975f0412151cbd7923d1f821bf47e1948f2c024be42af8ed30d2a4ffc8a84cc58f8a1cc2660c731034e3c8433e820928691cc60d38f210c2636540288fbd2ebe08247dc86590e624ac47d38cc11c2600d46628f632d5a30742af8faf2fce530ca554cc58412184c6ca873125623e9c6608e13006a069c79080ff031a00fc0288fbd1f7219642e994770396216484886050abe5bb2660c1a729f532fe10186590ba61814492892d20e2227405d836704b11cc60288fbd1f7219642e981a71e42184c6ca975f041233146608ed30e62384c01e988d23d618144929091121232fc7e0924b2ce23d8c27291cd1f4e5ebc29b91db283239d2925c1d126f147ae10481b903924de47b151cd8c2636549448cc50ada3304104921127ba4fb47d0870312023f0a65fc70127ba3e82398ced300a23ef47dc86592ebe0824b4381cd2272157c39884e528823e9a0d3c6131b2a01447de8209197e384c8e68fb9034e010c27b92b109863b4c4c3c55f2d0d069e0288fbd239a3ee432c8cbf1c26069c3ce81c50336184c6ca82091f4e530442988552232241473a9671130e1394bd78fc10d9e48f4ab796af0b2217c28e6ccbf1c26184c6ca8051239a3d8c0c9867d23d606e40e08ed3007e5d8c2bb98472952347c07e83ab21ca17d42ce85c8a3d747347b186131b2a48ac7d38cbf1c2601447de85dd27ce214c83691191cea037403280db1f424784769931503f2033429f986aa3c342ec0f39847086a5e328e6ccbf1c26184c6ca922b1f4e00d40288fbd0bba07f4aca896f01e64e5c7694cbf997e3d8c3098d95007a01447de82092aaa3ee405881ef1da66234661c0f524ed32fe3098d95007a082498246138b02241442a86131c2600a490e91cd1ec6) (ReplayFast.packedGroup 6 0x109c21998b10b6a1fb4241881d0e12418c3d18b351676114c37094a28f4726244ba87390ee51c265918b25163e2c843c2989531ae1e7a172c7ed316210cc2138435173229fc1728b2316422bb43d194de85cb120c21382e50e112a1ea8f8afc8e1329fc5cc881d0fda16d4c588433086a1c2457c8af715e62bf457d873d150d1c2653f881d0fda16d4c588433086a1c24c4a8b2917362caa384c7092c7625c44b9898f125e1e8459b8b3d0dc2114cc354709966a2ce45438b3a8d6f113c206445786d60fbc597897112f2251c45988ab12be115c5ea83bb17d60b5437086b706021c2427585bf17c9115e1b586e505a6115c19c4b45886a114c3c5840f27b253743e7819b0c3e62cc5a883bb0dc22d6a53fcb4531aa0dac2418493084e19ec6698a7e968f1e2c467898f081e4f64a6e8b4716a92e6e3f683ef171b1ce4c5a87a0968b2e6440e87ed0b6a62c42138435168a2e345c88b73171e114c39c95330dc21b945c583bb16d52e66c6a848309266284219842707ee0af433d8bb9010e2e625a2d8b1084e10d45a24b99863a634cbb98cbd19a60c9c6254b75a7b253745a3c19b0c3e62ca5a2c81d0fda19d45ba8b990336067cc598b45298e2d1a5bacb7716ea1d0c3b987a3ac5a1e8a5cccb9917362e7439e878931ae529a5ccd3d90f16234c46b8975131a529c5cc873d0ee563563f682790b6a62c4c508433084e10d4c6a96250cf6636499098ee97631d0c5d858ef96122c0c5858b0115d21cf4c6d963ab1b30fdcc6a98a121a210cc9bb58d592ce19ecc6a5645ac8a1ab2c6ac3a7024a04a424983f731aa63640c6831113460b6ac6ac3a7092609e40c680f131a962c6c5898ed884e0c82c74c4630fcd62c621a876931d20494c75812907ee52c622f98b1296163ae28386d4b1d3628421383f731cf47d486858e586d63f9240dc4631036127a6edc9531bb637e46f381bb1c0937ce3ca908a9bc337cc71381c31bc1223e0a58623111d638e311819f08a2052c447c2131122223c48e88d10b121c4c207547588c2118c2419474b1c31424282846108c61952c6fc52709da51c26f7c47f1fdd376e6ed8def1bb9376e0e481bf1bb50c7601e80a885cb1db41dd977305ca0c72c6ec5651605636eb1687a097631e84a5387851761636604383790629633e1938050a98f1ce43c487a11312260c4ba88cf298e5562abdc789081e54a43d04a8788a61b84a994a7fb1a65dca3f9ca87151a29fc54487f3319e2a3c4c186212af5635e4c489750ee56356c3c8a68b1a314d427c4ba197420eec5e54bb9b1a60c42583cb07177263445e34bb98c0217fc5dc4ac1b1aa2b042ff85fb15e563565c78b930bfa2bea3f9c8030fe62f4298eca3719824c72c69c29306452b065608af4b1a317f45df58cf951a29fc54587390f4163362878024a5cb118497280dd093d632e01e9554b1935bfc71558c788be0c82875c42723e9297ebb38a5e9a5b43ac6968dfb03963c62c62c20b29d534b6c6390ea991f055c08485550b89297e3b4876f14be323c69698bfb18a62faa3ad4750d05473e8e78ec2b18f06fc0e28e08b14310d43684f09956a62826f6cf09038a070c6f64f099c92070478458c5b182630c0cf8a4f1006295ac61ca9d10062a62c60ca6110062992c5fca551536067c53158bd949e200c52a58bb8a0e1b5ac5cc515099162de2aa8582881f114420758b5931225d43ba4089811209dc07858a794961cf452a525f8a2a497a4cbc9970e09625639e8743167155ee4c794dc86bf0d7cabd4b2f87de5562572cb3915ca2bec59798951655627e32e86591ecd2e260c68310956b06e455a989e95832e243008b9294cf1414284865094bf629c5608a670c42297a560c6230c4a2b02c59c26508c208f2c58c45f05ce5dcab9dc0750a6e5ceac57c80121e94d1ec5598ad30ca3ddc800900f268e3fdac56ce091c7e392c9a38e34b15703746eb98651d1955ee169957a9afb046c6be58a98c5205dac53cac9157618a453058a59a8e13b471f58a3af9e137429b8b7eaf671da43b58826a1eb2ce43fb8b3c95cf5b745738ff709d64002598c76b08c65dca17ec3ef21ea0bf21ddc45f0eda0ba4bb941af877606ba596c2e505d60b7a573d6dd1b552b8e01497b2956b18042ff8ab495c32b845718b2d0c522cca571c6250c462cc2570cae315c2188457358a1b13e293c2fd8a4ab13f295c55c85fd158d62560a583ef123159ce3719318960f2c1c58585fb16050b7e094967285b70b7c16d581d89ca6072853c0d7214d14a62949894b03f0714c0f589d832613dc04a524580d6064c92247318bba1cc2c4dc5d30cb26212b22d6450985626628286f6a84307ec88c9420848f00a41234cc5998a24b245ac2030ba6149c3338861126222d405d429b8092146c14d589784161cc2c4ac4eb227150662989418a98b026c838889f016e1744a6255e584065792c49d07327354d3601a934d273547ae36d95a69103148401784e900b654f48f589051206241c47488f1109a12d4a64807f0ac2051c1f688810b114d3e017934f2321479ea3c81cb23cd583628d960d002a484a056c03d01aa02b2c48c203224d623e29388e711d641c44788907284e559c3118546b11b436437a5659acb20c92c45c34106410b6e16d8024b10f1de452a416f8a6a565c278816eb10b1594a11587f8372))) (q (ReplayFast.packedGroup 6 0x62840d982bb06450cae7b5989f1ed10ca601a912b09750c76c6693c30956129c28386190b050b9616082bb0eb60e3c9e198cd05c90bf652a880d149d0b963cd91be85471dac52f41b387ee62840c690d0824b10d413c83f705ca049461196cf1a0a109ca3a849f06e60c82092c42707ee0494c7398a0824b049413c8427086a06cc04f82a2859f487c85a41b3824a0b9413c98a10866109c21a83f7059e43442d5819905820bf40d98e0885fb0c7407195550162127cc708682836737a499081bb0cde37ec97281b2859f259c151d6cf146e308c6964125824a0a8c21998b107ee09e417286e514a90a8ec5884330b6a109c21a832905462bec576880131ae262a151c435086662c42da832907ee0b94092842705462c8c16798af167a58ec3c58970859f09e422f849f0b56115c867861f15c90a8e21a8433316209e42da83f705ca117c24f842705460cec59842a3865262bcb1d870912e624bc4c541258866049457582a30b7e2c42151c43508662c6c2138b0f0f1262c458c873904f20b941fb82fd12e2233c151835d093e111c20642a384f216d42198b1331622c6421a8b1b0e720bf44b9892f220625c485f8427161e1e2417283f7054643dc03b81990b56042c58a85490ad213a44ac8adf0f3e115c3f78b1c854710d42198b1b059e0b545988b17163a1db43f78def2ee5049609282e50b6a62c42198427086a0fdc1514329b12a1ce459542a384f20a8c24f846306c63fbcc5790f50fe22cea151c35d08fe0a8c59c8b2316562becc4a82d3065225c417e4329889e233c45986b72a3e0ce43c1860116790a8e3b98b29138e27145908af9312a1e2422790c505a6235446b88b91162263419c832906561e9437386df054617e444f92bc8ee720043b98aed218a54a44c54773a9be1ce44b8897912e6233c4af892f218a2004384879f0e0a1e0c300c6d90fc904961728279316210cc213843507ee04945848b0b16022ba43b083ef147e1b9457f8a7f0c0225c2372c45f06ee127a300c98f0712452c22782d3161a230c2d58457160a052c56e445391a625d417ec3ef0eed049617285b53162109c09282fd08a62d8c5de8ba929be1ce440098da88a70fdc21398b104f216d4172812505fa62843a1845308c62cc42d5849f059e0d7422b860110021b94a6f83ef12f225cc4559103125e0bfc3d082971756434408595768dcb2d7cabd8b3e8c031d0cc588427175a1e245a6840f0907235c4c687a488af118c13c863f25ca1f9cc598cc10331114e3a198b1084e115c5d68bd10fe2114ca9986e50dc22e8222bc801176226244c18975119e263ca6f8b6916be1e145ba840f167d04962da98b1084e10d45b38bcf177e2ebc1f7873d024a2f4c3fb8a8712e21dd2092c43504f216d45df98b1179e1cf41f789e105ca0fdc3b58463166216ac24f82cf17860d7487b877700ee25c40cc85bf128e04a40928b2d176e52c45e6887f17450bf62f982790c022d8c5de8ba929be20043c48971119e263c2078b4b16ea2f0431f868285cb09e42da98b1084e1fb4249881d05ca1e8c17e86010ee6115c3b6848316c62f045de8ba91776537c22986e12c6625c2241c601084e10d45798c9915ee0724b678c81146e319222bc77305ca1e8c17e8601103a120c24987ed04f216d4c5884272ee60b3c4cd807715962bcc57b845716e62f9ca6f83ef21f9115e3d387391816115c9ec8c0511a20eec4c9914b17ad1e9e3c4879f0f4e262422989751816537c5c84af7837e07140e18e0112ce3afa579c36b06c62e445b98b6b077658d43708b8a95972d8c5e08bbd29be1e1439c82b49337120cbb98435103a124c3b982e50f460bf430082790b6a10cc1fb819902520494c7594b1165a1bd44cd8b63173e2f041b286e51fd9266e300899b06d60d8c5b5499b9eda072c8ab8e1e8ee7124cc50843507ee0af4b128129024a1dcc18898eb05b51dcec50818d2c49115e22986e127b2266ca5142fd903a120c3f685b5084e10d41fb838f05fa2fa46068457171e418c60386e12c69115e21a85b50fda1e8c17e842717d220746068b4712e262c4b1c8c0885fb20743f698b1084e10d417e8baf17da2fbc3b9845716ed1dce21a842705fa27d424998a107ee0af4b128129024a0b6c5c442fd903a120c3f68279316262843ad84351596306c39e8af32ee61dbc3b68727181e30642a4877312e6440c17e810b074e15a425786ac85fb62c421a8c1b17a662841fb90d12c4a066414b8b9d00ee0dac16a82fc95e7109cc694acb8f46207424184930fda2a1c4b89635316210d437286e115962cbc5ed83bb182d2b2ec50843507ee2bcc5ec8b97057a0b74188808715952bce1c783bb20c62dba543c8cf131e2d123d1c7a3086a109c21998b10b6a1fb440e870913162ce45958b3d312a1e2c4b887728f171e2c22988cf131e1adc3e78b1b0dc20eec59b498b8f121e7cc4a873916511e8e21a8427086662c42da87ed103a1c244c48983131625d4467895f0f4629fc579878929be1adc58c83bb150d2bce3f685b5316210cc21a8b39165e2caa543c36b29be2cd459d86e10e0929fe58494df16151e8e4c1898f071e0fdc21a8427086662c42da87ed0906207438487a315f62cf483184530f161f3c3708b368f47260c4678435084e10ccc5885b50fda20743848a871306263c1c783f7086a) (q (ReplayFast.packedGroup 6 0x174c32e81f91652225c8d288ff121218b4a2c8aa90b0a1394ab78e3496531e143a1865d03f2096422687f51327528c9fb8992964b1a4436184ad00492c8e7258e091c7e199c29181f90ba62c8448188ff2df92c8629f8e3f1c96148c2578e0903f2313c629945909ca6324c52956f116603742c285971c3e06cc38189311ca2249c4b496df047a0f6c6f480ff03b219fa36ec5d30a4e026c33388b529ca1b7c36e80bb2c2a18c258fcdfb2dc237a242fc85f2a392c7628c86d4963741147a7936b1e092c663b7975294bf19642e98523069614fc52f863103f2034c02984d3289a59c252fc93314bd2c5e3dd83a72b992c56113828096270e9cbdd985c96231a54ac84b0f91ae571a586c5732ee92c2e27a86b92bd920165638ac5100a2a823e1c49524b11ec696c94731ce915aea9887c30ad61ec2584c76f0eda136a0e0c1cd03823d3a582c1c1184607347a74b018ae61f14bba46178f8a185a57fc32729252bf66098c15100a2fea57dc3c50782090257cc4010806173257bc6cd0a21186ebbf88cd0a32347c993861a8aff0134289857e95e750a4bf44aed8bda571a575c50715cb2b7436a473f87ca1cfa56fc7a90f6646fa56ec7af0f8246fa565c293069a0c7a55fc4ed14824b7a55ec51d0dae4ddc21891f49573035ca284ab7808a075c8ab4aa98a4213aca2c4a9d83ba194a4cac3cf07820c624c7d0b906ea5c3a3e7c6d50da61e7434a93148e1b263c4b887750e161c344ca87ce931f263c85f87cf0e26162a54dc1d3183d2a6698293390e6d2a5e29380b728be594254ac8ed11d6424448396690c052a1e477885111ce41c4c074a7f8aca181449488eb25a6496a532c9272149298e27b82858cee0a12530c6590ba655d252fc9092ce1297629d933f11cd296e193913c94b318c452bc32d149b1f1c37c4a4989d64c3a522c3552cf5290602a8527005e13b4b2d4a3b89da59c44789736946f147428849e1882e10ea4e3c9572abd271616e88b90631266e2f487d5222e19424ccc4a300c24a024c6d0993091262e18f8321052a106c9634983a4a2478c92d497f82ba53ea4afd12920e9235e20d91f48ae30c9c46b85710d5201422b8cf7700a247d420498210d2a32b47c295ab08363c64ae3857127ce4e0442984ed20da36148f28991282a03cc84b8f928ae33c6404f81c11a5a3b1c080804b03e60e9c2b8813a91af0c9c46b805092a7106419182952639235e9a5809f06ba42e41478c9523ea56ac4a981f711ae0b14165804112be10ac04f835d01e20db4523495f85ba569422248d7813e4d2c64a95ab03ee08bc78c91f5217211944a9982106ba0e7c21784273176235c0788a4706d257ec51e48d7a3ea1024147804112be3dcc76088d7224a58224afd3e710a641b47c688d7a4a24b1462f80f32a990b8e171835a91ab616411e48cf805e49f4a8e48b987820d6a459c0750d7a137a458c70126325a4a447c51d015921fe02a951d10be4222436c06b09ea41e2405c3ed116d200ea8080cc8fe75b3ca5e47d18f5e1cda3d3c09b2fa91e9602590808f1720443c547a387fe44523d0c46324051e2e1f5825321f655623c4c46b25491dceaab90e1293d1d8602182db22e918a62f4864a88b318a422c98a90fa224844cc47098272013402586ac8dcf1d441fc83ac82bb05748ef46b78286093ca4f4601828e05ca2a4c1470a9204542c590e302e517e688286d489070e9c09c4457893a4962229c4e92b4d113e07a93b28867174c32c92be881f1f5c206c67522f1102e0de81fb14750eee2db85b110610d7e0db81f686774f94c0e886c863b3ef47dc8c008547036484d4277a0ce4642132cb7d24021fd4402880b182506ce32e8c20833f41c4939412b871e0e54846412987220e3c24a843e824b01548b240a98cca19a47b8408987ee62c409281b3015209dc0cc812b02520c743b785c512ce0222094c0a906ee63b2054c2a303660494c588433086a0fdc0cf8199025602a42498f09063a1dac6518d251a0619ac5628ac70fde2b22054c43303660fdc0cf8199025202a41d3812b05460494c588427086a3c24132831d884e634cc63977284cb1dbc3b58cd3189632f419387f2833f628421983f7033e5754054812921a1067e13282a3024a62c4c5083f7031243440cf85a52c4a12542198427086a0c7419d98bf086a109c21984952c4a0c7419d8f0906be2b3454e8a7915722994228840b07de1cf4b3e877686bf0d7cc6188030e721e24208845314e90d7e54d8ab70f1210443a1848286773c246f695ab1ea50c7619d98bd14ad067ec5083f70312434414b9625092a099412282a3024a62c42198427086a067c52b8a55148a28f45268a3b147e1ce43b083ef0712052c228877706be25c452088c307760b54529419f833e2a6454d8a9d152e296cc6185ff0c4637b47a991c92091067e0cf8a6114b2298c53298c107de17fc5c6419f833e1144206888f063a2b1a206cabf063b1e2420742a383660494c5898a10eb610cc213843507ee185c4bf812b05760b040cc85b90b4a09dc1328481092a5e4c647831d2f26091430b8573071e0a8c0398ae70819103e0cf840f11a625d42278ac5158e537c53a444f88a2223c5398abd157e0fbc223c8030ef1103654a8aa915562974c718a4886773c245258a3d14ae629c52a8a450f4258b459741b3884e) (ReplayFast.packedGroup 6 0x584cab1422b989e314c0f382171c8e0704b9c95c70d5238ac71f94151c6a1a541158dd70a5a38240c6804b18a6313cb288667120a240c8a0983b11d241c44788dfb03f212cc83a95672a1603fcb5a855f065a161435781392372108ca7d82bd059e0f6a115ce090bd21e0ca0a8e350c3e06340858c51189a14f471f852129c22414481888511d223c425b84b30002000c26884d30b0a08ac0fc814b0caa25943ee86b11c9d08aead98b1e83cf1aa471586951c964c6c72381c103ce08ac2af84b311d6241c3078e091c7e148ca2c460f81ba387c6298c4f0c1d08ae0f380dd1c3e392c98d8e4703821aa47158c53189e1a84353822b0c1f0ed4b908e3e8457063434a8e091c7e3334001860f0a46516471a89050e0e221415e822a8c1f1a54666800329c2241444283a704571c2409b80ff03724f046fd41e79bae392c0c686a90c1e08ac72381e72f8508ae71f86a9031a012c7158695038219641158e353076623c10584b32f6237ea115c70700d613d460e830b060a37ec1158e1e8c1f1d0c03584f52741079e6278c53042e0634353804b0d4215dc30d81e7119a580435487ad0c1e46fcae385f502021c249e180650e86375a10bc5770a325ce4b1593da83831aa40e094153191070627286a91c96070410b92791bae38fcc648e1f0e0e01ac60e83051bf608ae105822b09c2137429b92dc845719642988c53189e16142cb859118425c54ae3893710ce449c05d8e4f065a14dc3ef86f88383392c35484e5031a012c70481c105720af418683050456375c3c88053274108ae2728c4f00ca38fcc6484a92ade61240ae906325ba08ac1ac47918cba174c025810b273621844938885163e06fc8d593c083831394863801b2ba5041e1ca81072b8d06c63dd8a9109ca1f140258047004e1aa43ce81b11c8e37a47158e510aca2bb45a28e4a83632a4427287c50096011c01380130d521a545ad8b35130206e49908a9520123c1469084b70382239c3c881b1043e41c40fc821b208a593c7504a95808e012c3e293210d52009c009879d0d2a07340e28ebb2d1a2a545a5498195221394354804700961f145ad8b350082005c366879d0d2a4e048048ce71dd2405c83d898110b22ce48488511295e22b4ae385e7201d2d6e54884e50f8a012c02080270d521e746e28dab1ad637442b28aed168a372a4c0c6a919c633946708a9109ca009c14b879d1d1a028442c8981212240544568b5b201d2bb62e9865b2b451e463c88aec96d33c0c32d8efc968b1aa40208a91304213e400885350b262d1427148bf838222fc7734b6398963104ba08c3e96bf18b486e86f295231f1402580470d521a545488b54969740d477f9001207607342b285d316952d5671f90351dfe4dc48004a918f8a2a440258041008e009c00880130d521a54c108b55168a2d6c5af8b6316d237a47158e4f24b621d427688e71c122ab4380907111e2387c46580df1c6a5fd46eb4b6996be2d8c5b48ee9202a41ec42a88cb1fee2b9cc2594130e023ddc74694831f992da6276937127024c840e2968d1d752d8e8048e471e0a13b49c081b92642474c0e04b558f3a2d7c54a9009208a13b429184b711d6241c2a387bb0cbe413254acb551bd238ac725856524b613b432c8a9496ab2d8c8078b551dd12d8e2769371096e44fc7854b5f9b8a351c6d593711ad52d6e5488b4516a12d560e6843296a314ec3794b4dad0a18225a5d4ef24b52d1e00880130b22157428684dc968b1db400b86a10d9a592428894af0bce571a59dcb3b17921fdc5e24b3f8aba571a2e2c7690b892cf6742810d1d192cee3fe880d17a12ce629c84f8966f16b42ae4a7b94d20d9453d4a91b0422a4402080170d421aa43668753166e1eec86c9636966f1dac6f998d10a212a465488b37218642e259bd8210d9a2a443c7876b0582010415f86a10d521d4cae38b3b16792a463c786a10d9a1d4c54887e10fae608459b4a918f1e1dac1608041057e011c00886a10d522cfc3dd90bd0792118c236918b2b8e0df459c80eb15212cfe40a90d5078242f2548ca7115062a448798aae967b2cf43dd9104967b010402382970f761e3c0088b3731d20f04237846d06b243541be80eb15222abcc1f8a9e96772b9c008853709ba155c91e4b3989ca0f3c3f086c115ce16642704b37a93a005c3b587e51be6526259acd1d18e6313c9868ce28d872bcc28a84c485d701ac17586c2966313dc0218b290a2a065c2b692110a1a4fb421297232d752cbec499150965b0a3cb08477780ce5c72230c3f122021dda068c46108be03423bbc73d0eed2cae16c9672904320843d14b2390120dbc23b4b218d0243921e8c2a107a1264e16a8300921713dc8ba489d80e6138a2c6c767077a24842c648999d722c146fc47a1a712034a31ac6350f411d863b682e907b51d0ec6498ac8c5b1bcc17486f88457382472585230ba619740fc822b0c5a18c44988933124e2424961855f164118b611580dd1c3e3824725865d03f21f1c3168899120a0964b798b2108e239443dd88290b6620b2115c5f3189e314c0dc93211a5a03fc33f822b00ca2c8c71584a709ee06343b0462d9c12392c32e89270ba6181c3c292c30e86157c36c81f90c5a351c06e8e1f1642242c44e82592de611344c94b219c96148c704945916421394c138e2a96531454261462d8a46)))) (q (q (ReplayFast.packedGroup 6 0x27dc0448a0710262b944178ade849b022450382a70792608412643c994220a9c0448a070ffa0ad63dd8ae4849b20645ba8ae50e9a20345064089879228341268a110fee2b9415a83eb07e20f944fb89bb13ca208c2da8089141e280c0a9814f140a11644e442b5941a28443fb8ae507ce27dc4118a0f0e721e1415a877487cf283450887f70ef225f4420844d0fee11dc1b689dc849b0f24506824d07ce205cc7543e7803a2b9440789f706f209ec1fd90ec879309342018a29141e207c86a424d849a0a9e5148a0e84a7265ca51424d849a283400e8023103e2b945b78a110ffe27dc13d83ff0dca10ac192424d93a6008c00b824d141228a4507825315ca203c4fb8435054e2792129c7ed102e1cec508862512e22554505424d849a2b9451487f7141e28443a9982116e909364e987ed049a27dc411881d141e284439c94df0f0a25cc497879f141d09363f689d307de0dbc1268a0f102e2844226947d0ef1093623887ed0ee21e74a6f8b9b105225f442083e713e61e5c5ce89e507a2277200ec25315ca00744d798eb002e008431089a7134a11244079065136626842d9874d0b8226b45ba899d02720f2408a824d293a19dc62e4621b1d60e3c3ab8b750893094c57289af134e1ffc4da4253803a63ac3f688170f1618841f58449136a113423b88e112ea1e2c1298620889311243c54621803a63ac40f89b28a170e3c3ab873684a70fac3f68778803b008c00b801d004244b45928ae531d61ef4129444986da268a129c253152a63aa129d8eb10221edc40889af04a61124143982131d6143c2858b75136226d456f8621231a3292408c9b1164a2b923c5c9af134d094ec1080230042005c00e912d10222c9457289af134e267c12998eb0a1e12b4255850b22e62dd43b4918d136a26cc22686210f1632944d68189172e289a592c9af1026269a408c9af134e63ac3db874d15ca20444d94a27894e005c25580212216160a511c7fd0fee288a35fc7f7101a289a312c4ad09522c9435f46218c4218924d7cb7d31d5188630f8621172226ba4aac9470dc2255213cc27920fd189631289a0964b005c00e850b004212a43168b250de52e7625684ab071e4c8a5cdc7690ed620a25ccc3c52b192e4625584a902b616725c6c3f10ee92c8e1f883e913f9200e40180ce94630b7461a44498046005c00e8021134e44b412a899c80f328a403c8a3087cf0f9c2248b2296d713a49894b5b805e56021cdc3e307352d2e28e86d6961701acc514af18ffe3ee2575c035096d28b629b8b0a90370ffc40d49858cde2612515c0452dc520863a688208c6b207431a48b38a6e22ca514c79d31d5289600a9436943f13eca0e43918722470250cc4e915e127fe2738cfc8d675afc35949f58a6e47a24f7c82f2bfd2766017958693af14b499849cd8a1250aa4e0c4a128d918e631c956e832f13dc0cb47518a324b022edc1c92d2916ee29785da8a935f84820421d8b76087225fc759097d07560ea9232854b0a944eb89cf055227321c4c76930422baa164c20b1e3101e6572807905910c0613d849e85931fdc3f88a2c80f31f1c57282c9071216cc3a883010a9227bc5bb84a90b5216f42e08a1f141e270425883e31452585c87389d900f228aa180c38f060115263f88ae480f301e426685488ea31fc450c43898fe21ff451243018ed2143c3a891bf084e1e6a164c2c915ca1fc44ff42c995ca0b243e38b6a85932d2c5c68a3115ca12b425584a90592585c3a790e713b243245158b9107ce0dbc16a89f50eca16a42e083890892287c4e081471186229c18085bd16b50b265c68b7715ca28a45c885bd141e12c42d98a18854f0b2415348bb912622ea5a5cb4b15c92e5e25384ab0eba160a5b7c74d16de2dd25c8c809102628925c7ca0115c92e364048ae4952b008c54a4b1f8046005c3a98b1e96fb008c5be445f88be5ffa3b9c1430ee52e2e00b8021026616d409d49e9917e37824edc35b063d0a964ed82a1054a27a25adcb5b141d2e2623790bc96fb10ac1914b77894e338c6738aea96eb1dac3c791be96e7129c254808b09f12dbe1df8725222902a60548ffd0cd63dca500ca010ffe203c5174b6b8ffe20245184a0194021fdc4fe4b5b80f227025a5c80f101228b2572c5071a6a34dc5724b4584064e3259cd76b273a093c9534b35a0e223c4bfa4b1f8eae0b22576d03924ae40fa54ac43106452a462738035096a5494473836329b5260e273975f27cd26063a382f511e222c2294cb050a511e4682187838e0241523a1c53d23a11c266fb8de5038638ea30dd8212195183e28985732ad9159e0fc8a9a8a3f1064b918322859f1aa47158695038237a46118e4723ea56ac20489831bf508ae10f91c8842f012c1d381e50acd070662986a91c56313c34a81c11a8e00bc1158e09059e38fc25b8ccd11d6392c4839739042e571c72385e92ca251645548dd70a3e149471a8e4f0952164c3ee8af730c2192c1a586750847387c1d7c7031ca10b3e0e086a9314a38aa115c1890096314c62783a703ca04cc0808b0e83cf00bc27696188383314c627818d03ce5ce4a0a82172b8e38d472385e9038208ac33b935d1c7e375c29082cf0cca39441d78e1f26625c821d7c30b075d0b3e9ae8dd718a61aa47158c4f059e14ec727983b0e0207e470f968301ce3f0a167d35d1bae) (q (ReplayFast.packedGroup 6 0x1d0e01689051206241c474884d096e12d403f829d23451bc627584b7119e239c1778743267e1bc4c74837c8ee31ce435f8f7f0ee2145c01684eb30420a8c3de86d50da63e3473687632ce232b45798f928c47188ca6447bd8a2e1ede6548f988f57145c369477589d62cd448147718e7200b414b86bf06ba3dfc29084eb0a3a1eac36c86d50da61d4c34a86ad0d1a48b47c68e6d0ec6151cb3886650ee21dd23d5c739005a3dfc27587851cda3e647bb86fd166a3e6c473878f962212da3c5c09b0a42128c4828903120e23a483888f1109a41d4b498a1f0dd6227a3c2c6bf0c0318047cc4779813600b402d852109d6128c4828903120e41c4478884d20ea509cb4994c900fe0b6422a814b05f621a444d889112a21ad434488c529ca176410947759eea275c7bd4763802e016c2758903120e4cfc3a1884d0a1a14ecb20878f00fe0bbc3b14771805a016c29084eb096e459447388ef11d623c442889072d265324a45807e8ec70df440c98e88e73014411787388ebb2064a4e4757a85e1afa3a6c6592f311d0e02d907111e25514ba196928e733ddc39c86bf1efe0144704982b0c025fba39ec10d1c111cee11b87a08e731afc7bf851d0e7a1ce4028909f01b23ddc2758e6d0e863e6437e873a8e7b147435f8f7f0e7a427c06c84eb1eee39b401790b90da60cb434a895e8e871b4c34a84b714ba623c7c9473d9ec23d74290802f06ba016c27586d30d2a459425b88e711de23ac83888f110a2241cb4994c900fe59c4ab5814705aa1994a44811b2fea39a235fcf6d0d7e1c0c39dd8531f351ce6017802b2bfa3b0235fcf7f0e721afc7b68a491c111afe7b687390d7e3e3428a873b0e7a00a40158dff11b6377239ec5151efe148427580511c121aa497492090ae244ec8c892d70abe1c0c32b865910b24c842d086cf1f363e4c848934925511cee3808f988d7f1ce47bf86bf0e863db439d873c8e873db47bf873900b613ac70487431eed1cf602d84eb1ee638147b484ad0ae24d3c524873c8e8712b42b8934f0e7b214c99689812a490bd617a88b08e733dfc35f87391f1a3db439dc4eb07ce212442688f1120e1c0cb4996711f361abc7c987d716a11ce639c86bf00ee1cec7bf84eb00ee6084656805121424ddc97480ef0372157c1488a611f251cee00b851d3042328c7b090a126ee1aa497480ef169614fc91382910ada52bc0ee85f08e731afc7bf80770e7213e47c68f6d052e01dc18a84eb07ce0be4424884d14e223c4483870301de5a4cb388f9b0a7e1abca0d8f928e733e347b680170a3a01dcc108cad1eee0144850870301de1b4c7cd92270d2a27340f38f928dcb342c2af851d0ca61b5c0dc8d8c8dbb12dc59a88e68d7f3e64312c7011ed90f9600b85150da61b541a5853f245a489c57994af21ba4fb41ea83c3079e17b41f24621a8ae59c2165c5cf09561732148c01726ee4ba43548517009e1d0c5a592c708720a44165460182363dfa2e2cb7f2921170606e8d7d1b0d0e360e7964687170e2c1c688328a1f1d741fa83ac8a170b8486e4507841614c40e2938c895b15c4aa344ab8eb247ca254c5d912dd129e3fa87fb1599048e30f82031da5047e0918003023d11de030852d2762000c9c744598e925212224c81521790ffe00b95b687cf13ac84143e5847a1e821e4cd47039a35aa1cdc39b037a44ca1cdd1451e310e26279956e870f587c7f44379863e42e49a142b5805244d4c3342a7827616e4099424d83962d120f7c033271906d63b785c4826b080c36e4017802e2dda058c659307501e6290953d289a134a011c1ef1cb1008616e86f6803b46c411d4017b1d60a9c00b824d07ce0ad200bc0790b7a0e1c010838900f216fc00b85b1026a10d41268a0115ca0de428380b1071e195c272879d0a1e12b4255842f0f7a45cc0da801d0d2a1a046ed938116c5007600e8023002e0e6a1bcc4350eae0e3c25684ab0dce0eb450083c706f10e6e5b982c6871310e41c3c4a700f212a427c8079003a022c03b83890b7e09342de85b10b4e10dc1c389e313e2279c4f689cf136e2b643fd873d171a25e431288ab06de264c4f54387870e0f244b8897312f6436c41f839b07fe04541f243ff943626f44fc89d514261d8c2268b23028e230c16a862514290e6e1f28b2302e60e6c0a38a1287cb270c4df89b90ff60ad21cdc74b07350f261ff874b07922c8c08a83e5107a21e21e4c9c3137e0f244dc43ff942e0ffca0643e5889227f44dc89fb07ca1802224cad9089218044e183c9137d11265108a1d07931feca0643898792116403c8389049a112222cc7ab15c911262de8a00879360841c4824d07921eec5c743ff9436285c3fd89f887931da43a691be8713143c0108389085606d21c4c507002e007413d80b13042195c03c84e50f3a2b743e28b8b16c6376cb1186d286f345cc57242a5aff63842126c76b0f1e0f2403c801d16e660848df8b1f049a0a94028430183ca1b9a153c76930422b7203cc38900f102260ee915680f363ac3dd82a7003a2b9403c8a0107ce6084044837907f60c041e98adc81130a9c5728a01011201e43a984ad094e1ab487596bc87df0ccc01a936887cf288c35f8a2e811362ec25480892aa212a467d8adc854f0a9c28386d2879312b4255850a854f0224c75824d095233ea126c75316e90226c759821049a) (ReplayFast.packedGroup 6 0x3a9478598391ea9297e6908fe5209a3a847a786c330e24f2c82293a72de528de8048ee91d1a60e479c4a2f8fa61ea49fa4a2b8d8626cc62d8c773072324a503c0510b82259ca8a8a1f0cce281c5098a298e06374250fca1f1fc9281e6d08edf005a281a510c53b2a42422c2884a0782d25d8a119c1770b82281c1198e4f0b6b1c0470f423380a2148425185c1304214745108667145233747e684f725124ac4908855f0af215b476f869f2bd64fb40e480370b6a3a1403093eb1fd24a04797842506420c8c00f82932f5208cc1ad45b5a51213dc06a8065220e16d42d28ac294531c0428e80510a42128c80a92b11e2200dc4478eab00c24a048d88f58944314748048d2109ee4a2495892110ada3c149f68037111e3a848d8841b1e9e0c8c144929a940f01445038d471c3e284c7234a0780a2281c3338a211b4200b4bb18169144f259c76f4a2180a25cac509caa928ae0f9a4e8c701202905de29085c109ce284c36c89d100a200ec5108e1f1c8e60dc33394e1120a240c47488ff096e12d40bb8dd700ca289c5008e4a944f249c6f48e470cce314cc10817d0e06394433a91a10fae47146968dfb06ae17643bf94490c0d2886028803b09ce147451094e11447241447492de9443139c7f2888f1d420184b4c904513ae287e381904c943b259c72c49d19426139c25789d101e2387c0288d47062a13e417c8a7093a312bc2e0896700a213e44e8983729c235ac76f9757120d2746028831509ce128c6e298791fca3c1402d908513a229c442487030e8603bc478904d2cae14fcb4990450d5e506a50dc0ef286d284e5098a1780760142509ca130b8201445039837142e286c6f48a13031a00fc2e08051140e139ca70890511d212dc25a8a171436157c34a86672dde249c6968dfb0bb257843034a1b89ce538448288e9096e1a5c25a890311e241c4c1b85210946259c3808c6318c2223c729809b00c25a6402e90752a1630ccab34a179c9e60dc4b38f1082ef538448188f120e2139c0309699152e41d4a8581772acd28563808fe49427284c017803b0072357c4b38d409427139c2e08a070cce53844828903120e23a4478884d096e12d42b18a13142a36843808d4912ce5e6a50ac4e70b82538448288e9096a157c25b8907109a240c4788667306e148425197632d2642140b08a150db6283c70f8edf14563cba50ac5c129c2241c426908514163882509ca111b161c046cb4a1189ce016cbb1969300fe05b434282d526321c04a3f4a0f813a511a506c8d91189282e34a8a09ab8225344e94149829220ca503cfe50e02412a4f9c4f7008627ca502c53b136917062e08f7e9403174c1dc481f883a445a2e0c81f14021702501c7af0da9280627b80430a2a2ca490887590ada1a7c36a9821195a1f424fec7d3105927ee29d80a3267e214a4fcc41b064527de20d832093e715ec0c684c7012a2fd415e813893e313dc0c68bf522d527b619686af216527ae0fc832d24d1279e4db85f093cb4acc1ff4777a996014200bc0170eed278e00b8af693bb005c9514789802e1e224eac0172a09057600b815c93a7005c51b42db802e0b6a0a6c01702990b7e00b82de939f005c91349c9802e5d3a31dc0170c751e9600b87a49387005cb6d49bf802e46ca4dec01727a926ee00b95b89373005c8b349b7802e52ba4dac01723a126ce00b90869363005c9b149af802e454a4d3c01720bd144600b8510804b005c012497b838a3c621a8c41306a20c821ffc0172c4214fc91383552d160c8418f841b052a1a4439b86fb0bce0ffa2e0c5c11eed21a63e289ac8b8325ec273886930ca170235fcf971f21170627386bf0b8204342738c231b024c346ae8035245a0d2c29f86af0df21f1c52f8d8319a2573c6c48f192a7a44dcc26486992f621a44d349adaf162414a9e865721ad269e7bb8f6d0ae21c0c41c8b111f35269608295c693474cd442941b7820e06da2e0c4e70d7e170408649a1837229924cfc01700ca0a3c85c96e70f49267600b983c932f4cfc33289032a79264e273986492f725ec7044981803e03f4b9a497fa9de12ca4abc957261125ee40f803d286e25ec071881e92fb1ee47f7497b92f63db20bbc177065e247c88d497baa2a25e63818f9a92e313dc361495f80a2255601b9280925f102419048f78aca249c47486092872496a470d3351205236e35486e4919f159430248c38bb2196498488b194ca2182058c20b016122ae00b90b9051e5b9c1a795430f1225fa374c6e9118921a62738f76907f4a7c93242e3864611ac171429b802e145c91385e10bc64fb414d483d802e485c29f919b00ca00f49818735214260f411e83c502a24a1a411c5d30cb2181a40fc6bf1b09205e00b8047217247d41478abd018e030451b80250f3220462ad95c68ff7006c90947b7ace23e4a3c2c02d00b6128c481838b0e7b240c3bc88f10eca5a4a39cc76d2f811afe61186be8de323ccbe388f68d7f1bc439c8f7f0e7a1afc73686d90a4213ac6558ca71f1a1de42a396710cca3e4c4eb8f9a8d7f1cf435f8771a45a1d5e34892128e7b1afc7bf84eb0f0a1cf428a87b68e7b1cf47bb46f18ee21bc402495548de31dc400b851b0e7200b435f8f7f0eae1fec36a86d3307a614c3d686950de23dda3fdc02d09d63e6437e8b351eee3e6c3dec8e70f72579a3abc7571cd9))) (q (ReplayFast.packedGroup 6 0x16c5548907109a60cc4548de8973f170401188db1c8e2e7c71585c10046236c7239821306e314c6a38bab933e37a25cfc667052e28447154b9781ba371a46dcb9f0a7a14842e098210a3a236c5cb8bab17474ddc90492e90d5206e4272855f174646525cbd3551b55236e29e8b9717562aa448289270cce236a5d5c0471a424ba4354823f0ada15e4b9893010a212e5e6738b969753402c3808fc897471e745a54b9f8b822e843338b9e9743412c08d8a14973f4d5414b982114222e7661e8b97902e4282508d53d120e213448188f1120a23a4273802f122a56c425b856314212e360fc87c70c65250e3e293da83c317940f0491f9c5648ac6a3483d8bca26ba14dc0dd1c3d07860f094d483ff50bc72c40d58b820354afe81ff133a014414d8b8f300e2184442883d27ba58346b594031af120f60599555007a03bc9ef429b933a13ac016829b2bca05a477496a92ca90a6e8078f0b067608247aa41ff80c2139cb4c86d9133a01440ff866b30a6414206ac83d123e03545918b9c81ab60845be80d5187a0a6c6d5491f8b8257f448f899d16463964b068ea523ba399248fc051107a57f403b85c13042267448f80ef1d1a3a9472c90ab23ba077c732491f972e212447896930d5e267428d85210a7e273c48f85e50cc25484379829b0f8e3ce49858ee8923f34ac14d900e907b170402895fd123e139c28d899d3196250a06ac0d51079250e6b58d551b96273cb2b85e5120a35e44429402923f1b642f989170cd6198448f899d16462e34754491f8be61b6448b866100b6139c4ce891f10964dfc1f38edc923f00ec90d40239846008a36ec6fd1ba11a5e01d84e70db907fe27380612d3200ecc1d953d00f207fc482890311d241c447884b5096e41d4ab3869705b2250c48f86b4973b4f746aa4b9b8bbe14f42884b9780b613ac1f3937f1dbd2e461ec83d304725d9a5c7cdcb2456403a5c6c7b90a361b525c5cdcf24564052515c66b0cc2414a48bc02d00b613ac290976300f254f40b489051206241c51588e911e2213466695b1299201fc34c891696fb35549158e8c8f7f1efcbaa491580b613ac290802f2a7a01e4bb18905120605a447488f12b6212dc268874712292dde19684192bbd2d8e0c680ff03b245aa1a9c32106460d4c1a78b6296eb1064ade832301865c8a5b9c4e52e152d8e0c197d095bf018433384e715be00eca70983b00f25a64482890303fe23a483888f1096a41d4ab397112c79200e032880296a314ec4da8a2095bb1d943b384ce95a7157cb7c46e58a76548c8c6439189ce016c01797632d2601fc86084b6824b50fc127812482ef56c425b83e7288a2122011c5c102ee2b7401193dd072238ac021851501ba4f746eb80610cce1484c1084f725622ca46f493210abe514c6fd8ad30dc91d8ea46860a8dcb314ca13907503f20cb4598439181ba375c2e08667095e139cc1b983b268e6154100cde903f237ec0b6c5eb3009008e2e08add0cce05dc01180511a8e00b4275805b15525d8c481816102d223c46f496930d5e05b4715851525ae0804727922d1bae5a6499f853b1c9508062bd84eb0a422aa448188f12992161402d8c530236375ca2e94612d3207e46fd8e4b2d6a03fc1c8916a82db00b402d84eb1552241c426807f05e6240c47896930d5e41c4333976302ce05b46268c510a422b7c3728e4f223648b44a88dd70402226a372cc4d18a2046c3c58dd6804714742e086673042008c59186d30d2a014456f86e51b5630f46aa865315e606e46e585d31162601a372c51d0da61a540288adf0daa1d4c3ce982116462aa4372802d0ec62414329869f124e06e4592966d1d492b7e27394e1007633b2372c51d0daa2c8c275805b1552241c426937f15be00b43b189671ca9008e28e85c10cce1484c10805116a22d8c0118dcf1b5630f46aa865300c206e437284e520ba349c9dc869f0abe35ac96394531af21094190832d20ea2b4e36a8ad310c11b960308653187a199c290945930aa24144818d79124e41c447890752afe0cb42c286e5063e0c8434f801f084a4b1c1c8402396c6199c29084a309d6016c554802d2ec62414481890702d205b40b3892720e223c44269693299201fc3b282f316de194c0dc802301360804b4c838b27692dbe7468ee928c22adc79c4b6382360a8c80a4b518b82139ca70803b120a2d164748a06963f35acc2a8ab71af12b7e7388ecd30aa2adc78d4add82ee2b749ee8e4695bb05dc72385c10a3a2c7c369869516462b7c8048dc515ba3a82592c53b136e288256fc4e71b8a3a8456f943f024a093ca9e4b238a3a03649494b1f8a3a2bde90a904a95cb5a648224adf9b8a016c7508903120e41c442693cb26fe3d3c55b8f0495bb259c54e8f0515b30cec7a74a958abe4e4252fc2d9291128ae017805b09ce14844828903120e23a4478884d2b6212dca64969726fe1a64bf64a13966a2122503ca0b096d08ce28a89cf0ba22bcc4d995691a5a49520c5c17b07b6062cb3c41778a421704c108177046601445038e1f1c8e38ac50985151a8e010c27b92b1165237a4990855f1456375c0309453197e37ec4d98e4a9457314c27b851524221a941ff4a078a421704c10851d140e00f44b3951522ae02b40dc81dd146e13dc944855f14be28ac54a92c3124a2b0c8389806958739646618e64952b) (q (ReplayFast.packedGroup 6 0x2dc30a934b10c2218c2af869511d2213425c87031b5e4cec7d54a8783be48fa52ed6fb13d905de0bb973c946f27b408981df0bca02cc85591a901dd27b604f84cb024a4c1c51b84cb15ce27b251bc09f099627340924a07a7ba35b216bd07111e20b5a4f6d1b10225252e1228b448f6319f43d846e5a6de008a089cc23013e132c09289cd02261b9480448c995e61b4a372c6e5013e132c5d781248dcb23243728113013e132c092894b045e3ce24a5c5210946428407080d7045e36ac746805b00564a02479c6670b812326464809f0996049437281131f9a3cbc024852100a2252c4798e849297128c03089549193232404f84cb024a044c4a589cd8092257e0f491569297027c2658125260e027c26581251b563a3418a84f92c3e4dd2464c09f0996049498388c900a228dc6bc48c98dca018429084a312bd22464eb8d988f1b41c447890752a160cbc34486b512962322372c6e5022628441178ee88dcb027c2658125260e284476f86e50f1a1c0444848f381ae50da448ca111ad61c0c4488a11109223c4b4986af1cb23c44789853d283522461f380508f1b28447858a112ce2241c426878d00b635aa3c6ca111ad64cec02846e5813e132c0929307048a044cc108ba10dca28443808ede8dcb1b9401680508dcb28443c696712ac6195c3328f1114223c2c50486e515e627323c6c09b1206241c3c29071109a3b2c83a86cb86ca5472089c09f0996044c092468b88621b5a2c0cea101ba371216bd42720ea542cab3845505b2052c1099487112107fe47388f12d2600bc02d88ef10a201fc16a95490a4253240a38a41166a5222089d845175e07fc7a78ba303fe044c16b8ab91ce50b5e16b8ab91d010b5e0178b1f2109044e16b81130b02239c5208b351fc629747f34581805e281a089c0f5005e255cc47820b2b62044cc6f42d794223c120ffcba3005e016cc10852105ae0d7407281ff25e6239c47788eb11e2214448384d309a2552403f953d2ce2051c17782d50cca52245dc8b3528ca399ca418f5683ff0394508851d03fe00bc54392de88a321844798d9085af2e8c16b802f00b6114497988ef10a201fcb0f8f2e88a3284475d42d7805e016c29084a3013a1604979856501ea070cb65928f11ce23b447792d120da23c41c5887310a21a2c92884d309a250143c684510eca1b6c16b814702d6226c3654581848a16045de80d7175601dc25784cb2c3e0c54440c4f914e1160650880b111023b7c38089ed02ee16025deca111cb1255e030895697774f746b34bb9892243ba5d7c0e528a12eb64eb8fee9757284476f4ba395722e8c9838d5497472e8c9838d7897474c1c6e280610136128c5d0803901ea4bcc4739071106641d4144932a974328446b54b9da15e59c2508d5fd14212d16265809f00452cae4ce8fe8963f2d144254abd83a2474a554d159232528de504869507ce0be4424907120ea0cb41b1831f051241f250ec8e725e5078e022915703c6286a50ac49104f905de0178a4102ed2846265809f12ee04924f6c02f01362414481878511d241c447895b1096e41d4a8585631655273629d89d7267e3eac7f7884907cd23863c296708f57139c2758da88523589cb384125804623849bc85c10f56008c09282911c5653844819071233a4ccc6eb491588de1be2470c5c10f56008c092829111c201846a384eb15525a644818e4b20e223c483a89ed2d2523860118125052246746eb47ab804604941488e4687231bbc41442918a421704148839117461704148839101661484c10851d11c21eac27389152e1a28da48acce7008e22aa470c51d0b82199c03080b3052e60845738b1f2d32284436986d5201e1a9c3508b2491b717acbf247ab8a4223821c8c51d072208bc804439180c2139cb4c90451366275c7a7904d03f619acc1d42918a421704c108291174646742e098210522011c36c829718b63a34c1b83911cb222ac58f4391a9c2241c426890311e2241447484e70cce016c1c8802f2b625a4c25b807f0ac65cba148cea10f56145c29f8d21139e1aa497482911696154c4db970d0be11eae28e80ad052e14744e78dc51a42402448a866b0cc241344e69044824b236c01185210b8204943d58e471bae482427288e191c251623d5c02311b6049414b85c1059e391c7278e2b0cce1c0470f8a112bde351a092c1250d521eaa092c125142a17049bb8abd163e4f7450e8b6f8e023f3250ed3dd26ee139cc1b8a1d0e02615476f81d71e5d2c7e2e08dab1aaa2b9cc1b8b1e957b405475584e7306e615478881d71eb12856092904b1b8a4f7450a4125852e1704275805b024a199c5548a11120e2134c198b6e824b0a5c2e08ea12012147450892d302492836020828f165a5ba400b91fe91b7008c46d8abd141a2ec450685c1173a008c46d8abd175928362e08b9d0046236c55e9821141a314c6a38e2b306e2eaa506c02311b62af42e08b9d0cce0a5c29084a300ee13ac5548905120623a447894c90ece393c08d80f11742174c2c38c4d1c5613e45db95b113521d1c5064ba1942238a25cec02311b6391c55ec5c1174214845d18ba130422af49aa8b9c957b17043338297304213ac8508baf157a1a545db8ce7102d2ede0178ccc975f28448074b9f8832481246dc02311b62e7c5d78bb1a6f2351a5d7cb9f0b82008c46d8e47175b) (ReplayFast.packedGroup 6 0x403c0fc81b90bb2258432c92a70c0a03dc51c8461158914a649e8b8d23f50cc60f580e30a42014401983310a2648ac3038cd919ba3a146d0899d139e3fa42f285e30bc23cbc9f692070a523b7a303d22b0ae6144c019852114920c9c5be8c3d187226744e78b8f0bc617849f6955d09ca44ec32f84b9a5f23742198c0510066132c1988cd91fca3374742853f0a2a12e402184f719d2065c95886c30b823cbc76f8fe903fa12a225cc51519ba336429084cb1b4213aca3d85c109723b7c026857b25ae062492e8af31e5e3fa4c2691372ce112e6275852120f65e643a688530cca3fa44788fef0fae5a4c35786f28663014401384cb2c16214c42c906d21226084198804309ee12e42e085690a7e2ca49dc933d0abe4c842e8969f1a423c143618197208a500c7a745699d422ca49dc86670396157c72c86052d0e1744bf48ea4897313dc021982119d2316c750851516524ee4908855f0ada3964b4393ed1d4a1f7429d8677136650a473296ed0ca10cc6c108051149214846aa8dc50972139419844b980a2582c42a8905064e00cc89d96710cca372cb818dd0866314fc99e85d10a2a292461e960b10b2424401393b9079235ac1988dcb15e613042af9880866314fc99e85d12c16214c47f85210cb25a1c2af8b2900220ee217bc065140107ae07180270a42132c0118dd700a2387c7158ce91a8e13ac1f38849109a23c448394c90b0a04445808e46822313ac01396711c961c0c11394551ca1038e02880e300c2132c17b81111f9a2924b05885320e2509c0fc899d171e601c98481eb0b81044617b805101c601840598027099648ac07581111b4213ac595922b1b425a642e0966323c23cbc8358ede822348ac2658a492c16214c8389427133a2e3c1059807022235e217bc05101c6009c2658023123e387c71583e72cc621244ce8dfb20e2557c72542f1802a024a089c2f705e24d7a088d6630b81038e0718111022640247f280512c16214c838942703f2148403080b9065a0c9c0218d1d1a4213dc9dc8b310d862c6a089c11101c6044c7e682911fd2010c66e8cd912e10a4602184f727722ca408cc9871dbd044e08880e30a420464028960b0e06214c1489017201e19d408942918a420144b0588530e060c9cc10804320e2509c0fc806101720cb402880330136128c27b8291238a34dc361429189ee34ac9dc8b311e160a2c7aa41138fae044a145c5d9174a03d420496588233044407180610a42132c32c80512c1600cc19388532276141c83884e50172509cc03832d03f2170408c81eb95363ce208cc04330424ee4594855f2d0e31dc5988eba822f102414483248223009c70f80271c8e038c01398211c560444725804318a625c2088c0271c56010c28a8c5330421b6408884e5277248442618de90d3e4b1c7b18dfb075e17bc51741118cb2174c030809b0a42128c2a38291120a240c49388a120e223c405c94272a16559c1978331041a1e343b286890b0e1c2c38a87870d6a180c303894912a2440c486889b0ad21a6c08b8119022220cc14582f706c60012089c06120e223c405c89eb284d038e0718da101c6371408980e3099607ac381981715cd082628a962083d707acb388703041200cc19389fb1b9508264488d9283d71ddc48241138156038e030809b0db2148425184eb01c600a408981b9243a4f24957938d10a6215c3b282d520e223c41c5884d0172532403e845506ca052c405411381c6009c05980eb0db2044c7f28a4900a1069e1b292fa822700a427580610a42132cc2585c10226069cb3885470cae19949128fef10aa613416b884900fa1254ace41a7b09600a427580610136148425189051206241c3c2885520e20e2c4268cb50c39044e265984b0b8200a427580610a42044c0d385470cae489442a984d23220b5c1b592ce834f24144838855109a46441b5917e822759c432c8903227641c41b180b881c713ac36c80270a42132c011824501c6383470d8c43188a1de42a396710cca2eb470e40e3804e391c2658023048a1b6402884eb00c2026c29084a3256e00b417c878510962124a9c967120e223c416b80b92b4e53241038a0f065e1a243c686b50e265d2c4a740d5a58e1302055cd47004f132c4f6851b004e02ac06a8047213e5bd40718ae70225035604f84cb01aa27b404f84cb03d6008a06ac023004e48a44f640ab93da0124b7a98890225009e4f6809f0996009c90c86e4804f009c27384eb1b561394b2a89ec804f044c26580270b8229744a54027804e035408980ab1d0903564f6811303be146c8e180d50226027c265802313da132c055820881ab27b408981df0a36470c4f684cb034e486406a41a793da044c26581a7015603520d3c1a7004e28444f6851b022617940ef96290972027c26580230cfa18542af87031d22356473c80392a0e12d225cc7031cb9069e4f6922b13da044c0ef90ab0bca146c0d389cf01dd069e4f68a870225009e4f6811303be4d144f6811303be4ddc04f84cb004628dc4f681130bca146c0d3806103be14848ab922122b2009c85881f904d202dc30a88610abe23a425a8fcc8413077c2f289d322b2025c2a041a793da044c0ef93450412044c4f680610a4202cc0ef851b034e03bc0574209822608244f641a783be17940d392190a364ddc8ab922122b2009c85881f904d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41ec0dc89f118ee186c20a8eba88b713dc0c980e70086023c029852110a641c4a1381f924de131c22d4411a70e1b6a088c0e30d12132c2e0835d304200cc05188530822044423d8c3d0ef2372c28a96211ba21bf44648dce8ef341c483a80610066026428396651af21b7cb588dce88f700cc051885320e2509c0fc80613042148427b80e703260a1493797d1098e116c695968f0db5116e27b95f70326141c23d845a898f064c07381b9142911ee2e9865909ee2164848885311fe10cc30287f10abe18ac26385852c2e172a22dc19301ce13dc5fa8d371eb6105436d44118066028c42a8857109a214c47880e30d12132c2e0835d3042026429084a30e161ddc38984eb00b64cb4ad394c900fa44ec1c582fb05e61d940a38665291205dc37186e10bae17642ea82118b12246c49188d11082225444d841108f6084422d477790aa241401980272ce21394275851527721b5438ac3c90f3a10ca389cd552906372a385d82101ba010c27b80e70326316c83786e5afa25a3a344c4cb0b8260840198d210d121454b10904d270e1b6c6e284eb0dca4114b6386d315e6412a372c0610a42197c2a389051206215483880a1284e4c240dc81f9183e3d3a36dd8212fed1a26a7b8ea0840f40240198521040e072ca3b984b10a636ac83880dd1d1a01849c7938d300e41d479c81f9201e17ac5bb420780660d7429084cb0b821244a7b8e8d00c21a2479c81c5309a141c9c6885310aa403c0fc820720e223c4482867723ee41d45738dab0a8e4abc59a95670d5f199452f468999ce2a6cbde81f91dd207349c6411189d6044230ed3c9059a071416b88488c2b13ac04c85210946504c42a80a10bee231436f86db20ea447cad344d381321dd43c244cf83f217ac28f4499a45607846bc44219d5a1bf475541eb88420c82088c0610066026425180a315c64cb44298b3505f60bcc83888f1071641d4a13950b08aa050c3b288b681c7009c08880e31c3d05de251861481c701440bb811101c6132c0f5417782ee038c03184e7022212bc29084cb19b613e46d086f1299216141488fe5261a3b7c50c89ff031259c432b85c71fd2157ca3796a107cf071479741778222038c2738027099605dc030898305220f9c1cd85c115be5a640e38fe3118e3b6a1f3c0e3022205dc1488cd909ce33747f2930d303e3b7c79789532d5a1d543f941778222038c265817703d71704b0282911fc905de08880e309ce12bc59e935d1fd20a447f2930d2ce23b7c482885511d25304ad78c371e5d044602884cb0932008c07184e7004e00ec3808703099e393c6a38e5107ce07ac0bb884b109a16146eb88e9120e12dc34a92f90222391a0bbc4e70a4205dc1f344cf8e061c04071803b09ce132c24c8023004e393c72893591bae275c725988f096a12dc2af869525f202c672380b125e637ecb568de88933126402842f5aa8e215c426885311e2139ca9288390e8e0bd4bc344998932133c380852101c6139cc1084af09962924b05832710aa44f4a928687120a195c2af87031b9e13e461e8d551b8a3744a70930d2ce217046b58dcb031205f48e285cf0efe0d5a267c70101c61264028852109ce132cb05832710a6215c42a913d0d0e41b447888eb120a1c0c26785c10cce595c8258ea1209a5c0c82244cf89ce54942af86870a4244f426993590cae139c2908ea11d5a4bcc32c8e591d4a5ab429d87d71cca133c37944d39d56412c9ae8659209d133e35784d3099e001c2c289610bc307e4327449981c60a46273886881c7009c2f08e1f0bc2038c7f685e10d120a4430e84cb1b423f94c2585150b82126476f857b03120794c0486d4893313ac04c8521094641ec3a688531fd223c459a95a71d0a1b6c29e8499113d0a4614880508d37613479742918066187402186890bc2336426584f70522170466e8fe528ee072c33388590dfa145459490911fde48442af856d25865be430593ed1fd23cbc3ce87d5103e61b2148c61d09ee00cc02186890bc233642908ce919ba3f94742806105223fa428a93b9165219dc9088edf0ada073483d93ed271a214c0fc907120da41d437e832d1fde2cc43d4899b30fa3cba344c6e50d12187428985e119b2132c2b9869b0b8233747f48da127b652fc76f92072e725252372c05109961a6c2e080332c9a1984344861d0bc215cc6d08f2f297e5d8c76f8161009a4e8a34dcb010c391a26915861d8bc23f3230ac89f11e247aa2f0c7010bc106060ca81812419178607190150e0217840288a4901c618545c5904a8c2b29246e7960b10a641b438190550a2a010c6988d3309ee4ac459492111e22157c2b693ed2d0e1ea482794290faa1e6c2049251084a3d62303c0271c9d178607180272e4111869568d0086632154a3b42f7aa96010cb3884e522c22ca4c3785c083d714841f392ad2991038e0718521099607ac19880511f9a3a34524960b064e14fc42988ff05ee402423085c10bc2267480745e18a7e198438190170a324be44e78b5f0ba217943e393931e7111866d597d726ba465c06d8f39171e07e48f091fd1dd10bde1988fcd01c63a34381901705ee5c0c80742f783d60cc47e680512c16148426580e31d1a2924429906d10b24244381901708c2170433388ff05ee36aa230cdab0a7e339c671935b2fae064c9ae919701b61a043bf849b1e72) (q (ReplayFast.packedGroup 6 0x339c1da8e8c89a302ac00784e726b2316c750930d047e3962167c0ab059e412cb029014859f003c167919d1d190b3e055800f2c0a46747504125859e57ba055c0ab001e009c167934a815702ac12284cb0249132690485b125d1131e471800e88f74b1c3ee8628815711ec00788e3015511ee0138e1f08f6003c01382cf25f20eba25cc6592f7d11ee01384b908f6391c0138e1f015613ac007802721720cb483a907112061c0cb388e5113ae392a25cc0271c3e009c25c847b1c8e009c26398210156003c3818c531a8e38ac72889d71c96623c979823f1bd1131e26598c88973009c5d8800e88f7009c6eb80ab233a003a22dc57b2eb10bae28582eb121511463d78444847f010445541ff8abe171a055c60708b602aa087c6a92bdd02ae22884cb0b82003c01380ab09d631346eb8e47021e08fc1678c511c5600bc3c5951d2ce21bf40ff828f05de4bcc163804b1bd108fe62998210a2a013c35492e9047e5cc496386d70f2647d2055c0ab09721c0423d44b98326003c01380e70616493424dc2cf23dd11ee0138e1e88a3009c2288e4e88b7009cc2997a488a3009c00792c90b691086b8f83e48823010c4b843e58a2a27921bdc51512c50ce69b692c685b3352406e8dd885af14544d9429f867222ec10940e381ce038a112c6812a11081e33d953e83ab0d04c458b25311904465cb8ea281c70d04909988b07021a44242849d212a1bd429d87970fcd02c686e86fa80ff3c9476a8d9b18e23f22011c0e70326441a007c4cb01c6044401180b100a2003c03f80271c8e31342759821048a1484a418dd703aa393c39e85470cca275c72841d5804e6084a4186fd1ca207541048e2a83ab009c6eb86fd1ca22c4434b41458faa1ea49d4407f89960444011961d001f02c4028802d00b613ac26581110046091407180271c96081c715800f1bae01fc05880770996081c27c84eb0222008c0718027048a01447258e2b001e375c06f89a918a6608433e81d5155637ec32f85dd1ca2127414f8e4f2312089439a8145229e51cc201849b106218442e7429f805a13ac29081770f79081e08880271c96014405884eb0996008c122820705ae391cb388775053d0b5e08880271c96081c05980b100a200b402d84eb0996008c07185210ae6598c33e8dfb2612082c431947111ea0584a6485850b9207b4586849129520a048a190d4840f02c4028802d0222009c02d84eb0996008c0718dd7040e01fe7239671120e213403f82ef01be009c6299821067e5244565837b0036125caee42078996044458080228283037ca34410f89d6284a007c09b005a016c27585210946623c25b800f20e223c41c5820720ea509cad394c92a7a083c106876505b2189c4828907118a2134375807f22360bec435400f89d600b4c4784b72b621d1c04d805b09462124481969700fe54f4b3882fb053a11440078141021e152c488429f813613ac4704207a0e223c431194268163014426581110046038c0138207095e139c6a398ab0162392cb0e8e47053e393c4eb853b132e394214fc0271a8e5e940738c53304205fa058c4af01c6009c27398ab0076132c0888023311e12d42af91850161081e0888027040e38ac27b8d46840f038c26581110046009c6298e2b1a8e1b6c07381930dc90526273852110a6215c478884d11d6569cbc396972b5e2bac16a83ed0d0a1d1ca3f411180a2038c08884e7021a00d404c85210946081cb0280fb05ae016c97786f116d6245ca5f84d110aa23a433095af15d64ae434c829f0292212216bc0e30222139c08682070166619416b957108b50b5e071811109ce043407d960530ca215c42a88eb120a2baca9e96570d2a19ac25c8dc31b8e33446e442078996170408884e701c653dc086411180a2038c29080331846081c08882d700c24e3c1f281cb0cce51dc9c6885910aa080c84889050a8e139420884c687cb3d3c28a96b115ed0b5e12298210a42132c1f2866728ee612c42c88552122241416b854687cb0914c1084cb1a423a8407d83e52095104602186670a2a2ca42af876285af139416b8d55187a03ec1f28dce85af0374021856905331454108d621084105c628a86d48223132c2e080330132038c1ae80270a42128c344811108220844030847b098e0284c26907b09220f2427584d30a8e199430a87050c3a0b5c4ae82ef05f60a64424887b06fa01f4196817120ea05049e244c780c2038c1ae852110a6215c42a907111e221344829075284e0cb426384eb00fa569ca6485472826050c35744c7b04230f46e5851513160c7c190801f002a106c9c893ed099111ee03086890996170401980270a0e11ec05083c909d6134cb3843c9987a0f24bde8d7888f7214c42a89052ce213ac3bc42118066132c2e0868908220d74c10847b0e260844c26907b098e520c62d8e652f7a3962263cea518fa3d52108c05b09d600cc04c85210946214c42b885511e20e2c42689052b4e53248bf807d0a8e1d940a382fb05e60a643329489106605dc37186e10a9a175c2ec821088f700cc26585c10d12104404c8521094619643bb984d20f6116c275805b2ec659c4481890711e22134a64917f028e161c17d829902e220cc421887888b7355463e8d788823608427b82850e16116c695841088b713dc0c980e70086023c033805317ea57dc283845b0142) (ReplayFast.packedGroup 6 0x3434c228b251f0a40ec9f4966c89a7003c74e853f09960d5437b869123f1131e1d3920e8843010c210445bad5e2d742f887230d59105634a81c1142e12da1ffd82300490fb639183ab0be203fcb93436f96ba144217fd0d923e90bd607f802485ab4cfc50e42518a2a5fa45798a050bce5cfa11fd3ef0a21069e4b3814882f305e46df418795e6480a0bcd61f1fbd05deb0f8e1e8293003c71f4141805e50cc25b410f8a3a273c29f835530425c7c8fc83ff2b7a006c34887230e3e17c48fd86450df502ae1e790dd21fd025e77f94071f0901f6ac88e4280f3062422d400f80f208bc00740799846043c04b8079201213ac05980ab021a0dba03cc0ab021e025c03e81c5037201e426584eb0a4251ec2e081870a9501f627580ab243a01f40d393c880f313ac29080ab0052018404c84a3130605240a09071071641d403c836302f1025e087802702ee36a43d580ab130606e401a800f21720cb483a886111d2094404b4177821e08fc055802709ce607c2858d788283139c05588e7120656bc2fe953c821f0bd480480ab082a13ac17a810f06ba003c29084cb28f6170403e81c5039a050473084d31ca90506055810f06ba105403e84cb09d61484a3d85c105ea05dc06f81c50372151cb38865709220504141821b1e6d05de08784cb082a13ac29080ab28f6170402d8907109a45fc17797d880fb02ac014805b09d6026400782970a424874429885710aa23c442689052992569c8bf807d2ce20b541f6814705fe229c4a390bf0b121c5c2ea81770d69105611f82f5821e139c055810d2592003a0bcc0ab0a42131c27380990bee17f433286592b5e239c47788f102ee2144a6495a72f0e5a5c0a382d52911043e08782f50a9640240dc9821004e02ac00784cb039607142e08179030f13ac055800f0a422c5c38e884d120e151c33284d31e7905e60258d4f184e35c410d931701fe5b84286841502f2061c4ea87a08a9702ac00795ab117d142ead5800e85eb043c0dc80270156003c273803505ea142c12888ef10a21c746e2450b815600d427381b9004e003c2659605038a170412888ef10a21c746bc84d383125b8217ac10f05ea025c1b7c36f0da21eec50f436f80b6139c055869515d623bc42e8851232263948bf4097801e009c05580971acd0bd600780ab004e139c98681c50a42052417a806300f217f41b795ae80f3016c05584e700f21d944ff436f80b6139c05588ef10a245fc1b58ede85eb56ac6bc4149aa4a17f489e410f821e0524804800f074e009c05584cb06de06240f281370abe134c275805b243a215c42e884d22b60bd48bf44d39b362c5c3818dae86df02ac26585c1309608fa0a4c10f2012009c0558521099605242e0823f09d6016c90e885710aa2134482917f0a8e0bd633284f9202e3f3424a836b06de2eca11fc0271b55052601380ab0a42132c333984b1ac22b9c89c410f804e02ac00784cb09ce5a849f393810abe215434a89052a7a043c2e0975b0996003c055802727ce215427393810d2a2414a9e810f0b820a5c269823f0da21eec28582f50291134e26580ab004e4f9c42a84e727021a54482953d021e170411f86d10f76134c285cd9f0e063722269c0ab27ce215c42684e7001e0a5c02d917f06d60522263c52109ce02ac9f3885311e22b7442a890510ae23ac42693812d42026402d89c1147508fe05584e7261a14849f3885311e22b7442a890510ae23ac426906d27025a840138099099613e411f8ebb127e28ec6b5423f8156139cb5093e710aa2414a9e85fb0cca4c34290885311e22b7442b88eb109a4e04013809903a62c9c3dd8063147635ba087d60516d619acbe44097ab562c12013c097004e5ff40074097801e009c98d800f045e009c11f86d93042003c04b84e509ce339c0c68041051e42e48fa899f2dce1194c3d94d0812f025c013800f0156132c0878fe5039607142e084d31e5d043e380823e812f08fc5b780ab0996260c9f3870110aa3f94742890529c259c403285c10a963fa2013c23f001e131c2a6850b021e132c00786d901ba0c2c02080ab004e071c58285c10bca039c9668019012e15044d7450b801e1534263850b245e3ba22a6c00f26f2131c11f8b6f0156139c4d687010dfa25f2263c00f098e153435495ef001d1536263854d015615a40e6850b201115a626380ab13263ba22a6c00f098e043c013c00f0156009c1da854d0062268c050454d9dd2260c1da44c7801e4de411f84c716dd152e06d946a898f02ac27387011dbe4c347f2423f847e003c9bc84c7202a142e4c980aa89a3072c0e38f06876b0374c5584e71d1908fe11f9379001d0b3e0f2985d074e0614ba64291a61a394a11fc291059e608400784cb202a08fc2e08ce70a321f140f6934b0d4e1a844669298847f003c8ce8e8d00c2339c055899d201e2cbc11f4291859e0a4405542cf876a0b3cc10800f202a4024673823f0156003c4d1907a847f08fc77443b589960ed42e082cf0156139c00784d11fca607c9868f2f1dbe134e0c296e089a302ac343898309ce2a44381836320ea218483888e912062baca9e86950bfa1b443dd904c876b0b3c1da800f0156402423b95ab1e710ed60558983048a003c01395ab1a590b3ec1084cb059e17041da90150156003c2738eab209634cc986899f1e210ed6c10800f09a2))) (q (ReplayFast.packedGroup 6 0x15ac381832d205e0c7cb108691313118a6c10834131161ce418f8691052a425437a853b1a0a25343cb90d90f661ab430393ec8ad7582c3818853205e41c4a9781f903f6080c7a195d12051153601e8cff0a4e608427b9289277248ac361855f1dea408c0c59028890b1a5441a42eb8aca15349b842518a2a07561bd860714064fb20c5c1c9197d038e98381d501c628b40c585190f8a0bac39286ad0d9d062e071806b09ea47542c885970a6e2c244598a2d282a09442b584851a1a18640c58e3f206a410c81d8eff0ba6196cc424623a4b624ac4674485b04212122b5c25103aa4002242c0e719f21214865425181c66084128851905d707b429b867d09ea28b4584856a84a36084071853700d60754175862304a2505427a8a2d23aa22cc58485970b221864314818b1d423a94c4d8e588d0f174cc42418ba82a062a314ce7b0e063a42311c2eb3042038c035862904a213d451691d50b2e164430c8623143e505402886e12c161c0c34388528dc33cbc7f486b5838a562ca604623b04213d4516806b23aa165c2c88619282a307450f86230aca5a1c7f486af8e06414234cd73b07b518a6c1080e300d60754128862883171c1c0f28c1d06260f0424691430316167c8874697865a24ba344c32d03f254ba343cf5b038a3d6c88c90508c5313d451691d50b2e164430c86279f9a1c0c80b46239e261c0c76f42ebb042038c03582eb09ea28b48ea85970b22186e21186198a6e2c244598681091245cc4f742eb81c614dca9080e7304201ac17543bfb1164364938425181ce124412842eba48a13d400a95f723aa0c3c2cb8345063d09461a0838081c7094408b80e303aa38d47fb8051022e19f428c961d03da1f14bba8845278e18642af85d105d60c9c73e8ed71faa625c79342ebaa4a54dc8148f432a9e25b2128c117203a045c0718e3500a2045c74b90231fae149c381960b205e214c340819311fe162424a87bb205220b432c85d30f8e18c40fc97912a9d075691581d504a21454b2e84f300d64754b4e869f0a6e2c2445985a52c7e0c4c1df83f507f612ac3d7923d0f3210f2128c117203a045c81198210c36064c27b837b0cee1a9434f82eb1632094230dd821022e0754021851519fe185427b837b0c0e4ac459493ed0abe186c38187af0c3a40ac24a868113f91876b438ef48c373f54b438ed68c2b045c71a41d5b042039c02192f503a9184629185271d29181e02184f70ada2ca20eac5150682484c95986d507021a4414a81d510321bd2242c349090a0e022fec905124e12e22fbc9dd07b5175690f8105004916263dd87c28b0f0b6c18945698a3217944e7454dac06182a296c03300623b3a269c03d011102c629f851906aa58849a5968b159626ec05842c984060b2208bcc23022d0d4e573888085ab11d43348258843b074ca6a41a78cb6390a0a5c41906a5052629f81f9018629343184117801e40d40a4800f0996052c030821d3042045c0d382d5115214b4269854d006615a22a6cd8f1e3a3ecc01485068a5b5ac4454851525ae6084296800f199e36740bc93ef1c1e00a49e48c9b2a711486c2694771e31069e0d3811689a7145496b853b2a422d7c3ee973927d90b5608b93bb0439045e0a580610136003c25182d509a63bfc018907b10a6215c838906d20ea0cb408b8f4889a7087416a8515001e26cc26981cd20f62164848903b0a17588436a90430f3a22b2269c00f1dfd045e07a9251022e20da16ac149043a608428a814b00c2003c7ef8d111dfe38fc9ee92751b7e1b4c7c2816915e63e8481d421d829602cc00784cb09a6142c290850b05aa134cc10814b00c2003c688900130ca00d4272854d1f0a087414285699e92141c81d454d806a0184296800f0996072ca81938d10a6080c838903b20ea152e29d832d0eae1bda285c1a705ab134c0a580b3001e132c16a850b0a432b9c08690008a170b54269814b00c2003c26590011dfe41ec9b8856510a6216434a9071212241d4196850b01c63e12285c1cd165e40ec8e290430cd2578430542d589a6052c00784cb0a162b9c8008eff1c7e36fc2b282d5012e14ec4a68d0526e640ec34a879d0372174c4bf450b801e4f7471f44d38292003c7ef428ba6ee613c850414b8292003c2658fdf0ee23a720a4c00f206a052c26980610a5a003c0a480490a1505260a5851509a6018404d80b306ba003c0a4822f00a20c9cb05885310ae41c44269075284e0a2c77f92b1277236fc272933a851707e419680510066003c6868d1109460a2c7a48b3101d60c540bc8a6889d7257c50d432f838a3ada0a5c4d306ba1b6400784eb029240d480080350a420144193960b26224da442988571b7e0cb4197907120da23c44759427029613940078d0d1a225a2c18f83212b7a007c00d8015052610247a48183038a11dc2ec924f01263e1477f831303ca1c620a5c03500c2003c9868aeb2b5e559ca858eff2236157c2b0814b129e24842c4934d0a0e3e14b568f488a43003c85c832d20ea218442a94c12b563d221f6d4bd12a633042f5857d07d913ae27584d301660d7400784cb206a400402885211b7e13e4573831502f24214538884b01de23a497989771dfd1486007903509a60184296803d0a17259c4af80891dfe3e14a298f4889d714742698061001e4ddc0dc86d30daa1a9c350879d206a) (q (ReplayFast.packedGroup 6 0x60847d88f1d1f4a176437597dd04663ecc2af975d1d9d07ae052807f03d64004119c4f3277107ae06d81eb064e00cc05881d5048a029403f8ddb014e214c42c906d212208cca0a807f207508ce7578d1b0abe5f7479a94031dc907ae0ea80b1014a01fc07180dd19b23f6c7948fc70a2a597427986eb0abe3f749dc927701ea3b620eac0a500fe038c29f87132001036e058824501c60294b66807f00ca037429f8c471c4a1454b2e969d09e61a4499e83890b4a15b49f688b322ea4ee44db87990626143c1fd81f7087d02c6071807f26b23e12052c56b00ff0144071888f3042038c03280dd0a7e1ce405896cd03aa036c122807f282a13d451691d5116616142cb80a52c16214c42c885511fe424448282330dc607ac82289bf0d5e15d44b4867b047a0d620f5c06509ea47542cb88b30a7e57b4a0a82452d9a608406e86672daa1c0cbb5879d20a23c2c4b4870707b608f420183fb03d508ce06e941500ca13d48ea8585014a582c42988ff04663d52052cf2f1fd255c429193f880ff075406d824501c602c4b6687393042019429f8077282a13d48ea858500fe582c193885311fe0bdc5c7900f0de234b48228515014a597217bc0650467148c330852880ff02c407180650e72075406d84f523aa161401980dd0a7e08cc291866100fe028442988ff2a363cba03fc24500ee072c1cd8b05037a48ac03f423389ea50547e585152cba4cf491593b90abe17447f18edd0cce508a06dc0b1282a075407180b12d9a1ce4c10806501ba14fc119960b064e214c47f84f5145a4754459859701b63c647c982f71f1a26fc2ba841106b207e411e91fd07823b1c189870686b3019406e919f06b20d5c0c1877d0b9d104633d89788723235406642f78a46019427a91d50b0a196429440db80ca13d48ea85970b2228b419398210a7e036c8cb92470c3207e438190511eb647f4789425189ca59c2119c0e301ba4d647b641eb8722467a0eac0b1282a07ac0ea80e301625b3439c982100ca03741198e4b1bf6391c29186612f6e178c27a8a2d23aa22cc88685852fd637a4383955b062508ce122806501ba199c7258dfb03fa53ac6f484f50e0e475445983130b2e0f0411e971683d702c4a0a81d501621ce407181eb04a239147138df90a46198427983890b0a4ee4bf58de683d7199c7158e4b1bf613cc1c485230b0a4ee4bf58de883ab038c9ac8e088163045c058899d2046185408b80e30e7a02c42a6960b10b2469406e85c103960d5408b919f238a07e416a902e81631cf42e08615016200ec39c811703aa582c429906d03d640a48118f432b2a500c07993971de907ae08b86d90396199cb058859234a214c47f906d20523d0c29185dd03fa321cbcf967683ab1c8c07140b181c61cf439c9821022e02c44ce81d51fe633d420841d5822e03742e081eb00660754b05885921226084333899d1fee33fc11941d5933a1704c108fc519963f4c1cd80430d862bcc333852109ca62e442e855f22b502c608b80e303d60754c1082f7084202c47f942f7ac162154482885921220bda39ed35901c50bde67f8ff705ee40a239cc0e306aa56f2391c1170a9b03747eb41ebb042108471141d5b04203742108fc481c7308c2a680e303aa12bc391414ba82a40ca071c14b206a0754071814b0a9a14dc0288e9d1c7e00eca3b88530e72535a0eac14b0a9a07acc1481d5200107ae071814b0a9a07ac7128e8b1f4a3ff429b803328ee1cf4a0a8ffe8e7b214c39cc4f52cbd1c4e035851530261c4c99e40e38296038c7c2472389a6505438b414b829600f4aaa87230296153439c9415095e1c5e28e87168e73134c0a5472382964f74c10854d03aa3f343819515202d1c760fd929c8e2f48f422d95c083ab14dc2798b0903a91c4eb4e84f316124fba371c5230cc2595ca8d84e50b0a47520a5cc230295094603b891e82971534a0a8251029615340718e6d0dc63a8429b806b0cce540c429885911fe424475284f50a46174cb6f91d51cb2161475987070c5603b41ba8a4c8dc7052c6eb463380d6505a128c14b03d63a320a5c54d282a094437185273042153429b806b01c6052c7238051208a348410186612f4e3d3c38b84e52bda475435c85850b2218cc0dc8713264118ce29393e710a641c447f952f14ae18ca38bd865227a0c9c7f2414b84a21b8c29398210a9a14dc07187172a065fe442984e520e241b4b2f8b0905a23d54b5880ed02951c5e333852700d613d48ea85851c96080c6108931126e221443382d12a5e18f46fd470b807e0bd2128c6e33042153412894150e164022389c03f031a03fc66093608e1714dc03584f523aa161471581cb2832403a37ad4772896214c272965e83d7153403584f523aa165c29b8b09145a608407185152cba4b1c2d292ab2c7e03b41ba81eb21951bc680786911ea91b8e2a694150dc51bae29b804309e62c2436146e381c63e34371982101c6153429b806b1c1213d4af691d50b2e3e4c32c85d3310a3b1c759870701da0c3c9c3906284a309442a646e381c61534c108f7704a314dc27a8b0904a11a4628a823f2d3918a62d291d48c27080c309454d8a9a15ae08b901c8a9b045c74b856b007a18a407185c1022e3f5caaa896709a615348118ef51e863fdc33381fb29d5075628e81d48ad718a407181171d2e01442e08fd71c6a) (ReplayFast.packedGroup 6 0x1be48978dcb1b0a1914323866728ee072c99e956f10b221546d584e503a905de002814500fe05dc1198a4506aa01fca52912f01e207e410d83871eaa15140a34233800a05140bb807f148a00140a2817706aa08ca1acc5910b2e1862119c07f294a44bc078826904ba086c18a83871eaa071457a417780e24d4c0bb86670cca3e4c6688f9a82ef14dc1a586f9225e07e40389353006605dc66886450462191c99e8d2d0a4255bc42c885509ca469484889050a8e13ec95f82331eee609480b4233890a4e020bbc0331f2651dc0e5885910aa4694848890520ee096478593b7201e13b49c08c7f101241445889380828f07142ec9186828b391c00285373042051403896cd0466051c0bb84e509da56fcab78e2b0b22165c99e93b91bd208d46fd91dd1c124d4c30d42358a2a08fc2f780d482ef051c2e986590a4608cc002814500fe59c448188ff02925e3cb388907109a241432c802d1c3e05dc18a933b0102002411a8e2b09e22e0c34083ae846b058447488a10a6e4bcc25a8de90abe0d5403894a5225e4b8cae18b6d04ce04dc5bd839706c20aaa0a4c071069646040a4912e828f05140028235028e0d643338e08846b1394bb24147800a0514c108233005a08d40a38359aec2392a0a3c07f028e05dc18a8358828f00b40a382f91c3d051e03f80f1214607e439a96cd00e2392c18a8e091c56600431c82370b2629d46fd8d2d07ba29cc2de85d929d24fcc0a3891914ed08d6b6680710a6e60841a5922d26a61be489786bd0d72392c70487dd03f2191411b86470462199c99e956f1bf634b471584e50bb25b2ca748de90abe063eb9c818f046a1df439b437981e21a0c53a435981e213c45384145800a05141198dd706f2108c1ac8527005a38ac27681771c9654e43eb85930cea17821bcc3791c5613b4058814b188a310c05243798a2a387cb1083ae854b14544c5831f040300542614145800a08cc1528e2b06f2375c0a2839b09da392c7288e090cca510443a820128b90e6e7258e090b26199ca2088db1bf505160a280550a4e026c27684a10a6e392c72886770b261994ab59411120a1d0c0fc88e91bd2193420a95c0828b14dca9098210d02392c3eb84570b26051437987b325521ae4845437984660a9471585230cb255ac4818dd7094200b404d805501620e2c62880a4854b001415283598a6e5484c10829d1c950d4e9f6925e854b0014c1082a509ca038a152c5d30cb2148c0028515046600b429b95213042045cb3889051206241c493907111fe21346eb8c4d18a201540f5955f2a3a02e4106820f1bf60bec179832d077a08fc37c89210d9e1f1c3ce862b12b212e214ed59709e20044361423380fe351a0f5c52720e223fc52c952e81c7145429b952114061b4c9f6869f0d4a15b45a39644800b001408b9022800b1854071807f022e1dc4119800509da0a741528665022e07aa152c11700fe1854071877104660014276829d095e3f5c814831509f20be41a98b830cee03c214ec0330a461964b38913b120a0c9c42a83552b7a5304793400581c618543b88117000a0a7433281eb86aa07aa14ed821022e3fdc67f8fd720521454b058af3136621647a1909125d65b52002c61500fe038c3b88233022e196429180331fee3f5c28a82f92c160c9c42d913b114a13949dc8ef50c3a157c260869515fe04540024233822e36d20ead3812122241424240e380fe045c071835d01d638d4811811700fe36d40ea8e972c16214c83885270e0645ec19681eba052471481741d59d2e582c32c870305f2214c838835d2cde170418a902f0d0229d20a5c621256d038e08b902300fe045c71a80e302963f5c08b8db51e8640a474b986910a641c4293854b22f5052e08b9023022e00cc0a58f4330d2071442991191d2d052e6b991311aa1038e08b96b11fad036e02a824c8163082c32c9410814b13b4250802d00aa026c32c9671282224144838743041a083c474884d2b6212dca8e856105f60bcc14e884680ff038c447807f01c6037429f80a52d9a02c406d8569133a07540f580350466608478e8fb32b2a03d40a58ece8467036c4ce807f207607540588233064e038c06d899d0ad20294b66807f01ba14fc6868f4903fa052cbc2423383aa036c05280e32f6e48ac2e8899d0ad202c4122807f01ba3ca47ee81fd26960d54b8b837906a21d643ad823d12de54ec76c41eb81b648ac03f900082975edc27a8a2d0e0e063445989bf06260fd4af1860d26ad036e05880a500fe038c06e80db03aa08cc0a581eb1f623c74a81885310b241b48489415054a3eca0f5c07f206a01fc05294d703aa02c4071807f014a08cc0f5960b10b24244429906d029603747a482a5873603ccbbd414b83aa02c403f80a501b608cc1228ddb27ce214c83682a51e8a3beca01814a854b4f9c42c909110ae21c4429906d006a3d2477f8565167108ce0ea80db0162029403f80e301ba08cc15280ff06b23ec4a81885921220e6c9d68fb286b303fc06e960b10b2424481a8359073700fc68d855f09ea1c1c0c6813911660e261fa8312854b0754058823301b6029403f80e300ca0e247d88ecf054a540c272885923aa42442c996df1f650e2681a82f706b34eb481d42f7ac16216484896df1dfd08ce03f80e303d703747ef41d580fe38fa06dc0b1014a01fc06d81d503d6)))) (q (q (ReplayFast.packedGroup 6 0x139429b8b09201214549db933d1e0a41ac7a7823f2fa608d208cc055265e3f9408a81770cbe4024104904c822b01542768119265e3f9206ac113028a038c0028537304201fc08a8ea100e25b3406a84e52b7e55bc804933d046a3d3c64b8f8d26a60d6450f40d59d420524b668537304261cc7f29009064e4cbc28a933d00121c0c834904d0d2a54ac27887a92b7e03520a4cea100e2148c29b900926a64cf47c685d10cc2595c88e8148822b00140a280e30226046403f84ed0a4600ccc398fe52c160c9cb3a932f269e216c89d95250012015c452866105560f8c08a95f9293d0466276861f006614dcc0d807106964d4c89786f91f1a11bc666869519421b42089c14501c6001408985373042411408c84e509da2c240f5411980aa4cbc08c85372a4260840f5c29d201105de01995631206241c1239071109a6104a8e832d05de0df42488f8c823302ccc0d8fe4822700140a280e302264114750800500fe2912089c5370226402428a8ea1208a0d2c4e79875225d044e29b9521304213b4c0d8071069648b49a9912f0df21af47c6904503f208c411b86470c7e1f5c696904d243a5a8433588590abe469412b81610b92100cac940e381c605dc0a280050a6e01fc08c80eb1aaa044c0ff85d30cb2149c01998211b56368461e85152c160c9c429913b09ca07ac1058d79047e1314367804d0e29044e019853700c607fc32c85d3030e62142e986591876368418a8d851ad6582c381818910a6374434081eb14ea28e4106820f022507fe6e58da12c161c0c2c988531ba241c48e2868928a904660718177028a001429b807f023207fc30f8dab0a2a58841df41ff806635540ff85370cb2174cc4280331ad6098cc2683c90141098e0c4861f10a607ac0fc820b1af2073c1df8233893a1c3a0ffc5371b0a061e29386f4823301fc002817701c614dca9081450066608408c81870cca07fc6e5829d1b5507fe32b9821021a13946e58dd10b264a0c22b83af2551061e01981ff1b56061c28a81c50bb2523495f41ff8a6e04342728dcb0cee164ca788d79038a1764c26988510b235ac848818903fe181208cc07f1aaa149c08c8d8528ee214c838906d05a2061e6e58dab05ae35e208cc10d09ca149c6c28d2328ee006c029885320e2498a071c1870cb2148c0a281770066001429b807f053e038c075831504c60bec02a8507046613941a0811905f2582c53a8853267a41c4c20832d0df218d453741198a2a2c24c108f2f047e4edc08c84c086833f3417c870314ea1a0480b42338a4660843a68233265e337476f8fcd12a6013495942fb9d0a0be453a87030d023ab2131c03309da55ac89d8907064e492c74240e38a6e606c1ae82450682098c27282fb3042038a17dc03300aa141cb588f3884c7174c32c852300661b643a69671273e240c483907103d62134c20820d041e547417d82f304c50d06c1083411d190a7e0c386590a46187c0a281770066001429b807f06c20c541cd84ed053e3ddc7b6851505f258841bc429f89ca2c24276829e873700cc89d947b064e3db21b0c0330a6e606ca90829f1eee60841a0c4f101c50a7e291982128ee072c64b944b10a610cc272965f0f3a3a347328515047e1b3a0c3c14502ee001403f818701d60a7c332866730420c541a0839b06c201541dc84110a8a4cba208ccdd053a3f321dcd00f070e13c42a28a70873712bc03184ed261a0e6c02a83b9265e16247f743b99a523fa44ec960a87372cf47528e591d5a0be42c9946f28aa39940fc814686833db473682f9064e01542a2932c853f05dc03f818701d60514002839b062a1b641dc8341048a14dcc108361053e1394584829d070e3fa453a87030d02414214fc52700660a7c193913a8773091425784ed077213b42938a5b053d0ee659e8ea505f219dc53a439b82ee01fc0c380eb028a0014c10831507360d041dc8cad053a3e4a1dcc14502ee061c03f80eb062a0e6c1a0803328ee214c838807f01d6001429b982106c2149c02a80b9065a54b437c829d062a0e1c7f4837914ea2074537436198b60d821a0d00f1f9a1c0c17c8341202d0e6e03184ed261a0e6c7b68e6d19560c9cbcb439b89da12bcbfc8b3d1d4a1c0c17c8ead068319d453a418782ee051400281870cae199c332839b303660841dc83410a6e548437c86f70d7a1ae414e905109e21f643e9835928e64b1c2e343b98a6e403c80b85930fae115c95486f3075f1ecc28486b916a10e6e7c997e31f35061e0028177028a0e6c1d7834109da14dca9098210df20ee428a988b0da61444b108469030d0ee6272900f285a232a1d7c2450a6e54841ae98210db204341b0829f8066149c02a95832ac62414481890710aa41c4426984d016e02e4a8e814308aa0bcc14f439b800a05dc03f80e9068214dc03f86f70d7a0c5a1b0ce8d053a3a920eac801158905de0a2800502ee075403f803306c2174c32c852300e23684b05885311fe0ee21b0c5d30cb2148c038935302923614198893083ab00140a2817703aa01fc1aa86590a4600cca52912f01e207e410d823309ca55bc2c28c2112622154b05869a8467196429180332276151c193890530ee3cba0eac5d30cb2148c0389353029224c44998855121251e483d956b1d8e4edc7bb4177828a00cc002807f02ee07545228dca83ab01c429b834b26a6) (q (ReplayFast.packedGroup 6 0xadc368875d06f9025e38d86be800b0014087856a800b308c002407f888611041f990d0800b01fc0878dbf00a200144b3810f00fe025c0bc8235046e13ac00a8049048e00b419184091d3a5474425888511d207ac79a8ffd24a23b920f5c1eb2069091e002809700fe08dc2758049002208d428e923d0a6e13948ea85571196116c2f889b72a5508de0028071046e60c414e4237846a01c4002951512ce043c03f809702f20c5428e923d23f20d548fd8015052a0c840fc91570e2e10c434584290c8a190c31b86ad0e9e55bc13284e520723c0c80296cb1e9908d68d8800483d74bcc77f4097800a6084591851d0da61b543a9923d0a6e043c4b3829f175e26cc16b8b5103d61ae4379864109b6139404b8f351ee24f947724097812e40d20f5ce9d021f308c087414b8b42138a087c0513042001428e807f022e259ca8a814b136607ac0878db31856358c6dc8d730cca08d411b804907ca13aa11bcae72ede369211ac07f022e001428e89b31ae660845d78b23054a17046a88ae730a9043e0f58005029614744d9951500fe045c11a82370092043a11bcae72046259c28e82370b822ae417d42379dea21d47fb4235805a07ac00298210296147429d85110ba226cca8a896700fe045c5d78b230da61b541528b5f0b821a543e08b2515ce13e431d86450d1a1bdc11a8ef11e824f9474942358cce2aac5a9837717e2092412341eb80fe00140a581eb046e608428e853b0a2226cc5d78b230daa1f0459286b90de6190426d84e5046a37120f5d821029607ac16bc005054b147429d86d32a4261b20f5c02d02960014a8a89670a3a01fc16b81eb30e626cc782904d20123d3c7f284ed157e3a84bb082a51f1a020433584750376213a0f5c2d7000a14740a5853b0a2228144b39821175e1b4c36a95210d2a1f0451086b90de61904a698053304207ac152916485af001428e814b136654544b3807f05ae0bdc275801118d20bee31382fb25e60d0452087031d590d067f797c51e5d0bee0168e59157e3b7a17bc0050296147429d917685af00b428e853b0a22179c2e88a05136654544b39821175e2c8c36986d52a421a543e087370d721bcc32094d309b6004427291570372091e1238f9b1eee3b1c3328622848f199c3e78e8d28c23ce20a5c07f022e052c6da807f000a0a7c0a58237aa2a28a46d0414b822e0b5c0a5902283ff05a402a8fa082970b5c002807f022e052c02481ff021f043c27541ff8092257c2e086530372608428e8b2314061b4c36a869f0f3a07fc2728d2719fe4b1a0ffc61128b22414493823682970b5c002951512ce147403f811715ce13e412383151fae0be417b8ab9205207fc0a58e8885ef1a0c7cb8b82848f259c28e8baf16461b4c2e08695048e2edc744820328b90b5e002982100fe0a7c16b804909d60a76278829c854b3c140b48f8c853b5b341aa82a483ff00b427681ff157e0a7434a81e70e063aa214ec6d70f3a3a9472c8565053907fe74281ff01623fa216bc0050a3a48f4155ca092362116a14fc5372a2a0efa14ec5fd2ce1098e02a9698848f3bcc43a8ff4846f208c81440a58162029211acd551af261546c2420f84521f843274115822a2dea106cead1e2641447ad94ab209907fe66d8cd71d0a02947f440578cce5cb2002c051000a045c02b901c82930ac491e40579846015a08cd20b014d015e00280571c7d04565c987f51729015e03f8149062a00140bc811500ae145403f8149062a00140bc81ff023236fa0ffc071064e58847ed8fef22ba0d54ade91fb01e259ec794826904ba3f740e2865b15e905de03894a5264a03c208cc0570a2a5b340028d0d206a464442c909102ee04640028f49038a142a0bbc0051a1a05dc02bc00500ae40020bbc4f102ed052600280570291063e02a850682ef145429b9521047e4cf436784c5098200443aa84df0d720ac20a4d8210a6e400428a86d30d3e1a94b108b51077d0516038935282330a7481d4113847e1b4a02bcc23000a38fc002807f1b7e001403f811302f20c5402b811581d63f7c02cc32714d1015e03f8113062a00140bc96cd00e2018c29b81171a1a40d47ef83272322216c42c88a52122015c27295bf2ade52dc2c885972076174c02c86192086196cc428eff031207948dd83290c0a180c34a81c50f3a3d2466093250e6e0d5c2be83a50efa1d7a02cd03b1fbe40d40788f850722072c17b81d91479015e7ef83272322215c475884d10a641b442d88a5117a00ecad79675267644842af81610012001c02b80591dfe0aac1cb83e3026e045481d967b2ec2164c19680f11f0a29cc1b884730b1904560f281d91f0a5dec7a44113800a044c81a8005021a139474e81150ff6232a08ac0550a6e548401d903b2f5e141c7c28f49022a218442a907b2f7a3bfa08ad03b0ba614c4c108537016e02e40fc832d0df2045482190d90cb60e34c428efe822b14dc37b86b90df222cca9086810fb212741ac947313de20542e641138a6e0d2c37c87c700e241840fc922d0d721af49a99521206a3e14a3c885311fe044c272956f1196161481d85d30cba18ba089cf8528f2216484881cb3042025c9c096a10d2a157c089903b0fba063c11b4113abc259b2002cc230009038e797955f1d09035623896c4800b014403f80e31b8a044c0a280e3000a608406a81150232) (ReplayFast.packedGroup 6 0x164444e855d0dde157ca52932107be0e92132c32b0cc25c6a11aca330b1a14fa0d3c81b01e21a54341849f21b2110c0dc823515f6529417d86ef309213941528265015302a49c081a684f314dc137845f0a3a07ac0af80f1000a178408098210da21a9c34a95210a2a142431682790fda123c1ed82a7104a043c2cb85b10aba571c3cd841d0852376c51e8a43147e0f4452a42a7b042123c1ed807301e2178436888272a1a043c2cb85c30aba571c3cd841d0852376c78495650b1a3b6a13cc0f10d061e8c0ea85ef26420a92137c51d02be00140808445044356ac0fb415f800a178408081eb30421b44353826f0902123424a911505fe14dca9080730c5a1be437983db065a057c13582792575057e1ed807306ae135ca39815f04420864133820d03ab0a9c0ea43578a6e043a137c0050bc21b443538509260a10f4137835707761a044168831166e43221abc51504de13940028445037210f436886a70d2a14dca9081010a3a142486c862d0df21bcc26b82a5053e4454c10843d08ca51cc2f086d1080e16dc1b0426f800a14dc1379795217246b437791bc84df22cc0028445037210f428e81010da21a9c34a85372a42145428490d90df20d5c137911507330a7c2fe4357a52e15448f691d484df11142f098210da20d5c13784070b520d8646b8b3e86af10f423298210da251cc2e38591161d08de55087ff1591054e22d8bf30e960e6486d88df3016054c234836b046d0a9e40687fd159d08deb188462846b07dc21497a883830ebc7458fff22323cd20a9c7450a1e2f2423c8bb4821f01cca1283da820300140258509260a14dca9081010f821ebc366985d2db2007c39b85912d45040608781eb000a012c1e5810109ca1b4435381b90a1207042af8152838314dca9088d71531054e34a85150a3a07041ef93812001040600286d10a6e548408781e5074e012c45982350796040422f856b2ba6006c26e82372afa0ff40a983da846f14dc0028509054e043c0f286d1046a012c1e581010ad6574c00d84df09ba10a428e80f12a420d843cd85970dde0e4411b831d94f60dac1b18a6a85f703c4176cac512d62a4a11bc51d0a2a0f220eac1d5158d040608781e5000a1b4411a804b079622cc35383a7260a14dc21e823717322654010914d21520bb400c8101024e137426f90c9299a20a434142ed800a1a9c02593050a6e269c24182ed1062436437984d915f10bb634188290ade432211bd70f000908d645980050a6e548428e823730420bb414e95d300361374159848b046a0f6c0a992ba85670df41cd8384821f00141d382b308861424153804b260a14dc368810f0d4e18b4146810121910ace00283a70a6e1b3417d410f8a6e548400283a718f21114087856b0c19043e00283a7088a110c22e8c7906ae0bb4245810f04760c72153c3a7009614dcb7080ff03b2601415993fb051a0a9c62b890f0b4a2c2411a92432ade2bea313c0970c433e247818aed2009187629b806b06f201049428025102248f230dc06b09ea173c8ea8551252d186602091ac8c2b1a9c9828b508c2314dc0358379250a0522306c5e10277012c09d82a72a1e22cc85482c3003618a2152c2a504bd180e2b591ac8bfb097c22b82a48bdf115c12f45e384ca121415245e180265c222c6ca3f06d628f22b5c99507f600822b4c1010276154c4f143f387e6203c3ff8ace8a9b4534b9d85ad1165152e8fa8004873b55941ce453f9b423db40b48ede846b22cc11a452980265c92287cba715ae2efc3b98b4e8a17055c01244b9901a204c5fe44b38a6e0efcb8244a7a33a03aa242c4851822203c5fc44859012201c4008bf688df204c3fe8c0088d32b6c3b98b5688c71fc44038bfa88b7116c5f0881317bd116e3f8880717c5115e80b84ed1ba110fe56884a730b62a8a211c4e30b4e137a210caaf0fde2aca20ac57d026d104657e87f918221fd45fb43798ede49021b4c68301e20de4550836915110fce55187f7154d052e038814b30910ee629b86ef0772154427143e587be38fcb50900087bf0f7cb50900f14c240221efce4b14c2391a1e4cfe51c3e3f343708e8480432e640108318877f11bc23586f88043418c01043b98eaa434a1ceca4314a2291c3a483df073a230486d894112e6416452986bd229a2954407988684bf390c81c8f0326e2401212ec25d04be0e121d7d03526e22da21d2c3a5270212cc71d8e3d281e380a1d2ce251ffa3a2c7b88d951ffd069e71d81a71c7908de29b8349046e2454897439b869603a21b0c56f2b8d0d6603984e511664efc8ea4357809660841768133054e22cc8eb42fb80965c9417d43418a6e1bcc26b865485db012c00c801f01fa0c0c16183a307b60d141764237800a08dc123830b01d10c761ed80730b2e4ebc0af42fb8096543ca56813b0b4a0a9c26e42f78b62232a152c2a52702404c8068eed0a461d3216bce511ba2606c80b42a59c9a38bc7248d4b005e586214fcfbd063a2bc44008bfe853b0c2403989a684cb099432f8659201a4e04724426584ca39149c0900684cb19947878e4d26e2404a123c349048d0926abe953b2369091e37c846306f908de1a486f908c60e0211ad6ab00e647520f5c8e30009043e1a5912f0a6e1be42378005246a0564a909821021e1f7439d96d72e72571a087c04b08de08f44ee890f0576))) (q (ReplayFast.packedGroup 6 0x7dc078839c829b01cc11c802103d601cc29b85090a3a053422f82350cee127c40e840c846b14dc00281eb304215ac0108073091a0ff407882dd073e1784ae991b900360bda0a6c537000a147436685090d4e008403982610b2619dc207800503d6608429b952100e60bb444e973b07b603c418c8021222a0a9c7f7814d2f5608d4377822d06810bb61df87e10ca908d6b9d83190a6e5484bd585bf2e1e08d2130c53700e609843eb85090819098628e81eb04f21b34002839f088a14dca9098210d521a540108073161e03c4b9c81f72b3616cc153813f04c2097a153c2a71012203c56642a7954620045524279804219dc039402180421b4c01080730473608430a800484470fecb5b40218a3a07ac11180f1000a08e4c108073231e142498285370da21f043d787370b325cec32683bf04f200841ed95cb045a053c11a427980e6142429b918f000a07acc1082390da21f0498287af0e6e1664325973b2b2209e4b5b839f215252b42e483b9217109e6872854d0589088e00282392b2207ac28e982100e6463c28a8509260a14dc14b86d10f821ebc0db87370b325cec326820f044e088c07583db2d6e0e7c24690a9295a0a1c2e484dd0372157c27282791ca25a8480b427985da204c4068aa2847300140f5851d304201cc8c785090a6e09e411c845f0ad60a9c954864b093e1f741fe95c701e25ce416ed5ab046b376c0fb8234854f164c03942398a3a07ac13c86cd000a6084039918f0a1214dc2c9973b0c9a0efc15396432f3a5c3c8ce8b9904710a9e1cf82bb058217da152c01100365baa13cc005304201cc8c785090a6e09e43f087dd2b8e1664b9d864d04460f6c246800500e607ac28e982104f21f848c787dd2b8e1664b9d85370a12193411183db073e089c07581f929e2162436686950a2a11140f290b90dde138c26d80190aba16dc152825f143e405c7ad92951e250a964028807097109e68c785090a6e192c2cc8b0e829310ac8fa413b805e00e401a8d3a80e7052409d800500e6588429b9821054a1b5c3d7843531d209e416242a5800a0524c10813b0a6e0a9c0d884350c0509e61fd8108829304ec00280732c424c1429b822f14061b4c36a847f0922122cc10952131d21a5435381b1086e10d441083590d06052439b86f926ee0ddc2b48ddb05fa0a9209dc0730da607ac00280732c420b7413c85370d2a1aa409f82fb054e1ebc0d885f123b6156c2a986bd0276259c4af862104c3287c7cd90170bb63c4a09dcfef04c20e9c09d813903ca42a41b48097812e42b47c442fb80e648f216ed5ab000909e603986d303d6001403996210a6e0a9c91e91db233a09e2159c6630cb63e0213cc00503621aa4275827921ca585c8d6427981d60fcca4e86ef132a09e2153c0730da9098609f826e848f19ac7cb865f1f1502a66fb8e3b1bca52ac6ea4073800a14dc05487af0d9a1eec039843531d20b1431686f907f60dcc18c4073800a02a43dd82ff00e501f681d8f491d3a3bfc6df906b1c7d01ce29b80a92a421b343d787c10a120014982862d00e6608439b807d0b2208645cc89952dca52b426e85b10a52157210cc509266e47bc2ae81018b62137203ec073000a02a43e086cd0f7606dc08085150a3a01f407883f31fde04fc3138aa106da2a220dbd0e50f020b1203ec0a90f8214dca9087af000a4c1428e807330421cdc37c86cd0a1201f408482c5266e47bc21c859109ba15742dc82870502030c075407d81521f0429b95210f5e0014982851d00e6608439b862d0f761b3428a96b7221242a40db82870372164457c85c909ca157c1f9807c836f0014039851d094d01f61ef807d2d42401209fc457208501ce05485370df218b4a9087bb0d9a1ebc3e081010a2a14742848005260a045c36c8c9106920d2cc1090d500e60d641ed8737027e166c08284dd0aba157c2d885b9257606dc07483f30c4e2a845628ac915760fac226870c836f08641f2985f02bf37b46fe8b051d7904264ca8b990632418c16e86fa8207040c32d86651fb902a6002815f21d602a2081cfe30cbe3f6a054c0050da2057c16082bb057a0e7c1c786950a6e548408085150a3a1424081824704c243648728109088206e40fb80a906b20efc3ef81b681531a0c2f182a501521212130c7d30fb2571c0398025020a156434c4109800a142428e851502021b4434a815f073e0af415d82c10206091c1c785372a424364872844103a604241398261054e11b413c42a78a6e01cc21186ef04f1042629b9521021212cc23680eb04f30f240a6ca6f06d629ea084c0730fce00943978157097e04240a685c8848f0e3c29b95210c5a1be43c4824704f220b441485bd0b52043c26e846500320d7c22042798d064394c2f8fef04be025c1b44247848e20b45908828848f0e3c872829f034e06e46f6844104be11941ed95d713d222646bd81e71ead040e00286d102be0b0415d82bd073e0e3c34a85372a42040428a851d048e0acc1be807306b20d14012815d0206227437793a921ca0a7c137c2a513d237b444c8dfd26e23af20afc0050da21a5429b81010a2a14740f5982102be15ac4ca8021088a10f420181b9034e43649768220834f20a41cc415f800a147408081eb30421b4435386950a6e548428a8509260a0a5c2f0815f01e209bc22f8279034e123c3e983592b8e) (q (ReplayFast.packedGroup 6 0x2a4a8980a110a6070408a80870542054a013d845004e001408b815f008247d485c846530f610bc8d641b78dfe41020afc117000a009c88280eb23ea42e4232987b06b60f0c21590d507e63fbc611970f23ea56ac218815f0b1906c60e99534815302a471e4117804e1f1411781b7004e1244ae4813f217256ac1968117192a083208bd1f52b5642e419e828f0d2a06c41378117131e0624b4841b7800a009c882849121720a3cbe581b707e60dd48d681b1058906de14797cb0f8244240db81b12359069e81b865b2079064637e8e4f202a606c6e7415d8e061bf47f64105a172022e930987a804f308c0028027011609e485c409384e209d40ea408b804e6114045809304460412013d8450116024c08286d1000a009c15e8305087a4dec85c4027ad0261140458093020a1b443548695000a1fa40ae829f0326085c159802704bd0576c228093020a1b443538b2d2229041636880052bd61a9c3548ae709f203ac0828ab102ba2a7c3d19747046a2ab4007904082bb20240c840938da20014c2286a70d521a54b6984912b922b9c27c93870fd2024c3c082bd053e11140e9826e81271fa424895c92da6024c14f82d704bd024e24895c919ee1fa4b69911507f2091c222841904e609bc1678c0281176114b67808b012614640f6929881271b443548d05161213941eb83d3308a0014049835b2171024e3b587692da6124414f8c5518f633ac9868d2481175b3c68289af000a3414368808b0126120415290b88127022c36886a70d421aa46828005034e0f3c1e086c1222a498404995271329024e34a815d25c2563c21e911103720b0404980eb054e17f20d3c6d10d4e1a8435486951a0a00143f482a502ba416c3c082bd088a06e40f29527034d05760ae804101250576075831d02b90a9635094b306b6235c1e195c70b2222720aecfef053e040c88a8237078616a42de93f0811712449c386d10d423414002808b06fa52cc46b95c70b22138c152889c81170ae4184905b06060afc0ae889c80e7163c0394021811600845828ef085f75b34bc042f789da2eda16ec3e108b105264e1899e813b608440b4085813a0522039c53d0109004e0098072859f201c23742bb9012118a15bc5190f7d09e61b98a3084c300e459c42398ece23f20f5d6bf1315079e3b3896482931284947411793ba090a010c08b038a2c1475a4005b04200143dd8020820b09e427c80eb15050086010811703d640bc80e87031fad0216113926a800b1b4400286a70d420214082851d16a1041600280850a7654840108b5f0fba571c3548695022e1b5428c973904c102ae2e08f7c810b001404286d10daa3414a908021015608e43e995c702920414020830d05721754b8a4105800a052402080851a0a548436880210daa08e43e995c7015646b415d839f243e009408283db069e42e20a4c021010a1b4434a8005045e614c08b81e6810b2c7404281098a3a1b52042c005233a0212043cbc9176a1fd45e3408585ba0424002808505fe0014020808721d655e2045ce331bc6070c6fa4087822e00840028041205e052421f4085821207ac002804105ba0bdc0768149010a01041d49578810b001436b8021010a021c045851500820b3cabc82b7004a01ccc5b85ca8293052400242f7a7160012176ca8b151a1fbc54742dd800a0bfc16e42e58ed61e5439b85570aa6172a16ec02104721b52159d0271c723fec9b88ef880e7156403942619c6a408c7fb93711de908e62828b5e8213308c0108109000a08bc27c4109821243642a5410985660014084802104f2045c130902e8213001411c81eb05ba001411c81eb2d66042216ed0e5036e0b1438f89950fcd0ace0f5800504722d2c2534109a1ca06dc162877d021109e6272920915cd09862108ab0848f0e7c21e4239822e008434a80050d52079e80e8db5204640a40f38ff6846b03ac5588aaf100240ba0a6c7a32c2e0e12039c15d0b390086611802109ea001403980210a6e01ac02096d906f24c148ea86d10f821ebcb604149a1ca55e2049c06b09ea4332039c149000a008403996210a6e024c0a6830b061a117c24f414d8a6e024c22f814c812f025c12382b326a23e0a10cc2c92f4639aa0a6c00500420104c01853700d60de427a88b32cfd024e0398021029a024a0abc7af082e10f20a6c0050572053410c800481270014039930500421a9c0208611000a0104c01853700d60de427a870711664754049859102ae060cae387af0fbe105c172843c829b1ebc30e414980e6053400281490da9088e8758618829b001429b802100d60de4020814d09ea52840c991d504e6024c2cb85912f6a0af4b8a89e12b8d086615e82b9087a48f43cc861c83230db47f7414d80e60014b1080210d4e14dc0a6911500d60de402092f7260a13d40c985f50c3647541d381e502561144255414d80820c34a5c830d073e12340c8840680e700140108073008201ac8b486cd0a1214dc1bc84f51166043c8ea85912b8e1f7c8b14073800a2cb4010c14d0da600140a6959103d601cc010822304f2127c2c998e0804300140f59821029a008403993050a6e08d410c95210da21f043e842198a6e1664b9d8319043108d60a68005073e52b40f583c32d6e42a41e3851d3042008403993050a6e0a5c36887c10f5e1cdc2cc84dd0b62566c26386771bb6) (ReplayFast.packedGroup 6 0x1bf400e85150fda00142fc9821048a04242489275004e048cc2f8769043a4fbc3694123803a49d400281090dfa197c2648e4f001e05c4825902d0f3a4edc08b81cd1e21009e0028f99003a14543f680050bf2197c013880902461324727904b1eb2071408bd04b00a2174c08b41238922197c28a823701be039c727904b1eb23aac6e781c500aa230a013c01d0a2a001432f80270992393c36a904b1eb201443ce85d3038a045e01992be804f124400e85150fda00142fc9821176a617c08b80270da6585c02890e530160a845ee41178922037c11b41118a664f8a056c1bf119e4f4497e403b8396540c84982ea803b001400e903b0dfa413a00ecc230222198c0568005003a045c091803b0a3a259c37f8fdb033a3b6201dc0ad022200ec00e8005022e1fb434181230a5e1f2433186ff1fb638642e981cb000a1a1c76c8187126218ac318858503f207f479481d92b1e2b82091c663000a40dc7f085d3024639040e58191310a540c3ce8f0110b24694bcf82d51e9607e4b6798048247174c00289671e0207245058622822f3f1c37f9002803b00ec3f681110cc602b4002818f022e14744b385f902461f24297801d01b256d40dc81dd02be053c77d930b1e89053e53f8a651d6e24c49c9401d8f921fb43418663003a46c410c401d803a2d62091c005206e06747804117831e00ec3f686830222198c0568005034e06dc091814f1c764e1c63e8c830fd237dc0df8116829f198c3f68005029e4e1c63e8c830fd23d140de8116829f198c3f6800503964e1c64187e9022f045c5994123800a4e1c71f87ed0fd214bc3418663021a13940918e9b03962ccc2e998852a06395c42981d911fe086431841238fda1fa4331820302462d64074823b048256f420c8067029e0dd41788322836f00140d38663206e39042e98035039606dc74f80dd1b8251e4c4292bf10b23c043ce8809234a5b3c12c81f903fa60147a541b78a62080c4a293e6834f198c3e487f1206e39042e98191806a567a0c7c0ad2001045e214843105763052088c03b1f0a02b63818c2301590386bd4801f2d7502b601d87ed0d06038400286fd031e06440888fe71c423dbc28e8967015a3b8443a8da282231bf4c0880dd0166197c0d382d90222147406c89672b6a35b40dc8116834f197c3f682f70d2a1b448828e4f01b256d421b82368323063c37e8e2d285e3f3a0c7c6fd0cbe063c0c88fe71c423a1c7b782032822368c4b384d31dc253ac79841918dfa197c3f681910dfa197c0db81a727ba393a0dbc52309da55ac17b89030d2a41c4368966f0f3a3a8c6ec974112ce396a0d3cd491b8e14744b38d6d033b072408b41919a5e148c7058f8f195e39bc28e93dd0ba6583c052956b1eca24144d09376831f148c32f8e8f1c5a402c7bc8fcf04064f746d691d910ca469483b89671dd5038661180e0830f21549f340e18dfa00ec0708005202a024c06e80b30cbe00140c3818f0222325c63e8f50831f00d4291944b09da373a0c3c0350a463e3c6c384ed2ad658640c789050d2a2154ae094bd0a41038601d87ed0d06197c00280e1013e001480a81871fce06447b780ed039607645274187821a139c8168035030d063e764989b1f1d061e755904b1f32054e0e58433030e1e7468240e1a02a027c69693e710a63aac88c8f588077038437f803b02a63f7a0afcc8d0bba3d120a9c6fd01c1053606e8fcc81c3045438180e08207037ca7a8347068612441c2944f06064b64036894d1a0a269c3d789a4807753dc01d40e180760014a7b8fec810f001480a403b82a6021c002903d00761bfc7ee4087829a1bfc0a6815f02a600ec61181031cfe51440708d9d010e5d420a6c15f02a600148018c23000a259c8d8814c82bf057c37f8c230076054c70c8e7f1fb63f1c0ce86b51e51057e08a81538e0600ec7f486fd02a61fb4c108027007600140af92190e06197c7e78e871f46368ca0881f90416063c8cc8f3082bf054c3f69821004e00ec002865f0e0634bc28e8fcf1fce3a1c7d181c11f4e614479898c51dc1054e611803b000a054c37e87031fd5054e01d87ed3042009c0a986fd000a057c0db81a7000a07547278703001e3f9c7ec8c1d0d6a3cc20eacd2f0e06070666f8fe7014a368a0d3c005034d06de3818e86834f069c3818e20834f197c38181919fce1a1c770418f8136148c32f84a109da0154ab587030e863b820afc7031f45054e01d80050dfa1c0c7e7403b975e00ea0a6d037034e3a7c7a598c51e01045e2e98a7e822b0014820403b8076042628c87c503da5b3c94c40a98a6641c428187a6810f557cb0a94fc80fb0264838889f0dbe45ea01dc7ed304200140439105092201f4c2f802707e6039c1348273000a06448008c1f00a240d474e903b1c7e3d246df803b031d01f6043910919f2435420290e5092200140c880a9087610648a182810b66602403e40a983ca074c03e4087821205c4043409382ba06dc7ef4087804e021c002811701520a9cba381d5012609ac60f811505d9045e0138087000a02a436896cf2d5e08743f1829f04f62cec08ac15d1c7e633c1e440a9804e021c00286d10e9e1ab488a868f07860f044ed4087848a001424886d10d2a5abc3f1829f21ca1d3cb0b84450d5a053488a8cf906fa06e40f2825d04e609b40e9873307ba0cb42c1845b0322))))) (q (q (q (ReplayFast.packedGroup 6 0x144c388f551e16272c4aa4253b0e2517210ecf191d8e03d44e38f9284230a5418f420589e2473203ec07d02b208146eb982109e205bc9dc80551c12392ca618de8840b01f40ac9821040a1b6414c420580aa00a429285f30dfa14549db816f264258849c68f9b040641420d9c4f10a6a565c2c9867725062c24008807525ba1b04262872d0a1248dc32582290fca5eaca39916e80fb01f428a86fd2c4239420b7c51509e205ba03ec5250db2608437e8515036661a4429821120e207142ec807d22f61404196892f24a506ce28a86d32c421a9434f8d371eb60ac410e41598a2a003c37e9621205d048e0438123000a09440ac82ff1f326084278956f0b0a0c0ca3c885311fe072c33380290a46174c21981b30c5608143f8825284a3001413d42198cb2148c429885511fe2414128821882b3056417e42ffa85e393a065c33f2922006c06542fd801e492481642e58a4619646104123810e048c17280b7000a0bf4727416f8a6a2c240b742fd84f600a402a8527304214549db82ff1e22141c0e68f590ace4e32107c53b041e13c4584420f89e222cc29b86770b264a0c10786b928e611ecb2942e58246608407480b7060a0014293800f05fa0b9406d947b09ca0c0c9dc8ef68607145417f42fd80aa003c71b8515276e37ac0b48fa105fd048e93a9821061a0bf418185c1000a048a181c6670606149cc2a93e309ca2184693892715a50c0e0078303000a4edc72d42fd8a2e070c07a831d0b820bf44e38005196205bc7ca431d8676001418e432ba50601d496e431d801e3a64333802b02d213c4693855f2df24f449ce430d953a0c260028f58860b00147cc4303800a3a6217fcd3302de413a17ec0051cdd02de0028eaa810f36ac05b8baf016e50bc04342f78a7201c42cb85930721021e7bb80b7010e259c8d88e8d0a4a3ba402a94531e710bc63559156853b174c99441458b8a5ca205bce2b016e36aa09fc4e518d24a0c03a813e816f0a740a28087016e0914a3c86fd01d2214c83882d71d1a610cbbb40b7801e3ddc7fb80b730d241ec6738f392f7a3ba205bc4910a4a1b6442990710dfa3a3480b8055016e1eecac88681270e07e4b67882d2d5e48dc3f54145828a1494178947b15ce199c0a2852528f2214c47f947b0dfa1b64272984900e231a409f900f06860862178c00f1eee49247fb4145801e0514a3c81cb10a641b40028ff918fa5f7c6418f3b03f25c020a2cf77001e0bc40a28ff685e3003c06f895a85db16acab7429d85da6084007828f192a5c3cb478ff719ce50f414e42ed9c5636ac9648ee920f6214c8388e8d211e610209fc13f25ba5642172c66702d2479c238907b10ae2134429907100620154c20807b065a0e0a16dc8e50bd62dd216cd8212b7a1064191801f05260a541ad8c3507a60f04235851f2f5214243e096b90dad0b5607a80390bb206fc311925b252a093c85b41078a3a282436a86950f3a53fc25d4017851e47d40208425002e041cb8a938a807b147401e915714121b543d984312c6d0b3e020971501190b2e2928e868543148c15042c5801e3fca08ad073224d024e002809302290b068af9068857b1c04755427b801e40b208ac115001e0af40eb827a857b09eca0a82bc856719e415942bd822a0ae6007800502eb1c0481641218bb203d495392510c120474090847d07c6234c43d81748567087cbc841d7a82a3f5a0c2c48d09020f6a095d415044504a626e95f30a1504569838fdf1c7e09ecb0e811504f604a481c81c5057104a60dc86790f761254bd98129105a1f540af941526ba5eb40028b050256075c1938185162e0cbc77d41d7856607141628ffc830b3ec40e28f1c825740dc0e282bc822b09ecb0e904304f619e43dd84952f6620b43ea81153042057a08ac1150f761b4434a8b54822b0794095818504f61eec33c8495105a1f54bd9800526ba5ce415381150e6e0dac1b6829526fa2bba08ad3bb04f65054002935d022a4bc40eb411585820452162d01907de3a6a160d41526ba3a741f7901c857f2dfc01242bd9e9651bc78042bb843e074c14141d7a006075c7f842b9af5a3d32159cf4b1e7e398c1f78f34854f0eac20a42a58066592a150c5271d4d09ee13d82a109ee064c3408b1906f61a9434f85150c0e6084480873684f709ec150cfef000a1e4214fc105271509ee3408005092a1eec418882d0ef64b84b1b86d084f30c9c1f741d79f8e448c745413380d600f4383818d03ae03fc16d813313620e2213ac00f00924f847eb40e3a0e2038a139c53f1dbe3db43098e8484df3f942e98659310a3b7a136c18903ca0a1a135c00f1fad09a63b684e084bf058412ec6610c25091e0078ff6846f14c406dc02901b508d600790228447003c71a4219aade5db4897421783ca45b2106c06b0aaa15445858024833b14e4038956f309254342cf85a50d1a067416541d581de426a09ec161027907060b48afe8027007c00941b7931a183a0d3d297299e160a0cec9b70b3e209c1728510831f13c4ab74187845e01420b8c5152569057e30393ed06f5009e013814f800a024a091d3b71d91045e85c8050804f308c01386fd003a001408b984727ba2a747cc8dcf1eb247747884117804e1fb4341801d0a2a00142fc86fd0cbe393c7cc87ed2096072c11781170f3a1fc440082bb0da2304c35287a2804f) (q (ReplayFast.packedGroup 6 0xaec2c9826d041e05547408e5f21de394a0aac4a100aa02740dc93e710a641c4a6281551fd9088e74082911ba5083e70d8df121de377a04ec283013a0a1a0f8c6fd205d077e3dc84ed1e2e56b20dbc1ed0a725b343d84021984600820d6cb8927b5068e0028e4e808b00148234021804250bc02241319f2a176c78640cb801e17042ed8ef6808b00140658021005604c40228eaa82ef0744a33404582ee011472c88751cd9011628e8177008a2adc8ab81b90a4a00bc2768e6d0cce516448288e9096e1a5473289270bb259aa0bbc4ed01ca4ffc9b981d11cb22ee47324131819600845d7813100aa00ac27681770bb65a647858ab704a505de28e802f09da288c3db4131805600840658baf09da04c40bb8f990bb63c420bbc4ed156e3e64c2a8f5882df149c2ec88f7010a21840aac6df2a8904c6015802101962ebc00784ed12ce147409893fd195104c67638ef530aa096c75d4129a5e63c42065cea1019600840158baf00aa13b45728f8c819700ac0108baf1d42003c811851d09da3e3412d8f4f27ca259c7824021800a04a401598210262055401080cb02de09ea065c2fd004313b4986802f0a4a51ec01080cb02ee170429c833f2fbe320ca488acb05f606a40d6801516fe052ca1d8ec682ef1704290833f04323e4a065c4ed0a4a51ec0a285c0804300bc00784ed01be4924bed8177120a215447493e730d212d42af80cb03720084642833f0d6505de007967120510556007902302aa05be0a2834882ab003c9249022826304a40158e470262393c0078e350a7201c429281451c0e55ac48188ff1c965f7ca4881f916fe57d417241458a720512098c129001e492471a4129805613b40868e4f005613b4094810d044504a601584ed021a375c015812909da098c0158e47025213b425786fd1c120b5cc2a945d0cea37ec0fc97a08153174cb3880a9120504a66eb86fd1ca2127401784ed025223a43c7412980aa212c430951d2f72551204ec1f902c255ca03ec09d214100ae0158fcd00fa00ac0d14123824604a203ec02b02de01f40aa826b0a2601c41aa915d139e47ec078813113e9055603e816f005609ac29c9821036e05dc0aa832482df00ac0b781a384ea01f20b7c16f00fa00ac00781a31fae60847f4923b02aa3db43308272834700ac70f416f805601f400798831fad01f6015807d1fc900ae0158dab0056083cc10802b00fa371427893e10ae6183c0088015168e09a44fc93ec821303d410581a3111653f2015c109285e042403e816f046a00ac0078e8880570b1428d800f03e23b8c57392230b8205a4015800f228e4f941968f3303be0bc211ac0492aaa08d20b7c10900fa6084611900900924f847509275153a01249f0816f15b201249f0851704fd05be02493e10a2e4e647628f1902de455c07a8f8b0372271a13fd3991e090426002810884c7375c72582631c11042603e982104fe0424715800f20123fdc80a833b06820d121a4c53900e25f7ca488c7d270e0d1e5bf96a504790d1628c85391eee0d142f28510868b00a4807964d1e710d0628c85390bbe144219dc0df2fb648c4a4d90a3092e07e485d900f1e721cc4774410984fe01f471581091d1a003c7bb90091fee146419d962f038e06f47748c291e710cee0fc8203130a403a197c66f2b11042603e827f02124022195d2e1087906de27881b684ff01f413f40dba2fa52ec19e80da82ab15cc9f084f10c1e19f45a3815484ff308c13f42698ede09a213fc2092d8e412a013ce4b004e3942120d2e12b1e1eec22041b58f764ea20aac69f0d4a15cc28a81b5292e4fb206dc155048101f603e80db1b41073e0ca91b68367013caa986a30b42131206dc07d04d6036c03e8fcc8203073c0c4926d071a09fc13e850d084e316409b80110b3e040206dc07d01b600140d9431d892a45cc22041b383660c74192c53900e213c4ab782f701e20124c178128863b6084b668539063a06ae024915713a64acc0d5431d8a7205dc28a84f101c661220d9cc9d2cce06ca0ead863267906ce29c85f309e26124ab795f30b224cf45ae85f129661e6419240e3a1321b4a06dc07d01b6075403e89cd01b700147428e1f01b660840b78fe881b70b2c07180db1ed9038e18e81b306560cbc72f986901c6214a197c02900aa141c797432b9ba637c4105955f10c2221495393b71bbd0c76002831c836760840d98fe88597149c165431d8a2a0b1c9cc82d8858f013c85c86a9051e271416340cb8436032a186c00f1a85083e0078db4810f2154442971928ed01f6043807d30320c320d9c20f03650c360028dce843b41c46c28dcb0406087414e43038d4a1a7c00a8b4713f21cda17fd6210db90a660fd84a8843b1b7ca974123961208fa089d0a30a7201c410e407d810e048c03e815905fe1b642f9811309e255bc2cb98492cce14e418184f1309244bc1a182988227608429c96cd02250bfe27898492cce1b642f980df294a526c29c82ff2965044e28a8112843b08741c84303847a0f3c36082ff96ba4cf211fc515047d0a6628a92dd0da508761ea815b09c60dbc360407d82b201f410e9275153a611c73684f120ba349c2af86d905322b0c752421db042056410e807c853313c41959596843b2a7493a84f11a4e157c32981b9308e015428b85250be605bc904823b2c423e5c341821d27d6) (ReplayFast.packedGroup 6 0x8c4554414580421c0c02284ed000a051434a81a312ce1b443dd8f9d0bb63c520a3c0052095051601784ed096e23ac48394591f31038e09d80451572068a022c021008a0ae206fd1f521724e2cabc8acb08ca5b92022c02106ba13b4002804501c61c0406f8327028e05140f0934b160a588a06fc4ed005e4644429907110ae213406f80b78e0202da071c0450042608400296cd0a7204ec07183270682059429181df000a1c0c3c141659f7e4d2cadd89ae81c7011401084ed269e1a54002870325f21e0a022c02106ba13b400280450e02038c19381471d464c340a24147805e13b4293836306d6217c8bd41459cb639dc09fc1052e1d038e2769191005e214c8388857109a02dc06fc6cb3081011604f802106ba0014071813b027e03c485181f901be0c9c2b88145008a3eec64b95ab1ea10516a3c8667039621641b691a681bf00bc276800501bd04fe09d8005209604ec071802109da4c3409f8327000a1c0c0288783162e3c4209fc4ed261a00bc002934f2322549434a885b10aa157c45289052ce23c340f28189162604dc7df839705f25584997413b8e020082071c0710a72027c010835d30420014b3d80e301e2428cc2c9431300207e4380859309c62dfc84c87612096027c010835d01e200bc276930d0a423c4442b985d074223acb0f831514da2bac0a38a6905523c8a071c09f00420d74113867701c5037e82785232276196482540ad800a413a02bc02100ae146400293410dba373a02bc02b0042027405280ad1a8e015c6e28d85000a00d4a81885301be37340a98d5681bf08746aa405781be13940028d8500ae370c6e38cb318fa35da02bc00500ae373ca8188532ade1614038809909421494691810391fe061206fc10d006a001408180df2a0644dc0b74103800a36040b7890510aa31f429040df9b8e1bf46e18dc916223332056cc23014a0274010802b015a001425780df0dfa373a06fc005027d02b62c98005015a037c6c08d451b8e14944638d672fe644e4768810c81bf00144638102815b00140568d811a8a35dc6e381bd01bd02b60a280ac820704ec081930d1aba3094a2540ad815a04340b54145800a0512081cd3f0bb634ea06fc6fd27022c446e440a5813a2ebc052809d004200acc10830d2dba0434257800501be00140078db70dfa36e206fd48301be06d4ac897770ed611b408196af0fd5029604e8baf013a008401580a5000a526c0e98491095e5eb412081b51b9e1bf416b40a5813a00840159821014a00140b281ed092212bc3e2961d0ea20904b68867d05ae43946e5865f0821059606f853900e25294c2c8343036d0296002809d004200acc1081ad2492029427281951b8a35546e58d7902ca35aa0cad3870a6a2c242c9867711964a0cbd58075032a173486f92dd2b82192a0d6c0211b9e06b428282fe835b0794015809d270e49242488021014a139458481ad048206d436e41ad89ca0794c108c692f5600640088718820f199c0d68a072f3600e408341ad8942372c09a8d54830b174cbbc93d282df015cb3897690a8d05ae69c98551a7d059632c98c481634f9c42c90911f5e580c30440ad821a34f2052c10d1a8d02766d0802198460082042c5df0a320cbc4c296010aee06b2010c0211fca00ac010809d010a029413284ed000a083cab5890511d24bcc51340a5813a0214010802b014a02b407784ed016214d40028593286e289418f83230022104cb0d84e2815b13b4058851d04b602b2058c00f0b82176c76b40ad89da02b478c85db1d6102b600780a90bb223cc2e080ad1dad02a6565853d000a01c42c984e325ba2822052c9670139021604280211fc902160b78245013a0084015802f09da1284002820f157225dc0c2809b00aa021405481d126ee029497988e711de23ac838838b10a2241c8ec954527065474b3882d308aa05ac0b28cd52139029676e8c6318c2029476540a989423cc40548f2c810b015410784ed01623fac76e92f3010a239c36f9056830b3a0c5ce8e5282df05bc010821a82df0084002802b09da027455c82cb001e187c122802f02de39f46648cc700aa078c76b92f311ce23bc838885123b255149c18337066a1b7c0b58165077a224c042821282df008401584ed013a2ae4bc6818500aa086428e8f2f1dbe070c0b742198042078a0c2c0211d0905561f684192a310276010809d0056387c7f2800509da3db4ba2947a813b00ac010809d1fde0554257801c82ab008470f80211fca008404e8fef0cca00ac276930d001e19dc010802f000a055407582cb2ad6241442a88e930d24f9c25a81b90abe2ad40c28ed72f1a3ac20c2c1892f1209b20aac02b09da4c3401081550dfa3b820aac0210cee089cbb3853d001e60840c4817d03ca2c540c28481091a1e8417486fd2e523f6204ec0211c3e00847f28021013a055400782191fad086e0028fec843300ac276930d00423b7c3dd84950d0200840158189162e07941368281062a086c06183e709da4f9cb5082190abe0e1c5604223809642e4abc83a30f49083e29285231fd5055604e800f0042089c33c8fd701c714f4002967b246e5ca428480e2813b008401584ed01d6055424a868104da088c257809d03a60f220aac00f048a13b40aa8fd31c2e39f46648cc7261a3b5c4ec946f30d23c9a0aac679000a0b2c2768535092a))) (q (ReplayFast.packedGroup 6 0x2c10d403dae4200f482a4059800a016206cc005004627447e7400d8016009c002802306ba003406c810f022a0074382895d123a413c293950310a641c402e88ff001e080c6ca82e50ac2162a08ac02701b2003408797f9001600140ae8020821f003401380d9000a002c007802300423fe47d494150066054c80840d9801600148258023015200740058519000a4d0482a40a9801606b2006c02127ba068c005c0270e0202a406c810f0016128408a400b821e003406c80a90e02009c29380231f3e3f2c019813500160932006c0d90e0202a4013800d0942043c08ac1351fd1043e38080a918463f92006c0d90e0202a46118027001e149c0028023004201dc5d48fcb022a385410181350016003425295e9152e4ec42778f2511f204cc85f8ed50b16058c7d040d98e020654054c0b302560364086854509ca128409e80230042009c0078527000a02a40e59503026a214c42c902920e241b4848806b05a20bac7aa8f0b031a06dc38540a98256308c01080b301b2043427286fd001e0014811904d2b221eec054810e81b304f40958c23004e008c028900901b2403a09ec027027a04ac0078c230042149ca0a90232a06214c836907105a23d0c2f5817e8297165411694fa825700849ee814b094204ac61180271c9604d4723412b80424f74095414b80424f740a541d7800a199c3309046835b0084a0a8250832b003c0eb802082ff05fc28f410f9a0a57b2013c195004e18941824027832a00147cc81ad0166009c0ca80210b8201ac00280230dfa04347cd84e50a8a50547c998531f1a174cc428ec7218e063408781b7abe6608c4a641b3890e0cf41be41ad82ae065601380210126039c0078005184606b40ca902d209618cca0a8f113136413a0cac0210126039c0d6800f0166608408684e503260a14afb97d1032a043c0f841ad8046001480a800f0046008437e8ff7202e50540ca41ab800a40b20bfc1f90c7a54ba0aed4150a91009e0138023004238249ee803d000a05747cd40278042024c9ee817f004e065601080930d02127411280e7000a0e0419e92e7060206d43dd832a82ff008404993dd000a393c37e802101264f74073982118a605fc728418babee5f44087c021060e0c3c03584f504d26084002831f067a043c865894d0b2e02a4be741858aca062a0bac1fb271905bea0a84f50c663fa49d0825f1dbd05ae122802100d602cc04f8023282a13d43838165a0224e8412f8eea82b34614010415780463dda0a5c0231c55051e96e84e2828b159416a413d804250540118246827715d43da4023800a008a015ca670055008e010922b004501660ba8fd88047008c02c413183a653ca094c49109ee0dec0af95f70db658940ab41158e023f5a011c02302b1044e0af81970f5e207a052c6490a3d016613d80238042010cc1080a5004604547c6811520961c0401084f30a2a4844352869f00466084035826900865f740b8811301da083439b92f700b20454b648e8104ca3f8c1018129112e4ee476d91570372095c0b091752d4e4df4be7801f052616142c397eb07822bec795835b166104a6838952f065a455c19081b9084a44647954115822a008c7cc81150226008c312412393f2106c0f58293186a10f208ad8210042010c05280212fba157c0b880230226016402180ed022a61fc7f682a1057a32fc8274115804213cc28a92110d4a1a7c011982100d609a402197dd02e2044c076820d0e6e045438086fd1fde1ea4682411589e6349c82e806b22e21374b53969a82270084083d82109e6145490886a50d3e05c4bee806b04d2010c10680a90e6e5f3c2d2917506ea0c843c986d481b300cc19888b4804700840358023012502a65bf936725b90166a0a80208057194432785e70bd206ca010c005001e008406c902c8043016400280212e5600aa052c4f1276e145403885390246131202cc05901520084015835d014a012427540a980b2001429c8071159602a49a592dd3092052c27185a703ea185a054c0592d9a2ae429c800530420084015835d015206ac19240a981525b3403e85390556274a02cc02100560d740028107016603ac05282c7062a5c84b0f805900a1041e0528005004200ac15e8539267a008401580050e065b3c3dd878281b30084380802a814b0084015800513a1015e2bb8056813b55c40fd811480af17940ed80ff00964fec146943b27465bdc1ed4021801e015c0108db480af00140948c230e02015a03ac4e500ea232a02bc0570042001404e80a5027603646e2813112ce008400284a10226072408341139ad204d46a640d98a3a0364ada81dd022504ee02b802102761394a5b88cb0022014c6e2808912ce14940108d6b007212846aa92811af104ee29a805712ce029404e8525004204c409d813d0a8e2414481888520e205145dd8d532362274c6bb85d10e3905164b385250042176c6a682d11ab504f601086671b8904ee02b942f013904c60108d84825300846e74057800a008402b8dce82034d2c56592dc81c756ac0aa82d880eb006c03a832326f60c7a02bc70100ad032e0fc8100816f032c812402198460082022c2f9267604f4040402181c604ec0a380450042068c4b384ed000a02dc520812881c704ec0a3813b01c601142768005028a13ec29185431c9e259c612813110ea5dbca738f190372) (q (ReplayFast.packedGroup 6 0x538c939433584ca5eb40c54331821a095a164c2c904d10cbe073808a8657587c43f432583f60612187c5eb0a210c361ea86c12a2d05e64c88017a3ea107c00b4009801205e2185c0090a590c1e0048c8c860b002438443018012473a17fc009196d0bf60048c2c85e3002482042eb8012343a174c00918610b960048c8a85bf002468142d78012390216ac0091a0d0b4e0048cf085a3002467742cf80123e1a165c00918d50b160048d128587002465d42bd8012380a15dc0091bed0ae60048e428557002477f42a980123462150c0091a290a6e0048d088523002464f428d801219b2140c0091f8d09fe0048fe084f700247ed4275801238ea139c009206909be004903884db0024819426b801238f2134c0091f0509960048dbc84c700246d3425f80123fc212ec0091ff9096e0048ffe84af0024800425380123dc2128c0091d1509360048ee4848f0024636423580123bf2116c0091e0108960048efa843b00246b2421b8012379210cc0091e05084e0048c6e841f0024761420d80123b620fac009200507c6004903c83db00246e041e3801240da0efc0091ecd07760048f4883b700247c441d780123cd20dbc0091d6d06ce0048f4a835b002478e41ab801232220d1c0091e8d06760048f44832b00247a6418b801235d20c2c0091e7d05fe0048f2882df00247ef416b801236fa0b2c0092075058e0048f8482bb00248214159801234420abc009203d054e004901a829b0024777413d801236c209dc0091f5904d6004901c82670024718412b80124062092c0091fa104560048cf2821f00248104105801236ea081c0091afd03660048d9c816f002461740ad80123e92054c0091f6502460048d8e811700247af406980123ec2033c0091d9d01660048fb6807b002465c4023801238fa010c0091891003e0048e5680173a74004c009000a008c010803d202a3aac03280dd01263e64007902d0a72002c72780351846412ca3b866710a6216447f9091282a13d4827956f2be6148cb6f85851e22546c3858f58801700f4002800900163aaa01ec701007a6084002802100ce016403280dd012633747b6800f1fae505427a85391fd257cc65986fd1e5e3fbc385826f0a32179433d948f0276067497c405980ce00f404f80090046008403b8e85167a0ed42728e9700d2160402c80090042505475285d30cb201ac01e8035094202642928e6d28ee621465988531cb2040c732858516161c2a02cc009004200f404f8023076a016474b406980121bf4c298eac80cf00240118021029a3a3202cc0e70326062a01ec701004200f44478058807b008414d803c80b30024010803d27ba3a1201ec0091bad003619192cb0049002e44780208013003404f800b0042002402080b33042001401e835d012603b403480912172308c033808b24c2016434a835b09a20f5c5b99380812301a4059800d013e008401e835d012603b4007800b001200140118ff900d6505427a863302c901a60108091007b003404f800b001202cc0028021007a0914034806b282a13d49d08161031a02a405681d709a24f9c42c91a52756413a056c519007a01a4010800901660914035800d013e13d49d0818d02c250540058005268228ac82786131e2102a6006800b0012001401180211f9e0c2c0b54069801e002c0d5403d80160024002802100d201ac27a80a9000a00f401040a9af9a3e62034c00d001e002c01080090082149c00280231ff23f64bf085c1006a0c2c073815928ca4b34812903123de199487c403d81263dba006c03d12ce02b401e80690016001401080b7001a505406c8f11209e02a482540d9b1960082006c02106ba024c00580052fc2632c00640b780d2001401189d0815b0084034809186ba024c005830480d3002c0108005007a4f747f6403d8016068a006c00f000a02da005c701016600340058245007a027c076800f001200847eb806b02dd00f601e800d0b69019e0108009008202cc002829e80b3008400480410166608400290b9051e022c93082c306b60f541eb806905be0b3a01ec00926ee003401080410166001401dd1f521720a3c216808b05850036006800900420c2c00780b3304200f408684e500761c1c8638cff003601a403396e707b606cc0f8403b807a02cc006810d09ca0164004802127ba002c122803b00d609a49d09821004242e419e883a8077003c12296c311e600ec77a40598012008498d803d0166003408684e50a3200249a0802127ba002c007824503e201aca0a93a102c21bf4789825d20a100f6006800900420c2c005800f004600f47fb9009282a1c1c8078ee90062054a01ec0230a324d04bf8400d80424f7409280088017008400480b3001a1704035800b013e13d49d0818d282a00f402c8f931d8e626c7c64059801a170401094150046614c00e8f9a807b00340ab402781da0414048400d8042024c0738009061651940078041248a07c2005c0210016024c312400b80424f7400580e71c11002e00490a100420104185886d0b82126c966400980160014087870320aa043c0598027048a002c006803d01b2027c076800500420144b05832710a6216483891a500b2505431980ad0cc2080c9a6952f00120d941b3906904b21a5497c84d080b3003c02c40a98a4e061201ec00b0152043c011801d000a00f4010410f801a) (ReplayFast.packedGroup 6 0x36c89381f92112014c891807f009e03841568107022f50544c2811704c5041e14f80aa81b7001417880db01c2058a06dc10701b601fc08c94150a6a26f408b8105003656a408e411981b604641ac411da2a22164848807f05325b7c086411981b6454442c909110a641c403f811904ca5b7c08e4119a2a2214c8388119023b56f40f0832d288609b208cc19b01b6454442c909110a641c4b6f8128822f50544659149020904360c594150345041e8a8885320da41c42998107021a06140fd81a10d2e02ea086c031070d041e8a8885320e214ccade832d288602ec83a84cf02a5036e02780310502036c12f938f03ae041c83d81e104b9041e0278031271e26ac0eb40db809e01fc13181c70a660384059941504b6080c06d886101760cb48a88853223256f40eb40db84b62154442907b2806097406d81d6814b1d943b384d505a501fe03f816f00aa02944299071000a0802052c07f01c246448a8837c80ff01fc027825680ff03840b1915110a641c4002807f05e214cc8bd832d022d01fe0b480550062454442b884d00f6214c838906d09fa21c40e380b3021a0d7400282f300fe029429981b303c24dc40f140a5a2f60cb4181407f89620b7408f404f809e01fc047d37902d501fe027800501c2027c059811900c201fc081808f015501fe08c8061009e01fc91585732e260ba409e84f1032501fe08c8061014a013c00280e10062027c05981eb00fe04ac047c171020e03b203fc1190062013c05281eb09ee010c594855f038e001c029800501c2042c04f80b328ee0a6442b887100fe0474ade82d902c245d41ba808e83d701840298533020a04f4a3b959710a6099483888ff02bf19742e98203053a1bb4a21411981c2058c0528533009e057c24c80a50a66057c02780e10216027c03f95bd02320cb427b80b92bb604120afc1c7006205d208cd821014a14cc0278515000a042c05984192b7a0b64191832d003e005414a80b9098a4acc430885520f60b7c082823f2f52044c08386490a8101fec1081f703160b941bd815f0f5e106c03f40a5809e001407082cf058a0a840f6837b09ee010c9158b2903c6157c14c8d95036607c40cb93ef014a044a027c00501c200c402a81eb009e08140e3816904fa016413f82f9023109f60f5816f01c207ac1028169009e0154018908910c62134b0f807a840b001416781df0a660cf2027c1eb000a013a0f5c0e102c63c8400282f101c2027c059807701d214cc8bd832d00ee08bc1a28316825307740b294150ce204d2070c00505e209f40ac98210a660cec196800502520154018809b01660c8418f81eb0812007c1448015052a214c959907120da47640fc80e1160a077407a924f09fe20ca070c51501c20ac49638737267a08149c885408677095c13e832d02520154018809b094207ac429831f051220cc07a8303ab7a077213ec00505e204a4299917b10c221540f5d07b006209cc33e81ea8403422417840e18e3e1cb421280e083d74f1c19d41b5839a2d32091d8210ada04c409192c727da4db414a8368824715e43d789f902460a4c45c83ac832714542618303098104c628a831f03d60802094c16b000a09f40858093304204c4150812903e904c613e8257012612448c281933042039c085839306f613dc094989d0ed60b7c58c829b2c4a06d40e686570ba60aa4084813105c90e6e00282f084fb05ac13e809285f760b4891427d84fa46140c9982101ce001413981a9050a5f440ee8165270e27e4c62865b0fd606d40ae427d81ce064c24881d304fa60840ac92392bee06a6272986481ff03fc19f8c8329225f7c56582fb03520054a1d40fb84d207c407d815282b75b3429c8c8329225f7c233823d078a056c5bf889c873307340e281b6837f07240df439796060b6c0fb42af85f200b442688a3055e4cea1b8c4750e7d048609096f884471b7c1b840df8096088c03680de872b024c07381e513e10e4e049982114c50dbe049816a868716441a1417f82fe0dbc06c413985ca514c1094095827202541d08586837f06fc0db4391838a0184283800312ad0e36a8184ac871731c41c4c03502c60e1e9c781dc870b072c4bd438389f2173a153c4a124cd06be0c681d9054e06ba1c0c1212edd0b26090976a834303d40dd81a0855b61c41644119864e0464156404f8166013a1bfc09304c90df62b881de86f3279c288436790e24e720d7c0ff03b219fc1e68419035e591c3938295238e11ac1b34377881635e21b9c0b304950dbe014938e86db05349c781b686d7624411a42799e8209e478f43699f82586a171c4192b7a0b8c60f4367a43e1c2a1b2c861211106be07f81d908320f3498e83d907a606ba192c1bf03960aea14fd123064a449a027c04f0d520a7a1b1c1df067b0ccc2b88276849710640ec83cd0646005412540db81b60dfa125c0ff297a56f466081d9083217b419e81af2c8e0c8c1ec824a86c34e3c0eb435f838e0c021acc1dd2f4e05921abc1e1035902f683695d901790d560818a9d089e062a1a7d5ab30290d2e10e98c5031504860e18120808b00b402242d9ab560b621a4c9c314190d161499366836317b40d840738bce01ca1a1c5ed2b3105561db815484930e4c1244341872a2602130c56504c10b1e36c82c686772c1405041a5807e41ba05ed07120da02f434b81a4866f)))) (q (q (ReplayFast.packedGroup 6 0xc4002807f03da04f40308977043a0d9430f8335110a020c49380390aca0b2203fc4af15ce015c97988e7033e0bc202bc02f05e20d74059832b05160aaa027d2f311da424443988e720da00e42b283808063095c4e680278002008a00cc0e5093a05da00bc1d129f22af2000c39b0a661b6400c8001002e01fcb9c8031020a0ba4b8985df010a1464337857718ea4f6c09e8e1302061eb4030818b00ae009c1314031806200a403f839b0db20064000804f010a146433785770ce64f3c70981b90142214c8389273024a05fc0ef404f806201fc00b839b0db202cc13d8337027e01a2018c07f002e0e6c36c8019000200c40428272806302cc03f8019000200c433785190ce615dc7098b9130425ce49ed87ad00ae2b9c198403184e6005e00b82ab009e00c202bc57b06a5013e1cd853300aa00a4046804f03964e340fc80190002015c0b681dc811b015c00c800128de0772027c0571e320dcc027406ba81602aa02bc39b0a6600a4c26885320e245ec196906d127e01540e2938d03f623c442a804f0db200640008345063e006c14a940b014a032c27293b915cd013e0b78029073614cc36c8019000202cc1ae833324e60cdc13b886110aa6134a3c857128de04fc0d64027837a009a018c16b00330e6c027805100ae09cc0358033006202340b1807f031a00640ac8094811b006404e80b3011902769dd807e80d701ac027805080d701ac02b827280d701ac00c9821013a13941428164813b01fc1ca801901660cc204ac0e730421b940d2406b80d650540b2406b80fe006405993bb00d60236272833080d701fc9dd8019304204d4035825702b205941c4814b27ae432a035c0330166431c00d831f065a41d44308855035e148202bc07f263648ac12b807f18e201ac02b941506b101ae00c807f2a22058a02bc01900fe5444915805704a601ac055405780fe015c09a806b803254441c54057a45601fc638805700d600cc1b0825e80d7006419780ad027650d40d6405780fe006402b81a9031a2fd49cb4057809e01fc31980192a2231c4915853304be075c12980ad00c206f40fd81ee809f01fcbfe8018804f00d40ba4019804e00640498095000a005c116820f041a019c193960b07de214c0a69071282a0daa013c0190126025404f80b301da18cc02b8027000a02cc0ac982101c5009e027802702dd015e049809f016603b4319809518e20e24027c00502ae0494055809d1e85009e2658035004e4e3c02782fb070a09e2027c035004e4e3c1844027800a013c7cc4019803213d403580930082001404f80b3004d00660498095006a001400b80b3003208b4107820d029a0bec053836c80330634049809f016603b402080050166015c147801926fa023204ac25701b2005c27b8095277208d204ad22b0166024c04f80ed01b6005ca0a8095041e08340a6912310c22154112947726f20c2a06dc00501b2005c0f88093045a07d4a0a82cf2456055c0f1847716c606ca06cc0170126036412993bb041d0366002801701b208b4126922b044a3654018855f25d20c2a06cc0b3013e024c0768257012b063401f89f3301a13dc2bd80190129032e0148055002e212c4308710810f15bc1a14057a1720a3c930802505ce0d6a000c1650002021c1058057073614cc95081bd002e0aac048c84502c5015e02b81dd02ca0004014913104e5021e0ee805782ca078402b407f802e0aaa02bc273000208dc1cd853300ae0d8c1cd80b30db2074c1714057800208dc1cd86d9002e027c059805703f2021c03f87c90cb62a6c074820f0d0633043f18ac8810f608400b80b3010e092c1074087802e074c11981890426074c048405780020e6c299964f10ca24cc02b807f01961a0404340cb8a664a8400b80b304960c02043c39b000214ccb2788651266015c03f92a10372608400b80870426024620c81b125aa0c72043c39b000214ccb2788651266015c03f8493105e5ef203fc237002e076c10c82a92f79015e2e98c668003099403f81030406027c05980e900ae036400b821d0496062c11d8377037a44640f98853020a51dc043800110c24e6a03fc05701b25c4c00b821d05d20244131857b0312085c0f2801f01fa04dcb4783a100fd0246b898017043a0ba4132803502aa21140c591310209015e02b809f01660d740758017043a09941cd91e1020a0244429907110fa448c893818b019604f2048c35d0166582c04882c704c60d3c9f3405782060e6c132989110c2215436c80b32e26005c10e82e900ae04f42a080db03160e44bd38105115e098a06dd713002e087417480db04c615ec11f925e81b70d7436c80b327ce029e0dc82e280af5c4c00b821d05d24edc13197a72a06582c0c5810500ae0242018d4770062214a03fc34507b5013e2b883ee806323fc838853302bd005e06d80e101660d7402780050216005c08b885320e20b64083401781b6005c1938031038e029c4299071020e0d74002810b01660b6200bc0170736036c1ae804f000a038408580b3015a022c04e82d90359005e07080db009e005c430885500fe045e256825280ff3c8400bc28f01b60e6c03f90892246014c083811705a204f408a8041002e009208bc1070736036c89381f92112014c03f804f01c2047408b8118823b0a44c10817902050466c4882d5053605e413241078736) (q (ReplayFast.packedGroup 6 0x6374107406b871a214c42b885920da21c48d2909104c208d464381fd0cba59b420480d504b100d6029803500160374049805d00aa066c01e805f00ee4f3c1398075071a214c42b885920da21c4848807d045a01ac3ce87bb2daa19a410c407d8aca048203ac00b00aa03740498571041e15941cb406b8016176406e809300aa066c01e8065071a214c42b885920da21c484882610dfe086433a8b07064e019c020828f00190176021825700aa0174011406187425cd202ec00b00c2063409b8273272a007c9d28065007e26e40bd805d074201ac2ec80350016019401f80dd01261484429906d001901ae172973480c3002c06e809302c6002c02a939500c20084aad834080c3002c9d2939501e62724021803500c25654103801d0329018600589c902c9017e00580dd02dd017600580dd01260e14b78804c80af52dc0f84055911e002a029c04304ad01360e683008087010c27b8b2880970d7c0e4821a807b00f415e8b05041d00f601e82bb0376086a01ecb05037a06da019c7c90a5e198c985400b8002002a001c521000600cc0d693c1015100de63e942f01ba0914013803729220a54149801b1906001401e804b0a725f7ca058467068d012e09984a9030900de0028245006d00f6a48801b000a0cfc12281f92fbe034c29e80fb03fa00ee0d9811b0309009e003825702d6001c01382ab000a01349dc93b70af662e42728695007a00ec0b7403d92ce00f4028804780b64cec4258855263e008a01ec133015604eca3c8327055e215a013c22f04ad001e003803d02d6058c0138967042601f40334027895e009c168814d0266045409d81cb01be2b9cb114027804613a400284a10132018c0e594792d424e0442988570ac2158c34a88f1109a5e1c5ad82ef02ce011cae58247004e08b2023c8f10ac6158427484a105860164013c8d90a5657c4680889f2cca1ac42eb81e6800f058c01e802702d6011c0b7800701e2259c155400785f2008c28e8967144a02bc0a6832309d2016c003868a808f0a5c013816b013e03c402382f9064e2b2c534831107ea0fec2018a7d15020dc45454047804e05ba01ec02702d6011c155816f000a027c078804b071a214c836803d05f20c9c96d403d800a012c04580050096072c01e96cd02aa01c429c80cd03f20bdc0d684e324ca2dfc8e5404b8a7201c4067834d2d9a0a3c025982105ea037c17b8146808f0aac4b38022804f011c15580712d9a608419f80052922320c14982952816009c0ad4047800a00ee09a803782360bc2018c14d000a046c1164027810e03fc212857d004d00b633a82270312460a00cc001001e15941284017837e06740dd82248003308c0008272800f1a540a040018002008c0038baf003246c44b3839b060e005c1078235036e06fc32e802d043a0444430851d14c9005e8d882ad073614cc00b8f19254e2224432802d23b2040a016d3dd000d005e8d882ad000e0e6c00b81a3254e2224432811127ba099200bc00727ba07fc32e91b112ce06fc1568307000e0d741cd853305fe062c05b82fd0696222483681092616005c43288970f9a516c02e825906aa017c1f488dc802f093413181ff04b5001e4b3839b02de0ccc00391b1002e083c78c8019295609a200bc1e9236205bc00280b30a3a61144af8653002a27e418f937d1f6a586c1ad83d5002e024c1cd83330a66001404d80b3060e1fac121802d036e08d410e8067049a4d9410582f9094221845a186e9169100b6016830707360dfc0d1825b24e6070c47b8860805b0e6c19994ab03b9001e8d88019048a0e6c0b783330a6602cc0df8307055a449c4308865124e2214499802d036e08d4a6c95850cba001c07b9421016a18c41f484730f96507c43b817300ee03bc01d402d803209141568307000a02cc94e81a305ca07fcb6f82ff03ae4de427b81232511009e108873680330e6c018802712ce0aac013853312ce46c40168019000a187c01b805300c2011c2ec81fb253a222443280bb224e0cb418f82950526502c09293dd0279011e0868184806f14cca2991b103b9006600c81030116083c78c9415006e2664055402d804e46c44b385330a3a006403b8055008e022c1078f19005a17640e18057144a426c18f8253065a23dc93f40578032009c4b3820f23623c6407a81c30bb20a44c10851d000a02cc0778345270e5884035832d00ae02e450486d51406195c43090bd110a23dc953825303f24fb42c7864e80d70c7c443801b052a128c035405792ce083c8d88f190386176428e832d116202e2023c055004e46c44b398210a66147409c81bf2c42011c0db82190bb207ec9d88669017a20fc079892508120c8c14a8a090daa280c3ce87530c162a5439b404780aa14cca2981dc807746c44b3851d144a426c057831f06460cb420480b90d16218434a888511d256140db925b03ad00c60138005016642849bb8047217247d401d842d06ea46ba00cc0010046005e02b816f003260840028677002e0b9407281e909220a0c1438229068a51ca00cd3ff055600c433b85650072070c07a80e503d21244141828703f20584441401781ca087c0e880190456005ca008a6680af0014178807f06ba00140598075010a020c018835d0126001402b4085810649cc43088e9006201fc1ae8005016601d4979408386ba0dba03fc35d0126) (ReplayFast.packedGroup 6 0xb432787db0c9a17a4021935d009e05f401f877f2419013e11386792ece14f401695a101ae193c3ed864d0bce17a4284804329024d74bed802b007e1dec224804f0b8e160cc3686ce809f05ac272813500a2016c011932f02dd00febbe85c90b9a13e425e8338805b089c33c864f0fb614f4bb381808057015401f802b009e15444e4802d0b05013e01f8055009e169411386792ece14f439295a101ae0adc2be805726ba00ac573855f00465a8412b405785660122027c59300a900ae01f8055008615e42c98551044e19e4bb3853d304200ac3ea87db0d461cdcb98977d0d8a0f0c3d0403fa5d2013c11386792ece60d403690b923fe030401f404fb042089c33c9767009e14f4284954100aa16542c9935d2ee206048ff877f0705013e03982270cf25d9c00e804e80ab089c33c97670a7a193428485e90bce60d40274053a8e624d2027d5c70da501361378219039a0ae2024c305160a0e641124043844e47ec00d91f880835b3434f9099061a1b04395912f079e08fc11e403f878a0f0c0e74017802e024a01ec00d004500e694592d709ca1a54157402589d24c3200fc53d00150036005851d001a0a8c0248ab912ce223ca1b80890da605ac0b186a900120774c1080250a7a031c4fb801f0ada00f415540258d52002401c801f003a0094155855f007b05a426184e50102212c442940302c900e6394856d0556130c0b484e50102212c442940303aa0592012c01d055657140b2401f82b24fb200ec53d13690036611851d00162ae44b38273001a058a00bc0dd0015003e3998720800705ac005888f0006003c00585eb0462147a007c00302d600742af800b004610640f0827303966084ade8323003e0054064800f04ae4f9cb508faf10b2139434a909100ba010c401400f801660840ac84f700ca044c0cb8131159611b406389de800705ac00e8245000609cc2bb803d004605ac91580408007008c192800f02d600742af8017060e000c012860480070914492892d20da217400140258cba059200bc025064a003c002816b003a157ca0a801704ae4f9cb50885310ae216442e906d10e242440ee85d92df2098430486690a9200742af8faf2d42505409a87410bb213940058063282a00742af806501ba14ac94686c90d8e1e7c4c4891312ea1a74a5a832705560bac8638acb11f60c4c18d8403179603e4266854e802f05ac005853d064a003c00e954b0af60c2c050885710b221c4848803905ca005a01cc16b003a15ec005954b0a7a157cb7c804d0426005a012c05f02d500866628d1a801f05ac9bc800f184609cc0e58021004a00fc0b5402184ae00742af800b2d9a5544b50400f82d6003c00580210691003e0b5800b048a023c12b82bb003a157c007827326364d2c28c821b007a1a5407a8039173612ec13593cd11cd003e15d800505ae05ac00e855f00160c942ec800f09ea5054ab7826b0b0a14bc96181fd0cba5022007c16b001600840a4808f04ae0aec007821a809b12a4127939c80870b7c68d829a808300742af825723e23eba01fc149001500d6b668114804b0a3c020800b00ca009400e4017b0da0dea006c00b001a46c40068257006a005c01185652d12059200bc017001900d62f9804b04364f9c42c9091002e006611a92c30abe007401340178a7a0c3a006c257001a002c00b80050459005e0ee856501ea49dc00b816b00325d2400284e500ad005e2b281dd0be6005c002888f006a0b5a00cc16b2dba5d22006c00d03b9003eb7f804e801b0aac2f9800f02d6095c00b86d9001a157c00c8035807217649f3896f2846215c12783668033003c026816a801f17642f9801704ae00d400c800f028a571497e97490d2a21cc43884e510b224a4a3c86090f3a00fc5a58132807f002ca5b8164801f095c03b800e8033095c03b8565000e006201ac07709d25d24007c007001d00960128555034d00060008214801f0004007401d800a0032009c01d02b90036611804304ae09cc00580dd009a00d40dc8055012600340098053007e4f9c42c90912dbe002c06e809303ee088416d80a8807f08840454013809a017c193800b01ba024c02a8035001a07dc0098273007e017454285650555017600580dd01262dd416d85d12a561e743dd8097032100fe02f80350372015402682a510b24244193800b01ba024c00681f7002609cc10780750aca09a4542966116ea1e74a95400d84e6013401a81b900164f9c429906d06a22b2c00981d9007e01940ac81dd0bb2003412484390da1004e01a81b9009a017c00580dd04e61a54049938109ca4dc402a806500260c9c02990c72d4e6124bf3805d0015014e11080668027013434a827300160374049803503724e04272937100aa019400981f70596084c20c822115960d44191806703060a2400a82c08027002c01a81b9009a1a549c084e500ca431cb53984900a62b2c009805daaa20522009c00b00ca431cb539849031a00fc02180dd25fe172c00983fe80a71a54139804d006a06e402181d927ce4e04429906d031a00fca0a800b00ca55440ee81490bb2608c006404d80aa008a01ac0550046010c12b800b01ba024c611805d04e6013401a805f00160774ade95ab183e030c5258a3f0aca0c9c033403580ba017c02a800b01ba024c0cd803d00a600d4035807d984609ca035c06b0ae2))) (q (ReplayFast.packedGroup 6 0x840b24025802e000c0b4947910ae21340148041008e1eec2af856504ae4ba428a961f006201ec0408a79146a016c27285fb098229d434a8043038204ea00ecc23000a615c00b401b9846004400b800300820014122847100aa19d400a802703ee006c01b804507ee1dfc51e8a432e66295200bc03d1846058c238802d04e6004e00b80470d0201040ac800102ca608400482570ba615949868025036a139409a879d00a6015c2cb88310d02005c3bf8033003a42e4b0f8012808f00440ae402d802208240ae402b80820c9c0c34013805600b4009804f1581011602e8401006d00fe00b800e80770194023403385c2100c0194039806a000c15e403780ee066201ac077009500ce03b803a806301dc01b4017802e05aa017c0050099009e0028048802700b4a864009800a0aaa003c219000b0014004825700b2042c009800704e5004e002800f8006058a003c077000d00260028059001e042c9dd93b7004e04aa002c059001a003c00b816b000a14549db88a928c600fc099812b0276061401483270072071442b80a0800b0034011800f026a079402080050312004c09b838f005a003c01a800909ca014caf9859700c1002602c801300de1a0400b82570062002401b802f064e01a43dd8ac0805f005c0b5802f0146216c42b88a5109a01140284031962e01ba009c017000200140198031002500ce2af800d001e06e40968127006604cc12f8ae72d4100ce01582bf006500c60068031004500ce015802d2c0d00c6007803500b200142af80413042017c340801702d6062400080990052018c051885b10ba22f413982f102ca095c2978329054e1a54036800900624a441114031802e00dc018803304ce1a0400087bb000a2ba45b2824116ce20ac2ff950d0255018e3408189000200140078327162e12548c187bb0276090401880332a1a20aa02fc18929d901660078135001a0244122800300ee012c016883d000a00ac016824500ce01ac271400f801e611c031400f80be058c007810b04ae0164afe8063801e008a02cc00300ee00340038274801f017c0b1800300ee042c038804100b2003c12b9311000e01a2007c04100e2017c0b1800f00050166020807100be058c001805b0216016412b915509ca018c17c8327056a06f42bf82e5035622ba031c07100a101662f980030052026425184e900c64c4400280590a5601d4429885711e22134475845329922d6c93d8aeb0d0a059c3a3807280eb55c41ab4073a77a16ec11c407180e2017c0b1800300e6095c27487c52f16212cb834073a70a01c6454805f02c6000c03b810b04ae001c139405f80e2095c03c805e80e312bc0378b1700bd01be000801280bf017c12b801702d601044bb80512622008a02fc06f00be008a037c041002e05ac007c05b27720144272932e8017003c0054035806a002a00cc0190015009e013800a800f001c005406180c2002a036c0df001501ae080800a80cf0bdc00540118022053a004c01100110196068800a80bf429c005405d82a2002a02bd84900150156a18800a80a755bc005404fa5c6002a025c01101e1011e008849e808300440b7403f8022049201dc011063100de0088314806702fc0054031818a002a016c539001500ae038800a803b47fc0054011801653dc0b1800505e21b64008801d001613c4c24803f031e1644b3385390a2a010430783790d9d007636c9821005a0044005803f02b5004600586d90022608401d81bd003a00b412b80fb2ae2214c8369783190d007600586d9006e00ac01d801d023660842b98d17021e011c07d8033115e00c2023c519128500de01b800a8037293c00d8a32805b002c29e802d2e52002c00285c4805b002c0088257000a03740b58601026a046c889822d21e200b2008c011004500ee005803f0075010e00585bf05d900fe63e800a803b0074005402180520082016c0370057002c0f1811b0255007601a811b0541006e12a8a46802b2e7c0054011a85e002a007c5f3000206e4192886f0095000600580012fb605ba000c04305e2000437f815c800360849ae801b001e164c30f8245044e1fb433c85a50b42168c01597db00120c540008ae70af25d9c29e80730086145400e986d0e6e131400880152ee25df43494001970a2d0456a8b8307e2050c146893b127225d4446940d088e00045b88b87089610d45bc401bafb6003c2c9802b0cf21fb49ae8227048a187c00d802d00120c5427c8ae7170a2d045c18b81051a24ec49c8975111a55641d883b3000100b628a802b2fb64d74004800f0b26161411386792ece010c29e800d30da05ac26084e5007e00b4011403f84fe01640238156805b04d423082cc80375f6c00785950b2601cc01582270cf25d9c3f6935d0a7a091430f85ad0efe16bc004831500362b9c01695410a1217a49f684c0805b14f4906401b96822b545c18b8102860a3449d893910f6223435b800116e20ec487486e6801f089c33c80430a7a193432785090fb600b400d8071225e138c84c800f0b921124367400fafb6010c1138679003644bca4080710a7a138ca5986bb00564d7418a9667119600b4bb385b7001e05f48ff8489080e04bc58a401b805a089c33c864f0fb614f432685e900865d9c9ae803f2ee21e8400d806f00a61dfc2e686c509f212f434992c6807f089c33c97670a7a) (q (ReplayFast.packedGroup 3 0xec0b483fd1465006e61180130002027c0028035002a07dc0138019001205a40b14019802e291c009805500020014519848f006d004e01f800d0046003400c8035003601f402384950025006e117801b002e0104b0f8031007a00ac5b0401b8022308c0068019006a007400d8495005d006e00c800d006a09c400d401d8022003401584950571006e020961f00622ba200cc041003200f4015822f0062587c5344019801a008c03e800902ca095c0e685d30aca02c200bc0170006091400c800d0069006600680470032007c00d4019801a008c6118273002e0014006801d00060914a3c88592122006400b8003004a) (ReplayFast.packedGroup 2 0x44611800500260004003800f000600240068275057200e400580148013003c0048002801f004c0008162800f004c0008007001d00260b48008802b00540fb8018800f308c00b80110026000404f8035003e001400a802703ee291c00d800703b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41221 : (runProg 6 (evenMask 217) (s41221,get4 s41221 0) p41221).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h52 h56 h85 h94 h104 h108 h116 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u86 := (R u118 (R u94 (R u85 Z1130 85) 94) 118)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u117 := (R u118 (R u101 (R u85 Z2736 85) 101) 118)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s41221 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u56 Z3275 56),(R (R (R Z7744 u52 52) u104 104) u116 116),(R u1 Z3 1)⟩,⟨Z732,Z4552,Z732,Z732⟩,⟨(R u91 Z1428 91),Z5752,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2348,Z6934,Z2348,Z2348⟩⟩,⟨⟨(R Z166 u8 8),Z3439,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z826,(R (R Z4802 u8 8) u86 86),Z826,Z826⟩,⟨(R u94 Z1635 94),Z6248,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u108 Z2480 108),Z7112,(R u108 Z2480 108),(R u108 Z2480 108)⟩⟩,⟨⟨(R u65 Z441 65),Z3670,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1014 u52 52),(R Z5090 u86 86),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 Z1883 37),(R Z6605 u104 104),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u56 Z2869 56),(R Z7270 u104 104),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u108 Z598 108),Z3868,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R (R Z1251 u86 86) u120 120),Z5373,(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨Z2162,Z6787,Z2162,Z2162⟩,⟨(R Z3100 u116 116),(R Z7462 u104 104),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3303,(R Z7775 u104 104),(R u65 Z32 65)⟩,⟨Z755,Z4648,Z755,Z755⟩,⟨(R u85 Z1488 85),Z5965,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2388,Z6980,Z2388,Z2388⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3489,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z894,(R Z4852 u8 8),Z894,Z894⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6325,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u118 Z2574 118),(R (R Z7159 u52 52) u116 116),(R u118 Z2574 118),(R u118 Z2574 118)⟩⟩,⟨⟨Z484,Z3722,Z484,Z484⟩,⟨(R (R (R u85 (R Z1092 u69 69) 85) u86 86) u117 117),Z5135,(R (R (R u85 (R Z1092 u69 69) 85) u86 86) u117 117),(R (R (R u85 (R Z1092 u69 69) 85) u86 86) u117 117)⟩,⟨(R u37 Z1959 37),(R (R Z6660 u52 52) u116 116),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2932 121),(R (R Z7316 u52 52) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z639,(R Z3984 u8 8),Z639,Z639⟩,⟨(R u94 Z1345 94),(R Z5428 u86 86),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u108 Z2251 108),(R (R Z6825 u52 52) u116 116),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R Z3181 u30 30),(R (R Z7508 u52 52) u116 116),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3339,(R (R (R Z7813 u52 52) u104 104) u116 116),(R u65 Z64 65)⟩,⟨Z775,(R Z4754 u8 8),Z775,Z775⟩,⟨(R u94 (R Z1550 u86 86) 94),Z6044,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨Z2420,(R Z7014 u104 104),Z2420,Z2420⟩⟩,⟨⟨Z332,Z3568,Z332,Z332⟩,⟨Z929,(R Z4882 u8 8),Z929,Z929⟩,⟨Z1759,(R (R Z6386 u52 52) u116 116),Z1759,Z1759⟩,⟨(R Z2642 u116 116),Z7192,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R u27 Z515 27),Z3776,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u85 Z1178 85),Z5198,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R Z2009 u104 104),Z6717,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u57 Z2951 57),Z7364,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z676,Z4116,Z676,Z676⟩,⟨(R u91 Z1379 91),(R Z5480 u86 86),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2268 108),(R Z6861 u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u118 (R u94 Z3202 94) 118),(R (R Z7562 u52 52) u116 116),(R u118 (R u94 Z3202 94) 118),(R u118 (R u94 Z3202 94) 118)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3384,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z807,(R Z4777 u8 8),Z807,Z807⟩,⟨(R u91 Z1585 91),Z6185,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2444,Z7058,Z2444,Z2444⟩⟩,⟨⟨Z390,Z3616,Z390,Z390⟩,⟨(R u91 Z971 91),Z5065,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1815,(R (R Z6553 u52 52) u116 116),Z1815,Z1815⟩,⟨(R u56 Z2811 56),Z7236,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z565,Z3830,Z565,Z565⟩,⟨Z1203,(R Z5316 u86 86),Z1203,Z1203⟩,⟨Z2122,Z6754,Z2122,Z2122⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7405,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4364 u86 86),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u27 Z1396 27),Z5636,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2307 101),Z6907,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3257,(R Z7665 u104 104),Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u56 Z3279 56),(R (R Z7755 u52 52) u116 116),(R u1 Z10 1)⟩,⟨Z738,Z4568,Z738,Z738⟩,⟨Z1447,Z5814,Z1447,Z1447⟩,⟨(R Z2354 u38 38),(R (R Z6942 u52 52) u116 116),(R Z2354 u38 38),(R Z2354 u38 38)⟩⟩,⟨⟨Z185,Z3446,Z185,Z185⟩,⟨Z830,(R (R Z4806 u8 8) u86 86),Z830,Z830⟩,⟨Z1642,(R Z6262 u104 104),Z1642,Z1642⟩,⟨(R u57 Z2499 57),Z7128,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨Z455,Z3692,Z455,Z455⟩,⟨Z1026,(R Z5099 u86 86),Z1026,Z1026⟩,⟨(R u101 Z1891 101),(R Z6612 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 (R Z2884 u52 52) 56),Z7282,(R u56 (R Z2884 u52 52) 56),(R u56 (R Z2884 u52 52) 56)⟩⟩,⟨⟨(R u108 Z604 108),Z3876,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5383,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2193 u44 44),Z6792,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z3112 57),(R Z7467 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3312 u120 120),(R (R Z7787 u52 52) u116 116),(R u1 Z36 1)⟩,⟨Z760,Z4688,Z760,Z760⟩,⟨(R u94 Z1529 94),Z5993,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2401,Z6996,Z2401,Z2401⟩⟩,⟨⟨(R (R Z294 u69 69) u86 86),Z3509,(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨Z901,(R Z4860 u8 8),Z901,Z901⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6334 u52 52) u116 116),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u118 Z2586 118),Z7166,(R u118 Z2586 118),(R u118 Z2586 118)⟩⟩,⟨⟨Z499,Z3745,Z499,Z499⟩,⟨(R (R (R Z1117 u21 21) u30 30) u54 54),Z5162,(R (R (R Z1117 u21 21) u30 30) u54 54),(R (R (R Z1117 u21 21) u30 30) u54 54)⟩,⟨(R u37 Z1969 37),(R (R Z6675 u52 52) u116 116),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2937 121),(R Z7335 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z647,(R Z4009 u8 8),Z647,Z647⟩,⟨(R u94 Z1351 94),(R Z5445 u86 86),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u108 Z2255 108),Z6842,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u118 Z3186 118),Z7529,(R u118 Z3186 118),(R u118 Z3186 118)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3351,Z7836,(R u65 Z68 65)⟩,⟨Z780,(R Z4758 u8 8),Z780,Z780⟩,⟨(R u27 Z1554 27),(R Z6072 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2428,Z7026,Z2428,Z2428⟩⟩,⟨⟨Z346,Z3577,Z346,Z346⟩,⟨Z933,(R Z4888 u8 8),Z933,Z933⟩,⟨Z1763,Z6459,Z1763,Z1763⟩,⟨(R u37 Z2714 37),Z7200,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u27 Z528 27),Z3786,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1183,Z5207,Z1183,Z1183⟩,⟨(R u57 Z2067 57),Z6729,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2955 57),(R (R (R Z7373 u52 52) u104 104) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z684,Z4216,Z684,Z684⟩,⟨(R u91 Z1383 91),(R Z5493 u86 86),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2272 108),Z6873,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3219,Z7646,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3403,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z812,(R (R Z4784 u8 8) u86 86),Z812,Z812⟩,⟨(R u91 Z1592 91),(R Z6201 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2451,Z7068,Z2451,Z2451⟩⟩,⟨⟨(R Z401 u104 104),Z3633,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u91 Z980 91),(R Z5073 u86 86),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1822,Z6562,Z1822,Z1822⟩,⟨Z2817,(R (R Z7253 u52 52) u116 116),Z2817,Z2817⟩⟩,⟨⟨Z576,Z3839,Z576,Z576⟩,⟨Z1212,(R Z5326 u86 86),Z1212,Z1212⟩,⟨(R Z2141 u44 44),Z6759,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7428,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u94 Z711 94),Z4448,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u27 Z1400 27),Z5678,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2316 101),(R (R Z6913 u52 52) u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3262,(R (R Z7678 u52 52) u116 116),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3283,Z7761,(R u65 Z19 65)⟩,⟨Z746,Z4588,Z746,Z746⟩,⟨(R (R Z1472 u21 21) u30 30),Z5850,(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨Z2374,(R Z6951 u104 104),Z2374,Z2374⟩⟩,⟨⟨Z190,Z3463,Z190,Z190⟩,⟨(R u65 Z866 65),(R Z4828 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u94 Z1646 94),(R (R Z6277 u52 52) u116 116),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u121 Z2529 121),Z7136,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z466,Z3708,Z466,Z466⟩,⟨Z1036,Z5105,Z1036,Z1036⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R (R Z6616 u52 52) u104 104) u116 116),(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R u101 (R Z1904 u69 69) 101) u117 117)⟩,⟨(R u57 Z2921 57),(R (R Z7288 u52 52) u116 116),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z608,Z3881,Z608,Z608⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5389,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2198 108),Z6800,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z3137 121),Z7478,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3316 u120 120),Z7796,(R u1 Z40 1)⟩,⟨Z765,Z4732,Z765,Z765⟩,⟨(R u94 Z1536 94),(R Z6000 u104 104),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2406,(R Z7001 u104 104),Z2406,Z2406⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z3531,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨Z907,(R Z4866 u8 8),Z907,Z907⟩,⟨Z1726,Z6344,Z1726,Z1726⟩,⟨Z2606,Z7176,Z2606,Z2606⟩⟩,⟨⟨Z505,Z3752,Z505,Z505⟩,⟨Z1156,Z5171,Z1156,Z1156⟩,⟨(R u37 Z1973 37),(R (R Z6694 u52 52) u116 116),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2941 121),Z7341,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4024 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1363 27),(R Z5453 u86 86),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2260 108),(R Z6848 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u94 Z3194 94),(R Z7540 u104 104),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩⟩,⟨⟨⟨Z87,Z3359,(R (R Z7845 u52 52) u116 116),Z87⟩,⟨Z790,(R Z4762 u8 8),Z790,Z790⟩,⟨(R u27 Z1565 27),(R (R Z6087 u52 52) u116 116),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2432,(R (R Z7033 u52 52) u116 116),Z2432,Z2432⟩⟩,⟨⟨(R Z350 u69 69),Z3591,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u27 Z938 27),(R Z4903 u8 8),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1787,Z6469,Z1787,Z1787⟩,⟨(R (R u118 (R (R Z2801 u86 86) u117 117) 118) u120 120),Z7209,(R (R u118 (R (R Z2801 u86 86) u117 117) 118) u120 120),(R (R u118 (R (R Z2801 u86 86) u117 117) 118) u120 120)⟩⟩,⟨⟨(R u91 Z546 91),Z3792,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u85 Z1188 85),Z5233,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u121 Z2093 121),Z6739,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2976 121),Z7386,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z699,Z4273,Z699,Z699⟩,⟨(R u91 Z1388 91),(R Z5507 u86 86),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2276,(R (R Z6880 u52 52) u116 116),Z2276,Z2276⟩,⟨Z3234,(R Z7652 u104 104),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3415,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z817,(R Z4789 u8 8),Z817,Z817⟩,⟨Z1606,(R (R Z6217 u52 52) u116 116),Z1606,Z1606⟩,⟨Z2464,Z7085,Z2464,Z2464⟩⟩,⟨⟨(R Z405 u104 104),Z3642,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z990,Z5078,Z990,Z990⟩,⟨(R u108 Z1846 108),(R Z6571 u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2852,Z7259,Z2852,Z2852⟩⟩,⟨⟨(R Z588 u44 44),Z3858,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1222 u8 8),Z5342,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2150,Z6769,Z2150,Z2150⟩,⟨Z3052,(R Z7445 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z715,Z4468,Z715,Z715⟩,⟨(R u27 Z1404 27),Z5710,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2325,Z6920,Z2325,Z2325⟩,⟨(R u56 Z3266 56),(R Z7733 u104 104),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3294,(R Z7770 u104 104),(R u65 Z25 65)⟩,⟨Z751,Z4616,Z751,Z751⟩,⟨(R u94 (R u85 Z1481 85) 94),Z5868,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨Z2379,(R Z6974 u104 104),Z2379,Z2379⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3470,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z884,(R Z4842 u8 8),Z884,Z884⟩,⟨Z1650,Z6304,Z1650,Z1650⟩,⟨Z2561,Z7143,Z2561,Z2561⟩⟩,⟨⟨Z478,Z3716,Z478,Z478⟩,⟨(R Z1040 u116 116),Z5112,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u118 (R u101 Z1939 101) 118),(R Z6628 u104 104),(R u118 (R u101 Z1939 101) 118),(R u118 (R u101 Z1939 101) 118)⟩,⟨(R u57 Z2927 57),(R (R Z7303 u52 52) u116 116),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z612,Z3885,Z612,Z612⟩,⟨(R Z1329 u30 30),Z5415,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2207,Z6805,Z2207,Z2207⟩,⟨(R u121 Z3150 121),(R (R Z7484 u52 52) u116 116),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3322,(R Z7807 u104 104),(R u1 Z44 1)⟩,⟨Z771,(R Z4744 u8 8),Z771,Z771⟩,⟨(R u94 Z1545 94),(R (R Z6014 u52 52) u116 116),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2415,Z7008,Z2415,Z2415⟩⟩,⟨⟨(R Z323 u8 8),Z3540,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z913,(R Z4874 u8 8),Z913,Z913⟩,⟨Z1736,(R Z6370 u104 104),Z1736,Z1736⟩,⟨Z2632,Z7182,Z2632,Z2632⟩⟩,⟨⟨Z509,Z3758,Z509,Z509⟩,⟨(R Z1170 u21 21),Z5190,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1997 101),Z6713,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2947 57),(R (R Z7358 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z671,Z4080,Z671,Z671⟩,⟨(R u27 Z1369 27),(R Z5474 u86 86),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2264 108),Z6855,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u118 Z3198 118),(R (R Z7553 u52 52) u116 116),(R u118 Z3198 118),(R u118 Z3198 118)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3376,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z801 u8 8),(R Z4768 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1572 27),(R (R Z6154 u52 52) u116 116),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2437,(R (R Z7049 u52 52) u116 116),Z2437,Z2437⟩⟩,⟨⟨Z382,Z3608,Z382,Z382⟩,⟨(R u27 Z954 27),Z4988,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1811,(R (R Z6478 u52 52) u116 116),Z1811,Z1811⟩,⟨Z2806,(R Z7230 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u91 Z555 91),Z3809,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1194,Z5297,Z1194,Z1194⟩,⟨(R u121 Z2106 121),Z6747,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2980 121),(R (R Z7393 u52 52) u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u94 Z703 94),Z4308,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u91 Z1392 91),Z5579,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2285 37),Z6899,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3246,Z7658,Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z161,Z3433,Z161,Z161⟩,⟨Z822,(R Z4797 u8 8),Z822,Z822⟩,⟨(R Z1629 u30 30),Z6229,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2471,Z7094,Z2471,Z2471⟩⟩,⟨⟨(R u1 Z424 1),Z3652,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1001,Z5085,Z1001,Z1001⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z6585 u52 52) u116 116),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R Z2856 u117 117) u120 120),Z7264,(R (R Z2856 u117 117) u120 120),(R (R Z2856 u117 117) u120 120)⟩⟩,⟨⟨Z592,Z3862,Z592,Z592⟩,⟨Z1244,Z5363,Z1244,Z1244⟩,⟨(R u108 Z2157 108),(R (R Z6775 u52 52) u116 116),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7451,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z724,Z4520,Z724,Z724⟩,⟨(R u91 Z1424 91),Z5736,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2335,Z6926,Z2335,Z2335⟩,⟨Z3270,Z7739,Z3270,Z3270⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3276,(R Z7746 u104 104),(R u1 Z5 1)⟩,⟨Z733,Z4556,Z733,Z733⟩,⟨(R u91 Z1429 91),Z5772,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2350 u38 38),(R Z6938 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩⟩,⟨⟨(R Z167 u8 8),Z3441,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z827,(R (R Z4803 u8 8) u86 86),Z827,Z827⟩,⟨(R u94 Z1636 94),Z6257,(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨(R Z2485 u104 104),Z7113,(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨(R u65 Z443 65),Z3689,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1016,(R Z5093 u86 86),Z1016,Z1016⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6608 u104 104),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u56 Z2879 56),(R Z7271 u104 104),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u108 Z600 108),Z3873,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1252 u120 120),Z5375,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2168,Z6788,Z2168,Z2168⟩,⟨Z3105,(R Z7463 u104 104),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3306,(R (R Z7783 u52 52) u116 116),(R u65 Z33 65)⟩,⟨Z757,Z4664,Z757,Z757⟩,⟨Z1489,Z5969,Z1489,Z1489⟩,⟨Z2389,Z6992,Z2389,Z2389⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3491,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z895,(R Z4856 u8 8),Z895,Z895⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6328,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2577,Z7161,Z2577,Z2577⟩⟩,⟨⟨Z485,Z3724,Z485,Z485⟩,⟨(R (R (R u85 (R Z1093 u69 69) 85) u86 86) u117 117),Z5136,(R (R (R u85 (R Z1093 u69 69) 85) u86 86) u117 117),(R (R (R u85 (R Z1093 u69 69) 85) u86 86) u117 117)⟩,⟨(R u37 Z1960 37),Z6669,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2933 121),Z7318,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z640,(R (R Z3992 u8 8) u86 86),Z640,Z640⟩,⟨Z1347,(R Z5429 u86 86),Z1347,Z1347⟩,⟨(R u108 Z2252 108),Z6827,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R (R Z3182 u30 30) u54 54),Z7510,(R (R Z3182 u30 30) u54 54),(R (R Z3182 u30 30) u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3340,(R (R (R Z7814 u52 52) u104 104) u116 116),(R u65 Z65 65)⟩,⟨Z776,(R Z4755 u8 8),Z776,Z776⟩,⟨(R u94 (R Z1551 u86 86) 94),Z6053,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨Z2421,(R Z7015 u104 104),Z2421,Z2421⟩⟩,⟨⟨Z334,Z3572,Z334,Z334⟩,⟨(R Z930 u86 86),(R Z4884 u8 8),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1760,(R (R Z6387 u52 52) u116 116),Z1760,Z1760⟩,⟨(R Z2644 u116 116),(R Z7194 u104 104),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R u27 Z518 27),Z3778,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1180,Z5203,Z1180,Z1180⟩,⟨(R u56 Z2019 56),Z6722,(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨(R u57 Z2952 57),(R (R Z7366 u52 52) u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z678,Z4120,Z678,Z678⟩,⟨(R u91 Z1380 91),(R Z5486 u86 86),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2269 108),Z6869,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u94 Z3203 94),(R (R Z7563 u52 52) u116 116),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩⟩,⟨⟨⟨Z113,Z3385,Z113,Z113⟩,⟨Z808,(R Z4781 u8 8),Z808,Z808⟩,⟨(R u91 Z1586 91),Z6187,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2445,(R Z7060 u104 104),Z2445,Z2445⟩⟩,⟨⟨Z391,Z3619,Z391,Z391⟩,⟨(R u91 Z973 91),Z5066,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1817,(R (R Z6554 u52 52) u116 116),Z1817,Z1817⟩,⟨(R u56 Z2813 56),Z7248,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z566,Z3833,Z566,Z566⟩,⟨(R u56 Z1205 56),(R Z5318 u86 86),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2134,Z6755,Z2134,Z2134⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7407 u52 52) u116 116),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z708,Z4428,Z708,Z708⟩,⟨(R u27 Z1397 27),Z5637,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2310 101),Z6908,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3258,Z7673,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3280,Z7757,(R u1 Z11 1)⟩,⟨Z739,Z4572,Z739,Z739⟩,⟨(R (R Z1468 u21 21) u30 30),Z5815,(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨(R Z2355 u38 38),Z6944,(R Z2355 u38 38),(R Z2355 u38 38)⟩⟩,⟨⟨Z186,Z3449,Z186,Z186⟩,⟨(R Z852 u21 21),(R (R Z4810 u8 8) u86 86),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u94 Z1643 94),(R Z6264 u104 104),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u57 Z2506 57),(R Z7129 u104 104),(R u57 Z2506 57),(R u57 Z2506 57)⟩⟩,⟨⟨Z459,Z3696,Z459,Z459⟩,⟨Z1027,(R Z5100 u86 86),Z1027,Z1027⟩,⟨(R u101 Z1894 101),(R (R (R Z6613 u52 52) u104 104) u116 116),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2915 57),(R (R Z7283 u52 52) u116 116),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z605,Z3877,Z605,Z605⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5385,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2194 u44 44),Z6794,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z3118 57),Z7474,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3313,Z7790,(R u1 Z37 1)⟩,⟨Z761,Z4704,Z761,Z761⟩,⟨(R u94 Z1530 94),Z5996,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2403,(R (R Z6997 u52 52) u116 116),Z2403,Z2403⟩⟩,⟨⟨(R Z295 u69 69),Z3512,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z904,(R Z4861 u8 8),Z904,Z904⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6335 u52 52) u116 116),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2587,(R (R Z7168 u52 52) u116 116),Z2587,Z2587⟩⟩,⟨⟨Z501,Z3746,Z501,Z501⟩,⟨(R (R (R Z1119 u21 21) u30 30) u54 54),Z5163,(R (R (R Z1119 u21 21) u30 30) u54 54),(R (R (R Z1119 u21 21) u30 30) u54 54)⟩,⟨(R u37 Z1970 37),(R (R Z6676 u52 52) u116 116),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2938 121),Z7337,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z654,(R Z4012 u8 8),Z654,Z654⟩,⟨(R u94 Z1352 94),(R Z5446 u86 86),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u108 Z2256 108),(R (R Z6844 u52 52) u116 116),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u94 Z3188 94),Z7530,(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3352,(R (R Z7838 u52 52) u116 116),(R u65 Z69 65)⟩,⟨Z781,(R Z4759 u8 8),Z781,Z781⟩,⟨(R u27 Z1559 27),Z6080,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2429,(R (R Z7027 u52 52) u116 116),Z2429,Z2429⟩⟩,⟨⟨(R Z347 u69 69),Z3578,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R Z934 u86 86),(R Z4896 u8 8),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1765,Z6460,Z1765,Z1765⟩,⟨(R (R Z2722 u21 21) u54 54),Z7203,(R (R Z2722 u21 21) u54 54),(R (R Z2722 u21 21) u54 54)⟩⟩,⟨⟨(R u27 Z531 27),Z3787,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1184,(R Z5213 u86 86),Z1184,Z1184⟩,⟨(R u57 Z2074 57),Z6730,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2956 57),(R Z7375 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z686,Z4227,Z686,Z686⟩,⟨(R u91 Z1384 91),(R Z5500 u86 86),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2273 108),(R (R Z6874 u52 52) u116 116),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3225,Z7647,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3410,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z813,(R Z4785 u8 8),Z813,Z813⟩,⟨(R u91 Z1596 91),(R Z6202 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2455,(R Z7074 u104 104),Z2455,Z2455⟩⟩,⟨⟨(R Z402 u104 104),Z3635,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u91 Z982 91),Z5074,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1825,Z6568,Z1825,Z1825⟩,⟨Z2819,Z7255,Z2819,Z2819⟩⟩,⟨⟨Z579,Z3840,Z579,Z579⟩,⟨(R u56 Z1214 56),Z5331,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u108 Z2144 108),(R (R Z6760 u52 52) u116 116),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7429,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z712,Z4452,Z712,Z712⟩,⟨(R u27 Z1401 27),Z5700,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2317 101),Z6915,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3263,Z7680,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u56 Z3284 56),Z7762,(R u65 Z21 65)⟩,⟨Z747,Z4592,Z747,Z747⟩,⟨(R u94 (R u85 Z1475 85) 94),Z5851,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨Z2376,(R (R Z6955 u52 52) u116 116),Z2376,Z2376⟩⟩,⟨⟨Z191,Z3465,Z191,Z191⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4831 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u94 Z1647 94),(R (R Z6280 u52 52) u116 116),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R Z2537 u117 117),Z7139,(R Z2537 u117 117),(R Z2537 u117 117)⟩⟩,⟨⟨Z472,Z3710,Z472,Z472⟩,⟨(R Z1037 u116 116),Z5106,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1936 101),(R Z6622 u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 Z2924 57),(R (R Z7289 u52 52) u116 116),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u108 Z609 108),Z3882,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5401,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2201 108),Z6801,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z3138 121),(R (R Z7479 u52 52) u116 116),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3317,(R Z7803 u104 104),(R u1 Z41 1)⟩,⟨Z766,(R Z4733 u8 8),Z766,Z766⟩,⟨(R u94 Z1538 94),Z6008,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2407,Z7003,Z2407,Z2407⟩⟩,⟨⟨Z300,Z3536,Z300,Z300⟩,⟨Z908,(R Z4867 u8 8),Z908,Z908⟩,⟨(R Z1733 u38 38),Z6345,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2613,Z7178,Z2613,Z2613⟩⟩,⟨⟨Z506,Z3754,Z506,Z506⟩,⟨Z1158,Z5177,Z1158,Z1158⟩,⟨(R u37 Z1974 37),(R (R Z6696 u52 52) u116 116),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2942 121),Z7353,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z668 u69 69),(R Z4040 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1365 27),(R Z5454 u86 86),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2261 108),Z6850,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u118 Z3195 118),(R Z7541 u104 104),(R u118 Z3195 118),(R u118 Z3195 118)⟩⟩⟩,⟨⟨⟨Z88,Z3372,Z7848,Z88⟩,⟨Z793,(R Z4763 u8 8),Z793,Z793⟩,⟨(R u27 Z1566 27),(R (R Z6088 u52 52) u116 116),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2433,Z7041,Z2433,Z2433⟩⟩,⟨⟨(R Z352 u69 69),Z3593,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u27 Z941 27),(R Z4906 u86 86),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1788,Z6472,Z1788,Z1788⟩,⟨(R (R u118 (R (R Z2802 u86 86) u117 117) 118) u120 120),(R (R Z7211 u52 52) u116 116),(R (R u118 (R (R Z2802 u86 86) u117 117) 118) u120 120),(R (R u118 (R (R Z2802 u86 86) u117 117) 118) u120 120)⟩⟩,⟨⟨(R u91 Z548 91),Z3801,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u85 Z1189 85),Z5270,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u121 Z2096 121),Z6742,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2977 121),Z7387,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u94 Z700 94),Z4276,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u91 Z1389 91),(R Z5508 u86 86),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2278 37),Z6889,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3239,Z7654,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3417,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z818,(R Z4791 u8 8),Z818,Z818⟩,⟨Z1614,(R (R Z6218 u52 52) u116 116),Z1614,Z1614⟩,⟨Z2465,Z7089,Z2465,Z2465⟩⟩,⟨⟨Z406,Z3644,Z406,Z406⟩,⟨Z992,Z5079,Z992,Z992⟩,⟨Z1848,(R Z6572 u104 104),Z1848,Z1848⟩,⟨(R (R Z2853 u117 117) u120 120),Z7260,(R (R Z2853 u117 117) u120 120),(R (R Z2853 u117 117) u120 120)⟩⟩,⟨⟨(R Z589 u44 44),Z3859,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1232,Z5354,Z1232,Z1232⟩,⟨(R u108 Z2154 108),Z6770,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7447,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R u94 Z716 94),Z4476,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u91 Z1421 91),Z5723,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2329,Z6922,Z2329,Z2329⟩,⟨Z3267,Z7735,Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3297,(R Z7771 u104 104),(R u65 Z26 65)⟩,⟨Z752,Z4620,Z752,Z752⟩,⟨(R u94 (R u85 Z1482 85) 94),Z5872,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2380,Z6976,Z2380,Z2380⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3472,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z885,(R Z4846 u8 8),Z885,Z885⟩,⟨Z1651,Z6313,Z1651,Z1651⟩,⟨(R (R Z2562 u52 52) u54 54),(R Z7146 u104 104),(R (R Z2562 u52 52) u54 54),(R (R Z2562 u52 52) u54 54)⟩⟩,⟨⟨Z480,Z3718,Z480,Z480⟩,⟨(R Z1041 u116 116),Z5113,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u101 Z1940 101),(R (R Z6657 u52 52) u116 116),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z2928 57),Z7310,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z618,Z3886,Z618,Z618⟩,⟨(R Z1330 u30 30),Z5416,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2211,Z6819,Z2211,Z2211⟩,⟨(R Z3155 u117 117),(R (R Z7485 u52 52) u116 116),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3327,(R (R (R Z7808 u52 52) u104 104) u116 116),(R u1 Z45 1)⟩,⟨Z772,(R Z4751 u8 8),Z772,Z772⟩,⟨(R u94 (R Z1547 u86 86) 94),(R (R Z6015 u52 52) u116 116),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨Z2416,(R Z7010 u104 104),Z2416,Z2416⟩⟩,⟨⟨(R Z324 u8 8),Z3542,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z918,(R Z4876 u8 8),Z918,Z918⟩,⟨(R Z1737 u38 38),(R Z6371 u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2636,(R (R Z7184 u52 52) u116 116),Z2636,Z2636⟩⟩,⟨⟨Z510,Z3760,Z510,Z510⟩,⟨(R u85 Z1175 85),Z5191,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1998 101),Z6714,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2948 57),Z7360,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z672,Z4084,Z672,Z672⟩,⟨(R u27 Z1376 27),(R Z5476 u86 86),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u108 Z2265 108),(R Z6857 u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u118 (R u94 Z3199 94) 118),Z7555,(R u118 (R u94 Z3199 94) 118),(R u118 (R u94 Z3199 94) 118)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3378,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z803 u8 8),(R Z4772 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1577,(R (R Z6156 u52 52) u116 116),Z1577,Z1577⟩,⟨Z2438,Z7051,Z2438,Z2438⟩⟩,⟨⟨Z384,Z3613,Z384,Z384⟩,⟨(R u91 Z964 91),Z5040,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1812,(R (R Z6479 u52 52) u116 116),Z1812,Z1812⟩,⟨(R u56 Z2807 56),Z7232,(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨(R u91 Z557 91),Z3823,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1199,Z5305,Z1199,Z1199⟩,⟨(R u121 Z2109 121),Z6748,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2981 121),(R (R Z7394 u52 52) u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z704,(R Z4320 u86 86),Z704,Z704⟩,⟨(R u91 Z1393 91),Z5584,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2290 37),Z6901,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3247,(R Z7661 u104 104),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3434,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z823,(R (R Z4799 u8 8) u86 86),Z823,Z823⟩,⟨(R Z1630 u30 30),Z6232,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u108 Z2473 108),Z7108,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z429,Z3661,Z429,Z429⟩,⟨Z1003,Z5086,Z1003,Z1003⟩,⟨(R u37 Z1879 37),(R (R Z6586 u52 52) u116 116),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2858 u117 117),(R Z7266 u104 104),(R Z2858 u117 117),(R Z2858 u117 117)⟩⟩,⟨⟨Z593,Z3863,Z593,Z593⟩,⟨(R Z1248 u86 86),Z5366,(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R u108 Z2158 108),Z6778,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u108 Z3090 108),Z7452,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z726,Z4524,Z726,Z726⟩,⟨(R u91 Z1425 91),Z5737,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2341,(R (R Z6928 u52 52) u116 116),Z2341,Z2341⟩,⟨Z3271,Z7740,Z3271,Z3271⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3277,(R Z7747 u104 104),(R u1 Z6 1)⟩,⟨Z734,Z4560,Z734,Z734⟩,⟨(R u91 Z1430 91),Z5808,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2351 u38 38),Z6940,(R Z2351 u38 38),(R Z2351 u38 38)⟩⟩,⟨⟨Z173,Z3443,Z173,Z173⟩,⟨Z828,(R (R Z4804 u8 8) u86 86),Z828,Z828⟩,⟨Z1640,Z6260,Z1640,Z1640⟩,⟨(R u57 Z2490 57),(R (R Z7114 u52 52) u116 116),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u65 Z447 65),Z3690,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1018,(R Z5094 u86 86),Z1018,Z1018⟩,⟨(R u101 Z1889 101),(R Z6609 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u56 (R (R Z2881 u52 52) u54 54) 56),(R (R Z7279 u52 52) u116 116),(R u56 (R (R Z2881 u52 52) u54 54) 56),(R u56 (R (R Z2881 u52 52) u54 54) 56)⟩⟩,⟨⟨Z602,Z3874,Z602,Z602⟩,⟨(R (R Z1253 u86 86) u120 120),Z5379,(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨Z2170,(R (R Z6789 u52 52) u116 116),Z2170,Z2170⟩,⟨(R u57 Z3106 57),(R (R (R Z7464 u52 52) u104 104) u116 116),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3309,Z7785,(R (R u65 Z34 65) u69 69)⟩,⟨Z758,Z4668,Z758,Z758⟩,⟨(R u85 Z1493 85),Z5981,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2392,(R Z6993 u104 104),Z2392,Z2392⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3495,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z896,(R Z4857 u8 8),Z896,Z896⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6332,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u118 Z2584 118),(R (R Z7163 u52 52) u116 116),(R u118 Z2584 118),(R u118 Z2584 118)⟩⟩,⟨⟨Z488,Z3742,Z488,Z488⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z5137,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R u37 Z1961 37),Z6672,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2934 121),Z7333,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z642,(R Z4000 u8 8),Z642,Z642⟩,⟨Z1349,(R Z5434 u86 86),Z1349,Z1349⟩,⟨(R u108 Z2253 108),Z6839,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R (R Z3183 u30 30) u54 54),(R Z7523 u104 104),(R (R Z3183 u30 30) u54 54),(R (R Z3183 u30 30) u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3341,(R (R Z7833 u52 52) u116 116),(R u65 Z66 65)⟩,⟨Z777,(R Z4756 u8 8),Z777,Z777⟩,⟨(R u94 (R Z1552 u86 86) 94),Z6055,(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨Z2424,Z7022,Z2424,Z2424⟩⟩,⟨⟨Z335,Z3574,Z335,Z335⟩,⟨(R Z931 u86 86),(R Z4886 u8 8),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1761,(R (R Z6388 u52 52) u116 116),Z1761,Z1761⟩,⟨(R Z2645 u116 116),Z7196,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u27 Z520 27),Z3780,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1181,Z5205,Z1181,Z1181⟩,⟨(R u56 Z2028 56),Z6725,(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R u57 Z2953 57),(R Z7371 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z680,Z4177,Z680,Z680⟩,⟨(R u91 Z1381 91),(R Z5491 u86 86),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2270 108),(R (R Z6870 u52 52) u116 116),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u118 (R u94 Z3204 94) 118),Z7643,(R u118 (R u94 Z3204 94) 118),(R u118 (R u94 Z3204 94) 118)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3386,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z809,(R Z4782 u8 8),Z809,Z809⟩,⟨(R u91 Z1590 91),Z6188,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2449,(R (R Z7064 u52 52) u116 116),Z2449,Z2449⟩⟩,⟨⟨Z393,Z3620,Z393,Z393⟩,⟨(R u91 Z977 91),Z5071,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1818,(R (R Z6555 u52 52) u116 116),Z1818,Z1818⟩,⟨(R u56 Z2815 56),(R Z7249 u104 104),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z567,Z3835,Z567,Z567⟩,⟨(R u56 Z1208 56),(R Z5320 u86 86),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2135,(R Z6756 u104 104),Z2135,Z2135⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7409,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u94 Z709 94),Z4432,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u27 Z1398 27),Z5670,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2311 101),(R Z6909 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3259,(R (R Z7674 u52 52) u116 116),Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u56 Z3281 56),Z7758,(R u1 Z16 1)⟩,⟨Z742,Z4580,Z742,Z742⟩,⟨(R (R Z1469 u21 21) u30 30),Z5816,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2359,Z6947,Z2359,Z2359⟩⟩,⟨⟨Z188,Z3460,Z188,Z188⟩,⟨(R u65 Z859 65),(R (R Z4811 u8 8) u86 86),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u94 Z1644 94),Z6269,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u121 Z2516 121),(R (R Z7133 u52 52) u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z460,Z3706,Z460,Z460⟩,⟨Z1029,(R Z5101 u86 86),Z1029,Z1029⟩,⟨(R u101 Z1895 101),(R (R (R Z6614 u52 52) u104 104) u116 116),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2917 57),Z7285,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u108 Z606 108),Z3879,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5387,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2195 u44 44),Z6796,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z3123 57),(R (R Z7475 u52 52) u116 116),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3314 u120 120),(R (R Z7792 u52 52) u116 116),(R u1 Z38 1)⟩,⟨Z763,Z4724,Z763,Z763⟩,⟨(R u94 Z1532 94),(R Z5997 u104 104),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2404,Z6999,Z2404,Z2404⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z3528,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,⟨Z905,(R Z4863 u8 8),Z905,Z905⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6336 u52 52) u116 116),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2591 u116 116),(R (R Z7169 u52 52) u116 116),(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨Z503,Z3749,Z503,Z503⟩,⟨Z1148,Z5165,Z1148,Z1148⟩,⟨(R u37 Z1971 37),Z6688,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2939 121),Z7338,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z656,(R Z4016 u8 8),Z656,Z656⟩,⟨Z1357,(R Z5451 u86 86),Z1357,Z1357⟩,⟨(R u108 Z2257 108),Z6846,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u118 Z3192 118),(R Z7531 u104 104),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3353,(R (R Z7839 u52 52) u116 116),(R u65 Z70 65)⟩,⟨Z783,(R Z4760 u8 8),Z783,Z783⟩,⟨(R u27 Z1560 27),(R (R Z6085 u52 52) u116 116),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2430,Z7030,Z2430,Z2430⟩⟩,⟨⟨(R Z348 u69 69),Z3579,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R Z935 u86 86),(R Z4901 u8 8),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1773,(R Z6461 u104 104),Z1773,Z1773⟩,⟨(R u118 Z2796 118),Z7205,(R u118 Z2796 118),(R u118 Z2796 118)⟩⟩,⟨⟨(R u91 Z541 91),Z3789,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u85 Z1186 85),(R Z5219 u86 86),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u57 Z2080 57),Z6731,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u121 Z2973 121),(R Z7376 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z689,(R Z4256 u86 86),Z689,Z689⟩,⟨(R u91 Z1385 91),(R Z5501 u86 86),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2274 108),Z6876,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3231,(R (R Z7648 u52 52) u116 116),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3412,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z814,(R Z4786 u8 8),Z814,Z814⟩,⟨(R u91 Z1597 91),(R Z6203 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2460 u44 44),(R (R Z7078 u52 52) u116 116),(R Z2460 u44 44),(R Z2460 u44 44)⟩⟩,⟨⟨(R Z403 u104 104),Z3637,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z985,Z5076,Z985,Z985⟩,⟨Z1831,(R Z6569 u104 104),Z1831,Z1831⟩,⟨Z2821,Z7256,Z2821,Z2821⟩⟩,⟨⟨Z582,Z3841,Z582,Z582⟩,⟨(R u56 Z1216 56),Z5333,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u108 Z2145 108),Z6762,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7430 u52 52) u116 116),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u94 Z713 94),Z4460,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u27 Z1402 27),Z5705,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2320 101),Z6916,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3264,(R (R Z7683 u52 52) u116 116),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3291,(R (R Z7764 u52 52) u116 116),(R u65 Z22 65)⟩,⟨Z749,Z4604,Z749,Z749⟩,⟨(R u94 Z1476 94),Z5852,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2377,Z6972,Z2377,Z2377⟩⟩,⟨⟨Z192,Z3467,Z192,Z192⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4839 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u94 Z1648 94),Z6289,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2541,Z7140,Z2541,Z2541⟩⟩,⟨⟨Z475,Z3712,Z475,Z475⟩,⟨(R Z1038 u116 116),Z5107,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u118 (R u101 Z1937 101) 118),(R Z6624 u104 104),(R u118 (R u101 Z1937 101) 118),(R u118 (R u101 Z1937 101) 118)⟩,⟨(R u57 Z2925 57),Z7292,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u108 Z610 108),Z3883,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5402,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2203 108),(R (R Z6802 u52 52) u116 116),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z3143 121),Z7481,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3319,(R (R (R Z7804 u52 52) u104 104) u116 116),(R u1 Z42 1)⟩,⟨Z768,(R Z4735 u8 8),Z768,Z768⟩,⟨(R u94 Z1539 94),Z6009,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2411,(R (R Z7005 u52 52) u116 116),Z2411,Z2411⟩⟩,⟨⟨(R Z321 u8 8),Z3538,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z909,(R Z4869 u8 8),Z909,Z909⟩,⟨(R Z1734 u38 38),Z6355,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2616 u52 52),Z7179,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z507,Z3756,Z507,Z507⟩,⟨Z1167,Z5184,Z1167,Z1167⟩,⟨(R u101 Z1995 101),(R (R Z6698 u52 52) u116 116),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2943 121),(R Z7354 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4048 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1367 27),(R Z5457 u86 86),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2262 108),(R (R Z6852 u52 52) u116 116),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3196,(R (R (R Z7542 u52 52) u104 104) u116 116),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3373,(R (R Z7851 u52 52) u116 116),(R u1 Z89 1)⟩,⟨Z796,(R Z4765 u8 8),Z796,Z796⟩,⟨(R u27 Z1570 27),Z6100,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2434,Z7043,Z2434,Z2434⟩⟩,⟨⟨Z380,Z3594,Z380,Z380⟩,⟨(R u27 Z945 27),Z4942,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1791,Z6475,Z1791,Z1791⟩,⟨(R (R u118 (R (R Z2803 u86 86) u117 117) 118) u120 120),Z7228,(R (R u118 (R (R Z2803 u86 86) u117 117) 118) u120 120),(R (R u118 (R (R Z2803 u86 86) u117 117) 118) u120 120)⟩⟩,⟨⟨(R u91 Z550 91),Z3803,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u85 Z1190 85),Z5283,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u121 Z2100 121),(R (R Z6744 u52 52) u116 116),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2978 121),(R (R Z7388 u52 52) u116 116),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z701,Z4280,Z701,Z701⟩,⟨(R u91 Z1390 91),Z5530,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2281 37),(R Z6893 u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3240,Z7655,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3420,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z819,(R Z4792 u8 8),Z819,Z819⟩,⟨Z1626,(R (R Z6219 u52 52) u116 116),Z1626,Z1626⟩,⟨(R u108 Z2467 108),(R (R Z7091 u52 52) u116 116),(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R u1 Z411 1),Z3645,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z995,Z5081,Z995,Z995⟩,⟨(R u108 Z1853 108),Z6580,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2854 u117 117) u120 120),(R (R Z7261 u52 52) u116 116),(R (R Z2854 u117 117) u120 120),(R (R Z2854 u117 117) u120 120)⟩⟩,⟨⟨(R Z590 u44 44),Z3860,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1233,Z5360,Z1233,Z1233⟩,⟨(R u108 Z2155 108),(R Z6771 u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R Z3074 u52 52),Z7448,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u94 Z717 94),Z4508,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u91 Z1422 91),Z5724,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2330,Z6923,Z2330,Z2330⟩,⟨Z3268,Z7736,Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3300,(R (R (R Z7772 u52 52) u104 104) u116 116),(R u65 Z27 65)⟩,⟨Z753,Z4640,Z753,Z753⟩,⟨(R u94 Z1483 94),Z5874,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2381,Z6977,Z2381,Z2381⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3475,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z887,(R Z4847 u8 8),Z887,Z887⟩,⟨Z1652,(R Z6317 u104 104),Z1652,Z1652⟩,⟨(R (R Z2563 u52 52) u54 54),(R (R (R Z7148 u52 52) u104 104) u116 116),(R (R Z2563 u52 52) u54 54),(R (R Z2563 u52 52) u54 54)⟩⟩,⟨⟨Z481,Z3719,Z481,Z481⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),Z5114,(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨(R u118 (R u101 Z1941 101) 118),(R (R Z6658 u52 52) u116 116),(R u118 (R u101 Z1941 101) 118),(R u118 (R u101 Z1941 101) 118)⟩,⟨(R u57 Z2929 57),(R Z7312 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z619,(R Z3976 u8 8),Z619,Z619⟩,⟨Z1331,Z5417,Z1331,Z1331⟩,⟨Z2222,(R Z6821 u104 104),Z2222,Z2222⟩,⟨Z3158,Z7488,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3331,(R Z7810 u104 104),(R u65 Z62 65)⟩,⟨Z773,(R Z4752 u8 8),Z773,Z773⟩,⟨(R u94 (R Z1548 u86 86) 94),(R (R Z6016 u52 52) u116 116),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨Z2417,(R Z7011 u104 104),Z2417,Z2417⟩⟩,⟨⟨Z326,Z3550,Z326,Z326⟩,⟨Z924,(R Z4880 u8 8),Z924,Z924⟩,⟨Z1752,Z6380,Z1752,Z1752⟩,⟨Z2639,Z7187,Z2639,Z2639⟩⟩,⟨⟨Z511,Z3763,Z511,Z511⟩,⟨(R u85 Z1176 85),Z5192,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1999 101),Z6715,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2949 57),Z7361,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z673,Z4088,Z673,Z673⟩,⟨(R u27 Z1377 27),(R Z5478 u86 86),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2266 108),(R Z6858 u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u94 Z3200 94),(R (R Z7557 u52 52) u116 116),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3380,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z805,(R Z4774 u8 8),Z805,Z805⟩,⟨(R u91 Z1580 91),Z6174,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2439,Z7052,Z2439,Z2439⟩⟩,⟨⟨Z385,Z3614,Z385,Z385⟩,⟨(R u91 Z967 91),(R Z5058 u86 86),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1813,(R (R Z6480 u52 52) u116 116),Z1813,Z1813⟩,⟨(R u56 Z2808 56),Z7233,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R u91 Z558 91),Z3828,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1201,Z5312,Z1201,Z1201⟩,⟨Z2112,Z6749,Z2112,Z2112⟩,⟨(R u121 Z2982 121),Z7401,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4332 u86 86),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1394,Z5601,Z1394,Z1394⟩,⟨(R u37 Z2291 37),Z6902,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3251,(R Z7662 u104 104),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3436,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z824,(R (R Z4800 u8 8) u86 86),Z824,Z824⟩,⟨(R Z1632 u30 30),Z6233,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨(R u108 Z2474 108),Z7109,(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨(R u65 Z434 65),Z3663,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1010,Z5087,Z1010,Z1010⟩,⟨(R u37 Z1881 37),(R (R Z6587 u52 52) u116 116),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u56 Z2867 56),(R Z7267 u104 104),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R u108 Z595 108),Z3864,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R (R Z1249 u86 86) u120 120),Z5370,(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨(R u108 Z2159 108),Z6784,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u108 Z3094 108),(R Z7453 u104 104),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z728,Z4544,Z728,Z728⟩,⟨(R u91 Z1426 91),Z5750,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2342,Z6931,Z2342,Z2342⟩,⟨(R u56 Z3272 56),(R Z7742 u104 104),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u56 Z3278 56),Z7754,(R u1 Z9 1)⟩,⟨Z735,Z4564,Z735,Z735⟩,⟨Z1446,Z5809,Z1446,Z1446⟩,⟨(R Z2353 u38 38),Z6941,(R Z2353 u38 38),(R Z2353 u38 38)⟩⟩,⟨⟨Z184,Z3445,Z184,Z184⟩,⟨Z829,(R (R Z4805 u8 8) u86 86),Z829,Z829⟩,⟨Z1641,(R Z6261 u104 104),Z1641,Z1641⟩,⟨(R u57 Z2497 57),Z7116,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R u65 Z450 65),Z3691,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1021,(R Z5095 u86 86),Z1021,Z1021⟩,⟨(R u101 Z1890 101),(R Z6610 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 (R (R Z2882 u52 52) u54 54) 56),Z7281,(R u56 (R (R Z2882 u52 52) u54 54) 56),(R u56 (R (R Z2882 u52 52) u54 54) 56)⟩⟩,⟨⟨Z603,Z3875,Z603,Z603⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5380,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2181,Z6791,Z2181,Z2181⟩,⟨(R u57 Z3110 57),(R Z7466 u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨Z35,(R Z3311 u120 120),Z7786,Z35⟩,⟨Z759,Z4672,Z759,Z759⟩,⟨(R u94 Z1527 94),Z5992,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2395,Z6995,Z2395,Z2395⟩⟩,⟨⟨(R Z272 u38 38),Z3508,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z898,(R Z4858 u8 8),Z898,Z898⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6333 u52 52) u116 116),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u118 Z2585 118),Z7165,(R u118 Z2585 118),(R u118 Z2585 118)⟩⟩,⟨⟨Z492,Z3743,Z492,Z492⟩,⟨Z1107,Z5155,Z1107,Z1107⟩,⟨(R u37 Z1962 37),(R (R Z6673 u52 52) u116 116),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2936 121),Z7334,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z643,(R Z4008 u8 8),Z643,Z643⟩,⟨(R u94 Z1350 94),(R Z5441 u86 86),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u108 Z2254 108),(R Z6840 u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R (R Z3184 u30 30) u54 54),(R (R Z7527 u52 52) u116 116),(R (R Z3184 u30 30) u54 54),(R (R Z3184 u30 30) u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3343,Z7835,(R u65 Z67 65)⟩,⟨Z778,(R Z4757 u8 8),Z778,Z778⟩,⟨Z1553,(R Z6070 u104 104),Z1553,Z1553⟩,⟨Z2427,(R (R Z7023 u52 52) u116 116),Z2427,Z2427⟩⟩,⟨⟨Z336,Z3575,Z336,Z336⟩,⟨(R Z932 u86 86),(R Z4887 u8 8),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1762,Z6457,Z1762,Z1762⟩,⟨(R u37 Z2712 37),(R (R Z7198 u52 52) u116 116),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u27 Z522 27),Z3784,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1182,Z5206,Z1182,Z1182⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6727 u52 52) u116 116),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2954 57),(R Z7372 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z682,Z4179,Z682,Z682⟩,⟨(R u91 Z1382 91),(R Z5492 u86 86),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2271 108),Z6872,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3211,(R Z7644 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3390,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z811,(R Z4783 u8 8),Z811,Z811⟩,⟨(R u91 Z1591 91),Z6197,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2450,Z7067,Z2450,Z2450⟩⟩,⟨⟨Z396,Z3632,Z396,Z396⟩,⟨(R u91 Z979 91),Z5072,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1819,(R (R Z6556 u52 52) u116 116),Z1819,Z1819⟩,⟨(R u56 Z2816 56),Z7251,(R u56 Z2816 56),(R u56 Z2816 56)⟩⟩,⟨⟨Z570,Z3837,Z570,Z570⟩,⟨(R u56 Z1210 56),(R Z5325 u86 86),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z2140 u44 44),Z6758,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7426 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z710,Z4436,Z710,Z710⟩,⟨(R u27 Z1399 27),Z5677,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2313 101),Z6911,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3260,Z7676,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u56 Z3282 56),(R (R Z7759 u52 52) u116 116),(R u1 Z18 1)⟩,⟨Z744,Z4584,Z744,Z744⟩,⟨(R Z1470 u30 30),Z5837,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2371,Z6949,Z2371,Z2371⟩⟩,⟨⟨Z189,Z3462,Z189,Z189⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z4812 u8 8) u86 86),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u94 Z1645 94),Z6276,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u121 Z2523 121),Z7135,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z463,Z3707,Z463,Z463⟩,⟨Z1032,Z5103,Z1032,Z1032⟩,⟨(R u101 Z1898 101),(R (R (R Z6615 u52 52) u104 104) u116 116),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2918 57),Z7286,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u108 Z607 108),Z3880,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5388,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2197 108),(R Z6798 u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z3132 121),Z7477,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3315 u120 120),(R (R Z7793 u52 52) u116 116),(R u1 Z39 1)⟩,⟨Z764,Z4728,Z764,Z764⟩,⟨(R u94 Z1533 94),(R Z5999 u104 104),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2405,Z7000,Z2405,Z2405⟩⟩,⟨⟨(R (R Z297 u69 69) u86 86),Z3530,(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,⟨Z906,(R Z4865 u8 8),Z906,Z906⟩,⟨Z1712,Z6343,Z1712,Z1712⟩,⟨Z2594,Z7173,Z2594,Z2594⟩⟩,⟨⟨Z504,Z3750,Z504,Z504⟩,⟨Z1154,Z5170,Z1154,Z1154⟩,⟨(R u37 Z1972 37),(R (R Z6693 u52 52) u116 116),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2940 121),(R (R Z7339 u52 52) u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4020 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1362 27),(R Z5452 u86 86),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2259 108),Z6847,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u118 (R u94 Z3193 94) 118),(R (R Z7535 u52 52) u116 116),(R u118 (R u94 Z3193 94) 118),(R u118 (R u94 Z3193 94) 118)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3355,(R (R Z7844 u52 52) u116 116),(R u65 Z71 65)⟩,⟨Z784,(R Z4761 u8 8),Z784,Z784⟩,⟨(R u27 Z1564 27),(R (R Z6086 u52 52) u116 116),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2431,(R (R Z7032 u52 52) u116 116),Z2431,Z2431⟩⟩,⟨⟨(R Z349 u69 69),Z3589,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z936,(R Z4902 u8 8),Z936,Z936⟩,⟨Z1786,(R Z6464 u104 104),Z1786,Z1786⟩,⟨(R (R u118 (R Z2800 u117 117) 118) u120 120),(R Z7207 u104 104),(R (R u118 (R Z2800 u117 117) 118) u120 120),(R (R u118 (R Z2800 u117 117) 118) u120 120)⟩⟩,⟨⟨(R u91 Z544 91),Z3791,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u85 Z1187 85),(R Z5220 u86 86),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2086,Z6738,Z2086,Z2086⟩,⟨(R u121 Z2974 121),(R (R Z7384 u52 52) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z698,Z4264,Z698,Z698⟩,⟨(R u91 Z1387 91),(R Z5506 u86 86),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2275 108),(R (R Z6879 u52 52) u116 116),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3233,Z7650,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3413,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z816,(R Z4788 u8 8),Z816,Z816⟩,⟨(R u91 Z1598 91),(R Z6204 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u108 Z2462 108),Z7080,(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨(R Z404 u104 104),Z3641,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z989,Z5077,Z989,Z989⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z6570 u104 104),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2850,(R Z7257 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R Z587 u44 44),Z3854,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u56 Z1219 56),Z5338,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u108 Z2147 108),Z6763,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7432,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u94 Z714 94),Z4464,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u27 Z1403 27),Z5707,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2322 101),Z6917,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3265,(R (R Z7684 u52 52) u116 116),Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3293,(R (R Z7765 u52 52) u116 116),(R u65 Z23 65)⟩,⟨Z750,Z4612,Z750,Z750⟩,⟨(R u94 Z1477 94),Z5866,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2378,Z6973,Z2378,Z2378⟩⟩,⟨⟨Z193,Z3469,Z193,Z193⟩,⟨Z883,(R Z4841 u8 8),Z883,Z883⟩,⟨Z1649,Z6301,Z1649,Z1649⟩,⟨Z2551,(R (R Z7141 u52 52) u116 116),Z2551,Z2551⟩⟩,⟨⟨Z477,Z3713,Z477,Z477⟩,⟨(R Z1039 u116 116),Z5110,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 Z1938 101),(R Z6625 u104 104),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2926 57),Z7301,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u108 Z611 108),Z3884,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1307,Z5410,Z1307,Z1307⟩,⟨(R u108 Z2205 108),Z6804,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z3144 121),Z7482,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3321,(R Z7806 u104 104),(R u1 Z43 1)⟩,⟨Z770,(R (R Z4736 u8 8) u86 86),Z770,Z770⟩,⟨(R u94 Z1542 94),(R (R Z6013 u52 52) u116 116),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2412,Z7007,Z2412,Z2412⟩⟩,⟨⟨(R Z322 u8 8),Z3539,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z911,(R Z4873 u8 8),Z911,Z911⟩,⟨(R Z1735 u38 38),(R Z6369 u104 104),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2619 u52 52),(R Z7180 u104 104),(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨Z508,Z3757,Z508,Z508⟩,⟨Z1168,Z5185,Z1168,Z1168⟩,⟨(R u101 Z1996 101),(R (R Z6700 u52 52) u116 116),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2945 121),Z7357,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4072,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1368 27),(R Z5471 u86 86),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2263 108),Z6854,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u94 Z3197 94),(R Z7544 u104 104),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3375,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z799 u8 8),(R Z4766 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1571 27),(R (R Z6153 u52 52) u116 116),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2435,(R Z7045 u104 104),Z2435,Z2435⟩⟩,⟨⟨Z381,Z3596,Z381,Z381⟩,⟨(R u27 Z951 27),(R Z4964 u86 86),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1799,(R (R Z6477 u52 52) u116 116),Z1799,Z1799⟩,⟨(R u118 (R (R Z2804 u86 86) u117 117) 118),Z7229,(R u118 (R (R Z2804 u86 86) u117 117) 118),(R u118 (R (R Z2804 u86 86) u117 117) 118)⟩⟩,⟨⟨(R u91 Z554 91),Z3805,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1193,Z5296,Z1193,Z1193⟩,⟨(R u121 Z2102 121),Z6746,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2979 121),Z7391,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z702,Z4292,Z702,Z702⟩,⟨(R u91 Z1391 91),Z5556,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2284 37),(R (R Z6897 u52 52) u116 116),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3245,(R (R Z7656 u52 52) u116 116),Z3245,Z3245⟩⟩⟩,⟨⟨⟨Z141,Z3432,Z141,Z141⟩,⟨Z820,(R Z4796 u8 8),Z820,Z820⟩,⟨(R Z1628 u30 30),(R (R Z6220 u52 52) u116 116),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u108 Z2468 108),Z7093,(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨(R u1 Z417 1),Z3651,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1000,Z5083,Z1000,Z1000⟩,⟨(R u108 Z1859 108),Z6581,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2855 u117 117) u120 120),Z7263,(R (R Z2855 u117 117) u120 120),(R (R Z2855 u117 117) u120 120)⟩⟩,⟨⟨(R Z591 u44 44),Z3861,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1235,Z5361,Z1235,Z1235⟩,⟨(R u108 Z2156 108),Z6773,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z7449 u52 52) u116 116),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z719,Z4516,Z719,Z719⟩,⟨(R u91 Z1423 91),Z5735,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2333,(R Z6924 u104 104),Z2333,Z2333⟩,⟨(R u56 Z3269 56),(R (R Z7737 u52 52) u116 116),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3302,(R Z7774 u104 104),(R u65 Z31 65)⟩,⟨Z754,Z4644,Z754,Z754⟩,⟨(R u85 Z1487 85),Z5961,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2382,(R (R Z6978 u52 52) u116 116),Z2382,Z2382⟩⟩,⟨⟨Z247,Z3479,Z247,Z247⟩,⟨Z890,(R Z4849 u8 8),Z890,Z890⟩,⟨Z1657,(R Z6320 u104 104),Z1657,Z1657⟩,⟨(R u118 Z2573 118),(R Z7150 u104 104),(R u118 Z2573 118),(R u118 Z2573 118)⟩⟩,⟨⟨Z482,Z3721,Z482,Z482⟩,⟨(R (R (R u85 (R Z1091 u69 69) 85) u86 86) u117 117),Z5129,(R (R (R u85 (R Z1091 u69 69) 85) u86 86) u117 117),(R (R (R u85 (R Z1091 u69 69) 85) u86 86) u117 117)⟩,⟨Z1958,(R (R Z6659 u52 52) u116 116),Z1958,Z1958⟩,⟨(R u121 Z2931 121),Z7314,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z621,(R Z3980 u8 8),Z621,Z621⟩,⟨(R u94 Z1344 94),(R Z5422 u86 86),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u108 Z2250 108),Z6823,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R (R Z3180 u30 30) u54 54),Z7502,(R (R Z3180 u30 30) u54 54),(R (R Z3180 u30 30) u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3337,(R Z7811 u104 104),(R u65 Z63 65)⟩,⟨Z774,(R (R Z4753 u8 8) u86 86),Z774,Z774⟩,⟨(R u94 Z1549 94),Z6036,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2418,(R (R (R Z7012 u52 52) u104 104) u116 116),Z2418,Z2418⟩⟩,⟨⟨Z331,Z3564,Z331,Z331⟩,⟨Z925,(R Z4881 u8 8),Z925,Z925⟩,⟨Z1755,(R (R Z6385 u52 52) u116 116),Z1755,Z1755⟩,⟨(R Z2641 u116 116),Z7190,(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨Z512,Z3775,Z512,Z512⟩,⟨(R u85 Z1177 85),(R Z5193 u86 86),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z2000 101),Z6716,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2950 57),(R Z7362 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z675,Z4112,Z675,Z675⟩,⟨(R u91 Z1378 91),(R Z5479 u86 86),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2267 108),(R (R (R Z6859 u52 52) u104 104) u116 116),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u118 Z3201 118),Z7559,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3382,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z806,(R Z4776 u8 8),Z806,Z806⟩,⟨(R u91 Z1584 91),Z6176,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2443,Z7056,Z2443,Z2443⟩⟩,⟨⟨Z387,Z3615,Z387,Z387⟩,⟨(R u91 Z970 91),Z5059,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1814,Z6487,Z1814,Z1814⟩,⟨(R u56 Z2810 56),(R (R Z7234 u52 52) u116 116),(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨Z560,Z3829,Z560,Z560⟩,⟨Z1202,(R Z5315 u86 86),Z1202,Z1202⟩,⟨Z2117,Z6750,Z2117,Z2117⟩,⟨Z2998,(R Z7403 u104 104),Z2998,Z2998⟩⟩,⟨⟨Z706,(R Z4348 u86 86),Z706,Z706⟩,⟨(R u27 Z1395 27),Z5606,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2304 101),Z6905,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3252,(R (R (R Z7663 u52 52) u104 104) u116 116),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3437,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z825,(R (R Z4801 u8 8) u86 86),Z825,Z825⟩,⟨(R u94 Z1634 94),Z6245,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2477,(R Z7110 u104 104),Z2477,Z2477⟩⟩,⟨⟨(R u65 Z437 65),Z3665,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1011 u52 52),(R Z5088 u86 86),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 Z1882 37),(R (R Z6588 u52 52) u116 116),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u56 Z2868 56),(R (R (R Z7268 u52 52) u104 104) u116 116),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z596,Z3866,Z596,Z596⟩,⟨(R (R Z1250 u86 86) u120 120),Z5372,(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,⟨Z2161,(R Z6785 u104 104),Z2161,Z2161⟩,⟨(R u108 Z3097 108),(R (R Z7457 u52 52) u116 116),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z729,Z4548,Z729,Z729⟩,⟨(R u91 Z1427 91),Z5751,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2345,Z6932,Z2345,Z2345⟩,⟨(R u56 Z3273 56),(R Z7743 u104 104),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41221 ok41221)
