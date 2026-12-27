import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s36649 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926889394241) (lf 140750776959046) (lf 57349)) (node (lf 122608365592719) (lf 774711499381112872) (lf 122608365592719) (lf 122608365592719)) (node (lf 95507501207548606221221916) (lf 1112496869495832588) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 53332690051105) (lf 6936768482219049484300) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 40134926082057) (lf 3326235) (lf 40134926082057) (lf 40134926082057)) (node (lf 15503581351) (lf 1135033563021803622) (lf 15503581351) (lf 15503581351)) (node (lf 141300197744829) (lf 87967104655392) (lf 141300197744829) (lf 141300197744829)) (node (lf 7449960547) (lf 103363622961166) (lf 7449960547) (lf 7449960547))) (node (node (lf 117108525703317) (lf 3260747) (lf 117108525703317) (lf 117108525703317)) (node (lf 131403519221927) (lf 138550143057966) (lf 131403519221927) (lf 131403519221927)) (node (lf 13490495625) (lf 16577708126) (lf 13490495625) (lf 13490495625)) (node (lf 1657395039200706608) (lf 1062934181702828058) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 981886983952621714) (lf 3449251) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1515699) (lf 954848890426392604) (lf 1515699) (lf 1515699)) (node (lf 52232641372183) (lf 882780298319003656) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980599019) (lf 882808885621522468) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1597573) (lf 1157564759124410592) (lf 1071986461069115484) (lf 1597573)) (node (lf 10625756950164884652056) (lf 878300895061114926) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557073053) (lf 891811142040076302) (lf 106115557073053) (lf 106115557073053)) (node (lf 59930162520133) (lf 129751768203276) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 221195) (lf 3457321) (lf 221195) (lf 221195)) (node (lf 12416524425) (lf 125354526933016) (lf 12416524425) (lf 12416524425)) (node (lf 9445602264933595545760) (lf 974884) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 68727060930661) (lf 6936669407425293664276) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10671562903) (lf 3277149) (lf 10671562903) (lf 10671562903)) (node (lf 62125695688745) (lf 138551351017536) (lf 62125695688745) (lf 62125695688745)) (node (lf 7449731143) (lf 129750358917212) (lf 7449731143) (lf 7449731143)) (node (lf 2056403) (lf 1062934181703286810) (lf 2056403) (lf 2056403))) (node (node (lf 51129505521677) (lf 3178881) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362543157) (lf 8412724198492798189612) (lf 4362543157) (lf 4362543157)) (node (lf 8255168603) (lf 107761266884616) (lf 8255168603) (lf 8255168603)) (node (lf 68727329366077) (lf 17180917796) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2483200005) (lf 3260681) (lf 2483200005) (lf 2483200005)) (node (lf 1008911880453062808) (lf 954870335869190202) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4362592287) (lf 9932529684) (lf 4362592287) (lf 4362592287)) (node (lf 134706081079493) (lf 5903651735997144842254) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 96217938911367) (lf 3473719) (lf 96217938911367) (lf 96217938911367)) (node (lf 33538393350157) (lf 138548935098396) (lf 33538393350157) (lf 33538393350157)) (node (lf 11953940565910645915652) (lf 882803945067020336) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 138554371768492) (lf 891794094777729044) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 31338296188937) (lf 3539301) (lf 31338296188937) (lf 31338296188937)) (node (lf 97318457409704) (lf 138553498501216) (lf 97318457409704) (lf 97318457409704)) (node (lf 15034073288) (lf 639585916293333000) (lf 15034073288) (lf 15034073288)) (node (lf 7852433461) (lf 7231970441589584003104) (lf 7852433461) (lf 7852433461))) (node (node (lf 720662262378037388) (lf 14362894422) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 16711688377) (lf 1144052852273938544) (lf 16711688377) (lf 16711688377)) (node (lf 68725718556701) (lf 9445804897225986129928) (lf 68725718556701) (lf 68725718556701)) (node (lf 1139548161054703804) (lf 122057602613296) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 2617368583) (lf 3391763) (lf 2617368583) (lf 2617368583)) (node (lf 88253503491431971867082756) (lf 1144024269602144328) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325167) (lf 1071955127940530202) (lf 17114325167) (lf 17114325167)) (node (lf 16711999657) (lf 8191075022739054264334) (lf 16711999657) (lf 16711999657))) (node (node (lf 7748434236364146507923) (lf 3547567) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 130304812884109) (lf 138549740404776) (lf 130304812884109) (lf 130304812884109)) (node (lf 8486466154191170060422) (lf 13154312260) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 140203773485231) (lf 891794096254402580) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1269787) (lf 3309935) (lf 1269787) (lf 1269787)) (node (lf 33538661720085) (lf 7822203197156533583896) (lf 33538661720085) (lf 33538661720085)) (node (lf 51132995625029) (lf 9445399573259522048008) (lf 51132995625029) (lf 51132995625029)) (node (lf 2040055) (lf 130852622024736) (lf 2040055) (lf 2040055))) (node (node (lf 52231030431759) (lf 1116999920173121560) (lf 52231030431759) (lf 52231030431759)) (node (lf 12819325083) (lf 891787497708085256) (lf 12819325083) (lf 12819325083)) (node (lf 123710025195679) (lf 693631314603229196) (lf 123710025195679) (lf 123710025195679)) (node (lf 2105473) (lf 140750105870396) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 155655) (lf 70926084087873) (lf 8781713137456840015942) (lf 155655)) (node (lf 8191210140627843104910) (lf 954870334661230632) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115557187765) (lf 9396215820) (lf 106115557187765) (lf 106115557187765)) (node (lf 1585337444088922144) (lf 8707655913298387664908) (lf 1585337444088922144) (lf 1585337444088922144))) (node (node (lf 9740205152083657170950) (lf 3277089) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 22542605918217) (lf 138551552344176) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115557171377) (lf 1062937480976498720) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906726115) (lf 8191237152325639897102) (lf 15906726115) (lf 15906726115))) (node (node (lf 6641530511650192507012) (lf 3342675) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11745419407) (lf 123157382692916) (lf 11745419407) (lf 11745419407)) (node (lf 647179) (lf 16577822828) (lf 647179) (lf 647179)) (node (lf 1007667) (lf 8707655920994969059354) (lf 1007667) (lf 1007667))) (node (node (lf 33537319477275) (lf 3187075) (lf 33537319477275) (lf 33537319477275)) (node (lf 2023609) (lf 9371954881531346681884) (lf 2023609) (lf 2023609)) (node (lf 122609976631495) (lf 999873890375467016) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114816731) (lf 1062952873400696868) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1335443) (lf 1157563659344150720) (lf 1335443) (lf 1335443)) (node (lf 123705863954589) (lf 107214061568046) (lf 123705863954589) (lf 123705863954589)) (node (lf 139100905971885) (lf 16577052686) (lf 139100905971885) (lf 139100905971885)) (node (lf 59930162274341) (lf 1152998479011479564) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1206988891270258698) (lf 3244337) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 15772016813) (lf 92369446043676) (lf 15772016813) (lf 15772016813)) (node (lf 565315) (lf 7986708516) (lf 565315) (lf 565315)) (node (lf 13429788193594314408036) (lf 9445426601454356086804) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14429642899) (lf 3211615) (lf 14429642899) (lf 14429642899)) (node (lf 62126769446957) (lf 13422690376) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449731087) (lf 140746079043635) (lf 7449731087) (lf 7449731087)) (node (lf 1728691) (lf 891800691847495712) (lf 1728691) (lf 1728691))) (node (node (lf 51131384569877) (lf 13087506460) (lf 51131384569877) (lf 51131384569877)) (node (lf 4362543145) (lf 9298059838636526469184) (lf 4362543145) (lf 4362543145)) (node (lf 16846151899) (lf 9445624753240890982408) (lf 16846151899) (lf 16846151899)) (node (lf 114852675792889672658288700) (lf 140746079043620) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 10000343173) (lf 3195149) (lf 10000343173) (lf 10000343173)) (node (lf 10699552943005363372067) (lf 900827140743299136) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 8523341883) (lf 98416223551508) (lf 8523341883) (lf 8523341883)) (node (lf 13208400242012121219110) (lf 7231817309306648477710) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 927837191354310790) (lf 3391803) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 59927477723173) (lf 105563719991326) (lf 59927477723173) (lf 59927477723173)) (node (lf 1026937276495052932) (lf 16577331248) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129856929839) (lf 1153002877057531924) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 88520954929301) (lf 3457383) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466419) (lf 17046683760) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 78074452492296) (lf 5839167571) (lf 5839167571)) (node (lf 16712114357) (lf 8781496943784004911136) (lf 16712114357) (lf 16712114357))) (node (node (lf 846764701413179532) (lf 917515) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 9150449853405299277976) (lf 806221308240166920) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12839492372788973043740) (lf 666609713080860684) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 69827243663455) (lf 1062946276331192368) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 10134560903) (lf 3277077) (lf 10134560903) (lf 10134560903)) (node (lf 88255274414894044227608580) (lf 1135023667417153620) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 35738222010417) (lf 87964353069088) (lf 35738222010417) (lf 35738222010417)) (node (lf 15369576617) (lf 882783596853886990) (lf 15369576617) (lf 15369576617))) (node (node (lf 29139004497941) (lf 3260741) (lf 29139004497941) (lf 29139004497941)) (node (lf 61026184060967) (lf 105564659515436) (lf 61026184060967) (lf 61026184060967)) (node (lf 180324806475844) (lf 1153057307447263300) (lf 180324806475844) (lf 180324806475844)) (node (lf 1144045712696983726) (lf 130851816718356) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 85232590957989897477251082) (lf 3457393) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 93091568007182266614972436) (lf 8412670144302153367576) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 64327672045589) (lf 8707556831907562078216) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872528070710259515448) (lf 1071944679627128864) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 88521357615247) (lf 878300893853155356) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738222026805) (lf 12013600776) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202833862815) (lf 7231844329804901122060) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023841345) (lf 8707755023276515573828) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 286731) (lf 141304359002305) (lf 17180917852) (lf 286731)) (node (lf 35736342749213) (lf 1144021519011135528) (lf 35736342749213) (lf 35736342749213)) (node (lf 103916399665325) (lf 806229005224329230) (lf 103916399665325) (lf 103916399665325)) (node (lf 140752589668512) (lf 107761535320076) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 756688309476966532) (lf 3522851) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 31339370061833) (lf 1144050657881211000) (lf 31339370061833) (lf 31339370061833)) (node (lf 141300197728433) (lf 96760446189604) (lf 141300197728433) (lf 141300197728433)) (node (lf 16846282987) (lf 9530212366) (lf 16846282987) (lf 16846282987))) (node (node (lf 7822230220957683957892) (lf 3424599) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452239) (lf 116560715481146) (lf 16040452239) (lf 16040452239)) (node (lf 1695939) (lf 16577839214) (lf 1695939) (lf 1695939)) (node (lf 2056437) (lf 107762474844186) (lf 2056437) (lf 2056437))) (node (node (lf 51129237069845) (lf 3416479) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564839) (lf 9372062967922403770396) (lf 1564839) (lf 1564839)) (node (lf 1108003719927611542) (lf 96766150443016) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2072701) (lf 1062957271447273508) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 106113677893785) (lf 954870335466537012) (lf 106113677893785) (lf 106113677893785)) (node (lf 9298023808194401697964) (lf 999877190588547086) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 13134604253569890156580) (lf 666610812592488462) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 11544002701) (lf 3375413) (lf 11544002701) (lf 11544002701)) (node (lf 128654538801314) (lf 105563585773596) (lf 128654538801314) (lf 128654538801314)) (node (lf 1614019) (lf 129749620252708) (lf 1614019) (lf 1614019)) (node (lf 13429788193594314358828) (lf 7231844334202947633172) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 7895918115861830975622) (lf 3440993) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11216124835161333678124) (lf 123159530176596) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1695887) (lf 1062971569863491678) (lf 1695887) (lf 1695887)) (node (lf 8121131109) (lf 1071944679626670112) (lf 8121131109) (lf 8121131109))) (node (node (lf 103914654638235) (lf 13087637548) (lf 103914654638235) (lf 103914654638235)) (node (lf 8120639529) (lf 1144019866925006912) (lf 8120639529) (lf 8120639529)) (node (lf 1126021967331868826) (lf 130851011411976) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 141304224719085) (lf 7231970450385677025328) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13221666949) (lf 3326221) (lf 13221666949) (lf 13221666949)) (node (lf 29139809902627) (lf 1026927930309902400) (lf 29139809902627) (lf 29139809902627)) (node (lf 12953575611) (lf 792718200235491354) (lf 12953575611) (lf 12953575611)) (node (lf 16040911015) (lf 9445426598155821203470) (lf 16040911015) (lf 16040911015))) (node (node (lf 5570207763) (lf 3277117) (lf 5570207763) (lf 5570207763)) (node (lf 11879686285) (lf 95668786282536) (lf 11879686285) (lf 11879686285)) (node (lf 98530627489893313900199942) (lf 12616958003) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826572574767) (lf 7231970434992514236436) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 101715631349909) (lf 3195245) (lf 101715631349909) (lf 101715631349909)) (node (lf 417811) (lf 6346382606463792283672) (lf 417811) (lf 417811)) (node (lf 14430150867) (lf 8781289765007005958152) (lf 14430150867) (lf 14430150867)) (node (lf 16443547861) (lf 8707745996286051516448) (lf 16443547861) (lf 16443547861))) (node (node (lf 18144022421519) (lf 16913031292) (lf 18144022421519) (lf 18144022421519)) (node (lf 11585104751533025091634) (lf 1112473779482869768) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 69825498701855) (lf 81373255860236) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358887647) (lf 8781532987974186729532) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 11208351879) (lf 3408153) (lf 11208351879) (lf 11208351879)) (node (lf 6912548903) (lf 1117015865977405536) (lf 6912548903) (lf 6912548903)) (node (lf 70922862567457) (lf 846775146974248992) (lf 70922862567457) (lf 70922862567457)) (node (lf 126459139653800) (lf 999877188910350350) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 83417800140907063963435012) (lf 3211591) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 61026049777679) (lf 136350985551916) (lf 61026049777679) (lf 61026049777679)) (node (lf 13490512069) (lf 16577511494) (lf 13490512069) (lf 13490512069)) (node (lf 9372022478413690945710) (lf 9445804903823055896596) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 102815008792731) (lf 3424627) (lf 102815008792731) (lf 102815008792731)) (node (lf 1098981675520925874) (lf 6641539521041959993372) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 134154714497220) (lf 6936696422425988169736) (lf 134154714497220) (lf 134154714497220)) (node (lf 1153058410315284664) (lf 8781713116566119088160) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 105014166282383) (lf 1026927927893983260) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570860061) (lf 98415418245128) (lf 68723570860061) (lf 68723570860061)) (node (lf 9371954918371161194702) (lf 9445453618654073847820) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023743073) (lf 130855037943876) (lf 70927023743073) (lf 70927023743073))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304224751841) (lf 130857722298476) (lf 77978150488493595035746308)) (node (lf 35736342732825) (lf 107213927350316) (lf 35736342732825) (lf 35736342732825)) (node (lf 139100906021021) (lf 78068748419086) (lf 139100906021021) (lf 139100906021021)) (node (lf 106993846205060452603936802) (lf 108861046964236) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 900812294652502150) (lf 3309861) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11342766217) (lf 94568200896536) (lf 11342766217) (lf 11342766217)) (node (lf 141300197695649) (lf 107764152565796) (lf 141300197695649) (lf 141300197695649)) (node (lf 1941613) (lf 140747018862606) (lf 1941613) (lf 1941613))) (node (node (lf 5838675991) (lf 3490139) (lf 5838675991) (lf 5838675991)) (node (lf 1450033) (lf 116561118134336) (lf 1450033) (lf 1450033)) (node (lf 1925315) (lf 17181892736) (lf 1925315) (lf 1925315)) (node (lf 2056439) (lf 122056126218266) (lf 2056439) (lf 2056439))) (node (node (lf 18143888187405) (lf 3408255) (lf 18143888187405) (lf 18143888187405)) (node (lf 2023591) (lf 6641602578033813061672) (lf 2023591) (lf 2023591)) (node (lf 6241869907) (lf 7305757404690416893960) (lf 6241869907) (lf 6241869907)) (node (lf 70926889492573) (lf 753700) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (node (lf 864779649745649816) (lf 1135006070465912884) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9298023808193998979228) (lf 135799618437140) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 130307497681093) (lf 7305577264003856629774) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 9961593097067773902854) (lf 3522869) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1417261) (lf 125354795368476) (lf 1417261) (lf 1417261)) (node (lf 1613893) (lf 135805658841124) (lf 1613893) (lf 1613893)) (node (lf 138554371817700) (lf 8707583860102396117012) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 18143619768329) (lf 3342691) (lf 18143619768329) (lf 18143619768329)) (node (lf 106114751783085) (lf 139652204838996) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040845519) (lf 76974940848136) (lf 16040845519) (lf 16040845519)) (node (lf 8389566549) (lf 96767761055776) (lf 8389566549) (lf 8389566549))) (node (node (lf 88521223348365) (lf 12885426187) (lf 88521223348365) (lf 88521223348365)) (node (lf 12416622745) (lf 1135023662652325972) (lf 12416622745) (lf 12416622745)) (node (lf 51133398294557) (lf 1071931485487595528) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153060609606975724) (lf 882802290162434096) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1543577607) (lf 3260687) (lf 1543577607) (lf 1543577607)) (node (lf 29140078370853) (lf 1135014321366990912) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325103) (lf 16577151002) (lf 12819325103) (lf 12819325103)) (node (lf 16711999717) (lf 7231844330904412749838) (lf 16711999717) (lf 16711999717))) (node (node (lf 82814444134824463330082835) (lf 3375425) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 15906218125) (lf 116559507521576) (lf 15906218125) (lf 15906218125)) (node (lf 127008023060679) (lf 999902477677985843) (lf 127008023060679) (lf 127008023060679)) (node (lf 110621361578709332567834670) (lf 107762072190996) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 828750302635278484) (lf 3342701) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1466515) (lf 9297861658262689251352) (lf 1466515) (lf 1466515)) (node (lf 14430134419) (lf 6493920521460625080328) (lf 14430134419) (lf 14430134419)) (node (lf 991351) (lf 9445624766435030515744) (lf 991351) (lf 991351))) (node (node (lf 52231030448159) (lf 878297595049787416) (lf 52231030448159) (lf 52231030448159)) (node (lf 105016045559963) (lf 792708304630841352) (lf 105016045559963) (lf 105016045559963)) (node (lf 105784551419033653416149022) (lf 6493947545257412608012) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9445881521099734106302) (lf 12617220156) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 7305658333200028598407) (lf 3195163) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15503532199) (lf 1135032463510175844) (lf 15503532199) (lf 15503532199)) (node (lf 96718788228421268288241712) (lf 10737836064) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925227) (lf 96766553096206) (lf 1925227) (lf 1925227))) (node (node (lf 83418980840616371656237060) (lf 3424585) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12819243183) (lf 102266258800686) (lf 12819243183) (lf 12819243183)) (node (lf 13490512009) (lf 974940) (lf 13490512009) (lf 13490512009)) (node (lf 70926084186161) (lf 8707583863400931000346) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 837756402579759250) (lf 3252619) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 466983) (lf 9371720694350722990108) (lf 466983) (lf 466983)) (node (lf 1098995421161226388) (lf 8707583853505326350344) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8389615707) (lf 882802288551657508) (lf 8389615707) (lf 8389615707))) (node (node (lf 105014032031887) (lf 878300893987373086) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723839311917) (lf 1153019920025387016) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918370892693662) (lf 9395535884) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926889590881) (lf 13288308806) (lf 70926889590881) (lf 70926889590881)))))) (node (node (node (node (node (lf 155653) (lf 70926621089889) (lf 1071965570348056646) (lf 155653)) (node (lf 7010483411371519295630) (lf 878300894658461736) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 95509714830349899919622172) (lf 891811141905858572) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 70925010329633) (lf 7231916387398939181068) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 9740061028098481635332) (lf 3440927) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8486285992611741450374) (lf 1144040762276560998) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115691323553) (lf 1112511164489383968) (lf 106115691323553) (lf 106115691323553)) (node (lf 8255299691) (lf 846754801445732366) (lf 8255299691) (lf 8255299691))) (node (node (lf 99516071190661) (lf 3293515) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015240155279) (lf 102266661453876) (lf 105015240155279) (lf 105015240155279)) (node (lf 1646729) (lf 15838576691) (lf 1646729) (lf 1646729)) (node (lf 1007733) (lf 1071941381091786778) (lf 1007733) (lf 1007733))) (node (node (lf 1286173) (lf 3473785) (lf 1286173) (lf 1286173)) (node (lf 1564857) (lf 9298113862040845713436) (lf 1564857) (lf 1564857)) (node (lf 12618104422856248672278) (lf 891787497707962376) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599003) (lf 891816085010481188) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1204359) (lf 1157564759124410560) (lf 1153051255569743964) (lf 1204359)) (node (lf 10625756967207516225564) (lf 878307492130979886) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139101174472877) (lf 9529876494) (lf 139101174472877) (lf 139101174472877)) (node (lf 59930162520101) (lf 130851279847436) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 1155085) (lf 3359023) (lf 1155085) (lf 1155085)) (node (lf 828759099802173576) (lf 10201464856) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 9445602264933595480224) (lf 2023460) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 62129722662957) (lf 7231817312605183361044) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10268893319) (lf 3293533) (lf 10268893319) (lf 10268893319)) (node (lf 62126769446959) (lf 139650862661696) (lf 62126769446959) (lf 62126769446959)) (node (lf 5302181903) (lf 135805524607068) (lf 5302181903) (lf 5302181903)) (node (lf 2056371) (lf 1071941381092245530) (lf 2056371) (lf 2056371))) (node (node (lf 51131384602653) (lf 3211649) (lf 51131384602653) (lf 51131384602653)) (node (lf 3825639465) (lf 1144008871808729132) (lf 3825639465) (lf 3825639465)) (node (lf 6376087579) (lf 108860778528776) (lf 6376087579) (lf 6376087579)) (node (lf 68726792364093) (lf 122052099670052) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 4630683653) (lf 3293449) (lf 4630683653) (lf 4630683653)) (node (lf 1335331) (lf 107214866874426) (lf 1335331) (lf 1335331)) (node (lf 8523358271) (lf 12013699092) (lf 8523358271) (lf 8523358271)) (node (lf 1099008066820260036) (lf 693632410356760590) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 113260302033030) (lf 3506487) (lf 113260302033030) (lf 113260302033030)) (node (lf 59927477755949) (lf 139648446742556) (lf 59927477755949) (lf 59927477755949)) (node (lf 1026937276696404162) (lf 11811577904) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1957999) (lf 9932406804) (lf 1957999) (lf 1957999))) (node (node (lf 10330428900450345598996) (lf 3359079) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 105564995961004) (lf 139653010145376) (lf 105564995961004) (lf 105564995961004)) (node (lf 1687752) (lf 6493893499862860808200) (lf 1687752) (lf 1687752)) (node (lf 16980582645) (lf 103364830920736) (lf 16980582645) (lf 16980582645))) (node (node (lf 846764701413228692) (lf 15033983072) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12416524441) (lf 135798813253640) (lf 12416524441) (lf 12416524441)) (node (lf 12839492374438441861204) (lf 78074720927756) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1153060609204256956) (lf 129754184122416) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 4764852231) (lf 3178773) (lf 4764852231) (lf 4764852231)) (node (lf 88255274414894044227608610) (lf 963886881576763476) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325151) (lf 1112519960179884058) (lf 17114325151) (lf 17114325151)) (node (lf 15503794345) (lf 9445453619753585475598) (lf 15503794345) (lf 15503794345))) (node (node (lf 1220629) (lf 3178821) (lf 1220629) (lf 1220629)) (node (lf 1062952877965025420) (lf 139649252048936) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8486466157489704943750) (lf 16577495108) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140203773452463) (lf 9932865556) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 17044376608787) (lf 3342703) (lf 17044376608787) (lf 17044376608787)) (node (lf 64324987297813) (lf 7822284261949826400280) (lf 64324987297813) (lf 64324987297813)) (node (lf 51132995624981) (lf 84671522357256) (lf 51132995624981) (lf 51132995624981)) (node (lf 2089207) (lf 140748226822176) (lf 2089207) (lf 2089207))) (node (node (lf 86441664369572614550798358) (lf 1135014318682636312) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16845856923) (lf 891811141637423112) (lf 16845856923) (lf 16845856923)) (node (lf 140202833862871) (lf 720652908609404940) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023841401) (lf 1071960072789917756) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 286727) (lf 116061638510497148122693696) (lf 14898937948) (lf 286727)) (node (lf 8191210140627843072142) (lf 107213658914856) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115557187757) (lf 16577036300) (lf 106115557187757) (lf 106115557187757)) (node (lf 17248821471) (lf 7231970430594467725324) (lf 17248821471) (lf 17248821471))) (node (node (lf 9740205152083657170948) (lf 3293473) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 26940786663433) (lf 139646433361987) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115557171361) (lf 1112518861070893088) (lf 106115557171361) (lf 106115557171361)) (node (lf 16846266603) (lf 9445615749340171108366) (lf 16846266603) (lf 16846266603))) (node (node (lf 7822122132367603810436) (lf 3490133) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452263) (lf 12080513076) (lf 16040452263) (lf 16040452263)) (node (lf 876611) (lf 15972810803) (lf 876611) (lf 876611)) (node (lf 811059) (lf 103364428267546) (lf 811059) (lf 811059))) (node (node (lf 51129505521691) (lf 3219847) (lf 51129505521691) (lf 51129505521691)) (node (lf 1564851) (lf 9298185919634883772444) (lf 1564851) (lf 1564851)) (node (lf 122609976533143) (lf 1062924286098178056) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114816699) (lf 1071960072789655588) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1597587) (lf 3162371) (lf 1597587) (lf 1597587)) (node (lf 106113677910169) (lf 1116999921649516590) (lf 106113677910169) (lf 106113677910169)) (node (lf 139100905971869) (lf 98415820898318) (lf 139100905971869) (lf 139100905971869)) (node (lf 13134604257418382426180) (lf 9445795892225754628108) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 9887652997285959254020) (lf 3260721) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15772115117) (lf 94568469331996) (lf 15772115117) (lf 15772115117)) (node (lf 581699) (lf 122052099334180) (lf 581699) (lf 581699)) (node (lf 13429734148749317144620) (lf 720657306655916052) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10671546503) (lf 3277151) (lf 10671546503) (lf 10671546503)) (node (lf 62126769446953) (lf 136352864600136) (lf 62126769446953) (lf 62126769446953)) (node (lf 1695943) (lf 140749501890652) (lf 1695943) (lf 1695943)) (node (lf 9224480056518695862450) (lf 10737713184) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51131384569869) (lf 13087522846) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362543129) (lf 9371846814931498893376) (lf 4362543129) (lf 4362543129)) (node (lf 14967070875) (lf 9127559176) (lf 14967070875) (lf 14967070875)) (node (lf 141304224768237) (lf 1062971565098647588) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 13221568645) (lf 3244301) (lf 13221568645) (lf 13221568645)) (node (lf 1368227) (lf 954870336271843392) (lf 1368227) (lf 1368227)) (node (lf 4228243487) (lf 1153002877058211860) (lf 4228243487) (lf 4228243487)) (node (lf 13208400238163494748198) (lf 84671925010446) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1204243) (lf 3440955) (lf 1204243) (lf 1204243)) (node (lf 59926403915789) (lf 10604118046) (lf 59926403915789) (lf 59926403915789)) (node (lf 1630279) (lf 96763197677616) (lf 1630279) (lf 1630279)) (node (lf 69826572574823) (lf 7231916391796985692180) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 84122774184073) (lf 3539303) (lf 84122774184073) (lf 84122774184073)) (node (lf 434227) (lf 138555109113976) (lf 434227) (lf 434227)) (node (lf 6107603027) (lf 639585920051429384) (lf 6107603027) (lf 6107603027)) (node (lf 16980549861) (lf 107762877497376) (lf 16980549861) (lf 16980549861))) (node (node (lf 1302559) (lf 1597552) (lf 1302559) (lf 1302559)) (node (lf 1531963) (lf 806222407751811080) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441811996) (lf 6493920523659648335884) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 115457138711704186634747966) (lf 1071953475720151088) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 11208302727) (lf 3326229) (lf 11208302727) (lf 11208302727)) (node (lf 1368103) (lf 1144030866671910996) (lf 1368103) (lf 1368103)) (node (lf 35738222010401) (lf 87968916471840) (lf 35738222010401) (lf 35738222010401)) (node (lf 16711753897) (lf 891790796242845710) (lf 16711753897) (lf 16711753897))) (node (node (lf 46731190542357) (lf 3293509) (lf 46731190542357) (lf 46731190542357)) (node (lf 34637904994319) (lf 116559775957036) (lf 34637904994319) (lf 34637904994319)) (node (lf 1477220814650114056) (lf 13288128563) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1076488969238724782) (lf 140747421515796) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 85232590957988797898440714) (lf 3482023) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 103916265447573) (lf 954846691403137048) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308438262509879316) (lf 8781343808202534502408) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1693419988264583224) (lf 1153009474127757344) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 105014166282395) (lf 954870333855924252) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723839311931) (lf 9127780360) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202699612375) (lf 87970325725196) (lf 140202699612375) (lf 140202699612375)) (node (lf 70927023808625) (lf 13154091076) (lf 70927023808625) (lf 70927023808625))))) (node (node (node (node (lf 286739) (lf 141304358969569) (lf 129757271130206) (lf 286739)) (node (lf 35736342749209) (lf 878300894926897196) (lf 35736342749209) (lf 35736342749209)) (node (lf 139100906021045) (lf 806232303759261710) (lf 139100906021045) (lf 139100906021045)) (node (lf 6913040483) (lf 882782498953134092) (lf 6913040483) (lf 6913040483))) (node (node (lf 900803497552822404) (lf 3195173) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 10920724719606218145828) (lf 1144052856904466556) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 141300197728417) (lf 103358119960612) (lf 141300197728417) (lf 141300197728417)) (node (lf 1958123) (lf 122055320911886) (lf 1958123) (lf 1958123))) (node (node (lf 7822230220957885309060) (lf 3473751) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 131403384938639) (lf 12483166266) (lf 131403384938639) (lf 131403384938639)) (node (lf 1794255) (lf 17180917811) (lf 1794255) (lf 1794255)) (node (lf 2007267) (lf 108861986488346) (lf 2007267) (lf 2007267))) (node (node (lf 33537051025421) (lf 3539325) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564823) (lf 9372080982320913285148) (lf 1564823) (lf 1564823)) (node (lf 1108007568553853078) (lf 792708307382304776) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926889607277) (lf 13288128548) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 872488965) (lf 3326211) (lf 872488965) (lf 872488965)) (node (lf 123705863938201) (lf 1026927929504596020) (lf 123705863938201) (lf 123705863938201)) (node (lf 9298023808194401697948) (lf 1152999578523328526) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13134604257418382180388) (lf 6493920524759159963662) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 94568470126724) (lf 3391797) (lf 94568470126724) (lf 94568470126724)) (node (lf 128655344124076) (lf 116558702215196) (lf 128655344124076) (lf 128655344124076)) (node (lf 1630403) (lf 129750358917156) (lf 1630403) (lf 1630403)) (node (lf 139104127639781) (lf 87970862596116) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1253401) (lf 3490145) (lf 1253401) (lf 1253401)) (node (lf 11216124835161333678120) (lf 14227996756) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14966972615) (lf 1153043562411065438) (lf 14966972615) (lf 14966972615)) (node (lf 8121131093) (lf 1153009474127298592) (lf 8121131093) (lf 8121131093))) (node (node (lf 86322065875085) (lf 13087653934) (lf 86322065875085) (lf 86322065875085)) (node (lf 8120639513) (lf 9298276011418640646208) (lf 8120639513) (lf 8120639513)) (node (lf 53332555817045) (lf 140746616209416) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224719037) (lf 103365904662576) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 882786900221427845) (lf 3162383) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 55528088969251) (lf 1035935129564659776) (lf 55528088969251) (lf 55528088969251)) (node (lf 12953575599) (lf 10335182874) (lf 12953575599) (lf 12953575599)) (node (lf 15503777959) (lf 720654008121032718) (lf 15503777959) (lf 15503777959))) (node (node (lf 1812127763) (lf 3309885) (lf 1812127763) (lf 1812127763)) (node (lf 15906250925) (lf 98967321215016) (lf 15906250925) (lf 15906250925)) (node (lf 98531217785703672605851654) (lf 12617932860) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076833839) (lf 103364025614356) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 101715094446217) (lf 3244397) (lf 101715094446217) (lf 101715094446217)) (node (lf 1482931) (lf 6641530511643681980440) (lf 1482931) (lf 1482931)) (node (lf 14698586323) (lf 5682263782215928414216) (lf 14698586323) (lf 14698586323)) (node (lf 16443547829) (lf 8781532972581023940640) (lf 16443547829) (lf 16443547829))) (node (node (lf 52229017165847) (lf 17047249022) (lf 52229017165847) (lf 52229017165847)) (node (lf 94905178124558541550665754) (lf 720650710592782344) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232909938719) (lf 666609716838957068) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304358887615) (lf 9445615774628938547260) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13355835527) (lf 3490073) (lf 13355835527) (lf 13355835527)) (node (lf 3154436131) (lf 1135030264486920288) (lf 3154436131) (lf 3154436131)) (node (lf 35737953509409) (lf 1112492472791433248) (lf 35737953509409) (lf 35737953509409)) (node (lf 1117019166727536808) (lf 1062927584633061390) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 83418980732527781374738436) (lf 3227975) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 61027123585039) (lf 138550008840236) (lf 61027123585039) (lf 61027123585039)) (node (lf 13490512069) (lf 999907980940656710) (lf 13490512069) (lf 13490512069)) (node (lf 70926084202605) (lf 6936696432321592819738) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 120407194837147) (lf 3473779) (lf 120407194837147) (lf 120407194837147)) (node (lf 9002857885867424759956) (lf 711654510547943452) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 117112082825364) (lf 87970057289736) (lf 117112082825364) (lf 117112082825364)) (node (lf 2056315) (lf 9445795903220870905888) (lf 2056315) (lf 2056315))) (node (node (lf 122606352326799) (lf 107212853608476) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738221977645) (lf 74774777397256) (lf 35738221977645) (lf 35738221977645)) (node (lf 8265145767599913156766) (lf 792710503452672012) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023743041) (lf 140750642741316) (lf 70927023743041) (lf 70927023743041))))) (node (node (node (node (lf 1106053) (lf 141304224751809) (lf 140753327095916) (lf 1106053)) (node (lf 53328528777241) (lf 1116999921515298860) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115557138605) (lf 78073311821838) (lf 106115557138605) (lf 106115557138605)) (node (lf 15504023779) (lf 9445624755439914237964) (lf 15504023779) (lf 15504023779))) (node (node (lf 900812294652502148) (lf 3326245) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 101716705222793) (lf 98966247473176) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197630113) (lf 135802839924772) (lf 141300197630113) (lf 141300197630113)) (node (lf 68727060930667) (lf 999877188910809102) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 2080563219) (lf 3178845) (lf 2080563219) (lf 2080563219)) (node (lf 26941189365801) (lf 123158187999296) (lf 26941189365801) (lf 26941189365801)) (node (lf 1925339) (lf 122057803939932) (lf 1925339) (lf 1925339)) (node (lf 2023651) (lf 129752707727386) (lf 2023651) (lf 2023651))) (node (node (lf 33537319477269) (lf 3441023) (lf 33537319477269) (lf 33537319477269)) (node (lf 2023575) (lf 1144006672785473576) (lf 2023575) (lf 2023575)) (node (lf 8255152219) (lf 103363220307976) (lf 8255152219) (lf 8255152219)) (node (lf 70926889492541) (lf 14898937892) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1409392645) (lf 3178761) (lf 1409392645) (lf 1409392645)) (node (lf 8265006124671624773784) (lf 1135014320561684532) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1564735) (lf 792714901700608020) (lf 1564735) (lf 1564735)) (node (lf 16443613413) (lf 81373390077966) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961593105863866925062) (lf 3359031) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 33538393350181) (lf 126454307012636) (lf 33538393350181) (lf 33538393350181)) (node (lf 55531042054213) (lf 140749501890596) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307833233580) (lf 8781370836397368541204) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 18143619751945) (lf 3375461) (lf 18143619751945) (lf 18143619751945)) (node (lf 106114751783081) (lf 139652339056726) (lf 106114751783081) (lf 106114751783081)) (node (lf 14966972559) (lf 5460875831733246869512) (lf 14966972559) (lf 14966972559)) (node (lf 8389566517) (lf 792721501521838112) (lf 8389566517) (lf 8389566517))) (node (node (lf 103914654638229) (lf 13087801408) (lf 103914654638229) (lf 103914654638229)) (node (lf 16711622837) (lf 1144030862041284692) (lf 16711622837) (lf 16711622837)) (node (lf 68725987057749) (lf 1152996279988224008) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513900345131196) (lf 8707746005082144538672) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2617319431) (lf 3293455) (lf 2617319431) (lf 2617319431)) (node (lf 55528357437477) (lf 1144021520621748288) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819325087) (lf 98416626204698) (lf 12819325087) (lf 12819325087)) (node (lf 15504023753) (lf 7305631307199385174030) (lf 15504023753) (lf 15504023753))) (node (node (lf 10134659219) (lf 3408193) (lf 10134659219) (lf 10134659219)) (node (lf 103915728511117) (lf 123156577386536) (lf 103915728511117) (lf 103915728511117)) (node (lf 8486466157489772093634) (lf 891820486345408580) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 110620845065368920025317422) (lf 882786896999645204) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 828746454143238280) (lf 3162479) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1482805) (lf 7822131139562495524888) (lf 1482805) (lf 1482805)) (node (lf 14698569875) (lf 6936642379230459625480) (lf 14698569875) (lf 14698569875)) (node (lf 1040503) (lf 10738171936) (lf 1040503) (lf 1040503))) (node (node (lf 17044242358287) (lf 878300893584719896) (lf 17044242358287) (lf 17044242358287)) (node (lf 12685107355) (lf 846751500763291656) (lf 12685107355) (lf 12685107355)) (node (lf 105785658228184424664121374) (lf 6936669403027247153164) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445881521099733975230) (lf 122058407919676) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1122313) (lf 3244315) (lf 1122313) (lf 1122313)) (node (lf 11745419427) (lf 1144039662764933220) (lf 11745419427) (lf 11745419427)) (node (lf 96718788228421268288241696) (lf 12013797408) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449976939) (lf 792711605917188110) (lf 7449976939) (lf 7449976939))) (node (node (lf 86321931657363) (lf 3162443) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702671) (lf 105564793733166) (lf 11879702671) (lf 11879702671)) (node (lf 13490512009) (lf 2023516) (lf 13490512009) (lf 13490512009)) (node (lf 1657395039200723052) (lf 891797393312612378) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 981871590655615122) (lf 3375481) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 417831) (lf 8412526031313100505116) (lf 417831) (lf 417831)) (node (lf 134154714382484) (lf 9445453616455050592264) (lf 134154714382484) (lf 134154714382484)) (node (lf 8389615675) (lf 11811553316) (lf 8389615675) (lf 8389615675))) (node (node (lf 122606218076303) (lf 878307491057238046) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723839311901) (lf 1153057303420731400) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371950412022486253726) (lf 76971988254732) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926889590849) (lf 122059079008326) (lf 70926889590849) (lf 70926889590849)))))) (node (node (node (node (node (lf 286725) (lf 70926621089857) (lf 1153030364848685126) (lf 286725)) (node (lf 8191075032088930599054) (lf 878304193193394216) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 95509714816837451367415836) (lf 9395658764) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 70925010313249) (lf 96766418878476) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 9740205143286557491204) (lf 3178785) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1384489) (lf 136352529055856) (lf 1384489) (lf 1384489)) (node (lf 141300197744817) (lf 1062937480237834272) (lf 141300197744817) (lf 141300197744817)) (node (lf 13355992209000642732130) (lf 107761669537806) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 99516339626117) (lf 3342667) (lf 99516339626117) (lf 99516339626117)) (node (lf 131404458762415) (lf 105565196386356) (lf 131404458762415) (lf 131404458762415)) (node (lf 745551) (lf 15839158380) (lf 745551) (lf 745551)) (node (lf 958563) (lf 96767358402586) (lf 958563) (lf 958563))) (node (node (lf 18143888236565) (lf 3506553) (lf 18143888236565) (lf 18143888236565)) (node (lf 1515687) (lf 9150593952646429409308) (lf 1515687) (lf 1515687)) (node (lf 12618104419007622332438) (lf 9127100424) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980598971) (lf 12616957988) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1335431) (lf 1157564759124213952) (lf 1153052355081388124) (lf 1335431)) (node (lf 10625756967207516209176) (lf 954870335063883822) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139101174472861) (lf 12013649934) (lf 139101174472861) (lf 139101174472861)) (node (lf 55531981545509) (lf 140746884644876) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1206980094170578948) (lf 3178801) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11745468579) (lf 136349643374616) (lf 11745468579) (lf 11745468579)) (node (lf 9445602264933327044768) (lf 6174433316) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 68727060930605) (lf 84672327663636) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14429659287) (lf 3342685) (lf 14429659287) (lf 14429659287)) (node (lf 35737416605737) (lf 117661166649416) (lf 35737416605737) (lf 35737416605737)) (node (lf 7449862223) (lf 130853897093212) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 846764694902702112) (lf 1859795) (lf 1859795))) (node (node (lf 33537050976269) (lf 13087473688) (lf 33537050976269) (lf 33537050976269)) (node (lf 3825639449) (lf 954865383100809274) (lf 3825639449) (lf 3825639449)) (node (lf 104576584825608357357961242) (lf 8191246156226359771144) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658419804) (lf 129749620588580) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 4630814725) (lf 3326217) (lf 4630814725) (lf 4630814725)) (node (lf 2617548835) (lf 1116999922454822970) (lf 2617548835) (lf 2617548835)) (node (lf 4228341807) (lf 9933086740) (lf 4228341807) (lf 4228341807)) (node (lf 1892455) (lf 6493947546356924235790) (lf 1892455) (lf 1892455))) (node (node (lf 113261375774854) (lf 3522871) (lf 113261375774854) (lf 113261375774854)) (node (lf 59926672416781) (lf 92369580261406) (lf 59926672416781) (lf 59926672416781)) (node (lf 954873085387358340) (lf 12013928496) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 62129856929895) (lf 81370034765844) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10330428896601853558792) (lf 3408231) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 105564995961000) (lf 16643981424) (lf 105564995961000) (lf 105564995961000)) (node (lf 1835214) (lf 6936615357632695353352) (lf 1835214) (lf 1835214)) (node (lf 16712114405) (lf 846764697050382368) (lf 16712114405) (lf 16712114405))) (node (node (lf 846764701413228684) (lf 15302418532) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 16711622825) (lf 135801497608240) (lf 16711622825) (lf 16711622825)) (node (lf 12839366271999406669852) (lf 5682263784414951669772) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2089087) (lf 130853695766576) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764917767) (lf 3195157) (lf 4764917767) (lf 4764917767)) (node (lf 88255274378863047984037892) (lf 116561319690324) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 1153019921233346586) (lf 1581121) (lf 1581121)) (node (lf 16711983305) (lf 792711602964299790) (lf 16711983305) (lf 16711983305))) (node (node (lf 15944596496403) (lf 3195205) (lf 15944596496403) (lf 15944596496403)) (node (lf 1433647) (lf 98967589650476) (lf 1433647) (lf 1433647)) (node (lf 1646665) (lf 107764152762436) (lf 1646665) (lf 1646665)) (node (lf 140203773255855) (lf 122055723565076) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 32437673631771) (lf 3375473) (lf 32437673631771) (lf 32437673631771)) (node (lf 93091568025198314593337380) (lf 864774698855563288) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327672045637) (lf 693629115579973640) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023655) (lf 999887084515459104) (lf 2023655) (lf 2023655))) (node (node (lf 86441664369572064459407374) (lf 878288799225069596) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224227824150620029082) (lf 891787500996575240) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025162911) (lf 6493974566855176880140) (lf 123710025162911) (lf 123710025162911)) (node (lf 70927023841393) (lf 108864805060676) (lf 70927023841393) (lf 70927023841393))))) (node (node (node (node (lf 548871) (lf 141304359002361) (lf 15838576732) (lf 548871)) (node (lf 1318945) (lf 1116999921246863400) (lf 1318945) (lf 1318945)) (node (lf 106115557187741) (lf 98415686680588) (lf 106115557187741) (lf 106115557187741)) (node (lf 15101321377) (lf 103363488743436) (lf 15101321377) (lf 15101321377))) (node (node (lf 110512261111941) (lf 3391779) (lf 110512261111941) (lf 110512261111941)) (node (lf 31339370061861) (lf 139651063988336) (lf 31339370061861) (lf 31339370061861)) (node (lf 141300197728441) (lf 1112519960582537248) (lf 141300197728441) (lf 141300197728441)) (node (lf 1941739) (lf 108861181181966) (lf 1941739) (lf 1941739))) (node (node (lf 7822230220957885309074) (lf 3359063) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12819226767) (lf 138550545711156) (lf 12819226767) (lf 12819226767)) (node (lf 876635) (lf 15973376110) (lf 876635) (lf 876635)) (node (lf 111830139851395718072385586) (lf 846761398515499034) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 15944730714125) (lf 3375485) (lf 15944730714125) (lf 15944730714125)) (node (lf 1466535) (lf 1144000075715706908) (lf 1466535) (lf 1466535)) (node (lf 1108007568553951430) (lf 1071931485487136776) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846119099) (lf 13153894436) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1597603) (lf 3195139) (lf 1597603) (lf 1597603)) (node (lf 123705863954585) (lf 1144021519413788718) (lf 123705863954585) (lf 123705863954585)) (node (lf 139100905906333) (lf 135799216242702) (lf 139100905906333) (lf 139100905906333)) (node (lf 13134604257418382426148) (lf 5682263785514463297550) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 10470137988) (lf 3309873) (lf 10470137988) (lf 10470137988)) (node (lf 15772115119) (lf 98966515908636) (lf 15772115119) (lf 15772115119)) (node (lf 680003) (lf 122057803939876) (lf 680003) (lf 680003)) (node (lf 13429788193594314407980) (lf 6493974571253223391252) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 14429708439) (lf 3318163) (lf 14429708439) (lf 14429708439)) (node (lf 11215908654132681343016) (lf 138551887888456) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1827023) (lf 140746079264860) (lf 1827023) (lf 1827023)) (node (lf 2007157) (lf 87967104532512) (lf 2007157) (lf 2007157))) (node (node (lf 88521223397525) (lf 13087604776) (lf 88521223397525) (lf 88521223397525)) (node (lf 8120705081) (lf 954868681635692608) (lf 8120705081) (lf 8120705081)) (node (lf 14698569883) (lf 122054918258696) (lf 14698569883) (lf 14698569883)) (node (lf 141304224768189) (lf 1071978764487606308) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 10000375941) (lf 3260685) (lf 10000375941) (lf 10000375941)) (node (lf 1859747) (lf 963877535526600768) (lf 1859747) (lf 1859747)) (node (lf 8523341871) (lf 720660606197432346) (lf 8523341871) (lf 8523341871)) (node (lf 15504007367) (lf 693632414114856974) (lf 15504007367) (lf 15504007367))) (node (node (lf 1543675923) (lf 3522875) (lf 1543675923) (lf 1543675923)) (node (lf 59927477723149) (lf 136350046027806) (lf 59927477723149) (lf 59927477723149)) (node (lf 56630687899719) (lf 999895880608145456) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129856897071) (lf 96766955749396) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 88520954929289) (lf 3391851) (lf 88520954929289) (lf 88520954929289)) (node (lf 483379) (lf 139654620758136) (lf 483379) (lf 483379)) (node (lf 5704933395) (lf 8190993954647226564616) (lf 5704933395) (lf 5704933395)) (node (lf 16980549845) (lf 882793494069411872) (lf 16980549845) (lf 16980549845))) (node (node (lf 18144022454287) (lf 16644595832) (lf 18144022454287) (lf 18144022454287)) (node (lf 67624193450011) (lf 693629112828510216) (lf 67624193450011) (lf 67624193450011)) (node (lf 1826911) (lf 6936642381429482881036) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186634616894) (lf 107764756545596) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13355786375) (lf 3227927) (lf 13355786375) (lf 13355786375)) (node (lf 2751782947) (lf 117660831318102) (lf 2751782947) (lf 2751782947)) (node (lf 35738221944865) (lf 792721498770374688) (lf 35738221944865) (lf 35738221944865)) (node (lf 136354878750920) (lf 9529753614) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 46732801155093) (lf 3342661) (lf 46732801155093) (lf 46732801155093)) (node (lf 61027123601455) (lf 123156845821996) (lf 61027123601455) (lf 61027123601455)) (node (lf 180324806475784) (lf 13289021510) (lf 180324806475784) (lf 180324806475784)) (node (lf 1144045712696787118) (lf 1153002877057990676) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 85232590957989897410068490) (lf 3359091) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 134702859460757) (lf 9298113859841822457880) (lf 134702859460757) (lf 134702859460757)) (node (lf 117112149942421) (lf 9445426594857286320136) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249018101) (lf 8707863089876363362336) (lf 17249018101) (lf 17249018101))) (node (node (lf 122606352326811) (lf 963877533110681628) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570860085) (lf 16577003528) (lf 68723570860085) (lf 68723570860085)) (node (lf 122610245099679) (lf 720652912367501324) (lf 122610245099679) (lf 122610245099679)) (node (lf 70927023808609) (lf 122058944790596) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 548883) (lf 141304358969537) (lf 130856782774366) (lf 548883)) (node (lf 53328528793625) (lf 878307491996762156) (lf 53328528793625) (lf 53328528793625)) (node (lf 103916399599773) (lf 720654013691068430) (lf 103916399599773) (lf 103916399599773)) (node (lf 7181475939) (lf 8707745985290935238668) (lf 7181475939) (lf 7181475939))) (node (node (lf 900812293645844612) (lf 3227941) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 97318121824393) (lf 85772107743256) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115288670369) (lf 103362079457316) (lf 106115288670369) (lf 106115288670369)) (node (lf 1925347) (lf 129751902421006) (lf 1925347) (lf 1925347))) (node (node (lf 1677910035) (lf 3490135) (lf 1677910035) (lf 1677910035)) (node (lf 131404458745999) (lf 138550948364346) (lf 131404458745999) (lf 131404458745999)) (node (lf 1925327) (lf 17181335680) (lf 1925327) (lf 1925327)) (node (lf 2007251) (lf 8781541976481743814682) (lf 2007251) (lf 2007251))) (node (node (lf 51129237069837) (lf 3359103) (lf 51129237069837) (lf 51129237069837)) (node (lf 2023615) (lf 7084306415907579953182) (lf 2023615) (lf 2023615)) (node (lf 1794139) (lf 8191147077034557440008) (lf 1794139) (lf 1794139)) (node (lf 70926889607261) (lf 999907975236206628) (lf 70926889607261) (lf 70926889607261)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 123708011454621) (lf 107214464221236) (lf 123708011454621) (lf 123708011454621)) (node (lf 9298023808194401632412) (lf 81367283302420) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15906676963) (lf 6936642382528994508814) (lf 15906676963) (lf 15906676963))) (node (node (lf 1171471) (lf 3424565) (lf 1171471) (lf 1171471)) (node (lf 128655344107682) (lf 117658213859356) (lf 128655344107682) (lf 128655344107682)) (node (lf 1728707) (lf 135805524607012) (lf 1728707) (lf 1728707)) (node (lf 139104127639725) (lf 720657310414012436) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 18143619768341) (lf 3514795) (lf 18143619768341) (lf 18143619768341)) (node (lf 11216124835161333661736) (lf 136353669906516) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 16040714439) (lf 1153057309192093790) (lf 16040714439) (lf 16040714439)) (node (lf 8121131061) (lf 7231916398394055458848) (lf 8121131061) (lf 8121131061))) (node (node (lf 103914386186389) (lf 13087703092) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953526453) (lf 1008922872280514644) (lf 12953526453) (lf 12953526453)) (node (lf 68725987057755) (lf 999873890375925768) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224653501) (lf 8707709976285125509168) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1105927) (lf 3211535) (lf 1105927) (lf 1105927)) (node (lf 55528357404707) (lf 107215269527616) (lf 55528357404707) (lf 55528357404707)) (node (lf 12953575583) (lf 12013748250) (lf 12953575583) (lf 12953575583)) (node (lf 131407143297191) (lf 6493974567954688507918) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5570224147) (lf 3326269) (lf 5570224147) (lf 5570224147)) (node (lf 12684992653) (lf 102265856147496) (lf 12684992653) (lf 12684992653)) (node (lf 98531217821732469624815622) (lf 12617441340) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 69826438324271) (lf 846758099980615700) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 101715631349897) (lf 3260781) (lf 101715631349897) (lf 101715631349897)) (node (lf 1532083) (lf 7822122132363240767512) (lf 1532083) (lf 1532083)) (node (lf 14295916691) (lf 5903624711100845686792) (lf 14295916691) (lf 14295916691)) (node (lf 16443416757) (lf 108862389141536) (lf 16443416757) (lf 16443416757))) (node (node (lf 34636831121423) (lf 878287699444989976) (lf 34636831121423) (lf 34636831121423)) (node (lf 11585104751532957909018) (lf 806232303356608520) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825364451359) (lf 9445399575458545303564) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304358756543) (lf 108864268189756) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 13355901063) (lf 3522841) (lf 13355901063) (lf 13355901063)) (node (lf 6912598055) (lf 125357412712548) (lf 6912598055) (lf 6912598055)) (node (lf 70922862469153) (lf 1112496870838009888) (lf 70922862469153) (lf 70922862469153)) (node (lf 136354878521512) (lf 1152999578522648590) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 83418980840616371656237074) (lf 3375433) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 11142328850567662002214) (lf 139649520484396) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 110514274869385) (lf 753715) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856946225) (lf 87971265249306) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 120409073885339) (lf 3506547) (lf 120409073885339) (lf 120409073885339)) (node (lf 1098979476296319124) (lf 6641602571436743295004) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 134154714497172) (lf 720650713344245768) (lf 134154714497172) (lf 134154714497172)) (node (lf 8523849851) (lf 9445804910420125663264) (lf 8523849851) (lf 8523849851))) (node (node (lf 122608365609119) (lf 1116999920441557020) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738221977629) (lf 135798813589512) (lf 35738221977629) (lf 35738221977629)) (node (lf 9371954918371161194654) (lf 846753699786424332) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023611969) (lf 1062957271447470148) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 1204357) (lf 141304224555201) (lf 140753461313646) (lf 1204357)) (node (lf 53330676293657) (lf 1135014320024813612) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557138589) (lf 135799215783950) (lf 106115557138589) (lf 106115557138589)) (node (lf 8634112179769926238370) (lf 9395994636) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 106507) (lf 3375401) (lf 106507) (lf 106507)) (node (lf 12416589993) (lf 105563317338136) (lf 12416589993) (lf 12416589993)) (node (lf 7121298999747529801888) (lf 417828) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 68726792478821) (lf 1152999578523107342) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 5838725143) (lf 3195229) (lf 5838725143) (lf 5838725143)) (node (lf 62125695688749) (lf 12885819456) (lf 62125695688749) (lf 62125695688749)) (node (lf 128657491869890) (lf 135804584968284) (lf 128657491869890) (lf 128657491869890)) (node (lf 2023635) (lf 130852219371546) (lf 2023635) (lf 2023635))) (node (node (lf 51129505521685) (lf 3473791) (lf 51129505521685) (lf 51129505521685)) (node (lf 9076653869361316282518) (lf 6862999537914772619308) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6241869851) (lf 846751502910849032) (lf 6241869851) (lf 6241869851)) (node (lf 70926889361469) (lf 15838576676) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 2483134469) (lf 3211529) (lf 2483134469) (lf 2483134469)) (node (lf 1008911880453079196) (lf 1144021519816441908) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4362592315) (lf 882786895388893204) (lf 4362592315) (lf 4362592315)) (node (lf 15906676933) (lf 666610816350584846) (lf 15906676933) (lf 15906676933))) (node (node (lf 9961593105864873598986) (lf 3408183) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 26941055082509) (lf 10469900316) (lf 26941055082509) (lf 26941055082509)) (node (lf 11953868501719538221060) (lf 140754065293348) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 138554371817644) (lf 9445453623052120358932) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 31338296188949) (lf 3391845) (lf 31338296188949) (lf 31338296188949)) (node (lf 864788446912544936) (lf 15033303136) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16040714383) (lf 5682236760618164142088) (lf 16040714383) (lf 16040714383)) (node (lf 7852564565) (lf 8191147090228696973344) (lf 7852564565) (lf 7852564565))) (node (node (lf 103914654638221) (lf 13423370312) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953526441) (lf 1135043453861691504) (lf 12953526441) (lf 12953526441)) (node (lf 53332555767837) (lf 8707863076682223829000) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153060609606975676) (lf 108863462883376) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 4764803079) (lf 3326223) (lf 4764803079) (lf 4764803079)) (node (lf 55528894308389) (lf 109964249923656) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325179) (lf 999897533902471194) (lf 17114325179) (lf 17114325179)) (node (lf 15504023721) (lf 87970459942926) (lf 15504023721) (lf 15504023721))) (node (node (lf 10403094675) (lf 3440961) (lf 10403094675) (lf 10403094675)) (node (lf 130304812916909) (lf 11275206696) (lf 130304812916909) (lf 130304812916909)) (node (lf 7896134315035445444742) (lf 13153894451) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 110621361578709332567638062) (lf 8707745989688981749780) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 828750302635278472) (lf 3211631) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 33538930286629) (lf 7822176175558769311768) (lf 33538930286629) (lf 33538930286629)) (node (lf 8043744303020015894674) (lf 81372987424776) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974951) (lf 122056528871456) (lf 974951) (lf 974951))) (node (node (lf 34636696870927) (lf 954870333587488792) (lf 34636696870927) (lf 34636696870927)) (node (lf 16845873339) (lf 1112492471180820488) (lf 16845873339) (lf 16845873339)) (node (lf 123710025195735) (lf 7231817308207136849932) (lf 123710025195735) (lf 123710025195735)) (node (lf 9445881518900173848766) (lf 129754989428796) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 22541666164743) (lf 3277083) (lf 22541666164743) (lf 22541666164743)) (node (lf 15503515811) (lf 126456924340326) (lf 15503515811) (lf 15503515811)) (node (lf 106115691421873) (lf 10738393120) (lf 106115691421873) (lf 106115691421873)) (node (lf 7315742819) (lf 8191147080333092323342) (lf 7315742819) (lf 7315742819))) (node (node (lf 99516071190675) (lf 3195211) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040468655) (lf 11677859886) (lf 16040468655) (lf 16040468655)) (node (lf 1646789) (lf 14898937907) (lf 1646789) (lf 1646789)) (node (lf 13577380161132323242032) (lf 10335059994) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 981886983952629915) (lf 3408249) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 319511) (lf 8412553052910864777244) (lf 319511) (lf 319511)) (node (lf 1761367) (lf 792708304429416456) (lf 1761367) (lf 1761367)) (node (lf 8523833403) (lf 96763197653028) (lf 8523833403) (lf 8523833403))) (node (node (lf 122608365592731) (lf 954870333990141982) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723570810925) (lf 98415686221836) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843297) (lf 1062926485121433612) (lf 1843297) (lf 1843297)) (node (lf 70926889525345) (lf 129755660517446) (lf 70926889525345) (lf 70926889525345)))))) (node (node (node (node (node (lf 548869) (lf 70926620958785) (lf 8781650087062056714310) (lf 548869)) (node (lf 8191210140627843104918) (lf 878307491728326696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 95509714830349899516968988) (lf 12013633548) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1585337444088922204) (lf 792710506405560332) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 9740205152082650513412) (lf 3211553) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26940786663461) (lf 138546787516483) (lf 26940786663461) (lf 26940786663461)) (node (lf 141300197744801) (lf 1062947929088426016) (lf 141300197744801) (lf 141300197744801)) (node (lf 16040960235) (lf 882783598464761870) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136348821) (lf 3277139) (lf 117110136348821) (lf 117110136348821)) (node (lf 131403519221903) (lf 116560312827956) (lf 131403519221903) (lf 131403519221903)) (node (lf 876623) (lf 15838666860) (lf 876623) (lf 876623)) (node (lf 1007715) (lf 8191147086930162090010) (lf 1007715) (lf 1007715))) (node (node (lf 18143888236557) (lf 3539321) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515671) (lf 9298167905236374257692) (lf 1515671) (lf 1515671)) (node (lf 12618104422856248573974) (lf 74772964999176) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17114816747) (lf 103360267517988) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1597575) (lf 1157564758855778496) (lf 8781713150650979549278) (lf 1597575)) (node (lf 106113677910173) (lf 1026927929101942830) (lf 106113677910173) (lf 106113677910173)) (node (lf 103915996946589) (lf 9530433550) (lf 103915996946589) (lf 103915996946589)) (node (lf 64328745918533) (lf 1062926485121892364) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 1206988890263601156) (lf 3211569) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12550791341) (lf 138548666662936) (lf 12550791341) (lf 12550791341)) (node (lf 9445602263833815416992) (lf 12013240356) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 68726792429613) (lf 693635712649740308) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10671546515) (lf 3162463) (lf 10671546515) (lf 10671546515)) (node (lf 62125695672361) (lf 126457259802696) (lf 62125695672361) (lf 62125695672361)) (node (lf 6375989263) (lf 135805658841180) (lf 6375989263) (lf 6375989263)) (node (lf 1859763) (lf 882793492458536992) (lf 1859763) (lf 1859763))) (node (node (lf 51129237020685) (lf 10469531676) (lf 51129237020685) (lf 51129237020685)) (node (lf 8120639541) (lf 900825486107148352) (lf 8120639541) (lf 8120639541)) (node (lf 14967070931) (lf 8781541966586139164680) (lf 14967070931) (lf 14967070931)) (node (lf 114852675792889672658419772) (lf 130849266434084) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 9463472261) (lf 3178765) (lf 9463472261) (lf 9463472261)) (node (lf 6644080675) (lf 1144021520219095098) (lf 6644080675) (lf 6644080675)) (node (lf 4228341791) (lf 16577101844) (lf 4228341791) (lf 4228341791)) (node (lf 61029808365639) (lf 6936669404126758780942) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 113261375897743) (lf 3359035) (lf 113261375897743) (lf 113261375897743)) (node (lf 33538124849165) (lf 98966650126366) (lf 33538124849165) (lf 33538124849165)) (node (lf 1026930679425286276) (lf 11812134960) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 69826572574827) (lf 1071938082556903444) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10330428900450345598984) (lf 3424615) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 105564995944616) (lf 16912449648) (lf 105564995944616) (lf 105564995944616)) (node (lf 1835208) (lf 7231763262812585050120) (lf 1835208) (lf 1835208)) (node (lf 16712114389) (lf 8707709967489032486944) (lf 16712114389) (lf 16712114389))) (node (node (lf 846763051944411276) (lf 15436636262) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16711622809) (lf 2023475) (lf 16711622809) (lf 16711622809)) (node (lf 12839492374438441861148) (lf 5903624713299868942348) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70927023726687) (lf 140749300564016) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 9597689991) (lf 3227925) (lf 9597689991) (lf 9597689991)) (node (lf 88255274414894044026257412) (lf 1117009268907638868) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738356162593) (lf 1153057304628690970) (lf 35738356162593) (lf 35738356162593)) (node (lf 16711983273) (lf 846754799298052110) (lf 16711983273) (lf 16711983273))) (node (node (lf 46730922074131) (lf 3227973) (lf 46730922074131) (lf 46730922074131)) (node (lf 26941189316623) (lf 102266124582956) (lf 26941189316623) (lf 26941189316623)) (node (lf 40136939708425) (lf 1153029268759904324) (lf 40136939708425) (lf 40136939708425)) (node (lf 1144045712696983758) (lf 129752305074196) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 85232590831888008332066826) (lf 3441009) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 93091568025198314593337364) (lf 8265096191712208519192) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51132995510293) (lf 8191047997842755108872) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023639) (lf 1062937480238170144) (lf 2023639) (lf 2023639))) (node (node (lf 88521357615255) (lf 878296495806578716) (lf 88521357615255) (lf 88521357615255)) (node (lf 1548349) (lf 9127223304) (lf 1548349) (lf 1548349)) (node (lf 140202833862863) (lf 6936696424625011425292) (lf 140202833862863) (lf 140202833862863)) (node (lf 70927023841377) (lf 891820484533469252) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 155659) (lf 141304359002337) (lf 15972810844) (lf 155659)) (node (lf 18144022470681) (lf 1135014319756378152) (lf 18144022470681) (lf 18144022470681)) (node (lf 139101174472891) (lf 1153057303689166860) (lf 139101174472891) (lf 139101174472891)) (node (lf 17248821409) (lf 846753701934104588) (lf 17248821409) (lf 17248821409))) (node (node (lf 110512261243017) (lf 3457315) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786647049) (lf 1135043458626453624) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115557105825) (lf 1153057305031344160) (lf 106115557105825) (lf 106115557105825)) (node (lf 16040943843) (lf 891790797719519246) (lf 16040943843) (lf 16040943843))) (node (node (lf 7822230218758660702340) (lf 3408215) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040583343) (lf 105565599039546) (lf 16040583343) (lf 16040583343)) (node (lf 12175328519692063621130) (lf 15972884590) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2023669) (lf 8781496940485470027802) (lf 2023669) (lf 2023669))) (node (node (lf 33537051025429) (lf 3391869) (lf 33537051025429) (lf 33537051025429)) (node (lf 1466519) (lf 9298275991627431346204) (lf 1466519) (lf 1466519)) (node (lf 1108007568553951382) (lf 1152996279987765256) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9372081034554964132026) (lf 107758314094628) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 873787397950718084) (lf 3227907) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123708011454623) (lf 878307492533633076) (lf 123708011454623) (lf 123708011454623)) (node (lf 7084401006900703232156) (lf 999897533097164814) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 13134568224772871192612) (lf 5903624714399380570126) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 11543879812) (lf 3326257) (lf 11543879812) (lf 11543879812)) (node (lf 102266259734690) (lf 102265050841116) (lf 102266259734690) (lf 102266259734690)) (node (lf 811075) (lf 135804584968228) (lf 811075) (lf 811075)) (node (lf 13429788191944845590572) (lf 6936696429023057936404) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14429642887) (lf 3342687) (lf 14429642887) (lf 14429642887)) (node (lf 11216124826914795126824) (lf 139651399532616) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1958095) (lf 140754065293404) (lf 1958095) (lf 1958095)) (node (lf 8389599349) (lf 1062937480237711392) (lf 8389599349) (lf 8389599349))) (node (node (lf 88521223397517) (lf 11543085067) (lf 88521223397517) (lf 88521223397517)) (node (lf 3825541145) (lf 1116998268758130752) (lf 3825541145) (lf 3825541145)) (node (lf 16846119067) (lf 129751499767816) (lf 16846119067) (lf 16846119067)) (node (lf 139105067180221) (lf 1071986461069115428) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 13221601413) (lf 3293453) (lf 13221601413) (lf 13221601413)) (node (lf 24741763391523) (lf 1008913531800387648) (lf 24741763391523) (lf 24741763391523)) (node (lf 8523341855) (lf 84665818185754) (lf 8523341855) (lf 8523341855)) (node (lf 16040911047) (lf 8191048001141289992206) (lf 16040911047) (lf 16040911047))) (node (node (lf 1812111379) (lf 3178813) (lf 1812111379) (lf 1812111379)) (node (lf 12685025453) (lf 94569274638376) (lf 12685025453) (lf 12685025453)) (node (lf 98531217821735768226848834) (lf 1112496872717058108) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 69826572574799) (lf 792714904452071444) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 88520954912905) (lf 3178861) (lf 88520954912905) (lf 88520954912905)) (node (lf 417827) (lf 139654889193596) (lf 417827) (lf 417827)) (node (lf 102157552558725185994768402) (lf 8707502788712033533960) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980549813) (lf 8191237162221244547104) (lf 16980549813) (lf 16980549813))) (node (node (lf 52229017165851) (lf 16912449603) (lf 52229017165851) (lf 52229017165851)) (node (lf 11584834534455804051482) (lf 806229004821676040) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 53332690001951) (lf 7231790286609372577804) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358985919) (lf 882808887232200764) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 10134610055) (lf 3375385) (lf 10134610055) (lf 10134610055)) (node (lf 3154452519) (lf 123158389456992) (lf 3154452519) (lf 3154452519)) (node (lf 70922862567473) (lf 846764694902824992) (lf 70922862567473) (lf 70922862567473)) (node (lf 136354878750888) (lf 78071499882510) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 46732801187861) (lf 3162439) (lf 46732801187861) (lf 46732801187861)) (node (lf 61026184060943) (lf 11543642156) (lf 61026184060943) (lf 61026184060943)) (node (lf 180324806459400) (lf 13288529990) (lf 180324806459400) (lf 180324806459400)) (node (lf 1144045712428351662) (lf 9445795896623801139220) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 87421711769747) (lf 3391859) (lf 87421711769747) (lf 87421711769747)) (node (lf 846777897163571348) (lf 1134990677303492632) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 134704470204565) (lf 720650709586149384) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249018041) (lf 8781650066171335786528) (lf 17249018041) (lf 17249018041))) (node (node (lf 88521357582479) (lf 1008913529384468508) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570860077) (lf 74772965122056) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699612319) (lf 8707583855704349605900) (lf 140202699612319) (lf 140202699612319)) (node (lf 70927023808577) (lf 129755526299716) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 548899) (lf 141304358772929) (lf 140752387571806) (lf 548899)) (node (lf 53330676293663) (lf 1026927928967725100) (lf 53330676293663) (lf 53330676293663)) (node (lf 139100906021037) (lf 1112477078420455438) (lf 139100906021037) (lf 139100906021037)) (node (lf 6778806307) (lf 9445615748240659480588) (lf 6778806307) (lf 6778806307))) (node (node (lf 7379454317793297612932) (lf 3260709) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879653543) (lf 92369177608216) (lf 11879653543) (lf 11879653543)) (node (lf 141300197695665) (lf 135802302988324) (lf 141300197695665) (lf 141300197695665)) (node (lf 2056427) (lf 130851414065166) (lf 2056427) (lf 2056427))) (node (node (lf 2080579607) (lf 3539287) (lf 2080579607) (lf 2080579607)) (node (lf 8781505959783715618958) (lf 109964048269376) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1794243) (lf 17180917879) (lf 1794243) (lf 1794243)) (node (lf 2007219) (lf 10335518746) (lf 2007219) (lf 2007219))) (node (node (lf 51131384569883) (lf 3383707) (lf 51131384569883) (lf 51131384569883)) (node (lf 1368215) (lf 756691606333358110) (lf 1368215) (lf 1368215)) (node (lf 6376104027) (lf 8707655911099364409352) (lf 6376104027) (lf 6376104027)) (node (lf 68727732019293) (lf 1062958370958917668) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 2483101701) (lf 2483101701)) (node (lf 123708011454617) (lf 1116999922052169780) (lf 123708011454617) (lf 123708011454617)) (node (lf 9298010295745849426076) (lf 81371846705172) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15369789637) (lf 7231790287708884205582) (lf 15369789637) (lf 15369789637))) (node (node (lf 9961448981879698046982) (lf 3473717) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 128655344124066) (lf 123155772080156) (lf 128655344124066) (lf 128655344124066)) (node (lf 1859779) (lf 130853897093156) (lf 1859779) (lf 1859779)) (node (lf 139104127590573) (lf 8191075026037589147668) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13745439023113) (lf 3539297) (lf 13745439023113) (lf 13745439023113)) (node (lf 97318524526761) (lf 138552693194836) (lf 97318524526761) (lf 97318524526761)) (node (lf 13893165199) (lf 630578717038575624) (lf 13893165199) (lf 13893165199)) (node (lf 8389566565) (lf 7305703374689027883040) (lf 8389566565) (lf 8389566565))) (node (node (lf 103914386186381) (lf 13087752250) (lf 103914386186381) (lf 103914386186381)) (node (lf 12416622761) (lf 9298185950421209350228) (lf 12416622761) (lf 12416622761)) (node (lf 68725718605909) (lf 1062924286098636808) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104664527037) (lf 107763951239216) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1006706695) (lf 3244303) (lf 1006706695) (lf 1006706695)) (node (lf 55528894275619) (lf 1116999922857476160) (lf 55528894275619) (lf 55528894275619)) (node (lf 17114341567) (lf 10335739930) (lf 17114341567) (lf 17114341567)) (node (lf 9076870067985174806694) (lf 6936696425724523053070) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5570256915) (lf 3350935) (lf 5570256915) (lf 5570256915)) (node (lf 15906349229) (lf 105564391079976) (lf 15906349229) (lf 15906349229)) (node (lf 98531217821735768159698950) (lf 103360267518003) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110621361578709332567834702) (lf 7305793440084505690132) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 720660063086346376) (lf 3309933) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1466531) (lf 702645112269930520) (lf 1466531) (lf 1466531)) (node (lf 14698602707) (lf 666607514057605128) (lf 14698602707) (lf 14698602707)) (node (lf 9298276040562678857908) (lf 8707755003485306273824) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 52229017165839) (lf 878294296514854936) (lf 52229017165839) (lf 52229017165839)) (node (lf 12819341499) (lf 74770213535752) (lf 12819341499) (lf 12819341499)) (node (lf 105785658228184424664186958) (lf 5903651734897633214476) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9445881521099734106334) (lf 8781541995173441486908) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13356032135) (lf 3162395) (lf 13356032135) (lf 13356032135)) (node (lf 11745435815) (lf 1117018065000661092) (lf 11745435815) (lf 11745435815)) (node (lf 96716463925156082222497824) (lf 891811143248035872) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 136354744303784) (lf 7231916388498450808846) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 83418980840616371454885892) (lf 3408201) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879702695) (lf 98967723868206) (lf 11879702695) (lf 11879702695)) (node (lf 1646791) (lf 1466460) (lf 1646791) (lf 1646791)) (node (lf 70926084202545) (lf 720660608948895770) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 120409073901723) (lf 3539315) (lf 120409073901723) (lf 120409073901723)) (node (lf 1098981675319574676) (lf 6862963500321660567580) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1098995421161226388) (lf 8191075019440519381000) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8389615723) (lf 846773490995822628) (lf 8389615723) (lf 8389615723))) (node (node (lf 87421577519247) (lf 1135014318951071772) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723839311925) (lf 999897532694511624) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918371161129118) (lf 882782497342259212) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926889590897) (lf 9445795923012080205892) (lf 70926889590897) (lf 70926889590897))))) (node (node (node (node (lf 1335429) (lf 141303956119745) (lf 1071978764487606364) (lf 1335429)) (node (lf 10625612834976808796184) (lf 1144021519279570988) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139101174472885) (lf 882783600276701198) (lf 139101174472885) (lf 139101174472885)) (node (lf 1876069) (lf 122055186694156) (lf 1876069) (lf 1876069))) (node (node (lf 122891) (lf 3408169) (lf 122891) (lf 122891)) (node (lf 11879653513) (lf 116558433779736) (lf 11879653513) (lf 11879653513)) (node (lf 9445602264933595545776) (lf 1466404) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 59930565189677) (lf 6493947549655459119124) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 84023517438318590189256710) (lf 3244381) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35737416622121) (lf 136352327729216) (lf 35737416622121) (lf 35737416622121)) (node (lf 6375989319) (lf 129754385449052) (lf 6375989319) (lf 6375989319)) (node (lf 2056419) (lf 140747824168986) (lf 2056419) (lf 2056419))) (node (node (lf 33537319477261) (lf 3539327) (lf 33537319477261) (lf 33537319477261)) (node (lf 1515577) (lf 7379508371979579588652) (lf 1515577) (lf 1515577)) (node (lf 6376087635) (lf 8191201120230085984264) (lf 6376087635) (lf 6376087635)) (node (lf 68727329366109) (lf 15972810788) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 4630618117) (lf 3227913) (lf 4630618117) (lf 4630618117)) (node (lf 1008911880453079192) (lf 878307492936286266) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4362592303) (lf 882803943187972116) (lf 4362592303) (lf 4362592303)) (node (lf 16443547845) (lf 8191020979543525720078) (lf 16443547845) (lf 16443547845))) (node (node (lf 81605370723245044522893318) (lf 3424567) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 59926672416805) (lf 136349911810076) (lf 59926672416805) (lf 59926672416805)) (node (lf 11953940559313576148996) (lf 846773490995847216) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1135037413930598572) (lf 882786895388770324) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 31337759285257) (lf 3457381) (lf 31337759285257) (lf 31337759285257)) (node (lf 864788446912544936) (lf 136354475212896) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 15034073288) (lf 5903597689503081414664) (lf 15034073288) (lf 15034073288)) (node (lf 7852564533) (lf 8707655924293503942688) (lf 7852564533) (lf 7852564533))) (node (node (lf 103914386137229) (lf 14228676692) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953526425) (lf 1144050653250650224) (lf 12953526425) (lf 12953526425)) (node (lf 68725987057693) (lf 9445732839631948070920) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606910140) (lf 11811913776) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1543626759) (lf 3358995) (lf 1543626759) (lf 1543626759)) (node (lf 55528894341157) (lf 1135017070347386952) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819226783) (lf 1062947928685772826) (lf 12819226783) (lf 12819226783)) (node (lf 16711999689) (lf 720654011879129102) (lf 16711999689) (lf 16711999689))) (node (node (lf 14161240211) (lf 3522881) (lf 14161240211) (lf 14161240211)) (node (lf 130304007577741) (lf 136350717116456) (lf 130304007577741) (lf 130304007577741)) (node (lf 8486430125394151096454) (lf 13154803780) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 110621361578709332299202606) (lf 108861583835156) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 828750302635262088) (lf 3285391) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 64325255864341) (lf 7822194189957278826520) (lf 64325255864341) (lf 64325255864341)) (node (lf 1744981) (lf 666607517815701512) (lf 1744981) (lf 1744981)) (node (lf 974935) (lf 129753110380576) (lf 974935) (lf 974935))) (node (node (lf 52228882915343) (lf 107212585173016) (lf 52228882915343) (lf 52228882915343)) (node (lf 138001394393243) (lf 882803942382665736) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202833862875) (lf 84671790792716) (lf 140202833862875) (lf 140202833862875)) (node (lf 9408965512754617893054) (lf 130854501072956) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 40134925950983) (lf 3293467) (lf 40134925950983) (lf 40134925950983)) (node (lf 11745419399) (lf 1117019164512288870) (lf 11745419399) (lf 11745419399)) (node (lf 106115691421857) (lf 16577200160) (lf 106115691421857) (lf 106115691421857)) (node (lf 8255283307) (lf 7231970431693979353102) (lf 8255283307) (lf 8255283307))) (node (node (lf 86321931657349) (lf 3244363) (lf 86321931657349) (lf 86321931657349)) (node (lf 97318524477583) (lf 136351119769646) (lf 97318524477583) (lf 97318524477583)) (node (lf 13490495625) (lf 14899634270) (lf 13490495625) (lf 13490495625)) (node (lf 1657395039200722992) (lf 84668569649178) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 981886983818403986) (lf 3424633) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 93696104730989123072213014) (lf 864776897878818844) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 52232641470535) (lf 846751500763168776) (lf 52232641470535) (lf 52232641470535)) (node (lf 17114833147) (lf 1062946276330831908) (lf 17114833147) (lf 17114833147))) (node (node (lf 122606218043535) (lf 107212987826206) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723570810909) (lf 882803942651101196) (lf 68723570810909) (lf 68723570810909)) (node (lf 70925010329693) (lf 1152998479011020812) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889525313) (lf 130855172161606) (lf 70926889525313) (lf 70926889525313)))))))
set_option maxRecDepth 524288 in
private def p36649 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46ae30285c6a3530d541f251a786221a4c1584e9d8f361e8c74e45918ece16428d2c35b021d21de43b80f31312218a8d1c46d0661468634b872aa33f11bc20149479302251a457c8d7115d46763b7839c92df25bc386519b809a06cc06e8110a333008c0c0517d86221a4c8be5197a3121caa89ec121223121960fd913c8117262c432408981160004044519589fa14fa8c9c393093922a63cd9000907f0cd441f897911514646272853e892f048424b518f909a222411248f9930223e28c6c0f710cf25e4433518b90ee26244714911930224428c4c4b70d2a14728c3c6970d2a1caa8c2c21f230721dc4c48884a3030c448a6468f8d221a3c395517f88da088a8bec2b7004a03228bdc487073a1dbc414517983da44ea8bbc02b0a3945d6099810aa2e716ac0be5171849a0ada8b7c7d10dd945b63a187c0a2d712dc3955169835e02b28b3c3bf093945962ff85c6a203183c2a245098a1214148805163829e024a8b0c01d02fd457e2d58180a2bb157c087515b8c1615128acc067207d23464af88d090a3235c4285157826602128aac025018922264af8888a2a71a4c8a8c2e30565453e4c5891ca29b1a4c376514b8036030a8a4d09b0b8d451e349851ca28b068c2e3514380ce030a8a0c3cb227f1a4c15b513d81ba44ee2d5817aa27300cc0535137814a211c4248989131621dc41e81670012021a89ac307018943ee019808690fb061c88d80cf21f51ece4af887c8f5b1eb43d9872aa2670f743c75131859639b2897c2c5225b4494053512b8f460b340d586ad208a02a2894c5f91245121e24384990739449e1ac8357005d449682286aca2470a3c1305121891a0e7288fc311018922b649688aca1ef00fc87b511d8542054c04b511b813a00ec0cc80a4a233025404983c302b1445e0f781f10739255e13890288bf324b44ab45f58bf2144c2fa51158a2a146c2f950cd8ec6117486647db8ec61f6a889c7750eb61f9436887caa2230214429c853131220ea482c9050a1d443e22b849ea1c725e441f4995a1c626524a8c98b12a141de3b09076a21b0f1c83b43d3869a0f4a101c3870706080a885c8d92213265c4ca51078b46077c0b3510587261292881c235094544060678166a1ff43d405350fd90aa23964c588e4a1f7059c87cd049108d43de05284bd21eb214446b88eca1e723cc4bc885691bf237c4708992916b260445a50f181da0d9a463c997118d3a8e0ca8ea2a1df18d439550ed84120d9a438c87106cd43ae39087bca1d31184375490d8eb21ccc81d876b21c6243282dc29306fe416c44e50ab8e9e0dd20f1c1e306fe42ac44148b98352378241bc83711710d9e1a58366a1cf1d8c3bf87d6a1cb1d8c3bf90530fad20d641a8144a1c7265c4bd48a192d62282870c8dd12ff26044bf49858e961ef241ac83513090dde1a9837686e70d4c1da8372a1bf0ec43ac834b0e6a09643b58365041322cc4be4205840a0e4c10450dd8322375a86dc22121b3212486bc98b110d3a8675081951da943563a787bca1a720dc46f50d1922625264b5894890e321c40a1496d90de050a41cc83912da1c32867d0bf10dd21c643888b3932222ca866c78b0fb522ee41c88bb06fd250e4cb8942a197050c1bf905b10dd418e831903a92d325ac4b450c98ea60dd223bc8d908ed431e3b184610fb61f743918301073921ce0ca81871d6920d641a8872a18b0d543b1878b0e550dc61a9837086eb0d4c1ba4fb99f761e647dc50c38ef60f461a683d0a183250c4cb889ca17f265c4864bbf8efe1f62434c0f311d21f0e4af886886df0d4c1b747bf8f861c443df4bbd8ece04942a8858e894f1d343e0415f8e221c842ba415782be0e1c0ab44a3894e0e0c2514baf975e2ef43f48bbea17b07b485dc0dd02f542e602780aca16f205c22b87daa16b05740ad81b9837242ce02680ac892f0efc115815c890b125c242839ca163254c473c97911cd42be1c8849e8b0f1d7c2c350ad809e131a855c981117d137e25984de8af7013c05745738ae61c542bd50a98e221c842b850a7807a0af405390a5865e428e424898b114d428617e86ea9063029c425883111ce12fa84fc5c7213b213484dc95f124142662548629097d425e2548629008a12fa84ac27d04f61baa849c68d0a394246126872aa11f0b6435d508d829e0422845c045095212fc133908991d622664968898a10f169c39543d987b207ac0bc50858d0e1aea841c2ef017542062988542a0ff16ac28e5043807a410c053507d8f461aba053c09d014d41ee00f9072a0f3011414784e700ba021a83bc7430ee141d600f82d9015d02ee04f80baa0e70b44057507185f60312837c025003e41b614f8094a0d716dc3575069878a0a8a833c3bf094941962c190638e1a243c830c99112dd23be4c488eea0bf1bd4355505d86fe22c482dc997117541662739000a0af04ec110505580c602ea829c52f0a8540e6231877f20714146423904f9312214a826c14d0739412e2ee8610a093262443b504790f2262c42a504592ae24b4427504384ca4106425889592f2225281fc531018940f628a8540926724d4499503b8a92160a81cc7630bd2203c3ed40ff81f603fc01750378a721bba81ac45d0f160f92819c53d01911b8e3b186e320630a0432b502f8c2618b2816c29d052e0e72815c3a107d211e2814c6130c91) (ReplayFast.packedGroup 6 0x18ec87752718c5a249c47d526f8a2a1aea936c949111d49ae061806f073949a62a8858ea44314a491047b38f66143a933c61f0d7549962d189051102059a0b5c59d02d5498e2cb85c4a09b0554826526191da497e42880a4a4bb11648d4525b91e2212405252598e9a1ef292bc63d0d75490e9219250a44f010c913525589ea494e03680928be31f442f85251819e06440b3524f8f1a0f92093c127025600ba926d04f0171492e3d98859017149260678166a48f1e6437c86b0932318844c852458d3a1722921d18b23f949060118092a47f1c94321523d85a2474a91dc64f09b541fe29c907ea473173c26b5237826e020a91ac2e5017548ce020826901ee187c2af84c8a4631e6437c86aca45f47bc25f522d87720dc2915c4e7097948a648d85c4a44f1aac85891fca44b21ac4ac522385a215ea910c0572105487e28d86e6a43b0bf41a2521b9232251290cc1ad2175485e17c839ca42b0a7c1a248db9192236a909c645242315f426b520f85f6031a906c5971209482e29b807305ca0322904c59d02d1481e2b6872a933f23344cf5205834e00ec055520380a21322900c6ad23ff14342e3503b835a40ea8fec567098147ee0a68294a3f3012c03684f5012947de824859d02ce005444851f58b3a033c0b551e78906479a8f2c033014946f634991ad8a6a193c3755181a05a0bec1a2517d80ae02e28b7c2c5227105260a4815107394476183853d018d095e12b882aa20f015c05d50f78a2a0ac282dc53700e6032281dc0dd021540ae1ce90298ca20a0a4cbc595117d2646124888e931f0bbc82a498b83be24f44c4c0090171260633d82ef0db90a6e32784de852b0a5414d839c92f314dc03980c292ef015c423904f017525d629e917c92e7092447d427384e609b419749718066416a4b7c09d21ed21f6050887c906300fc418496b895247924afc52f2201256e29c915a92af068c8d6494d8092447249fc53922dd24f6050910692731d744ab4873831a21ca49ac75d2051192e3ae864a8c931d7432444bd895212f2260c4a9098112fe25484be87ab0d341ea43cf869a0f3a2c1c75f0b051da63af903a8eb31d643b4476b8eb21daa2c2c75f0b091f363ad87cc8f971d6c3e544d78956135a0b6c0a102d905ae050816a82d302840b444cf8956133a26ac4ab09a9134e25584d282cf02840b340bd813e02f21b2c34b06c90da61a58368816f027c05b40bf813e02fa05cc09f0171134625584d0925b10f481540a5813a0292054c09d015102ae04e80aa91fb14f48c048e18a7646f2430c8e110c1233647088cc90eb238443a48d7930223f2446c981111920ce46b883291ab235c46a489b91ae226a440c8d7110121ae46b886a90bb235c42e48bf931622fa00cc98b0031224e4c588928b4b24d42d24915926a2452485c935121509264b58248924f25ac49f4919932225ba342c9910d09217e4c8885e905b264441649099322263a483c991127923264c888c881b3265c06c48a3932e228a469c92d11a5230e4af88c2823f25e408f482f92f220ba479c97911e522464c488909057262441549039312256a480c989124d1c364bb870c91ff25d438648fd92e21c3247dc9730e191a164a686848c3324e430c45a5923216922a7c9090a9d230e483854e8a1f240428748c191fe143a45fc8fd0a1d22f6481850e912323ec287437f91860dfa447c8c106fd223645f837e90db22f41bf4249911e0922430c8910491217e4468248823f21b408f40d990be0362416c86101b100664168018906720cc00c482f905e0062415c82b00314156291809f20a947ce02584c6a21b1d848865113889a444a5dfc763177d42de3b190b689c712cc27144db8966136a3ebc7630fad1f7e3b187de8fb31d8c3ec455d896a15723eec7630fb903861ac80e08ee31d843b850318eca40c232bc7650cad138625984e089bb12cc26e461d896e1872261c4b10985132625884c8898f12c4263458d8ece16322c7c7670b1d164e3b38592862714f418951438a62450a856c4b1215947c6039853720e124ae4af892aa3df239441e51ed85360a540f581e707390bfe17f839c92c324b44b051eb8c6e18fc39551e98f8e1b7289ac53d2269479e24a91daa3cb00fc16586291061478e3c282b4a3b701a48ed51e189060c141a251df8c8a19c28eec2d10161476e035839ca3b319ec36e505ba1f602141d7905aa183430414951d7a1621aaa8eac0470159211646b884481370a7c04cc0990036026a8e9c69305fa0ac28e8c7a30b8d473e02e90faa0c30dfc386906111790c4e03883130189473624e83b5077e04228e5c1f70739472689486aea38f0a841ce4937926e23161bf88e1118945b6412916d104d21e64c58878a2e31a548b850d7844a247686b891ca38b19dc33a861b0cad131625884c4a37b16ac0fd91bc9de73bcc6f38ddb0316383a779cef3030e06847864ef39e8a065477951c3907a21264c58848a38311d458e51bf88ea1e645904fd388ea3f827e7cfcf0f323f4a81ac35520692486490895f11d146f60bd91bb8046030a8dcc7890fb546de3d186aca26f00cc89b51b5a1460cc2819c30d07390f961aa845b07c9375e6eb819f0312068c6f04ef7862240ca6ebcef70356065c6eb4ef79bda064c77b51b38f3a40328d8c7a3164146be5918b1b0fda2c7a8d6c5050f3a)) (q (ReplayFast.packedGroup 6 0x50660e585f2a82f26240b35415834e4f54a09d09d0b89228e15a82b108b20c2c1ce42f585260bd4451889ca823018c2695329830a4ca2a07c187058a02a2a06c51b02ee0adaa05c3e107c61f62095c12b0242024aa04c03f2735501e023933aa80b14c42a054038f8e176aa00c2db01614ffe00e80aca7fb21444b15125a24a02aa9fdc2fb27f3123c1a153f780c613428fad1f501ee0fb42e453f58f461722928c59d24a14fce16c93f18d1a0ad29f7c9210b914fb627c8540a7d7235449253e9910224929f3c4bd27cb24842e253e3829e0124241848f092a4aec8ed80db25054f860f480c2a7bf00cc02b9107017243ec042844b022e0c6c1378970a7bb0dac08453db909e216c053800101714f660bf93d780520ad29eac03b034e02929e9c05d09a14f460ca93cf807e0292995c4a9007e159c0d380a5108e212c426889111ce426c922d2450981218e09d8185019e03cc431904f20924caa9e6c28521f54f2e06e93c987b605fa9e3c597272d4f163ee87d707061c443b850b78efe178c85b4783805e449c13d839c8f031e043c1851c889b11343e54315862a4f0e0f880c6a78313ec036829aa77f1cd43b553bd80e614dc06253bb8fd24ee6221847aa76f1a1c35e53b58efe1f6a8b2c59722c94306425884911ce426486084bea76700f49d8c2cb014d4ebe00080a4a06f1f4481b53ad88c61f7a9d5c05501854ea690d8648a74f19e43c886bca74b22444a786aca183017441e88f1010a021c26983af21814cfe99f90ba913f0a4c44f862ca747146c35d489f920e227a9d0c75921c211e2973c03525cd481e2b79206a73f16ac0d990baa73b00cc9cdc1a1014917c629c85f0a733493441d53978a1e4e5684d85c2a17b06b485e53938ec219ba344c6c10d761e043445391905e212a9c7c49b068d4e360e680b89137226c4ac538b921e160a416c82d10d94e2602e929580664a529c3c9510d554e1601986ab208a029a9c1c59d117d49960679264a70300ec053537fa5921caa108c21106614df682788a4a6f7149c0eb80bca6f3194c1ce5377a09e4d529bac5ab04154dce4a9895921c622544578265066a002c10c8082a6e31a1c376536f91c645d287ec0390a46139c8be90fd097d4db63a98370a5631a4c958536b897e23ac4768899108a09949b4c00b010d48be2738039245d46a63c291a8a6cf0afc33d88bd26494d968448264a6c70a141a041ff83fe030a9b0c025056148be83c8629245d4d7e0048082a6bb186c395532d8b524cb29adc5a90b4e18e245ec5f911794d66022862909814d560319354a6af14a405c53558a4602e28bac039097a02142af9174a5a3140496853538bb215f426e535185de02f29a7c04720e5420e2949082a69b159c93f892124c54d2e3cc86050b954d261d38758a68f23a447687c3108a4d169a280f2a683010c02e84e726814d1600480848f17033c988445d8f1611743ec4933926623fa9a1c05700864d0697391ef24fd4cfe22d817ea4ff010c93f533d92121e9a99dc2df015d4ce615f905ea66f15442ba533583ae180498153338b5e16b431cc6390c821caa998d09b0a1d4cbe93192f510ba2492996c6970a394cae02b92f8a65300d402b92e7107a20ec43c904f25f144f689e8092a64f07348be53258c52417a991c8510155417e33d905ea643019c83851c78532471a98fc84922354c76292889085ff030c17f80c4a6374b0c055486b90d62492819c30920650bfe22f82fe8ab315642c852638c02498a98cc00901e54c5e06e817ea62b20f442491e4919b233438653138706081a988c1cf0b46059a94ac199252a4b9a987c06f00e20e728e5c1f92395242e48588fea61b4af428e50c184e2430449c530b8b3a07340b3918304414c262ce81cd2496059a983c15323b51a3e347907ea60b072c05c5303a5ea4c0611092ff9112216297ec07707394bd629392f4a5f7055c54a52f9839a142628480b8a5ef033c07952f583ae02e2952c68d25494bce0318523039a061c978c0b920a20292977c67b0d9a1aaa976c68720fd4bae02b8084a5d34b0c05252e782760212972c69320fd4b8e15882b504ee116418b429b8a6a0a6a970c5ff0b854b7e3278670a5bb0b6405952db85be02c296cd0f523f94b5e3e1884ca5ab219c43d52d3857a029a30ec24d0c39095e12b80f6a1e71d2487952d18c7a47ca967d2c120a94b3617b82b0a597149c0ef80bca59304243aa810a828f22ec4378146a23f14f488f52c7876e0dc2962c0a7258743d425f52c190aa4afe42480a6a57b1a2c344c6890e554aee084810b0eaa0dc295cc75306ed4ade067818d12794ad626982e50c8a1baa959c85112094ac618882b6a55f187c25f52ad917e24a2955c4b10a394aa62d783e302fd4a9e2939106a54b0b4c35d52a3a442214c041528f8a4e4a3a879c3bb0ee1044e26990f320a90436089801d02194a8615e828f2272470c87d529f8d1a0b4c158529d8d66147294dc5ad0e554a664a289070c594a5e0f49218a52b470c0525293857a41e48e19138a523069c2b3896ea51f077c05c528d8d1a4a2e1699256a513159c0795287a0a24152942c849015549560259254a5070a5404852818f621caa93fc567097917ae2ab85eb0b1d49f616f857aa4f71f7c41252798f221ae293bc829104e49d63bf87dea4e711743c587dea1df) (q (ReplayFast.packedGroup 6 0xb3c1eb82f9055d56062d5957f836205eaabec68d07ae0acaabdc2e1015d55e630095778b2e5052abac92510a24f528b1c04922c5484632292110be5429e17790a6aae707245555571a1ea4812ab7c6570ce155b61e387708a03012c280906caad714ac26e4125808e01b429584f9024955a616c94c6aacf05ec28980c2aacb470c044535780ae4d5a07ec0fd005d558e34686baaac3015c97a555f8b2e171aaaec59f0f5320e44c687a8a2d712d48b5522d8e9e48b23c5c1850f15556e0d98864a5ef061497b55598a5613c42a15557aa3620eaaaac083001609929b1c2e526c5428634990a08dd312ac2cb851f11211a4637586e908c61a44aa9c5e90fb5554630f84c2a17b16ac85e554f85b215eaaa6c4fd0c7a131aaa5c5970b91552634682b0aa8f149c9a9524f8a56424a0bbc177249d4d969b284bea7ef139c9fb54cd83ae149c30085972999551629380b8aa87013405955418a5a15122a8c5510b194c762cb931caa6313fc82954e1857a02aa981c1d72605267e29694e0927b0bbc49e46ef88921df41e8899f0f951ba637785150dd10826a9882092691452e0568531229554fe06e8178aa7b069c0d28d9caa771f74866845708691b9637086e50a393bce39f83669baf375c779553984ea1b3449a545587665152861c8c721853a7e74f81951b9554de1d48735100a4e82a9ac72f0eb154ce39d836691bf0eb439783eb0ef611ec46f87a6aa631cd41b2552f876a54b63a783709037206c1e09076aa57231c1e95529846e0d1a926c4610fb91f363f487750f99479692691e4a97b062ca5e552791660d9236ec5290db94ec601f93b121ea4d62820d04104cd549623093b4a95f1674a5790f90151548e0eb8f18a62b00cc02b9315010d54861db90c8aa3f187c9745517aa2e059aa8ec4550941546e29192b4aa33234442655178a0a02e2a8ac2e506890dce3aa810706e5544ea898ef5032a3d6aa89c18703423c5a439c8731d4a066477a55118f6a1af2a87d0e301055436a868e5d039e3a4aa86c1df039a3d72a85c1911bbd230647388c0a8cb12cc25a94649387270c0175509901a41daa83c3c1102a443a89ec45f01260254095913d02a609dc1ce55058662428c05555038006059aa80c04902b15336a6685d8a9ff2174497493d83be24f48238b7ca9fb108425154fb817a4df4198480b88de1e7440554f9834202a2a7bc32f07520cc2a7ac03d25a553ce040821ea9e30a3c15e8334a9df0f6c0bc40d381a6045c0b353cb836a4f2aa39c05928e553b602c8082a9d706cc85954e9a4420bbca7354598a4e5162a73d37d065d539616a80b0a9c70b540595057833a415aa61c46f2985538630685408de31a4c37846dd8dba02eaa6fc06d012953760998224a9b7146401750f785a243daa6cc05f03a202e29ccd3990109535e06e92190b5a5356964857102151b7642d89610db9534e2909490a9a314ac27c94cf80da137aa66c92f10ba02e2a65c1330bfa08faa64c59d039a05a2a63c047015d53160c08029055d530e3ce8402a983215442493d4a97f07ac11c54bd839a088c443888510f2413c05e80b70a0a52ee0048166a9730edc1b754b7834645faa5ac073053552ce0da8864a963036c0a5810ea95f06540b354ada13a02a2a55c53b018552a63d1867b2249529e1a684471189192e13886130c9552960ea917ca9470f6c15951778b5e0f7c8bb54a189ee14fc2f1923aa56b018c82788ef256a02ea87bc2fb015e006c00f90f70189527e17080b0a93b16740c58166a937068c300859723a15266023949785aa02baa4ac19f0155524e01f84bca3e714048f9521b8c2619fc90d8934a6a7165c480904f0c024bd40eb805526a5524602e84d2a91f0b14053548d897a24842e1548b818608fc0378071090d522647585f90d51521e096858ea23313c42624125812613740929118a90b068492fc5c724be2492a41c0df0ab95206305853ea8ff1afca3ec74d0ae951ee0d09479a82602a297ec11d0ed101d603a92fca8ef262c42344c9809e1322a3ac05d09ce0212a39c05b117551c629084d0a8df00a400f810e8ad715242b54b5382760d845a9546d84b63cbaa35c187279d51a6039853709b948ee29a923aa8cf0efc2505465824a1642a31c39307060572a30c25b04ba101a8bbd17702fd517e29193f6a8bb2a5455680ed1565516e067893ca8b3077c8be5457858e02aaa2ac7330eb1514e3a687b8a8a317a423187dca89f015c9cc8086a89b3ed4704544b9fde3ff42738daea89340d43765447823a2432a22c03f014d444602b91110175510e185830f0739262e824904f0a4e262aa20c3611c6d426684c90f50155422625f908904d14a16965942710aa000c94252e9807e4ba2a1fc8e7097d50f6094802e9c031d943b186f09be737cc7004f77859a0b2c7bb4fb59f123ed41638f7e9f130b0415e8f889bfb0aec6fe543b80ae02daa1cc45f08b644fa5bec0630a4602fa5bdcb8b16f60fb45be4df5858a0afc1618df4a6931cd49a4543792fe259aa1ac03f21fe12f2a19c7650ec61b9aa18c057010d50be28d80b3003e0ad26f9c2c91be550b603a84de906312a4418542b8a2e0e3c03c9126a8530cc49be9054a84f4b2ca12d0471279508e8ed8096a843211c053541f8a5e14fa926c057249a211aa0ec1fb2285506e16286f50d59) (ReplayFast.packedGroup 6 0x330c13e8c4f0856187cade8cc304fa2dd4652918d0856187c13e834d186a06d41ed8aae96eb10ac30f95bd198609f45ba95cb190110ae2158c4f0856574c426909b194a572c8c68c69186a06d443295a719552dd60d08ca4885731b41a6834b057a53d44278899224657346668bd303422dd420c842b17392dd61a6834b16ea104c5bb4bd3ab662f4a666d5b317dd31b6ade8c6d2b7a332c6288c3b281206840da8865109a333484d95a78b2e1804ad385c6a53716bc94d4c4f989e43e465255d5ab7a330aac2c0a70582324a648d58518d1079e30f8cbf03ce3242ae9cca5281231a292ec2b524ba0ac2ae8c1b103d256663469598ab9f00a40bc4c3b987646346654c5198a243e466555cd8d1a1afaae5c1a118d1546616095852a32029aae4d09b22c956f600c95bd1845571e8298669210907ce29d81f3018d571606e8180a4d70e7488b806f01b614440175117a22e49aaae1c767025a0e72ae0c43102e210e2adfc7b527694e4e3b2939299af067c0d08cd6ab7b1a3417d95bb856256e6012903eab6f20ac41d51e98a4a47a2adac7c7174556ce29895b18a06150aad7c7c715e956b63e38b48a64314c499055ab82420562ad4c61f2b4f1e443605365808a4d92a6bc1ad29ad52a616694a8a94314aca5052f9830a4be2984c18b2611490e0219242a617062c98551f7814247daa9dd0e72a7554de1959536a95f0654a5748df8ff6237a4c0c6f5130144ae04e912aa0db140c836558d806a5632891c03722454fde29193f684130e9c10454c983165322a9ac7f72a695256019949490c700d44314f77858a3dda7c4c2c51f1150ae1c6942aa52312a494840d986a2036230cc4af0c3121861a7886084930d3c124485f869e217a2a7c4ad0a9d230e25688c2a3fb010c8fe55a58a0641baabec2d72af952c602494b08f9b110c3e654118a4650429f6c52b27d954be2969480a77f0e9c9df43158a7a0c528ebd1d7097d0dce20e8372883f107ca974695809e131230ec6950c39568628a86bc84fb00fc13e559f969a2c8c3fd8b4eab370bdc17c904cab2b123c1a354cf8a52441a969c4e50a8d4a0e27b8bd683cf00fc16381e7014d493e14f85030132150c1a083470a8e54a48f3c51508a6519c40e86bc99b304841054c538a5a3136306854497b3187c35f4019803233d25ebc52b0a852f1e23a83309787114c18b470b876a129234fc7150ee11a1637a86da84fb4b4c15e81e7909e2264aca4019803209f447487c30e16310200cc27d11c6412403a8c530d0a012413e88ed10a24f3c0d581832812238c8248075209e006468585290972079c17780bd039631340a794d683cf1a1413e88ed10a24f3c0d58183281212a401f809f06a20d3c471882b00aa12e463c80dd00920d240a7903b2592535c2b881eb03ce1c742a9928302fe0f6c65f468584fa23b442893cf03565024254803f013e0d441a788e31056015c031904900ea2f345f08bd317b62f5c5e192d317b117662cb85d889a714ac27c854284fb134c00c8d0b007e12a487c95a104fa1a7ca4984e506922f1c6298c7922c6479c02a868519851a7e2af959a84fb134c254809f03424e44031959f21f2314c04f84a903424e440318ceb2b42037434f85970b2a027c25481a127220154a048847209e213c46984d30092006468584b30a56533c26e802f0eca09f44a6906f249e06041a493cb07c20e742c58ccd2b0a3362927c5290692072c09680bd073a0bbc0fe8ccc99fb12cc927469f813e12a40d0939100c6502442390f909a600646858529112219e46298ceb096614ac27c869f0a3a16ac67e4685813e0d441a78684ab471b542ed55a1a31a3102accc3db27ae05e25e1c4b31786565e06e83d9091e06b49e583db059e146ca9f82b5085e0acc0f38025003e0dac3c14c4d989a565c637470b8ace5662384c5ff28051a7ea049353108d1a1641788572105134e5f390f9231a00646858529007e12a404f8351069e015c41793911882314c42b8183035602e466881cb2b2d0dee2af903a80eb06540b5401980ea00649e08cea80331b0c01f84a9013e0d441a780630a4620ac9c88847014e006414dc4e520a501d6361803f0952027c1a8834f00ea018c291882b2722211c053801909ce2f9a00cc34f09520d4400c88f11056238c419870906f61c2c25e84bf09a616e43248905128a1a7c3424075ab4243e48c684a9013e0d246208bc719d6314c5f3829b01ba015c00d80772722060c0d581a119a231e41ec8074ab4313dc675559f89f233aaac2c2c12b0952fe0248092a6df0bf41a151fb90764dba14dc29b19d543e60ca93d121f205aa8f3c04922c6053c0d691fb23ce52faacdd59b18a5567617e94a2ab3731e481dc049029e40ea0b5c351069a05aa9c8c351069e00fc9c893cea1d343a437355298a06026c14f95290a8d56661a8834b0076069c07b407580ea05249ee559781ba53ba848c74b2121463601f835106964f542b3918ca5b300fc96c93d4ab2b0d3c1a5803d04cd46360d3918d1095564e254896eab23159c9ac558f809e02caac6c3510696562e09d80f0ab13060c85c5123869e0d2c8915585869a0d2c0cf9584ab0f2064886558588da1002a67c52b299d4c9615f9324a69b06749a643d983620f628fdd585012647ec04a558580d601a48268295013156060f69580ab07)))) (q (q (ReplayFast.packedGroup 6 0x430629190c0aca344e48e192eaac9f25c489c564d8f36064c89252c58c3e4b12b25c7610ec6209a0f6c1ed03620f6c8b949718a52015c423884b209e438c05c80bb12e2021211fc23f2c93140cb20423f847e59142729640ac8f0b2c6c2564592d63612b21d29b030159063078546ac7f140c2a354df89f6537aa54c1ab295158f6b1b874b0ced58ee2db8890ac730b3c1a156378cee19d430d864292e3045c22582f112e158d64b58e6cac6714d432790a0ac6318a4357551580ae20f442a90fb220e0a14a8a423f92be183c2a3849b047e0ae41a183470cd6209c41484610efe55043ef423f8c1e151c272849b007e029cb1888471096015c82790e321f602141428133068a08fc17281cb016d58c6307854709ee3a34307854709ca02742548e971d222f1471d963111c6425c73656318cf61ba49b48e930b3a42f4725562f8a221512922c03f034e159c9139245240958b60d091aaab0b061c0e79584a48b1434426909b1096239c92251ab8f3246aa36bc75b0eba1b5a8d0c465044944f60339159227a450a454c8a91fa945c615b917123415596147956529e958ae32587cd0db158a60c38220ac4f0684b12c6012abd588e15e82c51f39588615e8f9ca7eb159c2cb93f48477124c0d8823aabc7036caf14973869e25cab0fc1a70f324492b0ec4e7239d039e073808496eb147c5ba4bc78df22f1a2d0c6830b422242b0dc213066126564ca87caa14b4294a47416d801221e40b65619876a0e72b0bc629248716749215567aace45a2b0ac52516e9584e2929366ac2306c428d817ca7d358249f49250a25344a4358560f91c6425ab06d27f12425822ab3c01b003a07a40d79566ac17030c0118109076a08e2b04c59d0ace06442e25607a12e3612af6c2c301421674af6560586d60f22b01d1c7209a0262b00c2b924b957fe3d181970b8d57f64088bbeabf710e41538432abe3114c24f508b807204ec1b0819b2be2422aafcc4bf2bef42c435755f58cf64c72af9c6012936068c86b55f1802603c28c2c1cf230a1e2a9b4c67b0a4222429b2c039212e18a415f828f11da4d944229368a0cb15942b09064a68f00e409d927f0ace06749a355ef858657b63d188d49157222445555eb963a2d249f5c4570fb923fe9f584068b4b169447f55e9839e168c2ed55e78ace3d6aaf2cf5b0f463d0aaf1c0dd040d242e1e584028ad71524485856aabc319ec356520185861e8c0d1920081cf039c415531783664c5a94cc61325321922aefc919128a24e28bac18322e957763e088228de314f43b1876506221bc22c0c67b0dea16028a0c02901964502932c0a124c9576e22a8421093957663148f7aa3af11b47c24581808a18a415f91d6826b000ca4e411f8092052c06d810a80cb033403281350b02047aaebc1b502fd5756090839ca3470b0c8d155d38296036c09855d1839e5712ae6c8e52b97425c6fc53798cf6475a4a6c4fb129a4de426f520b8662072c90555c5831245fa640c53719014a260c580390276033c94451b7858646da8ddc53b03f646ec0c055bd89761722924c185249145068a0816caaab1674ade53a5844a24742e548d58cf61bd49d2487f91aa256243dc13b0f1621fc43d889921c65552adec18b0b89569e05085a326cd40a61259028a6cf12a49b3558588ea180c11155718dd2546648d949aa453165c300819d0ace48a2a17c0450c524c9444d826490ef04ec3c58185019e21da9f2c5f90d5d229e4538334a7570b548b0c3db036e50bc8b080b2914f2544453518d833a46325d8c7c7176149ae06e81b3021546362b3926296eb02845ba518b8b56571287cc3db08693d2631482bf0d553d1622a849c9e1f068c300949b123a45fa757c60508e2088a66bc303018e11541a14ccd839257140e24ccb807e06546558cbfa13a02aa0ffc06f03fd32ae2ce81950b8d324603882fe99031d943b3807309c531be637819303563c8a637cf0f032a3f8a636cc6d0356069c7574c6d9e8a069475a4c519e9206ac7b44c4f8ace4f9493f4c3ba4fe462c9284bdb891e126c7f04bd3892a0a741a34bcd99ee159c6214bc5aae249fa5cec1a124c52dde29093d296eb168c448442b8b46073c0b441e786b20d540bf40198032079c61143498cf249e213ec68d0d71079e298827d05720d441a7803f09520274053884f108e2264415805503ce0d2406181e916ea313c87c91232b662f321a4c1e7007e09f415c80a7109e234c2158b7704fa0ae401f80a7109e22648918bd3069256cc5ed4b7583ce09f415c803f014e213c44c8ca5224633320f3c53103ce10ac61d8b9c83cf09f42158bc516ea09f415c803f014e213c469834d06961a341698cbf080a1e440f386b898770b4c13e4bc585a6332a215c2d704fb006413e8c22869300fca8c427d869210ac29895bd173a558c30f827d189e187c13e8351069e00fc254809d03d2030c02a882f109656125cec4a9013a32fc6658c51035607a49d5939086932e74ade853108560d2430f827d17892e76ade853108560d245ce8bc5989e57442154b9d869a0d2c15e95cd15ca104c573434986922f146288c3b036207a406e80c307b2006c012807124d605242458238885700fc21595d52ac6187c13e8b9d014a213c4698b76973b31e430f827d033e324a5bbcc9119252dd60d58cd718dd10ae215861f2b7a) (ReplayFast.packedGroup 6 0x2f6e17e914c97771024206810896f74f2c28d94a28fbb25ac0a68f2a8dbb2394957423f8f3611c420341f38f8a46bc3f787f5167d05360a686dd22b2053436e93bd03e6139411f964102a90f9638787190ec65772183c1b1047107ce0a681f312be0c1a0f9c14d0dba07cc29880c703e20f9424d96410c1e0d14335927687cb1b743ee814d0a62031c81f802300362eec1a2829d068608fc34c82cf1fc21efc1f282ab0a861514334822d04524aec637836f192618a45bd43e58a62031c0f881e9207e01c40128c4d056e445c38c83e4977708fc01f8bdb044e2eec649909918dd32b6387871b0ec23186321866c989b0d541ab82b68fbb0b3415c823f0dba1f725d3c49b06851f765ed83428dbb0bec0a6423f8fc2053436e823f09ca318418385470c1a47c42dc93971b62139c7ff45b99b5a139c7fd423f829a1f8418386dd23e208fc2dc43078a620c1a2dcc5b9178a1e640a687dd202a17fc6658f9f212e23a484d916503563ba47ef8d1127be3c723eec531189916e601f93790b7218a42908f92847f14c43f082b9059608fc66b8bd3174e1f746928297195a32bc65c8cb7222d32be37995ac995b32b465791169a4b0ae417d83408b731e6401f809d095219ec37995e1224a253c4a9889111ce16e425e4c958c5257e236ec14d0dba31848f88c639b56139c7fc46dd8fc2053429886dd060f0c1c88e90530a8a08bc348866306891b7636e803f1f3218a49bc900e98c3140c8a1809b045a151a5ddc48f092a08ac95d4ba785f607ca36ec2cd05960ae40a693fb1f0d08fe15c9135004a474a0a6cba709ca414c0a64155a0b236ca0a6c23f174e1b740a684e50a8e18345dd8c61097236cca94809b2cb60a7c0aa82330ae6318c64a8eeb1a3b481487a91fc992b139430f862909761a8433b8ec920ee069c5c14c63807e318c9228ef129523252631c62909763b240d38b8098c302742548e99202e407489c85290b2e19ec9594bbb829a08fc80848a9859e597a0a6cba709ca414c0a645078c9e48eca1686e721d2163c39087da829b141c5d384e50a8e18342fe966b0dba00fc4548bbb0f32332c68e95290136596c14f814d02aa08dc1168233068a0be417b82a702fa318433d8d2498c33184631839c9a4b1e6437994a92c3e3a848924d1d9b6200fc37994a9272e367a5ddc8a90a0e2e9c27285470c1a59ac36e823f007e347404d8237177534766dc867b1ad52eee5d384e5177619ec6938d251b72026cacd921497772e9c27285470c1a59ac36e823f007e12e46b5809b2cb648540a681550ae60b9417c82f7218e34745dd8d271a4a413268ecd1d1a3641326b5c6990f7e36e46da8d9d0de61f1c3cd96592c9a44945e08d5f1aca060ca2890ba9153141c4544bbb8de61f1c8f48bbb12ba12ec9c348a9891e2e9c27285470c1a17f4b3586dd047e0b3c5e9952906860be43ee88a92abe1e646658d6b07b64f2c0d88435215610ba6b5cd6b2ce6359aaafcdb91b6a1bccada48a99aa235349cb8d4a8a0f2e9c27285470c1a1b7411f84e70a0e557cb198ff91ff63f54454913903565724426555facba141a6c6c5271121141e5d384e50a8e18342fe86dd2272213c42685f92136141c6c6879b2bc2403c80a81ab2abd141e36e8ba709ca151c306967d2272211c827848f2cea141c88382e52c7159f674b8e931d224e5e2929396aceb00fc053884f0bf20b3cb3a567b8f325782b3acae915de59d437986291f3d59e616791d2acef23a43e180f88ce7190c33956758d5e1ffc3554d8f804a59d236ec2cd05960ae46c786dcaceb007c0494d8f9f0a123c9b74d8d9d023f7c7ec96731fb51b76a8a848f05960ae45d384e5047e54a42a383430c1a0b9436e8d871b1235046c68d8f2ce7149c9cb46dd8dba39b2287c50f2ce3426c2e4566f813a168c3d992b6acdb01b427053978f3219ec04e84a90bfe165c98e9397129e12ecacb46dd80ae3e7c7d08f9b0cf61bcc3e386dcacd31e647ec566792e20292b2fc2f70679565e33d86f30d514e6602b9398a7bf4f2c28b95969d3b20f442a93de974f00fc74e8ba705720b2ca949515091e0d0c1a382e5050a361402b90fb107a20ec472904f097e41543518f9309ee2ca2a8ac2cd05963e1290ec799168d35fe1a98355085d2e9e74e823f174d32561678fe0992706940d58eec98df3ea45e28ec8974f598c18c9667174e31bc247896b1f3e14a46c2913910925452637c699007e1efcb2f9379243a18a46bf8c951926593a5d3d667007e0a7c28195290a8e02641168233029a053c0aa8237242a0b94b3488eb11da17e44b0885101562e9cb3582cf18de0a9c0be566b8a26150a5d3c6f30cf614a48ec8ba70fd21ab2b34c03f097e12f430f8bcd272619c41409216accf25acb3286c30632361489c90c12c663e4ab32c50320a5598e4b58fa0acc30b3c19e52df89ee4b7a90ec6f32439597e7ef879b1b6244e459690c109ee3ffa90ec79b168d430601f90c0a2631bcc33d96589d3b44c411f803f1d3a3a64736862926f23a5a74ece9d053e140c04d8547046e487274ec23f1d3a3a04b2ec48f059e4dba74ec52f1d3a352401f9633214219147368629212e57e447188ed0a0e23bc4289491015606ac747565b829e026ab2cc79b034a4492af0c6f32bc1595e0d281ab1c79595631493798de64de2b29c1a50155)) (q (ReplayFast.packedGroup 6 0xd041a380990a86479c2a3420f86da0a5c0b18d251d020ae401f868d254a1af430f84bf11c623b482788451872060c9758c350266083c1728d6f2a92107c014801f02110db614b8e4c85eb149c9cc42978922058c17a8285052e25c4595803f06d90a5e2228daf02c60bd41428d9d052e4c5217ac16305ea25c45948b2b9a4a060c0c381a11aca2fd45f880dd1d1d2ca60b18d25007e0ae419fc68d254a1af430f84bf11c623b48278845186a0b94649833e92e330b469242f5888a36bc18c844502c6367401f84a9013a015c14b939125d2029498a861f1092096c6cf8cb32cce148c7d792df1f2d0a5e10682b9088a0c640c1818703423c8468f8d231eae36dc01f93cb052e211c425904f2092438c473943125d612fc0a0825b196632c47d28f0112e2068417a4297807e502405281871e41058e15c8163052e2ca46398c71053e140c1a0834708a632e2594c2b92a512c9e06e81ad02110a5e0b18445007e2c9c14282971ae2395c1b68f46852f0ae425c8e4d052e2f4c34692a50d7a18ec334936d2c821ef438c872321521e1415982b505f20524a374b2782c62c5e15c8e4d25060d04172803f254a31ac30f84bf11c6413c7408b170a46441c6cd4b179b32533c7eb416382c6124602482b9053e140cad2906d29be0d1c244849086db3ca4a184255897e187c952416382c63a740b18d2502c6304c12a8285057200fc34692a51b6a1af430f865d0cce19a43da84bf11da2114a899431091e267cae38b2b16522c9c8728b17165e20143658dc084ab0ae4aca81630d1a4a9435e86350c761ebca8993cb07b62decacc85ad0b560ad417c820b06ae0e6c3954163982611140b18183037609520b1cc13088a058c6658285262a36ba0b1cc1305721114643816301ba4f2c5bd83db2552144c28d85ad06760ad421a842f0a8a35fc126836d0e561ee43078c8a82c711140b18f67032a3be20b1c2b9088a123c9b78f1b007e02740ca8db71f4a40842948162990f0ae422295951ece321c64581951df24f2c7abcb7b07b6037428d85ad0b5e16ac17c953f056a082c00f8d79849a04849bf4ccb85721114aca82559af24c54a3692e882c7015c2548255097e238c476904f108a02e4a188163049e20ca12ac25b04aa332a798c5230a523d5c96f8f709827111474a8c131d3b060c6924e8f9d1e4f2a609cc13088a3a54692d51f2549304e2228e951a4a304c6dad3cb254a144c33485429827037415c9595182e304c6da8e8fa5523a749524d259a4a111474a82b9007e397c6a5848f25060d1c74782852c3a3ca641e86dd25493c0e0e6949c9dff13ec26e4ec785f255f2762c5ab279539362228fdc985b0ae40c18187034239346168c2b279603749548ec1a7463a762d690ee9c831eac3954db991c623b4827884528624d8c883471d8e3a15c26dace5f032a4f2c7204d9f996632c474e8d8a9b3b111474a4d6f80ae50ec04382e5050a0cfa6b5c1951ac5349e2228f9c9a4b06547254cd78a52168c0ef94029997015ca27808702c656da65cc049012a4c1c04c4c97878e0562596c4570dd9116e01f92be888b11142818b2d088a0a7c34c84b908b50c061808c96965b2cb4a8a4ca5836a42ea596c445165a1a6425c8503053e116e2a38099194a116a248c06b053e32bc16791d32b060d1c8e291db092232de38b8770995f1d943b0867488b720c422d8b28995314ec0fd80c2867b0be423e833c994b561cb1e4b2d888a12e415c86990a060a7c1a384890922329459486a51659329683b963c992f0c141ce4c93881e0aca635c2fd068131a60d081991abd30e60cf81a11b3930de1678b7a888b30e4222803f186e02ac42588e72c0d30de222814d12d630da61cc4452c8d30de6b781a11b0d30d602b92eb041e02da4cbc60b1ec919c6242834488b71a845964445807e1114053884b21c650d42af88310c3e25ac0a6845b0a620bec81f80c70046006c02a807100de43ec042828502664e4c1a284551e564a54338810f1d851f762fe85468ce30d4cb0c445b807e1114053884711de20c430f896b06320274254845b0fba58d402b931527220a144cb86710c8a504418c8ca11f2625c4b198f9e97770bf489f4997807e13dc6508f9312e243023eec19f03421f741678f868fbb06644cb81a1033e3e1c01f80a7108e413c65796511926083c9ab445b829a0c6401f8c6918d6394cb278f31218258cc79444458fba0b3415c896b029a111429882fb207e031c011801b004a015403782af252a116c1aa834106860a74816815d192e2eec61c44458fba25ac18c803f088a39b402b9295186a30dc4cb80a52cce430476396331d81265e0d08ec4888b1f7416682b912d60c6401f963500ae265c2228f8b0a5e58cc34991d31f0600a400f852321824ad4052883b11c645d2222c3190fba265c02b82b912d600fc6499315014a211c42590c1209e412487192f525d6050417a844516f64f2c17e85ab1f59111678196331df50bd699381cd0a0a05a4a1d826f088a0bd2649c183030e06846498b7b05fa3e9a649c0571e0614bcb19869323a63bec014801f0a464ad48fd4997859a25ac33d8c93132e3e12649c67b00ae25ac01f809d09524e4405292e90d46324a4cbc529013a12a40c381a1194a32a477f8e9d132e4f2a657c1a11cdd324e427896112e214a436b4c6f8fa2) (q (ReplayFast.packedGroup 6 0x480a9bfc0472af548c616294f9109e21342fc909b24621434b16537da08a53e29bbc60b283d49c64bc94050bca51a230ac6150d3a1ddc9385375806602aa9b7c1cd26a94d8e054884f109a17e484d91ffa3fe1aba99bc747266d4d5e1e08745103e1dc2991c3a501da0da2983c75d0c26577a973d2e705820af47c052e79f620b1c7bc471d8e1e1c72091c7290e2e15c2090c1210246030a6edce0f1b9a06446ed52c58fc62c8295fc1f316854aee3cc912ca56b031422f80c28bcf179c2ef851ca567065405252af8a621512922c0572a8948563a3877095a32b7456b832315a147ee22b84510f1d2eee5dd8d0c8a6f01cc29b84dea3df21e40b351e786aa0d640f481ad02f1477e38b872906a60d642b88110a11b012484651bb8ace0d845835175837a527a8b0c19525d145561aa835305b645528acc63d09e6131a8aac48f085d45361478c9ea28704ec54b4bfd857e2ff21abc35706aa4ac288ec63d0d7143d63da86b8a1d70b5c872c35706aa4fc2865c46d137543262368a14a18f06dc8204b05960a2c3c1f68b20a1834df48d150bb86ae0d549f94d31a0a24f3a62fc35506b2317c8af8d30a15718a464f4d038082340a84cc2db03852eee1ab83551775422e7eb8cc4a0830e2c1c7835506b205e49ba81e69f174ddc4234bf79f162fda7ebc35706aa0b4c9f84faf89e63a3a7d1c13b18853e5e2d591ba9f17072c8af4f83819e4c227b8c10b077204427abc84728110f7e06e83df2bad35c60d18d70904b1eb43eac829104a1dbc3ea839c9e8f0b2c3574f31833a384a6c0c03d1b013cbe323870c9927324c4254f298f22172a786c2fb059e0f6c157423f83360d84164879b047d3b8634692aa9d430f6ca5182af0a2a455274ec3cb03013a3e31e84c29c9b139c9c44dc183f6462a6dcd3211b0936d606e95d69b3f16740c591aa8c33091c30c4d9da646256258bc79b162d36663cc95969b0f017484b91ef25cd21fe16794a28d630b6c8b0423f847e21fc35847b38f6649426bfc3db039135d61d882929ae31e8c2e54d6fa12e23a43e186290592422a6aac74f06ed0f4e46583d29137226c3554d53807a515a693c881125d34968fb891a9427284c12e8a169a4701040cd836101e1341e43f823e9a070d841334ccb807a00ec75f4cb3834a0d8482080aa83ff14ec0ff4cb185f64a7a649c8e7098132266098c87839205ea642c18d1e1931ceae081c098e30becb30430783d20c1a635c71521d531a6750819303563a9a61cd0c9086130d6af38eb2985b04841034c13830205ec2068415068d19ce3b087650e1e1c6c3394bf5859e0ac25f8c05725cd2c5e238840293134dd40bf496f884e043a33ac56720190cfe0e68989293909b6012958284a749fc474909b0f86159c61d80cf2c12072ca6580f2849f01b427c956a81b300fc13680d9053e140c941854320a6151c04c8515049e0ae4962825284ab0e5c1c2815884a71ae4ac38676849f0d0493795a10c6a561c818867481cb1e0c13f839c81b309b406c8c1304aa4a4407292a50c3e4ba40c18c692a7a06346ba82dd17ea3592072d291088a00fc254809d0632015c94a8253057225bc61681a50c3e12fc476884528624bac14280e51066093c7c395951e59094e01f84a9014e50d44258253287d0956136803f04aa09b406c82b9067e2fc46af92a50c3e4ba40c18c69032a35545fa8d52867f0ae4609826d01b200fc616861f097e4ba447188ed209e2114a188285067e00fc476884528620a1415c8b17250636e40d585231dc10cfeaca88730d1a567401f868d067e528c75d82e5299d30b6952826c982709b406c803f04aa4a9430f92e918264a447484c13acae060c15c8e3d1c6a06840ca8e2f1c5a2fd6aca848f07b6548421742538e7a029c42590e3108e0274129496f807e12a44b74bf19ab60b1c6ab4b2fa5063ff2595c2c71f3909b606c8445165e4a448064253aca2015ca1883af01ce094c136496fa5d225bc052884b21c6211c39e809d00ae4c5497580e704b62caa597c4451dcd2cae09f826c965303ac25e497180da13e48b1489f832a262a437c59b0b8d058e8f1925c81b3058c01f92c5254a036208ac3af00ae441c05c826f022920b63a187bc8d130b4c35e411f8092047c08883590739124616e86c10f6e1a221e6c03f035632fc1b6c79d22c90956053884b11ce0952144c2d3068d03660b180d91b3a0124222803f053e140ca6f965b1ffa3d7c053900d108e068447792e92822187c8ef426d84da185c44f40d982c636741b680e3088a00fc254809d2ca244e402b8847109650d482790e311ce50c425f83af0c3e03641e6813909224e4430f8285209e015c01f84a9013a3e74683900d0512094c2b0882b0c4a148c2948ffd25be4062312d327294a20b2248c1a120190f3664283af050a015c7978c891e620a2405d80b9022b045c22590ca81b300fc25f873d075e412402b80e3088a12a404e820d1f3a341c681900d0512094c3128561105604540a1886f1176036441c81dd032a0f34904436d888a36ba107c24b056d058e107816307ce0ae49278163041e0db40cf8d2486db083c0b1836d035634921b6c163058e39b46c3803f041e4a9430f84bf0572058c1638f2d007e314c7d185271b710a5e3ce85ca841f058c1638d2682c70db414b8163041a0ae4107829f0a06) (ReplayFast.packedGroup 6 0x3d32790c1a1034e3ac2713c03b1e410abe16592c484ff536c125827f055d37ee7d28e27057e37eaa6dc24b29b60ad2b37c70f06e954560ef93e8aa17149cb374c91873232422dfc5bf2a29535e2b38ea4a5af3744a858e1c9e43069c9ea92d701f13be64e589b3064226b24f8c9f1005d376e5598733157d1136368844c990b01ec0ae4c6995822b0c3f18abe97231fe43f38b9097272e4c7ee81a3032e3be25c9cfdd1ece062479045bf830616fca6b4b3b8b9e174459d4b8988aa081a5c3c7ed17252e165c28b870fc62e2245cc8b91bb631a40d38c849bb722e46ed429582ba0a5465c56cd8ec21d8c4104ff59fea3f3c7ee4ff58f3a1e6c7fa48b9ad9a22e46e281971ba522e60c788b8ad9b06946344989931205e264ac1a305921e8c64a45bf8b8216fc59856cb859a1e8c9b15515a9ae2adc2dd8ab2a9af2b0459b85bd1681532e2b38fd889b313642c841038762243207ec10301f950ee01c8527262a4a44052884b21c6211c82780332a2944560a794d689eb50ec27a46b58d6a1efa370c51b0bf6445437084610c161f62492d4cb12495b262c5967d12994cbe0ce932ead8f182c8ca56c58f3232aab61c79922c94f9e2b393e6a833027c827889101721654a0c56c190ba558217ac1d705e95afe82892f4a58300fc96092f48d8b1b14a4852c380724b0c89c411380c6148c089518fa73a06848c756bd83ae4d42398c7310eb15aee3c387d6ad4f18a4b5356b98ace5052b5bc03f03564c6aa91c4f11b4554362ca9368a67b13f482942538322094a95ed50d1dea548c7254e418e6a4d2499e897c8d831a34159426984d24af43d8863b0d8109a635d86bd0c7618d47204263806e020a002c269000a098a3c6c78d24b95ad60269072a3ff453c4a891fea29359c44aa46038c0a180c8054c95a12e3254474850d229132560228c94ad67207c30856b189665ac2b3fd67f0eb15ac6295851c933b1b2c4ce50318d8640c24cec7cb0dfe25a44ce56af8c165502aa1c1bf2a855ab61c8838305454c36258935b26195aae0dc8f62a4b700cc92d9410a5571a1c29c92aaaa330144258852d09fe47cc262875126b615b498653538a4e06849a9515980a245624c5c1871316211ca3552b7839e061c86d946aa08f165c9b495189a4f4adc82394588bb3494469385d8ad5314b429f532b813a165c293932aad4f0b2c64956a58ace55e2b51c5af0b5a47aab50c5550aa605faaa1c2e12a855a7e959819528ed5a764a38966acff50dc37f566d876e54b2b34c353076e0e7293ac46124e946ce8d996691fb946ce3cd91b2a2e30f8c8b852558a2614543c750ed8e6a43b49a450e188f243849a444f580da13d40259255012a2ef432e966cabb7012c27a806d012d3b560d081991da940a62978544867b0b3c19e4b7589562dd2185c30b2051074e11395da80cb074c0324877806a21daaccc2d72b31237e21e88de930314a44c055d38a5e59fa8aac1bd22a94cfe06e933ea6471d049914ccb807e332aacec0692ba554d6349959c8ab30ec4a9a41298252156212bc04104ad486e313921aa26f028489b5345806a4d12b4dc7870a395a6642a884929e94a662b29298ad2f177491d550f851e00cca7a90431096002ca875695a1b24f3a9d7c56d23d54d4e9a994cd108e4ebab49c1e912f15a4603187d10a72044e37686e705ca1914089568f85ca46f2b46d05127395a2e27b8546ad13149c04f904f1122003497a568786260c5488b56859952070ab41c60b1fb52536036894cad0319ec2928684a6d312ac9b451f7832a14a40e691f7108e4e6c0008003261159fe2589146acfb07f41f0918aaceb00dc147808683c712fc49085c6826f112c1d7826f026e078a36ec6dd0d75593e29e964ea43b1efc90e56738cf622f482f56678dce43a48dc5661a0f2139caab565f8bfa060c2e5565d8c1e507ab2cd0a924b1506e33d941aacaf139ca8d56518e4a1c4c2ba52bb85961bcc33d92baac9f447c3498311004a009c28e80c702ee44fab26c4f7283d4d462949350ac6b13fc2a0561989ca17f42a0559d859e5672b03c7992bcf1e8c7f042538086094a920c01d2481577e2b381a728264812aeec32b159d08e60a781bb0471575e16282cb1ef5427e0d3909f240957260d58d52ab8f00f405355b7884256d620682b4ab5b388415f8df8ab3f007401180949f6b3ddc7da4fa5857a0b147d252c58c5234725e0c45905692ece7088fef05963e325d7d59f17662ebc5e092c497671fac3f987e517652f0640287ef0ff62f02acdd0111fe6159c77555979f6e3efc2b38ecc992700fc64980aaa4c300fc93084c0a9cf539c05d54d78092535aab5c6f72b59557e0ce9334aa8b077c928904726a954862fe9414aa3f021ca8ac11525d54c7e98f8854a9f7030c063801b04fe0524b059116a9cb17f4a0254cf973a068499789250002532e428939a87bf16bc1ef549d835e47529fac1a927e951be16c93b681cf00d4073546d82764c0a8b9cccd22e5515e272952ea89f013496e543fa09e420aa1dc533280701b426f865d01294fee01f84a9013a16749fd455d8e5615b42ae540189fe267a9fdc891108e4aca9f9c1bd29c94fc60df90b2a77b0a9c06351b78cf61bd48db53978dea53ea9c4c1bd280131be29c8c6ea70f169c2d4851b0a721f449db86bb0dce1ec49ae52038c3e))))) (q (q (q (ReplayFast.packedGroup 6 0xb2c83596a6979f4774b5a8ed302c63f7427a8fcd1f0a18a47ec91fd11d2426c2b38183179e3f6cb578fe12696314c7a14bcf83065ad476981631fba13d47e68f850c5247f4474909b0ace5b0c9318fe11e86590424d81af09ca094c785416389ea3f345eb8e0d2d6a501c16f8ed32676366c05880350042060c5e781631fbe14bc82986872052139428e85fd21163f625e7cbd71c1a4cec00d82df0162501c6cd96b51da613d47e6852d18a6150c7a196851fb213949a18e8082c72f5c70682df0162060cb5a8ed309ea3f342548fdb270a3a0404f81631fb2159c98e859712362f3a0b1cbd71c1a501c6cd93851d02015c16f80b103064cec00f96b51da619e435e8163035e3f647a1860128d94e165eb8e0d2676006c16f80b12d6a3b4c27a8fcd0a624abc84080c309ca08a47a1934d1fb12f5e5eb90ab1d012f5e5eb84e509ea3f34643c0b501b12f5e8408c8717ae3f52643c4f51f9a036427395011b3513d66438d9b09ea4b447ee44f5990e366c27a934f1c1913d66438d9b2a623f7c33d869909fe47cc02584c509ea3f5425593211d0214a42af809f270a5004b208fdb1fc2151c2fe8fd923664f1a9c2cc871b36012c27f84c50abe4c847408f430a8614b47ed94cf1fb1321e64396e31d01321e643933d1fbd321e64392231c19321e7c2928d1fba19ec64382cb216a187c4239385209e1bcc7f084fd2c823d0cab0952f1fb555462af9550990f47cc6cd80330146015c2948d8d09fa3e1400e80510596571c7698847209e02e40e5956f1e86075c0e68fdb1e1616ac643556f8cf659047f086f32c3e3f62aabc2c520be253c4ac904f10a2420c000948eaa8b165c92f550185a6493aa74c5db05ca1f1437654df8a060a6227dc06d09f6025a27ac04b09e9536e15f8fb2a2ab0afc1479154a87b058c35e54218366513a40ac8150fb14f9e1de827705454e5621084a0a6c751640ef85a3019e47be8f78854a61714b42d3851c9a3718ec68d86bca4f70af479546158e6e185213dc27b062d46a601f91a8a47b4ad4103465580ee195426f51a9aa365082429c0572862214c841515f8b2e491c3cc85ff272a25528aac6f529d142662bd9099217142d61659138a0f741ec91e50ab99620becadc508b8b2a4f9a7d1c05d2aae021a6c6c4fd098d35be3d1925e9a371ebc3954cf3813e363263bcaa9157a0cac5584c5f8696110482e8c02901b20349da4c5d8782207c90a417d89425474228817c9893117caea4c038e760fdc1b243bb8e8e55b21bac74907760dd2097c12f28792fde49388b697c710648d44bd5ad76439c35e4bcf8b9217143c885fd29b52f2614f94de85330a6403580692c050a660498095053241325dbc15d19be15de2bb908b1a092da627380d88e4f139ca484717819e4c2a2bbcbbb250615dc6248be88aef2eec5f48cc517920e3c5dd815d0e4e1c5c34c86432d6a0e0439490b50aee2edc5e68bd505b62f3c5b48b6b0d462d7a5eacc43193e31ec6b78cd2976f5ad462991550d321c8c38b838b179a1f0467b8bb70c1e126c4af927a976f581c8558bb6979f3e8c63d4bc9998a2f242228c06979331745dd84e518be2f246248be321022f5401f838b071e0d541ac8bcb25e6018c5e7898903064f3c423904f25ea2fdc9aa4bc99792139c6014c5f89ca2f5a62ed6d31989316e33d8529120931262738cec985f371455e4bbb998a3f5c0ae87270e2e190c6628bbb0d860e041c78503053e58dc617854701325b3c3079500985f1c9c1c68503053e537cab74c21aa36211a5ddcbbb1989057666296d902ba4c840258c4909fe55642a184c50a5a157cb2d8cf7185e308467994cf18ed30be9908c4909fe150c29696d9009613142af965b19ee0d641aa966b071e0e2c10581810a8e17f463d8c5f1236413c62d8c2f26de317262dd4cf1849312602584ff098a1c5c394857482bb327c5f48cc509fa5b8cb6c84b1071a0e3c1aa835902ba151caac8c532cd601e48938051189205fc11481809893312467f8c2519da310caa28c5482bb31ec66296d92dc605748af4c499a3630ac6248d2718b5457e67b939d108e413c67f95611849317e0d0835506b22e742e285950b3a060462e415d89fa0e341c0838f0a5a14fc2fe860b02ba457c03c871707021dc42588c7b184a33dc62f96db1f45457e38b83810ee217f41a9835918f6309467b8d1503424e7462f884d1f46426c0289159021e34142af934a98bf015c2e6835506b206849ce884b109a438c444826304420a140e581cd0cee187c31e8c5f05964d8c3cc915f18c95b8e27e9080adc3414492256df8fa245b2b6ec36115355b6e0289126adb3488c60356d78a06267a4bbc97722715b562da9368ada7053460356d18a0615028e1c0332386029ab67c71707021dc2a73c2ef0a52539a8e1d1c32c39235625588d4a87f018ca1f508d86a60d648465677892610ca58ac1bd21712c3658683e91629112e225811711754c36320930cab432cfc5a087e31685536ead08544a1bb12dc28c90dca1ff00fc87f84c0a58b1e3c8b54ae38fc62b8a86ec4b10d7a190a14ac29502b13e9622b87da9e63115c40a84a49e43010c8fe85672ced37a67908de91e62373a6e2c8731b8a37846e981851bd937766ee8e130322373a6e2cdc521ba371a6e2c19d031637126ecc1911bb13c867908edb0332) (ReplayFast.packedGroup 6 0x5c3cb5582b92e1a511442590e3007e432c010802b1c9a51d47548c65826625ba520cc6718ca1394273913d1ad90406b5582b92e1a511442588e7004e12cc0c38a410abe524c27296ef02aa26a408094beaddf5aac0c396ee94835aac0c38a412ddf422468981c113512906b55818705725c3486583e701c65ca487f89eb085a109c210841514d228c45258a410e6e0e841b3843d2ddd5ca6010802b219625bc808970d05725114b5581872e4a213444490cb2e5216ec4d4842d13a15ca60c38133004e144411081cb01854bdeb0492f7042a4942b93c1fb2e095c9625990011d325aac15c970d288a211c827803f21964bcc9aa81cb1e3e5c1628b97048bf7145c28894650bf55c2e87786b8a19712c47f9802721961444b8e854309ca5c2ab91c5110a854b0603192c0a22300cc88850cb9a26128c7e38fe121965aaab90c2790cad5c7e4e386cb13a55c768448e24ae37106415a5089a1120b64b8bc021015d4226b8b90891a26008405780ad29fa26eab55cd131ec54226b8c970d1a2612ccb8b8fc72d563f84236908905863dcab55c021292d42267e3846d1eb23dcc6bd8f332d5600e42738629211128fe51783ed147d5aaeb558ebcae331444ad85717804241cab8ac021015e10840565713936a0fa44db51e38d761af48f190eeae23004c130570f89664002a80c51905ba54025e9c2b917a55c2e83880d8ae130bbc96754d5a4420b1482891389a27344cb175157805a0084013802b1385344ea6a8db309665354306970b2e1a05548ab820d096200840158d13045208b408597089a27404401385110186145c0158d131a2e405c74c8e252876060c0ca817b1e3d5c2e8ab81b92e15455e8ab970f1c4958060de80aca3eb063c8fa51578abe535425884b509663fcc8008db300ba15cc854857122ae060c0dd81ad2c01455e25994d502aa00fc25e88ed108a008401591572591580628c802d096600fc0aa84bd11da2144b0080aaae1f12c4b8854d5ae1e53542588021004e38947f99011015a06e48b48233046a3bac78f809309ca094ab87c4b12e1e3fcab88c1b90ae55c3e288854109ca53540108e25015a06e48b481bd2022060c7758f1f1fc247d602191f4a9ab535401080272e1e08cc2818092ae1f1444b68570d89623fcaa6ac9a929aa3bac0d39010ae1712c4b84d59b137d53562588021096a00ac0a794d4aa2f004c0059049209e545ab83c06d00d2164241ac119076620d43ac5105870e441277fc06d1dfd354e0d28d52ae0706c4b815705805605ec20a8180ae0707a4acc53d987b60b5c9ec57018d0e14bc37656ff8a3e018c0eb80b922ff4bfc8bf56e5838a0432a8bc1cd2a2d3a8e30792ae9ba7165c2ff948c9b9b06347518eda98db31b46e6819f0346066c6e956bf8b2e069c92f55dd8ace165ca735575aaea1722a73d3ef23f94c3e7f082c11f8d44a6aee8aeea14b181492f4ed58d2a42b42af861f225217221ebc53d06224c3a000c6f5058a539c177800121490c3e1878693056e0ac41eb82e29c1f5afc88d4e0784fa0b8a6f6c3c32dc937660c68dd91c0d379e07696f89b8f11941958ad098db31b46e68dc7035237b26e5cdcb033a381a6e6cde71daa37347074de798da379ab7ec5530ae14f9e22a8453018d21c608b8441888222ea1ffc3a501d21cec1ff8870a05f0cec9f34bf786ca2fdc81756fb8ffe0cac23c50c3a18625eab4ec1631f65459e214966c846308c48b3420984be082237fc3b508361272366c6cd2a725a7437f4ea7adde5be22c3c75f06fe24542c34de19d4e06346f052d7a5ae58b60c6962ca61f4c3c06456f9874a54cab7bc5c11d4d5bd607780eb13b55bce4398e10ade30f043b854a7822e529ab77d0c311613d161da841b093d080e1018f4485031b9c14086ec9b9b06740d18dccaddb0b6ca6356eb807a0b1c0535197a65a465ab74d4ff0bb51c1634386e6852f181414b46338f561ae2317c62f0e0a18caa8ac5ff2a295b9e02584c4927b033c49e42fd85fa2fd2b72c27718915b6e01f948eadb30dac17f56d3a09e19ec448800d21055b3e272941ead0b523c8289082aa1f0af4a87418d831a069c78b562d9dc60654752420b870e0e0c105560381de0d9a4b7c96f021557563da935b85ae4eda955d35b2555500e29584f9280502ceada80b2a27f1144229913ea1130d841479088ab8f146401684512adf114c15b55018f5e1af2a43c35b000943b61d390eca8db1d342b853c78f561ec48b547af8f5e1edc8b552e18b2e1e64970536b80724daa429c28f006e214a8fac0cf0b3a159c93f88e311d241243e1909b23e94e9e0db82db2b1d4e1635e86bb0f22187c0f145ed8bda521a6bac26f064235d2933c26f063e0a4a8e9c1b12b312f5e2b384a90b8a246c48f889111ce19e493391fc979f453c45f93a70b8d13d62cb8cf282c713d47e681631fba2f3c706814d1e862f5c7ed91d31d023e1416592c100ae018c6cd84d31fa9474e0b18fdd09ea3f345e78e0d21171114272908097af058c7ee84f51f9a2f3c706844517ae366c27392831fa92f5e27a8fcd179e38340b18fdd029a3d0c22284e51fb25024426909b109e17e40d093211d022f5c7ef85470c163f84b1691b32696143425d86af057241bc8e94bd789ea3f340b18fdd029a3d0ca04884f0bf221440d0809d095219ec62d8f850c52)) (q (ReplayFast.packedGroup 6 0xe241c083bf076a45ac1be842105c2122c8bb841f82125bcc600437d82021fe428b80210056128c881822f02f6042405688b917b10da61108101096200841b4862f06fa0e241c087af1a56286a1bec5e3083e0df404782210962276450c8a35063609645148c99193615e2317c369011e0df431789d9864e26c2317c5e307821d8420f837d011e08842588a19146a0c6c12c8a29193215e63d795f086d3178c1108519005a108c1b483c11a650da611085e30846344c04782850d6e1a6408084b70a2212cc33789d90cae4dc422995f11e8a0e7c1df89fb06d229ec53a87eb14ed0da625884b504ba1cfc3178941120e20dc4be836901c627842bc89f493f728d451b87eb147927d65338a650fd629aa4f0c0ed0ed627824ecc08f0d6e178c211837d044212dc2588021005612cc22b877f0dc63d1424f83bf24b2043c4ec832114ea28d44ef89f514c92766010802b021e12c45138a2113b228944fac25d19cd178e2f189ba93af284c12c825b14650df6110837c8bc708842f1837c905b319c3328a5c8bc7023c19589ca874f1fec4e6437d89623eda1bcccc117be0a3c64c408f93f6023c3a1876106f212c401084b5005641dc879910d07020f144eb87af140620b42b88a051412043c1f480ed1da1023e1bc89fb074e1a640808519096e12c425a84b306fa283437184610d7619bc33693b5054e459c2e6808f075a201c4028a6f2072178c4ff8a6d023a2434315d46d14c9023e25884b514ee2a1453f8a45146e202430983a107d21cfc538862b128220dc77980e3011e299c2bcc74d0af1023e07180ed2c0627844fa808f0466055a506c10106f236ec50f437d86f236ec0808a1f13f61adc31d8519096e00b425a90c505690de64fd8dbb0202146425a8a0706f235b451587630efe1aec87290ee86f336ec50389fb020229541bc8a2315210de66dd89fb140e459c51786b714a21cfc52a83a70d32040425b84b30dc611845298bbf276a184c361862b1276250c324837906fa283452b8a23878a41da506c5cd096212d44018a4f0bc62934486946d149527ee4fd81011b763cd463349fb9b7604044fd8a06874f36ec1d38a070202146401682b71a6a288c4168a0b100a2832511c10113f7283c3ff8a0a874f146401682b71a6a0e9c79a882d8f0a20b21d3cd350a3200b415b8dbb020212dc25a8a2314ae28ac81a90cd218a502c2e68ea914aa59b43a68803145e292c52783a72072178c4fd9447149928ae5488a54944736ec5118101143e34d428c802d056e088408084b7096a40d486690c528161734754966d0e9a28ac51a8a8514ca201c53793bf2072178c4bd89ff14da42fc97e4a2b8a2e12c44028809064628dc5388fb11ef240e46fb836124323b2a511cd350a3200b415b81010a22288c7a08a2d206a502c51486eb100a19845154f418fe628a279ac5190cce1ae275fcdf71f6211d47a04df788de11c479a4dbb8442146401689ad077a34cc6dd82d71bed3aa628c85110dd6197435c4df78a321af26ddc9ad077a088428c802d2b8e36d624f8d7b881e108c15a4d6d8a32199c35d4d33abe234cc24f4d6185ae127a69ac519005a0b5c1584d3388a20ada695c0af1975344e1c290ae8b1b178c2c64ce98ec61dfc8b54c038742300a673c0ed1d7d32ee9738e0b1c060aec6fb42218202088465d90eb2a0132ee28c82dd0d7a1d843b18cbb15222a3454287ef14a932ee2078cba999f072c9784a1b8a3212d435d8a1b0efe43ba65fc5190a2e0f048fd84a098cf319c5448a850ff629523fcc7f914e229cc3fb8a6e980327dc4f987f713e91fe63fc8a8910062a3a3fcc7fd0ff22a125eccbd913e5287e5488a8d0fde2a12110c101143e3f5c1104a1f80424cec25887610ec6300464d8ccf058e0b4c50dca1f14321fac50d4cbb8a3200b416982b4952332ec3f98805152108861698220997b32f43f987ff152532f654687e9151132ee52d87eb14ad319e6338a590fee295a633c8050ffe2a3a5fdc10117f327343fb89d097b32f643fb87ff13ea08d452b4bd993ee2a3c11a880514b1290665f85c68443146401684b523c5040628c84b1005a12d40808bd90442339c67491e31fed08865ec901b2e3a00fcb878a410202344c28c84b7096a1aec30f8c671976212c47384bf09ce35ec5fd8bf91a36088265dd71d18ce3f1c28c81010d7a00fca7a80a7197632f43d7930e98cf319cb8e8a41096642040aa80d898cf5c7401684e519620362632c1d725e12f66b8e84b11fe6290425981552cc5290625990010042009c8368519020200b415a83551f8e5c7468984b100423d8c7f98d19044200fc1ed8f1f030e4bcc74c913d136226a427282c508324ba45ec901a84434c3c7e381011a263f8425190c88203422471290cb020208842af8a410962566a520c517004200ac6da81b508220442110c22121965c9408097272d560ae4b869445109a426c42588e71a260084a4984e514822e746998d35227929066958d2f22790886b8684b302aa432cb9281012e4e29046df970503965aac15c970d288a2134444884b11ce008401594350abe36ec0d0927f0c02358463282209483432cb8796ab05725c34a22884b21c600fc010802b09ce3934a3a94350266157c4b78eea82030404b8797252e1a0ae46898021148250d44de855f18ce140c6b64c678202) (q (ReplayFast.packedGroup 6 0x29d4077841f0dc61ce452e8a6d14fa19ac3af85490c26282c8798a350696097460188b1116e20e449387930c59046608087ff08ca12dc25a86670e8a1964ab68cbd14ca282c4ef8a7d083e43141d4875d04e229b4521854902320d3421e837f122a1614266882c85b70e9c08082db0672088465e81010ffe023c28c851128a20fd41c986590dd50fd6288865f0d210e4e0778a5c86e3298453d84bb14d50ce612d810085b7040412d83a702021ffc25b84b5197a28a44ff8221083e10fc5328a6d0ebe047416d8a750cce1d14505956d218a0ea4137831f13be290c109834d07d621c423b42db82021ffc04784bb14ba19ac50590f3075209bc51a825d18bd088625884b50671079e231955281df29d425d8a6481675bd451880e913b9023e080808f072632f4110408f8826103c0f38183004200ac047811107760422047c0b305b603bc5178a59081e079c0c1808f020212dc25884b51fea10cc8628747149617041b842db881e023c3a1877f0f7103be20781e70306023c25880210056104c1fd83bb02220b6c0f381830042104c015840f07f60eec08884b1147629a41fa80ef1da23b6c2de8a73081a10821fdc49703ce060c20980210056042404784b105b73fbc080879903ce0fec20981830166023c2588fcf08fa10e46f48f4d05b611d47dc449783ce060c20980210056042405984b113c628ec10c80e907ea3b447588433219a5604210425b84b61ffc4008a6e882743cc207c0b302020e4c633440d8a2e00ac0bf840f02f50e4e209808f081a0e4c3df44138826079c0c18021005604443a684b1096a15c223ec1e70306145c015842102fe56048664413811e1efc0f3818309620084209808f0f7e079c0c1851700564f22210c4b103060084209d4e306f110363a7878508261eea1c9c519005a10a415a437181de3b6a12dca7310122a22110c0b31375079e4d481e70a3202cc110837114b108862588101011e125c2108ff5016610341108a5108fa281c12e825b072511f6330866b14aa294c52487fd0fca13345278a5b083e29321c9ca15084e28ba0f3c9a90962040404783931fea079c213847d074f0e9c080447d896204040478497084220043ff8791044232f45378a75146a107c536825d08fa282a24bcf910f323e3a23ec66b0cc229742668a7c884312c42598fe90f323f9a20fc4b5096616320f3c1010ffe023c2068221143229d435381e6881b04043c880b318cd0e4e28c89d113520dc604787bf085a00b4b8d43698ea6190a19cc7470ae1088625b84b10e8a190a0f3c4b11fdd02ce11080b32c5e08d40f3808f020212c43df8ff513ed08860f380b32c5e08bc11a802b0a2e05ec1108457004202b411b84b10672127c1da810906f10ce6059962f046a00ac28b822f02f6079c11090350a3200b415b80b32c5e08d40158517045e05ec0f38221206a14640168339056908860f3808f0f7e02ccb1782350056145c117817b004202b411b81e7011e04042588ff5151227dc54988b90fd6042c62e8a8e83cf02cc04781010a2e00ac24789cb0442106c210840b084605fc0f3971506d208dc1b484b106f227dc60089e913aa3ee462e86f913d603b476e436989620de44fb87fd13dd088628c802d2b6a088405984b1004212d40158369022251b40f343698a3200b41b8822101665c5c4e5848f011e04044d8843709620da437c86a51c063b2c4fb83db03190da62588fbb1c2a0af47c842218a3200b411041e7820200840158109022208dc1dd87f88167272c04780b30f7e02cc28c802d1af502ce05990f317f502ce08080b317f105f628c851108a62cb2059c1e702fa02cc1b483c10a32145c010851100561dc490a8711021e5c8c335865f0dce43a47d284a12e2a58bc0e085e918250da6047810109623fbc25886f31fe1079e0f383c102fa14640168c970726519c9ca95b483cf05f41e0836903cd0ffe3508a1683cf145c0f380b32d6a07120f3c1b3036a1284a8e8451199905f60f3817d0a2e00ac0bd80b30042009c836849683cf02cc206810102fa008401581e702220eec60087f90a3212c401680271bae42a4308847d20da125c2fd82fd0fb1079e0598021004e41b40ab417d881a023c08084b1004200ac0848bfb02fa5bcc4fb89e913aa1ff44f78c5d13d603b476d87991db905f61e08761081a023c28c8517096200b401080270a2200ac0f3817f02fa45dc205916b0e8a37a44fb89e707fe27c2206c021015902ce08085170962008401584a3016653f420d840b084605fc20684a507820efc60081092e2a5bca206c519005a55ba059c519005a02cc2528453056102ce25180b30a3200b41b840b38946008401683b5077e0f04080851901661464258802d004200ac15a840d07b6107a207c5e921990ffe016851909621a9c70a8f9113ae0af412f8fbb14060cec5fa437d94ea1a9c54443799b9a37721b8c40f05690da628c802d2b6d088620482b4811f178c28c83690d7218ecb78851906d21ae431d86bd0bc6088408084b50ff215e4047837121de0e546b0437182021fe41ff84a306e208dc1be408f8bc6023c142822109620084013838b06f2129411b809087ff146435e840b0842106c08087f90a2e1e3c22b84a5041a08dc1178bf9151228d44ef89f313fe045c1ff45798a321af42f18221020212c401085110056) (ReplayFast.packedGroup 6 0x38240c38f088443124c11040eb85b60ed42ac82310e02443c075423185b60ed41a982790ab212dc259849d07220ce40be87530e92195c33741d38a324db435c40b384f226b44e880b30fc20b6c13c86e3076a156428c8021004e272c77c832708a626c437f841b26da1ae43a289c5054e3f7439b89b707e21dec4d4839306e6074c11889bf135602444d285bb075e36dc3d28d210516529c4c942db84f226b425089cd0d4627444da80b30fc21dc44e5832713623be437182a7136e1dec72086f505b61bf44e947718d4609e44d689cb064e26c477c89b513a20fb415389b6846f08dc83346a3894209e41d8c9ad076227422e8c03f2635128625085110cca150a250c4a10a321ae42ac85d10e5a3dfa2e8c2790ead128613c80210a321ae425083e70ab21b8c1e0950701d6207c35182e3015a074c2e88757935a26d412e89c48ba3146435c85d10e5b1d144e845d18a2e14442fb8027005a00840158fab13a6270c2e889aa8d47008428c86b90ab202bc1be86a289432744b17876104f2156425b84b1096a02cc409881f0dc612847d9872d0eda1caa396c5190a2e44ca371c9ad13960cac4dd46a593961a944d84369896e12c41b446a3936211267ee8fb51bfa513213cc9cb0a22150c33589cd04f209dc2ac971905460e7c4e885110a8602cc258866b0a3219a435c872d0892208c230962f0c161f843ac898312d21a8c85487df0d861b8c37d46a392fa242413c82770ab25c6415183b7070227442888543016619ac28c86690d721cb422488230ec61f8425b84b50eae43143958773138a1a843d38a3f01661f843514745938a1a844e5444984f214442a18503205d0b6e16d84490e5f1df41d9c995269109e6288851904f21bb421f855913a2274c4d989cb138e02cc3f291131336251c4bf9539138a199c4118821139a1cbc3ac9349076626d44d283530ea608dc86e83390dfd09e64e880b304f21bf640b962e887f12dc259972084f3274405989bb0e8a09e4409962e84f326cc4e58323087e02cc3f085190a22273439783ad0ee21bac13c86630cba1d64a1b86fc8ee30eb439780b30fc249cc4db83eb27411d1e4bf87588e8b02cc305962e87a31dec21e83eb07a11a8e4e689b7075a1d6421e83eb21850ffe13b96ad062d0df61be8a1d07fe28621bec37d0d4a1a8c53c47018c1e58ba2acc5590e02274237ec9cb01661f8425b84b3138a19b435086570d861bf2380c0b313961f8418c85110a8619a43358663138a27344e386a10d9a1c044d98967067625fc4dd83ad0e611b8e35089c48ab30c644d689d10dc60ec64e689cb0ab2261c869898312d21cbc1d880b30fc21444b1785432cfe1c0430586c30d42271432d971f102e49cc4dd8745136d1b8e05987e1063214444e5962f0a86207c409865f1376274c37189c68e5b12dc258872d0e6e1cbc3218a768e8b0ea421e83eb2df51b8e3ba844313391a4627280d8884301042104661a11a4f8a19cc457067119660c395168cab1a349ec4633807251d2317c68b0c65189625a930a8bf70ea493345ed85ba54421d2c3a521e1179627f9522881b10340ae43fb80760fea2f1c52d2d8d170601f84be8b4314c49f0458d809a49aa2c2c4ff2dcd15e62ab85ec8a0f14d432a44cd88ae57f2250c577198102ce3c880b2892f0d44312447dac961f5223bc03510f5111e2919690887314d4283415182a2582a219c67b243510861638cb2883f00ecb0f441389524e42207ccaf238910361628bfc881700d4ac543fb859a44c21f2c76107c90fd629285a086e306148c242fd857e50ba135c1a31d5d08864e880b387ea02cc5fd8a8481df059404740b3844204641e08761016603bc04784b709660bf465f84a107160e4422b845102fa45ac8798a3d148e195c396874507da0dc4335826a85fb04641e080b301de146401683e72e4619ac32f866521e61dc4396871104d6115c79882fd102909ae5468a11150629ec51e86a1074609745fb4165938a26f425d89be8263077c77a40b382320fec1e0962f044210340758cb7016503ae07789d2816711fc1f382350056088411b822f07821d84013841f02620e7413580eb136e43cc05940eb8a3200b420588a308b902ce01580210216145c0bd80b313f2276c4f48a3102ca03acb7b40b3869a00ac010810b015a145c0bd8413016610842e089dd13fa298c1d281172df2111c20744219bc205944d54413869a27ac4f289d513da111c1d281171bce103e3af905c881b08d40158021046e042c0568517045e05ec2fe88b90725046608c89ba87f727341fac1010fee272a1d3c27513650e4e8ab8235135103be07789d102021f8c4e6437f8bca081a19cc5190a2e0e5422892c485b71fac3f28a8e81df023c08082db067208841c990f301de28ec3a0935714f212ec1bf8a5e81df040419c822107261ce43f282db011e4d5c0778a5d06ff19ac32f837e872729a43f28a6486ff1f1428885190dce04041bf8a79151228ec5078a8104ba1b2c7cf437f8eb61f943ba8a3514ea282c53e834b07460974309837f28ca29b42a48839116224ec1b2879b0c590dfe51a855f004200ac08789df01da3b0a19cc3390fca1f9c537433995121fc453942db8232040452c87e514a9046608c89d084b7250c49c41198202096c16d83a70442046408087ff011e12dc2598cbd14ca)))) (q (q (ReplayFast.packedGroup 6 0x2124a7a8f9c905b1a4c49f48178b4e47ac8f9420983a6082240ac1a91565204641d863290131a8cb6f47fd87961b023fcc04103520aec1b0971105760d8491947e3aaf6070a3eac5671ab9124e03184928fa70b64346907528791f2e0d791788f77238c93f47af857e0aec7ee47ad8b2a12ca3d4c5a909651e961ed8f968f2716ac770478f8a7a15623c6c13b1c751e0e6dc8e6c8c9311b41b8427584ea1da486886488f031c0c7e384711f651dd63f48b488ee70b243d181a323fd1dc616783db29891d8e1da836e8eb34eac73346fd8a72142c37e475788ea1ea23a9c0131a051d263d1804f0d2a131c2af861f239235c2267c75d0ebe133a17ac13b05e91d164c782ef21811cce09d8ee28e63187c396472fa1de49e214bc1a3052d1cb6346908e8e0f00e40228d848e0711b47e94701a6de073437fd2ff04d51bf629c9433210e12ca372c1a311fe5892371c2d9179d1b2e15d83610f3a101a2c6c58d245a466a352c0a127051a8e29c850a860b0c1489f83448d1f145c2d8402180424a7232ec021232d049e010812681cb0084072412f804204ba07ec02101f918ae01092ec8bcf00842f345ef80421b922acc021228d147601092e48a330084893451780421e02288c0210f05142e010932c899b008434744b7804241fa25ac021212512ce010851c81ff008407f402f804200ba258d12d2daa211a250c1951de9127e2f783368843090c2104493a84a4a3a00bc0170a16226c13244478d26111a22bc5670b89114e16187a31da911362d390ee88871e3415a443fa496482213dc2b508be09ea20ed135004a59e4b27441b923e219c07a441185aa593a204c68d28790fce0c7936287e306ac8e843b3835a54fa1a8c68d056d0d3e1a7835110550ec60ef8527032a4bc21d3cfbf2d6a38721c9d27b28890df612794d123e6161432e8bbd2bb50dce2ce887c86d30b542bd433b8072130207cc57f118503d607c800301e90ce603185232612000c9794337804246e4b4d87da86470eac438896c85b70f6c0d895cf056d09e615b8411056108c63e986ec844300cc7d1420985863e020e9c2c929b505f60d08c6482cb0a3c7c6411980c65332081c6751dcd04061c3919281df36bc059cf5f02763b9a047c2ef005700fc9674027a6b242c47a44021804e040401080b31376272c0158805139a1d0c67483812a1100ae0138101004226ec4e587f313a5009eb1780b3096e12d43f0880f005603bc322817d075a023c1a9874f0206272c4e9971f0886009c23c83e702ca4f1c39587730f96266c4bf8731023105961c4952c804f236488488dd12fe00ac221817d075a03bc05987e10eb21c0c39987cb0d96009a081c08f005602cc0108164811f58bc059880f13a605f40778645005658bc059880f0fc2110c0e9808f02061df44e589b52e3e0eca0e9c17d0fc2074c4da8209133625fc9a442098056110c0be83ad01de1914b1780b3101e1f844e5971f136e1f2c9a490e10e0e25ec1f989431362192415383a683a700ac221817d0fc226d41d683e921c105f6b1780b310322732077d62f016620644e689cb138e1d94077817d005658bc059880f0fc212dc25a89d3136a26b422193492a6e260c1f99713114226c41aa8785054e1cac4d9874b0eae35d20bec0ef02fa1d94015962f0166203c3f08519096e12d4288843f0cba1bb45db87ad03a626d44e289b107e608220e9c02b054e0cdcb898fb282fb00acb1780b3101e1f8401086e3011e10fc08189d3136a1b0c21e872e82cb1b8c8b3808e81df58bc059880f00561d943a784b7096a0d4c395878501de1dcc3f084b302ca25ec88489d3089a1f2c81889b282cb02cc3b2874f096e12d41a9872b00560eb43f084b10eb21ccc85489be82330da44e24103936e272c1538323136503be221843d148d023e4d88329139500b61618f5e805700844dd4027896212d431540218166008425884b528da26fa010c0ef016612dc0168021096a009c0158119020205943b1877f08ae040c4e189cb011e200c39587431399040e4e580b302ca40e44d590b71382047422b8119276a17343bf876301de12dc25a808f0e561d0c08189cc811f023c05983810aee0c64193849f084626c20b2c119020202cc4e989cb0fd6206c4e6411982ca02ca077c55f016626b407784cd13a6272c08c8165903a58ba08cc101011e1fac4e6866b0cce0592077c9ad0abe146428880ef0dce198c2a140ef82fa03bc1de80b30a3200b44088db481df02cc28c851106761bb437588110cba198c07740eb9f6e57647e140b385b602cc34c83690e5902ce11085110a86139405982db0ab2146428b84b1004200ac0758427082202b40bf8fc30d72187c7df8fb71e0a458470240eb8ab20b6c05980eb02321c04b17860b0a223ce4118882304420ae42a184e50a32145c25b84b1096a3ecc0e98fc31f7e3f047db86b9269a187c3a98ecd2d6e431498b8e0483a712cc2ac80b301d60464380962f0c1614442a182db0a3212c40138fc30d72074c30f83870706140c10380c31f6e364495e8e7921fa3ef2118c5110a8602cc2ac85190cca1ae43968fc28443144407581190a8602cc2ac85190d7a0884411866506fa3f0a110c0eb023258bc059827910260ec2075c51905b603ac20d86bd081200ac28b841d02fe5c5405985590442274435289a91e7e) (q (ReplayFast.packedGroup 6 0x4e6a098c13114c110be0d8848f059e0f6c5fc842f0e9e1ee434b8b2c97f707341b946898d1a1a22279c4f31f5e18f499b867697f306c487c4bdb8f8a2f6a1f8c2cd07e11d262fe874897ef0b7c99d80b1009a070a5fac5ab09692f7e2cb968897b349cc4edc2d30d8121a687582d70d1a25f41ed82b50052092c126831717860e541c1845f2c861edc61c86be842b033c021859d0316276c8fe9243042a21a25dfc6f5236e0bbc5dec959115e468a5c8c7a30c524d645c388eb0a1a4f925c3d3ef26b114ce29996c91dfd1d160d18601170d115637a874488a3114422a918a971f16ac8b94b8783ae45fcb5e4b85a25614341f84b4d8c96298a3cdc79b0f3a3f225a5c59d032a504c9e84b3d86c206940784b2da7ae4aa2451d1c711452c7e16290fe961f0af47cc4b0d87b659da582c2c50c96029a581c2c11da52b8e828935095a34b24b7e810a9397272c965464b909e192c4234a93834e4c62516c46f14592a4616091b501512a3e160803b034a54124b6c96d10a92a3634682d725c52a26a60898e950b52248fe4a83834e1e64902841f109a1434b384825ac962092540c48b08fe0e724f1c195295e000c4f14a7f89524f442ce8851142111a6234828d065929f634986e694db053c5364a198956286253dc6932892454a53cc03d29c129de15c8bd694eb072c88a4a739f1602a2538d18320ad29be9d58fb294db06ec1204a6b9e72364409d8ecc89c31d942704a6989ca50ea533c13b1db129960198d808c9722b44b0904f0c95298e162938094c334fc0e78d3c817304c405c4a5f91b60f3a0c4c5270b4606244f295c4804f19ec0134079871e0e3403c851894bb01ac2074321a3860c840154921a7ea248493f4a5b8352275a52cc185284d28ee2548a3b2d79295e42a80bc943328ec4c745d58baa286252ac52713d51a76423884d19e6426c34e954a93d700cc4f54a53838230ba2eac9810baa4d42528c2a909650fc60d594ad07e1293e0eb8f0e949b165c0d0860128f1292e23695f2949300cca424a478276543a105c20b2b5529163c881a90b91290e2fe95768db70734ae2464b858a1bd433d82ef0a52555c00090831302263c9a894f70db609c4325805f089e49b251fc13b153d28f69a88a3b90ba2842320c6410d7128de294932690d7062c22b886b251128d6ac290d928d528ce01f94848faf5aec3eb8789096528c6b218029142928b61608a2c945f1e144c24a2da36a5112511c2d7144528aeb70913894531e744024a27add6427443d4a258a52077c66b94ff017d288e0d88654939753fc66b465593961952403c09d209e224436491068fe32b443f88dc7100d1fc658e831f15f91fb651187f1168a1fb45a44a2396862cfc3f58b3c8a7b14f4b43449f8a26127a510c5132ccd1e562cd87948ef70b043bd49938586264a4dbc18b136d279e2ce89e6934b54f44d242098632082240bc5a9102d28563908a14930f261c62849c7a2ea271a221c51b08850f5e1ab83d6941f0e345074413813a104a1d2c7410749287e31a8d1a943b5b348bd4a1b80864bda2b5c75f0ad5286604f96d2942f1d7c8324a158e3245c2219c75d08650f5e37883d694270fb47534a11813e316a507c39719211b8628a86e0941b07acb214a0b84660262403c32115f520160d5925e8e271c4c38f87bc90075ae47f947fb986a3d2a3fbc7fb0fee1ffc4028b4a8fef2c7c3fb8b2083e746bc0f992bf100e2d323f8c8030fe22d321fcc3ef07f22c3a3bacb1d0eea2d1a503ca07141620143f98b4c94172d143f78b488ff72d1c5a287fb163928265708ae315bd118e231833691732e145c88b87171d208e45c92811045281e58e8b1f0fd62c8a502cb05161a0fac1fb8b029407118c22f86ec93ff06744ed49fd82763b5a4fdc13b00ae557a4fcc13b1eb527de7d983611c650c8e109832293eb118c9da49f38f3a09ac23881cb1d3a100a4f8c055017527be0ca859d226d27b60d4836c93d7015c0be49e9a47a030a4f3c18b039a149c30095d113cb221c4428879209e505a4f1c00925e1278602489b4812f025c19649df8c0a07349f449dd807a324c133855f234904ae024812b2b39276e8fe892108ad276616083cc93af159ca7349d5832a51dc9e847fd85ca1ff207bc361034a03da4e9c5ff0b2e313a372c6b90f221b924e8c56706c203deb8880f6939b166c98349cb8b5e3b024e3c2d90fa606bc05849b78a46018c4db49c5a09a026a098c1d70261270e01d96528f2b18143ca85c68b27187c93c412f825e164a4e0c1e907651dee0d594c2880f0a3418f888d0802101c465877b07a926fe00f92dc937b11d43028222937716b42d790ee936f073421f49b581ba00ba4d9d333096526c60818fee935b4b54928455b8a2e1ef2070c55b01c126ae70e8e110ace37424d4c7d10c1617da4d2cd5b0356357a1a1c23d048237b41a1499da50e446a4cac1ab1f99264e3cd919e930f06840cf8fe293073a440d58e808ca3194481b497f8b3a57fa3d4c68b0f5125f634682d7294525b615c8bce92d3187c2e04967a3de4d520c7c0cf031e03da4a3c75f09ad245616e93f892131dc40e448ffa4221baa461c361034a03d2362c4ab112223bc36248b98f56208a45bcf290d71025e142832b29ba025a451d44323b640aa44dcd7f030121f642393d490f706ac1b6487190aa) (ReplayFast.packedGroup 6 0x2b141958ac88543054c3b782a106d612341e44edb82223dc4a964ed1a932070a765c4750f324e92760c5dd0ab129f6a508a7c9c835ad4a988e409d5f26c454f4ea980a213f46c693af0989340e281941e8ee3436c05446e18a5a33042d583db0a161dc40c081290dc119ce281829f20de19cc1828cb894c7073409a88871a0528ee296844c8fc7011c3f191d492c706846e544e185ae43ac34684f900da093c2708cfd0aae287a13dc68d05ae0f6c4be827b2b310d2eb458963049d08462cb8a3a81e3066401d82ef0a521bd41628a632d0a084442580090dbe219c078834b1699258e2ee8cfc812f068423682c1152253e4427884d115a222404b495d80a25532108c95d12c6258442488af27b608440544cc18a5a3302600c5ab19d1074e7d981d30f4606a41b08c010d5d1e4e29687929d4f0bbc93d89769d3f5a349104989859e0f6c9e581b50a36410415a801f131135e629685ab0041262616780dd279630dc1ef81b507b6146c2d682f9131254fc15a839b1af1242689d85ab1211336694d96b080434a9401086888abb0a7c18c8bbb0aba47e42804755a0a24eca23eccd915a10dde95c83770eaa132203bc5f30b1640b403b839d090a1dbcb1e847c98db4c048be4b59839231b43df8b5716b21bccaf34e9d8c5236625fad6831fc102fe82494bb017d1f3e0da86548c7f14b45fa46378a5a142a2aec4fd00a213142b68d8d0c6e18fc6da829f20da134cb3585470a5a0264acf8caf00d601a4b83855d0c2232e420787cf090a561c74e92549a4b062c0e68d252aa93a7622c83449d1f1a9442a938c867b0cf465c4c9789a6325a354c19d0cf61bcc3cc934b1246247c2fc88672cf61aa412f80f4992f140c64b4e4189a6140270ac3e3130935c61608d709c1318a49ac82c92bed380e34682d920ea49726fed1b70f464522356c2ef0cf61bd44c086ad29ee0cc49dd910b0f991a1633d868486374b4c06c426f863609ba2eac5290ba9195616b865493a306a44e844f3a2b213ca511d0eb144503de16380f68647045c1914df59fae37d26fbc03d2575230e7eb88c29acf0114b2a40b98a4e02e2689c0451acd326e6898c6c974f479c64d4b9185922e42435c07b14d511a615d84688d971674435424b88de1b2a03bc0770495288628d8a20942b1c8c50a47058a5e1c12507c385141d101e2d6948284df09bc20349f3834627ca4e8c04313a103de01d80f6943f287c35d46cb83521b2a50dc5671435208e307849b104e2e9a11ec1ad04790d0e30783428edb4a6c3e281010eda208a43fc87f0a361dc2460c4a90a52027c33d88c08237046c4154df58a5a4a94346850b0c4a43ba5f9c03d22aa2fca6f9c1eb0531379e87786ba9bc30e1c1514dddac823f1a6ecc60f2329005e003801697e74aec7e34befa322214a59ecd931b6e2fcc5f78b04904f209c93a882894bb24f492b911d02be0b7492c43bb85a654a204dcd6509fe16140259641013641b414f83bb14b91ff62558529013e16740ca92b324b6211c82788910da6441a05fd04f209202fc3fe8168918323049ac48cdad324882461c68d05a65524966921687ab23341ea4753858e354c427884b1132219c46195510ea600f459e4dcd859a02aa6e3c46d05760cb26ddc03700ae0a3c9514db589fa150a49ec4fd1d1d174e7ad8e1d0ba63a446da8f99127a3efc7f58dab10a636e69418c62927b06e48ea84d30a0652740c1899f127936d60dc84fd009e42e44cf916903064a0c49ecfbf1dc63fe4805893d1e2d174e70e8e911b16314c9418ff92016488c7f58c630ba6271c80645d39f32488c7f5809f0cf618a484b88eb11c617e482788ef26d22dd4a2f94111e2e174c0d78b7d01620ae49774d8ba3aa140c14f8a0b0a8d3606281965a804f1bd40134d7b9ae635de7aa84e71e95325eb5a8047053e325c836450189fa0a7c2808c97813201ac0348c97081d35d669c8e1109ce38626b8c46f0dee0cc26b6c8531bf1359e31482c926f13596a00837c9ac349ec79c4d5f908e4e6a141cead034e3cea125c24b05050d0e24d938f2c960d0a3cdc1cd25e116963bc85a485ef3ecc3cd8fc68507194c17b828298b7168c62d48a9891e0a7c4544d5b83be499269ac2c90ace06a45c84d33ad863f8268dd3ab1fbd1c6e68d8fd4842b159c10a470f8ace3b0a321c70f0e36190c9c94d2b9bea37ca690c02d057e3c924e2ce69288239fa454c33d1152271268dd3ab1e25344e0c1933f1bad340e0e6962899e7501c70c4bf9891e0b3c5fc4ce98ea219722ead04f0ba9339e2af9202999b0b944164cc18b5612ca65fcee902763d8253ec64f14f932f63278535247650b42c74c398a7230e265bc02300aa4c1489d4ae3a8d607345714cb3857a362a64dc1e907664a5c0d683e10a2653ea0a8c0c300360542648d3ab1ac92a3e2378a8e98cf0af46c24c65a416087a62fcdd10ace387236fc75b0eba1b7a62ed00f25223ba262dc09f0cf64ab466b4131826235dc6b381cd1a99064e0c98d6298a356a42e44c398fa21b9a617c663068d12d618193c2820f041c2b9444d8f521cb422684b49827128c3c08b6493870b344e14c0382763b0a600d22501e92ff6b0a894e965b07a4907476785960b347c344e18ece1382545d2732a761ed421a4a879a4e404a530cdd91d3d1d3e54590e7150d04d64248879026a))) (q (ReplayFast.packedGroup 6 0x172a073c0e71fde039c76c827518a6374c283827501ce015c7a58a67252a446c2728847209e41247f592f926ee3c447f992310c0a3edc8c784712a6a3f32283c27518a6374c13a80e700f6141c7a5815714ce3fac0ce8fb71e9614e47f9879908ea1be45b28b5716de109460945398c164ddcb2684e5088e3f92283c0e720f6384213ac0e71db2039c6e9805704ea3fb429785270a0e38446938f111fd64f540d38597108e479482788ef03964a9c1728693237a0b6c3758fe51f9a191491c83f08a0f14bc8808feb1fe61e6483d8fb70df22d1c9f987be84eb374c07380351e963fb414d82f481cf039c773827518a6039c6e98f5f25063ff49a0900c84eb039c77380e71ba614bc9419013201a3ff42cb87ba81cf141c62980e70a0e374c13a8dd11d6614e476692831dc63b7c91884e7088e3baa29ccdd1016a036427396331dbd09d683d8ecd04ea4d9476142758a721394273941f17e23b7a073c5071ba609d40738bdb27aa4a4442684e521364ddc94181a70ace4004541934b1f9e3ef2073c0b509ce039c94880d91f7d1c963138621101909d62838c530e4a141c29c85cd1ba6287413a8a7d0ace01ec7aa8fbd02764d0c0ce84e510224ddc0aa427580721b0c273827524fe31e463e88e311da413c7bc88450b3a04da50ecdd3143a141a5f8cec124751c962838dd317b6314c18c87252a82414c2fe84e52c1a4d0c77a8f2b0d6234d4b4e47258ace01ec2b987251bd504de9aa905525d604dca184bdb8a0e374c6298a1d8b9a1b0c9418f5b1ff209d62738523007204ec5f89399107a20ec0e888e5209e23bc25f84bd20aa4fdc393862104e9141e2838ee50a4e141c2978dd30072015c50e8bdb02fa3f8c766948f058a211c4bb82e50d2646b4b2b8ede97b7141c7714a1d8a0e14bc6e98ee3205628747668dd122023bac9f986f9243928762cb85270a5e3acc300956103ae216434985591256136c2ed8edf0f8a139c089499197b6176a406c5cb0b9218242cd85991265141e4068507143a2642541c2c5150528762b393b11f352646283900a90231814765480d8a0e14bc6e9900b0ace204440685731f8244048188b32901b374c283880d20152046805880d1c3e4e247cd8d351fb520362b3807b0ae63d74392c157147d1a76b2b88108a0f141c6e9932b00ae383c29387251f7e0b1407389772d1e1a72392c14d1eb5141e2978dd3007226442b385972082141c88085450a8617f4272948d27e6581a283d0411ba626442cb852f180e1eec70c86930c9e13dc2838cbd1b4e50b437390e90e2a1c943078a1d101a3182820cdd3132227ec2cb852f0d26156481cc4db1eaa1eee2738f790f7540de490969c932326447df92831ff240d69178f98932341ec70e40e78072523c42590e3108e23bc82782c500ae027c291802b26aa4fdc17582e7023a00e4254834f11de0b14273929323864b0ca1a84cf01ce0a444c850318df2405a815d07b1ba1374eb328da12cca374c6d74fa39b5a383c6b94dd3acca3e8c6d196651aba374cb328dab2056314c6b9502b80c6148c7c1851d1ac5374eb328fa31b4659946ae80632cca010c6d58dad0ace4cbc6b9895f1b661e6414d8dd292cf033c0c281cd12cd3fde2978ff5ac821394a8d490b9fb6454c236890a9fd3149c0eb86010b2e53a49bd4fe39dce0534759469dadb612a47fc81a70d393f4e2548fbf2b2e3f040d38fd28d3b159c34e92d89fa74b649ea869d8b2e1a727e7c14d1ea93eee04c83450266468247fc0630a46413c477935520aa072c17288fe9f7318a46fc4fb188da1e8c20147b3813e16740e687b29f5f159c9974fa58b2e296a7d1d3c11b424f046d78fa327820aba7a0c61f1e810abe6ae8d85055e36aa7d1d3c11b424f046d793c11aba3e8c9e08d851b5618a469a8d9b27e64eac6b982151ac53e8e9e08d38824b08cc0924a838df22a0a6f0d547245113ceaa6801b09fa24f4968852b2d16137c26e860d24d2194c6f084f29f1f183c29f4a0d8c1a5a2a1f0c3e114193e2e29785170d0e50cc18c82dd23c22edc63590d502921a3c0d6810c8e9b1d34b7e4f818a2e0b5c3de4f7f8a5e1a1c32f86650e0a43a440686b8940714bc34386e721d256fa119c04723aa280c11993ec9ef3148c255809f112219e4a8d4f498e2a48fa7a0c4f70a0e193c96f90690cd93cfe3c88f3b85ba4eda2f5c46f1641136e297864f09ee136c373942d0bd53cd67bb96b71f653cc63588ef49dbb170415c8edc9e531a343d64f258d0e14bca1990ee9e1314bc2ac4d039a06507a77fc04f2a621a1c29784b32866154c264911928564aaa2a9c5530c811a3e34784b29b4f13dc21c49eb8a4e369c4f590029df3401ca6790028c8351f432085749dbb187c84240bd8a4e413c48080bd0bb60b943e297009a0757543084acb8d0e14bca198d0321de43d430844918d0e14bca1985ed05ba124451093b70e964d72564d4c723e6161495c815f094e178c15584a31409242e3d1890a958b157c2c24a0389f2494a3b8c1a10ee117d68f985850ea215d42c6c3db2d41136602680dd08a206cc8e64203894e1632080c52f0946040410187d10c164ddc2fa85f70aae136490f48098c16202248ec1c51bae2ac223ec1b507b611f4a9f46db8316367c48e89bc88fb06d406e86932796280c23e448d92fe247436d43c99596) (q (ReplayFast.packedGroup 6 0x550c0eb86011e2206247e641198a5e02f434994eb02323fec7cd96652cc236b208cc52f0ab2165405e93f10d2615fcb32944f030604647fc8f1313ce3f5208cc1d702325bfc3008dab2cc23e622bfd00d1fba279c78d4119a6aa21548a7885d0a46027c7ec8f0b19aa33446cd86010232179c0c5966121fa171c2bf861486db0db42b585db017a027c7e18f391f6e3f047de83a7284212a429381d726aa165c3008f0510aa062c37145db8ad60db42978e1f1bd638647028e210a4e075c343935510b222244958e1d0b2e1804a5b85db1c1a1f1408984e51a0515ae377836d017a22fc2b58f4b1fda3edc7f58a4f27e23f3245fcffb1eaa3fe47de8a4f27e23f522b5c36d0dde14bc05e806327e215642ca8a7d0ad63cac91796651ae515ae2b58f9b245e59946d6456b80c6148c25480bd01c6027c0eb92f5143a215442b88e5117e23cc33e867f162e599450d8707212e15ac5278f84962f3c5c5278f0a94fb1a6479c8fc1074e5a747bd80eb25ea18043b98854943b53ac05e456ba12e517c25f84bd193a189c2b54a1b89ca139ca0f8d9b0bfa06224dbcd63245e3bf2377c52f013e384470f8deb1c32149c0eb806325ea216442e892b1c3a165c30085e70bb619e43e286ef1aea044a377ce1f06da38146f58e1d03ae3c3c70685970a4e386403192f510b224ac30085db10aa2544708852f017a1b0c05a80491bf20afc31492470dde26dc23e8dde932315fc219c28b08650db605e96b51bd6387c0eb8e1926aa02f4b5a8deb03ae149c297885912560db470e47bb89521eea418d1b11fc1124e0ca80630762000c2494549833e2c5a267c0630a4600fc254809f058a523ca1a88310056211c39e862105ce23bc1a784cf28be50442a489350866251489688910ef224624b6c60112d9141e29786870a0d25b60d080630a4612ac04f81d70b2e4bd44b68a7292d350241c947bb8f763d5a45bc7992b7a491a3ddc901209e13d433c8fe88e2f308489c44a183421282224cd2b08911b2e14780048d3b04447b88edb26da2e2a2f3c4a924190db62cb86011321039e8428985276d02f6073836d0c5602f47888ed90d3a314c7f58f4b14ce4ca42f3871686db1a7402b80bd01ce1a1c2978ed91fda149c3658d271e2212cc7f585ad0b5e27ec0d393d51e96479442681cb21361eec7db91d31f9a3e341b692a11fe613947c747bb9fda337c4af84911fe60db47e646cb817a3fb476c869d01ce38444e38f4b13f63faa34ec0bd2cca3682348c6012dd102f6073852f0d0e02f4348869d0f7622dc306899f09ca1b2cb2b968b1dbd22de05e87bb0d3a039c348862b1d4a00e4759887312b60734a358eeb23ca213477186050a0a222492f8a29137a1e447698f3b1d991eee34e80e70d2218ac05e8ea50d0e14bc6e88c530d4612cc3128ee31d6616544b48ecd0f7622dc0c581cd0a46111c4f289bd1dd51eee27284e7283e5a5c76f46cb908e238c76e91388d3b1a4462980e7017a1a44315852f0d0e12cc2ca86cb0d3a136c3dd49f9a6524d1c78b47bb9ff24d0c7aa469d8a5e1a743dd89f88d971a1c27284e7283e17f426d8ff91eaa1b2c78949698d0e14bca1983190aee0b7c6f34691817a00e402b80e70a5e1a1c34889691dca3b8c1d88ea5096616b42d788b718861a1c297943309ce46a44efc2b91bcd25a634880bd01ce14bc3438ee51ba2149c4e384b31d661654ab081d710ae2164479892b1dc618042ed87c50dce191439388b789b63b7a3d6c6152c491a4605e80e70a5e1a1c4b488b70d22402c3d687e28d23211434880571f7e277c9508f9893bf01ec297868709ca318c7c78da68d2302d43489052916f015c297868713be3d7445b84b293bf383c4228f5a92d302f40738969138e14bc3438e1f1c3a165c3dd8e1909b615624b4c0bd01ce14bc34384b30b2a22dc81c8f5a916f1a1c09d869d09b63fec4fd8ff88d3b14bc343869c817b02f4b328d5c8a0f46a4a8d82b911c625a484240bd817a314c28396651b5636b4422c5970fc7159c94885e72829141e05e80e7138e09d6b328d38817b039c05e862b04ea06342838c351eb61f8c77a481189ca17f4b0647e39696564c2f3c5fd2d9d141e315911b108e212c426904910ce426c2838dab1436358a283c5072236213484d884b10ce211c824862b0a5e1a1c2f392911436139478984b3283e177412745e7a7823fe2283d11b108e413c29786872a36415427282e5283e11c62f3970084eb039c05e862b04ea1f8c6b98dab1ac6277c0e68c3b28ae36ca13ac62b1c3a256c6ef8e2513be37aa05ec0e70a5e141c05e881104ea30d47ae8f5b1eaa165ca9093ec84eb14bc408868722360664423884d213609d48058ffb0ace4b649f6861f0bfa22da13ac901209e14bc34384711fd24fb47fc40bd8d0e35cc6d68dab03ae18040ce8597017a09d2408d5691c3e37ac70e8e1909f237822c9c4d319e514e67fd898b1e25141e07380630a0e3e8c29785391eba3d6c2cb96b90bfa5b4229cc0630a5e1a1c707911b2016211c96c904f0c3e4154b6886b905ca184440797008a0f018c2838d731b5a3ebc6d545078a0e55a46f5450780c614bc3438507280e4dfc8ea8543096640a40c184e50b2a17f4627900b1f7e5bfc7ec45079c3e317c9978e1c88e317f4297868703ae1eb405e42758ace238c48d91fd0b26) (ReplayFast.packedGroup 6 0x165c24e8fb7058a1a4c29c8da122de25dc42382e5209e23bc37593550c8a072c26b82db0b9e0fc47e645399fd603740d68049222a053c0e58ad114e64f2c4ca449d816e11f422d8feb017a42f47f686932a6a3f347c68a272b923fcc7fb884688fb116c05b80bd217a14bc349847d058a5b6c015884705ca413c9aa81cb222a0b6c24e91a902ab139427385b92cba366c1e68154893b14bc6d58c630e2d11f622d80b7029a02f40c4847192d63dea0c4ccc9176e139427381891b21116e05e80b70372302c60383011c3214bc349951b1c22238cae54301837213946ba8189809237cc88a4101817a02dc0dc8e191c2214bc3498df90172546cb0740b989ca596c6ba40b7820202e40c480b706023f947fe8f551e2600fc4ad81cd030e51ac800884d11123fe42ce8605137a09ac92f8fbd1e7e3f52180c3011ebe3d2c77a895b1ec6544c7ad859d007e141c9e784e5109a507c84d85fd195628a43c8935b1e850c0622d803f25e63c6c343850709ca507ca8993cf108e413c82a82e508e102de0c480b902020c047f28f551e260734a358847109a413c824909b1ff2367c78190010012333405b43018d321b0c1808f4b1dea15ac79c82c5072600ac349884f109a3d6c172893f0bf2426c0ca859d1ec61be43cc92472b7a133a180d5130602116e7f583391e210c0634c803f279e4bcc4238f17209e415417283011e0a48c44168f1e8603315405e80b501b219cc2738d62831302e408080bd0c5616ac0c48fef1ebe3ff4806803f0a46018c0d0940925e2213c42381cb11a6413c8c58ca520aa0f2c7ee82e503fa3f0c3bd882d203507f66828fef017a02d406c86732895062605e80b90b5618ac08080a303123d2c7aa8f5b0ad63ce4162839300561a4c9e5884f05ca3d0c4699153127e06ac1e589931ec5062605e80b90b56037431581010a5e06247f28cf11ff233b4a04884f109a234c4448ec51faa0b344f990010c161f442f885f7025a16440fe87150e421f048b688210782570c24e83010ca1062608080bd017216ac22d8feb27963f343d182cd1f9a040405e8feb034202e42d580dd0c560624a7c81cb109e21348c588d311120f2c4f984031fe61194404445b817a16ac06e93cb08b60b14b6d81890056213c42381cb05ca234c8c5913b0796060c23e92311f6217342978bf50d2623fa23ecfd9132620b4808445b817a16ac01f93cb00c6148cb4e819f059a3734978884f108e21340e588d3209e23bc84d918b01760f2c2a4845b0f46100c10b96cb170a172c36684bb2821116e05a8fbf2022036427293768173040405a80b908b63d7c7a58f5d1eaa00fc293806308fa4af4a8992f088fb1a1c7a5852f096616542d785ad1eb600fc3438c7f18f6141c27284e7283e35cc2fe90ef15961ae47a187911009116e05c8101016a116c95e853926aa21544249513279e11f222dc0b9020214bc22d852f08fa00fc08c86870a0e50cc25984e50b2a16bc2d6941f0bfa17ac3dd8a3319fe1cba2f5d00b19ee277c960447d9fde3fb44b68fea8233018c291901302fa403205cc1010d32046423e8f4b1eba3d54031856b1e720e4c82880b888fb02d408c92bd020214bc23e85398a723f9223ed35510aa21249d985590b2a3bf49aa885510f24bcc0c3950282331a64080852f017a02d408c8f4b1eba3d547ad85270b2e018c2b58f39058a0e4c0158693108e0b9482788ef26aa595c3758d730c8a012426b847d0b9e0fc47a1456b98f63d2c05e80b501b2139c3398d72823302f434c80b50202028c297811906320b142b5818903ae3fb4805940900560684349884f108e0b9446996571b5a012423e890a8ad714bc22dcfe51ff61eec7fc418994e64d540d0885508b63faa08cc1010d320464b4e819f059a02a4423884d209e426c0c481d72936111e9aa8ff8831302f405a8fed19fe3f0406c86730b71046608095351f823edc7de8f7b05964b02080c189023214bc05e856b0d4604047af86872a8617ac2594101823215ac35180bd2d6a111c0c4852f016a4fc408085590db617ac3718ffc8bd71a4c85d82d9286617aa371cf1b1fba20240e6836d20351b6e8068cf719f60b642f5d38701cd15ae22381890232027c7088deb1c3238846ef84a90a46256c0e6936f1c4a215442c88891c3a16740c5836d0c0a26f47068bcf05ba3812223c51d0231062605a80bd0232062428e96b50d32111c79c93f1020257947a188091ec61efc2f54447816a02f408c81890a3a5ad434c844727e2040440496650ad63fe47898fd520021814246456b8ad61b6c7888fcd0e023fca36dc9b7039a1b6c7d0922f1b6515ae7f590351b55111e05e96b51f7a0e9c782936f10aa453c6cf895b1f8d062670c8deb023206247028e1d0ad6377c0e686db1c4a515c22345db89ca5aa22b5ce1900c6148c05e85ab0d264f2c70682c308da1e8c0d1856b0396462c1e58403119e234c468904f1246255405d82e5127e389437c8605240115ae03185230a5e4d541b688571c4a23cc30587d10be2484c37341899c3237ac08c8e1d0312377c9b7859d031621548a791ab18de38920c4c1191c3a37ac70880bd18de54d46fc8e251c1a06243028d7519290db637f93548313301c34c86728233176c2b5852f06da04647af8f4b1eaa1a1cb328d732cc23caa08cc0bd02323fbc7f68feb2842)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d4480a855f0aea59440af85511ffe227c84d85970aaa29cc78e85c507c21f7c59d44eba03240347f7852f280216142a090130abe290a220c5f1088240347e184d315123ff2220c4e508821bd43798ddc888319ec22b803b01c611047df8fb70d2252a48f9858509a618acb4e87510aea06c42c644418cf614a4177948f058a555cb42884f108e187c030805f00c622b44b0904f23e613aca7b83310dae4d4466e844111e91a467db94011f8119ce7fe8871131d18ae7de8f050956542a2f8c4e5083f36acb2085d51b5e19ec6d986f32c8e107a2eac29b1b61115e2f885d5029a36bc2f884570a52027c6298dad0ce613942a385fd0c5636aa339cc870ba919b6471891b18a213022eac5f10baa3642328c9c3109a426c0d2856726564b643d187248bab17c422b820d0076194434c948f058a213c42385f9115a258459e85d5236e1ab2328c4570be236bc6c282bd011e368cb458cfd0bfa1654b5c8daa8be3115c01d85f10ca2592433686731f3a19b4b2486510076140c339901b0dee0bbc29480e329ea429c423884b050a413c4338099017604cc8068103152519ce177948f0cf60b1437a9557109e44b431488ad12c20cc44c087e91f4119b6b2486511f863f1c33d86f31f8612e4aeb80eb244e3efa328c6511f7e069c294809f2c9258fc7e396d71ef617f47e08a270b2e5a7416b8bd68ca312e401580e3014602d4b2485032506150c32882d710d249bc96b861f0cda4b647fc465185de12e407185730ca21bdc51694cb166519b6698898e8ca33f1c987808f200117c614f85f08c57165c0d385f794ee577a2f8c14d0a060eec6848319176e038c80681a71152053408184b90ae6590480d80b50f7e46cc5c18a0b0635115e22b84b90056403a22bc4b90056069c94884e527aa213484d899f2c82405480e85970bfe115a2f5c1ab1add16466e6909d12fd15ae37a83310f9a4762193c4151f2e070218ec329064e0c745b18b5d205e2d822a4c2d9038626fc22145358dea46dc23688a68a0f0cb43648334893b11d423687a687633e6c1d88efc89233f041d88f0488e336ac7cc87550873402cab08f5a87e31a648d995e720210c06ab089fb10aa3b348a793f129365a7214dd33d00550a0629381d70d22558213acda31b5a124c6b142219e723efc7de83391e0907f679c8d911f8229547df41e79e723efca678fc083132af42168b4682cb0f2c10b840282ab3f04a2c8f04822736b46b189d51b5504067af8daf2026295480640bd9b5a358c6cd89e71b5502e629a864f09ee10e43738cbd0a8e204c7a4866c80574a0c01540b7813e149cb6085e6805714bc05b815501721a4c0158fe51e2202f47db96651b4204042728165044104064cf8274817b00ac29790a1017a3fbc952865b20a502f605c802b1f1a00f40aa8f11016e3fac0ca852f214219147f282cb0156211c42688ef2136504427285472c8217f4b628ff2805702e40aa80b7007e02f4b32802b1e26368c02b810109ca4a847c94101933e079a015d665017202f40158155016e0404248850709ca139c4cf8dab092636b2080cd6302263c6a05ec0b9007e055405b9665017a3c4c6d1805703f902f6015810101720a6c283402b8172055401580bd058a5b6c4278847109a17e4827909b03123c4c6d194591ff63fe40ca859d050225ac7c9428189ca4ddc45b9000831302e405e96db108e413c015869302aa02dc0318189251e0a04306852f0bb6546a140c52f2cae36b20c4c52f2cae358a05ec0b9016e05340158d911f7a139c238402b817202dc0a68699017a00ac6788ced031100ae05b80b9029a1a64349852f017a0a04162802b05ca31347008188850302f405b80b9029a1a645db8cc90313053c02481b90a06062213acfeb09263fb20fecc5303cf3fec1d88ff88227139c2834101817207f47e140b98a5e02f405b81b90202388470886871c3209d405e80b70372040471086871c32018c29181551bbe14bc7028e1d18a602e42a2859d1c3e044c2fe81df251e1f14b744101817a02dc0dc8e111c32040470281e71a7248bc6fc41e7817a02dc0dc81e72dae387a0f3c0bd016e06e47088c0b180e1a6408081e71c32018c0aa8ddf251e573442a41e7829e01240dc84e50313363c187829882ab02f405b83f103ce0c0485e81551ff23f947fe8cf11ff63ef45118fd505820f344af900082ab02f405b83f103ce0c0406e81ad217a06e429781551fd63fbc6718fed0d0e12cc0c48a231f9a32ec7c680a7144e211c7fa8ff2831300c40198ad1029e36820aac0bd016e0c0485e852f03121a4c140849d0a0e50cc2738c631446366c1608154893b0a041f88301092336bc22dd2931f390a0605e80b701ba06b42978049029e2b442ac418983ce0c041f880b7017a3f0c0c4850683cf0c041f880b7017a0c640fe8bb7217a1a1c29784b312be288482985ad0b5e12440f380e705023c9433186b92cb23e2a180c0bd016e06e41f88e210d0e14bc6038c0b060238640f3811284eb37e4b30827483cf1a1c29784b30b5e42f42a2895f03ce43341d943f1817a02dc85e820d0a5e116c1f88fe51ff633ac677814d0a4e3ef47fc82c50d2612746d18a2b12ee072c17283b305b61bb48668fd52cba06ac534449d9fca40ec2af847da7623e4a1f8c45b017a02dc85e852f0a46018c23e8fed1fd6) (ReplayFast.packedGroup 6 0x15c01d81470536055409b900f2d0a3efa09bc155028e04fc02f80570076069c9ea8847109a413c84d81b10a525a148f2910703960b940f687e103ba04dc2af823b2d3a1e8caa585e31f8108ee1ed961105b504de09f814702aa00ec02f805703625a140f687e103ba069c29491e5039633245db867b27aa213c2fc8137098a130c00e861f2bae1abc3d196a32afe5a720f6c05f0076015cb428bf31ef507766638cc30d32083407185750ca23f4c0f6969c836305540a3829b0d3204dc0d88575265609ca0d8c147053604dc0aa805f27aa213c2fc8fc503ba40741628d0f1a16213484d8899034e04fc106823b0c3e3e7c14790432a1e0014123835b06c60d84076841f1fbe1e440d88b0c8477183c0aa829b1f8a212c43390e3108e413c4278899027e04dc02f80570076130c7cf855f051e020c07b81331fbe07b411d81cb0681077616286991506491c2af85670c3e130c2ba4155828e0a6c09f81372c8205540d393d5109a426c0ee901d2d8609ce4cf901483bb04fc0a381372c8205549ea88470d3219ec0ee842f133e1efc1f89017139e13d20eec3190d320fec217969c82ab0a6c34c900f20220fec2178fd8828f04dc02f807b01c602d40a3900d02aa59042a185150a5629747f58c6301b10636af58b4908ca439c9e287f682ab051c02f8137027e40340718cf719f606348078fbf2442215442480e3016a21a47ec8d531f31051e0a3805f27aa211c827813f026e015c071815519fe3404809818d202a14a484191071f820b94b208915254a276c70a8688831b14bc0158687096626cc2a984c282ab017c9ea8847209e4a9c1728597109a426c0d3813f026e077418c9641031a055448a969d0a8e27b42fe880283bb4a9c1729245039607747e1922120325974349901b05b621ec7ee41dda48a072c8299641038e407443d91d31fbd071e92281cb00ae420c7e3887b23a65a720c6d3d5109a426c0d3813f026e038cb2084eb02ab406c8b2879117f246ca09fc13700be05544cf818d027e2a1c78d418d9e2e349c805413f826e267c09f85970b3a3c6209fc05f026e04fc829899f058e14a401d818d014a211c827910705ca214407180a31422269c0e3848f2c7104fe09f815500be015c01d84691f863efc14d84911f8a3dec2f18bf283b7178c80e413f82aa063402f8057041a00ec04f802b05ba0c642ba84a9279e104c427884710962134456904f2092219c84d922120320b1c687900f1e3a0b142e6856725b2033c284859d2c12110454180f3105607740ed86a10c1204fc13989368aeb00ac7f7858d1fe10b7609b899f05b915560158fc31e0a3edc7df8a7f1f890b7602f805700760b74279c4911f7d0b760aa81372c821f7416e4457a02605347f642dd85ba053433a8f1b169640320aac18d00be015c07180a308ae211c827814709e600ac16385292106441c0aa82e5122a071c55e86d117b22b0a279c14708ae211c827813700be038c23481552c8213ae2a1851514b911a609b814708ae211c827805f2442414c163445780be4f5478b8d2718a6402a1f0c3db1fb90d068be92450a5240520f0d5d72271051e4cf813789fa07840a384e500563fbc7f88ce119ba13dc33d8fe51fd612ac02f820d00764f543fe88471096413c27a90e3026d0b7601d8ff31fde3fac7f687992d7d0b1e80a8d271e39078602f84e5016a036494884b90056403c29481e105de3efa0a3c4e501c6051c27e802b18ba3fc20a3c4fd028d078601d91072222215442488e516524f3a0a3c4e500be051c0f092911f32017c94888531f7d07867db88531f19051e36184e5016a0c6462980d905a61a249528fed1f1a19a4aca8341271e5a7493a8ff3058e56ba02fc05f0a06051c1f0805f08ae069496883bb1f6d0696b20899f00c21a6410682ef034a4fac92693c521ce117457d8b0115fe237c57c41a5ac82267c9688fed2ad63fca0a3c3e100be018422b92d11fe10186a98802a80bf13ac1f0868d2516017c16e8d9b034a00ec6c882c10156213c4698d85049636aa02fc2dd00be366c0d283e10d1a13ac01d8d911b6636c416080ab2cba14bc42384e52a36179202fc2dd09e615546cd852909d6083401d81a51b220b0417780ab109e211c456904f131e4d4405d85e517ca2f846d4806100be54bc6c18da50ea611a40f081468aab15541778d908aab0b746cd8d910dee2a3a279c4eb09e60f82275c4571b410b7622b8da107c213ac16e92570d1a0f82275cd9109d62fb45f483e101c602d434682d71b0a0af42aa8db110d20bbc6b1818d250a36b42968625261a51fa2aac68d0aa6574a275c93d07c111060d39574883f552c40643e189d60a6c20f83e108ae36c47f884ff280216146b28441202a157c2a88fff1f8a403c16281a70b2e2c94a3c85cf14e513ae20f84571b5e3fbc27f84ea883f115c20f8daf1fde35942aa8ffd1f86263ca60900c883f115c2ba8da109fa107a2bac67b0076027c2ba858d23e6359430f95570d223efc7de86e9034e211caeb80aa8b1b3edc6708cdd169915d6281857487c3115c27285f107c215d618c85550882590404d8ff307f65a746718bb71151026e361809a8aab1104361809b1fdd110614d8ff10536026a1f0c5f109ca115c01d80e3088213ac14d900f1f8a34446868ff1034e523c16291f3280216142698847109a)) (q (ReplayFast.packedGroup 6 0x3dc02f80e301e2037c2808daa81bf0774294805701be4c7c05d40df83ba03c408c812901ee0b94294805702aa066402f803b01c6028c667831902ba04f400e80291e2e33ec06f813f23d6363209ec9091e2d03c608c85cd03ba14a409480f7063203c40cc803b013e4e6c423884b10a2413c47790e310ce53640bd84ab00c641541a783e305e20bcc09e813b010608842cc859b05d6389c1d188c5111e245c45085830526135c1b18f2e85d7166c2cc813b07c615a42d9918f0752231448b870d0b06191c26b422185e60bc4294806307c612ac04f89050d061a0436984d70442158c2b49062844300ec71380f308820e8c068873b20c104f62e6822100764e6c423904f20aa0bc4477852900c60f8c04f84ab069e4d54175813d089623d427742eb80764e6c42384fd013e213c2fc885117f614b4294831902ba0bac2af85850986187c1af850d0b2a16dc259868d1b5e3d1c6c2435f895614b49b489050cf233043128d6917a24c32175c5cd044200ec9cd884711de14a403183e3013e12ac1a7904f20aa536442688891096219c428852d0332389c07980d105d6110448287770e761a0436989192716135a175d04f20aa0bcc17888ef0a52018c1f184ab29b21734286859b05d6135c2be85832832245c2fe88c507420892175c64709de23d445d835f1071088601d939b108e413c82a82f305e223bc294806307c6027c255834f29b22144a3894110da6191c48285990b36160c487891712320884462417b83ba04a407b805f01c605ec02b86c30a02368a0bdc03b17f604640ee85290d8604a407b819900be038c97881cb0a0214b418c819901c6028c6d18f1302ae04ec2d586e119823b840e4969d171e0aac7fe82cd16a104660ee803b023205ec9cd88471ff606c6480904f0a5206c20bdcff90233077409480f700c60464707900a823300ec97980630a520c640cc805f01c6028c04f939b02fa4bc442788471e32072c2fc904f20aa0b9443f81c92d3a0bac08c936905ba165430f817b003a3632175d2a5253e3e6c30f842085bb19ec166907c83bb00ec16e81dd0a46018c14d82e7a01e05f480a41dd85ba04a414d81dc85bb04a416dc52d1b69095e14d8ffe825303c40158ff104ae03dc078812900764bcc03185230332017c07180a31e223fac9cd817d25e2211c7f681cb209e4154172887f039244ec65b801d20d904a60788da10076095c97980630a4603dc078819900be038c051813b1e22338c7f58157273605f48f288471fda072c827852d0b564154172887f1bea07247f7913b16b204a430585f284af03c47f24221827a15a41af8e2683bb401c77c8ac513d503de14d803b044203dc0ee82571ff24bcc78b425780764e6c5fd8847287e3c4a0eed00f17f63c7207bc257053603dc7ff80631c1e18fc80a40f7844203dc0ee8ff881ef0884177825701e200ec9cd8847209e41547f2879301ed088612b829b00be00ec7e28fbd1f7e0884294806302fa09ce31f8fc084af0a6c078803b0aea095c7e28fc31f7a3efc2948063273605f44278fc10bf2178c7e395d72cf5095e0788575053600ec163803b00c6095cb428e0f04e64052163cfff19de33ac5828ffc84e700ec03182572d0a403c0edd23103b5095e80c900d131e41449cd41dd85de267207bc19900763fecb5e8855109202ac15e8f9281e3446c4268889108e413c05a80f703ba393482a82e501e20364272819901c6095c137c29f2c7e17f47dd425789720abca2540f181e23efc07b80f1097203ac96c41dd81ee3fe42b3847d1ff903de07b80f103ba402c7df852d016a0364123c4e50a85077696c861f03ba4a9494884e52a5e14b47e386051e525ae20eed2d90c3e159c02f92a503cd03de88d884d2136211c82781d7231a111a078d11b108e413c25c802b007603c416380f70ace07748109003203e4bcc3468cc11e4507760eb93551ffd03de88d80f1108e413c25c802b01ee17340eb93551df103de163827301e2446c423904f097200ac01d81dd26aa072c97980f683bb40241238ef881ef017c25c802b2236212c01d819924c20bac1728d0b10ce211c477904f0952038c051809f0a46018ca6c83e31e3a077412b80cb01ee0b6c813897d1fb503de4258867109e234c44c836104de03da0eec2eb05ce342c071809f03ba032c7d682dba27616ac44d41dd9056185c0ee42c784e60bac17384b9005603c4685911b109a2224425884711de413c25481990076027c16282c70a46018c96094d905ba49849d886210c4e0f8c0ee80d105b6135c2c1890f122e244448c88c5126219fc09e8473112208943bc859b0c0e1be489742db85ce342c04f893505b6251444889190b363e9a1f1c75d128d0b762b384b9005603c480742db8cfa19fc9d442c7897200ac0788ffe84e703c488d8847209e12e401590551ffd091e3468cc11e2a2fec80140f1a236211c827898f2d7a2b8c07882c5057a09cc7fe40f1a236211c827935115c65af44c7884f115a091c1398ffd05de1bd4b0d80f084e71a347ca8cc11df5091e571911b108e413cb5e898f109e17e49928ffd1e2618fc7fd423b8de647a20f6d3cf25e2211c0e5904f246a21fa0eec867105e03cc124813d111d06c6300859703ae2f7cad1937a82ab066401d879a828f1c4438f83e3146104fe3888a14826f34cc7ed405f80be) (q (ReplayFast.packedGroup 6 0x576b5e88551092075c42c892b02ba53e49688fea82bb149c15c82bd058205540808f9882ab3e847c2868d2a21051e0198057007620f442a951e827f07b40c18654822718a416e41018b2e1c2206fc13f0202051c6c88113131e215442480de8227040409f81471b22044c6d0803b1aba01446d185e5098e456430f95571b5d051e08081472506368a0a3c101027e36b46d58be90076357436184cb04ea051c6d78d85007a017c1108d72828f36ac2cb809f26d2211c9d98d848227040409f8dad1b56165c0a38daf007e00ec6ae86c3016a044c02f8d73035a05546c8827b1b360b0404783cd1b4605ec6d94155820204fc6d68dab007e017c6b9803b1aba044c2cb81471b5e2fa41494147807e12a45f58be7160a28446c88851029a50246b9410182f2078409f815502ca00cc02b852902023fbc7f68feb2d0a44e42cb817d2d3e25dc7db885114223d2c78882e5186e06b47e681ab134d04060bc81e1027e05540b28147202634140808d0903ba06b406e92a91d51051e01980570d86027cb429139109e211c2fc904f0682072c0a3928f25ea4a0c0ae8f1708723fe4a86921882bb19ec04f967b0dd240047de8f131eaa183c24d823c828f1b0c89c8847209e0d040e5884f0bf214a44bb82e50066015cb42815d1a02402cb3d9017038e3fec2958ea91bb2051c0d841c79a02027c9b4859d1e32051c754417983c205e480982cb1f3505e60f0813f02aa059401980570a5205e47f78ce31fd65a14166817d2d3e3edcb4e8f4b27be3c420bcc1e1014605e42068d0482f304fc0aa81e102ca071c06e805105721b0c05a81fd05d62dec1ed81b504fe05e422f831713120d0c21742eb9f125a720fec2cd1655071e0f081dd0596071a0f0c13f02aa05944ae816503c23edc01980571fda337c29486c31fd605f4b4f8f4b04423c420f0d22110aa2124a7a8f8c82cb00cc02b852900763b9476c81651d9a3b8c0be8eb303c24a3477341e180763b8c27e8ec32c8237dc7754165a4422154424803b29ea3b0a0aac03300ae04fc29486c3007602d40aa8ee51dc605f4b4f8ea502ca3b34b4282ef1dce25dc4348b0282cb00ec019969f1d4a3acc2cb8c47188231147f1868914461e4476981ab2876497c27287dc82ab00cc02b813f02ca0554279852905de25dc15e81c79f3200cc02b83b082ab05940198057027e14a4361815524425a14177885512ee21249e78183057a0b0405a962104f63e120aac13f02ca05542548fbf03fa165c0d681c71f86284442881e0838f015c294803302fa330c66386c3016a09ecb4e81ab279e50ec423884d09ce413c84d8fbd038e05ee307968a82ab05547e04165827e1b0c0b2817b05d6402c68083190aee1a3411092a50d123d7430f874b03424ba42dc863519b10bae80584a9006614a478c81b1032a4acc2ce8847100e2af40dd82f282f705ec1758165027e1b0c952861f06363c5ca2c885511ca36e42e0431ba54a0b4c34680330b2e5a7c17981bb091e56542f68a8b0cce281c78f42f38d1a0b4c35e8791063200cc05a969d0356497c2fe831a85d705ec0b283190aee04fc149c6c3044303740d692a905a61a3495283430d7a2f544c2848f0d1a4f7c2f68761140e34620bdc165027e14a405a81b102f608847ad819f13123f62110c03300ae14a40be818082f7006418c85770a524f3c8f2817b108e075c33c904f1eb631f463f92a728764a9416982e509ce1af494f8f550e96093466c41b1816a4af4a8991e482cb04fc29481650362077433d814d2a2605ea0eec033201a5a7c78d41b1827e059405a80d909ca00cc06e81b1029a06b480685972c820c6cb35901b0bfa05fc51483e0836304fc0b28529020219ec0bd818114aa11c20c0c319016a3d6c0d589892d3905ee25493cf23ca211c0eb84f51eb5059605a80d9097212a4294809f2016404c22b867b1eba4fec9ce81a11e32213c423884d23ca03744c485f911a6224484d81cb1fb6165416e82cd0f46060425d81650b95055629482ef12ee0af47cd413f8baa0a6c09f8ff1202a149c0198057201e0b9cb4f8f611e3a05ec7ef8d1100763ba49ef83db1f8a3e7c1d982bd02a905ee7b08d0f1a1606ac9e7943b109a1394273909b1ffe21ec2958f8f203905560e58a2a822b00cc959884b21c6211c827803b0a4618cc19c81152c3904fe2ea829b0066015c01d8ee9202a149c09f851302aa3c7480782e71ec248640e591e503564f2c7ef4155a02a00ccb4f900e827f405409f901902aa3c74a2c8855109242d47cf4155a01e40542938d0d1a2200ec774803300ae05f47b08dd91d523e7c80e83df144e3f7a09fc03b12ba3ba2078c95d0c8224f206fd4f51b09017e9cd81b1108d00ee941803b01be017c078813f267a017c06f803b1ec104fe0158f5281e300ec06f805f097200ac7b0403b8076037c02f809f027e3d540788f5b27aa3cac423928d1ebe19ec6fb86e91ec6178c7ae413f8076037c02f813d8a523a9c79c40f1816a3d545b48f4a8077037c02f8d73007647cc01580df00be038c7aa8f4b1ec203dc79c829f0a063cac7ad8c350ae619dc56c92d906ea0974583403b81be017c071861f01e200ec79c80610a023d2c96c8f5a8077017c01d812985363d8201dc05f24f600ecb844119a5a23d7a07bd27b011d03c606f805f1ea9037e0ee86c30252) (ReplayFast.packedGroup 6 0x3d2c7f5833d19360be419c9303068a3c442288fec8097000400386c300763b6402591f32806026c28040078002001c294803b053e140cb1f80990bfa04cc04b8ee314c6023a04bc0012c7e17f414f8503013232bcad28161007e0c645dd80491b02052c0a9906d2a26015402f8f5b067a230c0b185911ebd017e01f879a800f000402f80070a060086b35829f195e0c645dd8cb9041a028c19e82f919365a54137400780be083400080210a5200ec05180b51d4a025c06c84e5053e0264acf966b000e082c64440978076311c031803f00020c645dd82d3027e493a02fc0010076017c047cfe307763aca02fc001016a012402f8c7f1dea262479581631eb6572406c884f09ca0a7c836906f0bf20264034811302a6230c7af405f9b020002010c4d30972000418c8bbb00763b7c6788f1300423d5488a81ad029a47b433082891ff90086000803b1dbe3e4c01f80b5041a26240b18ff92dd6017c4278ffb0bf214b42d5811300423ff2003c03b1dce3b0c7718df72a5e3baa000c007000212e401580b50256023c04b8f0501763f044c58f39029e3dec28196491b1e02647e38a8d1f7e289cb4e40bb811e025c78280012dae12e40158fc50a523ce4a358847209e412419f8fbe812f001c31f80010972023c6648bbb0256012404b8f39222a07aca6f4097811e3f0400084b900563f1401f805f1f7d023e0958007000212e4015808f0d1a025c78e8cc1202a3e7c15e94f5108e413c05d8fff12e213e42958f612a8e403a05dc001097200ac960935514ea3d8204bc001097200ac047812b012e40544c581df1ec225c47ff8f9f2d324d5204bc001097200ac047812b000e00fc80793d1109a222404b8fff25e65b5c7b04097a01e25c427c84e11ec254bc7ef81cd04d64072047c001007e001c07b8ae302f253d4423904f26a20af4047820d016a025c789834b2579025e1778529000200fc003812b009203dc571817929ea211c82780bb00aa1a34b5e82bd011e33048058ffb0a065a2c27085fd012e3f6a0bccefd0d1a33047cc805f1f3503de2948007000202d40bc8c7f18f603dc1c98f55108e53441278cfd09c2413c480857d0b2a155c9a8968b0c9a17f42ee8f5d257a163c308876d0bad05e6003868d00020bbc095804912e2053c0bc8f931946327c04782b90582055437b850305322bf46c78bc082f304ac0a782ef0a5253d44238503209e27c4a5f412b800212e4015803b1dd23b3476182bd011e01b69418ede800f04ac0248001007e12e4015807b0076001c6858d111a1a343c7e290192c46523c4278847109a22644448f9f0c524ec44b5855f09ca06947b0817b1ffe01b429581792086099c1428287051a0d6c3a084ed09f652c447a88f702662534459843b06ce22ec236819f03a2087a0d2c049029e490404c810f050a521a0bdc03f291e211c8279355039612e4015884f11a63d8497992c11e3a40548c58ec5130e403c1e58fb11fbd05e6121865913c23c72003c12b000201ec0038fc302f2132ca6886451f8619ec6638cc30a5212e4254809f2bae3dec0759445276225ac427884710a213b42fc88910c3223d435787790a961ce441c417980023ef401f84a92bae05e40bd8f3925e64b047828ec51f8105ee2818cc9177614a4024814f0532592492083d908fe3f1c782823914da07d42fe8c5b1f8105e6000969d1ef6575ca22884f0bf2044c7df4007807e12e4015800702f20b1cb10808e82f3001c6848d0512e214ac12784f91ebe15f45718f1b0a6640349a99012800f0bbc294803f097200ac1628007011e1914a6882c68257000401f803b02fa3b9c6228c41160a3b32003d6db27fa1a12000c00700020594095940105364052095c007000204640b292d102ca00ec094812b02f905960158ff0825716142b6812b0536403c0ed901482bb330478e412ba3e616143a884ff2c4640648068d051a12404c26681a129f24ddc78d884d2036073444489bc82330a6c7e24001800e00ec000811917763f046648fb71d9a3ce429691f30b0a15b47df95191f8619ec8fb8c011e0904661778001000e00ec08c92d11fda3b6466f8ce31e9614b428196d12a5e17f47f98feb0dee11d40d08a91297a3f343e78f10823300ec08c91f30b0a187caab8ee71a0a3424809856d0a5a205c674411999ba33847a58fef0c960b149d994f91f310006003803b0d22046409580012aae0a1430f91f31db2053c281809882573fbca00901282330594b6b8fec800f00ec2e680071f6e3b3427f91f30b0a187c2af8fbf03ce165c6b291631f7a1544095806b02324b447e1411985363f1401d8ecd19922eec04f9369129e366416e8fc72d3a183c2438a6c800f001c0ae8179023205ec094417d85363ba20bdc03b25a2588c6b291f30c3e012c27f96651f3e3ba47ff94f5029e124c42780991e3a22641429487164d04660bc91f30c3e001caab811902f217341be91f30c3e555c0b2867282f305742cb80070076028c05a802b1db23d2c7f889711fca124c50c8f111fde06b413d8cbb0a7105767f5800723e6187c0ae9557201a3d6c0b2c4ff0349057614d900e800f001c14d8ff10b0a157ca67900e800f0574b1196bd10b62584456885512a2212417781d70a4e53e480686f52aae523ca0d91a313021a145e386df0c3e001c39b87c90c2647cc51e8cdd2ab9)))) (q (q (ReplayFast.packedGroup 6 0x4080892f10ba5af4702418f8dee2ec20c3c0011c0a37ac3a28e0c83031a3416b951082f7000471140bf8072558405b88550cf21b72003c00700020a6c71140638c3e43bc19d855f080d001e34480630f6a0b4c0bd8409049a001c6eb87ab0f224a943a5868d1fae14a40008deb1816377c395859d039a02fc312891b2c4a387a0bdc68900c61ed4952874b05a61a347eb8319000233040bd969d1c3e068c2cb86010002302c31e8635249e384466c87071aea4e120bdc00702f300046f5416d8bfe272a031c0011816018c6fa8e1e80c700040038deb1c4a17342cb87c70c220a04b1f8d38800f1a24952874b05a61a347eb86c30002314c0b58e1f00c6001c17289db122a28ba003c597000238942ff8c0b0a5205b415a8029049a28946ef8cd92c8638640e5800716f9018e000805700c6164c69c416d800238941e587850f7a0f6c6ef81df19ae28940b6892882d7314c1699641104619ac9c7415d8cf608ea0a3c1df135a063a08ac597095219ec08a4143895222f402f40f78286003429480f70287167433d85291d1e284400488811e0504fe06e869c827b526c5ef891a8257355495c86be822b4cc49fa40bb8176003407bc0152611037e27384be817707343528a56811f19ec04f825d04b209444158833129e41ac508405f859258c201dc769219e050a010c1af27fe1f2a000c03b0176008400080df00be31646fa405f804202ec0008d7901bd00ee01d808f00be3b8a047c00101be008405d8c5302c2544c07b803300ae023c29492b325e2211c0e6904f18f631fc88382e50d1a4a9416986890c6e5524312909080bf000406f802118a603dc02b808f0a523d6c02f895d1fd502ee07b80210002037c047868d198202ec78288cd1df902ee07b808f017628dc0c381cd10aa212409a9375161e3efa05dc00101be03dc019852d011e14a405d860d022a065495988471092413c824922102d6331c8c88146822b03dc00080df0a5a023c7df8bef1f3103de010800101be023c2948dab01ee3644177868d198236146b194f5057a211c4f1904f039a415405d8a0d1b4503de0008bed004237d406f405f830e017a054c0a9208a506a010c0210002314c06f407789fa267a010c08f000203dc08a8077017600846d5900d29aa3efa05dc08f000204f46b94021811e00040108daf1d3e3f0a010c08f0002008466e8ce11b423edc325939c8043023c33d81a10a52000406f803b013e12a401f9409109e211c42588d3209e224487194d90b2a02ec02b91e52442441ca52813f0396331c2aa82f1231632941e5969d1eee00843d1812a8177023c0008be717d6192c6c8407781ee0454000808f0a52037c03b8d731b5e36ac6d0867b28124fec4278d630bf23b140b181131b0901de18c80f7022a000406f80771fd63d6c80680bb033e544c762969c8177023c33d84a919f233d402b85290002037c2e6809f279e017c427884710a23c5c2fc904f11223b1488381630ece3e6431493b125de1abc2a586190f42169203bc0f7022a0004047852901be01dc7af8f4b0cf64fec77a8ec503023cac0b193cf208a044a03bc05701ee0454000808f0a52037c9ce81a1109e47942fc81cd00ee04fc05d8ce118ae3b140b18113194104fe2098cdc80ef023c9ce8529034247940e681cb109a222442788d30002037c29680b51a12341478d8fef01ba16acb3e8ec501b2058c272944b03fa27cc80d860b00ed02ee047867b0a524e744238001034247940e6884b11ce213c2fc831901ee045406f809f016a04fcb4e8989059e3c4425488910176187c77e833b059641aa05dc67b1dfa02ec16586292762182c5d085bb0d5d04fe0478529273a211c827910705e206848f281d503a207340e5884b21c6213c46985f90066015c00080df007600843d182cd02560f2c8c58f1102263bf2095c403080a11ac19188bb0106227412e85fa822b000404785290076357476c8c4518823acc7718ee700ae00cc2549409034219ec3258e8f109e3b3475285f903da058c0898ec281ef000416d80de81773c5c78f8df71df9025e86c89bc811f0a6c04792831ffd023e07b80bb016a025c7f8808f16d23f1204bc00101be025c05d803325e63c742d58d1100763ba4686852d022a15bc2b6865c822b00ec774805180a213f426240f7807603dc774816512ba406207bc097017600cc97984e70002037c29184ab1a16027c8078f1d28120684660885125d2564c92d93150cf224142b08565139902ee0008db0812f00046d88d0b0002037c296803b0066025c7748d0f1ec2059485e860d1e3a403c95988490a82139427881470a463ffa04bc00101be3d84306968b012d026e16287a30bd617242b084bb0aca1abc923867f0cfa24cc30440979a16000406f803b1dd2343c7b08fff217a3c7408a900e811f139c26782c50641012e816867080430b349be82dc800f53fc080400180020c645dd803b000e01847748d1100923e7c01e802123e61614a01856f0ada3ffc8c3804a80430004003806100763ba40479019016a05940a680d91ec21394010408f8002001c03084d31ffe1a3401d8ee91f3e00f4025c04b1b023d82025d00f00c6148c173833902b9001e02580011b02012c0248001000e1b0c18c8bbb01460a7c281906d179258fc04c855d2cd632bc02a80691fca17f40998153052a) (q (ReplayFast.packedGroup 6 0xf9c3e9404380ee001c0dc8043009e553c58a84fd22d23b9c7ee8f9d133e1a5478d83610082404c2af81468087001c0dc80770ae602ec77389b100863c6c0d793f3102a3f72021c007037201dc05d8ee71fde010c4d893f31fba3e741b091f5028e13944cf90128177271c0034077800e0a6c0808077017616742cb8f1d0042405205dc007037205f414d80bb1f8a4e247cf8fdf1a6a488c0b240bb800e0a6c05d8db127e6001c0dc817d05363f7c08a804f09fa45a44cf8f1d07e6405208ac007037205f414d8fdf02ca34d47cf40bb800e06e40be829b298e4754a4e96490a060ae40c181bd1e3a40741f8899f0df23b5480a951502c901de003810127e6040403b80bb022a04a42948007013e366ca6382332c920ae47ea83f111a904a6003915527e63e1208ac0bb00ee001c080859d0b2e04548aa922110aa216c4a888ad12c21ab415c80b1037a3e1205dc077000e04048db894f209e488405d81290b3a165c08ac115293a00846d64129a36e253c82792210a52001c0dc809f26ce4da4094855f0ae656246fe4129825236846d1804f223104a611985851fc904566b196d71e3102ee003809f02da36149b4949d0b3a3bf203bc67b0a52001c08081b9013e01dc05d969d0f463b0c94181a91f26314c2558f9b0b2e04542878f8d0abe050a05dd3891ef501de0038101017601dcb4e9389162a3eda03bc101017619ec294800703721a6404f83e70f4604a40bc855f0ae6057c85c8377094e060c0bd850f0b3a165c03b8f1882f712ac51c836100d905e633d8529000e04040dc8179032e050c76c92831fca314c2558d5b1fd905e6788814389fa1a52094c00722d206bc02780b105a23eda05dc67b0a52001c0dc809f01765a743d18d35028638242cb859d29ae00847724101800e04a40bc8f4b02f6040479c8eb3186a3cac69a88c11e861674798417b9e5605e47a581290a52001c04f9367004e167461a94eb1de905e60bc92831ea905e60bc8f5d000e013c6c6861f1e5604a433d809f0dd2253c83993391e7105e600384fd0d2a157c0278d8d0c3e3cac094852d0bc6488c7b18f390f3236648aa89551ae6426c8ea965f2c6905b66c282331f2504060dc96b51e7102ee9f98006816f17fc2ec408faad2001a02fc91b129e3664aa892e0800f001c14d8001180e38847118c0b0cf604046f5805f1c3e023c69c89fb016e03dc09e8dd11c22377c70683df1d51023e000805f1c3e165c08080071c420a6c711808f1c220df42ae8e1914323812047c0010a0604046f5805f1c3e001c14d8e231c4219ec6058c070952084427a8e0512360a7ca4d918d1c1a0cf46e8405f8002017c708852d0a1602ec04785e31c4902ee0008c0b180e3aa2047c001020237ac0038e210536388c379808f1a7237440ab813b1545023e296800100be384428581011bd6001c14d8e230a52388433d8c0b180e47cc2c2861f0abe023c71286051b3234944aa8ddf213616ac9a582972312060c70692070be9023e000805f0bc6384202fc001020237ac0b68dd1030e05e42b0800102da374425481011bd6001c14d8e230a52388433d8c091bf201140bd82f1017634e402b80f71bbe16ac9e58e0d0f460b2402f894f12a6255482790e311a245f4a6c81cb171e0f2c202840306ba084c24b808f04c502ee2818001000e388414d8e23095214a433d809f017622444a78e9d2a5e389205dc00102da374405d8e051816301c2ce8ddf2cfa06320bdc00102da37440038e210536388c0bc80bb1c0a18a40808deb0a52302c603817b0b2a16742d98ddf279659f47068773192a215427291071a72063614f8cb882f700040038e210536388c25485290cf6027c448894f11c63a7484b94571c4902ee00081011bd6001c14d8e230a52388433d82ef177e02ec0bd4179800205b46e881011bd605e40c3c1a3031605ee7068ec51bbd05e6000816d1ba2001c14d8e231c4237e44608b910b2a167470693cb1bbd05b600080070536388c710856702da23046fc416d800204046f580070536388c710852d02da1bcc712860b2c7e34e49a184e5290105b600084b901c615cc25481011bd6001c14d8e231c4219ec29487b3033a3014604816d1c4a1e647dc8a8482db166c2cc856701c6182c5da8b810b6a07245428bb907ce10643138621084a2e9446b8bad087a0f4a080cc53000205b470884a9000e0a6c7118e210cf6387c27a894f020205e469c41018002040470c8e1f000e0a6c7118e210cf605b470884a909ea238c27395ca8203000470f80070536388c71084f72c8204020bcd6491c4a3a746fc416d8002001c710829b00ee05b427e854682db183c0008e1f1c46040671287c70de60632003c29b0002001c702817b020213942818d6d1a71040600080070202387c296817b1c0a0bbca97853f133e38942fe8deb08ea52f431f8dde820300040bd80071c0a0bbc6058179020206045118e2502da377a0bcc0070002381400081791c4a04042cb817b2c9234e49108855229e061c70880011c1a18f449e895d04fa157c5228dd0830f05ec910885721c6040430780012d16386483c8df882f304042cb817b00021f1c2ff81790dee38343ce880b134626848a7904f1202488466b8d391bbe27b42e1837b1ba105e600380011c090406003817b030e00040c08e2502f2075c0bd8529000e) (ReplayFast.packedGroup 6 0x3be045808f24fa000c7df40bf8006403a05ec08f0116271c0018f5a811f000c806408b8006000470e407782562e62030c0031f31015e02b82f5027613943ee9302808704ec07940138d320c6410687bf09461e048df8830800f3b448ea40038086001c00180132d6a0a6c7e280611b62134ca7593f11ffe3c747ef81cd13ce0db480a96af203901860218003000e004cb5a829b1f8a08340308f1d0366037403b901927e24aa47ef820308da293c3d18b2109b2405203bc0070026000c14d806128423c72030c003000e004cb5a829b1f8a010c6868d1100c23f7c4f390150a5a01dc226901880ef000c14d8d0d1a22010c00980072d6a3f140308fdf13ce40547cf86371d52059424693650bfa176a030c00727e2004e14d80128057553c01540138026000c02180071dd236c44fd90150a5a018403b8fc50a8649f4272934302c901de001804313f6405402b813b1f3e0a3c131883d10761a3443c904f19824be478e40618086004c0018db100ae3ba409d8f9f000e40640308fc5051e098c41e883b011621e444988e5209e564497c81651e3a013c3fc8d1a80c3000c02180131b623ba409d820d02ae001c911857302ca159c54f40138006010c106800723aa004c03b808f02c6018472094071f3e3ba40b28d352031023e0039569000e000c8ea801300ee0464b328fdf1dd23e7c021820d038640645278d35202a05945648cc080ef06dc14d8f1c8027001c0928003008616740be896704ad000e021820d000e01dc0b080032d6a004c8ea96ed0385004e03b804301ee004c003807702c2010c10680032d6a426477389b110c636ba009c00700ee0584021820d00062fdc99d92db05be007c763868d0d122f8c15a4003808601dc0e6818b0b3a058429486c3041a001c05a80f713ca023c0018cc519923f0c6c88057146e3e0c984843f10aa3b3406583cb229e0134aa1969d04d63f1c34682d908121b0413f86bd049a0c5c3c887b10f560e0ca31872b2a5a18940878fc10abe18042e5400380ee010c00380bf0006279c0098ca3193e28ec7cd40138086000c0038077031614a42ce81cd13ca26f49a8885510f2492405f80ef10b622b4177808f02c2371c1478be917da28ec05e4003800e010c03b818b0a5216740e689e5137a4d4442a8879249202fc07781670006004c06594c90796224c04781610d86083405a8d9b1f0a3b4c7f0828f10a60134272872d2a5e0b64360827f0c3e08141ff8bc304ca2e5c1948b9481df550c0c08eea817f01dc2ce8043039a4d4442a88792492023c07b80071dce36bc0a193f11fb9023e29480770b3a010c0e6818b13ca03dc0b08007017e4d444de885510f24924047901b1dce4fc42bf96af202502fe003804300ee03dcab48fc280ef040405f8f0500ee001ca1080bf0202041c0778d90820f023c03b40ef8086040405f8ecd1e0a01dc4fd8272817f01dc021820d000e5ad4a03927d02ae15cc07780bf1d8636147c6813b0e1e2a7a077c573008608340ab8ea51ac63c4409d94d7153d02fe03b80072d6a49f42b9940705be0404358969d013e02fc6d091bb1ab902fe00382df24fa5ad402180ef0276299c62392831dbe139c05f8df51dc903be0218057000e5ad416f86b1013e4b6c0c1820d280e055c99a8a9b1532097c1fe836115422a9c77286b31981027ea5c836f076a0d1a03bc101008608340038115013e3e747e196b50d623b9c03b969d06c204f40778157152a2a6c1bb81071d5d04f63618043041a325c003409f8d86010c1068007013e3dec35881630f46325c00396b51d86010c1068d8502ae27ec6018f9b154e5abc3df409f800e027c9d5969c813f04f404f85ab0a5a19ec021800707ce068c0a3813f0c6e46240af413f8f460f9c0758fb71a6a2e44766855f009a06cc09f415f8cf6010c106800709fa013c6648cc50d2a131c2af92070c3e3b3453581d2828f0b24a758ecd1a6a3edc27f87492c69027e33d8043000e027c7e093ab06025a746c8957109a63ef209ec67b0086001c358969d028e04f400396b51dca34d49118fec828f010c00396b500ee14b491196af028e3bac76c82471a25051e16487a31a6a0d847f98d072bc104560808043041a001c77e8f051e365ad484c8ea51e22535cac888c111d6165c2fc8f191d3a5abc78f41018086001c08081151dfa3c6c5df91551e1652646b141158202001c08a814327563f748aa8f848287488442d88ad05de010c5df8f9d02530a3c6e341158202010c00393ab022a36bc5df8d9a822b001c9d5810105de010ca6394eb0572049408a846d0e8a2efc8098f9d1dce33041b082a915ee1d8c57d411582020bbc02180071fba1c6c37a8a192852165c38196af1fb504060038101022a0c643618043000e02d4a1088690d1a55a46cd8cc10e8a36b208ad5691ac5040608082ef00860c643618007244236ec147885b027622b46e381151e16550c7524115816a50844348ed28203010c0038efd28421a34ab48ec3198236144fd8f9a817716a43c384b280ef068c0ce8ed28087010c7958043000e01dc7af8c7b18fe02ec51d8f5c8177010c00380771ebe553c7a585970176508475993ab1e860b64346872d0d7a187c3c88a5a8177165c021800700ee3d7caa78f4b008a3bd405d8f4305c2550c7598c350322516c824866c8177010c00380771ebe))) (q (ReplayFast.packedGroup 6 0x4de931891b123e4124007886726220a2401a82ce80435ad49d39098802f005c010804f22d208ea010c23b002e06bc05882d1002e06bc05882b9004206e4015809f026e0a6c0e6836d04420b4c14782fd0c5212a42928597069504de0f58021005604dc537802b0ace009c18b41378ace06a469a8273068205e200bc259026e06e4108802b002e06cc09b828d1a6a07aa09bc1b30056005c09b859d0cf608f411c96b509520b1c0d881910ace56445c388e30f32585411f96af03b50a369f9969c836700ac00b8137051a06cc58a92231f650a3611e96b5213106ce01587a30b3a19ec2bd82b9009e13f46c686950c3e157c3ee835c826f0a3477a837b27120a0414b8d3524460a4a00bc6f5005604dc0d9836f057e005c3d1836706f616740cb8377047206e4110437b9dea06e41674367805604dc0d986f506de005c8db8953112a219c04f837b05260a24027828f0ff1005e15f86f5013e09ac0fe828f009e13f46c6861f002e0d9a1bdc02b0322167415f86f50f4607ac1bbc4fd1da90dbe140826704be065c2ce84fd08a506ce01581b3047606e410841b38ace009c12c4137a7e608ea07bc4e506dd027e9a781b309fe027c0d980f70dea13fc856861f298e0ae482f8955213604dc11d41bf8142411a0d9d4c705721b0c03d867b00ae06cc1bb81eb037e08448fe922711d61bd42fc86af0f463ecc6c58c96837f531c15c96ed042219ec91386f5011d06ce03d805723aa134c0df81b32d6a07ac13a82030602023c25485212bd90dde12c862903d503de03d805709fe42b430f86950abe47540c194c705720ddc82f89552136498c05f84ff01ed0dde1068e41011d04de8ea8183298e0ae40518b15133e52742e99649026e1e8c76a859d0b2e09fa1b7c4fd06dd0db61b681b086df07ac2c0825886db06e412b43678cf6097c0fa82bf22d2267c82f829717fa3f6a1b1c03700ba11b441f808686bf531c0be40158322275a007c015001e57d21aed1c90b850d2e0089672868f06c48c68178868724945ce43418b2e37f207ac3610336010415d828f0276098c07a82610f86002c420808284c704ec44b88990f86210c691800904c50cfe300878b039e29c219dd3691075000600089c4867300043c64323800227da190c00113050c6e0008782862f00043ac43018002392a17ac0011ca10bce0008d4e85e300046a842ef800230c20f2c00103c90bae0008e7a85cf00046a142dd8002307a16dc0011c790b4e0008e3e859f000471642c7800238ba14dc0011c650a660008e34852f0004723429380023922146c0011c890a260008d3c850f000460842818002390a13fc0011c9d09ee0008e8284f3000471c427580023a32139c0011cc909be0008d4a84d700046a24267800239a212fc0011ccd09760008d4084b300047364257800238c2128c0011835093e0008c1c849b000469f423f8002398a11ec0011ca908ee0008e5c8473000472c42338002370a110c0011c6d08460008e3a8417000474b420380023a020fec0011cfd07d60008e5683db000472f41eb80023a120f3c0011d1507860008d4683bf000473b41dd800239f20edc0011cc1075e0008d4c83ab000474441d380023a6a0e8c0011cb507360008d3a838f000473941b18002394a0cfc0011ce906360008e6a830f0004737417d800235220bdc0011d0d05e60008e7082db00045e541658002309a0afc0011829051e0008c3282870004614413f8002305a09ec001185504ae0008c188253000461241198002308a08ac36b206609e2083c6f106ae472c1eb41018046006c08440ef8a7607ec9de8dc0819f15842b28838808700949584035806a010a05fc0011d2502a616280a8817b000474a40b580023a6204fd081011f000473c408b804a32c2030d5590a6201cc95a8979141e13dca34812d0b1e570c81687150ede58da02bcdab2b6600ae0008e9080070a94017400180ae00ac14d80030002022c807809f201614a4296808f074e3efc77196af244601848088feb0de618a411f81630d625bb478b8dab030a0734994813b2c3231b2047c00300560a6c807808f017a36aa047c003011e02fc7ec408f813e00ac14d8003201e0bbc37a852900ae402c04582c308aa468c0478ff9114a072c0e6904f1e2e441c9cf81251b55015e05a805700560a6c001900f017b45547cc405780ae000400183a6816b015c0018001074e015c045802b0536000c0dc80b523aa134c0df8ff9201e3d6c22a8fd8816b000c6d5405780ae027e14d8003000202d42e9900e80af022c10680bd00ae0a6c0018c971b55015e05e808b013e00d402b818323b902f614d8003201e00ac0018fbf0dea5af4177885b115a468c7ec80bd22aa018205ec0bf0116027c0018d9305de02f464840bfa932022a047c46d011d02f60678a58813f000c771408f80560bbc9cb402b8056023c04580032ad236aa015c08f011600ac05e8061000602fc04f81011dc604ec0778dbb1f7d040605e809f2ac2216c45680bf011e022c03080030002550c1d38fd905de04a2077c061006e023c04592db0306015a04fc0bf01de02f4106807b011e022c030800300023fac80580f709ca214c7df83a705be3b8c0ab813b13f21ac47ec809f2db903de296854281df02f4047808b00c2000c07782ef1b76488409d885b115a04a477195431fb1) (q (ReplayFast.packedGroup 6 0x4ad4096837e836729346d541afadc605f20cdc48b037605240c6860f048106362458531037605241b5810d020242a406294532bf5061e0f085310186006ca4b41858c4a5c2a0bdd2af02f905b629881fb1f2e330415680c682d714c42d581fb135104f6188911f018e00940379439281a081a020c7d90402010207ad4f9213a5892073cdd903d5036607385310a5e04f40b680d901ea05ac05a40f58a62000411985970a56145405a8275011e59240be8259252607ac49e911d12ba157c3c884410421036629880e7016a039c298852f027a03640bd8233017a03d4b24817c81eb0614298808f0a5614c407a8274830b14bc298820a82f714bc29880bd001e082a06cc20b016a5904272817b046603640ba417b801e02f20bac4fd03d505b6298813f8a5a02fa07ac2c50dea19ec04e803301e904f6298852d017e14c4300823a826f165c9b44131a4fe23ac47488990f86274207bc4e7252103d6258916e81cf14b42ff8531017d027e2308336802f005c3458001013e14c425985af0fa5027e34587230e421c641708a1e80ef14ec3d4404fa75a1f7c020c461018d005e34680410c4a005c000917505c24abc35e87b50c21010600085310966005600a8017800214c425982d920ea0ad47018175016100560008531293e55ec0db801b0b62030c2f095408003010400b86870a5e01dc00a84b7009e271c00081f51fb609ec0fe8079848e4d32027c0170a5e1a1c25980150b5a01040718641009e005c2978687096600542d685af286655a4264911900f218e2000c0170a5e1a1c25980150b5e01dc00082df20a615149db80e7101e207461786e68003010404f819b002e1a1c00a84b700ee55a4071800104e60b9c19181dd05d6077c09d918d0ace106a000c09f00ee55a40208001035e09bc0c3828f06c2098c39880048003027c23680410336005c3438015096e271cab4800104ba05e413383470276180486b4001813e01dcab4804101c603d40f08731000103d615d804106c211b400b852f0d0e12cc00a85ad0b5e12dca1995690ace03d40b681d721de1b9204fc9c70475005603b80170a5e1a1c259804101c600546298548802b01dcab4804101c60054106809f0e5a4b6c30f92b901ee0974140817904e6097c09d864881ef083410280e301ee066c1b08b71026e2d4c0984137841a055a07bc20d040a3ecc13582971fb60a3c09d8185039e11dc1b8832916e5027e03b804101c6070a00ac72d002e14bc00a851728dd005600b946f0c3e01dc00b852f0082038c3c886b7130a44040e1958f002901de00b804101c60b848ba93b7210a1e4430f809f00ee03dc00a4077813e005c17090850c3e4edc3db86870a5e12cc0208077026e04f437e861b0dce177caa0413d850e085409e4137802e0b8484293b70a5e280c32d8542813f005c17093b70f6e42148ba852f0d0e12cca1984b7218e4a6c30d8a0280ef01dc07b817a80ef005c02080e300ee3bfc0f54077813e010403b80f7802e0b8431e9084813f005c17090850c3e4edc3c8868722ea14bc25985952ad20104126826f033a275c31e81e0802b07b400a823880ef0a4c19f81d4802f005c10540418082084200bc07705be5ad4a03933b24fa4b6c018801f03061a344e3868905620ad417c8be3198205d467e8017039a088416382db05a609e430085970365005e346807725b64cec00f82df056a1a2415882f917c6330420c8791254a187c0c1927d002e07f413d95dd1fb5005e03b927d254a187c344879125b64cec00f82df0d1a0ad420c82b105f22f8c660809f138e060ca038361002e03dc0e981d703b604ec79040f780ee4a9430f86890f224b6c0c195dd0055027e133825f030e3e940bc4077813e023c03b868d026e4eaca1090bb002e0b6435d863b0c6a03dc09f828f159e0aec101413f849e095c66c818d2682061a07bc68d05b21b0c83a92e280ef04dc9d59421138e1a3485d809f002e023c16c81f5027e0b1c35d863b0c6a4ae466c80f703620744147836109ce01dc3348b9e802b3bd42ce80148367139c9c241af84f60aec0c341378d1a0b6405780b120ea271c02682b50386106435e4015858e005477a40f783ea0aec0d8409f85b20d7a020c2d9006f01340574017aa9e07aa000c267051e08840fe80010576098c002400f8cf600ac00b8259001e1bd415f80f7013e00dc1478535035e417c09b894f12a625544ac890321c6225484d88af224600141328335001609142398467010604ec10e813900820e944588165117506be30f8629215a07aa04fc09f02f904de1478037057e1bd49b9905e8083172c2e295330a0a22c436b88ba80430104147813b26be00d2007c08f2d6a04dc00792230441003e09b8017041a003c01081ea801f003c09b922303f9003e00b809f0056096409b81af027606741648361001e06ccb57922303ce341cb3d41b3a4460752007d49b1236247c00788671a4506be91181e0826f5ad412c80170056027c3148137039a34d410a826b0d620a2209bc259002e00ac09b86b1035e067409d85671a6a564435488e91fc2426cb5792631fb506be09b86b104b218a402296b5005619ec14c87a3059257e4273928304f104de12c86292d6a005c0158137042a084209bd6b5002e00ac167819d2d6a096400b802b013e0b3c09d85670d5204dc13f96af05e9) (ReplayFast.packedGroup 6 0x189407881ea82f74a4c5b4808e82ef4a0c13a415d895211b430085252ba2221c4458885229e21e435288ad1202589421595e907de1b54363833082a3082c00780010179041e083817c82274ad4288903e820f057469c8dab02f636140898177035e0784b2380ab109e17e46d09325020e0aba089c177035e0784b2380ab1096239c4238da10952027410281fd1b2a35f4afa95911ab2041e1028dad0402165c00a81af03c236840bb811302a20b140558847209236c41ab869306221bc40e68d730c02075c6b183db036a03749588975041e007c7b881f9020d075e1888693039e10ac95b9141079604cc95882b3003e25ba0e6c53d062a0c4c0cd41af82ee4cf4100817b1b620b140a884fd0986131430f80311b3a417a0bdc05702260f9c0d08d6b02f606bc6b94113802a044a0d9c3110a62031c0f48a7a82a3057469c805702a206846b581ab1ae605ec0be81af93822e9c1ed8bdc82f7015c0d08d731ad6060c0e689a50b4207a401194ee82a308040a8817b058a015c6b982050abe29346d6417b840235cc2af8015196608820a8c0151b5e080416281af0cf6015c04e81511b42157c0bd80ab108e213484d81b30b2e1ba42e285e529ca05f20d9c2c50dea19ec8928799040a075c6df85311bb106be0d98db082a306cc6d880151b5e06bc0a882010abe009c02b8205044a36220a8c55f0402009c0a8815d1a6e015c0d38d56839b057411981a703990546100855f004e09740d785310306015c25c81a11ad635cc4e085a103d2479c038806f018e054422c871d073908962cb85250cf60274254803f0bce57d4287885111c602ac35384c0836708e46b981af044a157c0d982051b5908e64af817d062a081499e90a90fb623f2112c1fd002a591c6598d968443081400a8dbd149a36da102c15d1a72081427e8da109ca59140bb4205aa5e05dc6298d7303fa36cc6d592311b2108066c881fd802a07f46d74061990201820fec15d1a7205f4b71908b1b4107d634581e683db06ec561408b811641c20a2c6010289079e29884b283a70b5cab141af82ba34e20c9c48b0cc658120aec19321ee05746c8419382ba0b9c83d81d2822736ac0898dae82bb057402b41878622447c349841126c105760ae80171b5d057608983690632028c0ae41138226366a0aecda11a7236440ae8177802a36ba0aecdab02fa14c40898d9b27e236146ae82bf0c5247f42b388eb004e17e46d8924727e61e3c18886931b6624fc09e411382fa5b8c0be815d1b22061c69c81ab059a36840f080ab109e10742fc8db102260c6a0aec1871a720f9c0be853102ee05720c3c3e702fa061c49185f9032636448db964f1b61064e87b817c830f05f429881870bfa15120aec15d0965061e0be897f030e358c0d195671ae5061e0be87a312fe171c6b1859702da36b20bbc17702f700f46c2417783561e8c1618679224a1bd43498db082bb05f428d815d02f605dcadc82b682f7079c0aecd9b002a36bc0be82e5062236c48db894f12aa240c84d818702f636b40ae949b1b663a8c6b941879b3600546d7817d062236c48db89552136253c481867b05ca14c40608579030e36b4b40949b0c8a35cc27181e91b462dd46b1418782fa14c42f0854482f700546d7817d05f636441888db10dea0b946d58c531ae605ec6cd8bbd236d05ee0be82fb1b22146c6608d631b56314c6b980151b5e061c69c923102f636ca0c3c17d05f636441888db1002a36bc1b4818727e236143ea802682f700546d7817d05f636441888db118a635cc162940f109e17e482f817b0bc636820bdc0151b5e18a46c2401582fa1a3400a82d703ea56ea00ac68d02fa14c425981ed002a05ec69c82d920ea110a0bdc1af1b4205f40f682fb1b220c446d8801505ca366c1608193007e02ac42788ad02f635c46d9417b9b3605f40f682fb1b220b0400a8193035e368401f80ab109a222442788ad1ac60b94346853109663a8c6b98d851b8e07f42d3817a83fb36440be8ea31ae6366c1608193007e02ac42688891ac614c42598bed17d207f487785a902f705ec6d685fd2ba107f66c88bed17d209a46cd817d1d4635cc2368d850582064c01f80ab109e234c05185310966381c31785b11b561e44a97946109ca5ada0fac1af05ae1a345f68be91b4207d43908a1e83eb005c69c81811b660b5c00a8d6302fa0bec6c883111b620c343468531096616543ec81f50b4e36b46d587c7146a17fc6b58d7318ce2de4aef81bb1ab907d616b868d17da2fa450f401582fa1a3429884b30b5e16b400a868d02fa33046d68dab05f6364469c81f5035e3a8cb818da11b6627646cd41f58d1a05f42988dab1a7235cc0d08cc11b5a180425985ad0b5e16545f68be91b0a00f492f879121de09f20f6c68d02fa14c425981e702ee56e41a841e782fa14c406340d391fa0c44aea82d72afa127c8d380251ded00ee14880d30075078601f8a6483bf12a442588e7108e00cc04e85212c7648aa0eec03909ce2ddc26a91cf097a12fc138929883b71d0c3dc41d989ce16020a2c1a10b2e159c2b285610952027451993cf109e211c42688ad11a61ba41fa88890d021c3441c883710ea263424e87a7044a088cae882c1022e07641ea850708020ebc991828f0289074e0e9800f05e1075625986250b5247aa0e9c00105e50746039897928d2))))) (q (q (q (ReplayFast.packedGroup 6 0x5a9c9e58320817301440f5803f18a602fc0478119017a017c04e810722de211c42588ef11ce4a0c13a922b0a3e037c8e187270dd21584219405f858a023a028c005013a003411d80bd011e314c16280bf0b2e01444b884ff0b0a47cc13a855f0c3e12ac28f915f2ce602d4b2e820a80a3314c05f808f058a00340839139109e21342fc909b00a202d49238ce725c10146005852f0972039a002c005017a023c0f59231058a02d400680510bc6157c08d4005811e03c405e923103424f3c426909b000a080ca4d805f250609d405c80d7ac7e041a05cc17b04b1001691880b503424f3c42788990bf212e4002810700161a4c12c817d04ea035c05c4005801a0a84281800d0092050c09480a304b24c9431493b10416157c2978693000a0a1407e8029048642544ee814b288608c41ce40fd80920c3c8ed9423061603fc07e811e800b028c821800504860d6c18794b11145046e52680be81b305141a1400d80560364006852d2b61003606c8c5302ae0844006857303d608ec2b38a3f020d003699e800c81b3046c01580d9023a07ac10880bf04ea159c2cb8125011e21141198001017a599408384e70256248411d93f3040504960ba81790ace069cb538258823700ac06c811d03d6084405f812502be046c0bcd07b0465046e2b395790235057e2cb82110ace132c00081e10465049601580bf0b2e084408e81eb01b2023c092815f02eb02f400087e30465057e108857303d6159c4af80b50df22cca092c02b017e165c108811d03d6036411d86012d4a27fc11981251e81036601580bf023a08440f5859702ea08cc0af820b0a4a05e42fe80d90a8905e60d3809d0bed05d6000815f83d6082c05e8567001e08cc0d3822482a313940fe411d823a02fa0a3c2c520bd0476aac8275267a0472095c02b04220ce443b9579060208cc00080bd14964eac101411d895600ac1058211001647cc08e863d017904760078233013a57d443e411b83ae02f2078c2c5057a071a06bc64f187101f61c88385071a0e641cb829501310036015800b84b2082c0788151046637dc005815101e2003403e8233011e111402f92d280fb05d4006807d00bf017c05f407dad5202fa02fc60b0169002e006820b01e219ec0a88233020e00cc04e916f058a1bd4895912d109e211c425879f0f2e1e642fc88ad1132438c43386ab047e017c992912329e20a3c311832f05da035c03e8261001643ec04183ab023a083c11088bb123223d42cc811a823b45bc42788ad0dea53c4147884b21c600cc04183ab21f60b1419782ed0cf617e4355862311324c9489687990f2e1e7c423912b013a11ec10088dd0b3223e408dd36909d101f601983a100fa068410788bb044222c448c8ef30ac6034401a40d785de051c2f182dc80fb0e8423d88dd11b222d4779807d05de314c0af407d911a51cc91b405f81e2082c37a815104660b1433d810722de213c2fc86ab006644b43cc800d04a2017c310807c81ab1bd433d94f70662090436c88d9277101f60bc819f0bc6099a02fc20b02a20034119810701e20b1433d86f522de213c423812b115a08fc2fc86ab109a22244258033225a214404e811b0b324da402f833506620a4417681b111ce1e7c019809d034201f408e80d70a9a0354436888d120e220c31881e529e612f208ec599095a20bc1248861111e250409c8631043e158408e854e80fb1664004805900fa161c8c785bb0a9d017e0a8823301e2041c8b78847041619ec08d809d0b324da400682c50dea213c09588ad047e17e4355884b21c600cc896879f10a208e40d0846708e6017c18f823d120e217c1078245001216642c3854f0ac218c2122c599095a00cc04e8083105608742a6947a80bf12b416286f522de213c456823f0cf617e43558961006644b43cf8847013a0cbc120893b0c621584ac9807f048e017c4a2894b10be09144624247895a26644cd885f111a091606a882a8483250c884805e847f0ba4145832e8237082c0a8800d0466041c07882c50cf61bd48b7884f108e04ac2fc86ab109a222442590e312c222b4019912d0f2e1e7c41c88d711f6246449d899b1292017c17682e912e608e4019809d034208f419a8631052212a4436813900b2046c10f423d863e088211cc00d036305e462981b0844311cc436820f827253b202fc6f50cf615ac198832f0a4258aa006c0f10416017c0a882330cf6041c8b7809d0a4a21442f381eb01e2082c02f86f502a208cc162867b020e45bc42785f90d56187c04e8847263a12b400684af0a4a258436b884b21c622644568033225a1e643cb879f225613f4261855f149a0964100c033224653c4147883901060cbc46c83ab05da11ea02fc20b01e2054411981070402088412c82cb041e165c019809d09fa017c94180b504ea59049b48d5f0475083e0b281190b2e19ec019809d0de602d427e964104764e6c0d08601149a211c92f855f26d24c743cf879700a212bc00684ad1072083c108405f8f8e1e643f085cd0cf613f402f874f2639088610081ea841f4a54102c8f509d10806292867b013a179c428939d011e075e0a6823a81e302f407881510466075c27e895d127a157c108957703fb17f406c853e83c309d410895212d15075e0a88233020e05dc0d7c25902fb05ec0f540f1817e02f40bb81510466041c12c817b0d1a) (ReplayFast.packedGroup 6 0x1394a2581352c8251a44bc9019203615f40e58525016d018655b80611529022e02a93cc80d3000487b800100d214c40458e2080d301a409f8143800214c425a413f80d204fc24a800102830bec14e8344827f00040348319176e14c4507911721ee302a09ac41d000101a600085310a8a04d4305800100d25b8c09f804b1bd6377c7088e1d1c4a367c48f88e72b95003e0008531009613dc007413f800214c4025932109ca003c6ba4135826a01a470f4135800214c402585cd026a01cc4bc89e9025a13dca34413580d2386409a80691c3904d60008069026a02842e68531009637ac17d841d20e2031c711802500de411c10395831c1904d6034804b1bbd04761c3931281e300cc1a140e5800201c43384069a1ee0002030c21d1561012e0008531023604745078319176e03940258d09090a03c48c0404b80020c645db811d00d214c408d80e501e2283c990810721ee0bec83880251e1a5a740308135027e0b34a4a884d2136526c67d804a827f0c645db8c0b009504d618c8bb71a02012a095ce191ff600cc30095448253183c08c4125904e592c8ce411f8f3a1e647ee411d800201a42988545165a184208dc00100de07dc0614119a55e000207fc5ff1eb903f600085af03e903c60008531060607e406340e5a156000205ec1ab017902fe33493a2817b00cc5204061800214c418c8bb7264202f40308f5f1a125b8cab385a103d25a4c5d38fef28963884011801b00de031c7738bc506062f4c0724061817e000405e806906323d74b718f4b00c211146f596b50d6240dc759406180025b8c18c8bb7264213946bd854700c2184205fc0010a622cb205ec0011eb64034ab396e31c3a05347f540a5800214ec2a18001017e01c40ff8503020e13f476c803918a6055c27b8edf1886311c6228c411d66139405e866b0cbe199477180f10d8614740038dc51ba2035454a80a51572564c5548abb028204e4426873d0ac209c498389392136252c3ca88c51dd610ec8ce40bd8a06041c27e8ed90072314c0ab84f71dbe3acc27285cd01e214740038dc51ba2035454a8abf014a4ba4ac981410272211c42588ef21c602f48e740f19dc6314c7748521016a3a940038dc5014216746e88a53014a1b1442340bf800232a475294ab039614ec06281ff0a06041c27e8ed918a6055c27b8edf1886311c75984e50b9a3b8c003859d0316374406a9137152a4ba4ac98135050a0ebc09c88f1017a2afc17d90331d9a0f0463b40bd8e7a01743b5890d12f613545bb825a800f00040c3800121ee5abc000801701fa14ec00380ad016242e400d82d50ae652ac06287bf055216fc2f081e6800f0004629800702ae041c00b80fd0a76060c0e1836905aa15cc057801b295603140e582e501b202fc05e8475137a222c45680f1065a0ccc07f831d0df226c2078c28f01e23e4c7c693411d8503fe65f86f5016503f602b800101e214ec629854309ca13f47ad8ee31ff240347cc8d871fd503c600084f724e1039e2a188110a8903668088eeb1f42406c78f96171fe502fe7ad8f5f1e563d8c7b08f4b0ff602fc74e40d598a601d40e040bf929e254c82488e726b23b647f592511e2102f60008fbf1d9a3edc075821502da3c1205ccaa3153a0cac54b40b582da000204dc00126424bea047c03f18a630d425e88ed10a2564c1c9887300d20a0a03ecb5b16ce085c5b140758002314c7cb8d7f11c101ae162810280d300040fd853b241d017e00080a30a7607ec629805f241e003202fc00118a650740838f5b0b5607ec02f8f5f0d1a079a02fc0010a76314c2e6805f1e7245bca1a8b1f109e139427385f9115a25847aa807309be52d482d8f610c8a0b948db967b01aa506a02fc06900010146000941d020e00e40fd8c5300a2001461a94b310ca462c7a195e503060f2c6e6884f11a6017c79c8069888a25e42738f5480bf000462980a90ef63d840b58f6280a300046298c352ab637aa015c0010056314c77a853b0b9a00cc250859d0156213c423884d0bf2412484d80751ebe31ec63e8f3918fe014427284e7116e026c7aa8f631e8601cc26f84dd0c16194c32685890b162094240912080a3314c01984a10156212c4738f5f007b425c795402b800214ec6298f5f088a13942738f55001f07442a3400d9ac237aa005cfb5089100166298f5a8003002cb32820b00561734002800b0a06003402481770996050c000963f20da3604ad2829f00d201ac308840f0ede230a000c00b00f6015c0158005000208cc007803f003205dc34c8165011e00f43f0964901b208ea01ec08f001601ec02b802b0b9a003c0028001046602d43e386f713b2080c16b825917aa0af45d1402b801604fcad8400f800a00344ae81ea8017041c002800d12ba05dc00081af046500160158005046602f412c800d037208ecb5a808f001e082cb3281070a5e050c094804d27e21a4c2ac820309b609d491781eb1b1a5a8c0ea80bf257a3c3a002c005250609d401e810700162da499e81ea807b001405e81292506050c0068d812c7e569414f8503047617f403e833d1972068412c8305081e080c17c803d0b220d1418084512d6500160028051017a017c05c823a80bf017c006823b011e07ac12c862901ce0c040ca8a7919261744427855f09ca22640d240e7801a053c0f5804901ba06b481d8ad10abe)) (q (ReplayFast.packedGroup 6 0x6fe1228cf0835b026c7f841a58a421b120c5c68d03a609f40f38e0d0f2216548a2417582ea37bc15f8de2830f0ef40e3416b84da0a040cc81ea81ef4a0c03c404f82da013c34b878903cd036e01180db04e901e608c80f70bfa01e207bc1f509ce06b203cc18b00f20464a7580f702d6061c30583a70b2e16741014187831601e49f8804d015e06e40f6811902d616540f382ab2d3a05b40e886110d6a02ec0d28baf04bd02ee05d804082d707b40c58079009a02bc15c90b303064fc4b4e94eb037203dc0fa8039002e061c30583a7035a07e405b81e102d606fc0fd418783ea12e412f827f030e03ac0f1418783ea07bc1008d67030d07b6072818a834b43cc50241938bbe17a42f780c68317051407bc079034a083407b8167034a07c400081e1050605b42a181a50252097c629809f176e07c40c5969d03da085411282771efe1c140a4819283db0694094825f032a062cb4e816b0f8e07b20c5ca27031507b6629812902da027c0f64283834a02740fa84b9176e06b40b381f103f6139c2cb827b0b820a0c47181cd26d205aa0d2c1ad051a059c0fa8019035a139c04e816d053e5a740d593cf2b264ba4423884b109a187c871909b0c6602dc09c81a504be456c0fc962506921ba214fc1ad016e07d427381a125d2187c0e9428d82ce02dc0fa84e703424ba413dc1f5097203aa03cc07903c907de9ce884d2136211c04e87ad0dd106960d0939d109a426c3ca884711de0174273887b12ae1c9c2688613142d03de0fc8c53016d01e60b381f504f603dc03c84e7051901e607b827b03ea05b403c81a481ef09ec0d680e303ea03dc9a0817503ee001e05a800684f7314c0fc81ad053e08e40fa816d09ce09ec4e9910104bd0a7e0fa81ad01ee0512146c1f524fe23a484d918d016d09ee071827b03520a320fac09b03e90a7634681e685371494b394299957e43b4556429783aa388a069c0d31e110a560528ee480032e9c000418d831a0002027c04f000104f609e80008083010400042938f4a00020f3c1e70001066e0cd8000839b0734000404380860002007c00f22a106ce000800f0365034e069800080ef01dc00040ef81de000208ac11500010a261938000850f003caeb4283801e3cd2140c00f12c509fe00782f684f7003c5304279801e21aa13bc53d000109d64f4800084e7003c3c040eb801e03aa11bc00f046d09c60078ebe84df3bdc000426d801e372a135c00f220909a60078f4484cf4f9c0004265a1020002131c5a100010986a45800084bf003c7e3425dac9e000212dc00f2b2d0486090800084b314dc0004257a3ce0002129d2b500010946a55800083ff07fc000424f9d420002126cca9000109261838000848f51a4000424599020002121d11f0001090688b8000847f472c000423da0b6000211dd14b000108e6ab38000846750140004231801e53f2112c315000108864bc8000842f003c8a9421586260002108c8fd0001082e4708000840f003c88140c5818a0002064c0c90001080e0078f0680e301c4000406f80de0002100c00f1f9107ee0078fc283f3003c7e041f7801e3cf20fac00f1f6d07c60078cc883df003c7e541eb801e3b3a0f4c00f1d5907960078ecc83c3003c78241d786120002060c0c100010756188800083a3003c25141c7801e12920d8c00f05c506be1868000835b003c7de41a5801e3cda0cfc00f0545019e03380008317003c7bd4187801e3df2063c0c70001030e061800082fb40fc000417b83f600020bcc1ef000105de0f8800082eb003c6f2416d8a620002039c073000105ae0078fc482cf003c7df4165ab6600020b1c2b92b82002a0afcf1f1ec640441b98e24829b40cc0004145801e38120a1c00f09461c0c48e41098002040408495e30185002e007800a82830f1c6244113800214c4089413f800201c413b903e813f0004231809f018d04d61cd8395040d03960c3800081971ccc09d8a4d1dc902de0078f388153469c0004069801e10d43858436801b003c006404b80020b149e7884d1112213c45685f9108e12a404e852520be1bd405483f5112218843138c650b3e11b43ab400f800242ac000804b06322edc2988a0f0286003c034814d0136338c88b84950281012e00096e3000201a4007908b1fd63d2c000804b23e23f92025c0012642041c034939d108e003c04e804b1e2216749b481351fe1026eb718000801f000400796e31fdd003e806800100d20c642bb80a3009602dc2988a0f0136003c0e28d0901ca032c1ce826d05fd032e00083190aee14c404d804b00d202dc072813f0146003c0e2829d18e1026e05b8f5e801f000400781330a6202dc04d804b00d2128418c85772642041c9ce8847109a3c6c684904921361674072813f1562084c10e816724122924aaa80cb07d6157c085969d021a006cb6c413f8002012c78d859d1a124c840838069141e00cc9f38485073a406c244860514523f72072c0010a6201bc838400f816e3d7c0008069016e4c84083939d1096438c319800f1ff9026e000804b00d212840519321020e02cc0e0809a816f000418c857701ca02dc24a84830a62283c684911681cb012c78d40b7816e314c80980010a62283c0a1820d063215dc25c80691fc6342488b83870336058c17d90711f3a289c80d829d01c902de0008c53097201a4990825308ae) (q (ReplayFast.packedGroup 6 0x1cc62984a90062026c0b681b9008a02740eb802b00a2404c0fd900d1a123e742cb80010482052415e8f1b070e066c0ca81b31fba29e480c83cd108e406c824931d0c1e07bc1308679039605a41e58125001d01460dc820d00760142039c0770952022c039808f008a02340dc823901ca0afc9f980d50cf61bd4013905f244e535c4a79615052903567748d351fbd023e314808d8116314c7cd8df90b2e06e411c80e50e1e3b0c77e93f31f3e06446fe8f8480e701dc045803f011a098c039806722de212c473808f0c523e4c651922b00021c3a047c26300ce45bc42785f900e60b1406a8076811b01dc04582c502da02340e580c30442019c8b7884f0bf2023c06ad2c3248e1394b209058811f05b404681cb0186015401f84a9013a01dc045806722de211c1a788ef04420b1462986291dfa3e6c7c984e72386147c9e98b7513225242046c07701160b1401f808d2c5a02ac4239049011e18a477e92511d85023e01f807701160b14046962d0156213c2fc8699013634742e88147248e1394774965d01b1023603b808b011a065404786291df9023e03b81ab032a12a4162809d0d32314c018809b1e3231647858597039a0a6c78e408d80ee022c162803f0156213c2fc8051011a4b0c92384e50a8e183c9419058811b00fc03b808b058a02ac42380a3013a12a431490490d32314c018809b1dfa3e6c651859d02d257d41e58f9f039a0592028c20900a1022e34c809b02da03dc03380c304c6078407581cb248607940dc8051008a139414381950ba101de02b8077008a039411c80f718a63e64805900f1e2e1494ad3407780ee25ac7cc407780ae139c02fd2831ff10146024814f012500ee022800501ee08940b68129013e084401d82b905820af40aa8f9f2ad63e6a01dc16d0252027c10892830d1a075ca2292c31096187c871827d03a61c4c28b8c6b0f7a195c347874304c6022c337402b835e05dc0634005808a001401d805f0c7e0142002cc5301ee0e4c426909b24f600c42fe800518fe023428e8ef5005632ac03b86870f220612046cc530c1603dc1c980051ec617f4426909b02da3d8437b80bb016a3bd46558f6301ee0e4c42788ad16921fa4a788f2a80f73d549498f2a80a3314c0288f5e8077314c07b927b1dea0e4c42588e721c6211c47790490b9a08cc272943509ee023c7ad95131eaa038c015859d00ba18cc8e7869900760772018c07b0306026c09181110062099427281ed19ee00e4ac984bd008a23a408c909b0bfa02342e28cd30b3a06dc62a408d86aa2c441a98b0707d20fb458c8b37046a20740e24031822201ec03385190062011c02480d5011a011467b8c7b068633fa046c16d00ce030c28c811100f6026c0918229044e151c046813082230914088806700921462088c09b048a048c5db8381071e0d4c1ac8111190a043c026804503da327c949928319d90446122807b037206ec629804519ee327c67f8cd3144e04a468a407b8136048c5db8723071a0e04394835302da0444629807b0372095c8ef810d0b62006c0248133053a030c083822d0456151c63b84e5040604c410385bd229a2b6a103cd1f181a25ac6534131976e2ccc0988ad880f7026c0918381071e0d4c1228ab3040e01ec0748c42848b2f340f6420780ce14640888263008e4b5a088c381071e0d641a9809b024604440ac8207188603a43fd8bcd033a3392074cb0701d22a7a103c381071e0d641a9812302220564559945d179a30fa088c10d0222321402441d780e2075c0be4203976e2ffcab28c9883df099c24c8240838b0e041c581c6834b03dc56b8a9d051e300a0d1c20d136215cc0ab80b3153d054e03381530225063e21381b083170f1c6424175876e041a0a2d27b02e904c61958b18808b37e40228e21013638440b68145180e302c0988209018a067c4d58027052d04c60228e21013638440a29283245e3862062c16d00ce0312022c13103a60112098cdf9028a005414781311c4601146038c0b03021a340f782d71c4a079c37b8a1f0d7a169cadf8e1f0f8e2e6c33482648263034c022ce0d1c3a05140c78deb034611b412e8e23008a02d4b5781c51c4a074437b8b7e808b387404d8e111bf20114706818f1bd6068c34681e70b2a099427281190bfa4e1412e8e23028a11b409882bb02da036c3088197051e4dac30f928304fa062c70c881d1236080c4dc81a4832f019c02480030189063e0988e0d1c3a05b40a28c0b18a6000409481191c3e09746ef8e25013e388c0cb86f708de1f1c0c78207171904c670681451bf20aec70e809b1c22374400a828f026208962728264842f08240cfc0670092030c062815b812a37b4049407b80f6056a029c07b00a5055e03d8156820f01ec0cf40938126041a04ac095020d0246048810681330264083414b8296041a0a9c153020d023604681068413140c083414f829e041a023c047020d0126024810680cf019c08341dda52607720fbc1a103ed066e1c4819a828708340a14203851e0d8a073c16d01cd04561a9811483930a240e440f5834203d2100cd211ebd036e06e80da817702ec3eb41938a5a064a0a0c761028104f6289813c808314b402041f1841207d20b2c1d5042d024e0338092812b019c04a409180ce024200ac165002907be0d7957c83db026c66f41eb813633820f1c09b19c5) (ReplayFast.packedGroup 6 0x25c07b814500760af41628fab146a3c0201dc0412b5a03da017c0410016007c07482b90292003404b816d0fc207046e2803b00a2019c129806908ba00ba028c041001a025c3f080f7000a11d403a403b80820ae40a4800d012e05b43f087d7005f31a40388178803f03a40eb804105720524006809702da1f84075800b049e0f6c14981af0fae01a40da801f056a146c0179199018500be02080eb00160f6c15c81d701d2093c0d787e1029205b414987d7001a025c03481b5003e0ad404d80c102de00bc02982090c2240f200fc04100160f9c006809702da1f84012801f0186072c01d80ef00a201c41df809101ee05146fd808914120384147813b1b9103be020800d02c60dd4503403b823600ec0b183b72cde59a2075c041001a0ae405d40978572026c0008097176602ee34686bc812f026c00081f5002e4fcc0f887af1f2102260d08097279d003605d80410572026c0b687e103ae003405780b1002e006c023804d01121efc061825301ee001c9d581cb185a047408380eb1dea3d7c15f8f271e5a003c75540eb81ee11d40d2400d808a010404780e9008202ec14e859501d600340d08b0f02cd03ae01f80bb0f22010400680eb057a42947cc40eb81ee005205dc0410fc2000405d80e9808a07d4020809b057a3e3205dcc53057208e405881bd02a1027e028803b077e0262038c3c100a10106020809f00e208d408c4071813e0104038823b045e0462038c09b017615cc04f80410002078c07489ab1566000404d8dcf1c2600c40b683790352098c08d8e0b00e22a02074c09b008200047f5809b0082314c00080bb029e3fb476c85970bfe427c3ce87991f9a0b5c7f740bb813e053c02087e102da099c134811904ce08d411782370202030a04fc0bb0082314c0b687e1013e2ebc0208c530fc205b404f80bb000207d4132866b01d21dd4570832b164103a63f08c5302da027c3ba87ff0fca2c8a05dc0410002053c018809b02da1f8405d87610e86443483b83c501d23e041c1838503ea1efc0c6842d04920de463b40e982da0b542ad40bb80821f840b68c530326281a020c14f02da1f84074804105aa03bc05d80eb0a2e1ef43a18a0681d703bc3f080bb023203ac07b8baf04ca1dd4335818506561ffc57040eb82da019c07580c281df1f843088118808303a40a787e1008203bc30880ff02d203dc0868b1a81ff180c07f86031eb504363f0827308de3d0a077c0ef021a06c40b6806701860a742f080d6821b026c3f080f7123a050c002827081df082c0778146808303a40a78187032201040868195033603a48e080f68337026c0028f4a832b03dc04d86f9030a11d40028f50830b1f8459087e501762c8a086c2d7029d01060c2809b0fc210b42148041221a0434854874d053a076a020c7e1030e281c20b877f008106460b680670186035c075c5e101d603120c3c18503221f84308809b02da07cc0c38743221a43cc83b842d082e0e1c086810104ea5a842b8419182da1f8404f4185830a1f840b68191028e105402187d6832306140b687e1013e082c6e28190832754944fa80c68323026c2b98ab11566096c23a87fa830b026c2b987e1030a10b421481910c22173410582951b8a51745588ac32b0e1fbc55f419181361f840c8825b0ff611d40f98ab11636443410d8a9c8323026c2b98b3916321fd459841858fc206143088187830e2c8c59087e71635061e0c38b4f10022d0a0c3c7e90fea2d020c2c147041637140bccac315621fa456040e9829e05b43f0823104ce0744028803b04d2108c1e083bf02ee05e407487e10c22023407b8a092b420a3c3018f2a81d3026c2b987e10c2222e4ad085bf0c061fec0748eb482f31f840a7817702da01441e081d1084608c41058c6902f2001c6e241798fc2053c118816d00a20f041df817704ce09a408087ed02da030c0be85e114a105de05d81768083010c020417782da027a0b4c7e10c22035a0b2c135033e37120aac1d104d606dc5c4415182da1efc635868d0d1d053e0a8814f15e905460b687e1013e02ee0b680bb032604620a7caef0fca1fac3f98af315e2206c57440758a5a01d40e0814315620f9c028803b076a0f045548aad21be2afa0a4c0a9004a090a021c0430485051e62981c8811310940e84087810e022402e89fc827b026c7f7413189ca4a847c641259e5616047b0412382760a52085c64d04b101be011801b00de3dc4642810a8223026c7a540eb8552079a073c13f020d023e047962301ed038607b8325153a0f041da8aa521be2a6a06ccaed1532087457440d5806205b410b408f84120992046c0490121022e04d8ed880e704f4784405184ce071a01dc267030d00ae11c81b902da019c0628047018602bc0bc82a5055200bc07081e6801f30ec0a893e8800300040398c5302da003c01580670186098c0e58015202640347738f1b0bfe4fa2015c001001e00ac039820d00a200ec8064051841a014401d8ee680a301442fe811880a3159c629816d00a2030c13181cb27d23c6c78c8597282a01de00b804480a3089402a801b01ee49fc950960d11d6011446982392c02092c785402b80e608346298f9d1f323e6c76185ff0056019c01dc017007500ae0b680c304c6072c9f48efc801f0004039820d001e04a400a8eeb202200ec07382391e3d003e094901a8003)))) (q (q (ReplayFast.packedGroup 6 0x1fc7f38ed719b622ec9a2840b116215a41b2405b841e021c02d808280d7002c04d8a670009016e02e805b00c3336c45d8204809f001c04d8e1080973fbc0c08fcc807f563461e401d8f2e21ba003c00b000a03dc236801703ae001c00e93ab041a05b416a80af0036030c08e810704a630b404d846504ca02e42728a6718064d94059401d802e03dc04d8fdd04ca13947e693651f09002e002820d00160044026400b802a026c00e8bb3001626ac035825a8017003400e800b07ce018404d857302da019c0618005041a2cd41d68b33065205ac55981c102e20584588843d14be11e200ec061007e05b403380c504a600b4232801d03aa49da00ec01d02da0484002820d02b20ee401f806704a6030c6168161018a04cc2fe8061013615cc0e5804f166a2c1c575800d0e6a0a9c0d883e7162201d421e804b079d01d600683e7073e001423383cf0e8e232a027c9ab0ee2015a00ec00d00c2026c2b9803f02da019c06181cb018a0014106801d0382371413a8a9515562acc55f8ddb025a0a9c0d889ab04b6515455a8aaf07ce119c4bd883500ae231c1b983ce803b00340b08061013615cc01f80c5000a075400e82a9055a013c5758a9915e22b9c57a825b28aa10f43be846d2a5625ea00ec00500ea007454c82191555007603a80c5054e0824049801d2cd605fa03ac16d00ce0244061406182da019c06180c5005a00c404d8005041a11941ba8075011201ec15481b100c22064afd81c1012305cc0f34061818a00b40b6806701860014106803100ea119404881c11b8a0182048c1d70ec205b403380c300621dbc11f4089805a05b403380c3018a0dd4044881901ad02260058005041a1194afd8163038101ee2b98005041a11945728aeb04b611b454c80d9043203b440c8aab18e63b4a03ac2550281012e46d892c807f019c016809b000a083423280070c1607fc12681c11b8a01842b9815915660f0c63b825a805b0014139803f009600b2039c00d1c52375480b918d123e239c6ff80152b2238aa025c00d007e01a4254800504be09cc0258dd51dda001c16a8017202e3b2477780e50b2e0afc3148ef1135e0a6a025c03f0096001c022404b801a001412f803f027609cc0b6820d008a0b5405793ab03ae006c13a83870242041c54c8325228500fe00680050096405c051803f00ce094412681cb052a0034106815e807f0034034800504be012c03994091096219c87181a1007e119c2368473052a159c09d8075006a0c949af4075801a097ca04884b10ce438c0d0803f2b1a159c68e813b004200d47138009019a1cfc0418365051622c468b88ba80e70034808404b801a01a4002825f00ea01ec8118eed1a5234b40cc8073204a015c33d813b1c9a012c8024073801a3bb40cc81d500e6031203dc00d2d4a3baa03ac00d00d200fc12f800504e61a6400c807b2d4a502430085970686312c423884d1466159484d80d300ea3bc43bb8681019e263424e407b80d200140068eed033201cc02b4075801a0274254918d263a3bc2039c00d04be4f3c425886721c63bb47d4813b0042291c25d956480d30034034407180023fca034c09b1fe500160028051801a000404d81291fe5003e2cb856301a203e2002c0b7000a05b404d805100d2011400b93f105aa001c03980af2756075c00d8ef504ea030c1c381cb020e01c403a8f65001e3ada03ac0a10b4601d40078f671e5a584c7b440759d723aacb098eba80e302847a68f511d623c9c7a78f530b3a19ec928828f057e14944408a01120901a60888051016e4a0c03d403d81364a0c6bb803c80a3005404d8f4b04120142029c1d51ec101467af8f2b00a200fc25480b724f602740628067006205b431481d500ae3474029905f129e2564afa8851015612841268c83033e3ada029c03102da32340cf8eba80a30014016c0450023011ca4b4005816e00b47a1811904ba044400880051eba00b47a1811904ba044400885fd1eb63d840228393109e22642fc927b0b2e46dc05e8f5f0f220fdc13e861f0d963caa008c0170022014c034800d00a2265c7b54069801a3dd43058f6e80a700347b9860b1ed901462fe91b712aa426c4bf8ef5016a3d72008cf61095214947ad8f5f1e56165caf7828f00220bf2016cf4300ce005404d805100ae090c01680d5191631d4646803f0dea52a2016c01500a2028c0d88f43002a014402b81ab014600b4ab9405182da011402380af015a01340cb80fb0412024a026c047015a070c020c06702da030c0628047015e02b41548173096500ee1c48399020d00be9ce884b11ce03c40198561252607dc06f401f815e0134003400d8082003404b82b902da1f8400f80af0162005c00d8047009a030c07b800702aa00bc0db817104021ebc1398b21023e0fe47c3402f8fc2010400680970572007c058816d015e006c061804d000e05540be81c3023a00bc1ba8431055a0f740f3869f0b6100be00f8041057202bc026800702da006c061800d012e1f84058815502ee2eba00fc041001a0ae405d80e90082007c0178045050e07ea017c16d00ce030c0e58041001a025c0a28dfb0112011200fc04101ee56b402080e9003e00ec0ff800d012e03dc0a28dfb0c0a11d4017800b006205b415e8089058a463c0e58cb51e0204cc06180c7029a2d2c011801b06d6457201dc041001a) (q (ReplayFast.packedGroup 6 0x3af202cc00d1ba90156001821e809f00347ba404b80060cb201dc00d1eb100e60068e1a806f00348004035801a3cca019c09b1f1900be0068dfe805b00347d04029801a323a010c003156100660b680c28017026c0068e16801300346074007800e017c0068007000a0144004900109ee5a2c01082468013002c002800700a203dc0048029051e3cac0058005000e014407b89691096239c004802905220a3c1458285109a22244288019095200cc01684bf2926158401784f71f2500be001800d0c3e068404e854703fa19dc8c78223103e20644098117163a2eac5d4875b089e16dc30a88bb120a259436786fa805b000c272808103fa463a004c005001203da014c00302da00c402880f712d2212c47380291eaa068442788ad065a0b940df884d1112438c051802d0396032400d802500aa43ec272952f1ff604ac09781cf0f223c4c07e806304f900b600180511eaa068411181fd0c0213947fd89ef0c7e3c4a014c00301ee25a442788ad065a0b9411e84f7048e15e414e400b8136001c9418fe480130b0415e81811f09001e006809b000e04a40384007801a132c03c805d095600cc04e8005000e00249ce8847109623bc1a790e311ce002c27392930c66077406f922b02721d7c39e802f0ed2244c493862d0c26534c7cf8fa112b63e6a005c00302da026c018939d109a426c4448847034202740f1800b1fda18043749627044619e43c881cf09661ae44dd8f108017003404d8ff3099601e402e81312a5d002604d84cb00f201746bb92a11e55001e04d84cb00f23fac9498f98800b001459784cb00f2116c09e400581363fbc806809b008a0014b578007000203dc07281a327e253ac7ee8b932032404c0ae8f1a800f00047af4005801a406a001c465000e002c004800300090076014810925924b1a00bc0490296054a002c0d5002a0f92001c009000e001407b846d0006005c0a4801d1fba00dc0228f8915de1bd47ef401d84ca02fc14e4017800604fc0ba8005041a002c00480070062026c00e801704ca0a74346803b020e19a433186b90c3a0f0c3d8874d25365b9200ec005000e002407b846d000604fc0ba80e301363f740d882651f0a0394272866b26ca019437a8fd080070074002820d001603dc02c804f08ca1fc4003816d007202e410e821904262b6c63b83c90c16030406d802d006a0414001402d801a001400580f708da007423287f100b2013c01c80b9054e2b5410e8adb08ce001c07190ed005a206402d4039801a001410680f708da001c071816d024232140c583b9005a43b401a401d801203dc147801c8013002c0048181009500d601a80f680130034002803907ce002c00380e3041a04fc083876f06d60f0c03690ed1536087410c821300120a640358ac680db00e409f81070786001c1b5800507ce002c071820d154a087410c821300122afc566806b8c1606d408e4065801a2d148768b0a8097026c01c804b000a03dc233847308ca1fc402c804f054e0194145828f06562c4c1a6806b017204e410c8ca1031221b446483d080d7003401c80f700ca0cac23280050fe2016402782a9054a0f9c00380e302da08340908115031601ac5854065801a1194002803901ee1fc402c804f05520a9c15283e7000e038c0b6820d15aa019405c8121022a062c569806ba1da00b2032c03900b2013c00280f708ce001c0718465043231dc213842d15a6016e5098ae080b303dc192832915b9013e89480f6809700ec3214039800e026c06a801504121d94656403595a60cac585402d81ee2b7c1958b44803b475c002400b801a001c002827327e2002c712801d1f410086825829c803b003404d8ff304be035494992832001002e0068d1880132cfc584800d21d9001e003800b005a026c002820d08ca15cc0ab801d0b9a182c0528123008a0664004807d16aa05ec0e04009800a0024003801d008a002c0528e4d005a182c018809b08ca096c2b3846d1fb23fe427b810b048e09642c4858b0ca6209200ec0050016026c2b980090072001c022801d0042096c08182c5014e212c87180350c66017c01fc09b04b60b1401c80a71096438c01a86330ace01b201ac13b0e66048c6228c41005e01b2010c005041a008413c80b3058a032a010c005041a055c5b58021000a40347718167058a2c7c350819908da2d7c5b68b55085a3f62010c039000a50240d0834310960a540fc90e310ce03cc195935e803b0024005802d000a007407b846d004206047694021841a03dc4b4884b10ce438c0d085672d4a00847cd401d800a00b400e846d02cd00760c08fd88013026c0028009005a07d4236804a80134a0c004400f81363faa004c00f03ea013c1628005001600cc053884b21c601ac04d820d000e37a4239846d08ce219c01f805b00120214147801d1dae0334205803509d21d04a9388f6803b003c0fa804f058a00140058033014e212c871806b013608340038de908e611b42338867007e016c004808509ca00b404580650039003e04d8ed901363fac0f5800b03ea013c16280050066029c42590e3109a01ac04d820d000e37a4239846d08ce219c01f805b00120214145805909ca211c016886d001e0076a978060801f426c04e80f10c021ba40078569003a19f448c406181363fb202cc09b00c100260fa828b051e00fc004805d00b2) (ReplayFast.packedGroup 5 0x274008c0012d5e011400580030026001402380af054a00ac0208127010d003686c80748013000c00a4001805a002c001800503aa00bc03480010046027c008800900920034038805900e6067412681c1004100360018009009200bc00682bd005204cc04c82850036003403b8024805f000c02b40298006003415e8069000200a4027805b0ace009c00a806a8053007c01281a121b20152004c00b0026000c00d801f00d2000400680a5012a024c014800900ca0a1409982bd0342012c45580548023000c0088047009a02b4057809301f6025a012d44500d1008e0018208803f072c009401b85ca002a00cc00500fd004e00280188017000c062400580ce000e01180692506008c01b802300064a0c03c92930059000e011928300f20014001802f001648bc01c4003804a0834011928300f2017c002801305aa4eac9f8801f015e006c0438387010209ac0738002804b0114072802500464a0c03c8005000200ec01a81d9009d00960348023a50601e402f80050d320174072804522de2134444803d041a0684021806300da03c4300855f007e021403a8133039609bc011801b004a01bc087818f015101b69418079000a3fec9178f9a80c7256c02e404380ba00f4021895b00c1010e941806300f20014072804522de213c4568847058a027402f80f50dd21a6c03d8032807b4a0c03c80050d3201740728045058a00f40f181110c1e085404480a10ede01b441481b3082e010a01ed28300f200148b7884b11ce000401e405dad5e029c094826509ca0014941807900be01740929365268e3e4c7cf8f9b1d861bd433d93f1139255c47c2405da50601e4002805f035a018c03080330dea01742cb967513920cea053d28300f2001402f80a7008a02748b78847016212a427380b2814f01149418079000a45bc423809d00be029c058c1ad00c604dc03040a7a50601e4002916f1096239c162805f0952000484b94352586158405980a7016206847b040b3a50601e4002916f108e027402f8fff2bea3fea058c00100be017420980a71ec2405468781f6814f4a0c03c800522de213c2fc805f0cf6077ca0d405f80be001400784e7099601e49b28f9880ef428c0254007850a012a002c005000e01da00ec16d0039027e0b6809e806300c40b681648137026c5d940a58062056a050c16d006207ba001c0030349025e0b68196812305b408d408b81361fea044c03104ed021e0b68274810b000c8c7400d801a097a041c09b04b502060b6812080ff05b4129407d8136332a03dc00329e101d6001822280e300346f8406d80062ba2035c00d1ee501960068d2e80c7026c7f2405b801a))) (q (ReplayFast.packedGroup 3 0x26d406e8017022602349ee801c801f003c028801103420442006c01f00220144003801503ea006c0308033022218040068a788037003c00ac02f003e004400193cf109a2224423801500ea17f406b4015800e002400a8051001612a47ae8f5f2bea014a009c0910001001e05a80018002004c00180210012004410496412a5e04d401880d5004a001c041802304f6324a003c0230032004c000801b0042000c00882092c8254bc0188025279e213c4568c2d000e0262012c0190026000400180090036008400882092c8254bc6168099050a04d406a807d006207d404d80770155008e0088009011d00860518010802b) (q (ReplayFast.packedGroup 1 0x60c01781a1000631fc000400380220024028800b001a00bc0d381a1001e022c0f48eab1d72009c0ea8eba8003000400980050006014400c80070092) (ReplayFast.packedGroup 0 0x88051001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36649 : (runProg 6 (evenMask 217) (s36649,get4 s36649 0) p36649).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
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
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6671 := (m.poolC false [45, 63] [58] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h38 h44 h72 h82 h85 h102 h104 h108 h110 h116 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s36649 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3280,(R (R Z7781 u44 44) u108 108),(R u1 Z3 1)⟩,⟨Z770,Z4255,Z770,Z770⟩,⟨Z1521,Z6064,Z1521,Z1521⟩,⟨Z2439,Z6971,Z2439,Z2439⟩⟩,⟨⟨Z161,Z3449,Z161,Z161⟩,⟨(R u91 Z980 91),Z4704,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1636,(R Z6325 u110 110),Z1636,Z1636⟩,⟨(R u37 Z2712 37),(R (R Z7121 u44 44) u108 108),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z498,Z3666,Z498,Z498⟩,⟨Z1181,(R (R Z4824 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u116 Z1860 116),(R (R Z6636 u44 44) u108 108),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z2885 u40 40) u52 52),(R Z7317 u82 82),(R (R Z2885 u40 40) u52 52),(R (R Z2885 u40 40) u52 52)⟩⟩,⟨⟨(R Z670 u69 69),Z3861,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1378 91),(R Z5161 u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2188,(R Z6796 u82 82),Z2188,Z2188⟩,⟨(R u121 Z3136 121),(R Z7512 u82 82),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z3311 u120 120),(R Z7840 u110 110),(R u65 Z23 65)⟩,⟨(R Z799 u8 8),Z4372,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1540,Z6134,Z1540,Z1540⟩,⟨Z2547,(R (R Z7019 u44 44) u108 108),Z2547,Z2547⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3512,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u116 Z1035 116),(R (R Z4745 u8 8) u72 72),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1655,(R (R (R Z6375 u44 44) u82 82) u108 108),Z1655,Z1655⟩,⟨Z2764,Z7177,Z2764,Z2764⟩⟩,⟨⟨(R u91 Z544 91),Z3746,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1208,(R (R Z4857 u8 8) u72 72),Z1208,Z1208⟩,⟨(R u37 Z1970 37),(R Z6663 u110 110),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2940 121),(R Z7385 u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z686,Z3887,Z686,Z686⟩,⟨(R u27 Z1395 27),Z5488,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2290 37),(R (R Z6841 u44 44) u108 108),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3176,(R (R (R Z7551 u44 44) u82 82) u108 108),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3355,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z829 u72 72),Z4480,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1559 27),(R (R Z6205 u44 44) u108 108),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2584,Z7053,Z2584,Z2584⟩⟩,⟨⟨Z343,Z3577,Z343,Z343⟩,⟨Z1109,(R (R Z4766 u8 8) u72 72),Z1109,Z1109⟩,⟨(R Z1737 u38 38),Z6454,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z7206 u82 82),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z582,Z3783,Z582,Z582⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z4887 u8 8) u72 72),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u104 (R (R Z2059 u72 72) u102 102) 104),(R Z6734 u82 82),(R u104 (R (R Z2059 u72 72) u102 102) 104),(R u104 (R (R Z2059 u72 72) u102 102) 104)⟩,⟨(R u57 Z2956 57),Z7434,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z719 u110 110),(R (R Z4020 u8 8) u72 72),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u91 Z1427 91),(R Z5871 u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2348,Z6883,Z2348,Z2348⟩,⟨(R Z3209 u110 110),(R (R Z7668 u44 44) u108 108),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3403,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z904,Z4588,Z904,Z904⟩,⟨(R u91 Z1597 91),Z6286,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2682 116),Z7077,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z455,Z3620,Z455,Z455⟩,⟨Z1141,(R (R Z4797 u8 8) u72 72),Z1141,Z1141⟩,⟨Z1815,(R (R Z6543 u44 44) u108 108),Z1815,Z1815⟩,⟨Z2847,(R Z7259 u110 110),Z2847,Z2847⟩⟩,⟨⟨Z618,Z3824,Z618,Z618⟩,⟨Z1324,Z4970,Z1324,Z1324⟩,⟨Z2122,Z6763,Z2122,Z2122⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7472 u44 44) u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z744,Z4112,Z744,Z744⟩,⟨(R u85 Z1487 85),Z5993,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2412,(R Z6926 u110 110),Z2412,Z2412⟩,⟨Z3264,(R (R Z7717 u44 44) u108 108),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3284,Z7794,(R u1 Z9 1)⟩,⟨Z774,Z4280,Z774,Z774⟩,⟨Z1527,(R (R Z6075 u44 44) u108 108),Z1527,Z1527⟩,⟨(R (R Z2460 u40 40) u44 44),Z6979,(R (R Z2460 u40 40) u44 44),(R (R Z2460 u40 40) u44 44)⟩⟩,⟨⟨(R Z166 u8 8),Z3472,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z992,(R Z4716 u120 120),Z992,Z992⟩,⟨Z1643,Z6339,Z1643,Z1643⟩,⟨(R u101 Z2732 101),Z7132,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z506,Z3706,Z506,Z506⟩,⟨(R u85 Z1186 85),(R (R Z4831 u8 8) u72 72),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1881 37),(R (R Z6644 u44 44) u108 108),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u57 Z2925 57),Z7340,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z674,Z3866,Z674,Z674⟩,⟨(R u91 Z1382 91),Z5177,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2207,(R Z6801 u82 82),Z2207,Z2207⟩,⟨(R u121 Z3143 121),(R Z7519 u82 82),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3316 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z807,(R Z4408 u120 120),Z807,Z807⟩,⟨Z1544,(R (R Z6144 u44 44) u108 108),Z1544,Z1544⟩,⟨Z2560,(R Z7026 u110 110),Z2560,Z2560⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3547,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1072 85),(R (R Z4752 u8 8) u72 72),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6379 u82 82) u110 110),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2774 u38 38),Z7187,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u91 Z554 91),Z3752,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1216,(R (R (R Z4864 u8 8) u72 72) u120 120),Z1216,Z1216⟩,⟨(R u37 Z1974 37),(R Z6669 u110 110),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2944 121),(R Z7402 u82 82),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z690,(R (R Z3980 u8 8) u72 72),Z690,Z690⟩,⟨(R u27 Z1399 27),Z5715,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2316 101),Z6855,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3181,(R (R Z7556 u82 82) u110 110),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3373,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z852 u21 21),Z4516,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u27 Z1566 27),(R Z6210 u110 110),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2616 u52 52),Z7058,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R Z352 u69 69),Z3591,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1113,(R (R Z4773 u8 8) u72 72),Z1113,Z1113⟩,⟨(R Z1763 u102 102),(R (R Z6468 u44 44) u108 108),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2810,(R Z7214 u82 82),Z2810,Z2810⟩⟩,⟨⟨Z592,Z3789,Z592,Z592⟩,⟨Z1254,(R (R (R Z4900 u8 8) u72 72) u120 120),Z1254,Z1254⟩,⟨(R u57 Z2067 57),(R (R Z6741 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2976 121),Z7442,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z723 u110 110),(R (R (R Z4033 u8 8) u72 72) u120 120),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1446,Z5954,Z1446,Z1446⟩,⟨(R Z2354 u38 38),(R Z6903 u82 82),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3225,(R Z7675 u110 110),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3417,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z909,Z4616,Z909,Z909⟩,⟨Z1617,(R Z6293 u82 82),Z1617,Z1617⟩,⟨(R u116 Z2689 116),(R Z7085 u82 82),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z471,Z3637,Z471,Z471⟩,⟨Z1155,(R (R Z4802 u8 8) u72 72),Z1155,Z1155⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),Z6568,(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,⟨(R Z2854 u120 120),(R (R Z7276 u44 44) u108 108),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z642,Z3829,Z642,Z642⟩,⟨Z1331,Z5023,Z1331,Z1331⟩,⟨Z2136,Z6776,Z2136,Z2136⟩,⟨(R Z3074 u52 52),(R Z7477 u110 110),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z752,Z4140,Z752,Z752⟩,⟨Z1501,(R (R Z6002 u44 44) u108 108),Z1501,Z1501⟩,⟨Z2418,Z6936,Z2418,Z2418⟩,⟨Z3268,Z7738,Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3294,(R (R (R Z7822 u44 44) u108 108) u110 110),(R u1 Z13 1)⟩,⟨Z780,Z4312,Z780,Z780⟩,⟨Z1531,Z6106,Z1531,Z1531⟩,⟨(R (R Z2484 u108 108) u110 110),(R (R Z6994 u44 44) u108 108),(R (R Z2484 u108 108) u110 110),(R (R Z2484 u108 108) u110 110)⟩⟩,⟨⟨(R Z188 u72 72),Z3486,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1006,Z4728,Z1006,Z1006⟩,⟨Z1647,(R Z6353 u82 82),Z1647,Z1647⟩,⟨(R u101 Z2740 101),(R (R (R Z7152 u44 44) u108 108) u110 110),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z510,Z3719,Z510,Z510⟩,⟨(R u85 Z1190 85),(R (R Z4840 u8 8) u72 72),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1894 101),(R (R Z6648 u44 44) u108 108),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2931 121),(R (R Z7355 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z678,Z3875,Z678,Z678⟩,⟨(R u91 Z1387 91),Z5191,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2220 u108 108),(R (R Z6822 u44 44) u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3158,(R Z7528 u82 82),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z35,Z3322,Z35,Z35⟩,⟨Z815,Z4436,Z815,Z815⟩,⟨Z1548,Z6151,Z1548,Z1548⟩,⟨(R Z2565 u52 52),(R Z7039 u82 82),(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3563,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z4757 u8 8) u72 72),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6389 u82 82),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2779 u38 38),Z7192,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z560,Z3760,Z560,Z560⟩,⟨(R Z1225 u8 8),(R (R Z4869 u8 8) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6678,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u57 Z2948 57),(R Z7409 u82 82),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z700,(R (R Z3992 u8 8) u72 72),Z700,Z700⟩,⟨(R u27 Z1403 27),(R Z5749 u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2325 u110 110),(R (R Z6867 u44 44) u108 108),(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨Z3195,Z7633,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3380,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z885,Z4532,Z885,Z885⟩,⟨(R u91 Z1580 91),Z6245,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2627 116),Z7067,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u1 Z415 1),Z3602,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u85 Z1124 85),(R (R Z4785 u8 8) u72 72),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1787,(R (R Z6505 u44 44) u108 108),Z1787,Z1787⟩,⟨Z2815,Z7238,Z2815,Z2815⟩⟩,⟨⟨Z603,Z3811,Z603,Z603⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4906,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u121 Z2093 121),Z6746,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2980 121),Z7450,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z729,(R (R Z4044 u8 8) u72 72),Z729,Z729⟩,⟨(R Z1469 u21 21),Z5968,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2392,(R (R Z6910 u44 44) u108 108),Z2392,Z2392⟩,⟨Z3245,Z7695,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3433,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z945 27),Z4664,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1622,Z6306,Z1622,Z1622⟩,⟨(R (R u116 Z2696 116) u120 120),(R Z7090 u82 82),(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩⟩,⟨⟨Z480,Z3644,Z480,Z480⟩,⟨Z1167,(R (R Z4810 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u104 Z1845 104),(R (R Z6576 u44 44) u108 108),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2858,Z7292,Z2858,Z2858⟩⟩,⟨⟨Z647,Z3837,Z647,Z647⟩,⟨(R Z1355 u82 82),Z5060,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R (R Z2164 u108 108) u110 110),Z6782,(R (R Z2164 u108 108) u110 110),(R (R Z2164 u108 108) u110 110)⟩,⟨(R Z3101 u108 108),Z7486,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z758,Z4168,Z758,Z758⟩,⟨Z1510,(R Z6006 u110 110),Z1510,Z1510⟩,⟨Z2429,Z6945,Z2429,Z2429⟩,⟨Z3272,(R (R Z7752 u44 44) u108 108),Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3302,(R (R Z7830 u44 44) u108 108),(R u1 Z18 1)⟩,⟨Z789,(R Z4356 u120 120),Z789,Z789⟩,⟨Z1536,(R Z6113 u82 82),Z1536,Z1536⟩,⟨Z2511,(R (R Z7002 u44 44) u108 108),Z2511,Z2511⟩⟩,⟨⟨(R Z192 u72 72),Z3495,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u116 Z1025 116),(R (R Z4736 u8 8) u72 72),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1651,(R Z6362 u82 82),Z1651,Z1651⟩,⟨Z2753,(R (R Z7157 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u27 Z522 27),Z3739,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1201,(R (R Z4850 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u101 Z1899 101),(R (R Z6652 u44 44) u108 108),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2935 121),(R (R Z7378 u44 44) u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z682,Z3882,Z682,Z682⟩,⟨(R u91 Z1391 91),Z5314,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2281 37),Z6830,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3172,(R (R (R (R Z7546 u44 44) u82 82) u108 108) u110 110),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3341,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z824 u72 72),Z4463,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1552,(R Z6180 u82 82),Z1552,Z1552⟩,⟨Z2573,Z7044,Z2573,Z2573⟩⟩,⟨⟨(R Z322 u8 8),Z3570,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1095,(R (R Z4762 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1712,(R Z6396 u82 82),Z1712,Z1712⟩,⟨(R (R Z2800 u102 102) u120 120),Z7199,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z570,Z3774,Z570,Z570⟩,⟨Z1229,(R (R Z4875 u8 8) u72 72),Z1229,Z1229⟩,⟨(R u101 Z1998 101),(R (R Z6724 u44 44) u108 108),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2952 57),(R (R Z7427 u44 44) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z708,(R (R Z4005 u8 8) u72 72),Z708,Z708⟩,⟨(R u91 Z1423 91),(R Z5812 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2336,(R Z6872 u110 110),Z2336,Z2336⟩,⟨(R Z3205 u110 110),(R Z7646 u110 110),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3386,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z894,Z4548,Z894,Z894⟩,⟨(R u91 Z1590 91),(R (R Z6268 u44 44) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2675 116),Z7072,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨Z429,Z3614,Z429,Z429⟩,⟨(R u85 Z1131 85),(R (R Z4790 u8 8) u72 72),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1799,Z6513,Z1799,Z1799⟩,⟨Z2828,(R (R Z7250 u44 44) u108 108),Z2828,Z2828⟩⟩,⟨⟨(R Z614 u108 108),Z3817,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4919,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2106 121),Z6752,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7460,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z734,Z4068,Z734,Z734⟩,⟨Z1476,Z5981,Z1476,Z1476⟩,⟨Z2404,Z6920,Z2404,Z2404⟩,⟨Z3259,(R (R (R Z7712 u44 44) u108 108) u110 110),Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z139,Z3443,Z139,Z139⟩,⟨(R u91 Z971 91),Z4688,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1628,(R (R Z6321 u44 44) u108 108),Z1628,Z1628⟩,⟨Z2700,(R (R Z7111 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨Z485,Z3654,Z485,Z485⟩,⟨(R u85 Z1176 85),(R (R Z4814 u8 8) u72 72),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u104 Z1851 104),(R (R (R Z6631 u44 44) u108 108) u110 110),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2874,Z7304,Z2874,Z2874⟩⟩,⟨⟨(R Z665 u69 69),Z3854,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1364 27),Z5101,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2168 u110 110),Z6790,(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u57 Z3111 57),(R Z7502 u82 82),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z764,Z4204,Z764,Z764⟩,⟨Z1515,Z6026,Z1515,Z1515⟩,⟨Z2433,(R (R (R Z6952 u44 44) u82 82) u108 108),Z2433,Z2433⟩,⟨Z3276,(R (R (R Z7776 u44 44) u108 108) u110 110),Z3276,Z3276⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3281,(R Z7785 u110 110),(R u1 Z5 1)⟩,⟨Z771,Z4264,Z771,Z771⟩,⟨Z1524,Z6066,Z1524,Z1524⟩,⟨Z2445,Z6972,Z2445,Z2445⟩⟩,⟨⟨(R Z162 u8 8),Z3463,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z985,Z4708,Z985,Z985⟩,⟨Z1640,Z6332,Z1640,Z1640⟩,⟨(R u37 Z2714 37),(R Z7122 u110 110),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z499,Z3668,Z499,Z499⟩,⟨Z1182,(R (R Z4826 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u116 (R u104 Z1863 104) 116),(R (R Z6641 u44 44) u108 108),(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R u57 Z2915 57),(R Z7318 u82 82),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z671,Z3862,Z671,Z671⟩,⟨(R u91 Z1379 91),Z5163,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2193 u44 44),(R Z6797 u82 82),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z3137 121),(R Z7513 u82 82),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3312 u120 120),(R Z7841 u110 110),(R u65 Z25 65)⟩,⟨(R Z801 u8 8),Z4380,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1541,(R (R Z6141 u44 44) u108 108),Z1541,Z1541⟩,⟨Z2548,(R (R Z7020 u44 44) u108 108),Z2548,Z2548⟩⟩,⟨⟨Z247,Z3536,Z247,Z247⟩,⟨(R Z1036 u82 82),(R (R (R Z4747 u8 8) u72 72) u120 120),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1656,(R (R (R Z6376 u44 44) u82 82) u108 108),Z1656,Z1656⟩,⟨Z2766,Z7178,Z2766,Z2766⟩⟩,⟨⟨(R u91 Z546 91),Z3747,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1210,(R (R Z4858 u8 8) u72 72),Z1210,Z1210⟩,⟨(R u37 Z1971 37),(R Z6664 u110 110),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2941 121),(R Z7386 u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z687,Z3888,Z687,Z687⟩,⟨(R u27 Z1396 27),(R Z5505 u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2291 37),(R (R Z6849 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3178,(R (R Z7552 u82 82) u110 110),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3357,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z830,(R Z4500 u120 120),Z830,Z830⟩,⟨(R u27 Z1560 27),(R (R Z6206 u44 44) u108 108),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2592 u82 82),(R Z7054 u82 82),(R Z2592 u82 82),(R Z2592 u82 82)⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3578,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1110,(R (R Z4767 u8 8) u72 72),Z1110,Z1110⟩,⟨(R Z1759 u102 102),(R (R Z6465 u44 44) u108 108),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2806,(R (R (R Z7208 u44 44) u82 82) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R Z588 u44 44),Z3784,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z4888 u8 8) u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R (R u104 (R (R Z2060 u72 72) u102 102) 104) u120 120),Z6736,(R (R u104 (R (R Z2060 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2060 u72 72) u102 102) 104) u120 120)⟩,⟨(R u121 Z2973 121),(R (R Z7437 u44 44) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z720 u110 110),(R (R Z4024 u8 8) u72 72),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u91 Z1428 91),Z5874,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2350 u38 38),(R (R Z6894 u44 44) u108 108),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R Z3210 u110 110),(R (R Z7670 u44 44) u108 108),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3412,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z905,Z4592,Z905,Z905⟩,⟨(R u91 Z1598 91),Z6288,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2683 116),Z7081,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z459,Z3632,Z459,Z459⟩,⟨(R Z1147 u82 82),(R (R Z4798 u8 8) u72 72),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z1817,(R (R Z6544 u44 44) u108 108),Z1817,Z1817⟩,⟨Z2850,(R (R (R Z7272 u44 44) u108 108) u110 110),Z2850,Z2850⟩⟩,⟨⟨Z619,Z3825,Z619,Z619⟩,⟨Z1327,Z5003,Z1327,Z1327⟩,⟨Z2124,(R (R Z6772 u44 44) u108 108),Z2124,Z2124⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7473 u44 44) u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z747,Z4116,Z747,Z747⟩,⟨(R u85 Z1493 85),Z5994,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2414,(R Z6932 u82 82),Z2414,Z2414⟩,⟨Z3265,(R Z7721 u110 110),Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3288,(R (R (R Z7818 u44 44) u108 108) u110 110),(R u1 Z10 1)⟩,⟨Z775,(R Z4300 u120 120),Z775,Z775⟩,⟨Z1528,(R (R Z6076 u44 44) u108 108),Z1528,Z1528⟩,⟨(R u104 Z2469 104),Z6982,(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨(R Z167 u8 8),Z3473,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z995,(R Z4719 u120 120),Z995,Z995⟩,⟨Z1644,Z6340,Z1644,Z1644⟩,⟨(R u101 Z2734 101),Z7136,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z507,Z3713,Z507,Z507⟩,⟨(R u85 Z1187 85),(R (R (R Z4834 u8 8) u72 72) u120 120),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1883 37),(R (R Z6645 u44 44) u108 108),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u57 Z2927 57),(R (R Z7346 u44 44) u108 108),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z675,Z3868,Z675,Z675⟩,⟨(R u91 Z1383 91),Z5181,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2214,(R Z6803 u82 82),Z2214,Z2214⟩,⟨(R u121 Z3144 121),(R Z7520 u82 82),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3317,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z809,Z4412,Z809,Z809⟩,⟨Z1545,(R Z6146 u110 110),Z1545,Z1545⟩,⟨(R Z2562 u52 52),Z7035,(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨(R Z272 u38 38),Z3548,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1077 85),(R (R Z4753 u8 8) u72 72),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6381 u82 82),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2776 u38 38),(R Z7188 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u91 Z555 91),Z3754,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1219,(R (R Z4865 u8 8) u72 72),Z1219,Z1219⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z6670 u110 110),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u121 Z2945 121),(R (R (R Z7404 u44 44) u82 82) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z691,(R (R Z3984 u8 8) u72 72),Z691,Z691⟩,⟨(R u27 Z1400 27),Z5716,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2317 101),(R (R (R Z6863 u44 44) u108 108) u110 110),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3186,(R Z7558 u82 82),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3375,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4520,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1570 27),Z6231,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2618 u52 52),(R (R Z7061 u44 44) u108 108),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨Z406,Z3593,Z406,Z406⟩,⟨Z1114,(R (R (R Z4780 u8 8) u72 72) u120 120),Z1114,Z1114⟩,⟨Z1765,(R Z6469 u110 110),Z1765,Z1765⟩,⟨Z2811,Z7228,Z2811,Z2811⟩⟩,⟨⟨Z593,Z3792,Z593,Z593⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4901 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u57 Z2070 57),(R Z6742 u110 110),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2977 121),(R (R Z7446 u44 44) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z724,(R (R (R Z4036 u8 8) u72 72) u120 120),Z724,Z724⟩,⟨Z1447,Z5958,Z1447,Z1447⟩,⟨(R Z2355 u38 38),Z6905,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3233,(R Z7676 u110 110),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3420,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z936,Z4620,Z936,Z936⟩,⟨Z1618,(R Z6295 u82 82),Z1618,Z1618⟩,⟨(R u116 Z2693 116),(R Z7086 u82 82),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z472,Z3639,Z472,Z472⟩,⟨Z1156,(R (R Z4804 u8 8) u72 72),Z1156,Z1156⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z6573 u44 44) u108 108),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R Z2855 u120 120),(R (R Z7277 u44 44) u108 108),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z643,Z3830,Z643,Z643⟩,⟨Z1345,(R Z5025 u120 120),Z1345,Z1345⟩,⟨(R Z2140 u44 44),Z6777,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7478 u110 110),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z753,Z4156,Z753,Z753⟩,⟨Z1504,(R (R Z6003 u44 44) u108 108),Z1504,Z1504⟩,⟨Z2420,(R (R Z6939 u44 44) u108 108),Z2420,Z2420⟩,⟨Z3269,(R (R (R Z7748 u44 44) u108 108) u110 110),Z3269,Z3269⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3296,(R (R Z7824 u44 44) u108 108),(R u1 Z15 1)⟩,⟨Z783,Z4320,Z783,Z783⟩,⟨Z1533,Z6110,Z1533,Z1533⟩,⟨(R u57 Z2490 57),(R Z6995 u110 110),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z189 u72 72),Z3489,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1011 u52 52),Z4732,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1648,(R Z6357 u82 82),Z1648,Z1648⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7153 u44 44) u108 108),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z511,Z3721,Z511,Z511⟩,⟨Z1193,(R (R (R Z4845 u8 8) u72 72) u120 120),Z1193,Z1193⟩,⟨(R u101 Z1895 101),(R (R Z6649 u44 44) u108 108),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2932 121),(R (R Z7363 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z679,Z3879,Z679,Z679⟩,⟨(R u91 Z1388 91),Z5192,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2221 u108 108),(R Z6823 u110 110),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3160,(R (R (R Z7532 u44 44) u82 82) u108 108),Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3327,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z816,Z4448,Z816,Z816⟩,⟨Z1549,Z6167,Z1549,Z1549⟩,⟨(R Z2567 u52 52),Z7041,(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3564,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z4759 u8 8) u72 72),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6391 u82 82),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2784,(R (R Z7195 u44 44) u108 108),Z2784,Z2784⟩⟩,⟨⟨Z565,Z3762,Z565,Z565⟩,⟨(R Z1226 u8 8),(R (R (R Z4872 u8 8) u72 72) u120 120),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u101 Z1995 101),Z6686,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2949 57),(R Z7410 u82 82),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z702,(R (R Z3996 u8 8) u72 72),Z702,Z702⟩,⟨(R u27 Z1404 27),Z5750,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2330,(R (R Z6868 u44 44) u108 108),Z2330,Z2330⟩,⟨Z3197,(R (R Z7636 u44 44) u108 108),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3382,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z887,Z4536,Z887,Z887⟩,⟨(R u91 Z1584 91),(R (R Z6265 u44 44) u108 108),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2630 116),(R Z7068 u82 82),(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3603,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u85 Z1125 85),(R (R Z4786 u8 8) u72 72),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1788,(R (R Z6506 u44 44) u108 108),Z1788,Z1788⟩,⟨Z2819,(R (R Z7241 u44 44) u108 108),Z2819,Z2819⟩⟩,⟨⟨Z605,Z3813,Z605,Z605⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4908,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2096 121),Z6748,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2981 121),Z7451,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z731,(R (R Z4048 u8 8) u72 72),Z731,Z731⟩,⟨Z1470,Z5969,Z1470,Z1470⟩,⟨Z2395,(R Z6911 u110 110),Z2395,Z2395⟩,⟨Z3246,Z7696,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3437,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u27 Z947 27),Z4668,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1623,Z6308,Z1623,Z1623⟩,⟨(R u116 Z2697 116),(R Z7092 u82 82),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z481,Z3645,Z481,Z481⟩,⟨Z1168,(R (R Z4811 u8 8) u72 72),Z1168,Z1168⟩,⟨(R u116 Z1847 116),Z6582,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2861,Z7296,Z2861,Z2861⟩⟩,⟨⟨Z648,Z3839,Z648,Z648⟩,⟨Z1356,(R Z5069 u120 120),Z1356,Z1356⟩,⟨(R (R Z2165 u108 108) u110 110),(R (R Z6786 u44 44) u108 108),(R (R Z2165 u108 108) u110 110),(R (R Z2165 u108 108) u110 110)⟩,⟨Z3105,Z7487,Z3105,Z3105⟩⟩,⟨⟨Z759,(R Z4176 u120 120),Z759,Z759⟩,⟨Z1511,(R Z6007 u110 110),Z1511,Z1511⟩,⟨Z2430,(R Z6947 u82 82),Z2430,Z2430⟩,⟨Z3273,(R (R Z7753 u44 44) u108 108),Z3273,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3303,(R (R Z7831 u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z790,Z4360,Z790,Z790⟩,⟨Z1537,(R Z6115 u82 82),Z1537,Z1537⟩,⟨(R u121 Z2516 121),Z7008,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z193 u72 72),Z3496,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1032,(R (R Z4738 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1652,(R Z6364 u82 82),Z1652,Z1652⟩,⟨Z2755,(R Z7158 u110 110),Z2755,Z2755⟩⟩,⟨⟨(R u27 Z524 27),Z3742,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1202,(R (R Z4852 u8 8) u72 72),Z1202,Z1202⟩,⟨(R u101 Z1901 101),(R Z6654 u110 110),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2936 121),(R (R Z7380 u44 44) u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z683,Z3883,Z683,Z683⟩,⟨(R u91 Z1392 91),(R Z5414 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2284 37),(R (R Z6832 u44 44) u108 108),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3173,(R (R (R Z7547 u44 44) u82 82) u108 108),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3351,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z826,Z4464,Z826,Z826⟩,⟨Z1553,Z6185,Z1553,Z1553⟩,⟨(R u116 Z2578 116),(R (R Z7046 u44 44) u108 108),(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨(R Z323 u8 8),Z3572,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1106,(R (R Z4763 u8 8) u72 72),Z1106,Z1106⟩,⟨Z1726,(R Z6398 u82 82),Z1726,Z1726⟩,⟨(R (R Z2802 u102 102) u120 120),Z7200,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z576,Z3775,Z576,Z576⟩,⟨Z1232,(R (R Z4882 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u101 Z1999 101),Z6731,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2953 57),(R Z7428 u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z709,(R (R Z4008 u8 8) u72 72),Z709,Z709⟩,⟨(R u91 Z1424 91),(R Z5813 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2341,(R Z6873 u110 110),Z2341,Z2341⟩,⟨Z3206,Z7649,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3388,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z896,Z4552,Z896,Z896⟩,⟨(R u91 Z1591 91),(R Z6270 u110 110),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2676 116),Z7073,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3615,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1135,(R (R Z4792 u8 8) u72 72),Z1135,Z1135⟩,⟨Z1812,Z6535,Z1812,Z1812⟩,⟨Z2829,(R Z7251 u110 110),Z2829,Z2829⟩⟩,⟨⟨(R Z615 u108 108),Z3818,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1307,Z4928,Z1307,Z1307⟩,⟨(R u121 Z2109 121),Z6753,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7468 u44 44) u108 108) u110 110),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z735,Z4072,Z735,Z735⟩,⟨(R u85 Z1481 85),Z5985,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2406,Z6921,Z2406,Z2406⟩,⟨Z3260,(R (R Z7713 u44 44) u108 108),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z141,Z3445,Z141,Z141⟩,⟨(R u91 Z973 91),Z4692,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1629,(R (R Z6322 u44 44) u108 108),Z1629,Z1629⟩,⟨(R u37 Z2703 37),(R Z7112 u110 110),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z486,Z3661,Z486,Z486⟩,⟨(R u85 Z1177 85),(R (R Z4815 u8 8) u72 72),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u116 Z1854 116),(R (R (R Z6632 u44 44) u108 108) u110 110),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R Z2880 u40 40) u52 52),(R Z7311 u82 82),(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩⟩,⟨⟨(R Z666 u69 69),Z3858,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1368 27),Z5121,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R (R Z2169 u108 108) u110 110),Z6792,(R (R Z2169 u108 108) u110 110),(R (R Z2169 u108 108) u110 110)⟩,⟨(R u57 Z3112 57),(R (R (R Z7505 u44 44) u82 82) u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z765,Z4212,Z765,Z765⟩,⟨Z1516,Z6028,Z1516,Z1516⟩,⟨Z2434,(R (R Z6953 u82 82) u110 110),Z2434,Z2434⟩,⟨Z3277,(R (R Z7777 u44 44) u108 108),Z3277,Z3277⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3282,(R Z7786 u110 110),(R u1 Z6 1)⟩,⟨Z772,Z4268,Z772,Z772⟩,⟨Z1525,(R (R Z6073 u44 44) u108 108),Z1525,Z1525⟩,⟨Z2451,(R (R Z6975 u44 44) u108 108),Z2451,Z2451⟩⟩,⟨⟨(R Z163 u8 8),Z3469,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z989,(R Z4712 u120 120),Z989,Z989⟩,⟨Z1641,Z6337,Z1641,Z1641⟩,⟨(R Z2722 u21 21),(R (R Z7130 u44 44) u108 108),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z502,Z3670,Z502,Z502⟩,⟨Z1183,(R (R Z4827 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u37 Z1879 37),(R (R Z6642 u44 44) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2916 57),(R (R Z7336 u44 44) u108 108),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z672,Z3863,Z672,Z672⟩,⟨(R u91 Z1380 91),Z5175,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2194 u44 44),(R (R (R Z6799 u44 44) u82 82) u108 108),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z3138 121),(R (R (R Z7515 u44 44) u82 82) u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3314 u120 120),(R Z7842 u110 110),(R u65 Z26 65)⟩,⟨(R Z803 u8 8),Z4388,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1542,(R (R Z6142 u44 44) u108 108),Z1542,Z1542⟩,⟨Z2551,(R (R Z7021 u44 44) u108 108),Z2551,Z2551⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3545,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1069 85),(R (R Z4748 u8 8) u72 72),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1657,(R (R Z6377 u82 82) u110 110),Z1657,Z1657⟩,⟨Z2768,(R (R Z7181 u44 44) u108 108),Z2768,Z2768⟩⟩,⟨⟨(R u91 Z548 91),Z3749,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1212,(R (R Z4860 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u37 Z1972 37),(R Z6666 u110 110),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2942 121),(R Z7400 u82 82),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z688,(R (R Z3976 u8 8) u72 72),Z688,Z688⟩,⟨(R u27 Z1397 27),(R Z5676 u120 120),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2299,Z6851,Z2299,Z2299⟩,⟨Z3179,(R (R Z7554 u82 82) u110 110),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3359,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z833 1),Z4504,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u27 Z1564 27),(R (R Z6207 u44 44) u108 108),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2594,Z7056,Z2594,Z2594⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3579,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1111,(R (R Z4768 u8 8) u72 72),Z1111,Z1111⟩,⟨(R Z1760 u102 102),(R (R Z6466 u44 44) u108 108),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2807,(R (R Z7209 u82 82) u110 110),Z2807,Z2807⟩⟩,⟨⟨(R Z589 u44 44),Z3786,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R (R Z4898 u8 8) u72 72) u120 120),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R (R u104 (R (R Z2061 u72 72) u102 102) 104) u120 120),Z6737,(R (R u104 (R (R Z2061 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2061 u72 72) u102 102) 104) u120 120)⟩,⟨(R u121 Z2974 121),(R Z7438 u110 110),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z4028 u8 8) u72 72),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u91 Z1429 91),Z5906,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2351 u38 38),Z6901,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3211,(R (R Z7671 u44 44) u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3413,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z906,(R Z4608 u120 120),Z906,Z906⟩,⟨Z1606,Z6290,Z1606,Z1606⟩,⟨(R u116 Z2687 116),(R Z7083 u82 82),(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨Z460,Z3633,Z460,Z460⟩,⟨Z1148,(R (R Z4800 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1818,(R Z6546 u110 110),Z1818,Z1818⟩,⟨Z2852,(R (R Z7273 u44 44) u108 108),Z2852,Z2852⟩⟩,⟨⟨Z621,Z3826,Z621,Z621⟩,⟨Z1329,(R Z5008 u120 120),Z1329,Z1329⟩,⟨Z2134,(R Z6773 u110 110),Z2134,Z2134⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7474 u110 110),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z750,Z4124,Z750,Z750⟩,⟨Z1496,Z5995,Z1496,Z1496⟩,⟨Z2415,Z6934,Z2415,Z2415⟩,⟨Z3266,(R (R Z7734 u44 44) u108 108),Z3266,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3291,(R (R (R Z7820 u44 44) u108 108) u110 110),(R u1 Z11 1)⟩,⟨Z777,Z4304,Z777,Z777⟩,⟨Z1529,(R Z6078 u110 110),Z1529,Z1529⟩,⟨(R u104 Z2470 104),(R (R Z6985 u44 44) u108 108),(R u104 Z2470 104),(R u104 Z2470 104)⟩⟩,⟨⟨Z183,Z3479,Z183,Z183⟩,⟨Z1000,(R Z4720 u120 120),Z1000,Z1000⟩,⟨Z1645,Z6344,Z1645,Z1645⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7138 u44 44) u108 108),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z508,Z3716,Z508,Z508⟩,⟨(R u85 Z1188 85),(R (R Z4836 u8 8) u72 72),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1885 37),(R (R Z6646 u44 44) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z2929 57),(R Z7347 u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z676,Z3873,Z676,Z676⟩,⟨(R u91 Z1384 91),(R Z5189 u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2217 u108 108),(R Z6804 u82 82),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z3150 121),(R (R (R Z7524 u44 44) u82 82) u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3319,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z810,Z4420,Z810,Z810⟩,⟨Z1546,(R Z6148 u110 110),Z1546,Z1546⟩,⟨(R Z2563 u52 52),Z7037,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3550,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u85 Z1083 85),(R (R Z4755 u8 8) u72 72),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6382 u82 82),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2777 u38 38),Z7190,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u91 Z557 91),Z3756,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1222 u8 8),(R (R Z4866 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z6671 u110 110),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2946,(R (R Z7405 u82 82) u110 110),Z2946,Z2946⟩⟩,⟨⟨Z698,(R (R Z3988 u8 8) u72 72),Z698,Z698⟩,⟨(R u27 Z1401 27),(R Z5721 u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2320 101),(R (R Z6864 u44 44) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3188,(R Z7559 u82 82),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3376,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4524,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1571 27),Z6233,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2623 116),(R Z7062 u110 110),(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R u1 Z408 1),Z3596,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1115,(R (R Z4781 u8 8) u72 72),Z1115,Z1115⟩,⟨Z1773,Z6473,Z1773,Z1773⟩,⟨Z2813,(R (R Z7231 u44 44) u108 108),Z2813,Z2813⟩⟩,⟨⟨Z596,Z3803,Z596,Z596⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4902 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u57 Z2074 57),Z6743,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2978 121),(R Z7447 u110 110),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z726,(R (R Z4040 u8 8) u72 72),Z726,Z726⟩,⟨Z1463,Z5965,Z1463,Z1463⟩,⟨Z2382,Z6906,Z2382,Z2382⟩,⟨Z3234,(R (R Z7690 u44 44) u108 108),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3425,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z938 27),(R Z4636 u120 120),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1620,Z6301,Z1620,Z1620⟩,⟨(R (R u116 Z2694 116) u120 120),(R (R (R Z7088 u44 44) u82 82) u108 108),(R (R u116 Z2694 116) u120 120),(R (R u116 Z2694 116) u120 120)⟩⟩,⟨⟨Z475,Z3641,Z475,Z475⟩,⟨Z1157,(R (R Z4806 u8 8) u72 72),Z1157,Z1157⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R Z6574 u44 44) u108 108),(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨(R Z2856 u120 120),(R Z7282 u110 110),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z644,Z3833,Z644,Z644⟩,⟨Z1352,Z5027,Z1352,Z1352⟩,⟨Z2152,Z6778,Z2152,Z2152⟩,⟨(R u116 Z3089 116),Z7480,(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩,⟨⟨Z754,Z4160,Z754,Z754⟩,⟨Z1507,(R (R Z6004 u44 44) u108 108),Z1507,Z1507⟩,⟨Z2421,(R Z6940 u110 110),Z2421,Z2421⟩,⟨Z3270,(R (R Z7749 u44 44) u108 108),Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3297,(R (R Z7825 u44 44) u108 108),(R u1 Z16 1)⟩,⟨Z784,Z4328,Z784,Z784⟩,⟨Z1534,Z6111,Z1534,Z1534⟩,⟨(R u57 Z2493 57),Z6998,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R Z190 u72 72),Z3491,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1021,(R (R Z4733 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1649,(R Z6359 u82 82),Z1649,Z1649⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7155 u44 44) u108 108),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u27 Z515 27),Z3722,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1194,(R (R Z4847 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u101 Z1896 101),(R (R Z6650 u44 44) u108 108),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2933 121),Z7368,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z680,Z3880,Z680,Z680⟩,⟨(R u91 Z1389 91),Z5197,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2276,Z6824,Z2276,Z2276⟩,⟨Z3161,(R Z7534 u82 82),Z3161,Z3161⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3337,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z819,(R Z4456 u120 120),Z819,Z819⟩,⟨Z1550,(R Z6177 u82 82),Z1550,Z1550⟩,⟨(R u116 Z2568 116),Z7042,(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨Z300,Z3566,Z300,Z300⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z4760 u8 8) u72 72),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6392 u82 82),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2788,(R Z7196 u110 110),Z2788,Z2788⟩⟩,⟨⟨Z566,Z3763,Z566,Z566⟩,⟨(R Z1227 u8 8),(R (R Z4873 u8 8) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z1996 101),Z6688,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2950 57),Z7424,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z703,(R (R Z4000 u8 8) u72 72),Z703,Z703⟩,⟨(R u91 Z1421 91),(R Z5798 u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2332,(R Z6869 u110 110),Z2332,Z2332⟩,⟨Z3199,Z7640,Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z88,Z3384,Z88,Z88⟩,⟨Z890,(R Z4540 u120 120),Z890,Z890⟩,⟨(R u91 Z1585 91),(R (R Z6266 u44 44) u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2639,Z7070,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z421 1),Z3604,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u85 Z1129 85),(R (R Z4787 u8 8) u72 72),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1789,(R (R Z6507 u44 44) u108 108),Z1789,Z1789⟩,⟨Z2821,(R Z7242 u110 110),Z2821,Z2821⟩⟩,⟨⟨Z608,Z3814,Z608,Z608⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4912,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2100 121),Z6749,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2982 121),(R (R Z7454 u44 44) u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z732,Z4052,Z732,Z732⟩,⟨(R Z1473 u21 21),Z5970,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2398,Z6916,Z2398,Z2398⟩,⟨Z3247,(R (R Z7698 u44 44) u108 108),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3439,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z954 27),(R Z4680 u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1626,Z6312,Z1626,Z1626⟩,⟨(R (R u116 Z2698 116) u120 120),(R Z7094 u82 82),(R (R u116 Z2698 116) u120 120),(R (R u116 Z2698 116) u120 120)⟩⟩,⟨⟨Z482,Z3652,Z482,Z482⟩,⟨(R Z1170 u21 21),(R (R Z4812 u8 8) u72 72),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1848,(R (R (R Z6629 u44 44) u108 108) u110 110),Z1848,Z1848⟩,⟨Z2863,(R (R Z7300 u44 44) u108 108),Z2863,Z2863⟩⟩,⟨⟨Z654,Z3840,Z654,Z654⟩,⟨(R Z1357 u82 82),Z5089,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R (R Z2166 u108 108) u110 110),(R Z6787 u110 110),(R (R Z2166 u108 108) u110 110),(R (R Z2166 u108 108) u110 110)⟩,⟨(R u57 Z3106 57),Z7488,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z760,Z4180,Z760,Z760⟩,⟨Z1512,(R Z6008 u110 110),Z1512,Z1512⟩,⟨Z2431,(R Z6948 u82 82),Z2431,Z2431⟩,⟨Z3274,(R Z7756 u110 110),Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3306,(R (R Z7832 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z796,Z4364,Z796,Z796⟩,⟨Z1538,(R Z6116 u82 82),Z1538,Z1538⟩,⟨Z2537,(R (R (R Z7016 u44 44) u108 108) u110 110),Z2537,Z2537⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3508,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u116 Z1033 116),(R (R Z4740 u8 8) u72 72),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1653,(R (R (R Z6373 u44 44) u82 82) u108 108),Z1653,Z1653⟩,⟨Z2758,(R Z7162 u110 110),Z2758,Z2758⟩⟩,⟨⟨(R u27 Z531 27),Z3743,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1205,(R (R (R Z4855 u8 8) u72 72) u120 120),Z1205,Z1205⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),(R Z6656 u110 110),(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨(R u121 Z2937 121),(R (R Z7381 u44 44) u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z684,Z3884,Z684,Z684⟩,⟨(R u91 Z1393 91),Z5431,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2285 37),(R Z6833 u110 110),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3174,(R (R (R Z7549 u44 44) u82 82) u108 108),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3352,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z827 u72 72),Z4468,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1554 27),Z6193,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2579 116),(R Z7047 u110 110),(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨(R Z324 u8 8),Z3574,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1107,(R (R (R Z4764 u8 8) u72 72) u120 120),Z1107,Z1107⟩,⟨(R Z1734 u38 38),(R Z6400 u82 82),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2803 u102 102) u120 120),Z7201,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z577,Z3776,Z577,Z577⟩,⟨(R Z1248 u72 72),(R (R (R Z4885 u8 8) u72 72) u120 120),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z2000 101),Z6732,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2954 57),Z7429,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z711,(R (R Z4012 u8 8) u72 72),Z711,Z711⟩,⟨(R u91 Z1425 91),(R Z5869 u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2342,Z6875,Z2342,Z2342⟩,⟨(R Z3207 u110 110),(R (R Z7653 u44 44) u108 108),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3390,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z898,(R Z4576 u120 120),Z898,Z898⟩,⟨(R u91 Z1592 91),Z6274,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2677 116),(R (R Z7075 u44 44) u108 108),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3616,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1136,(R (R (R Z4795 u8 8) u72 72) u120 120),Z1136,Z1136⟩,⟨Z1813,(R (R Z6541 u44 44) u108 108),Z1813,Z1813⟩,⟨Z2830,Z7254,Z2830,Z2830⟩⟩,⟨⟨(R Z616 u108 108),Z3820,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1318,Z4943,Z1318,Z1318⟩,⟨Z2112,(R (R Z6757 u44 44) u108 108),Z2112,Z2112⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7469 u44 44) u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z738,Z4088,Z738,Z738⟩,⟨(R u85 Z1482 85),Z5988,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2409,Z6922,Z2409,Z2409⟩,⟨Z3262,(R (R Z7715 u44 44) u108 108),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z149,Z3446,Z149,Z149⟩,⟨(R u91 Z977 91),(R Z4696 u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1634,(R (R Z6323 u44 44) u108 108),Z1634,Z1634⟩,⟨(R u37 Z2706 37),Z7113,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z488,Z3663,Z488,Z488⟩,⟨(R u85 Z1178 85),(R (R (R Z4822 u8 8) u72 72) u120 120),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u116 (R u104 Z1856 104) 116),(R (R Z6633 u44 44) u108 108),(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R Z2881 u52 52),(R (R (R Z7313 u44 44) u82 82) u108 108),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R Z668 u69 69),Z3859,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1374 27),Z5132,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2170,(R Z6794 u82 82),Z2170,Z2170⟩,⟨(R u57 Z3118 57),(R (R Z7506 u82 82) u110 110),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z766,Z4220,Z766,Z766⟩,⟨Z1518,(R Z6046 u82 82),Z1518,Z1518⟩,⟨Z2435,(R Z6956 u82 82),Z2435,Z2435⟩,⟨Z3278,(R (R Z7779 u44 44) u108 108),Z3278,Z3278⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3283,Z7789,(R u1 Z7 1)⟩,⟨Z773,Z4272,Z773,Z773⟩,⟨Z1526,(R (R Z6074 u44 44) u108 108),Z1526,Z1526⟩,⟨(R (R Z2456 u40 40) u44 44),(R Z6976 u110 110),(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩⟩,⟨⟨(R Z164 u8 8),Z3470,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z990,(R Z4715 u120 120),Z990,Z990⟩,⟨Z1642,Z6338,Z1642,Z1642⟩,⟨(R u101 Z2729 101),(R Z7131 u110 110),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z504,Z3703,Z504,Z504⟩,⟨Z1184,(R (R Z4829 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u37 Z1880 37),(R (R Z6643 u44 44) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z2923 57),Z7338,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z673,Z3864,Z673,Z673⟩,⟨(R u91 Z1381 91),Z5176,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2195 u44 44),(R (R Z6800 u82 82) u110 110),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z3142 121),(R (R Z7516 u82 82) u110 110),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3315 u120 120),Z7846,(R u65 Z27 65)⟩,⟨Z806,Z4400,Z806,Z806⟩,⟨Z1543,(R (R Z6143 u44 44) u108 108),Z1543,Z1543⟩,⟨Z2558,(R Z7024 u110 110),Z2558,Z2558⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3546,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1070 85),(R (R Z4749 u8 8) u72 72),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1658,(R (R Z6378 u82 82) u110 110),Z1658,Z1658⟩,⟨Z2771,(R Z7182 u110 110),Z2771,Z2771⟩⟩,⟨⟨(R u91 Z550 91),Z3750,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1214,(R (R Z4863 u8 8) u72 72),Z1214,Z1214⟩,⟨(R u37 Z1973 37),(R Z6668 u110 110),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2943 121),(R Z7401 u82 82),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z689,(R (R Z3979 u8 8) u72 72),Z689,Z689⟩,⟨(R u27 Z1398 27),(R Z5713 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2313 101),Z6854,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3180,(R (R Z7555 u82 82) u110 110),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3372,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z840 1),Z4512,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1565 27),(R (R Z6208 u44 44) u108 108),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2606,Z7057,Z2606,Z2606⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3589,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1112,(R (R Z4771 u8 8) u72 72),Z1112,Z1112⟩,⟨(R Z1761 u102 102),(R (R Z6467 u44 44) u108 108),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2808,(R Z7213 u82 82),Z2808,Z2808⟩⟩,⟨⟨(R Z590 u44 44),Z3787,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R (R Z4899 u8 8) u72 72) u120 120),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120),Z6738,(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120)⟩,⟨(R u121 Z2975 121),Z7441,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z722 u110 110),(R (R Z4032 u8 8) u72 72),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u91 Z1430 91),(R (R Z5926 u44 44) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2353 u38 38),Z6902,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3219,(R (R Z7672 u44 44) u108 108),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3415,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z908,Z4612,Z908,Z908⟩,⟨Z1614,Z6292,Z1614,Z1614⟩,⟨(R u116 Z2688 116),(R Z7084 u82 82),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z463,Z3635,Z463,Z463⟩,⟨Z1154,(R (R Z4801 u8 8) u72 72),Z1154,Z1154⟩,⟨Z1822,Z6566,Z1822,Z1822⟩,⟨(R Z2853 u120 120),(R (R Z7275 u44 44) u108 108),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z640,Z3828,Z640,Z640⟩,⟨Z1330,Z5022,Z1330,Z1330⟩,⟨Z2135,Z6774,Z2135,Z2135⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7476 u110 110),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z751,Z4132,Z751,Z751⟩,⟨Z1500,(R (R Z6001 u44 44) u108 108),Z1500,Z1500⟩,⟨Z2416,Z6935,Z2416,Z2416⟩,⟨Z3267,(R Z7735 u110 110),Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3293,(R (R (R Z7821 u44 44) u108 108) u110 110),(R u1 Z12 1)⟩,⟨Z778,Z4308,Z778,Z778⟩,⟨Z1530,Z6100,Z1530,Z1530⟩,⟨(R u104 Z2481 104),(R Z6986 u110 110),(R u104 Z2481 104),(R u104 Z2481 104)⟩⟩,⟨⟨Z187,Z3483,Z187,Z187⟩,⟨Z1001,Z4724,Z1001,Z1001⟩,⟨Z1646,Z6348,Z1646,Z1646⟩,⟨(R u101 Z2738 101),(R Z7139 u110 110),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z509,Z3718,Z509,Z509⟩,⟨(R u85 Z1189 85),(R (R Z4838 u8 8) u72 72),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6647 u44 44) u108 108),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2930 121),Z7351,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z677,Z3874,Z677,Z677⟩,⟨(R u91 Z1385 91),Z5190,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2219 u108 108),(R Z6805 u82 82),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3155,(R (R Z7525 u82 82) u110 110),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3321,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z813,Z4428,Z813,Z813⟩,⟨Z1547,Z6150,Z1547,Z1547⟩,⟨(R Z2564 u52 52),Z7038,(R Z2564 u52 52),(R Z2564 u52 52)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3551,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z4756 u8 8) u72 72),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6384 u82 82),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2778 u38 38),Z7191,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u91 Z558 91),Z3757,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1224 u8 8),(R (R Z4867 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z6672 u110 110),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u57 Z2947 57),(R Z7408 u82 82),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z699,(R (R Z3989 u8 8) u72 72),Z699,Z699⟩,⟨(R u27 Z1402 27),(R Z5747 u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2322 101),(R (R Z6866 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3193,(R Z7564 u82 82),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3378,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z884,Z4528,Z884,Z884⟩,⟨(R u27 Z1572 27),(R Z6237 u82 82),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2626 116),Z7063,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3598,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u85 Z1123 85),(R (R Z4784 u8 8) u72 72),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1786,Z6496,Z1786,Z1786⟩,⟨Z2814,(R Z7232 u110 110),Z2814,Z2814⟩⟩,⟨⟨Z602,Z3810,Z602,Z602⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4903 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2086,Z6745,Z2086,Z2086⟩,⟨(R u121 Z2979 121),Z7448,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z728,(R (R Z4043 u8 8) u72 72),Z728,Z728⟩,⟨(R Z1468 u21 21),Z5966,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2389,Z6907,Z2389,Z2389⟩,⟨Z3241,(R Z7691 u110 110),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3432,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z941 27),(R Z4660 u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1621,Z6305,Z1621,Z1621⟩,⟨(R (R u116 Z2695 116) u120 120),(R (R Z7089 u82 82) u110 110),(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩⟩,⟨⟨Z478,Z3642,Z478,Z478⟩,⟨Z1158,(R (R (R Z4809 u8 8) u72 72) u120 120),Z1158,Z1158⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R Z6575 u44 44) u108 108),(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,⟨(R Z2857 u120 120),Z7291,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z645,Z3835,Z645,Z645⟩,⟨(R Z1354 u82 82),(R Z5052 u120 120),(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨Z2163,(R Z6779 u82 82),Z2163,Z2163⟩,⟨(R u116 Z3096 116),Z7481,(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨Z755,Z4164,Z755,Z755⟩,⟨Z1509,(R Z6005 u110 110),Z1509,Z1509⟩,⟨Z2424,Z6943,Z2424,Z2424⟩,⟨Z3271,(R (R Z7751 u44 44) u108 108),Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3300,(R (R Z7826 u44 44) u108 108),(R u1 Z17 1)⟩,⟨Z787,Z4348,Z787,Z787⟩,⟨Z1535,Z6112,Z1535,Z1535⟩,⟨(R u57 Z2497 57),Z7000,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨Z191,Z3493,Z191,Z191⟩,⟨(R u116 Z1022 116),(R (R Z4735 u8 8) u72 72),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1650,(R Z6360 u82 82),Z1650,Z1650⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7156 u44 44) u108 108),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3724,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1199,(R (R Z4849 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u101 Z1898 101),(R (R Z6651 u44 44) u108 108),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2934 121),(R (R (R Z7377 u44 44) u108 108) u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z681,Z3881,Z681,Z681⟩,⟨(R u91 Z1390 91),(R Z5204 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2278 37),Z6826,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3166,(R Z7536 u82 82),Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3339,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z822,Z4460,Z822,Z822⟩,⟨Z1551,(R Z6179 u82 82),Z1551,Z1551⟩,⟨(R u116 Z2570 116),Z7043,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R Z321 u8 8),Z3568,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z4761 u8 8) u72 72),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6394 u82 82),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2797,Z7197,Z2797,Z2797⟩⟩,⟨⟨Z567,Z3764,Z567,Z567⟩,⟨Z1228,(R (R Z4874 u8 8) u72 72),Z1228,Z1228⟩,⟨(R u101 Z1997 101),(R Z6717 u82 82),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2951 57),Z7425,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z705,(R (R Z4004 u8 8) u72 72),Z705,Z705⟩,⟨(R u91 Z1422 91),Z5805,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2335,(R Z6871 u110 110),Z2335,Z2335⟩,⟨Z3202,(R (R Z7645 u44 44) u108 108),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3385,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z892,Z4544,Z892,Z892⟩,⟨(R u91 Z1586 91),(R (R Z6267 u44 44) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2646,Z7071,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z424 1),Z3613,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u85 Z1130 85),(R (R Z4788 u8 8) u72 72),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1791,(R Z6509 u110 110),Z1791,Z1791⟩,⟨Z2827,Z7248,Z2827,Z2827⟩⟩,⟨⟨(R Z613 u108 108),Z3816,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4917 u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2102 121),(R Z6750 u82 82),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2998,Z7458,Z2998,Z2998⟩⟩,⟨⟨Z733,Z4060,Z733,Z733⟩,⟨(R u85 Z1475 85),(R Z5973 u82 82),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2403,Z6917,Z2403,Z2403⟩,⟨Z3258,Z7703,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3441,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z967 91),Z4684,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1627,Z6314,Z1627,Z1627⟩,⟨(R (R u116 Z2699 116) u120 120),Z7108,(R (R u116 Z2699 116) u120 120),(R (R u116 Z2699 116) u120 120)⟩⟩,⟨⟨Z484,Z3653,Z484,Z484⟩,⟨(R u85 Z1175 85),(R (R Z4813 u8 8) u72 72),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u116 (R u104 Z1850 104) 116),(R (R (R Z6630 u44 44) u108 108) u110 110),(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨Z2868,(R Z7301 u110 110),Z2868,Z2868⟩⟩,⟨⟨Z660,Z3841,Z660,Z660⟩,⟨(R Z1358 u82 82),Z5090,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R Z2167 u108 108),Z6788,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u57 Z3110 57),(R Z7501 u82 82),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z761,Z4184,Z761,Z761⟩,⟨Z1513,Z6010,Z1513,Z1513⟩,⟨Z2432,(R Z6949 u82 82),Z2432,Z2432⟩,⟨Z3275,Z7767,Z3275,Z3275⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3309,(R Z7835 u110 110),(R u65 Z22 65)⟩,⟨(R Z798 u8 8),Z4368,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1539,Z6131,Z1539,Z1539⟩,⟨Z2541,(R (R Z7017 u44 44) u108 108),Z2541,Z2541⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3509,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u116 Z1034 116),(R (R Z4742 u8 8) u72 72),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1654,(R (R (R Z6374 u44 44) u82 82) u108 108),Z1654,Z1654⟩,⟨Z2760,Z7176,Z2760,Z2760⟩⟩,⟨⟨Z534,Z3745,Z534,Z534⟩,⟨Z1206,(R (R Z4856 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u37 Z1969 37),(R Z6662 u110 110),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2939 121),(R (R Z7382 u44 44) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z685,Z3886,Z685,Z685⟩,⟨Z1394,Z5433,Z1394,Z1394⟩,⟨(R u37 Z2287 37),Z6834,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3175,(R (R (R Z7550 u44 44) u82 82) u108 108),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3353,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z828 u72 72),Z4472,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1558 27),Z6194,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2581 116),Z7048,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨Z326,Z3575,Z326,Z326⟩,⟨Z1108,(R (R Z4765 u8 8) u72 72),Z1108,Z1108⟩,⟨(R Z1735 u38 38),Z6449,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2804 u102 102),(R Z7205 u82 82),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z579,Z3780,Z579,Z579⟩,⟨(R Z1249 u120 120),(R (R Z4886 u8 8) u72 72),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R (R u104 (R Z2058 u102 102) 104) u120 120),Z6733,(R (R u104 (R Z2058 u102 102) 104) u120 120),(R (R u104 (R Z2058 u102 102) 104) u120 120)⟩,⟨(R u57 Z2955 57),Z7431,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z714,(R (R Z4016 u8 8) u72 72),Z714,Z714⟩,⟨(R u91 Z1426 91),(R Z5870 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2345,Z6877,Z2345,Z2345⟩,⟨(R Z3208 u110 110),(R (R (R Z7667 u44 44) u108 108) u110 110),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3401,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z901,Z4584,Z901,Z901⟩,⟨(R u91 Z1596 91),Z6282,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2681 116),(R Z7076 u110 110),(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3619,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1137,(R (R Z4796 u8 8) u72 72),Z1137,Z1137⟩,⟨Z1814,(R (R Z6542 u44 44) u108 108),Z1814,Z1814⟩,⟨Z2831,(R (R Z7258 u44 44) u108 108),Z2831,Z2831⟩⟩,⟨⟨(R Z617 u108 108),Z3823,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1323,Z4957,Z1323,Z1323⟩,⟨Z2117,(R Z6758 u110 110),Z2117,Z2117⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7471 u44 44) u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z739,(R Z4108 u120 120),Z739,Z739⟩,⟨Z1483,Z5990,Z1483,Z1483⟩,⟨Z2411,(R (R Z6925 u44 44) u108 108),Z2411,Z2411⟩,⟨Z3263,(R (R Z7716 u44 44) u108 108),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z151,Z3447,Z151,Z151⟩,⟨(R u91 Z979 91),Z4700,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1635,(R (R Z6324 u44 44) u108 108),Z1635,Z1635⟩,⟨(R u37 Z2708 37),Z7118,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z496,Z3665,Z496,Z496⟩,⟨Z1180,(R (R Z4823 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u104 Z1857 104),(R (R Z6634 u44 44) u108 108),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2884 u40 40) u52 52),(R (R Z7314 u82 82) u110 110),(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩⟩,⟨⟨(R Z669 u69 69),Z3860,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1377 27),(R Z5144 u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2181,(R Z6795 u82 82),Z2181,Z2181⟩,⟨(R u121 Z3132 121),(R Z7509 u82 82),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z768,(R Z4240 u120 120),Z768,Z768⟩,⟨Z1519,Z6062,Z1519,Z1519⟩,⟨Z2438,(R Z6958 u82 82),Z2438,Z2438⟩,⟨Z3279,(R (R Z7780 u44 44) u108 108),Z3279,Z3279⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36649 ok36649)
