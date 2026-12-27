import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s21185 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8486276978811053899804) (lf 57349) (lf 57349)) (node (lf 128105521160329) (lf 9298059838636526469184) (lf 128105521160329) (lf 128105521160329)) (node (lf 51132995510293) (lf 1062930883167813646) (lf 51132995510293) (lf 51132995510293)) (lf 70926889361469)) (node (node (lf 900812294652502150) (lf 7084387480700872769566) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3288719401) (lf 1135030259722092640) (lf 3288719401) (lf 3288719401)) (node (lf 12913153249393756520478) (lf 129749754937358) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3244301)) (node (node (lf 1253401) (lf 9371900844932887904296) (lf 1253401) (lf 1253401)) (node (lf 8120639529) (lf 1466462) (lf 8120639529) (lf 8120639529)) (node (lf 136904835916005) (lf 11811930160) (lf 136904835916005) (lf 136904835916005)) (lf 3522881)) (node (node (lf 1335331) (lf 900815590502498350) (lf 1335331) (lf 1335331)) (node (lf 11806492703664705568816) (lf 9395355660) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 2023603) (lf 1062970465587003434) (lf 2023603) (lf 2023603)) (lf 3539321))) (node (node (node (lf 89070240841860) (lf 8412553052910864777244) (lf 89070240841860) (lf 89070240841860)) (node (lf 33538124898341) (lf 1026926275673751616) (lf 33538124898341) (lf 33538124898341)) (node (lf 48934106603545) (lf 770062) (lf 48934106603545) (lf 48934106603545)) (lf 140754603131070)) (node (node (lf 9961448981879698046982) (lf 9298113863140357341214) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 97318457409704) (lf 1135033558256975974) (lf 97318457409704) (lf 97318457409704)) (node (lf 59930162520133) (lf 738671707312914452) (lf 59930162520133) (lf 59930162520133)) (lf 3293461)) (node (node (lf 1269787) (lf 7822203208151649861676) (lf 1269787) (lf 1269787)) (node (lf 94905178124557991190806554) (lf 135801497911344) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7449960491) (lf 770116) (lf 7449960491) (lf 7449960491)) (lf 3244363)) (node (node (lf 88255274414894044026257412) (lf 7822320306140008218676) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 55531042054213) (lf 96766418878476) (lf 55531042054213) (lf 55531042054213)) (node (lf 7852564565) (lf 127550328864836) (lf 7852564565) (lf 7852564565)) (lf 954858784151855150))) (node (node (node (lf 11074117765) (lf 8486529180390187106332) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511141) (lf 9371900862525073948744) (lf 103915728511141) (lf 103915728511141)) (node (lf 103972048106303450790821912) (lf 7382319118) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 70926620958785)) (node (node (lf 10403111059) (lf 774711502401011752) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025198314593337364) (lf 1466382) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1099008067021611172) (lf 127553684439066) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3375401)) (node (node (lf 51129237069845) (lf 9150539918246993887276) (lf 51129237069845) (lf 51129237069845)) (node (lf 95509714816837451367415836) (lf 792708304429236232) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16913375404) (lf 901208) (lf 16913375404) (lf 16913375404)) (lf 3342687)) (node (node (lf 6912548903) (lf 1135006070466281524) (lf 6912548903) (lf 6912548903)) (node (lf 57729259986953) (lf 738667311011233804) (lf 57729259986953) (lf 57729259986953)) (node (lf 2040055) (lf 1153049056546455640) (lf 2040055) (lf 2040055)) (lf 8265096191712208519192))) (node (node (node (lf 2751537157) (lf 9150341752166807830558) (lf 2751537157) (lf 2751537157)) (node (lf 61026184060971) (lf 9298185950421209350228) (lf 61026184060971) (lf 61026184060971)) (node (lf 105181121531399715726983196) (lf 120952453644302) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 1157563659344150720)) (node (node (lf 117110136316053) (lf 9371783751342576058408) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515671) (lf 11811577904) (lf 1515671) (lf 1515671)) (node (lf 62129454243881) (lf 11811553322) (lf 62129454243881) (lf 62129454243881)) (lf 3473717)) (node (node (lf 121508719730837) (lf 8264979110216524578862) (lf 121508719730837) (lf 121508719730837)) (node (lf 8523341883) (lf 127552476479496) (lf 8523341883) (lf 8523341883)) (node (lf 70926084186217) (lf 792723697592254500) (lf 70926084186217) (lf 70926084186217)) (lf 3309935)) (node (node (lf 57727112224777) (lf 1008908578629353530) (lf 57727112224777) (lf 57727112224777)) (node (lf 6241755149) (lf 990868890010189836) (lf 6241755149) (lf 6241755149)) (lf 1153058410315186360) (lf 711654510547943452)))) (node (node (node (node (lf 155655) (lf 9371720694350722990108) (lf 155655) (lf 155655)) (node (lf 8560118009301034123400) (lf 9298113881832055013440) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 120960574963860) (lf 84666958954510) (lf 120960574963860) (lf 120960574963860)) (lf 114852675792889672658288700)) (node (node (lf 221195) (lf 9297996769550045495326) (lf 221195) (lf 221195)) (node (lf 3288703017) (lf 9372081019704308629600) (lf 3288703017) (lf 3288703017)) (node (lf 53332690051161) (lf 9932455956) (lf 53332690051161) (lf 53332690051161)) (lf 3162383)) (node (node (lf 10330428896601853558792) (lf 9298185926231953539112) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12416622745) (lf 16577790056) (lf 12416622745) (lf 12416622745)) (node (lf 136904835899593) (lf 12617023548) (lf 136904835899593) (lf 136904835899593)) (lf 3227973)) (node (node (lf 15235063971) (lf 9150611976940543574062) (lf 15235063971) (lf 15235063971)) (node (lf 106115557171377) (lf 1044912086343335948) (lf 106115557171377) (lf 106115557171377)) (node (lf 1859795) (lf 990888681219342384) (lf 1859795) (lf 1859795)) (lf 3391869))) (node (node (node (lf 2483101701) (lf 9297996768450533867548) (lf 2483101701) (lf 2483101701)) (node (lf 59927477723179) (lf 1035933474928508992) (lf 59927477723179) (lf 59927477723179)) (node (lf 48934106505241) (lf 17180917774) (lf 48934106505241) (lf 48934106505241)) (lf 70927023841393)) (node (node (lf 3288440841) (lf 1026907583976079390) (lf 3288440841) (lf 3288440841)) (node (lf 483379) (lf 1144050653250650224) (lf 483379) (lf 483379)) (node (lf 59930162274341) (lf 1062930883168223252) (lf 59930162274341) (lf 59930162274341)) (lf 3490073)) (node (node (lf 50031738724379) (lf 7822230229749414133804) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126003273486450842) (lf 12013060164) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 62129722662989) (lf 17180917828) (lf 62129722662989) (lf 62129722662989)) (lf 3162451)) (node (node (lf 99517413531813) (lf 8265105214304626065460) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115941660810297348) (lf 9395961868) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16712114405) (lf 1153042459476590660) (lf 16712114405) (lf 16712114405)) (lf 9150296712871999160344))) (node (node (node (lf 1543577607) (lf 9371972895929856196636) (lf 1543577607) (lf 1543577607)) (node (lf 130304812916909) (lf 9150611991234194735176) (lf 130304812916909) (lf 130304812916909)) (node (lf 8255152219) (lf 96762929217550) (lf 8255152219) (lf 8255152219)) (lf 141304359002337)) (node (node (lf 83417800140907063963435012) (lf 8412499016312405999656) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103915996881045) (lf 127555362160654) (lf 103915996881045) (lf 103915996881045)) (node (lf 108203214782563847118798886) (lf 11006197796) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195179)) (node (node (lf 33537050976269) (lf 8486529189186280128556) (lf 33537050976269) (lf 33537050976269)) (node (lf 139101174472891) (lf 81372987424776) (lf 139101174472891) (lf 139101174472891)) (node (lf 69826438291503) (lf 129757136912476) (lf 69826438291503) (lf 69826438291503)) (lf 3408231)) (node (node (lf 11342766215) (lf 9150449853951027707962) (lf 11342766215) (lf 11342766215)) (node (lf 57730333745161) (lf 846753699786473484) (lf 57730333745161) (lf 57730333745161)) (node (lf 2039929) (lf 1062970465721352284) (lf 2039929) (lf 2039929)) (lf 8265105198911463276568))) (node (node (node (lf 79791760605869319544422404) (lf 7084333437505344225310) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 91276186993368266130636814) (lf 1117009263874408532) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 139103322218653) (lf 140746078863374) (lf 139103322218653) (lf 139103322218653)) (lf 3260675)) (node (node (lf 7822230218758660702340) (lf 864783494948585512) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564839) (lf 16577429564) (lf 1564839) (lf 1564839)) (node (lf 66528037642341) (lf 720938) (lf 66528037642341) (lf 66528037642341)) (lf 3391803)) (node (node (lf 990895282651873420) (lf 7822284274044454305838) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575599) (lf 738665111585325064) (lf 12953575599) (lf 12953575599)) (node (lf 13577380161132188991536) (lf 8707655926492527198244) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3482023)) (node (node (lf 92919941079177) (lf 9298185936127558189114) (lf 92919941079177) (lf 92919941079177)) (node (lf 5839167571) (lf 8707854071681992327180) (lf 5839167571) (lf 5839167571)) (lf 8389615675) (lf 8412471988117571960860)))) (node (node (node (node (lf 548899) (lf 7895990175650529263644) (lf 548899) (lf 548899)) (node (lf 90068884532267570048622602) (lf 9298122889031309770816) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 52232775721031) (lf 11006148622) (lf 52232775721031) (lf 52232775721031)) (lf 139104127525053)) (node (node (lf 81000834017453136196747268) (lf 9150449838557864919070) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7583703081) (lf 9371981942711529554020) (lf 7583703081) (lf 7583703081)) (node (lf 1859683) (lf 9932685332) (lf 1859683) (lf 1859683)) (lf 3408145)) (node (node (lf 84122774184073) (lf 9298194933431208296488) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416524441) (lf 846766893926080548) (lf 12416524441) (lf 12416524441)) (node (lf 1117020816129425608) (lf 12617236540) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3162439)) (node (node (lf 29139809902627) (lf 9298276001523035996206) (lf 29139809902627) (lf 29139809902627)) (node (lf 1153027620231151800) (lf 666609715228344332) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 2007157) (lf 1044931877553291312) (lf 2007157) (lf 2007157)) (lf 3359103))) (node (node (node (lf 4630618117) (lf 900805694897848348) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416805) (lf 1135012667536048192) (lf 59926672416805) (lf 59926672416805)) (node (lf 66526426865737) (lf 1062939679260966926) (lf 66526426865737) (lf 66526426865737)) (lf 70927023808577)) (node (node (lf 149536802701320) (lf 1116979577060458526) (lf 149536802701320) (lf 149536802701320)) (node (lf 1532083) (lf 738665109102297096) (lf 1532083) (lf 1532083)) (node (lf 130307766132901) (lf 10335109146) (lf 130307766132901) (lf 130307766132901)) (lf 3277083)) (node (node (lf 85232590957988797898440714) (lf 864785693971841068) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723570860085) (lf 127555362160710) (lf 68723570860085) (lf 68723570860085)) (node (lf 110016824881924623630630988) (lf 15570108486) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3277145)) (node (node (lf 6641602578041397330052) (lf 9150593965840568942644) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027664485213765386246) (lf 129751768203276) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16980549845) (lf 127550328864838) (lf 16980549845) (lf 16980549845)) (lf 7896017195049270280216))) (node (node (node (lf 4764917767) (lf 1116978477548830748) (lf 4764917767) (lf 4764917767)) (node (lf 130303739076749) (lf 1135017065582559304) (lf 130303739076749) (lf 130303739076749)) (node (lf 68725718605909) (lf 103358656905230) (lf 68725718605909) (lf 68725718605909)) (lf 141304224751841)) (node (node (lf 83418980840616371454885892) (lf 7084360464600666636328) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9002857885867424759956) (lf 98416223354900) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135255434215590) (lf 11006427172) (lf 135255434215590) (lf 135255434215590)) (lf 3326251)) (node (node (lf 86322065875085) (lf 9298194935630231552044) (lf 86322065875085) (lf 86322065875085)) (node (lf 9298010295745849426076) (lf 9127149576) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 13503584177088541540398) (lf 901214) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3195245)) (node (node (lf 11745419399) (lf 7896161328929044070458) (lf 11745419399) (lf 11745419399)) (node (lf 745539) (lf 8707655913298387664908) (lf 745539) (lf 745539)) (lf 113643749955258445950812216) (lf 9150593950447406153752))) (node (node (node (lf 92919001325701) (lf 7896017198347805163550) (lf 92919001325701) (lf 92919001325701)) (node (lf 11812593830) (lf 9372062998708729348180) (lf 11812593830) (lf 11812593830)) (node (lf 138553499295900) (lf 1044956066809085966) (lf 138553499295900) (lf 138553499295900)) (lf 3514795)) (node (node (lf 2080563219) (lf 8412616109902717845544) (lf 2080563219) (lf 2080563219)) (node (lf 2023591) (lf 2023492) (lf 2023591) (lf 2023591)) (node (lf 66527500738601) (lf 15838576682) (lf 66527500738601) (lf 66527500738601)) (lf 3244349)) (node (node (lf 34636696870927) (lf 864786793483468846) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819325087) (lf 1044909887320522760) (lf 12819325087) (lf 12819325087)) (node (lf 2023669) (lf 846773490995822634) (lf 2023669) (lf 2023669)) (lf 3539315)) (node (node (lf 101716705222821) (lf 1116994970223247418) (lf 101716705222821) (lf 101716705222821)) (node (lf 14430150867) (lf 9932275726) (lf 14430150867) (lf 14430150867)) (lf 16980598971) (lf 9297915703657241051164)))) (node (node (node (node (lf 1335429) (lf 9297942725255005323292) (lf 1335429) (lf 1335429)) (node (lf 26941055131685) (lf 9150593972437638709312) (lf 26941055131685) (lf 26941055131685)) (node (lf 16510541974) (lf 557070) (lf 16510541974) (lf 16510541974)) (lf 70927023726687)) (node (node (lf 11544002701) (lf 9298059819944828796958) (lf 11544002701) (lf 11544002701)) (node (lf 106114751783085) (lf 9298276031209849946212) (lf 106114751783085) (lf 106114751783085)) (node (lf 15369789603) (lf 127553281785876) (lf 15369789603) (lf 15369789603)) (lf 3178773)) (node (node (lf 101165338640532) (lf 9298275998224501112872) (lf 101165338640532) (lf 101165338640532)) (node (lf 33539064422427) (lf 12013043754) (lf 33539064422427) (lf 33539064422427)) (node (lf 1117020816129196200) (lf 140750105870396) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3293511)) (node (node (lf 55528894308389) (lf 9297996781644673400884) (lf 55528894308389) (lf 55528894308389)) (node (lf 565315) (lf 84671790792716) (lf 565315) (lf 565315)) (node (lf 8121131061) (lf 8707908141265799938108) (lf 8121131061) (lf 8121131061)) (lf 3473791))) (node (node (node (lf 9463472261) (lf 954848890426392604) (lf 9463472261) (lf 9463472261)) (node (lf 33538124849165) (lf 9372081002112122585152) (lf 33538124849165) (lf 33538124849165)) (node (lf 66526963769369) (lf 5905924110) (lf 66526963769369) (lf 66526963769369)) (lf 70926889590897)) (node (node (lf 5570256915) (lf 6420241649148895789096) (lf 5570256915) (lf 5570256915)) (node (lf 31339638464533) (lf 1112492471449255948) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003074085041039229092) (lf 10335338522) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3178789)) (node (node (lf 102265185853586) (lf 9150485875051465343020) (lf 102265185853586) (lf 102265185853586)) (node (lf 68723570810909) (lf 693629111150690312) (lf 68723570810909) (lf 68723570810909)) (node (lf 139104127590573) (lf 14764703832) (lf 139104127590573) (lf 139104127590573)) (lf 3293533)) (node (node (lf 8412526040113556504708) (lf 9298185932829023305780) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 6493992581253686394892) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443416757) (lf 1153049056546455622) (lf 16443416757) (lf 16443416757)) (lf 7822320290746845429784))) (node (node (node (lf 91269532549255) (lf 9372062967922403770396) (lf 91269532549255) (lf 91269532549255)) (node (lf 1062952877965025420) (lf 9150548947436481200212) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 68725987057693) (lf 5906137102) (lf 68725987057693) (lf 68725987057693)) (lf 1157564759124410592)) (node (node (lf 86321931657349) (lf 8486340035802906968104) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123072213014) (lf 11006271524) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 57731273498697) (lf 127554355527716) (lf 57731273498697) (lf 57731273498697)) (lf 3211569)) (node (node (lf 121506572230797) (lf 8412526041208705155118) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362592287) (lf 9127378952) (lf 4362592287) (lf 4362592287)) (node (lf 62129856946225) (lf 140753058660456) (lf 62129856946225) (lf 62129856946225)) (lf 3342701)) (node (node (lf 26940786647049) (lf 9298113878533520130106) (lf 26940786647049) (lf 26940786647049)) (node (lf 6241755205) (lf 1152998479011282956) (lf 6241755205) (lf 6241755205)) (lf 1153058410315284712) (lf 9298275989428408090648))) (node (node (node (lf 756688309476966532) (lf 810734801861902366) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1450033) (lf 1117010363386036310) (lf 1450033) (lf 1450033)) (node (lf 69825498701855) (lf 7382745102) (lf 69825498701855) (lf 69825498701855)) (lf 3211529)) (node (node (lf 14429659287) (lf 8486457129393218813992) (lf 14429659287) (lf 14429659287)) (node (lf 8120639541) (lf 720947) (lf 8120639541) (lf 8120639541)) (node (lf 62129453998121) (lf 11811717168) (lf 62129453998121) (lf 62129453998121)) (lf 3408193)) (node (node (lf 10671571094) (lf 7822320302841473335342) (lf 10671571094) (lf 10671571094)) (node (lf 17114325151) (lf 1062924286098456584) (lf 17114325151) (lf 17114325151)) (node (lf 2007219) (lf 1044938474622779434) (lf 2007219) (lf 2007219)) (lf 3424633)) (node (node (lf 128104447385737) (lf 9372062984415078187066) (lf 128104447385737) (lf 128104447385737)) (node (lf 51133264076869) (lf 81368424022030) (lf 51133264076869) (lf 51133264076869)) (lf 68727732019293) (lf 7379472334386467536924))))) (node (node (node (node (node (lf 155653) (lf 774704905331245084) (lf 155653) (lf 155653)) (node (lf 6789194545579406164104) (lf 8412670166292385923136) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 102762974726248130400632852) (lf 81371242594318) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 68727329366109)) (node (node (lf 900812294652502148) (lf 8412553054010376405022) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 62125695688745) (lf 1144037459111051360) (lf 62125695688745) (lf 62125695688745)) (node (lf 12913288357932669026334) (lf 140746079191054) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3260685)) (node (node (lf 48929945346069) (lf 8486529186987256873000) (lf 48929945346069) (lf 48929945346069)) (node (lf 8120639513) (lf 15570108467) (lf 8120639513) (lf 8120639513)) (node (lf 128108608659657) (lf 127555160834096) (lf 128108608659657) (lf 128108608659657)) (lf 3547567)) (node (node (lf 2885984291) (lf 954858786031042606) (lf 2885984291) (lf 2885984291)) (node (lf 106115691421873) (lf 738667307118739468) (lf 106115691421873) (lf 106115691421873)) (node (lf 2056419) (lf 1062977062656868394) (lf 2056419) (lf 2056419)) (lf 3187075))) (node (node (node (lf 1089541) (lf 8486340029205837201436) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 9150611986836148224064) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526963769431) (lf 15570108430) (lf 66526963769431) (lf 66526963769431)) (lf 140204511772862)) (node (node (lf 1006739465) (lf 8412679154799943008286) (lf 1006739465) (lf 1006739465)) (node (lf 105564995961000) (lf 9298276032309361573990) (lf 105564995961000) (lf 105564995961000)) (node (lf 59930430971973) (lf 8117360107336654782484) (lf 59930430971973) (lf 59930430971973)) (lf 3326229)) (node (node (lf 32437673631771) (lf 8264925065921484406828) (lf 32437673631771) (lf 32437673631771)) (node (lf 105016045559963) (lf 103366106054716) (lf 105016045559963) (lf 105016045559963)) (node (lf 7181459499) (lf 15570108484) (lf 7181459499) (lf 7181459499)) (lf 3260747)) (node (node (lf 99517145063587) (lf 7896107282434980642868) (lf 99517145063587) (lf 99517145063587)) (node (lf 97926681115943860034904130) (lf 103363488743436) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852564533) (lf 129749620555844) (lf 7852564533) (lf 7852564533)) (lf 1135002771931029550))) (node (node (node (lf 11074183301) (lf 1026906484464451612) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 963880278936961096) (lf 97318390243469) (lf 97318390243469)) (node (lf 103972048137830297584074776) (lf 140746078633998) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 70926084087873)) (node (node (lf 7748434236364146507923) (lf 6862972514117985091624) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568007182266614972436) (lf 974862) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1892455) (lf 129752707727386) (lf 1892455) (lf 1892455)) (lf 3424553)) (node (node (lf 33537051025421) (lf 9298113870836938735660) (lf 33537051025421) (lf 33537051025421)) (node (lf 95509714830349899516968988) (lf 846751500762988552) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 69826572574823) (lf 17180917848) (lf 69826572574823) (lf 69826572574823)) (lf 3514795)) (node (node (lf 6912598055) (lf 1144013269855240244) (lf 6912598055) (lf 6912598055)) (node (lf 57730333745221) (lf 8707601870102859120652) (lf 57730333745221) (lf 57730333745221)) (node (lf 2089207) (lf 8707908158857985982556) (lf 2089207) (lf 2089207)) (lf 954846691403137048))) (node (node (node (lf 2751668233) (lf 9297915704756752678942) (lf 2751668233) (lf 2751668233)) (node (lf 61026184060943) (lf 1035944470044786772) (lf 61026184060943) (lf 61026184060943)) (node (lf 105181121517887267174711324) (lf 6308806670) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 3162371)) (node (node (lf 117110136348821) (lf 7822284270745919422504) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564851) (lf 12013928496) (lf 1564851) (lf 1564851)) (node (lf 66527500755017) (lf 12616957994) (lf 66527500755017) (lf 66527500755017)) (lf 3359031)) (node (node (lf 121508719730829) (lf 9150422825756193669166) (lf 121508719730829) (lf 121508719730829)) (node (lf 8523341871) (lf 129751499767816) (lf 8523341871) (lf 8523341871)) (node (lf 62129722695729) (lf 846766893926006820) (lf 62129722695729) (lf 62129722695729)) (lf 3342703)) (node (node (lf 89464347826477860678582308) (lf 9150593969139103825978) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 7315496973) (lf 1044912086343942156) (lf 7315496973) (lf 7315496973)) (lf 2056315) (lf 6346436651858344083484)))) (node (node (node (node (lf 286727) (lf 6862972507520915324956) (lf 286727) (lf 286727)) (node (lf 32438747504683) (lf 9371900858127027437632) (lf 32438747504683) (lf 32438747504683)) (node (lf 134154714497172) (lf 84667093172238) (lf 134154714497172) (lf 134154714497172)) (lf 141304224653533)) (node (node (lf 352267) (lf 9371783745845017919518) (lf 352267) (lf 352267)) (node (lf 62125695672361) (lf 1035953266137808996) (lf 62125695672361) (lf 62125695672361)) (node (lf 70925010329689) (lf 96766955749396) (lf 70925010329689) (lf 70925010329689)) (lf 3211535)) (node (node (lf 10330573011789929414664) (lf 9371972902526925963304) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16711622837) (lf 901171) (lf 16711622837) (lf 16711622837)) (node (lf 136904835899561) (lf 12617039932) (lf 136904835899561) (lf 136904835899561)) (lf 3260741)) (node (node (lf 15235080355) (lf 9298185929530488422446) (lf 15235080355) (lf 15235080355)) (node (lf 141300197728433) (lf 1062926485121253388) (lf 141300197728433) (lf 141300197728433)) (node (lf 1859763) (lf 8560280138883256778800) (lf 1859763) (lf 1859763)) (lf 3416479))) (node (node (node (lf 4630585349) (lf 9371783744745506291740) (lf 4630585349) (lf 4630585349)) (node (lf 59926403964941) (lf 9150620994035402981440) (lf 59926403964941) (lf 59926403964941)) (node (lf 66526426882073) (lf 90164517175310) (lf 66526426882073) (lf 66526426882073)) (lf 70927023841345)) (node (node (lf 1225005487863463944) (lf 9298185920734395400222) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 417827) (lf 1144052852273938544) (lf 417827) (lf 417827)) (node (lf 107598678076773038304280612) (lf 1062930883168370708) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162395)) (node (node (lf 85231410240267290920763402) (lf 9371756731943835041836) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1548349) (lf 127555362160708) (lf 1548349) (lf 1548349)) (node (lf 62129722662957) (lf 720966) (lf 62129722662957) (lf 62129722662957)) (lf 3227987)) (node (node (lf 125906229469349) (lf 9150548929844295155764) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681115943859833552900) (lf 120955675049996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16712114389) (lf 1153049056546455620) (lf 16712114389) (lf 16712114389)) (lf 6420241640352802766872))) (node (node (node (lf 2617319431) (lf 1035913683719208988) (lf 2617319431) (lf 2617319431)) (node (lf 130304007577741) (lf 1035937872975020104) (lf 130304007577741) (lf 130304007577741)) (node (lf 6241869851) (lf 990888681219162126) (lf 6241869851) (lf 6241869851)) (lf 141304358969569)) (node (node (lf 83418980732527781374738436) (lf 9150368779262130241576) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702322458773) (lf 127551335628814) (lf 134702322458773) (lf 134702322458773)) (node (lf 135255501365474) (lf 96768029491236) (lf 135255501365474) (lf 135255501365474)) (lf 3244331)) (node (node (lf 51129237020685) (lf 9150611975841031946284) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115557138605) (lf 8707529810309797806088) (lf 106115557138605) (lf 106115557138605)) (node (lf 13503584177088541573222) (lf 14764851292) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3424615)) (node (node (lf 15503532199) (lf 9298023806540972556346) (lf 15503532199) (lf 15503532199)) (node (lf 15638012041) (lf 76971719868428) (lf 15638012041) (lf 15638012041)) (lf 70926621024345) (lf 963853890657894424))) (node (node (node (lf 92919001325703) (lf 7379481342685233922078) (lf 92919001325703) (lf 92919001325703)) (node (lf 91277957943850287122169894) (lf 1135023662652325972) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 138553499295956) (lf 120952453791758) (lf 138553499295956) (lf 138553499295956)) (lf 3293443)) (node (node (lf 7822230220957683957892) (lf 9298023796645367906344) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564823) (lf 557107) (lf 1564823) (lf 1564823)) (node (lf 62129454227529) (lf 14764703786) (lf 62129454227529) (lf 62129454227529)) (lf 3506491)) (node (node (lf 990895282651824268) (lf 7896071250339426730030) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12953575583) (lf 8117306057544056471560) (lf 12953575583) (lf 12953575583)) (node (lf 1007733) (lf 90166262431780) (lf 1007733) (lf 1007733)) (lf 3539313)) (node (node (lf 97318121824393) (lf 9371972912422530613306) (lf 97318121824393) (lf 97318121824393)) (node (lf 6107603027) (lf 1044912086343991308) (lf 6107603027) (lf 6107603027)) (lf 8523833435) (lf 8486258964412544385052)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412499009715336232988) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884532266470469812234) (lf 9371909865326282195008) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16510542034) (lf 344078) (lf 16510542034) (lf 16510542034)) (lf 9445872513899808129212)) (node (node (lf 94568470126724) (lf 9298023791147809767454) (lf 94568470126724) (lf 94568470126724)) (node (lf 7583834161) (lf 1117018059967430756) (lf 7583834161) (lf 7583834161)) (node (lf 6913040483) (lf 9932832788) (lf 6913040483) (lf 6913040483)) (lf 3440913)) (node (node (lf 101715094446217) (lf 9371981909726180720680) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622825) (lf 98417297096740) (lf 16711622825) (lf 16711622825)) (node (lf 1117020816129425576) (lf 127555966140476) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3211591)) (node (node (lf 29140078370853) (lf 9372080992216517935150) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620231151792) (lf 8117234002149041668108) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8389599349) (lf 990895278289092668) (lf 8389599349) (lf 8389599349)) (lf 3383707))) (node (node (node (lf 2483200005) (lf 9150485866255372320796) (lf 2483200005) (lf 2483200005)) (node (lf 33538393350157) (lf 1144019866925006912) (lf 33538393350157) (lf 33538393350157)) (node (lf 48933972287513) (lf 90167335747598) (lf 48933972287513) (lf 48933972287513)) (lf 70927023743073)) (node (node (lf 1204243) (lf 1134993975838375966) (lf 1204243) (lf 1204243)) (node (lf 1466531) (lf 12013633548) (lf 1466531) (lf 1466531)) (node (lf 134705812644005) (lf 96767358402586) (lf 134705812644005) (lf 134705812644005)) (lf 3293467)) (node (node (lf 837756402579759250) (lf 8412616112101741101100) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 33539064438813) (lf 127555362160728) (lf 33539064438813) (lf 33539064438813)) (node (lf 110016382146554406048989228) (lf 15838576710) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3178845)) (node (node (lf 8412526040113757855906) (lf 9298167918430513791028) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12027736542807803314182) (lf 9396142092) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16980549813) (lf 1044956066809086022) (lf 16980549813) (lf 16980549813)) (lf 9297969744653746339864))) (node (node (node (lf 4765048839) (lf 1134992876326748188) (lf 4765048839) (lf 4765048839)) (node (lf 130304812884109) (lf 9372081006510169096264) (lf 130304812884109) (lf 130304812884109)) (node (lf 68725718605853) (lf 103359999082510) (lf 68725718605853) (lf 68725718605853)) (lf 141304224751809)) (node (node (lf 83418980840616371656237060) (lf 9297969753449839362088) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9002839869819446395028) (lf 10335182874) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1908841) (lf 11006574628) (lf 1908841) (lf 1908841)) (lf 3359023)) (node (node (lf 103914386186389) (lf 1135001672419770412) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564735) (lf 96766150443016) (lf 1564735) (lf 1564735)) (node (lf 13503584176538450182190) (lf 17180917854) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3244397)) (node (node (lf 15503581351) (lf 8412670162993851039802) (lf 15503581351) (lf 15503581351)) (node (lf 876611) (lf 8560136003903971360780) (lf 876611) (lf 876611)) (lf 113643491687329514818043960) (lf 9298185917435860516888))) (node (node (node (lf 110511187370117) (lf 8264952079822667284510) (lf 110511187370117) (lf 110511187370117)) (node (lf 12752126127) (lf 9372081013107238862932) (lf 12752126127) (lf 12752126127)) (node (lf 138553297895580) (lf 1062970465587003406) (lf 138553297895580) (lf 138553297895580)) (lf 3547567)) (node (node (lf 10268893331) (lf 8486403086197690269736) (lf 10268893331) (lf 10268893331)) (node (lf 9076653869361316282518) (lf 573491) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 57731139051561) (lf 901162) (lf 57731139051561) (lf 57731139051561)) (lf 3309885)) (node (node (lf 52228882915343) (lf 9150449847353957941294) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325179) (lf 74772696842248) (lf 17114325179) (lf 17114325179)) (node (lf 2056437) (lf 96761587040298) (lf 2056437) (lf 2056437)) (lf 3252619)) (node (node (lf 97318121808009) (lf 1135009369001164858) (lf 97318121808009) (lf 97318121808009)) (node (lf 14430134419) (lf 738671705165299726) (lf 14430134419) (lf 14430134419)) (lf 17114816699) (lf 9371702679952213475356)))) (node (node (node (node (lf 1204359) (lf 9371729701549977747484) (lf 1204359) (lf 1204359)) (node (lf 33538393350187) (lf 9298167925027583557696) (lf 33538393350187) (lf 33538393350187)) (node (lf 53332287348821) (lf 573454) (lf 53332287348821) (lf 53332287348821)) (lf 115457138711704186634747966)) (node (node (lf 94568470126724) (lf 8412670147600688250910) (lf 94568470126724) (lf 94568470126724)) (node (lf 106114751766697) (lf 9372063007504822370404) (lf 106114751766697) (lf 106114751766697)) (node (lf 15504007331) (lf 129752305074196) (lf 15504007331) (lf 15504007331)) (lf 3195157)) (node (node (lf 828746454143238280) (lf 9372080988917983051816) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 67624059232299) (lf 127550328561706) (lf 67624059232299) (lf 67624059232299)) (node (lf 1117020815994978472) (lf 573508) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3342663)) (node (node (lf 55528894341157) (lf 7822284277342989189172) (lf 55528894341157) (lf 55528894341157)) (node (lf 581699) (lf 6936669403027247153164) (lf 581699) (lf 581699)) (node (lf 8389566565) (lf 120952453644356) (lf 8389566565) (lf 8389566565)) (lf 3539327))) (node (node (node (lf 10000343173) (lf 9150539909450900865052) (lf 10000343173) (lf 10000343173)) (node (lf 59927477723173) (lf 8412670170690432434248) (lf 59927477723173) (lf 59927477723173)) (node (lf 66526426767385) (lf 120952453414926) (lf 66526426767385) (lf 66526426767385)) (lf 70926889590849)) (node (node (lf 10134659219) (lf 7822194198753371848744) (lf 10134659219) (lf 10134659219)) (node (lf 33538661720085) (lf 98415686483980) (lf 33538661720085) (lf 33538661720085)) (node (lf 1062977070778040484) (lf 10335485978) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3227941)) (node (node (lf 1286173) (lf 8265096202707324796972) (lf 1286173) (lf 1286173)) (node (lf 68723570745373) (lf 9126920200) (lf 68723570745373) (lf 68723570745373)) (node (lf 16913375460) (lf 770136) (lf 16913375460) (lf 16913375460)) (lf 3162463)) (node (node (lf 8412526040113757855876) (lf 9150620987438333214772) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 40136939708425) (lf 6936714439023520940044) (lf 40136939708425) (lf 40136939708425)) (node (lf 991351) (lf 1044956066809086040) (lf 991351) (lf 991351)) (lf 7896107267041817853976))) (node (node (node (lf 1122313) (lf 9372080982320913285148) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488437388) (lf 9371909876321398472788) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 68725718556701) (lf 127550328700942) (lf 68725718556701) (lf 68725718556701)) (lf 1157564759124410560)) (node (node (lf 99516339658901) (lf 837761897184313384) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515699) (lf 12013830180) (lf 1515699) (lf 1515699)) (node (lf 57731273498665) (lf 129753378816036) (lf 57731273498665) (lf 57731273498665)) (lf 3375413)) (node (node (lf 121508719730843) (lf 9150395804158429397038) (lf 121508719730843) (lf 121508719730843)) (node (lf 8523358271) (lf 9127526408) (lf 8523358271) (lf 8523358271)) (node (lf 70926084202601) (lf 15838593132) (lf 70926084202601) (lf 70926084202601)) (lf 3211631)) (node (node (lf 57727649128485) (lf 9150548933142830039098) (lf 57727649128485) (lf 57727649128485)) (node (lf 7315497029) (lf 76971720097804) (lf 7315497029) (lf 7315497029)) (lf 9445854497302812360888) (lf 6420178592157042720796))) (node (node (node (lf 900803497552822404) (lf 9150395795362336374814) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 26941189365801) (lf 9372081014206750490710) (lf 26941189365801) (lf 26941189365801)) (node (lf 69825364451359) (lf 140746079059982) (lf 69825364451359) (lf 69825364451359)) (lf 3326217)) (node (node (lf 14429642899) (lf 954855487496159272) (lf 14429642899) (lf 14429642899)) (node (lf 4362543145) (lf 1466456) (lf 4362543145) (lf 4362543145)) (node (lf 66527500509225) (lf 11811733552) (lf 66527500509225) (lf 66527500509225)) (lf 3440961)) (node (node (lf 104464276209814) (lf 7896107279136445759534) (lf 104464276209814) (lf 104464276209814)) (node (lf 9371810785588751483038) (lf 1044909887320686600) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 2056439) (lf 1062952873400696874) (lf 2056439) (lf 2056439)) (lf 3449251)) (node (node (lf 101716705222793) (lf 9372080998813587701818) (lf 101716705222793) (lf 101716705222793)) (node (lf 64327672078421) (lf 81368558239758) (lf 64327672078421) (lf 64327672078421)) (lf 68727732019261) (lf 7822194192156302082076))))) (node (node (node (node (node (lf 286725) (lf 9150359765465805717532) (lf 286725) (lf 286725)) (node (lf 8560118009301034123428) (lf 8486457142587358347328) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 102762974708232082422267924) (lf 1153002877057400846) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 68726792364093)) (node (node (lf 106507) (lf 837756399626174494) (lf 106507) (lf 106507)) (node (lf 4362477615) (lf 9298276029010826690656) (lf 4362477615) (lf 4362477615)) (node (lf 12913288357932668993566) (lf 84672327663636) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 3293453)) (node (node (lf 48929945329673) (lf 1026913081534218280) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953526453) (lf 15570722920) (lf 12953526453) (lf 12953526453)) (node (lf 136904835915977) (lf 129754184122416) (lf 136904835915977) (lf 136904835915977)) (lf 3178821)) (node (node (lf 2886000675) (lf 9150539919346505515054) (lf 2886000675) (lf 2886000675)) (node (lf 141300197744829) (lf 990868890009583628) (lf 141300197744829) (lf 141300197744829)) (node (lf 2056403) (lf 8707709976285125509168) (lf 2056403) (lf 2056403)) (lf 3219847))) (node (node (node (lf 872488965) (lf 837755300114546716) (lf 872488965) (lf 872488965)) (node (lf 59926403964965) (lf 9298185939426093072448) (lf 59926403964965) (lf 59926403964965)) (node (lf 53332287348761) (lf 15838576654) (lf 53332287348761) (lf 53332287348761)) (lf 2105473)) (node (node (lf 3288457229) (lf 9150548917749667250206) (lf 3288457229) (lf 3288457229)) (node (lf 105564995944616) (lf 9372081023002843512934) (lf 105564995944616) (lf 105564995944616)) (node (lf 59930430971941) (lf 1062930883168206868) (lf 59930430971941) (lf 59930430971941)) (lf 3424537)) (node (node (lf 32437539397651) (lf 783720900679024684) (lf 32437539397651) (lf 32437539397651)) (node (lf 855787295844221082) (lf 103358791122995) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1941613) (lf 15838576708) (lf 1941613) (lf 1941613)) (lf 3293515)) (node (node (lf 99517413499043) (lf 9298059832039456702516) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926090784102505085681668) (lf 9395798028) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852433461) (lf 1044956066809086020) (lf 7852433461) (lf 7852433461)) (lf 1135032458745249803))) (node (node (node (lf 1105927) (lf 9150611967044938924060) (lf 1105927) (lf 1105927)) (node (lf 130304007577765) (lf 8486529204579442917448) (lf 130304007577765) (lf 130304007577765)) (node (lf 103972048137830297449857048) (lf 96761587040270) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 116061638510494949099438144)) (node (node (lf 1220629) (lf 7822203205952626606120) (lf 1220629) (lf 1220629)) (node (lf 103916265447589) (lf 12013043726) (lf 103916265447589) (lf 103916265447589)) (node (lf 61029942616135) (lf 10335666202) (lf 61029942616135) (lf 61029942616135)) (lf 3457321)) (node (node (lf 51129237069837) (lf 9371900847131911159852) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557187765) (lf 74771354206216) (lf 106115557187765) (lf 106115557187765)) (node (lf 62129856897071) (lf 14764720220) (lf 62129856897071) (lf 62129856897071)) (lf 3391845)) (node (node (lf 11342766243) (lf 9298276004821570879540) (lf 11342766243) (lf 11342766243)) (node (lf 48933166948361) (lf 9445471633052583362572) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023655) (lf 1044956067211837532) (lf 2023655) (lf 2023655)) (lf 9150539907251877609496))) (node (node (node (lf 4899151881) (lf 6641611579735509680158) (lf 4899151881) (lf 4899151881)) (node (lf 34637770743823) (lf 9150621005030519259220) (lf 34637770743823) (lf 34637770743823)) (node (lf 105181121531399715324264476) (lf 127550328717326) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 3195139)) (node (node (lf 6641530511650192507012) (lf 8412580081105698816040) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466535) (lf 16577331248) (lf 1466535) (lf 1466535)) (node (lf 66527500754985) (lf 557098) (lf 66527500754985) (lf 66527500754985)) (lf 3522871)) (node (node (lf 846763051944411276) (lf 9297996778346138517550) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8523341855) (lf 9127706632) (lf 8523341855) (lf 8523341855)) (node (lf 111225898279995991999184944) (lf 1062939679261016100) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3441009)) (node (node (lf 89464347826474012186542088) (lf 8486529196882861523002) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1843401) (lf 1062926485121859596) (lf 1843401) (lf 1843401)) (lf 8523849851) (lf 6420223628153316507676)))) (node (node (node (node (lf 286739) (lf 7379481341585722294300) (lf 286739) (lf 286739)) (node (lf 90067113590792198824411146) (lf 8486466149786613104704) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 134155184283796) (lf 84668301131790) (lf 134155184283796) (lf 134155184283796)) (lf 141304224653501)) (node (node (lf 1155085) (lf 8486367051903113101342) (lf 1155085) (lf 1155085)) (node (lf 7583703085) (lf 9150621013826612281444) (lf 7583703085) (lf 7583703085)) (node (lf 17248821469) (lf 103364025614356) (lf 17248821469) (lf 17248821469)) (lf 3326223)) (node (node (lf 10330573028832560988180) (lf 1035920280788975656) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953526425) (lf 1466478) (lf 12953526425) (lf 12953526425)) (node (lf 128108474212521) (lf 12617187388) (lf 128108474212521) (lf 128108474212521)) (lf 3293509)) (node (node (lf 1017911383462019235) (lf 9298194936729743179822) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 141300197695665) (lf 1152998479010840588) (lf 141300197695665) (lf 141300197695665)) (node (lf 1728691) (lf 8707854091473201627184) (lf 1728691) (lf 1728691)) (lf 3441021))) (node (node (node (lf 1409392645) (lf 8412616103305648078876) (lf 1409392645) (lf 1409392645)) (node (lf 33538393350181) (lf 9298194946625347829824) (lf 33538393350181) (lf 33538393350181)) (node (lf 66526963769429) (lf 90166262005774) (lf 66526963769429) (lf 66526963769429)) (lf 70927023808625)) (node (node (lf 149536802717708) (lf 9371972897029367824414) (lf 149536802717708) (lf 149536802717708)) (node (lf 417811) (lf 9372081032898448162936) (lf 417811) (lf 417811)) (node (lf 107598678058756990325784612) (lf 8707854076080038838292) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3195163)) (node (node (lf 85232590831888008332066826) (lf 7822257251347178405932) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738222026805) (lf 129754385449028) (lf 35738222026805) (lf 35738222026805)) (node (lf 68727060930605) (lf 14764703814) (lf 68727060930605) (lf 68727060930605)) (lf 3391829)) (node (node (lf 125906229502117) (lf 9371909858729212428340) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687899719) (lf 9396011020) (lf 56630687899719) (lf 56630687899719)) (node (lf 16712114357) (lf 1153051255569743940) (lf 16712114357) (lf 16712114357)) (lf 7822194189957278826520))) (node (node (node (lf 4764803079) (lf 9150620974244193681436) (lf 4764803079) (lf 4764803079)) (node (lf 103915460010125) (lf 9150620998433449492552) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376087579) (lf 96763331870734) (lf 6376087579) (lf 6376087579)) (lf 141304358969537)) (node (node (lf 83418980840616371656237074) (lf 9297942731852075089960) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 6936804533563976614036) (lf 12013699092) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108013067185963174) (lf 103365099356196) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3260715)) (node (node (lf 51131384569877) (lf 1035922479812231212) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557138589) (lf 84671522357256) (lf 106115557138589) (lf 106115557138589)) (node (lf 13503521126143666995246) (lf 15570108510) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3309929)) (node (node (lf 11745419427) (lf 7822320309438543102010) (lf 11745419427) (lf 11745419427)) (node (lf 15570903176) (lf 990868890009813004) (lf 15570903176) (lf 15570903176)) (lf 113643749955258445950943320) (lf 9150548914451132366872))) (node (node (node (lf 110511187370119) (lf 9297942726354516951070) (lf 110511187370119) (lf 110511187370119)) (node (lf 91277957943850287122137102) (lf 1144030862041284692) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 123160135106716) (lf 127550328864782) (lf 123160135106716) (lf 123160135106716)) (lf 3318163)) (node (node (lf 1237015) (lf 7822320299542938452008) (lf 1237015) (lf 1237015)) (node (lf 2023615) (lf 1466436) (lf 2023615) (lf 2023615)) (node (lf 62129454227497) (lf 770090) (lf 62129454227497) (lf 62129454227497)) (lf 3522875)) (node (node (lf 1302559) (lf 8412580084404233699374) (lf 1302559) (lf 1302559)) (node (lf 17114341567) (lf 1062924286098227208) (lf 17114341567) (lf 17114341567)) (node (lf 958563) (lf 8707854084876131860516) (lf 958563) (lf 958563)) (lf 3391859)) (node (node (lf 128104984289447) (lf 1035930176393625658) (lf 128104984289447) (lf 128104984289447)) (node (lf 6107619411) (lf 8707908114877520871436) (lf 6107619411) (lf 6107619411)) (lf 8523833403) (lf 756690506821730332)))) (node (node (node (node (lf 1106053) (lf 783712104586002460) (lf 1106053) (lf 1106053)) (node (lf 90068884532267569981440010) (lf 8486511185782886891584) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 135254360342678) (lf 11811553294) (lf 135254360342678) (lf 135254360342678)) (lf 9335178535360133824700)) (node (node (lf 10470137988) (lf 9371810767442782191646) (lf 10470137988) (lf 10470137988)) (node (lf 91882494649641645491191848) (lf 1135032458745348196) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 7181492323) (lf 120956211920916) (lf 7181492323) (lf 7181492323)) (lf 3457297)) (node (node (lf 828746454143238280) (lf 1116985074618597416) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711622809) (lf 1062947929356861476) (lf 16711622809) (lf 16711622809)) (node (lf 1049465172316979368) (lf 129754989428796) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3227975)) (node (node (lf 55528357437477) (lf 837768494254080052) (lf 55528357437477) (lf 55528357437477)) (node (lf 1153027620231119024) (lf 8559955859918876213260) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8121131109) (lf 1153024867290349628) (lf 8121131109) (lf 8121131109)) (lf 3408255))) (node (node (node (lf 4630683653) (lf 9298059818845317169180) (lf 4630683653) (lf 4630683653)) (node (lf 59927477755949) (lf 9298276011418640646208) (lf 59927477755949) (lf 59927477755949)) (node (lf 66526426865689) (lf 1153011673150554126) (lf 66526426865689) (lf 66526426865689)) (lf 70927023743041)) (node (node (lf 1812111379) (lf 9298275992726942973982) (lf 1812111379) (lf 1812111379)) (node (lf 1466515) (lf 16577036300) (lf 1466515) (lf 1466515)) (node (lf 134706081079461) (lf 103364428267546) (lf 134706081079461) (lf 134706081079461)) (lf 3326235)) (node (node (lf 86871888846994) (lf 8486403088396713525292) (lf 86871888846994) (lf 86871888846994)) (node (lf 68723570860077) (lf 1062977067421630568) (lf 68723570860077) (lf 68723570860077)) (node (lf 110016824881924623630434348) (lf 901190) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3244381)) (node (node (lf 8412490009117514285188) (lf 9371954894725486215220) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 140746884644876) (lf 1646665) (lf 1646665)) (node (lf 16443547861) (lf 1062970465587003462) (lf 16443547861) (lf 16443547861)) (lf 9297996766251510611992))) (node (node (node (lf 10134560903) (lf 1144000075715706908) (lf 10134560903) (lf 10134560903)) (node (lf 846773498580074636) (lf 8265105231896812109908) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 68725987057749) (lf 1044938474622779406) (lf 68725987057749) (lf 68725987057749)) (lf 141304224555201)) (node (node (lf 86321931657363) (lf 7822257249148155150376) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857884217955877012) (lf 12013748250) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 62129454243941) (lf 120957285662756) (lf 62129454243941) (lf 62129454243941)) (lf 3408175)) (node (node (lf 121506572230805) (lf 1144008871808729132) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362592315) (lf 103363220307976) (lf 4362592315) (lf 4362592315)) (node (lf 62129856946281) (lf 129757942218856) (lf 62129856946281) (lf 62129856946281)) (lf 3260781)) (node (node (lf 15503515783) (lf 954865383100809274) (lf 15503515783) (lf 15503515783)) (node (lf 876635) (lf 76971720081420) (lf 876635) (lf 876635)) (lf 113643749955258445145505848) (lf 1116976278525575192))) (node (node (node (lf 110512261111941) (lf 8412526032412612132894) (lf 110512261111941) (lf 110512261111941)) (node (lf 104465417232550) (lf 9150593984532266614870) (lf 104465417232550) (lf 104465417232550)) (node (lf 69825498701911) (lf 127550328913934) (lf 69825498701911) (lf 69825498701911)) (lf 3383707)) (node (node (lf 10671562903) (lf 900812291967615016) (lf 10671562903) (lf 10671562903)) (node (lf 4362543157) (lf 1466438) (lf 4362543157) (lf 4362543157)) (node (lf 66528037642313) (lf 17180917802) (lf 66528037642313) (lf 66528037642313)) (lf 3350935)) (node (node (lf 10551960982613777399830) (lf 9298023799943902789678) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819226783) (lf 990866690986786824) (lf 12819226783) (lf 12819226783)) (node (lf 2007267) (lf 1062946276330831914) (lf 2007267) (lf 2007267)) (lf 3375481)) (node (node (lf 128104984289445) (lf 1144016568390123578) (lf 128104984289445) (lf 128104984289445)) (node (lf 1744981) (lf 792714901499052046) (lf 1744981) (lf 1744981)) (lf 139654890217658) (lf 6420241642551826022428)))) (node (node (node (node (lf 1335431) (lf 7379535384781250838556) (lf 1335431) (lf 1335431)) (node (lf 26941055131661) (lf 9371954901322555981888) (lf 26941055131661) (lf 26941055131661)) (node (lf 48934106603593) (lf 720910) (lf 48934106603593) (lf 48934106603593)) (lf 115457138711704186634616894)) (node (node (lf 3154239495) (lf 954849989938020382) (lf 3154239495) (lf 3154239495)) (node (lf 864788446912544936) (lf 9372081021903331885156) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1876069) (lf 9933013012) (lf 1876069) (lf 1876069)) (lf 3227925)) (node (node (lf 101165338640520) (lf 6641611587432091074604) (lf 101165338640520) (lf 101165338640520)) (node (lf 94905178124558541550665770) (lf 127555362160682) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7449976939) (lf 720964) (lf 7449976939) (lf 7449976939)) (lf 3162443)) (node (node (lf 88253503491431971867082756) (lf 864790092018352180) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 680003) (lf 90169349013516) (lf 680003) (lf 680003)) (node (lf 8389566549) (lf 127550328717380) (lf 8389566549) (lf 8389566549)) (lf 3309953))) (node (node (node (lf 11074084997) (lf 9298113862040845713436) (lf 11074084997) (lf 11074084997)) (node (lf 59926403915789) (lf 8486457146985404858440) (lf 59926403915789) (lf 59926403915789)) (node (lf 103972048137830297584173128) (lf 6308577294) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 70926621089889)) (node (node (lf 10403094675) (lf 8264916056523206393896) (lf 10403094675) (lf 10403094675)) (node (lf 64324987297813) (lf 1044933529236733964) (lf 64324987297813) (lf 64324987297813)) (node (lf 1099005867797004452) (lf 120956614574106) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3309861)) (node (node (lf 15944730714125) (lf 8486457131592242069548) (lf 15944730714125) (lf 15944730714125)) (node (lf 95507501207548606221221916) (lf 738665108095483912) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 138554371768492) (lf 15570108504) (lf 138554371768492) (lf 138554371768492)) (lf 3277151)) (node (node (lf 1368103) (lf 9298194940028278063156) (lf 1368103) (lf 1368103)) (node (lf 57730333745223) (lf 738667310608580620) (lf 57730333745223) (lf 57730333745223)) (node (lf 1040503) (lf 1062970465587003480) (lf 1040503) (lf 1040503)) (lf 900803495874592792))) (node (node (node (lf 2751537159) (lf 6420223629252828135454) (lf 2751537159) (lf 2751537159)) (node (lf 1433647) (lf 9150593983432754987092) (lf 1433647) (lf 1433647)) (node (lf 105181121531399715726983244) (lf 129749620391950) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 1157564759124213952)) (node (node (lf 117108525703317) (lf 9150422822457658785832) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564857) (lf 417834) (lf 1564857) (lf 1564857)) (node (lf 66528037642343) (lf 11006754852) (lf 66528037642343) (lf 66528037642343)) (lf 3391797)) (node (node (lf 103914386137229) (lf 9297969756748374245422) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228341807) (lf 120955406614536) (lf 4228341807) (lf 4228341807)) (node (lf 62129856913457) (lf 140753327095916) (lf 62129856913457) (lf 62129856913457)) (lf 3244399)) (node (node (lf 31338833158153) (lf 9298122885732774887482) (lf 31338833158153) (lf 31338833158153)) (node (lf 5167947789) (lf 990868890010042380) (lf 5167947789) (lf 5167947789)) (lf 1153058410315284664) (lf 7379409283991684235292))) (node (node (node (lf 900812293645844612) (lf 9297969747952281223198) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3288719405) (lf 1026943867859796064) (lf 3288719405) (lf 3288719405)) (node (lf 69825364418591) (lf 1062977062656868366) (lf 69825364418591) (lf 69825364418591)) (lf 3178765)) (node (node (lf 14429708439) (lf 9150539916047970631720) (lf 14429708439) (lf 14429708439)) (node (lf 4362543129) (lf 2023512) (lf 4362543129) (lf 4362543129)) (node (lf 108807456308923179341512744) (lf 11811881008) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3473729)) (node (node (lf 12751986842) (lf 8412616113201252728878) (lf 12751986842) (lf 12751986842)) (node (lf 1581121) (lf 1062924286098604040) (lf 1581121) (lf 1581121)) (node (lf 2023651) (lf 7382532138) (lf 2023651) (lf 2023651)) (lf 3473785)) (node (node (lf 128105521225897) (lf 7822320312737077985344) (lf 128105521225897) (lf 128105521225897)) (node (lf 51133264076821) (lf 81369766199310) (lf 51133264076821) (lf 51133264076821)) (lf 70926889492573) (lf 8264916049926136627228))))) (node (node (node (node (node (lf 90119) (lf 9297933718055750565916) (lf 90119) (lf 90119)) (node (lf 8560118005452542083208) (lf 954868681635692608) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 134155184283858) (lf 10334978062) (lf 134155184283858) (lf 134155184283858)) (lf 114852675792889672658419772)) (node (node (lf 122891) (lf 9150422816960100646942) (lf 122891) (lf 122891)) (node (lf 7583703087) (lf 9372063005305799114848) (lf 7583703087) (lf 7583703087)) (node (lf 1843297) (lf 90169885884436) (lf 1843297) (lf 1843297)) (lf 3326221)) (node (node (lf 48932092846101) (lf 9150611973642008690728) (lf 48932092846101) (lf 48932092846101)) (node (lf 12416622761) (lf 15570231400) (lf 12416622761) (lf 12416622761)) (node (lf 136904835915945) (lf 11812061232) (lf 136904835915945) (lf 136904835915945)) (lf 3195205)) (node (node (lf 11208532131) (lf 9298122879135705120814) (lf 11208532131) (lf 11208532131)) (node (lf 141300197744817) (lf 76972122292236) (lf 141300197744817) (lf 141300197744817)) (node (lf 2056371) (lf 96764405776432) (lf 2056371) (lf 2056371)) (lf 3375485))) (node (node (node (lf 1409359877) (lf 9150422815860589019164) (lf 1409359877) (lf 1409359877)) (node (lf 33538124898317) (lf 9371972915721065496640) (lf 33538124898317) (lf 33538124898317)) (node (lf 66526426882121) (lf 901134) (lf 66526426882121) (lf 66526426882121)) (lf 70927023841401)) (node (node (lf 3288457225) (lf 8412724190796216795166) (lf 3288457225) (lf 3288457225)) (node (lf 434227) (lf 1135043453861691504) (lf 434227) (lf 434227)) (node (lf 57731139018789) (lf 990873288056553492) (lf 57731139018789) (lf 57731139018789)) (lf 3473689)) (node (node (lf 50029725442067) (lf 9297942734051098345516) (lf 50029725442067) (lf 50029725442067)) (node (lf 1126004373065261234) (lf 103359999082547) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 68727060930661) (lf 901188) (lf 68727060930661) (lf 68727060930661)) (lf 3342667)) (node (node (lf 125906229436579) (lf 9298113875234985246772) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681079912863791333380) (lf 9395814412) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16980582645) (lf 1062970465587003460) (lf 16980582645) (lf 16980582645)) (lf 1135032458745249859))) (node (node (node (lf 1006706695) (lf 9298185919634883772444) (lf 1006706695) (lf 1006706695)) (node (lf 103915728511117) (lf 1026930673720262728) (lf 103915728511117) (lf 103915728511117)) (node (lf 6376104027) (lf 96761721257998) (lf 6376104027) (lf 6376104027)) (lf 141304359002361)) (node (node (lf 29139004465171) (lf 8264925063722461151272) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973625493) (lf 127550328561678) (lf 101716973625493) (lf 101716973625493)) (node (lf 61029808136231) (lf 140747824168986) (lf 61029808136231) (lf 61029808136231)) (lf 3162411)) (node (node (lf 51131384569883) (lf 9298167914032467279916) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557187757) (lf 990866690986328072) (lf 106115557187757) (lf 106115557187757)) (node (lf 69826572574767) (lf 127558113624156) (lf 69826572574767) (lf 69826572574767)) (lf 3457381)) (node (node (lf 11745435815) (lf 9372062981116543303732) (lf 11745435815) (lf 11745435815)) (node (lf 57729259970569) (lf 792710503452721164) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023639) (lf 9445777921807710224476) (lf 2023639) (lf 2023639)) (lf 9298113859841822457880))) (node (node (node (lf 4899282953) (lf 6862972508620426952734) (lf 4899282953) (lf 4899282953)) (node (lf 61026049810447) (lf 9298194957620464107604) (lf 61026049810447) (lf 61026049810447)) (node (lf 123709890928797) (lf 129749620408334) (lf 123709890928797) (lf 123709890928797)) (lf 3227907)) (node (node (lf 7822122132367603810436) (lf 8486367057400671240232) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466519) (lf 12617932860) (lf 1466519) (lf 1466519)) (node (lf 57731273269289) (lf 573482) (lf 57731273269289) (lf 57731273269289)) (lf 3359035)) (node (node (lf 990895282651873428) (lf 9371783754641110941742) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575611) (lf 140746616209416) (lf 12953575611) (lf 12953575611)) (node (lf 13577380161132323209264) (lf 8117360116132747804708) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3457393)) (node (node (lf 89464347826477860678582280) (lf 9150611983537613340730) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1835208) (lf 8560280119092047478796) (lf 1835208) (lf 1835208)) (lf 8389615707) (lf 6862945485923151052828)))) (node (node (node (node (lf 548883) (lf 7822203199355556839452) (lf 548883) (lf 548883)) (node (lf 90068884478223274941366282) (lf 963875880890449984) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48934106587207) (lf 1153006175592333326) (lf 48934106587207) (lf 48934106587207)) (lf 139104664527069)) (node (node (lf 3020136461) (lf 864777997390446622) (lf 3020136461) (lf 3020136461)) (node (lf 4362477609) (lf 9298194966416557129828) (lf 4362477609) (lf 4362477609)) (node (lf 17181712604) (lf 9932668948) (lf 17181712604) (lf 17181712604)) (lf 3375377)) (node (node (lf 10330573028832560971784) (lf 9150620980841263448104) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 16711688377) (lf 17181892736) (lf 16711688377) (lf 16711688377)) (node (lf 136904835670185) (lf 120958896275516) (lf 136904835670185) (lf 136904835670185)) (lf 3342661)) (node (node (lf 1351717) (lf 1135002771931398190) (lf 1351717) (lf 1351717)) (node (lf 869299194305118384) (lf 81373255860236) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9224480056518695862450) (lf 990888682427482160) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3473789))) (node (node (node (lf 2483134469) (lf 8486403079600620503068) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 1116998268758130752) (lf 26941055082509) (lf 26941055082509)) (node (lf 53332287332377) (lf 1044925280483049486) (lf 53332287332377) (lf 53332287332377)) (lf 70927023808609)) (node (node (lf 149536802717704) (lf 9298194927933650157598) (lf 149536802717704) (lf 149536802717704)) (node (lf 1482931) (lf 12013600776) (lf 1482931) (lf 1482931)) (node (lf 130307766132963) (lf 90170288537626) (lf 130307766132963) (lf 130307766132963)) (lf 3244315)) (node (node (lf 85232590957989897477251082) (lf 9297996777246626889772) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 68723839311931) (lf 16576610374) (lf 68723839311931) (lf 68723839311931)) (node (lf 68726792429613) (lf 770118) (lf 68726792429613) (lf 68726792429613)) (lf 3211609)) (node (node (lf 125906229436549) (lf 1008905280094470196) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736550504451858498) (lf 127552744914956) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16980549861) (lf 120952453791814) (lf 16980549861) (lf 16980549861)) (lf 7822203197156533583896))) (node (node (node (lf 4764852231) (lf 9298194926834138529820) (lf 4764852231) (lf 4764852231)) (node (lf 130304812884133) (lf 1117002666804641864) (lf 130304812884133) (lf 130304812884133)) (node (lf 1810525) (lf 1044931877552914446) (lf 1810525) (lf 1810525)) (lf 141304358772929)) (node (node (lf 83418980840614172431630340) (lf 9371729708147047514152) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424759972) (lf 16577101844) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135255501365414) (lf 11006410788) (lf 135255501365414) (lf 135255501365414)) (lf 3309867)) (node (node (lf 51131384569869) (lf 9150620983040286703660) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472885) (lf 90169080578056) (lf 139101174472885) (lf 139101174472885)) (node (lf 13503584177088541573166) (lf 15838576734) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3178861)) (node (node (lf 15503515811) (lf 9298059835337991585850) (lf 15503515811) (lf 15503515811)) (node (lf 876621) (lf 1152998479011069964) (lf 876621) (lf 876621)) (lf 113643749955258445950943288) (lf 9298122867041077215256))) (node (node (node (lf 110512261111943) (lf 7822230222052832739358) (lf 110512261111943) (lf 110512261111943)) (node (lf 104465417232550) (lf 9298276022413756923988) (lf 104465417232550) (lf 104465417232550)) (node (lf 1135030266232471708) (lf 140746079010830) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3326211)) (node (node (lf 2080579607) (lf 7896107275837910876200) (lf 2080579607) (lf 2080579607)) (node (lf 1368215) (lf 974916) (lf 1368215) (lf 1368215)) (node (lf 66527500738633) (lf 15570108458) (lf 66527500738633) (lf 66527500738633)) (lf 3178813)) (node (node (lf 52228882915351) (lf 8486367060699206123566) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819325103) (lf 74772696825864) (lf 12819325103) (lf 12819325103)) (node (lf 111830139851395718072385586) (lf 990882085357715492) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3424627)) (node (node (lf 128104447402121) (lf 9298194943326812946490) (lf 128104447402121) (lf 128104447402121)) (node (lf 102157552558725185994768402) (lf 9445777877827245113356) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 17114833147) (lf 9150341751067296202780)))) (node (node (node (node (lf 1204357) (lf 9150368772665060474908) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 1008911877164236864) (lf 1417261) (lf 1417261)) (node (lf 135254360342678) (lf 12616957966) (lf 135254360342678) (lf 135254360342678)) (lf 9445872510601273245884)) (node (node (lf 11543879812) (lf 9150485867354883948574) (lf 11543879812) (lf 11543879812)) (node (lf 97318524526761) (lf 1144039658134306916) (lf 97318524526761) (lf 97318524526761)) (node (lf 15504023779) (lf 9932881940) (lf 15504023779) (lf 15504023779)) (lf 3490065)) (node (node (lf 84122707067016) (lf 1134999473396514856) (lf 84122707067016) (lf 84122707067016)) (node (lf 1531963) (lf 103358119960618) (lf 1531963) (lf 1531963)) (node (lf 9150634525732254580904) (lf 12617367612) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3260743)) (node (node (lf 29139809902597) (lf 9150422829054728552500) (lf 29139809902597) (lf 29139809902597)) (node (lf 1153027620096901296) (lf 8707529812508821061644) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 8121131093) (lf 1044938474623008828) (lf 8121131093) (lf 8121131093)) (lf 3441023))) (node (node (node (lf 4630814725) (lf 8412670146501176623132) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416781) (lf 9372062987713613070400) (lf 59926672416781) (lf 59926672416781)) (node (lf 53332287234073) (lf 4563746830) (lf 53332287234073) (lf 53332287234073)) (lf 70927023611969)) (node (node (lf 1812127763) (lf 9372080983420424912926) (lf 1812127763) (lf 1812127763)) (node (lf 1482805) (lf 1112485874379390988) (lf 1482805) (lf 1482805)) (node (lf 1099008067021611234) (lf 10335322138) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3490079)) (node (node (lf 102265051635858) (lf 900814490990870572) (lf 102265051635858) (lf 102265051635858)) (node (lf 68723570860061) (lf 76974940848136) (lf 68723570860061) (lf 68723570860061)) (node (lf 110016824868412175078228012) (lf 17180917830) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3277149)) (node (node (lf 8412526037914533249156) (lf 9150611980239078457396) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933166964805) (lf 738667307521572876) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547829) (lf 1062977062656868422) (lf 16443547829) (lf 16443547829)) (lf 9298023787849274884120))) (node (node (node (lf 11208302727) (lf 9298275991627431346204) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877965025444) (lf 963886876006727764) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 53332555767837) (lf 4698177550) (lf 53332555767837) (lf 53332555767837)) (lf 141303956119745)) (node (node (lf 99516071190675) (lf 8412553059507934543912) (lf 99516071190675) (lf 99516071190675)) (node (lf 466967) (lf 10335739930) (lf 466967) (lf 466967)) (node (lf 66527500755045) (lf 11006623780) (lf 66527500755045) (lf 66527500755045)) (lf 3457327)) (node (node (lf 103914386186381) (lf 9372080991117006307372) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362592303) (lf 9127362568) (lf 4362592303) (lf 4362592303)) (node (lf 70926084202605) (lf 15570157672) (lf 70926084202605) (lf 70926084202605)) (lf 3309933)) (node (node (lf 1384489) (lf 9150539925943575281722) (lf 1384489) (lf 1384489)) (node (lf 12175328519691929403402) (lf 990868890010025996) (lf 12175328519691929403402) (lf 12175328519691929403402)) (lf 141303956283625) (lf 1134990677303492632))) (node (node (node (lf 110512261243017) (lf 8486313008707584557086) (lf 110512261243017) (lf 110512261243017)) (node (lf 12752117926) (lf 9371954913417183887446) (lf 12752117926) (lf 12752117926)) (node (lf 53332690001951) (lf 129749620604942) (lf 53332690001951) (lf 53332690001951)) (lf 3178761)) (node (node (lf 10268893319) (lf 9150485872852442087464) (lf 10268893319) (lf 10268893319)) (node (lf 3825639465) (lf 2023494) (lf 3825639465) (lf 3825639465)) (node (lf 66528037642281) (lf 103365904662576) (lf 66528037642281) (lf 66528037642281)) (lf 3375425)) (node (node (lf 104464276209814) (lf 9371810776238875213870) (lf 104464276209814) (lf 104464276209814)) (node (lf 17114325167) (lf 1044909887320539144) (lf 17114325167) (lf 17114325167)) (node (lf 2007251) (lf 96764405612586) (lf 2007251) (lf 2007251)) (lf 3408249)) (node (node (lf 101716168319113) (lf 9298276008120105762874) (lf 101716168319113) (lf 101716168319113)) (node (lf 51133264076883) (lf 846758097832804366) (lf 51133264076883) (lf 51133264076883)) (lf 2072701) (lf 6862963500321660567580)))) (node (node (node (node (lf 1335443) (lf 7822257242551085383708) (lf 1335443) (lf 1335443)) (node (lf 59926672416811) (lf 8486529200181396406336) (lf 59926672416811) (lf 59926672416811)) (node (lf 66526426882133) (lf 14764703758) (lf 66526426882133) (lf 66526426882133)) (lf 140754603163894)) (node (node (lf 3154370575) (lf 9150539910550412492830) (lf 3154370575) (lf 3154370575)) (node (lf 864788446912544936) (lf 1117019159479058534) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 57731139264581) (lf 140747421515796) (lf 57731139264581) (lf 57731139264581)) (lf 3277077)) (node (node (lf 101165338624136) (lf 7379481350381815316524) (lf 101165338624136) (lf 101165338624136)) (node (lf 94905178124558541550665754) (lf 846773490995847216) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315742763) (lf 14764703812) (lf 7315742763) (lf 7315742763)) (lf 3195211)) (node (node (lf 88255274378863047984037892) (lf 9298023803242437673012) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 811075) (lf 9395585036) (lf 811075) (lf 811075)) (node (lf 8389566517) (lf 120952453791812) (lf 8389566517) (lf 8389566517)) (lf 954846689523949592))) (node (node (node (lf 10000375941) (lf 9371900838335818137628) (lf 10000375941) (lf 10000375941)) (node (lf 59927477723149) (lf 954873079682203720) (lf 59927477723149) (lf 59927477723149)) (node (lf 103971162662587912732344344) (lf 129749620178958) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 70926621089857)) (node (node (lf 14161191059) (lf 8486276985408123666472) (lf 14161191059) (lf 14161191059)) (node (lf 93089501971846011145191444) (lf 417806) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1099008066820260004) (lf 10335535130) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3326245)) (node (node (lf 33537051025429) (lf 954857686519414828) (lf 33537051025429) (lf 33537051025429)) (node (lf 95509714830349899919622172) (lf 74769609375752) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15906668716) (lf 15838576728) (lf 15906668716) (lf 15906668716)) (lf 3318163)) (node (node (lf 3154452519) (lf 1116991671688364084) (lf 3154452519) (lf 3154452519)) (node (lf 48933166964745) (lf 8117306059743079727116) (lf 48933166964745) (lf 48933166964745)) (node (lf 974951) (lf 1062977062656868440) (lf 974951) (lf 974951)) (lf 7896161310237346398232))) (node (node (node (lf 22541666164743) (lf 6862945487022662680606) (lf 22541666164743) (lf 22541666164743)) (node (lf 26941189349391) (lf 8486529211176512684116) (lf 26941189349391) (lf 26941189349391)) (node (lf 105180088500219139439820828) (lf 7382532110) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 1157564758855778496)) (node (node (lf 99516071190661) (lf 9297996775047603634216) (lf 99516071190661) (lf 99516071190661)) (node (lf 1515687) (lf 1466410) (lf 1515687) (lf 1515687)) (node (lf 62129454243913) (lf 140748495257636) (lf 62129454243913) (lf 62129454243913)) (lf 3424565)) (node (node (lf 121506572181645) (lf 7084387489496965791790) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228341791) (lf 9127575560) (lf 4228341791) (lf 4228341791)) (node (lf 70926084202545) (lf 17180917870) (lf 70926084202545) (lf 70926084202545)) (lf 3285391)) (node (node (lf 57728185999397) (lf 8486511182484352008250) (lf 57728185999397) (lf 57728185999397)) (node (lf 7315628109) (lf 1044912086343794700) (lf 7315628109) (lf 7315628109)) (lf 1121531563521933496) (lf 8412426952121298173980))) (node (node (node (lf 7379454317793297612932) (lf 9371756724247253647390) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 62125695688749) (lf 1117015860944175200) (lf 62125695688749) (lf 62125695688749)) (node (lf 12913288357932669026390) (lf 1153049056546455566) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 3195149)) (node (node (lf 14429642887) (lf 9298113868637915480104) (lf 14429642887) (lf 14429642887)) (node (lf 8120705081) (lf 14764703795) (lf 8120705081) (lf 8120705081)) (node (lf 108807751488355205487591464) (lf 120958090969136) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3506497)) (node (node (lf 12751986838) (lf 8486403089496225153070) (lf 12751986838) (lf 12751986838)) (node (lf 96718788228421268288241712) (lf 666609712007069708) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 2023635) (lf 127550328864810) (lf 2023635) (lf 2023635)) (lf 3506553)) (node (node (lf 128104984289417) (lf 7896107289032050409536) (lf 128104984289417) (lf 128104984289417)) (node (lf 48933972254741) (lf 990873288056143886) (lf 48933972254741) (lf 48933972254741)) (lf 70926889492541) (lf 8412490002516081475612))))))
set_option maxRecDepth 524288 in
private def p21185 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17462dd85d08bab16ec2ea45cf8b76173a2e9c5bb0ba518762de861c8c3716f430d412b811204aa098c089026104be044812e875f0e6c1d743b387360eca381c4d71ba5136626b84d8825b022409642bf854e0afa161c2a70585028604380a087630e6c1d8437f86aa0dfa048c085012117c615885f08ddb1c0c37646f58ef61c92337c6f50cdd1b4637a86d08d7f1bd435f46b58dea1ad2351c6f50d451a3637a868c8e3f1e1438f46658f0a199234bc7430d2d1d1e3b487468d2b1da434a47458f161db239fc78b0f111cee3c587448dd31e2c37446d38f261b4a398c73f0f391bce39f86f28e571d7c39843ef8ee60fba333c7730ccd1c563b987148e471e0c39146698f0619a2331c7830cc51ca63c1873a8adf1dc42b747258ede15ba1f7c72b07dd1c8e39483ee87af1c8c1eb47218e420f5a38fc71f07ad1c7639283d68cd31c741eb40138cd2004a332c665002519be33780128cd719ac00946678cce004a331c663002519ee1ed867a8c53170471e43f386c618a207dc3f301f5383e2e28e0e91a30c044684e0d8b8238323e2c5c10f8938462e28e10839717140e54e05878e381230fc5c30c3d188e2e186228bbf17042ef45db8b82176a2ecc5c10bb118862e1862081870ad406142d1855e0b426ebc5c51bad13462e284d0899717142654dd18b8a3742266c5c50999133e2e284ce831b0acc0c64dcf8b8e373a209c5c7082510662e384189c4b1604725450b8a16389239ec75f0e7939b620883d707621c7c3c287128ec31cfc3b04e6b8c32153a734c05500ae0bca733c51d0a9d19ee1d381bb9c2614ca041c6f50cf502060408015010506ce0dd80190365394e10082f28dcb1b3c35942d985b21c0c372465d8cba394c32f46ad8f0a1ab2732c51b0a32125c2684e63807a07e40dd4e6197463656687814519692f2611b8bc88cff1e1433f4d939b2617f46ca4bc9843e2f2239bc7370ebe1c2a72bc6050a691b1e72b86c69cbb0dac72e817e9cbf397c0a781471731397e5d5814319791f062e087c09cbb0b841c7432785620c9a20bc5c7082d1d2e3bd874a8edb1db42b74e5b803a06d235bc7430d6d19e633c869b8f0a1a6a72cc2eb071d386607a8e188d3b1dcc34e4e578f061c1272ac5750b061852729c5a70c2917c62f883269ca338243a746878dea1a1a727c5790c29393605e81349c970b942c584cc9c9313f41d34e47856e06da358c75f0d611ce63ab87389c8b0ad415980208eaf1cfc3ab44158622047207dc0fb082918a62f285bd0c52151c30d4e43855e036c18482d0864b0ac41924e419742051467f47278e4e0f5a192c371064917762e085dc8ea31e143a84df58b8237d271fc6e3058138f618a8df4863f0aa4091831e9c770aa418f4e398dee1e463c987909c6f11340b9812c8e0f1e143834e358d5619f2719c6870dea1c3a36fc77b0dbd1b9e3c986e685830a9c1604e318b8617bc30f472d8f161cb2717c2af069e0c142d982d09c5b0c042dd8e2c8eff05f40f346c58ed21b123bcc77b0ef119c6338877e85ab0abc16a4e2d83ce174c0bec6c50ed21df20bcc17905d605f2715ccc1196e0ee465c4e299a221c0665f831919d919ce33987008d4b1dec35246f98b8216b418585da8dc71be436ec78b0db919d633a86e305b135c637d86c38ef61b0a3b3c7690ecd161e2c382f29ad316dc16946a98b860ddc31046718ce21aa2167c2af059d0b4e15782d2978f35a46ba823d178d35a6111822517a1358611f8d70977317a418ec2a9063909ce6b48bb904563582138c27105d209ca713c0cb0e161a7e3af869e8c2f0ac4193857b05e50b3615782cc8c27185c2b9861286530ac42f8832891a30bfc17c88d09c4b17042d487c4897316bc30a85830971388e15883249bd716c430a44c187020b646f586f6897717140e7849b09990e5e25d85750981047e1fc83ff17fd045e08f82e1022d0e4e1cb82dd07252a0e50e8a830c7e2a1a710c2dd05d2081a70fc5b5096d3876188820881bb037470dc03f01293866186811c8e9b0e341c382f289fb1c3427e866d8cda1d3270bc2511c2b010404b4e138ea61c263b987088fa300fc0af80948bc31c1c3c2872e8627170418985e0881b128c2b08a92881310242bb840c8f9b15cc2c284068f93090c04b46d78ed21b5a0e5c1cb099d1f1618985de885b10b43e287cd08361f423e0c3150bc110b621187c9083e1f02211c423085a1efa708c1d31c1f125c2664e0d8b521762705c5631c05083e045820e9c131e0c3634e07873219f438283a507ea024409d84729c0b0e641ed84a300560e9a701c3db094614ca341c6831c031d7c39b4dff873212a41d34dfd87320f6c2548037074d1b3e33686ce9bf700dc1cc83a7034237e638686bd8e7e1af2364c7850d911aee35d86c89bef1484130820e9beb169c2ee4df3803a00646f8c1ff00f91c463c187109bdf007400c807c9bdb15642994deb8f261b8a6f4c36904ed379e0f9807c9bcb1b1c3c1867c9bc707e403e4de18cfa1a263c186888d571e0c3554ddf8d5a1aee3c2868a81b31dcc35d40d581aa03640104ddd8b8a072c1794ddb861a04626ecc3590701375e0e984d09bab374c54f84ed121d374e26a84db1229136626a84d9149d37460e584cc9b9f03e420a4dcd83fa07b4179437f85ea0cb41bf4dcb892613222e6c5bb0b99) (ReplayFast.packedGroup 6 0x15027b0c22b07c602427afc7090e413d0e34687409bbf05cc21c8ddf11e11b9622583191e861b947884f5d82c63d5a025c1830e490126024804a9eaf01047ab4f5b8082093404b4f59808202527abc24d01353c462908f1086230c4408e82ef04053d5618482cc8ec714840c182230a9a1d8c1074da387fa368a7a9c04f0f053d4604483190a421e2a7a7c3fd087d3d3611c80909cb7005472d4f4b8a9a1d8e36887629e93125c265467980d219e406446778cee01a21e9c039012d0f461e8800f07a63d0c18c8f478d663d1636782129e870c640a381309e830c1c1664f3f859206c279ec1e9030e06c279dc0bb022203a279cc2f905851bd61e28dca8bd717ac1b2847b0de937fe044851f04520c641eb871d0d621b3c098800d1e390d4601b8dff0e1a1b3c3ab84a907b6060c112851f1bf63c7429b82b7062e17dc1a84f3784a602623a1c3dd00620e920c2c1850e853cd602683b29e670e9439b845c9e0f12c429e4ef38e120e8a71ace35025d0b5e306853c821f0e240f882a48217043c16b810a8097012c33a45d383c605f42e9440387d2100a75ac1991b33078c78382c298fb0c341c84c5d85d60b7408e4c31802a3ad2617c03b1de601e249cc0b5087123de47b8c2b185e128c61848f791ee129c2548c7c91ef31742528c5a91e7058c04d442f885e23dc26e88f2926f24dc49984e91271360e6cc8d83047e35e26ccc22b044e3662119c227046635846ba4d63847a08ac6b14ef181163bc26b0c22b1ac136761e283bf1b3903ce07b80f300413b5e0ed890494eb38cc0484a5d85b6177a478c04f014113ce27988f094b3166476b47658ef21d9252ac4e5109513ee3738786885f13dc2708a4c885b137c27a84f9121d109602180e48847128c2528b12884310b4211842f084a108452e442f94b210bc53a4423886a108c2158a5489e713ec27984f909d6241a279c4fb122a13cc54944fb89ea13ec27789049e6339a403f48f191e23cc452384f1149d3cc627684f7149123c647a88f709d223c2771c08b1dc53cbe02783b29e5b00e476644838c32120a795c163048e0262794c4111e4f013c1d84f2587fa392a791c73708c53c8633e80909e3f0e9439b845e82370b7c08d4f1d8a3e084a6b8c02b078a3a5a310c2fb1ae1187e310861f05ba15cc2ee4f1b8b2a173278cc1d309993c5e0108e45039a0bca6b8c1e71ae20e0278ac31502393c4e1b1861a9e23098410847c58b4e1f12787c5990ba53c362f68e3a9ab3179430d46719aaa35642fe8d46821b165c21a810d0ce2174277fc39b1dfd0de61bc86229e17118c2fb85409e1319a43a785348f9301043e44185830a070c1074f078d8a1b82768ced11c993c1605e8135026e11cc781c3710be13c062e085129d9307d412282a48eb3392c2238ec88cdf02d4225866e8d7f1afc3ac4eff8f061474774419f8306067a77ec0370d8e37fa33dc3990946158c33d4efb803601fa77cc49d1c8d37fe1ed8dfe9dcb16dc77247938f261c7277bc2310a3a3bbc7624df99bf2067a705c21f1c153bd674083a69de7006c0744ef18a3e087c2998eef8eae1c72776c03709520eaa775c51f0cd13ba638a87209dcf00fc0a880949dcb06b41674ee38a3e1c7a770c51f043e083a76fc51f041d3b760fc81b69db700e476cc15901293b5e17c85ce9dab1b1c1d34ed387b60e92768c371026d3a3601a8e8c9d9f1cfc3034ecd8496025a765c2671ce53b2670083d69d8f1c543574ec5895237b2761ce090ed13b0607e84189bdb14746f645e1874a178421f4e5383de394a705c51f1c153afe18482d09d7b3a940484ebb82aa02f409b4eb9834e0082376c6ed0add04b6226812c8be71484107437386e617cc1934eb7822639a275ac01d036d3ace28e85450a653ac6184811c9d5f00e404a4ead8d9e19aa755c24b01313aa634e86ae9d3316b474c4ea7882213141d74ea59c660e9a751c0e501ce16e416744b5836206d425a82d09d43182c2a04e9f8446163a74ec7150e6937de20883b08b1f14840c18df6817f02fc2c74e9b8a421c7a74cc30b0bb91d2600f81b48e771d2439d84aa9d1b0f647464e9787fe0e9274ac3b91d1d3a4e00583b29d23182c29d4e8f894e0e9a746c40107491986330865f1d1717bc3114e8987e2105a743c44b0261392e2238e4a9d0b3a041d24e83894e0ee473f4e818e221c1273fc3a7098a1c1438883b29cfb12c429f4e7b89021cf438b46778e2219da73cc0410486024a73bc4a9030614dc728820e9c7b00d471e4e75864e17c42c28573081611ca739c0a10d76083a03dc01b00f539c60c1820e9cdf1c1422586689c97122422f466f8a3e060c33787269c6f38dc1074e499cd201e271ec5331c261e7271bc6d10e4d1bd630e86f50f2d381e3a287489bef099c1074dd3888e1c9a6e5c3f907491e6e376879a805b052c01680908f3b10041d547938ec215323c4c6ab08961e24096478b8d56112c0988789801e19a23c2c0b502611e0e26283b28ef70ecc2a687738ec21c623b8c03d03e601e23b7c51d04c6153a3b6c1eb03f60bca3b4c3dd1c0d1d7e1cc8e488873022471b44238872108a106c08b0419084e04582128e8716fc6e544c98b7e13221d2c3990749085604582148423022c1084725811637da1d4c39907510eae1cc83aa87470e641d143a787320e9a190c2a90641)) (q (ReplayFast.packedGroup 6 0x114e042870d0e0a1c3c3ab86690d0e14dc2298090a04f1c447944a7580620f747dc814f14e940967408ed2a04740842d7851aa043146c28c8497097d407e18c81431ee63c827b4c1d71ed140760e88f16a03700c41ee870f0d0e02443828085073214747f984531ff911ae018846b08e20fd409d8e32a033324c1fc8c949e730b2479c501782aa11ca752c091093a3a9280ac3171d75404e18c8f72a023050c68a500f8a3a15547014ec587ba00c42518ec49fb309747ec500d83120082805c2af01d1402618282f2a00f129c6fc4d65845e08746b2500587f23c8c7f750038f9a37aa74bc0351d2d4006082814101953ffe2ac851d1d1a384c7e44eeb84c214840c18e368daf022c775426d84da1b5c3704ffd87b60e9c7fdce130a6d3fe60268df69fef14747cf4ff582da3ed27f9c51d0cd13fc628e871e9fdf0f6437a4fed846a18147844feb88020ffc69c4fe99a7218146864f0f8a3e087c29a452381163c3a107c20d041e0c6c29187449fcf0fe45ad4fe58a3a14d239dc4930e7613227f1c6150cb53f862268dfe9fbf14742ac8fd69dfb3bf47e54e0b8ac6382a163c113058d3f7638280051da51d7e144875e9fb712a42518cd88bc310442f04fd983023b7a7ebc037095208c40dd4fd5855e0acc0db4fd38e2237da2f0c03507fe17827e8c4c51c5d3a3e01b8e8e9f9f05740494e07855e0acc2bc858b096e06da073c03b022202ec07341f783ee07a417944a18942381a212c153026d079633a86c103c90b1e16384249f9b1c443c14fcb8a3e08947384e0b8946147c10f8e0b000a06ea770c51d0375051e22581471bfd394669e83f91a8d382e7058e511dc138be2908e2e9f8b00f40fb8fc49f9308d472b46bf8a3e067c35f85369f8f09842a74f098a3a156478440c181ea030409a4ef787323bda723c69b0d923b8400681811c8e03427e2c2c703612c6e130821f16353f0e3ab85369e7302f40a984249d73022479c4b1b8be6394458d4e5f895208c42994e2f84c215320d7c1af1d7136560d98e2f05491d2600b874882d7397c6ca416982d63c340b44fb79f6e053c0a58c8c9f6f343c0a48c9487e30fc42034fa982920ffc719c0911c660e9256ec3dd0062050c18c8add01213e2612486110a793e165a48b5d1edb3a34719802c9ea3324c0a48d0c9e7b09247b145f3830617ca79dccd9044633ba79cc44d0cd13c3e22385210cd10b160268b1e83e307c416242ab85562afa162c2c503653c3605e81389e0316dc1674eed8b8a3c02762c3b9074d3a6e24e85f70a793a5616481b29bf300dc6fc4e83828e3d4271ec3df1c791e2e044878a8f1302243c44e7787b639da372c21b0dc90436181810c9cfb022c74d4df3806e3a0a3b7c5590edd2b661228ad89be30f2c6f84d9d87b23ea21e8c6391f11004600883d08deb00ac37a4d6187923672119c32b046510be11b8d60885b10b42174d63847e358a593c0371d292c961228e7c96370f6c7624723873a1c8a1f7c39d07dd1e7601a879c96230f2c6f94b0b80763cea57fc03d1e792be61b08f6c95e7166479c4ae187b63bb217cc2f91e1d2ac61b08f0c805b0f8401641bb87b606ec1d34629869e3e12156c6510c5103ee2e380fa85570aac156824905562be47b18afe8ccb148410942ab85560ab60528ae085572ac45888af300620e6404382ad05520aac02786670cca1b2c3898b0b163e2c6c113826704192c7e1dc878295bb1a142908f4495632ac45794ad983fe00f425881b3036a061c0c4853d0c16134474c8512956300c41cc8087055a0aac02786670d962ac410b824516162b742c78ad895632c440188399010e0ab4155804f0cc61c1435c8b1700620f7415582a70a7e39f424e83a707763edc5584b1783fe0f2c04082a1054a0f9c1b48c7d0caa1502588cb25162e029458f8b27048a2c4415580310732021c156804f0cce1b2c74f8b0a964f00c41ee8b250a7e12745934fc181ea05fa593c399010e0ab4155804f0cc61c141d383b7164d09d61b482749f7f0f2c1f34af995f21c141cc8031010e0ab41558663009e2bca7dec1f901012be657c8fb915e5120622384809f77088c71b4fb987f20edc3a14fb784720682743c2ad05523a1a7bcc03d1ef13cfe0218f3e80271a7c0094fb582aa3932762c2311d893ece12980969bcf00f46f34de3807a378a7d8c5dd0b5315d42d484d10a293ebe18a85dc9f5b13143af4fab81b21b2a7d4c3f91c953e9e06b80209f4b16ac2ec4fa387363e7a6fccdf9074d026e01f809a9dff021c02783bd1dfd3e861f884129f3f111c3344f9d87821e0a7cdc51d0aaa14ca6efc2631bbd3e661b085ed063a1e6c30d4f97817a04ca7caccb502e63442304c5e90c113e4e2cd85e90a4e181a7c8c5a30581398672f8e609d7f16e40708ebe9f1f16542788f8d8602173a7c5c3811c7338e430e46db8dce1b6a7c4c59309ee173a7c3c59f05813e161828f838b660b3a187c653061e37d23b5c6730ed53e0606d81649eff08ac6714f7d9826305c18c8c069ef7088c6784f7983e606d27bbc7911ab13dd62f2861c8cdf00cc3374f739c121aac108820d07aa00340984f718ce60e027b7c2ef04ed3db62f6861c85a70c1c2db81ab05a50c2e2d6830b0bbd3dae18585ad059d3da612e82a29ecf18342a04e77844a14841338e769ecb09242a04f638c22) (q (ReplayFast.packedGroup 6 0xf740c480c7074e1c3c3438091015e1494092809d04821c343ab81f30276007c05982a5071603d409e8383021e1c14388803d056610340ee851f1c0615846638b0f1c92030408c40f59932322464f851f2065031e05980af013a090409281f3007a06241ee80310732021424e84a303e2396c0da8e9500f2060464c811901ea3db46988d3d1a8e013c74b90430e0a40c466040b3815e0274120812503e606241ee80311846128c1d3870d0eae304c28f8e030ac20a941c58c28815f0274120812516ce0274120812503e62c4479f409d825202cc09281890656016c1ee8031010a09e47ed83a70e1e1a1c04880af068e031c81c812719e60e9c38283990139049e0938c88818f0e9c382839919de326404ecefd030602746fd80c70cc502be01883dd1fb60e9c38686cf184630440578c1303be1a4428f81831eda1cfc7fe81bb1bf63c742b082bd0c1110366988d3d1e523532132c5cb081904a606280b3024a0624195805b07ba00c404282791fb60e9c38786870122077c1a386db024f0e9c38686cf0d7a1c141cc8efd0a3e060c0cf82651ffa19a46fd8f1d0bce0bdc2cf82c10252049a36dccef207233ca1a3c03119b240e466e41df9fb60e9c38686bd184630440578c130d26147c0c1819f0dbe3ff46fd81df1f0d0ae67948d50824f1b6c71d40b3831204941e5852503fe02041f3839109a6016c1ee80310732021413c812705722b546fe84a90e1a1c1438786cf0d0e024409d8df91dfa147c0c18f6906a202746fd8f1d068e19a433181290166031c09b8c849bf300c46448f6d19d6123467a8ee119e52b560188085190e3db466a876919ae334c8138cd0857330440578bf1182612a43498efd03061b0c6fc8dfb037e0ae40f34127824a0f2c0ff8e1f031202041ee80310732021401d81131be2006c0228ed51fb237f4382870f0e221a1c048813b1fce147c0c18f6906a219a43318383068e049c734842515a93f9e6738ce91e5233b27ecc125079607fc0408113007637c400d8e1f03122b6c6698cd1199239a41c182a304ba0dbc2128caf1dc61c4c7948cd69dc7147c1ee8031073219fc3648ee3012204a41084ed598222b046098f691d870e0c7344e1f8b8a170428c42b3855e0acc0d8418984560f74018818909460e9c382871103bb339c609804f0f0633ca0c4c22b042e04940c481dd19de2d9e0f9803d079637c4087808100aa04621c8c2ad204507761158fd8831308ac11e8217024a33240f98f3f162233ba092c03107ba049425183a703ba387c5b38b64824b07745b08e1f03ba00c41ee8b3b0312024434087091da63b0c01883dd01221a043848ed303ba406c0ee8b5100620f7404886810e120e9c24e86850d9e147c09281f50722099c5b2439184220c5c1c84ec39fce2d721c8ce951d762d5480f8b4c831307745a8812503ea06247c28b5d029e2d54120903f04ba3b520c4c1dd167604940fa83dd03122d24761903f16aa050c5a68ebb1f6a0dc42f8817f08d60b8424683910545062609d812503ba00c41ee8149027a2d545a682410312411624e83a70e0a1c445ac8b5b1e522d7a761c25d03ba2d4428f81251d86090476a4ec384ba2d44018808516aa050c5a68ebb062e0dbc2f88ec304213b5601883dd1da9406e5a483ff16b5387e11581dd16a1049670f81dd00620f74042839916762d3c6fe870d0e0a1c3c3678687012204ec5a881831f963c7404e83170cc602cc092813716992d9e01883dd0e1e1a1c048813b0732147477090291ffa2d9c8228b5c9c3f077411e8b4e83bb387c0ee4fd9847a332270fc0310146304c1159039184d07760518c230146309c05181dd17e2387c80d8c1100620f7482380910d021c247ec504783ea00c409d8149027a305c603824103120a9424e838b1dc230a280dc0a3184e028c80d4e1f8146387a7ecc3dd1d2e30720eec0a300620f7470f8c1b03ba30440fa8339012219f43888f03983a36ee7fc8c208673309c19c870d0d9e1d5c6098dbb048240fc7ec8f3e9b770f7460b814f028636ec60f8c0718523ed475d848d1e0611aa19cc03107ba0e9c769849d07ea3a5460b814f0286307c603826d9f6a3aec781901683bb028c70f80c504f200c41ee84a91bfa1c3438786bd0d9e1a1c048901b1826147c0c18fcb033e3ff40d08f1d037e077419c859f05820d74136501b80620f746fe870f0d0e024409d84a90a3a3b8480d8ffd1852307c822c5f7201312342384e1f8456304a3a4c2af201106260fa81b30e9204dc1a282a4803f010c1648e951e7e007c0c48e1f01d5410e120815b0e9204d2820c7110cf93b5679f8e950302127476a8edea07f0904150503d96aa3ea45ad503b89523f2c7d5819e9fc715c42bd85c31fc540e628e84a30aaa06ea7f2c523029e3c826ddc5ff1fc9174e18085d29b6312a47fe4b7b8e0e3a5a5bbcb7707860ee46d74b779b760edc6d94b739b622ddc1e183b916e52dde6d88b7b076e2dda6d8c3c7078a0eec6d850378e161a7c0694517897e145a1ebc3d7206b380423150338ac2380a737ce6f1d1914c628e85550a6140c605a8662a05f172c4a54019803e00640754fa980620f747d4502d9d3206da7b4c4a91bfa1c3435e86cf1f963da40cf4fe58aae3f92770c5571dc13a561208e94a05704ec0484de18122378405050298a3a114a240c4110901) (ReplayFast.packedGroup 6 0xaf40b5811303ba0cfc24e83a70e0a1c3c3438091068e351c6778d4d0a46355a1a3c13b00763cf46898143198202f475d8fb506e205fc170805502221dc4751433f87ba00c41a38d47067e39441d2433f87ba00c438786870122053c19f8d12868f3e2419c83dd006233bc6a68d13198205cc2268143063238d404841dd822606dc0b54113857a06141ee8031011a077401d811283bb0af40b5818507ba00c41a38349208a0f740188b5916b62d445ae8fb914ea1c343878b550d9e1a1c1248091028a2d945a68e9f03ba07d45a7434982d60d1c1ee8031208a061415e816b068e0f740188f8906722d645a68b5b16aa2d7c0a18f29208202421a3c0a302d50c6e16e827682d7061415e831b02d6308a098c131001a084a0b5c03b07ba00c4046811383fe0f2c6f8808107ce387c00d80571cca044c15681f10a761504247849d0492195c1d382a30e1e09dc343836f06ea024409c816a8637308c18d8c1c86733aec7da837106710c6e15e818507ba0c6c59d8c1b183e1bd438287111b750cfe124853e86370c6c59d43399f1217c429d431b87ba00c460d831b1842127477a8ff88637309c7c48c171826306c5928c2118223fe40c187130d920c6a191c48b0c3229da18dcadd0cca405460342bd824e077c15e830d813a355215ec09d1a7e07fc01d809d07ba00c41e58df107ce020402b84870202044c0f882bd07f20e94382870b0e221cac6998f2f088a130c2e48518857b02746a442b986ce0a8a0f8c3e71c3e12347d88e64824f027409381df813a30920c2c185044e33bc0ef81850656085c58b8185044e07c4609429f9d023ca20efc1850656360c0c282390656085c04e81df007607fc1e58df105420a9470f808100ae01541b4830d021e2c5473441df830a089c04e8c3f013a028c5b641dd817a14f4212860d06460d2414f827705be07720c2c217030a077c6898ae915ce07fc1e582a1054a0da406341df830a2d540518c1683bb14f413b8df503a6144a0c2c18503be07cc0ee8f3a83bf00ec0ee8217160a2c2415082a507060e2472481111e760bcc0e68f3e83bb00ec10b81ff07962c446f882a51c3e3cfc1c183891cd22b7c1118ada830b061461181b781462d820c2c1dd036e06140fa81de830b06140efc1df044607c60518b5083bf028c5a741dd836e027409341b7813a30940db81f5027906de0c2813c83133dec66d418589623a5209ecc110446304a093c0a316c504962bf8406816711340b98482813b027409e80312072309c01883dd09460e9c3828711016604f481c82b91a8102ce018813d207234d204ec13d024a02cc04e8d131846062409380b3024a34c40f98b03160e0274689813d07ba00c41cc808519de147c0db80910d0a19f434086cf0de61a2438886690e123cbc79383a507da077412e826705460df40ef83a70b4212840c241df8bf60c6c19f41dd87ba00c4108901f11e20c5c660816d1e1906de6898031010a053c0a18d4719823aec7da83710be21da469e90271a99062668983dd00623f6c1d3870f0d0e024409d814f028605246a38cc119323ed475d80bd00760dc40bf82e102223a8a09ec09d047e3dfa093cc991f5234f2063c03b00fa3adc04040b3824a07fc059803d018e0f2c6f8808100aa049c094c3150231049e09281ff016600f41e58e1f1be2015c732410f85660a8415283690e9a31f207acfa91839031e07a80c7024a02cc01e81ff07ba00c40878127093a12cc1d387050e1e1c443438091029e0f2c1f38df10672387c0408057022639942ee848d1a723ca46a24127821e03d40638125016600f40ff812707962c441f3851b036e350474c8a75091a352a093c0b3024a00f40ff8fd5021e031c04e83dd0062049c60e8ce915fa0f2c5888df10a36099c04081b70036015c02a901f02260b2c7218e990e9a32ec73482a306de04da093c125018e03d4059803d03fe3f54087809d14ea049c02783cb16220f9c6f8851b1dda020428a81b70036015c02a811309860b2c7218e990e9a39a41d9848d05461c4c675825d06de3b8c09b8cbc824f00f40ff8c1f07962c441f3851b091a40b2087c0f5018e0494059803d03fe02741ee803107322ba460b8d17009e14741e58b1107ce37c4040805702263994087849d09660e9c22985dd091a343a087cd0d0a2a06dc2618e99076612343898d0f0e0e3ee207ac125013a02cc68580c7007a07fc1ee803101ea1a2c3978d351836339c57b83cb07ce37c41338081090e011402b901f0202028465c816d1cca3ed469585c91a5a0fe422240f587ba00c433f870701220e9409d814f02860fd46968f051971031e09280b3007a07fc10b82b307962c446f882a1054a387c7e283691cd102ce059812503fe027429283dd0062031c07a8dfd0e161c3c3958687012204ec7db83cb07ce02042438391020211cc7a883f5088a172428d85b5204103d6059812503fe149460883cb07ce02041c88ad4818f02cc09281ff013a0f7401883990076031c6fe84a90e161c3c3958687012204ec1e58df107ce387c040801b00ae121c08081131cca17247b580eb07ea16ac22285dd1a8212348148d38818f049405981ff013a14940188085199a30441e5808107ce33441c88cd314ea33543b4902719ad030615a900a816702746b140af84820f74018801f1d2a04ec752409d8062)))) (q (q (ReplayFast.packedGroup 6 0x2dcc6d08d6116e103ee07d802101fe10626bdc5ed1acb151c6b1c61b0ace32963b387988573388c1b782b88937073c24d818c987f066466c4bdf833207046cc409b82ba026a5eac2e905ba080a5e3c3d9200904c60988726977b08942c74b919d020ea2544c0b5027e032a540c3b71e511836027860c8137094c04d40b78eca159a024c5bf0382078c0f38675005239c40c18049016e3ab227dc5e90c0e13ec71d4a1b85de1342183c3071f0513062df82fb038213024d1c36b02fd0dde1bb8e8a8c6b286c5408635151110be1df8411134509ce5e38272846708cc217472f87721cba2f3c3e10bcd2db61cd8eb896cf0e6c73e404b8432012a574c0bd1da116ae1b08ae887e316ac1f843d186020f423cec3d90f3903f607e8e88962f022c71b4679804e19e258ac3b9003d2c461df8ff8824b02f4768812483c300a40f04b0f89123d3a337c3bf0cdd1c7e1cd8ff2885f10bc6bd821d1b0914c61ef851d1dde37b2228c4a30a3a0f6c1cc87510e0e1c7c22885308f8728fc3e1843b14d101ee00b807a960f08dc6b24b0387fe0fe46534afd928a023c41f442b88561ef2543c14f0bc11dce7a987730a9b1554262851d0a9918f6225848902e618f252fcbe517aa2f8c2518563072e3b5c5de49558b12101a03ec017003601f24a5c94b17ae0ff45c8494b87fe0fe45c9494989c613bc52f463b8c7e18c431d46398c72252231dc63b1555252627a84311b8124c6173858d082d18ae49889530c562552499c9491266138c4a548f384a623ca50cc15d1c35248e28e83df0ab23f22463c1571ead1dc618c8f730dde0cf234bc2191dd518f62088e7b1e4d0b1e0e7802085831df43bb86c50dba079c160805b018a045a092c409017a0b1c0928771007a39a431e811105e6061c010463d881202f43e68f390d2d04962b881248c6718f43198a190c6a2a1a319c6330c8628da31ec63f0c7a18b450e41b980860b240dc48bd924622f413e88c692470a04144892282370bbc08d4ae98bda0c72573cda319492b7e2d585dc82631ad4368813095b71c44797429d84ee0a7202fc00b00bd2b56038806b004129de12784b11cc523d60278e72856703640ce424384860aca250c18300661282419c245056707cc159482f8b4a0bd43dcc32d0f6338fc1bf47718af216342034769844e3f923aec3df1d051d06065800d1dbd1cbe81c900f00023f343a746ff83963d2437ac4bb03691b6e1108e70890700fc2414697864e04da1b8c1591db2005c09a813706e239d2348d03707491a1e0268f9c8d033b043d8467788223fe430c87170e7a11fa259c2210965004e05a8012884b02f421244b3863212ca337c39b088e3ba47fc42c59c0a3a0416246659d663cd21e0c24702ae02620f0c3c1009a078433b87828c1b0f7c045866e8c130c040f14465829a181423245fb8a3a15343ad875d0d921c547498ede8be71f245d245f18482342a2f3c14b005a1a0c79244858c32122c20884848bc300bc7a6459f8d2e1bfa2c3c08b0a42060c7dd446988d215022bfc6b50e8115861de8ea68a7314847a585f28a2f13ac27c819e81f303e420c44b383061992257c44d027e0c640c1852104423d1c3c244a185760682241c2471f9d114622883a2888b1d6c3ae87070e2a0e9c0008782881b00dc112903a87db0fb45ef83c317b50fb61dc83b717c50ace01e82b28767129c7d643919eaa02021a4c46701d10d1e7808f830a790cfe7f59018861b36fc1db8db6855b0edc69841df8b8217142b8857d0a2d06262bd8586825720c441784dd1065049e5aa822716a102be2168a4f1496139447a401f813a007c05781df1a7e027468a83dd006202147d48c9b1a6633c40278a751a92049c75d8fb506e217c43b48fd31a9d049e68a81271986024480f83190d0a19f404f86cf0d5604ac097800d07aa084a093d011198502be00f80c9055a077c09384d303e602bc0c442ad803e032404e83dd03be0ab4747870d0d9e33c42c78d5a855b027466d41b787fe0fe4656401f803e077c0c4c09d19360f746998d3f1d2e1c143888f291a9d05ae20083ff1b79044e0278df2803f085c06484d3013a077c0b580a316c6007c68a822719e1007e69f8d3307ba0e640428113003e35246618cf11f72112c38487210a42356a0b5c09d0311007e0a9801e8227058400fc1f3003d032608980c902d606dc64c8f6d1a8d05ae0b580c9022606dc64c8d3d1f523cf468941b7855a06dc0b580c902260f74018830d093a0e9c382871108190c3610b853d1e7607cc6ca41b7855a03240db42ad8192308a0b5c30d0193044c1ee803102d603240ff83cb07ce020415e821704920ab424e8539074e1c2c387872b0d0e02447db813b0202121c70f847307ea3d4422285c91cca0c6e17782df02310ab629d82ad0a350af6150853f0a8212bc156813d9bae1462064c16b02260324051813d00620f7482241dd9e2e0744179413d822605ac06480a3027a07747c2429f853e3a5a0eecf89207a2d2209ec16b042e14fa064cb3b07ba00c4064849d074e1c143888f03183503d608283ff0f7103265f880c91eda307c5f880c91f1203d460b40c9842e077409e405f833a002402f80c883bb07d42588d951e0d061616f831a82d7044c04e83dd024e07fc1e5808107ce04042438c9b1a9e34fc2f08d3282270f740188399030a) (ReplayFast.packedGroup 6 0x3b3424183c90972025c10b8ee70b0602ac14d84cb01fe3364611810b9aaa35346608cef1aae34c428f81730306099c47a40ff882a03fc48284d7121903fe27884e5151502ae2c185850f921f4401f8ecd09060f2425c80651dce0ca404b80ab05460c1c6e8810b01fe1f342098189094a0d6a0c4c94913f9042e2f7857b03f60f3207fc7c909061f4401f8ecd012e01941e48ee70bde05e405582a3060e0ca41bd85850af61f3420980ff16160622055c6130bde172432f85850f9212e43128279011a0a5c1f284f319b2042c20987cd01fe016c0558a031336066447140ab91a217242798cd90b2e11d42e7877d0d2a02ac23c84a5883e10c44ff44799b4236fc73b8d7e81ff03fc1ad89ff083e27f223ac8d108ea28844ce88e909e230fa23ac0b709ee13a447240b7816e173a20ac4f709ba13a448143c98b9202ee3e4803f1d9a120c3e880971dce184c0328377068205b432a8fe30c920ca410b83e50216105405d8deb0b0604f40eb829703fe16141e48413093a105c23a8477813e307c6128c1318222cec1ef80290d7d11d64af897712d610be23e8700827b04f415140bb807e0304074902301760a5c1bd8dcc882b00fc76680950f92408c0f681ff082a03dc06a818d0936126428843778c260f9c1e5835b085e18546c185850b0617bc3e684130cbe0ddc210442f8aee15d42d885af0826108462e866106ef0a6c1c68513143604721adcd4119a630746748d3f1cee34721a0c32908ee18542f185830c26192432a84d30c4a09e40bc888f110222541b08d651ac6150c4348dd7111901960328341085e1f44241803f1d9a3b9c1bb817906b50dde30982ff0b920df4312827907ce197c1e585ef0c460ddc1a9847486b71f44241803f1d9a184c26985c90c920d6c30a84778aea16bc1e4c3e50a3614440f684d086b70df43e88483007e3b3430986251dce0ca404b87c9018a129423b810b05fe16542e787770dba178c13c83c908f21ee4579888b03320d6c6b286a6894b160c2b9803f1d9a1f2425f44798bc6160c43f835b1aca2dc44328dd710ed11de1be8279021611da217c34100ca1f44241803f1d9a184c3128ee7065202543e48279018a12e40bc842f0b2a165c23b80e3113510be17f837d06521f2413c810b079210bc23bc8830f7221d223acf710f0110be274842f0eca173a1e4c3c90f7205e443c442f8ad23f6c69143c982f222121a0c06505fe0df43e88483007e3b3430986251dce025409d809704f202341ac83810df61bf43bc8695015a0d040584379894a336c2538d248683184c04f8625042e0de430a85850c26016c1bb8f95013e18943e483e50216104c1e484d314b217541a0842f02e632e21e4c7a902e6330c6628e2b19721dcc660437980b617242c885af0ba2173c26983c9079a13cc14b81cb12fa135c4bf43778b92184c31287c90cbe17bc31183770c2a0a8c2c88e2109a6173a032c7d1090600fc76686130c4a3b9c19480950276025c10b87c9018a023445483790c2a16142c185e30bde01943288f6b1b06187423a8417068211dc4da847d082626a223bc47908ee104c4d64341984233b465f8701013e3dcc37783408f5334bc6a78d511a4235341628b5e88eb02340628483007e025c77383290fa23b3430986250c2a16142c185e30bde19443e48d830c3a05e47b5887310fe1ea4437841310e2106c23a8d3a8f531f44203461d82f209e430e87a9065a1ec468885a3114e22b423a841311451ea617a82791106222c2d1835b07021bec37b86df0f220b0c30d81990a8e1a9e42f829710cd187617a827906b2105c1c0832d0df61bdc37e86df0f221a54056809f0c3a27ac4b385a3052e0b0c0cc88e08c3b186c30e854308f225846eb89de80cb17bc2f1858506fa1f44241803f1d9a184c3128ee706521f2413c806506b2104c08584170d4e265c4fc89db05ea11f47c546a7865a1c044e3847d1355105e7ca8c1682173e0c18382df05ba09dc15140659dce05e47738483007e0ca43e88ecd0c260df42f7865f082e16143128279018a02341f28413112e229441787a900ca10a408580b10d2a1a9a417c03f012a031406e80db113e20bc43d441782f2221a1bcc3290aee16442b985af0b4e16cc458899713ce0bd4309862504f202341bc89f906b60e0437d86fd0dbe1a5416180ad033223740bc8297110e027c4b143798c92278c311837706f20bac4b18887082e027c4dd89da916316bc2d985a70aea15cc2bb88a90c261f244ca832d136e22c432489b10c460ddc1bc82eb12b621ec20b809f135626ee23b8c2091630d543128279138e17b40bc887b1162134c25288f7135f330c0b98d4e916335945b888b112b5129625184a5199d26563e48d15182e33346718d091cee345a458cdd713751ec617a87b09153184c312832904f222a42d785a70b662a4c4f886e3137d22a630983290c2a16142f788a90ca227c45548179082622c453c847d1c5122a630a85ef0bc60df430983290f92197c6c18f6b02f222a44ca89c3135e21e423c8e289153189413c82f5115222144fa89e106b2376423c8e3891530bd4312827906fe0cb437d8d110dbe3e4453e8a9708f222a26c1c6151ac3160c25f46e385ea0dfc19686e31f212dc62a18d628f730bfc2cc87b883f705e41bd818920062c2a0c4c1fb03d61db40c48e4e81ff)) (q (ReplayFast.packedGroup 6 0x2fc06088b310da222407688b6817f104c07c83f10b1202fa09ecc191842307c59d8447178d03a6459886d0a8e22da060c417013e25944c9842f130d02fe06080bf01d1042e32b848e81770124151803f0fa201943e48ecd012a146c28983cb093603ec1ad805d070e0e3405d810b07ca1962085c6230c9e1f3421040f78d2a1d9c0568567131e027c45940ed86c235ea06ac5890aea101a05dc11d01ee0352055c899087622d2033c7d90f8e107c3e7406180c235446ad8cf31a6a33146a58d17089a0e6c1ef8dfe80c305e40308cb1182633b467881730aae22ca030c17900c230646108c1f180e30941cc83d9089a37fc60b406184ce21b44c78557135d017666f8d5f1a5230a467a8e771ab901263e4848300ba3dac030803f1dce025c14b82b90532097403280950276085c3e88ecd018a0234024862500ce123c1f385090d5218d431b8a9d13f6246c0cc832d1999019e31289c10c86123c4d9404984f201241f384870156266446989a506aa0bec03380ba815705e413c82f5015602dc4e7888900ce0d6405dc3810b3e02c205bc2f504f20d54196837f1a2a1ec468886fb0dee15ac2d286df0dce0c7415f8e3b1f9611343668e0108c2343a055c17911be218c19684168093134c1e585090a0a02ac05d804911be1b8c484404985ea07040248355016d02ee4f786e3151d012617a81c1009202de4f485a31d6901260e082f5054e0cb41bf87b10df61bdc2b6856b0b461d2c36186e7063a1e943d384c91c76148402440ab9332234c4de82a906aa0704260862101da018c78a87b280bb0184241803f1dce025c14b82b90532019404a87d11d9a1f2413c80c501760f2c02e891913ee02ac05b89c501c6036c53787d900c62d6c5ae83f916ad02de19687b10b22168c2d28a9914de255425f40ab954e1894321848f1509017601f809705320a5c05d83cb00c2120c77382b900ca025413c80c500ba245c4f980ab13821ee431286a90c7502ae07180db14d6042c3eb405d80c20bfc01f809705320a5c05d83cb09063b9c15c84d300ca085c04a8279018a023431f805d06aa1ee41c086fb0dfa1de434a85cf0162165c055806311a6038c47f405d8c7e0bfc1da825d09a6031446f813d1332166452c80b70efa1ddc3c086c50d2a1d9c36e86730ad22bcc28e8199032e06447fe89e90a0627bc0e081e700ba02b41c08ce506b239ca09ec0e301b627643da810b886a018c5ad40b785fe18fc05b40dd85fe18fc2b3876b070102ae01f80950156269c06d87c6815700fc04a80dd01c61eca030c483007e3b9c04b829705720a640328217012a1f4476687c904f2272c05580bb07960ed44758a35060216ec1548a3104ba134c062810b145a144c0e0849d03f612fc2bb85910b6a16dc504899f027a1edc6e78a11083e0fa417c8e2d0efa1ddc16080610d8a1cb40f18405080606441ec83a70e1a1b3c1078ce883f716242ba8499080e282409e87b718ba03540f6c1d104ed04f62cb8063086a38b2085c4d3018a375c2818589092215d451284071412042c4cf80db0f6e018c21a8b6f16fa12a45b4410b8b2a0c040cc82c30dc21b743a38777095a12ac2e782f907f2155c6b740bb8a3604f424b85188157019401f809705320a5c47580c504f21f242418f6b133e02ac1f38ee70572272c51887d102f2224c2478a0109a618942eb864b147217b41b08b71145a126c6eb80fb0a0216245088a25080e11f40cc8a09083a35aa055c2f709a614242828a25145a168c5ef4065807e3b9c04b87d109063b343e482790c260ca431280650156395405d81790216134c0f68299060e0ddc6eb864706b619742c285e30f9a104c1a083c9082a2dc41b28361110107b6309841b03d9042e0bc8e550c26085c25c837b03f6132c23a829b0ca6042c6ea8a8c88eb223404f896e88371954328841a83f7130c3098e5509720dec10b84750536194c085870303f511d60bc82a30f8a106e4b9809f11210dee10b8299052e0dec08584751442136c474437b9e3228a44738a1f09da042e0858cd8817700fc76684830fa239540558065012e3b9c3e480bb05320a5c1bd84b9083611e478c88e7143e13b461144798972106c611847589c21354472441b9caa28844748dd71846136c514437b8532097472a8613060e0f9c1bb83b51bae191c1ad865d0b0a1f34209834106f60f242a18415942e281c20d8a0e87932874509841b14150dee6408c3318823bf462f4341942a281420d8a0c860f184c26982991caa189419482790ca219241a08a2f146e27241b285ed16e2375c51540bb815601943e88483007e3b3430986251dce0ca404b87c904f20c1c26980bb03da19543288649068228ac5178a3713920d942f68b7083db184c1f383770ca6143c15140bb8fa2120c01f8ecd0c26395426881ed0546194c05d4307807e3b3424187d11caa132c3e487d1007e3b3424184b90c26025c61188f703f6191c3298a2712da28842a38c2683f72a4c5118a8d053606262708906815701943e88483007e3b3404b8ee70f920f2425c80ab0c2a16442ba85b30996062447b8c2301fe0a6c51084dd143d062625c86130c4a09e40c48299052e03fc23a8d5519de348c73b8cd8831305e425c818919b235546778d571cee348a0c4c0ff0536062426e84e9143d0626447809f12e102ae3e487d1007e) (q (ReplayFast.packedGroup 6 0x36e20bec2fb066a209c405817d0fcd0bee3f187f5100a05f60df817c847f184c11f82f985ee0be46c98d1485f318042ff8da685ef214c42b862d10b508fe3098d191b5236b411f8bd885eb091415042b3998233bc5d78d1306320aca14bc309052e0b3a179c3a11076203c41c883f103e18b46bd42cb86120b3c16581f302390b2e02c82cb1c3e2c22165c309055e0e1c16880c71d610b0e04f8b888567089c3fb405989a60c2c02c42a7906a207419a87f8838b07140e987eb09ba1fb20e9c4f714a907163f7885109c2213209bc36b026d04ce40e84e3104502be2e1836d0e9101661538133015e0a840d6830901fe0694279805903aa0834168813302ef0b2c1034059861201641068118815f02bc153813303120c2414c8369035e03fc2db82d11c86035c73c81c503a21d240bb84f709ca27b44a682b3109505de0bb84dd0fd622fc15988d882ef1fb446d82b3118102be1538177035e02bc07f41af86d217140e98748815f04cc0bb82a709a60c242db82d101ae384405781af057f01b408e40af815e10b454f84e7122905de15382bf054104de09b817685830dac7cb8e60857f0a9c09984d3035a03fc10381c9099d0ace047833315710a9e14b8132853713641598a4d09d2292a14bc1f31d6101660368058840f0c2408c41e381b6376a061c2d10aee030a099c309059e15d42b88f5501b6035c06f86291ed63c042698189055e0a9c3a4874d06d60db41b481330536085c10384cd042e024c14b81e313ca21045468a8f15220ccc3138d1883c70afc27288d70fd22324484890b0bd20ccc0e1854903c50afe4f38a9b120e21144c48a990bd20ccc2a481c103c50a5e14b8d19057e136c26b87ef11ba2184047812317350afe15f84f11222189c48942bf909a243c04781951775081e18482cf0aea3dac78084d3040e13341a3807706f20ae615c82bf151613d454642bf89c6137c54942b99492291426e8a46856713ac2778a9e85370c2416785751ed63c0426982b30536081c03b8937099a24cc26c84ef129d0ace18482cf0aea3dac78084d3099a03fa153c3091eaa035c06f8f6b1e0203ec0e480fe852f0a5c19a833b0fce13c44134297852e0ccc3f884f110ad0a5e4f784db11bd084e4238821066a1ffa0e4c1cf052d062618483670392084c16740ff81fe3754549818915190a5e0ea820c83930d9c18482af054e0a5c193857b056607220bec6090b2605f20e4c30906ce0c9c2b982d1039208320bec17d0b990ace7348e18854f084c721423f847e18144034297852e0d9c7268e22852f0c241b382d1042715cc193420f8ffa201c22a87fa8393061c30b41c5835e3c0208dc309055e0bcc3b6811b03920714106c0df1f4d03ee0e480fa83fb17a41b08d591f321e5410f8ece83f717b437387910b56098478941e386ba09f4105826b063a1ba436a41df876e367474e8df68333009c1fe9000832f0c4c7d28c2e8323156c2e58aa8827b0f741d3410d8bb238342d3853a81f7071401040f783060c643b8833d05020acc3784095906e10c442240658822122c21e406185ba31747514049807e3b343e880971dce025410b813b0092019403040ed9e523a046fe40e391e21aec10640c18a423b2a032c7c900ca336c6618cf10306353c6ad8c251a661484027826702e639ca032c7c90c0a33ac66a8cbd0a3e060c18c8d450426113436686b1025e05cc60f4061807e3b9c3e884831d9a34546718d0f196a0f7c22584171a2e305c6858b67009e099c34580a0809301940308049007e3b343e480bb86f2348a055c49903190196024803f1d9a1f241cb8065007e025409d8ee70fa2120c76687a7018227a4711832506de22ac4c580ab013e307c1ef80ba8183018424180c11a11037681a87548183018477380bf996e0c6467240618092019401f80951dce025c2418ecd0f9205e40338397073204ec10b88ab01560f6c05d89e901820a6414b8a95144a242405f89b9065a344c6668ce309f20182060c8ab1316027c7be40bf818a038c06d8f6b14c21f4c54c80ef0c7e043205dce2306de262c04f8c21182e301c05bcfe1182502ae68a8cc319e20c644f48e2306de262c04f8c2480cf3f6c1bc8d5480c3147c02ec0371b6101260248065007e025409d8ee70fa2120c76680611dce1f4403280490f9200fc7668483012e025409d817909a6085c13c80c5011a017414d81ff00ce02dc055886d112602ec1338ce91962339c6768b51077e18f467540bb90da0d5c45980f701ba1bf445a83811ed60bd443e40ab813e1e8c4c7898b0156353c65f8d4519da335c28f85290896060c58b40ab810e05cc65e8cc319622d3465c8cbb07be02aa05bcc21183e301c6098c251836307459d83df011202ae28f866e80cf07fc0fe81d704f21274286850b1e020f9c243848f0cb60dcc03384771112224c45a87b910f9019e4ba8965016e257202ec065009200fc3e48ecd054602ec05f805d00ce0f9c284865880cf0124151838d070e01943e4803f1d9a120c3e88ee7012a04ec05f82b902f2195c1f2851903be408424d849701f613442bc85b505de031c08e835b00ce04f406080aa817f3b343e480bf06da188a05fc5731ac102ee02482a3090600fc77382b90fa201943e48ecd012a04ec26982791dda02ec7b5810b07ce0f2c02e835b0bae04f432681790bea) (ReplayFast.packedGroup 6 0x70c5f48231177d07ee1a5834d01260b241a2834f04e6109467f8ba11966051410741ed869e19620e1cba102fa070c5e1821f176d070e0be8231176105f6107817d08b206a622b894282fb3c5c45e410f80b20e141c586250c9e01641a7834b061204640f682c903d203fc1a680df0126035c0d681a5068a0cac212810f1612070c0be82730fea201c0fd87fe82fb33640be8b07035107a62e281e883db144c77681e983921d220e8c51b1bba14420e1c3691e2d06b602c834f01c20d3423941a984622fb20d3cb0704e5062e15787491cd2062c010418783d2061a0c6c2c9031a0832087c10f1981069602c834f069614f2070c30901c204620d1c2c902310626681817b814a308a087cd47028a2eba04ac12309f501661848059012a0ba41c740c386be0c7a04ac09509a60c2c0f680c3012a0164087811589a60c241028e1d00e201ac0d18020821f02540f681d11f0206b41848115021e3c0208ac1ad03da07447c0809509e607142698309022a0b442ba84cc822b02542698309057e12ec106410f89a606ac70781c4812b016404a810f03da07447c081ad03120c247c183e701860c2408e83cb00da04540d282b2821f19541c94095821e02bc04a80590cb20e4a087c0950612043c2d68f6b05a2069408e820d02cb01b41f340958612043c77281ed03a23e040d6817b06d60d4c0b280af00b2062475f83930c4a195c0d38095101e1f6c40d88171026168410487e51f1a1dd43c88f7508fa03e4408409586123afc1a98ee5034e070c41087df109220dc421884507e6078c3cb82330ef21fa42e681a9012a2f5403b882c83870c2475f83531dca069c2cd81c310a220943f08855046608243f642338bd20aa42dd81bf06023e343ba86e70f2219d47ba8d5902de32cc130832083870c2475f83531dca069c2cd83090386216410487f3037e0c047c682830efa1b14109c1e700b60472104c1a904a9070e293854707e61e643b382870ac9069e414885b103220f4423885310ae17b42d085470c361e5c3bc8f1b1f1a10c43f8811d00ee20d2087c1ed03a23e040d68165015e01640c4810f093a069c14d81c3072614f431282091052201c429820b0a5635d2104c1fb0a5e08cc5e841fb9012200c2a383f30a4e32942b241c3831205940d681ed03a23e0402c80af021e069c14d827d021e06240d681ed03a23e0402c80af02ca069c14d82871005069e24e8cf7034e070c40388090fee1fd4402862703f61e1c7c98802838714f467b8bc91a29069e67b849d034e2f2429e8d14834f3dac0c783090b5a0b4475f88070ff620243fa859d05021f8c0d1820d00d6082428388011006150c0e185270e75043e0f681d11f0206b40b280af00b206240878cf704263dac13d81ab034e0adc3fa421399ee3afc184821304f7204c13e87fe84273c040d5817d034f2f2468a84b117a608746bc417d900e1fec40487f70fea20143f1859d0c4e07ec3ba8f8c821f07b40e88f81035a062410983091e0216dc16881ab034e01641c9810f0cae0f9c0bbc5090615043e02c8393031e3afc0c481ad03da07447c0810f02ca0c240f18177023a08340be806d08620a9a0bec82710ae0cd44024177853605f442b87f102ee201a0bec62502fa09ec15bc7e30506200a13dc33504f61f9a14dc80b10320cd43fa41e38b2e167442b41d183c607420bbc27b02ed0a6627b8f8c852f10c42e641ad82f60dac0c48309027606b47cb8118847f0a6c15c41d1847e05ea0d6cebf00b206b41c9865503a205ec09d823f9d5e31720e8c13b08e639820d6c13b02f60dac0c48ebf040e3e5c0d6846d1cc106b609d8e1b040d05ee1848059071d059602c830906d20e3a08ac309041a00847aa803d0229036e1b5817a80c30da40e8874880b3018418482bf01b606b4184811d040e018406f83b500b237c40b240c38612035c06141659a4603245d740db83da036c0b287c91ea907b60c4820701ae036c09b8f9682370c243a4811b203a0a820c3c187036906b673c8e1b1ea905de0df85d2821f1fec40f83351079018608785b702ee3d5406f80db01ae16b42b882af035a146c6e681ff00c106b60bb8f5500920164691817700b2043c2db8ebf1eaa036c06b85ad0b6615c40c48309055e047409b8f97058207b41b481ad052d07b63b680c6835b09e41a9836d070e0bcc4228843106e18e4423417782ee043e184811d03da0c24168823f03123aec06b8e43059e016413c8ebf06fa0adc73c813705da0b2c160810f042e06b414c8de700ae02bc6918297061a0fb41f383db00621234239809118fa17dc34283530de60bcc1a180951b2d0a5e40687dd01920b0a087c30905a208fc72182cf1d7e0b2c0f681f3052e0c2416781f305a2035c06f84b70afa403415081d1021d0b2e18482ed03e60b2c28c81af05410bb62ee830f0cae11ba165c1f31c3e0abc0d680c70a360e1c2ee41ed861207b408e42c1975e33040a18d1283db0c24167824503e60a846f3836903d90a5e6f78f78847f0c2416782cb18fa0da414b82f50312390c63e830905a20b3c73c82c11d320a5c1b6805905da0bdc11f8dab035a146a17bc61305f10bb630981891c8631f418482d1059e39e41608e99052e0da41b682e905da037c02c82fb05ee043c0d6851b0ce10bee74c8e791a320a8410b81ad0a3637046e38bef14ea))))) (q (q (q (ReplayFast.packedGroup 6 0x164195834f01c20454049834513b2193c53981770d8201cc537834b1286030c1c2830905160c0427b811d00b6079c0de81c10e92171453340938186193c02c83850c4a01cc1a58345069e0c24049892f13ee27ec06d81a511bd036e02c834f068a024c03989f7070a01b418482af1bba0b4c03b89ef01be035c4e780fb08621d242e3812113b9024e061864f00b20e141c5807306960d3c184809312ae2ab406d87490b8e171453d8aa5083e03a403b8a5302430eb459740e992360a2c59040db861204641788059069e0d2c4ab830901be035c0e480fb02462a9448d89930a8a0a2c1058d768127030c08a810f0c9e01641c2838b0c4a01b419583610bda036c3ba80930c361e543748ab1028a050409080e90e9104862db857d159e2ad4164813681d30c241788119023a016416480d701be0e1403685b70612062c09b8bb2812701cc02c834f0a8e150c0498187132206bc551409380da01641a5834d069e0c24074898d12220b4c0e380df0e922544146808f01262ada074c2af035e377446640db8dce1e4407440c3822a043c327862501c201cc02c8345069e0cac099812b0eea1b9c3c880c308b62aac07489f2818729b44ea85ed1562030c09080db113904ce553845b14d104ae08a810f0c9e01641c2862501c20d2c1a2834f06560c24157812b026605bc0d7817d08b623ec5318077038e28fc3a484e30b8e17342138a5682fb04ac3128a6b122e2a8403b8a510862138c2e6416f82fa116c4a98917131e2aac4f98ddd041605bc550417d927e23ec4c18a6d13aa37741058a6302df15247cc413380b20d3c070812b022a043c1c28625061204647c684e50266116c0f48a62826701641c2862501c20d3c0c38a6a8257165c2c98a6a822b193c02c83850c4a0384039834b069a0d141a7832b06120abc099812b1006215408a881504163e642a4817d1095045602c832b069a18941c58385055e0c241a78345069601cc070864f026604ac428880310aa214c2f4816f0eea164c41c806d035e069c3f682d300ee071c06b8831022a0a5a0d3c1d31f1905be1b085bb05521b9c3c881a915622be440a812101b609bc3f081bd038e05bc3f683010ce904ae157830900b20cac1a78345069a0d2c03980e10c4a0e143278133034e20143fd88071012164c2f4836102561dd43c8861b07e6150c3fa81af100104ae40282990fc6377403b87f902560a5a0d3c1a7055e0c2402c832b069e0d141a6834b00e6038431283850c9e04cc0d68857107a216c0f181bf0eea070c3f88ddd00ee04ac14b8834837f17b41b086e70f2206a430d88190a8606bc42741ad8bd214b430381e30b2620ea0d3c2af06120164195834f068a0d341a5807301c218941c2864f02661e343c3878f0ef21b9c3b381a703ae06b40e185e907a206a440b81af038a06fa0e1c059070a18940708073069a0d3c42b8187107906fe14583d10a5a213442c85430ac906b640283d1100d069e3c38791055e0c2402c832b069e0d141a6834b00e6038431283850c9e04cc0d681a710121f8c1b08d591bba150c40041ad8fe2216c6ee83610bda186c2a1884e834f1e1c3c886e7055e0c2402c832b069e0d141a6834b00e6038431283850c9e04cc0d687f3034e0d846ac81af0a861faa0d6c30900da06ac16980df01ae047407d80ab15a904ae27a812a82671fdc41288291056207c413852d0bca078c303878d0ef20f443f38ddd00ee20740998296834f1fcc0d387e48353082c1ae831c834f082c2d541a5851613dc18081870eea1df436986c50ece06944b281af13de070410941a589ee0a2c2a381bf06c609ac2b282250c1103a602c834f06560d842f680c31562186c09080db01d222cc0d78543115d061e02c834f0612165c14c8f8d09ca2a840bec1e9023105de2f686e701862ac40bb88a080ef01dc08e41778242036a087c309023201641a5834d01be024c0d680590716043c5d5407380da05dc0394137813612fa091c36900c23c5a036c0e100d9046e01e818680db081c06f805906960d3404982c900da069408d8bb1174a12a45ce411b80b20d3408d820701be0d2c04980d700da0d1409b8f97174a2ea45cc83f9106e226c09189d28237081c06f805900da06b41a5834d01262eaa04ac039012501b608d809500da06b402c8309055e123c1c5838503a206242798ddd047d043e0878cfe823701b41f3409580da01ce2d685c100b20c24157830b0bba0e1408c811d0e9207bc063406d861201b418583cb023901b6184811d023601641a5834d069e01b41f2809480db01b40d68cff076a01cc0d381ad034a0ed40be41a780b20d2c1a68093035a06941848be902320b245df8bcd06a22f5a08dc06d023505f600f8d1e8237069402c834b0612047408c807700e60f4c1e580d7059209cc1c182a1035e03fc584811a812b083c04a81a9128d025622d8459127501b613c806d034a01641a5834d068a0d3c1958309023204741ca80df059201dc1a9836b06da0da4049817d04fa0a2446788c510ba1f9446688c91186232c2d086270a5e02520bec3cb02fa2ed452f8baf176209945d2417d82f602941bc8c1d205e30a2087c0a5183d01b61da81ad034a01641a5834d069e0c241c583850232047406f80d7059201dc036810f03da170c0fd81a702fa352466a8ceb06a2347a0d3c093034e) (ReplayFast.packedGroup 6 0x32cc10e821f04322e6406f8cc2820732e40818121195e330404e8cb3198a157408a4121820638ac65b8103198202746598c07014a2e6470b8cc31962047612f8e0a822b32c4089c4c5021f098429c4107898a09842fd4103980e047465c8115195e02746598113196e385c66183db198a156409083d3049a32d46038cb1010e098c08781030eb61d3c733871f11e211ec65f4103813a32cc0898115195e385c6618cb707b633142ac851d0a6a32e4087875b1c5e131c1308e670db2016c2698ad315ae038465e87d11eb2321409d8cbb076e3a5c38686cf1e220ffc01a8361065e0cc414a8691020e040c0f2410f822604546578cb71c2e331404e8cb304c2330c28e855907b607e401e87510d9237b429a8f110e4a12740874121822604546578e17198632dc662851d013a32cc2ac83db03f200f434587510d9237b429a849d196209847888725021f00140c081b5049a32d40708337197a1f44642810f1c8d044e0898b98823b2d3404e80a7196504566628cb7013a32cc6038cb9197e32c402586cb0e2a2a0465d4113813a32cc0528c06821f0ffc65d40f381e60462070c51f0452395a06fce17195d027665b80df1986038404e8b9881c3043c5a68c0701c232bc06f8cc300920f4c6428cc51962085c12380330306163c65a86cb057603640d084a9196d043e65c80e1195e037c661804d196e0eec6fe87050e220ec465f8411197503863e48b9901be330c65b809d813a043c65c40df998a301c65c804f01be2d347968b9901c232bc1228b250a7e330465b8e2b093a0f740188e7e81c3037c5a68f2d1732301c65c804f198a044c66080e1196d044e06f8b4d1e5a2e6465c84d3196e0324087c3b71975037e06f8caf021e32da06fc0df180d043e65c83bb180e32fc0518b990092092c04c8c850276043c65e83d91d1a1004223870b1c023c2a087c073049615042d78049190a02640c78cbf198a058c7508cb505aa331c06b82bb19621864110892a81f70ffc08280291d2e1a44385870f03261a7c04180cb001201a2070c3dd1be5037e3e480a31731035e71885408187029c5ad40af82c63cda04ac017026901d624580c280e301c4559807515c60124566407580da2abc173806d05b604742bc858d018a102c57d83ff020a24c43df80d715e901ce125853e80e301b4057406f8a3a1c9a036cb0d00e638942c5857900da12f4571807101be075c0378095047e2b2466c8075163a099c20680e080eb2cc403a83b7166503a61ee811280eb032455e406f81be01d40378e4481bf2c340398e250b1615e403684bd00e22b8c16d80df076a177c07f8ac919b22c740648267157a3bf4070cf2d1669037e57182e305ca09dc15180731c4a162c2bc806d097a0b6c04080df0bb608fc58240df95c60f9c2bc82db0b1a0b9c15882af056a0e2c24684070232268c024803b02d203aa039cae305ca0b8c2c083cb03fe01ca036cae305ca0b8c2c0806c80e32b8c17282e30b0201c4036c1f300da0f2c039ce6504ee01ca038c07115762b8c5628b0d05ca0b8c2c08b13163209dc06f83cb03fe3994039c3e70546195c03940df9d3e1b2c38a80d90446099c0178b2b165213147a985170ec501c65718ac5161a162c2bc82e505c60abc1218f2d07a6012425f8b13165a13441238ad1163209dc59182bb04ce256403883cb03fe145206dce81150101b6571883303e601b206bcafb08222c02061c3bf0ced02be56080a3155d02562bc8a5c811f0f1c00f4077806240e2038c42300e101ce2bc82db0bb901c62548b2a80db00f4703406b8736183202cceb100b20c240d1805900d601dc039834f00da015c057865880db0c240368d6901ae037c03b85b7004212641f383cb097901ae184805903460c240368d6901ae037c035807700e6016415780710706023c04a85191c3e1d2473482c6812b0f2c047c059061201b46b480d700ee037c03885b7097a0e0c2be818a80e30e540b282e9012901ae036830903560b4c038806b011e035c04a806c815715041cb407780b20d341a780e100ee024a04ac0ab0041024e239848e811f0ba40f5839480ef0384039805906960d14312838b0c9e043c08a80c30126116c03b808f0b8a025445d8945128224b449e83d106c2150c7bb8774812b116c1a2832b012a2b92047c077021e0454049845b0186193c02c838507161894070807306960d141958749037a3ac402d808f0a5a025406d80e911aa275c1e8830109ee1dfa074c0fb0b2629c40748ab114ca1ba40d7879507e6261207dc5e90c0e13ec3c683610ef229c41e8890081b705140a08ba11a0a026c6454095851609fc47e890111aa23142c981af03fa150c47c408f917625144a0892d07a20c0427b85e50b260d843ba877d0eee1e44362873f0c36079c2ac860680ef0c2408e806d05a6035c06f830900b20e141578ddd021e0454049845b01860e2c070834b069a025403b893d01f60a340478ab70e9101de02c834d069601b416980d701be0c2403b8385021e045404980c30c9e18940708073068a0cac06d80fb0e91036e04a845b0b8e036c09080e913a227344eb83ad084e2cba090ca7114b62bf452083ad084e2f6a074c3610a862ac43cd8d5881b7051455a409380b20e141c580e100da0d3c184809301b623fc0d582d301be035c07d8749040615f4035818c81b7)) (q (ReplayFast.packedGroup 6 0x1c4c25382fa82cb1cbc1628217016238541e9868f16d61b4c0b2429796ee2e145f38b9317d22f845ee894b05f909a617b829704d234c467d8f2b0f92342c0338d2b1a66324466883c30a3a155401a823b037509a61348d030f9233646aa8d3d184603b46a6426987720be46458d05182a09a467e42fd806a40947a942f987723cac3e4806705f234fc6128cdb19363d4c01b83ff17210bee38383a885f31cbc162821707a62d3c11d8b54852f2e9c17b83ed052e2fb45c48b9517c60f6c0278e970e0a1c446fb8bea852f0bdc1f68bb117022ea45c7826987b60a5a0b2c2f90a9a1554262851d0a960d8c25183db1bfa37cc386804f00a61d5c0b2826885f3128c1ed8444852f0a5c74b42e7975e2ea4173829885ef349460c8d1b1a3a348c14c826719c90bd60998d8085e7385c60842ed814a340a173c267173d043e67f810f19d50b8e25381d4859f0b3c15240b79eba02da159c23b0802053415942df87fa119216ec3f9087d0a760ac847080f307cc01e8079023209040f982df05ba0e2414e42db85d63dba16ac0a519fd0b4e09d8ae91cc10b462c78b9e83ab08347d581d4859f0e2476142cb971a2f142c78bce858f029c5c042058436081204ac159012a3b62161ce9b08c50b060ce8d00838f0ffc08281c68263148409842bf8052009c65041e1820a078215cccfd020a322a008c14508960214008413184ce39aa008c521044e0c64008813083bb06140ee409f813e154215bc44b0a42022c25982210d9e004438e42b59772180c2fc86ec82a734240a3c229028d03ae0a982c901d50ace30283d909522b84159870d07aa3f0a159c3d91e462b82158c3b71b950abe36b867d1ec10aa67948ec7087107de01e81f700f1017e02f8ae0825b04fc0b980b5016615fc09642a7898a1d7a0bbc26302ee013c26283cf0ef500b66f2802c82ef0ee40bb428784c60a62142c28508520a1a14dc39907f20f5a14cc3bd0ee508162908261040a1b9214bce811ea506e638d868d11e1039e0aa80e6819f1c2c6fd869f001b0034067415b82b606e205bcc171db63abc04e813b016d06e67da8ae91f823ce20bfc51d0371039e7268ae901ce05fa14acee916210a3606d817c85170f641fc8a81076e3a12076c3b701d90a1e21387d4850b290c3e5843b14f101860148001857608842268061063204fc3c286b300021aba141c17301663d0c0504281830614841338221162d049631981250502190431b8aa8850304943198a330c5e28ba10fc55d1fa1051e1ef814683f702340fd4107843e041a089c2190225074604481d084ff383413f427b87ba09ea077c2fd01dd01361df804c81ef086c07b41078ab2041a07dc3c501f5044e2ae811283a30e640e8404d804e0132037c08700dd02ee03380ba84ff1be418981b284fb34840ce8c1884f700c471941258c662a0c53f8631142d03ae05e8043024a03aa000c6bd0d3a0002103c3d90f3a1cdc10341e78786079a0a7c14f0bc21a0c72541e7894e0f740f341b1811600cc0c183190442018405a81b084e73fbc7408b1084df0b542dc860f08e509ae72980c684cb0fe40e2425f82d62b9a00cc2410031061e308818680333cfc0b082c9003109562908fc6849f0fec1fb874481a302d409f80d0848710ac527423f898a04ca11acd8d1c2e359a0d8c66b07aa3d12030c13f016a02240c183190cce1abc3c2401d803a015403081b084231b241084017802e3bea109c02b006e2da2099c04f042503c633180f1026508ce18b83191d760272109c2670a421dea107c0591c91046e0f9824509623b24150811b1bd10836110858e84173d041c842099d1e401c38284e115b5081e200845e840b112c008800d162d051e008814682ef00dc0bb40d382ae034a101c1570139075611084a0804b00940158ba481a7112c04e40cd9dce027202cc11100b1000e06980030199073e1368611202d00860e781d5004107f61cd84471cd907ee720809c83db0f8c7cd41b7836e370c6c6855d1b9106de0db8d8b0aaa363a0dbc5590ac637120b5c16b036e32aa0f5c2e11cb107a66c88c75014a2faa0dccae11c2606e2090c2350241079e0188ebc83cb0cfc67c41e3814a2cda0ebcbab0c0a2e8a070c3df01c1074e1248f66827b00c409e405f87be114a000c00100bd07461ec8e6e8393022c34b41c7806a1a420e2c3d91e3d070e1f0876883830f7c7ff41bf87b63bda0dece1f1cc903d61e280f483730f6c72f41b587363fc20d4c22715b906760b9809c832706a40ce819304ce35ca0cecc3704c2311207bc319030603dc1478285033a3dcc35c41af8a3a3f6c0dd410987ba11aa077c0ef021104de0b08136835b028c60c41ab87b23cca0d4cd870326317a038c07115d906967db81a5171e05345d541a7973e087c5d041a59f6e2e8a0d1cef30e4101a612383d2809b013408280688333029467d419384be098c6be418f814a30620c6c0b51bbd062e1e280c8830f093c29e41378592006409b417d876e3a5a0bbc1db076501962e5806482eb172c245844282df0b8416e817e82d305747ab41658a3e08942994137849e06e2087c219021d04d628f821f0cf504ce1af8e3b02ea1adc375412b816a0662091c1551f6a2ba40bf412182062ec410b8c25014e0f4c5b14115843a33c2081c21d014a304a06fc3c31d2d02766588103013a) (q (ReplayFast.packedGroup 6 0x6000802500ba00340598b5b1a560eec68e40b380ea2d641e28d1a80eb0edc1df8b5680bb092c1654025809200e40ff81551be1000679580490f920ed41e5800d04963b3404c8ea1004604ec0ac809d00022d646958c911a16346c0878d2e80030e6c0128b5b1926334c69d8d0d000233a2012c02500522d2464b8075193d00a6027839b016a0aa468881b119d900965a78ccf19ae321c0878ccc801b3cac02487c9001a2d646958d33192233446858d1b0052041409f823b05760f6c25483ff019d003679587c9001a34746698d3b1a7e343410983db1bfa147411d80b10e0a01746a18b6d0bee123414e809c801b3cac02487c9001a336c6a78d251a2a2a0438986c9041a33c2006c025001a323c0768c96801b3cac01980b301b637f407684a907fe1c343858b5f1a221af434f810504760aec00681a081b734845ab8b110e361a34478816d012a0672059c26719ca0f6c6fe80ed09521c343828b5f1a221d5c388823b0cc900965a78ccf19ae321c06d813e803300645d48ba7076e2e9200ccb81020e00645d88ba517522eb45d38a810e261b240ba8ba102d62cdc012871b01061c5c39e8707164a0f9c5ce80b302ca2e3a0bacbad15021c6c34687190ec21c4c383826311e205b40ce83e71f6a12345c78bb51d2e157c30c83cf0a9d05ae0ff8ad901020f9c5ce82bd042e0b4200ccba517522e9c0b58b37004a00620b5cba50a3a041c0b58ba10ab23f5c5ce81f917022e841318ba7020e2ea46f18fbd175a015c07c841112f623bc13a828f13fd05ae5d38ba903fe02041f380f9175a12342088bb50aae290a083cb81174a2ea41e58b37174e009400c8bb1020e04be0538ba0820f2c941e58b37004a2e9c5d28ba9173a2eb454087130e2e1c6c35686c90e0e1cf40418165171e041c09780b3890e12345da80b3090a3fd404e412f9e7a11b42388fa10c1638c4097416587fe01341d4819505a100665c08019058e2e8200cc3db0a3a0e640438165173a07d45d68a81052a1c4c2268707013a3b4c09f83f5171e0064136416581da2eb20aac08100ab015c02a8129037901d62268074827f0f6c6b8412f88223ca438986c9064634645e2820d179d044e1ed829e821f04141ff80f7816a04fc5448ea9087103be794802707fe4092058c4a904763b82039cc8f1832333c68481d519c9018e03980630162307c6a38d2d1a72157426283bd026633aa058c7d117022e9c5d78ba904c6013c1de87830e361a34478816d1f6a06745d6406380e6018c5d5804919fd027e1de804f0f061c5c39e87190ec213142ad8619013e1212031c073018a1f4407b8b81174e2ebc5d4804f098a0ef43c18bad0e261c6438b84110d5a19b4398872b0e7a041c0878487091a2ed42e5855b0c3205d424284ff0c8a018c05886930d4a03ba087cbad077a11b423883f50c160a5a083c13b02c205545d1809d033a11340978233173d03de03987d117622e041738ba680e701cc08380f7022634b470b82791a8e33542ae84c5021d044e039810701ee2e145f38b9317c22f7402782630aba13141de8f2f0ef61c4c1e7870702fa2f5a07bc165015e385c0898c1b1922334468580a700660aec5ac8eaf1db604ec04e80f719cd044e70b8113036e308c60e8bf11822157426283b9006a0ffc0b541b79c2e02bc053817719b232645b08d13006e0aec7578edb0276027407b8cee82ef385c2ae84c5077204cc0bb8cc88227348c70b8ccf022633920b2c165174d05ae25381db09fa0ea20b2cb81174a2ebc131804f07da15742628b1f02661dec38983cf0e0e2e3c1f68e971795041e039816503c2041c5bb81b71b6631846da8ca7014e147401a816b16e906de13c81b703d207946a341e984f206dc5ff8c7318e200d439783db09460a9a0f2c263098a1dcc17a41079b3636940f28c7318d60ef40838c3a83cb09e40db8263098a367c1de829905e907865c28be717d22f841438bdc82cb01cc0b281e103ca34c40f28d2b183634cc64883c3014e147401a8b5902d705ac33d41e583ca355464c8c231a7a14741ed8559014e098c1db8fd71d2e2d8466c87051d5e3b6c1e98f5d0276027410b8cef2026344a0f2c55d098a0ee40f48bf103ca30920f4c3b904c63d4c3b9871b0d1a23c40b68095135d07865d383ed04f207845f68b89172a2f8c1ed8e970e0a1c4479481e883c3157426281e116fe2e2c0f2c0350e5e0f6c251875e83c313142ae804f04c63d4c3bd87730e260f3c5cb8b7b17c9059668d80731a46349460c82871a3901ce0b281e104d234b41348b770a4a2eac0398c4b1946362c0f282351ea600d4162407388122ddc79683cd00e63d246a3833f098a28f2134c26905f20bdc67d42f9974e09a613482f71a060bdc70b83b91916305467e8ccb006a0ffc1628f5285ef3cb412583cd0597026423483e684d32e841f68baf175209a45c7429780ca2ed2134c03507fe0a5c389870707521274253853f048a09a214bcf530ac22e1a134c4c517822e0c54087130d921c1c1d4849d0a7e3a445db82170596156c09941e19a3605945d28d2319f2385c7968b57199e34740f08c8e82cb0bdc1348b7708120a5c0b28db31b1236bc6da8ca70f922c0c2518555006a0e5c51d81af079a05ae10b83d282cb09a46a382f704d20a5c5bb8165195a05ac6c68c73006a1f247a98d6d058b) (ReplayFast.packedGroup 6 0x4b61da828482530f64158411380560afa07fc49d01fd03d61ef8fec803b005400e40e99d02017206dc4091305032e1de823e81570ff4082800e80df0f7c037405f81c20534114874f0ea6382434e8740801f0f7c302814d08c61ccc39a86690d3a003c065402f815603b4096813300be03d401780e90516066202fc0ed00be134c08980b30192036a089c05f079607fc70f80ab00be0f2c1f3848f03fe020403e827900e203b4099802f025a0f8408981290076031c6f88387008a0a8c152825d06ea0dbc10b8139013a06740a28de082530c6c0de81290cae0b6c1514133829e04b60b18cd481eb029468040ed80322e745d68ba5006e0a2c5d340cf8732021c28e80ec80bf02ac0ba805f02b2058c01780cf1a9a348c1458d30819f00bc05280cf19f234041458cfa819f0f840178113088e12240968d1b07860fe40d580f50bee3d94067412d87c200bc145805d077a04cc389867f03a604b468441139a42044c697416382d60b520acccd5029f335c66780310516334207ac3e1029d017e0b180f502ca017c1f080b71a4a34840ac8d1a82eb00645ce8bad088e2ebc0438ba507320f641e184a707f2068c2908b9e81e3029c67c40a184ce14840c186db042a0284334844b089203c2099c113098a34a42ad813319c905ae68f8d2d07ba044a02fcd231aaa0fe402f41659a8e02dc68f416399b2333c1e1801f01e9017e1cc802f0a3a08f4254805e82b3111c77f4155809e05261ec8df2827f0f64146413188221c5c3958b0e825b0f845434113809e37cc07b40ed9ebe2b82068c55b026102d628e83df07fa04ac22586990d3a1a8c037878b0f121cd41cf839d06be0ad4231402d844600b474f40ab81560344089844f000203a405a80a51a0233ec0768a808227113c00080a30226018e01d8df103fe0f2c02b806301010346055844f000203440c480b501d20f741e18e8f014a1c14388805d19f503d617680b501d20294682823d016103a60528cf881a3113c00080e9089e000406880f5025a0f741e18e8f0e1a1c1436787111d3e0174673412d889e000406880f51a36017438986c91d3e339207accd9199e0f0c6688cd700ba1c4c383813d093a0ce40ce8cc904ce02b2068c44f000202ec0688cd9016e333a055c44f0002028c2278001015603d407740ab81ea02ac22780010146044e269844f0002043e5ab80b3019103d6227800101ea043c0528c8a821f113c00080f5014a041e67c8d0107ba0a3467d40f7876e032207ac0ab00eb07fc1e5807481df02945a940db81462d5a055c44f000202ac05a8189089e0004052844f000233e41ee83c31d1e1c3436780da81db1c4c36480db9d3e338205ac0a5199502ae05a80db01da184412480ab1f1103b62278001017603460688d23055a007a068c44f000202dc692823d03da1d3c70480d081b702d4227800101b603a669182ad0191036e067823901b6052464780e91921036e0f38d211a36158438986c901a3163c67240cf9a1203a468540b78786007a05accd9089e00046438ccf07860ffc3a187050e223d4c66840b18aaa00dc1e181ae815f3cac0248370815b06e402e409583e600f41e58df11f7a015c0314083876e3f7a03ac0810636018e0de831503e101761de8f52809b13141de89348033018c0008019183e34e40268d1f00ba307c67f82631c2e3524138855900ea029c5ae4075879634b41db898080bb013467f8cd5014e2d7475783d300ba085c0ab807480bb013467f8cd51a1e08b403a805d1dce325203acd2d009e33ac0c18d45033a030202ecd0f19aa347c69c80c507fe0aec2048d2d076e029c5ae83cb04162682026cd390f9201246968cd5192a013c68f8409067e0edc026824700d202645ae81170276055c08287ad013a02d404a8195033619e2026c049067e32543e48cd51a72343c0268d491e5a092c5ae8117020a1eb41108cea809b03b46a240339606003200ccbab00030004031400d8ab205fa000c0190002003460a8c1b183a00cc3e88bf1184210440268b3b022e0efc08287bb1f4203d460c404d9836307402683b7183101363e88bf11836308476d809d1d5e058c60b805d184a0e6c0268c1880bb385c60884af1825013628e85591fae0f6c05b8c10806730641e58b3b0fa22fc46108b110e261c6c3838083027e013461281d905e50036019805d01660032019c0330fa23abc76d813b02c6027405680af07ce121c2468467072602c403a83b71a1634bc0968d368163322c6488c97193e098c027828280eb0ffc05a8a3f13fa0a4c03a40af99fa34ac649818d1a7502b668d8cf9191e06346904095806a0ffc05a8e27075101d667d82a91a0100ce1da83cb00ba00363e88117001a01d405680330056385c05787d107fe029c0828cfb1a0233dc66580f708220aec04e8159012a09bc34040ad8fa201d470b80af16b22d245af8b5316aa2d3c01a83ff1e52098c15d87130e361a6c34680d111e202740b6809480eb01d401980a719f634140778d0080eb2d645a48b5f02262d8a02ecb5b014e33f2019c0a71915003667c80a716ad000600c82790f9201247958001183630745f88c211822305c019800d07ce009402e848d184a30a460c80750161003620883b507962cec60c810516220ffc38987170e3602b4383872b01061a4c1d4843f088201343bc848b1f1d)))) (q (q (ReplayFast.packedGroup 6 0x10c04d80591d5e05441e9821700b604ec673804f03be33b202dce1719ca342468d80bf199e060c13e80e280b30084021809b0022011c5a88b5516ae3b9c1ec82050139010e010801104c6010c75783d3027605440ae8217013a112c02c839907b20fe402d8d1519c6342c28e86d7162e0edc7ee405b8896081406e8cf080b333940a98d24808700840238b6316a203340a38a1916a90086008844f008e0014017827100b2029459b8b9f174a0f641fc8021013a08145d182c914ee010a010c047166e00bc131802100872ebc2ae80cb174d008605e8ba5008612c40fc83cb0a2a00845d384d1076e03544bc4059800a09c401780430022098c2278047014a2ec459b8b9f034e14742ac83df174a0e641fc80590592016c04e844b1de22c5c24e84a303023b745d7405b800a113c008826304e2011c0528ba507f2016459b80eb005d01665d881a704b2075c02c89208023011c0028b5300223abc0a8815d013a33dc02d8d051c2e332c67082b707b233e202dc011008e00145a98eaf02a20274225815d19ee04ec0b28cf88023011c0028b53089e021c0178ba107c23384290805b013a07ec225801119ee0b2402e8d0514ee33e4681839907f20f0c334817480bb08ac67c839900621b5c790405b800a33845d0802f008e2d4c22780eb19f233dc1138a7519f501663e68deb124d015e0af8eae808f001402c80a7008e322c051801907b233ec1468d00808f029c02d8059000a011c046809b003233dc7f7870d0d9e385c02b8cca80b7016402d8005014e017408b8c8b05720ffc0518019089e10241388ce104ce1eba02ec059073200140438d050a3a0f6c02e808d00323fbc38286690896033202ec00501462e8202cc00501e1015e1068ce0808f028c002812e804f09e403681f3048a016415082a500e60b6c1c1805700f1008e18d8080803b018c03a400f89a6127437a8066800b003c0518095001e0234017827900e2008c0028245003a032402c80b2800b008c007810f00460254007808d005e09e40388005073200c406480f7008e339c6968d2f00b2070c2f8400583e609e4038808d1a4a2bc469180271a36339428e83e30796347c1cd826704563484063801d088e148c1208b170cfa05140028f60809b0a84152836903b9008e007808d005e02540118245003a00c4269804304f201c437f805916b20f3402e804d0e26049c3838f6302522d7202cc04303e602c200ec27900e22bc45ab81f305420a9416d8369003a09dc0fb805915fd025600780a3001e0234017809f012a0264064409f8142003c046802f048a09e4038809f16b22bdc01e81f305420a940c282db06d202aa04fc09f0142003c046802f048a0ef402e87130e0e02d45ab8fb916b902d6269827900e200f40f986ff00ce0a84152813d030a0b6c1b48af101570464724409f801e023401780a1048a027c68d8c9119ce0f7406f8ea10e1a34dc697876101a1027e050800f00ba1c4c383809f16ae2d241ee817c813f134c007808d005e091401e81f30dfe019c75083bd00ba1c4c383813d1a42027c69440a1801e028c007808d005e008c04a801f013303dc05980551a6102565ab80551a45011e05980951a61009e5ab80951a45008e00780b71a4a155468d801381963392007c00f0046011c02d80870032113c013824b0f92012404c81170812044c09d801307320fe41ec8fef0e1a1c1438586cf0d1238046ce80ab016a028464440b5820a03ec3d640ab8046003c00c802704961f2404c8087008e004c09d8fef0e1638046ce8cd680271f240248113089e102402d8117049602646678c8f020a0ff43d6879f19ca08840c18d0902ae0274009812a804f008c00c800f174a3fbc0768705164a2ebc3888687174d003e01180e10092003c02d8d25003205346a7400f8a3a008c02d80e10092045c0438019089e0f7c2048027015604141fe80b501a6091c04c87ad0276055c07d809d15d62bbc00740d387fa342406784471a2102d63e48ccd199e091c1e281d104060262055c0490f92323c6468c8707f2091c06780d30131009e02487c90226009c05584471a420acc66b40278c0a0f7c6478c8707f2058a007c105004e0ff428e808708960504095800f0d4202d43678bbc81c32ec4011801907be14740438ba507323fbc3828f9f175902c615282a106d2061413b82f1041e2bfa039c369030a056202ac1f3007a0152011c07300461f2400c83d9010e2e9c1db804f173e14840fe8bac80cf127407f830b0365008e0398023005e0064012804916922d6409f8b5e804701cc017801907f20f6403380b104963b345b9809900460e9409d870b1c020fe41ec8e4b16bd02c65b18b4f16c202c41128b5080cf01240348f2d07a6085c03380e119b2326467781d51a2503861ec83f907860e8c38687050eae1c447cd805d1a6501ce2f98073009200ba039c5f300e501561e58df100aa3ef205dc14f0e720382039cb57005e3cb40348025017601ca012c3cb004905d6382874280af015c13b415983e6091401e815909690536244844707f205d41e2802b04e60714654813b029a02641238d1482eb2d2c09f8b7882d70f2c7de416587b2021c28e86050535058e2548ae104763fea0acc1cd04ed03761ef89230c0a0372067c3db019d053e1ef82de828b0b4c0d24133878a071a008c3e10021) (q (ReplayFast.packedGroup 6 0x3062019c00318ad00b6001855f091a30a2014c0031829004e0018c1e801f0f0c03b40038006003c00c8066800b3d0416683050549000e0148005000634fc0098cd30f92094467e83d30185004e0028d3b000a00a46a08d1d07b20e642238013005a34341408ce8805b0f0467e81c919d1004e22380050052000c69f8d1d006e0f64227809d00263434129809b19260cfc0a089390d56018a009c09d000a34746a083d9056e33a2001c029089e00140338d1d000600f467e8c93067e1f2466982b3019e343422580328007001468e8067002634f40148559005a334c061804107be113c75783cb03f205ac7ad813b1bde04046748d0d1fd2051c787809d0ea63b9c34e87090006324a016c0051a3a019c014844f010e06fc006844b019a0cfa009c005010e0114016804f00ce34741dc8013163d01160338005005a34fc0278029000a34740a48e1719a500f60248cfc805b00146954029801e00a2010c4a90f39004e2288712801f01740028d41008e004c00780588027008401e81ff09a603241da8e1f00fa020400e802d04ce0f74018839904f201b4002803b018e04446f88045009a085c69c801319a6060c74f858701821b3c225816d0d0a02748158e4c8027007469c81ff04f201b4046811b002634fc69d8145088e0aba01ec0051a5600b401080051a7a013c290826707ba00c458a83b9098a2c7c155877b0e261c6438d855b0e0e2d9c3b0868d074e1d0c2a988f10b42127c1f585bd0bd500b60028ce8800710043ce8ef90005003e051800516b6008400280671a5600b469e8d1d009e00141ee8b15163e0ee46f9871319a61c1c122803d03e6003c09e402d818a001402a801d19a634e40168ce880cf00146a040659e92072c27940638e0a1ccc16183aa80c304141df81311621017e044844b01e9017600280a316b5016e1cc83d91ba501660028c92808f001468e4029800a2ea2010c0a5000a33f2008c0b7031500160028d27002200a40028d4b008e2ecc70b8cdd006e0082023c031005200146a580219a6a0a2c6a84011800a349c01480051a96356c0088bb300422d9402d8fef0e161a7c3e4804919ba3274159812b0066345a010c00500222ecc0148d4b1d5e04ec69a804f03be3542008c0050022011c07b8d34802301640028d5b1a4e00a40028d4b07860f7c0088d07004233ca008c7c919e633740088d3480b300145d98d27000a02dc023403387820272014c0051a4e00cc3e880051aa20e640198c9d00522d9402c805b814e341a02cc7c9015e3cac66e809d1a2e01846794029800a354464e80591ab600cc76d80391d5e0274479813b1c2e34d466e83b70051016600283db051a34d2019c005176600cc0518b64806700145d98d510066011e0528d06806700145d9801d1aae00cc6934043877a0192019c00507ba02dc69a8a810e261c1c593802719b900be305900880430f0c08e401384820b3a008c51f094600dc1128183041206ea002c0110032029400280131916004408380188027004400c80a5000a004467f8ce104ce33ec0098d03015a05b47da82c0802700140088019011a00bc0098cf919fe33841338cfb0a4212c40c38d0119ee2a04113823304221c4a009c0110032029400280110032011c046802f01de341467c8cff19f60edc00982ed01d23b12009cd05011a0f2c1388ce104ce08ac48f825902b605e4680809d02e621aa008c00500220084019804300723ecc70b805900b6017402f80630aba05dc009406399b2348c677803700961b1c094405f9a36339c6858cd105c634c202ecc911932323c0aa8c8680b733ec6658d0302aa33e202cc011089e102401080431d5e00cc01c8fb302ce001413884d307960164131805b07fa260c1488293118a25a410081eb1cba376c1c7836700f604e202dc05f192101660088005191633ec680813f19f1010e01080331c2e011c0028b53169e2d5c1cc83d916a207242238b5e80670044227800504e2016c0218263081200cc6788c9b1a66349412f83d902fa0edc38689790ec20f2c10f8d5480670044227802100b600cc204804304c63abc7ad813b000a09c4043851d07be01741cd829900be0ff43ac8059076a0f2c69181c11a2501661fe897900b20edc684405f889e102464c8c8f07960fe41db897880bb15642278d1b1922339c5818d0b006a0172021c02100b63abc09d8011000a021c6458d0519f60ff428e83df0736010a019c05b00420f4c7578011000a095c0ab809d006633c464d8d331a4a14841db81d080670014008805b00423abc1e9825702ae027402f82630896085c09d844f010e14742ac83df00660e6c0da853100de3c2439087930d161d6c24986b50bf217f430185bf11e21dbc743817302e23dd43ca824f0e8a02e420783ee8067346c0198cd080bf322c6828ce119f601ac665405d80be02ec21b81c080b700141388011089e011c5a98b631692098c2ac83fd01b501661ef89230ea61c240be8d2080430044227800504e2008402c8263014a2e3c5cf840912962e941ec8ba702fa0edc38689790ec20f2c10f8bae80b300141388011089e021c6458ba119c2052c1fe83e10a42099c20487a100871d646804021808e00140f18b528023004413180210086026c02c8eaf07a6054470b8217013a112c02d839907b2017410281c91999017600882630042) (ReplayFast.packedGroup 6 0x52c018801a804f052c018802701d601540504027829600c4013801b80420f0c00d402781320f0c05b8f6d00d2009c02e40698446026a031c063076e01a404380a31f7e121c0ff83cb0296111c2f38207042e1274152810b0a3501a603481030bcd01a61db80a280c70f2c269814b006200847b680c901420a2411788ed03f20172021c0010025010609d814b1d5e049a01cc3d90732111c03c86d70175003e00481188003003c000803700fa00e41db80cc807301f4017c005024e032402c80410199000601b800f089e000400f80cd002202dc1db80d1003a0202000c0010171003e01b8029005e010c01c811701fe02e4031806b001e0332031c02b0172027c1ee8fbf091a033406780630eb61c1c0be807c80c7156430c8255014900e60178039024d017e00480b8808700a40218127022e048411880af1eba019a021c029007f08dc08a402f805e0344002804b024d00be227802f0796027c03e80b9005a3efc24680cd08220edc01f402f80fa00140938029020601ac07f83b9013e001409383dd019a0ffc06f827b0e1604ec395802f0086033a027c08f024d013607b8070800f0134027807d006e027c00380cc80470f2c0f7802280b704d405240558786008200dc0990196015400d806d000e0202011c2e905ca0bc4177826b0045002e0028127001602f2020c3b9000a049c1ee84d30172027c06785610c321c4c02087071d1e019a02cc60b091a3a84029c21702110106122827f01ae064201fc045148500f601f803d01a2049c020802880a306b4068404b815200a2020c0cd031600da01fc03d0056049a01ec005007302e4004811680671f44093402b81520342010c447004100960238fa100810086244826480170f74018807b00b201bc010813d0e862c9c74b849d07ea018c083813700ee346411381cf0236050c0d4809100163f3433e402180f6016403787050e2215840444007800e3ee200cc00500120252006c0c70092029a002c0b9007a006402487c9049600840028f2d04f20094015800d015601d407180e108020aec1108409125100ae01b802500420064755813b0f9202bc033801305760f6409980cc804b006402480fe8043006402480ff00323cb4068801907823cac01b8025014a0274009852103a1006602880210032019a010c0210051006601f8029007209c400c8033014a0764015804b04321b2c06c819f093a249416b855f019d00e601c8051003200fc01480af04e20294130821b01fe019c0ec82bb11723d0448e40518032385201fc01907a60342019c01907a600cc0554039803200e2019c019006600e601f8096806709c470b802900320f4c063819301d2036c056821903b2041445c83110f550066014803d0026094403380a50116148402586d10031008613080a48033027c02d8036801b044c3e480d4801300dc00480ff009200a4019800901fe01240148037073200641ef8169015e0294491808b0e9e3fdc04f4009806e002406880210032003403387c9118e00a405781c1004b0f14066400d806e00642008021001a0acc01483c1015d008600c8025013a0f7c28e8029006e01243e4839901fe019c01087051d72027a012c025006e00ce0338b1b014900967ad80af00320024491874f0ea61c24012875d01e203bc7f7811c804b01d40398fef01d10066046801880130f4c10b851d007a004c1ef8033001200dc01c80510f3a38f438685590aaa1d5c29b860519ee0094059405187be039407a80c1076e18140018ffb074500e61e98217049a01a401c80e5018203ec04180d28073147471e8559005100260048033807a004c757813b02ba0544024803900660fe4057809d0052112c06e4033806602c407880a70736017a01cc0ad016a0474087839900bd002601b849d0072128c2548067001201aa01ec08d007900261e581f902d6378c6f780f3061230c2003c411076e0fe4244844707b21c1438587110e521cac7008df7075e120423f843d05ba1174003800900a2014c1b285e50b260c0c7d1872305b212542b740038006047a093c003170104760018c0c8237000c60741198006319a08bc0031849044e0018b40821f000c624410780063012080c003180103fe0018bf081f7000c5fa40f580062fda078c003181103be0018b3881db000c60540eb8006313a074c003186d03960018bfa81c7000c5a340e180062d0a06dc003185503560018b3c81a7000c5f940d180062cea067c003185103360018c1c8197000c63840c780062fe2061c003180503060018bfc817f000c63c40bd8006320a05dc003188102e60018c26816b000c62940b380063152058c00318a102be0018c16815b000c62c40ab80062d12053c003188902960018c128147000c63140a18006313204fc0031841026e0018c3c8133000c63a4095800631da044c00318f5021e0018c468103000c632407d8006306a03dc00318d101e60018c8080ef000c621407580062cfa039c003187101c60018c6c80df000c63f406d8006316a035c0031845019e0018c1080c7000c61a405d800630b202cc00318dd01560018aca809f000c561404d80062afa00dc003158d005600d801501c9011e09682431485011620c80f908263e8417085770bba01063e18041149e10d43de4041886210cc3ea403d889e0062016c029002600b41f340378006))) (q (ReplayFast.packedGroup 4 0x494308802f0725003e0018005024e014c2a0400d8006001402c8126801300dc0018005024e00241da83cd00b20c2c00087c1032d002600183e7091a0432001c0cd00020064019800d00060064004800f002203ac026808080230074014400f801a0344008804a801b000c00c80090002031400680a7024e01b400e8050800700640008033031e006c00480190172045c00f8027004209e4007802d0056000c01f808d000205ec01180351d32187c00a81f904022b7c6fa809302c20e4c018825b0c56354a00ac03b0b523ebc03f80170692005201ac1bd03f200c4051808300b900c60428067037e020c22680ec805700047da80e7024605bc07e8adf0222011a013c3e700430f2c035401f891a3efc0bd80028037006401580028033003c0094009801e004c01b800907860064093801f022e00a41e18019024e00c402d401980ae0002004c037000203440048029015200ca007c117000e017c0934009800201240274003806600060008127000a000c08080090185000e0008127000a00dc02183d9019a00d400180191e4a008439983b7001e00e200cc04101a2018403e4003803202fa000c0370086033400080d101fe3fbc3858e0107b2052c792809e800303fc01b8043019a0004204800300c6009c00d809907863db410e809a8037) (q (ReplayFast.packedGroup 2 0xb4066809f006e001c00483cb000200ec001807d076e104452185c7083203e4022893105c20bac0128e910a163cc2004c00709a600f2003c009000b000c0028127000e004a004c06b001a0f9c2468003001200dc03e83b90172002c262855b00ca292a006c3e5001200dc03e8003076a0034005800f1c62) (ReplayFast.packedGroup 0 0x5c8005000e00241e5844f003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21185 : (runProg 6 (evenMask 217) (s21185,get4 s21185 0) p21185).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4087 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [32] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h80 h85 h98 h103 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u99 := (R u104 (R u103 (R u101 Z1985 101) 103) 104)
  have u111 := (R u104 (R u103 (R u101 Z1986 101) 103) 104)
  have u119 := (R u104 (R u103 (R u101 Z1987 101) 103) 104)
  have u71 := (R u104 (R u103 (R u101 Z1988 101) 103) 104)
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s21185 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5097,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1035,Z5715,Z1035,Z1035⟩,⟨Z2135,(R Z7050 u71 71),Z2135,Z2135⟩,Z3174⟩,⟨⟨(R Z192 u72 72),Z5247,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u8 Z1207 8),(R Z5848 u120 120),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R Z2404 u39 39),(R (R Z7170 u71 71) u119 119),(R Z2404 u39 39),(R Z2404 u39 39)⟩,Z3375⟩,⟨⟨Z565,Z5389,Z565,Z565⟩,⟨(R u27 Z1403 27),(R (R (R Z6330 u16 16) u80 80) u111 111),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2675,(R (R (R Z7429 u16 16) u80 80) u111 111),Z2675,Z2675⟩,Z3619⟩,⟨⟨Z830,(R Z5547 u120 120),Z830,Z830⟩,⟨(R Z1631 u16 16),(R (R (R Z6886 u16 16) u71 71) u80 80),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u121 Z2938 121),(R Z7620 u85 85),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3864⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5132,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1100,(R Z5739 u120 120),Z1100,Z1100⟩,⟨Z2227,(R (R (R (R Z7077 u16 16) u71 71) u80 80) u111 111),Z2227,Z2227⟩,(R (R Z3262 u111 111) u119 119)⟩,⟨⟨(R Z326 u39 39),Z5283,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z5864 u120 120),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2547,(R Z7205 u98 98),Z2547,Z2547⟩,Z3418⟩,⟨⟨Z618,Z5422,Z618,Z618⟩,⟨Z1473,(R Z6468 u108 108),Z1473,Z1473⟩,⟨(R u37 Z2716 37),(R (R (R (R Z7448 u16 16) u80 80) u98 98) u111 111),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3665⟩,⟨⟨Z908,Z5608,Z908,Z908⟩,⟨Z1726,(R (R Z6934 u16 16) u80 80),Z1726,Z1726⟩,⟨(R u57 Z2954 57),(R (R Z7750 u98 98) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z4387⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5178,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1132,Z5760,Z1132,Z1132⟩,⟨Z2247,(R (R (R Z7105 u71 71) u85 85) u119 119),Z2247,Z2247⟩,Z3283⟩,⟨⟨(R u65 Z443 65),(R Z5323 u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1330,(R (R (R Z6110 u16 16) u71 71) u80 80),Z1330,Z1330⟩,⟨(R Z2593 u98 98),(R (R Z7303 u16 16) u80 80),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3508⟩,⟨⟨Z678,Z5478,Z678,Z678⟩,⟨Z1525,(R Z6736 u71 71),Z1525,Z1525⟩,⟨(R (R (R Z2803 u102 102) u117 117) u120 120),(R (R (R (R Z7472 u16 16) u80 80) u108 108) u119 119),(R (R (R Z2803 u102 102) u117 117) u120 120),(R (R (R Z2803 u102 102) u117 117) u120 120)⟩,Z3757⟩,⟨⟨(R u27 Z945 27),(R Z5648 u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1828,(R Z6954 u111 111),Z1828,Z1828⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7829 u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,Z5022⟩⟩,⟨⟨⟨(R u8 Z153 8),Z5205,(R u8 Z153 8),(R u8 Z153 8)⟩,⟨Z1152,Z5805,Z1152,Z1152⟩,⟨Z2352,(R (R Z7139 u71 71) u99 99),Z2352,Z2352⟩,(R Z3316 u120 120)⟩,⟨⟨Z501,Z5362,Z501,Z501⟩,⟨(R u91 Z1381 91),(R (R Z6301 u16 16) u80 80),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2654,(R (R (R Z7411 u16 16) u80 80) u85 85),Z2654,Z2654⟩,Z3568⟩,⟨⟨Z716,Z5525,Z716,Z716⟩,⟨(R u27 Z1566 27),(R (R Z6789 u16 16) u80 80),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2870,(R Z7489 u85 85),Z2870,Z2870⟩,Z3824⟩,⟨⟨Z1005,(R Z5689 u120 120),Z1005,Z1005⟩,⟨(R u37 Z1914 37),(R Z7016 u108 108),(R u37 Z1914 37),(R u37 Z1914 37)⟩,(R Z3103 u108 108),(R Z5069 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5101,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1040,Z5723,Z1040,Z1040⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z7058 u71 71) u98 98),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,Z3181⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z5256,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u8 Z1213 8),Z5852,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2436,(R (R (R Z7189 u16 16) u80 80) u85 85),Z2436,Z2436⟩,Z3382⟩,⟨⟨(R Z586 u16 16),Z5406,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u91 Z1423 91),(R (R Z6336 u16 16) u80 80),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2687,(R (R (R Z7434 u16 16) u80 80) u98 98),Z2687,Z2687⟩,Z3635⟩,⟨⟨(R u65 Z866 65),Z5574,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1643,(R Z6897 u71 71),Z1643,Z1643⟩,⟨(R u121 Z2942 121),(R Z7654 u99 99),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5136,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1104,(R Z5743 u120 120),Z1104,Z1104⟩,⟨Z2232,(R (R (R Z7081 u16 16) u71 71) u80 80),Z2232,Z2232⟩,Z3266⟩,⟨⟨(R u8 Z365 8),(R Z5299 u120 120),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5870 u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2560,(R Z7262 u99 99),Z2560,Z2560⟩,Z3437⟩,⟨⟨Z628,Z5434,Z628,Z628⟩,⟨(R Z1498 u85 85),(R (R Z6534 u98 98) u99 99),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2765,(R (R (R Z7452 u16 16) u80 80) u98 98),Z2765,Z2765⟩,Z3697⟩,⟨⟨Z920,Z5625,Z920,Z920⟩,⟨Z1736,(R (R (R Z6939 u16 16) u80 80) u108 108),Z1736,Z1736⟩,⟨(R u121 Z2974 121),(R Z7758 u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z4934⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5182,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1136,Z5776,Z1136,Z1136⟩,⟨(R u37 Z2284 37),(R (R Z7111 u71 71) u108 108),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3293⟩,⟨⟨Z480,Z5334,Z480,Z480⟩,⟨Z1350,(R Z6154 u71 71),Z1350,Z1350⟩,⟨Z2616,(R (R (R Z7398 u16 16) u80 80) u85 85),Z2616,Z2616⟩,Z3519⟩,⟨⟨Z688,Z5494,Z688,Z688⟩,⟨Z1530,(R (R Z6749 u16 16) u80 80),Z1530,Z1530⟩,⟨Z2824,(R (R Z7476 u16 16) u80 80),Z2824,Z2824⟩,Z3786⟩,⟨⟨(R u91 Z970 91),Z5660,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1838,(R Z6960 u85 85),Z1838,Z1838⟩,⟨Z3052,(R Z7840 u119 119),Z3052,Z3052⟩,Z5029⟩⟩,⟨⟨⟨Z165,Z5224,Z165,Z165⟩,⟨Z1169,(R Z5811 u120 120),Z1169,Z1169⟩,⟨Z2371,(R (R Z7144 u71 71) u99 99),Z2371,Z2371⟩,Z3323⟩,⟨⟨Z509,(R Z5369 u120 120),Z509,Z509⟩,⟨(R u91 Z1387 91),(R (R Z6308 u16 16) u80 80),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2658,(R (R (R (R Z7416 u16 16) u80 80) u85 85) u108 108),Z2658,Z2658⟩,Z3591⟩,⟨⟨(R Z721 u80 80),Z5533,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u91 Z1584 91),(R Z6799 u108 108),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2885 u40 40),Z7509,(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3830⟩,⟨⟨Z1018,Z5696,Z1018,Z1018⟩,⟨(R u57 Z2067 57),Z7024,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z3112 57),Z5082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5107,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1066,Z5730,Z1066,Z1066⟩,⟨Z2175,(R (R (R Z7068 u16 16) u71 71) u80 80),Z2175,Z2175⟩,Z3204⟩,⟨⟨Z272,Z5265,Z272,Z272⟩,⟨(R u8 Z1220 8),Z5856,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2488,(R (R (R Z7193 u16 16) u80 80) u99 99),Z2488,Z2488⟩,Z3393⟩,⟨⟨Z593,Z5410,Z593,Z593⟩,⟨(R u91 Z1428 91),Z6357,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2694 u120 120),(R (R (R Z7439 u16 16) u80 80) u111 111),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3642⟩,⟨⟨Z885,Z5584,Z885,Z885⟩,⟨(R Z1655 u80 80),(R Z6907 u98 98),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2946,(R Z7678 u111 111),Z2946,Z2946⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5153 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1108,(R Z5748 u120 120),Z1108,Z1108⟩,⟨Z2237,(R Z7092 u71 71),Z2237,Z2237⟩,Z3271⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R Z5307 u120 120),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5973,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2580,(R (R (R Z7294 u16 16) u80 80) u85 85),Z2580,Z2580⟩,Z3446⟩,⟨⟨Z643,(R Z5460 u120 120),Z643,Z643⟩,⟨Z1507,(R Z6586 u99 99),Z1507,Z1507⟩,⟨Z2774,(R (R (R Z7457 u16 16) u80 80) u99 99),Z2774,Z2774⟩,Z3729⟩,⟨⟨Z930,Z5635,Z930,Z930⟩,⟨(R Z1787 u39 39),(R (R Z6943 u16 16) u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u121 Z2978 121),(R (R Z7778 u99 99) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z4983⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5187 u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1140,(R Z5784 u120 120),Z1140,Z1140⟩,⟨Z2335,(R (R Z7118 u71 71) u98 98),Z2335,Z2335⟩,Z3302⟩,⟨⟨Z484,Z5341,Z484,Z484⟩,⟨Z1356,(R Z6194 u98 98),Z1356,Z1356⟩,⟨(R (R Z2646 u99 99) u119 119),(R (R (R Z7402 u16 16) u80 80) u99 99),(R (R Z2646 u99 99) u119 119),(R (R Z2646 u99 99) u119 119)⟩,Z3525⟩,⟨⟨Z702,Z5501,Z702,Z702⟩,⟨Z1551,(R (R (R Z6780 u16 16) u80 80) u85 85),Z1551,Z1551⟩,⟨(R Z2831 u39 39),(R (R (R (R Z7481 u16 16) u80 80) u111 111) u119 119),(R Z2831 u39 39),(R Z2831 u39 39)⟩,Z3811⟩,⟨⟨(R u91 Z979 91),Z5672,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1882 37),Z6979,(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z3075,Z5039⟩⟩,⟨⟨⟨Z181,Z5239,Z181,Z181⟩,⟨(R (R (R Z1197 u71 71) u85 85) u119 119),Z5815,(R (R (R Z1197 u71 71) u85 85) u119 119),(R (R (R Z1197 u71 71) u85 85) u119 119)⟩,⟨(R (R Z2379 u102 102) u109 109),(R Z7159 u71 71),(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,Z3337⟩,⟨⟨(R u27 Z524 27),Z5376,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1391 91),(R (R (R Z6312 u16 16) u80 80) u98 98),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2662,(R (R (R Z7420 u16 16) u80 80) u85 85),Z2662,Z2662⟩,Z3601⟩,⟨⟨Z738,(R Z5538 u120 120),Z738,Z738⟩,⟨(R u91 Z1591 91),(R Z6844 u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2930 121),(R Z7567 u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3841⟩,⟨⟨Z1026,(R Z5702 u120 120),Z1026,Z1026⟩,⟨(R u121 Z2093 121),(R (R (R Z7038 u16 16) u71 71) u80 80),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3138 121),Z5086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5113,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1096,Z5735,Z1096,Z1096⟩,⟨(R (R (R Z2221 u99 99) u108 108) u111 111),(R (R (R (R Z7072 u16 16) u71 71) u80 80) u98 98),(R (R (R Z2221 u99 99) u108 108) u111 111),(R (R (R Z2221 u99 99) u108 108) u111 111)⟩,Z3219⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z5275,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1229,Z5860,Z1229,Z1229⟩,⟨(R u121 Z2523 121),(R (R Z7198 u16 16) u80 80),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3412⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5415,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1455,(R (R Z6410 u85 85) u98 98),Z1455,Z1455⟩,⟨(R Z2698 u120 120),(R (R Z7443 u16 16) u80 80),(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3649⟩,⟨⟨Z898,Z5596,Z898,Z898⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6917 u16 16) u80 80),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u57 Z2950 57),Z7727,(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5161 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1112,Z5752,Z1112,Z1112⟩,⟨Z2242,(R (R (R Z7100 u71 71) u85 85) u108 108),Z2242,Z2242⟩,Z3275⟩,⟨⟨(R u1 Z424 1),Z5313,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1321,Z6060,Z1321,Z1321⟩,⟨Z2589,(R (R (R Z7298 u16 16) u80 80) u99 99),Z2589,Z2589⟩,Z3488⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5470,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1519,(R Z6732 u71 71),Z1519,Z1519⟩,⟨Z2797,(R (R (R Z7468 u16 16) u80 80) u108 108),Z2797,Z2797⟩,Z3747⟩,⟨⟨Z934,Z5641,Z934,Z934⟩,⟨Z1821,Z6947,Z1821,Z1821⟩,⟨(R u121 Z2982 121),(R Z7793 u99 99),(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z5012⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),Z5191,(R (R Z139 u71 71) u99 99),(R (R Z139 u71 71) u99 99)⟩,⟨(R Z1145 u85 85),Z5793,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2345,(R (R (R Z7130 u71 71) u98 98) u108 108),Z2345,Z2345⟩,(R Z3311 u120 120)⟩,⟨⟨Z496,Z5358,Z496,Z496⟩,⟨(R u27 Z1377 27),(R (R Z6293 u16 16) u80 80),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2650,(R (R Z7407 u16 16) u80 80),Z2650,Z2650⟩,Z3546⟩,⟨⟨Z706,Z5515,Z706,Z706⟩,⟨(R u27 Z1559 27),(R (R (R Z6784 u16 16) u80 80) u99 99),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2863,(R (R Z7485 u16 16) u80 80),Z2863,Z2863⟩,Z3817⟩,⟨⟨Z1001,Z5678,Z1001,Z1001⟩,⟨(R u37 Z1910 37),(R Z7000 u98 98),(R u37 Z1910 37),(R u37 Z1910 37)⟩,(R Z3099 u108 108),Z5054⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z5243 u120 120),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1201,(R Z5832 u120 120),Z1201,Z1201⟩,⟨Z2392,(R (R (R Z7165 u71 71) u111 111) u119 119),Z2392,Z2392⟩,Z3352⟩,⟨⟨(R u91 Z548 91),Z5385,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1398 27),(R (R (R Z6321 u16 16) u80 80) u108 108),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2666,(R (R (R Z7424 u16 16) u80 80) u98 98),Z2666,Z2666⟩,Z3615⟩,⟨⟨(R (R (R Z772 u71 71) u80 80) u111 111),Z5542,(R (R (R Z772 u71 71) u80 80) u111 111),(R (R (R Z772 u71 71) u80 80) u111 111)⟩,⟨(R u91 Z1598 91),(R Z6853 u99 99),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2934 121),(R Z7584 u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3860⟩,⟨⟨Z1031,Z5706,Z1031,Z1031⟩,⟨Z2128,(R (R Z7043 u71 71) u98 98),Z2128,Z2128⟩,Z3166,Z5092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5098 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1036,Z5719,Z1036,Z1036⟩,⟨Z2140,(R (R Z7051 u71 71) u119 119),Z2140,Z2140⟩,Z3175⟩,⟨⟨(R Z193 u72 72),Z5252,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1208,(R Z5849 u120 120),Z1208,Z1208⟩,⟨(R Z2406 u39 39),(R (R Z7172 u71 71) u119 119),(R Z2406 u39 39),(R Z2406 u39 39)⟩,Z3376⟩,⟨⟨Z569,Z5403,Z569,Z569⟩,⟨(R u27 Z1404 27),(R (R Z6333 u16 16) u80 80),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2676,(R (R Z7430 u16 16) u80 80),Z2676,Z2676⟩,Z3620⟩,⟨⟨(R u1 Z836 1),(R Z5555 u120 120),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1634,(R Z6887 u71 71),Z1634,Z1634⟩,⟨(R u121 Z2939 121),(R Z7627 u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3866⟩⟩,⟨⟨⟨Z35,Z5133,Z35,Z35⟩,⟨Z1101,Z5740,Z1101,Z1101⟩,⟨Z2229,(R (R (R Z7078 u16 16) u71 71) u80 80),Z2229,Z2229⟩,(R (R Z3263 u111 111) u119 119)⟩,⟨⟨(R u8 Z354 8),Z5286,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5866,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2553,Z7232,Z2553,Z2553⟩,Z3420⟩,⟨⟨Z621,Z5424,Z621,Z621⟩,⟨Z1476,(R Z6494 u98 98),Z1476,Z1476⟩,⟨(R u37 Z2719 37),(R (R (R Z7449 u16 16) u80 80) u98 98),(R u37 Z2719 37),(R u37 Z2719 37)⟩,Z3666⟩,⟨⟨Z911,Z5609,Z911,Z911⟩,⟨Z1733,(R (R Z6935 u16 16) u80 80),Z1733,Z1733⟩,⟨(R u57 Z2955 57),(R (R Z7751 u98 98) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4415⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5179 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1133,(R Z5764 u120 120),Z1133,Z1133⟩,⟨Z2248,(R (R Z7106 u71 71) u85 85),Z2248,Z2248⟩,Z3284⟩,⟨⟨Z455,Z5328,Z455,Z455⟩,⟨Z1331,(R (R (R Z6111 u16 16) u71 71) u80 80),Z1331,Z1331⟩,⟨Z2594,(R (R Z7304 u16 16) u80 80),Z2594,Z2594⟩,Z3510⟩,⟨⟨Z679,Z5479,Z679,Z679⟩,⟨Z1526,(R Z6737 u71 71),Z1526,Z1526⟩,⟨Z2811,(R (R (R Z7473 u16 16) u80 80) u108 108),Z2811,Z2811⟩,Z3763⟩,⟨⟨(R u27 Z954 27),(R Z5649 u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1832,Z6956,Z1832,Z1832⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7837,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,(R Z5025 u120 120)⟩⟩,⟨⟨⟨(R u8 Z158 8),Z5206,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1158,(R Z5807 u120 120),Z1158,Z1158⟩,⟨Z2354,(R (R (R Z7140 u71 71) u99 99) u111 111),Z2354,Z2354⟩,Z3317⟩,⟨⟨Z504,Z5364,Z504,Z504⟩,⟨(R u91 Z1383 91),(R (R Z6302 u16 16) u80 80),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2655,(R (R (R Z7412 u16 16) u80 80) u85 85),Z2655,Z2655⟩,Z3572⟩,⟨⟨Z717,Z5529,Z717,Z717⟩,⟨(R u27 Z1571 27),(R (R Z6790 u16 16) u80 80),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2872,(R Z7490 u85 85),Z2872,Z2872⟩,Z3825⟩,⟨⟨Z1011,Z5690,Z1011,Z1011⟩,⟨(R u37 Z1915 37),(R Z7018 u108 108),(R u37 Z1915 37),(R u37 Z1915 37)⟩,Z3105,Z5073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5103,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1044,Z5724,Z1044,Z1044⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z7059 u71 71) u99 99),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,Z3198⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z5257,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1214,(R Z5853 u120 120),Z1214,Z1214⟩,⟨Z2441,(R (R Z7190 u16 16) u80 80),Z2441,Z2441⟩,Z3384⟩,⟨⟨(R Z587 u16 16),Z5407,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u91 Z1424 91),(R (R (R Z6341 u16 16) u80 80) u119 119),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2688,(R (R (R Z7435 u16 16) u80 80) u99 99),Z2688,Z2688⟩,Z3637⟩,⟨⟨(R u65 Z872 65),Z5575,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1647,(R Z6898 u71 71),Z1647,Z1647⟩,⟨(R u121 Z2943 121),Z7674,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5137,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1105,Z5744,Z1105,Z1105⟩,⟨Z2233,(R (R Z7085 u71 71) u98 98),Z2233,Z2233⟩,Z3268⟩,⟨⟨(R (R u8 Z376 8) u40 40),Z5301,(R (R u8 Z376 8) u40 40),(R (R u8 Z376 8) u40 40)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5871 u120 120),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2563,(R Z7275 u108 108),Z2563,Z2563⟩,Z3441⟩,⟨⟨Z639,Z5442,Z639,Z639⟩,⟨Z1500,(R Z6554 u98 98),Z1500,Z1500⟩,⟨Z2766,(R (R (R (R Z7454 u16 16) u80 80) u99 99) u108 108),Z2766,Z2766⟩,Z3701⟩,⟨⟨Z924,Z5629,Z924,Z924⟩,⟨Z1737,(R (R Z6940 u16 16) u80 80),Z1737,Z1737⟩,⟨(R u121 Z2975 121),(R Z7765 u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z4952⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5183 u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1137,(R Z5779 u120 120),Z1137,Z1137⟩,⟨(R u37 Z2285 37),(R Z7112 u71 71),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3296⟩,⟨⟨Z481,Z5337,Z481,Z481⟩,⟨Z1353,(R Z6155 u71 71),Z1353,Z1353⟩,⟨(R (R Z2641 u99 99) u119 119),(R (R Z7399 u16 16) u80 80),(R (R Z2641 u99 99) u119 119),(R (R Z2641 u99 99) u119 119)⟩,Z3521⟩,⟨⟨Z689,Z5496,Z689,Z689⟩,⟨Z1537,Z6761,Z1537,Z1537⟩,⟨(R Z2827 u39 39),(R (R (R Z7477 u16 16) u80 80) u119 119),(R Z2827 u39 39),(R Z2827 u39 39)⟩,Z3787⟩,⟨⟨(R u91 Z971 91),Z5661,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u104 Z1863 104),(R (R Z6964 u85 85) u108 108),(R u104 Z1863 104),(R u104 Z1863 104)⟩,Z3069,(R Z5032 u120 120)⟩⟩,⟨⟨⟨Z175,Z5225,Z175,Z175⟩,⟨Z1170,(R Z5812 u120 120),Z1170,Z1170⟩,⟨(R (R Z2376 u102 102) u109 109),(R (R Z7152 u71 71) u108 108),(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,Z3325⟩,⟨⟨Z510,Z5371,Z510,Z510⟩,⟨(R u91 Z1388 91),(R (R (R Z6309 u16 16) u80 80) u98 98),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2659,(R (R (R Z7417 u16 16) u80 80) u85 85),Z2659,Z2659⟩,Z3595⟩,⟨⟨(R Z723 u80 80),Z5534,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u91 Z1585 91),Z6800,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2915 57),(R (R Z7547 u108 108) u111 111),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3832⟩,⟨⟨Z1021,Z5697,Z1021,Z1021⟩,⟨(R u57 Z2070 57),(R Z7027 u111 111),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u57 Z3117 57),Z5083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5109,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1067,Z5731,Z1067,Z1067⟩,⟨(R (R (R Z2217 u99 99) u108 108) u111 111),(R (R (R (R Z7069 u16 16) u71 71) u80 80) u85 85),(R (R (R Z2217 u99 99) u108 108) u111 111),(R (R (R Z2217 u99 99) u108 108) u111 111)⟩,Z3208⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z5266,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u8 Z1221 8),(R Z5857 u120 120),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u57 Z2490 57),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3394⟩,⟨⟨Z605,Z5411,Z605,Z605⟩,⟨(R u91 Z1429 91),(R Z6362 u98 98),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2695 u120 120),(R (R Z7440 u16 16) u80 80),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3644⟩,⟨⟨Z894,Z5586,Z894,Z894⟩,⟨(R Z1656 u80 80),Z6911,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u57 Z2947 57),(R Z7691 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5154,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1109,(R Z5749 u120 120),Z1109,Z1109⟩,⟨Z2238,(R (R Z7093 u71 71) u119 119),Z2238,Z2238⟩,Z3272⟩,⟨⟨Z406,(R Z5308 u120 120),Z406,Z406⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6042 u16 16) u80 80),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2582,(R (R Z7295 u16 16) u80 80),Z2582,Z2582⟩,Z3447⟩,⟨⟨(R Z665 u69 69),Z5467,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1508,(R Z6638 u108 108),Z1508,Z1508⟩,⟨Z2776,(R (R (R Z7458 u16 16) u80 80) u99 99),Z2776,Z2776⟩,Z3742⟩,⟨⟨Z931,Z5636,Z931,Z931⟩,⟨(R Z1788 u39 39),(R (R (R Z6944 u16 16) u80 80) u119 119),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u121 Z2979 121),(R Z7783 u99 99),(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4989⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5188 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1141,Z5788,Z1141,Z1141⟩,⟨Z2339,(R (R Z7121 u71 71) u108 108),Z2339,Z2339⟩,Z3303⟩,⟨⟨Z485,Z5350,Z485,Z485⟩,⟨Z1357,(R (R Z6233 u16 16) u80 80),Z1357,Z1357⟩,⟨Z2647,(R (R (R Z7404 u16 16) u80 80) u108 108),Z2647,Z2647⟩,Z3536⟩,⟨⟨Z703,(R Z5504 u120 120),Z703,Z703⟩,⟨Z1553,(R (R Z6781 u16 16) u80 80),Z1553,Z1553⟩,⟨(R Z2832 u39 39),(R (R (R Z7482 u16 16) u80 80) u111 111),(R Z2832 u39 39),(R Z2832 u39 39)⟩,Z3813⟩,⟨⟨(R u91 Z980 91),Z5674,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1883 37),Z6988,(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z3076,Z5045⟩⟩,⟨⟨⟨Z182,Z5240,Z182,Z182⟩,⟨(R (R (R Z1198 u71 71) u85 85) u119 119),Z5816,(R (R (R Z1198 u71 71) u85 85) u119 119),(R (R (R Z1198 u71 71) u85 85) u119 119)⟩,⟨(R (R Z2380 u102 102) u109 109),(R Z7160 u71 71),(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,Z3339⟩,⟨⟨(R u91 Z541 91),Z5377,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1393 91),(R (R (R Z6313 u16 16) u80 80) u99 99),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2663,(R (R (R (R Z7421 u16 16) u80 80) u85 85) u119 119),Z2663,Z2663⟩,Z3603⟩,⟨⟨Z739,Z5539,Z739,Z739⟩,⟨(R u91 Z1592 91),(R (R Z6849 u99 99) u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2931 121),(R (R Z7568 u85 85) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3854⟩,⟨⟨Z1027,(R Z5703 u120 120),Z1027,Z1027⟩,⟨(R u121 Z2106 121),(R Z7039 u71 71),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z3144 121),Z5087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5114,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1097,Z5736,Z1097,Z1097⟩,⟨Z2224,(R (R (R (R Z7073 u16 16) u71 71) u80 80) u99 99),Z2224,Z2224⟩,Z3233⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z5279,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1238,Z5861,Z1238,Z1238⟩,⟨(R u121 Z2529 121),(R (R Z7199 u16 16) u80 80),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3413⟩,⟨⟨(R Z615 u108 108),Z5417,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1456,(R Z6433 u85 85),Z1456,Z1456⟩,⟨(R Z2699 u120 120),(R (R (R (R Z7444 u16 16) u80 80) u98 98) u99 99),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3651⟩,⟨⟨Z901,Z5599,Z901,Z901⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6921,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u57 Z2951 57),(R (R Z7735 u98 98) u99 99),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5162,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1113,Z5755,Z1113,Z1113⟩,⟨Z2243,(R (R Z7101 u71 71) u85 85),Z2243,Z2243⟩,Z3277⟩,⟨⟨(R u65 Z434 65),Z5318,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1324,(R Z6062 u98 98),Z1324,Z1324⟩,⟨(R Z2590 u98 98),(R (R (R Z7300 u16 16) u80 80) u108 108),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3491⟩,⟨⟨Z671,Z5474,Z671,Z671⟩,⟨Z1520,(R (R (R Z6733 u16 16) u71 71) u80 80),Z1520,Z1520⟩,⟨(R (R (R Z2800 u102 102) u117 117) u120 120),(R (R (R (R Z7469 u16 16) u80 80) u108 108) u111 111),(R (R (R Z2800 u102 102) u117 117) u120 120),(R (R (R Z2800 u102 102) u117 117) u120 120)⟩,Z3750⟩,⟨⟨Z935,Z5644,Z935,Z935⟩,⟨Z1822,Z6948,Z1822,Z1822⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7819 u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,Z5013⟩⟩,⟨⟨⟨Z141,Z5192,Z141,Z141⟩,⟨Z1147,Z5795,Z1147,Z1147⟩,⟨Z2348,(R (R Z7133 u71 71) u98 98),Z2348,Z2348⟩,(R Z3312 u120 120)⟩,⟨⟨Z497,(R Z5359 u120 120),Z497,Z497⟩,⟨(R u91 Z1378 91),(R (R Z6294 u16 16) u80 80),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2651,(R (R Z7408 u16 16) u80 80),Z2651,Z2651⟩,Z3563⟩,⟨⟨Z707,Z5518,Z707,Z707⟩,⟨(R u27 Z1560 27),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2864,(R (R (R Z7486 u16 16) u80 80) u119 119),Z2864,Z2864⟩,Z3820⟩,⟨⟨Z1002,Z5684,Z1002,Z1002⟩,⟨(R u37 Z1911 37),(R (R Z7002 u99 99) u108 108),(R u37 Z1911 37),(R u37 Z1911 37)⟩,Z3100,Z5059⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5244,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1202,Z5837,Z1202,Z1202⟩,⟨Z2398,(R (R Z7166 u71 71) u111 111),Z2398,Z2398⟩,Z3359⟩,⟨⟨(R u91 Z554 91),(R Z5386 u120 120),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1399 27),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2667,(R (R (R Z7425 u16 16) u80 80) u99 99),Z2667,Z2667⟩,Z3616⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z5543,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1603,(R Z6865 u108 108),Z1603,Z1603⟩,⟨(R u121 Z2935 121),(R Z7585 u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3861⟩,⟨⟨Z1032,Z5707,Z1032,Z1032⟩,⟨Z2129,(R (R Z7044 u71 71) u99 99),Z2129,Z2129⟩,Z3167,Z5093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5099,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1037,Z5720,Z1037,Z1037⟩,⟨Z2141,(R Z7052 u71 71),Z2141,Z2141⟩,Z3178⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z5254 u120 120),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u8 Z1209 8),Z5850,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z2407 u39 39),(R (R Z7173 u16 16) u80 80),(R Z2407 u39 39),(R Z2407 u39 39)⟩,Z3378⟩,⟨⟨Z580,(R Z5404 u120 120),Z580,Z580⟩,⟨(R u91 Z1421 91),(R (R Z6334 u16 16) u80 80),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2681,(R (R Z7431 u16 16) u80 80),Z2681,Z2681⟩,Z3632⟩,⟨⟨(R u1 Z842 1),Z5556,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1636,(R Z6895 u71 71),Z1636,Z1636⟩,⟨(R u121 Z2940 121),Z7640,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5134 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1102,Z5741,Z1102,Z1102⟩,⟨Z2230,(R (R (R Z7079 u16 16) u71 71) u80 80),Z2230,Z2230⟩,Z3264⟩,⟨⟨(R u8 Z356 8),Z5289,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5868,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2554,(R Z7254 u98 98),Z2554,Z2554⟩,Z3434⟩,⟨⟨Z624,(R Z5427 u120 120),Z624,Z624⟩,⟨(R Z1494 u85 85),(R Z6497 u99 99),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2753,(R (R (R Z7450 u16 16) u80 80) u98 98),Z2753,Z2753⟩,Z3668⟩,⟨⟨Z914,Z5615,Z914,Z914⟩,⟨Z1734,(R (R (R Z6936 u16 16) u80 80) u98 98),Z1734,Z1734⟩,⟨(R u57 Z2956 57),(R Z7755 u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z4685⟩⟩,⟨⟨⟨Z88,Z5180,Z88,Z88⟩,⟨Z1134,Z5774,Z1134,Z1134⟩,⟨Z2249,(R (R Z7108 u71 71) u98 98),Z2249,Z2249⟩,Z3289⟩,⟨⟨Z459,Z5331,Z459,Z459⟩,⟨Z1344,(R (R Z6130 u71 71) u98 98),Z1344,Z1344⟩,⟨Z2600,(R (R (R Z7305 u16 16) u80 80) u119 119),Z2600,Z2600⟩,Z3512⟩,⟨⟨Z680,Z5480,Z680,Z680⟩,⟨Z1527,(R (R Z6738 u71 71) u98 98),Z1527,Z1527⟩,⟨Z2813,(R (R (R Z7474 u16 16) u80 80) u111 111),Z2813,Z2813⟩,Z3776⟩,⟨⟨(R u91 Z964 91),Z5650,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1833,Z6958,Z1833,Z1833⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7838 u119 119),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,Z5026⟩⟩,⟨⟨⟨(R u8 Z159 8),Z5222,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1162,Z5808,Z1162,Z1162⟩,⟨Z2355,(R (R Z7141 u71 71) u99 99),Z2355,Z2355⟩,Z3319⟩,⟨⟨Z506,Z5367,Z506,Z506⟩,⟨(R u91 Z1384 91),(R (R Z6304 u16 16) u80 80),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2656,(R (R (R (R Z7413 u16 16) u80 80) u85 85) u98 98),Z2656,Z2656⟩,Z3579⟩,⟨⟨(R Z718 u80 80),Z5530,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u27 Z1572 27),(R (R (R Z6791 u16 16) u80 80) u119 119),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2881,(R Z7498 u85 85),Z2881,Z2881⟩,Z3828⟩,⟨⟨Z1013,Z5693,Z1013,Z1013⟩,⟨(R u104 (R u103 Z2042 103) 104),(R Z7019 u108 108),(R u104 (R u103 Z2042 103) 104),(R u104 (R u103 Z2042 103) 104)⟩,(R u57 Z3106 57),Z5074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5105,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1063,Z5727,Z1063,Z1063⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z7061 u71 71) u108 108),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,Z3199⟩,⟨⟨Z247,Z5263,Z247,Z247⟩,⟨(R u8 Z1217 8),Z5854,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u104 Z2475 104),(R (R Z7191 u16 16) u80 80),(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3390⟩,⟨⟨(R Z588 u16 16),(R Z5408 u120 120),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u91 Z1426 91),(R (R (R Z6342 u16 16) u80 80) u119 119),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2689,(R (R (R Z7437 u16 16) u80 80) u108 108),Z2689,Z2689⟩,Z3639⟩,⟨⟨(R Z878 u85 85),Z5579,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1650,(R Z6900 u71 71),Z1650,Z1650⟩,⟨(R u121 Z2944 121),Z7675,(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5151,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1106,Z5745,Z1106,Z1106⟩,⟨Z2235,(R (R Z7090 u71 71) u111 111),Z2235,Z2235⟩,Z3269⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z5302,(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5872,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2565,Z7280,Z2565,Z2565⟩,Z3443⟩,⟨⟨Z640,Z5445,Z640,Z640⟩,⟨Z1501,(R Z6558 u98 98),Z1501,Z1501⟩,⟨Z2768,(R (R (R Z7455 u16 16) u80 80) u99 99),Z2768,Z2768⟩,Z3708⟩,⟨⟨Z927,Z5631,Z927,Z927⟩,⟨Z1773,(R (R (R Z6941 u16 16) u80 80) u111 111),Z1773,Z1773⟩,⟨(R u121 Z2976 121),(R Z7767 u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z4957⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5184,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1138,Z5780,Z1138,Z1138⟩,⟨(R u37 Z2291 37),(R (R Z7113 u71 71) u111 111),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3297⟩,⟨⟨Z482,Z5338,Z482,Z482⟩,⟨Z1354,(R (R Z6174 u16 16) u80 80),Z1354,Z1354⟩,⟨(R Z2642 u119 119),(R (R Z7400 u16 16) u80 80),(R Z2642 u119 119),(R Z2642 u119 119)⟩,Z3522⟩,⟨⟨Z690,(R Z5499 u120 120),Z690,Z690⟩,⟨Z1538,(R (R Z6764 u16 16) u80 80),Z1538,Z1538⟩,⟨(R Z2829 u39 39),(R (R (R Z7479 u16 16) u80 80) u111 111),(R Z2829 u39 39),(R Z2829 u39 39)⟩,Z3799⟩,⟨⟨(R u91 Z973 91),Z5663,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R (R Z1868 u98 98) u99 99) u108 108),(R Z6965 u85 85),(R (R (R Z1868 u98 98) u99 99) u108 108),(R (R (R Z1868 u98 98) u99 99) u108 108)⟩,Z3073,Z5033⟩⟩,⟨⟨⟨Z176,Z5233,Z176,Z176⟩,⟨Z1173,(R Z5813 u120 120),Z1173,Z1173⟩,⟨(R (R Z2377 u102 102) u109 109),(R (R Z7154 u71 71) u108 108),(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,Z3326⟩,⟨⟨Z512,Z5373,Z512,Z512⟩,⟨(R u91 Z1389 91),(R (R (R Z6310 u16 16) u80 80) u98 98),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2660,(R (R (R (R Z7418 u16 16) u80 80) u85 85) u111 111),Z2660,Z2660⟩,Z3596⟩,⟨⟨Z724,Z5536,Z724,Z724⟩,⟨(R u91 Z1586 91),(R Z6815 u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u57 Z2916 57),Z7554,(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3835⟩,⟨⟨Z1022,(R Z5698 u120 120),Z1022,Z1022⟩,⟨(R u57 Z2076 57),Z7031,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u57 Z3118 57),(R Z5084 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5111 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1068,Z5733,Z1068,Z1068⟩,⟨(R (R Z2219 u108 108) u111 111),(R (R (R Z7070 u16 16) u71 71) u80 80),(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,Z3209⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z5267,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1223,(R Z5858 u120 120),Z1223,Z1223⟩,⟨(R u57 Z2499 57),(R (R Z7196 u16 16) u80 80),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3395⟩,⟨⟨(R Z612 u80 80),(R Z5412 u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1430 91),Z6390,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2696 u120 120),(R (R Z7441 u16 16) u80 80),(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3645⟩,⟨⟨Z896,(R Z5594 u120 120),Z896,Z896⟩,⟨(R Z1657 u80 80),Z6913,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u57 Z2948 57),(R Z7696 u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5155,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1110,Z5750,Z1110,Z1110⟩,⟨Z2239,(R Z7094 u71 71),Z2239,Z2239⟩,Z3273⟩,⟨⟨(R u1 Z411 1),Z5310,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6044 u16 16) u80 80),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2585,(R (R Z7296 u16 16) u80 80),Z2585,Z2585⟩,Z3449⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5468,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1509,Z6690,Z1509,Z1509⟩,⟨Z2777,(R (R (R (R Z7459 u16 16) u80 80) u99 99) u119 119),Z2777,Z2777⟩,Z3745⟩,⟨⟨Z932,Z5637,Z932,Z932⟩,⟨Z1818,(R (R Z6945 u16 16) u80 80),Z1818,Z1818⟩,⟨(R u121 Z2980 121),(R Z7784 u99 99),(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z5000⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5189 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1142 u85 85),Z5789,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2341,(R Z7124 u71 71),Z2341,Z2341⟩,Z3306⟩,⟨⟨Z486,Z5354,Z486,Z486⟩,⟨Z1358,(R (R Z6234 u16 16) u80 80),Z1358,Z1358⟩,⟨Z2648,(R (R Z7405 u16 16) u80 80),Z2648,Z2648⟩,Z3538⟩,⟨⟨Z704,(R Z5505 u120 120),Z704,Z704⟩,⟨(R u27 Z1554 27),(R (R Z6782 u16 16) u80 80),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2860,(R (R Z7483 u16 16) u80 80),Z2860,Z2860⟩,Z3814⟩,⟨⟨(R u91 Z982 91),(R Z5676 u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1885 37),(R (R Z6994 u98 98) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z3077,(R Z5051 u120 120)⟩⟩,⟨⟨⟨Z183,Z5241,Z183,Z183⟩,⟨(R (R Z1199 u71 71) u119 119),Z5820,(R (R Z1199 u71 71) u119 119),(R (R Z1199 u71 71) u119 119)⟩,⟨Z2388,(R (R Z7163 u71 71) u111 111),Z2388,Z2388⟩,Z3341⟩,⟨⟨(R u91 Z544 91),(R Z5378 u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1395 27),(R (R (R Z6314 u16 16) u80 80) u99 99),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2664,(R (R (R Z7422 u16 16) u80 80) u85 85),Z2664,Z2664⟩,Z3613⟩,⟨⟨(R Z747 u16 16),Z5540,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 Z1596 91),(R Z6850 u99 99),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2932 121),(R Z7575 u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3858⟩,⟨⟨Z1028,(R Z5704 u120 120),Z1028,Z1028⟩,⟨Z2117,(R Z7041 u71 71),Z2117,Z2117⟩,(R (R Z3155 u109 109) u117 117),Z5088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5128,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1098,Z5737,Z1098,Z1098⟩,⟨Z2225,(R (R (R (R Z7075 u16 16) u71 71) u80 80) u108 108),Z2225,Z2225⟩,Z3234⟩,⟨⟨(R u8 Z306 8),(R Z5281 u120 120),(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R Z1248 u72 72),Z5862,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2541,(R (R (R Z7200 u16 16) u80 80) u119 119),Z2541,Z2541⟩,Z3415⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5418,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1469,(R Z6434 u85 85),Z1469,Z1469⟩,⟨(R u37 Z2703 37),(R (R (R (R Z7446 u16 16) u80 80) u98 98) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3661⟩,⟨⟨Z904,(R Z5604 u120 120),Z904,Z904⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6932 u16 16) u80 80),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u57 Z2952 57),(R (R Z7737 u98 98) u99 99),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z3891⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5163,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,Z5756,Z1114,Z1114⟩,⟨Z2244,(R (R (R Z7102 u71 71) u85 85) u111 111),Z2244,Z2244⟩,Z3281⟩,⟨⟨(R u65 Z437 65),Z5320,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1327,Z6086,Z1327,Z1327⟩,⟨(R Z2591 u98 98),(R (R Z7301 u16 16) u80 80),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3495⟩,⟨⟨Z676,Z5476,Z676,Z676⟩,⟨Z1521,(R Z6734 u71 71),Z1521,Z1521⟩,⟨(R (R Z2801 u117 117) u120 120),(R (R (R Z7470 u16 16) u80 80) u108 108),(R (R Z2801 u117 117) u120 120),(R (R Z2801 u117 117) u120 120)⟩,Z3754⟩,⟨⟨Z936,Z5645,Z936,Z936⟩,⟨Z1826,(R Z6952 u108 108),Z1826,Z1826⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7820 u108 108),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,(R Z5017 u120 120)⟩⟩,⟨⟨⟨(R u8 Z147 8),Z5194,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1148,Z5799,Z1148,Z1148⟩,⟨Z2350,(R (R Z7134 u71 71) u98 98),Z2350,Z2350⟩,(R Z3314 u120 120)⟩,⟨⟨Z498,Z5360,Z498,Z498⟩,⟨(R u91 Z1379 91),(R (R (R Z6297 u16 16) u80 80) u85 85),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2652,(R (R (R Z7409 u16 16) u80 80) u119 119),Z2652,Z2652⟩,Z3564⟩,⟨⟨Z714,Z5519,Z714,Z714⟩,⟨(R u27 Z1564 27),(R (R Z6787 u16 16) u80 80),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2866,(R (R Z7487 u16 16) u80 80),Z2866,Z2866⟩,Z3821⟩,⟨⟨Z1003,Z5685,Z1003,Z1003⟩,⟨(R u37 Z1912 37),(R Z7003 u99 99),(R u37 Z1912 37),(R u37 Z1912 37)⟩,(R Z3101 u108 108),Z5063⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5245,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u8 Z1204 8),(R Z5839 u120 120),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2401,(R Z7167 u71 71),Z2401,Z2401⟩,Z3372⟩,⟨⟨(R u91 Z557 91),Z5387,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1400 27),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2670,(R (R (R Z7427 u16 16) u80 80) u108 108),Z2670,Z2670⟩,Z3617⟩,⟨⟨(R (R (R Z774 u71 71) u80 80) u111 111),Z5545,(R (R (R Z774 u71 71) u80 80) u111 111),(R (R (R Z774 u71 71) u80 80) u111 111)⟩,⟨Z1606,(R Z6866 u108 108),Z1606,Z1606⟩,⟨(R u121 Z2936 121),(R (R (R Z7595 u85 85) u98 98) u119 119),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3862⟩,⟨⟨Z1033,Z5708,Z1033,Z1033⟩,⟨Z2130,(R (R Z7046 u71 71) u108 108),Z2130,Z2130⟩,Z3172,Z5095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5100,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1039,(R Z5721 u120 120),Z1039,Z1039⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R (R Z7053 u16 16) u71 71) u80 80),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,Z3180⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z5255,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u8 Z1211 8),Z5851,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2435,(R (R Z7188 u16 16) u80 80),Z2435,Z2435⟩,Z3380⟩,⟨⟨Z581,Z5405,Z581,Z581⟩,⟨(R u91 Z1422 91),(R (R Z6335 u16 16) u80 80),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2682,(R (R (R Z7432 u16 16) u80 80) u119 119),Z2682,Z2682⟩,Z3633⟩,⟨⟨(R u65 Z859 65),Z5564,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1641,(R (R Z6896 u71 71) u111 111),Z1641,Z1641⟩,⟨(R u121 Z2941 121),(R (R Z7650 u98 98) u119 119),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5135,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1103,Z5742,Z1103,Z1103⟩,⟨Z2231,(R (R (R (R Z7080 u16 16) u71 71) u80 80) u119 119),Z2231,Z2231⟩,Z3265⟩,⟨⟨(R u8 Z359 8),Z5292,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5869 u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2557,(R Z7259 u99 99),Z2557,Z2557⟩,Z3436⟩,⟨⟨Z625,Z5429,Z625,Z625⟩,⟨(R Z1495 u85 85),(R Z6505 u108 108),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2764,(R (R (R (R Z7451 u16 16) u80 80) u98 98) u119 119),Z2764,Z2764⟩,Z3670⟩,⟨⟨Z918,Z5623,Z918,Z918⟩,⟨Z1735,(R (R (R Z6937 u16 16) u80 80) u99 99),Z1735,Z1735⟩,⟨(R u121 Z2973 121),(R Z7756 u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z4687⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5181,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1135,(R Z5775 u120 120),Z1135,Z1135⟩,⟨(R u37 Z2278 37),(R (R Z7109 u71 71) u99 99),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3291⟩,⟨⟨Z465,Z5333,Z465,Z465⟩,⟨Z1347,(R Z6153 u71 71),Z1347,Z1347⟩,⟨Z2613,(R (R Z7306 u16 16) u80 80),Z2613,Z2613⟩,Z3517⟩,⟨⟨Z681,Z5492,Z681,Z681⟩,⟨Z1528,(R Z6742 u71 71),Z1528,Z1528⟩,⟨Z2815,(R (R Z7475 u16 16) u80 80),Z2815,Z2815⟩,Z3780⟩,⟨⟨(R u91 Z967 91),Z5651,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1834,(R Z6959 u85 85),Z1834,Z1834⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7839,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,Z5027⟩⟩,⟨⟨⟨(R u8 Z160 8),Z5223,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1164,Z5809,Z1164,Z1164⟩,⟨Z2368,(R (R Z7142 u71 71) u99 99),Z2368,Z2368⟩,Z3321⟩,⟨⟨Z507,Z5368,Z507,Z507⟩,⟨(R u91 Z1385 91),(R (R Z6306 u16 16) u80 80),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2657,(R (R (R (R Z7414 u16 16) u80 80) u85 85) u99 99),Z2657,Z2657⟩,Z3589⟩,⟨⟨(R Z720 u80 80),Z5531,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u91 Z1580 91),(R (R Z6792 u16 16) u80 80),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2884 u40 40),Z7506,(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3829⟩,⟨⟨Z1014,Z5695,Z1014,Z1014⟩,⟨(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120),Z7023,(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120)⟩,(R u57 Z3111 57),Z5076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5106,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1065,(R Z5728 u120 120),Z1065,Z1065⟩,⟨Z2172,(R Z7067 u71 71),Z2172,Z2172⟩,Z3201⟩,⟨⟨(R u8 Z261 8),(R Z5264 u120 120),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u8 Z1218 8),Z5855,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u111 111),(R (R (R Z7192 u16 16) u80 80) u98 98),(R (R (R Z2484 u80 80) u108 108) u111 111),(R (R (R Z2484 u80 80) u108 108) u111 111)⟩,Z3392⟩,⟨⟨(R Z591 u16 16),Z5409,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u91 Z1427 91),(R (R Z6348 u16 16) u80 80),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2693,(R (R Z7438 u16 16) u80 80),Z2693,Z2693⟩,Z3641⟩,⟨⟨Z883,(R Z5582 u120 120),Z883,Z883⟩,⟨(R Z1653 u80 80),(R (R Z6902 u16 16) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u121 Z2945 121),(R Z7676 u119 119),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5152,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1107,(R Z5747 u120 120),Z1107,Z1107⟩,⟨Z2236,(R Z7091 u71 71),Z2236,Z2236⟩,Z3270⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z5305,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5970 u16 16) u80 80),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2568,(R (R Z7293 u16 16) u80 80),Z2568,Z2568⟩,Z3445⟩,⟨⟨Z642,Z5452,Z642,Z642⟩,⟨Z1504,(R (R Z6576 u99 99) u108 108),Z1504,Z1504⟩,⟨Z2771,(R (R (R (R Z7456 u16 16) u80 80) u99 99) u111 111),Z2771,Z2771⟩,Z3726⟩,⟨⟨Z929,(R Z5634 u120 120),Z929,Z929⟩,⟨(R Z1786 u39 39),(R (R Z6942 u16 16) u80 80),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u121 Z2977 121),(R (R Z7776 u99 99) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4970⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5185,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1139,(R Z5783 u120 120),Z1139,Z1139⟩,⟨Z2329,(R Z7114 u71 71),Z2329,Z2329⟩,Z3300⟩,⟨⟨Z483,Z5339,Z483,Z483⟩,⟨Z1355,(R (R Z6176 u16 16) u80 80),Z1355,Z1355⟩,⟨(R (R Z2645 u99 99) u119 119),(R (R (R Z7401 u16 16) u80 80) u98 98),(R (R Z2645 u99 99) u119 119),(R (R Z2645 u99 99) u119 119)⟩,Z3524⟩,⟨⟨Z691,Z5500,Z691,Z691⟩,⟨Z1539,(R (R Z6779 u16 16) u80 80),Z1539,Z1539⟩,⟨(R Z2830 u39 39),(R (R (R Z7480 u16 16) u80 80) u111 111),(R Z2830 u39 39),(R Z2830 u39 39)⟩,Z3810⟩,⟨⟨(R u91 Z977 91),Z5670,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1876 37),(R Z6970 u85 85),(R u37 Z1876 37),(R u37 Z1876 37)⟩,Z3074,Z5034⟩⟩,⟨⟨⟨Z177,Z5238,Z177,Z177⟩,⟨(R (R Z1196 u85 85) u119 119),Z5814,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R Z2378 u109 109),(R (R Z7157 u71 71) u108 108),(R Z2378 u109 109),(R Z2378 u109 109)⟩,Z3327⟩,⟨⟨(R u27 Z518 27),Z5374,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1390 91),(R (R (R Z6311 u16 16) u80 80) u98 98),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2661,(R (R (R Z7419 u16 16) u80 80) u85 85),Z2661,Z2661⟩,Z3598⟩,⟨⟨Z737,Z5537,Z737,Z737⟩,⟨(R u91 Z1590 91),(R (R Z6841 u98 98) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2929 57),(R Z7555 u119 119),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3837⟩,⟨⟨Z1025,Z5700,Z1025,Z1025⟩,⟨Z2086,Z7033,Z2086,Z2086⟩,(R u121 Z3132 121),Z5085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5112,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,(R Z5734 u120 120),Z1095,Z1095⟩,⟨(R (R Z2220 u99 99) u108 108),(R (R (R Z7071 u16 16) u71 71) u80 80),(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,Z3210⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z5274,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1228,(R Z5859 u120 120),Z1228,Z1228⟩,⟨(R u121 Z2516 121),(R (R (R Z7197 u16 16) u80 80) u111 111),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3397⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z5413 u120 120),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1447,(R Z6405 u85 85),Z1447,Z1447⟩,⟨Z2697,(R (R (R Z7442 u16 16) u80 80) u119 119),Z2697,Z2697⟩,Z3647⟩,⟨⟨Z897,Z5595,Z897,Z897⟩,⟨(R Z1658 u80 80),Z6914,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u57 Z2949 57),(R Z7714 u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5159,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1111,Z5751,Z1111,Z1111⟩,⟨Z2241,(R (R (R Z7097 u71 71) u85 85) u98 98),Z2241,Z2241⟩,Z3274⟩,⟨⟨(R u1 Z417 1),Z5312,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1307,Z6056,Z1307,Z1307⟩,⟨(R Z2588 u98 98),(R (R (R Z7297 u16 16) u80 80) u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3465⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z5469 u120 120),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1510,(R (R Z6716 u16 16) u80 80),Z1510,Z1510⟩,⟨Z2778,(R (R (R Z7460 u16 16) u80 80) u99 99),Z2778,Z2778⟩,Z3746⟩,⟨⟨Z933,Z5640,Z933,Z933⟩,⟨Z1820,(R Z6946 u85 85),Z1820,Z1820⟩,⟨(R u121 Z2981 121),(R Z7791 u99 99),(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z5010⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5190,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1143 u85 85),(R Z5792 u120 120),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2342,(R (R (R Z7128 u71 71) u98 98) u99 99),Z2342,Z2342⟩,Z3309⟩,⟨⟨Z488,Z5357,Z488,Z488⟩,⟨(R u27 Z1365 27),(R (R Z6235 u16 16) u80 80),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2649,(R (R (R Z7406 u16 16) u80 80) u111 111),Z2649,Z2649⟩,Z3540⟩,⟨⟨Z705,Z5508,Z705,Z705⟩,⟨(R u27 Z1558 27),(R (R (R Z6783 u16 16) u80 80) u98 98),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2861,(R (R (R Z7484 u16 16) u80 80) u119 119),Z2861,Z2861⟩,Z3816⟩,⟨⟨Z989,Z5677,Z989,Z989⟩,⟨(R (R u37 Z1888 37) u39 39),(R Z6995 u98 98),(R (R u37 Z1888 37) u39 39),(R (R u37 Z1888 37) u39 39)⟩,Z3089,(R Z5052 u120 120)⟩⟩,⟨⟨⟨Z187,Z5242,Z187,Z187⟩,⟨(R (R (R Z1200 u71 71) u85 85) u119 119),Z5822,(R (R (R Z1200 u71 71) u85 85) u119 119),(R (R (R Z1200 u71 71) u85 85) u119 119)⟩,⟨Z2389,(R (R Z7164 u71 71) u111 111),Z2389,Z2389⟩,Z3351⟩,⟨⟨(R u91 Z546 91),Z5379,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1396 27),(R (R (R Z6316 u16 16) u80 80) u99 99),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2665,(R (R Z7423 u16 16) u80 80),Z2665,Z2665⟩,Z3614⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z5541,(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨(R u91 Z1597 91),(R Z6852 u99 99),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2933 121),(R (R Z7576 u85 85) u119 119),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3859⟩,⟨⟨Z1029,Z5705,Z1029,Z1029⟩,⟨Z2118,(R Z7042 u71 71),Z2118,Z2118⟩,Z3158,Z5090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5129,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1099,Z5738,Z1099,Z1099⟩,⟨Z2226,(R (R (R Z7076 u16 16) u71 71) u80 80),Z2226,Z2226⟩,(R (R Z3258 u111 111) u119 119)⟩,⟨⟨(R u8 Z308 8),Z5282,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1249 u120 120),(R Z5863 u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2544,(R (R Z7201 u16 16) u80 80),Z2544,Z2544⟩,Z3417⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5421,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1470,Z6449,Z1470,Z1470⟩,⟨(R u37 Z2710 37),(R (R (R Z7447 u16 16) u80 80) u98 98),(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3663⟩,⟨⟨Z906,Z5606,Z906,Z906⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R (R Z6933 u16 16) u80 80) u85 85),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u57 Z2953 57),(R (R Z7748 u98 98) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4087⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5164,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1115,(R Z5757 u120 120),Z1115,Z1115⟩,⟨Z2245,(R (R Z7104 u71 71) u85 85),Z2245,Z2245⟩,Z3282⟩,⟨⟨(R u65 Z441 65),Z5322,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1328,(R (R (R Z6109 u16 16) u71 71) u80 80),Z1328,Z1328⟩,⟨(R Z2592 u98 98),(R (R (R Z7302 u16 16) u80 80) u111 111),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3496⟩,⟨⟨Z677,(R Z5477 u120 120),Z677,Z677⟩,⟨Z1524,(R (R Z6735 u71 71) u85 85),Z1524,Z1524⟩,⟨(R (R (R Z2802 u102 102) u117 117) u120 120),(R (R (R Z7471 u16 16) u80 80) u108 108),(R (R (R Z2802 u102 102) u117 117) u120 120),(R (R (R Z2802 u102 102) u117 117) u120 120)⟩,Z3756⟩,⟨⟨(R u27 Z941 27),(R Z5647 u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1827,Z6953,Z1827,Z1827⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7827 u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,Z5021⟩⟩,⟨⟨⟨Z149,Z5196,Z149,Z149⟩,⟨Z1151,Z5802,Z1151,Z1151⟩,⟨Z2351,(R (R (R Z7135 u71 71) u98 98) u119 119),Z2351,Z2351⟩,(R Z3315 u120 120)⟩,⟨⟨Z499,Z5361,Z499,Z499⟩,⟨(R u91 Z1380 91),(R (R (R Z6298 u16 16) u80 80) u85 85),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2653,(R (R Z7410 u16 16) u80 80),Z2653,Z2653⟩,Z3566⟩,⟨⟨Z715,Z5521,Z715,Z715⟩,⟨(R u27 Z1565 27),(R (R (R Z6788 u16 16) u80 80) u111 111),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2868,(R (R (R Z7488 u16 16) u80 80) u119 119),Z2868,Z2868⟩,Z3823⟩,⟨⟨Z1004,Z5688,Z1004,Z1004⟩,⟨(R u37 Z1913 37),(R Z7005 u99 99),(R u37 Z1913 37),(R u37 Z1913 37)⟩,(R Z3102 u108 108),Z5067⟩⟩,⟨⟨⟨Z191,Z5246,Z191,Z191⟩,⟨Z1205,(R Z5847 u120 120),Z1205,Z1205⟩,⟨(R Z2403 u39 39),(R Z7169 u71 71),(R Z2403 u39 39),(R Z2403 u39 39)⟩,Z3373⟩,⟨⟨(R u91 Z558 91),Z5388,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1401 27),(R (R Z6325 u16 16) u80 80),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2672,(R (R Z7428 u16 16) u80 80),Z2672,Z2672⟩,Z3618⟩,⟨⟨(R (R (R Z775 u71 71) u80 80) u111 111),Z5546,(R (R (R Z775 u71 71) u80 80) u111 111),(R (R (R Z775 u71 71) u80 80) u111 111)⟩,⟨Z1628,(R Z6884 u71 71),Z1628,Z1628⟩,⟨(R u121 Z2937 121),(R (R Z7614 u85 85) u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3863⟩,⟨⟨Z1034,Z5709,Z1034,Z1034⟩,⟨Z2132,(R Z7047 u71 71),Z2132,Z2132⟩,Z3173,Z5096⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21185 ok21185)
