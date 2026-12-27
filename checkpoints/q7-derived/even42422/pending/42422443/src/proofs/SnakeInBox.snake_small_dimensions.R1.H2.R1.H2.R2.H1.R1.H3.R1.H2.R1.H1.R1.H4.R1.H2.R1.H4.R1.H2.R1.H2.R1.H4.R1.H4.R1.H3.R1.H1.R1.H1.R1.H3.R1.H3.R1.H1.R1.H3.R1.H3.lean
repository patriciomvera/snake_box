import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s29203 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408249) (lf 1153052355081388140) (lf 57349)) (node (lf 11745419399) (lf 7084387488397454164012) (lf 11745419399) (lf 11745419399)) (node (lf 106115557171361) (lf 135802974158916) (lf 106115557171361) (lf 106115557171361)) (node (lf 13577380161132323209264) (lf 891790797719519246) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 7379454313395251101828) (lf 1026913083681701928) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 61027123585039) (lf 9372062987713613070400) (lf 61027123585039) (lf 61027123585039)) (node (lf 5704933445) (lf 84671522357256) (lf 5704933445) (lf 5704933445)) (node (lf 17114816699) (lf 753732) (lf 17114816699) (lf 17114816699))) (node (node (lf 1269787) (lf 5829873772398985314328) (lf 1269787) (lf 1269787)) (node (lf 516153) (lf 135798812934152) (lf 516153) (lf 516153)) (node (lf 139653010940118) (lf 846754799297871884) (lf 139653010940118) (lf 139653010940118)) (node (lf 3162371) (lf 792721502595579936) (lf 3162371) (lf 3162371))) (node (node (lf 10625612834976808796184) (lf 7822194192156302082076) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723839311917) (lf 2023516) (lf 68723839311917) (lf 68723839311917)) (node (lf 66528037642343) (lf 6174572556) (lf 66528037642343) (lf 66528037642343)) (node (lf 3547567) (lf 1153018270220582960) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335431) (lf 9664593987) (lf 1335431) (lf 1335431)) (node (lf 92919941079177) (lf 900818893197967406) (lf 92919941079177) (lf 92919941079177)) (node (lf 581699) (lf 108857825738803) (lf 581699) (lf 581699)) (node (lf 9224480056518695862450) (lf 103364428267546) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 96216999387271) (lf 954858788178526254) (lf 96216999387271) (lf 96216999387271)) (node (lf 16040452239) (lf 1117018065336205412) (lf 16040452239) (lf 16040452239)) (node (lf 1108007568553853078) (lf 693629115579973640) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2089087) (lf 14899052638) (lf 2089087) (lf 2089087))) (node (node (lf 51129505521691) (lf 8264898033328603856920) (lf 51129505521691) (lf 51129505521691)) (node (lf 2023615) (lf 1466380) (lf 2023615) (lf 2023615)) (node (lf 15101321377) (lf 14898937868) (lf 15101321377) (lf 15101321377)) (node (lf 3162383) (lf 9445624766435030515744) (lf 3162383) (lf 3162383))) (node (node (lf 106113677861009) (lf 109961632677916) (lf 106113677861009) (lf 106113677861009)) (node (lf 139101174472885) (lf 135800021680154) (lf 139101174472885) (lf 139101174472885)) (node (lf 136904835670185) (lf 140746079043596) (lf 136904835670185) (lf 136904835670185)) (node (lf 3260747) (lf 891816086486958140) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1543626759) (lf 954846693550620696) (lf 1543626759) (lf 1543626759)) (node (lf 8560118009301034123428) (lf 8412553066105004310580) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 117661167575174) (lf 1071984266676387944) (lf 117661167575174) (lf 117661167575174)) (node (lf 16980549813) (lf 127554087092256) (lf 16980549813) (lf 16980549813))) (node (node (lf 11879456905) (lf 1144019868133081152) (lf 11879456905) (lf 11879456905)) (node (lf 11216124826914795126824) (lf 1026937270790029396) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 6376104027) (lf 738665112927502344) (lf 6376104027) (lf 6376104027)) (node (lf 70927023841401) (lf 792718201376342042) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 52229017165839) (lf 109961364242456) (lf 52229017165839) (lf 52229017165839)) (node (lf 12416622761) (lf 122057803939852) (lf 12416622761) (lf 12416622761)) (node (lf 59930162274341) (lf 846764694902669324) (lf 59930162274341) (lf 59930162274341)) (node (lf 3227941) (lf 7305703376888051138596) (lf 3227941) (lf 3227941))) (node (node (lf 55528357437477) (lf 900814494077648926) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362592287) (lf 135800424333344) (lf 4362592287) (lf 4362592287)) (node (lf 13429788193594314408036) (lf 9530015758) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277151) (lf 1153043558988234820) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1188963496369373188) (lf 963856091828633628) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 33538393350157) (lf 1117002671636545600) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302181903) (lf 846751500762972168) (lf 5302181903) (lf 5302181903)) (node (lf 8121032761) (lf 108863462883376) (lf 8121032761) (lf 8121032761))) (node (node (lf 10671546503) (lf 117657408766038) (lf 10671546503) (lf 10671546503)) (node (lf 417827) (lf 1135030259722092640) (lf 417827) (lf 417827)) (node (lf 12839492374438441861148) (lf 891787499184635912) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926621089889) (lf 8781695098869074690074) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 122606218043535) (lf 1026904285441196056) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819325083) (lf 1112519959374577678) (lf 12819325083) (lf 12819325083)) (node (lf 108203214755541699262988326) (lf 90167201529868) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3408183) (lf 8781541981979301953572) (lf 3408183) (lf 3408183))) (node (node (lf 125906229436549) (lf 1026930677478359080) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325151) (lf 999897534573559844) (lf 17114325151) (lf 17114325151)) (node (lf 140203773452463) (lf 7305649321597894688782) (lf 140203773452463) (lf 140203773452463)) (node (lf 3342701) (lf 9445804931310846591046) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 548869) (lf 3187075) (lf 548869) (lf 548869)) (node (lf 1384489) (lf 109962706419756) (lf 1384489) (lf 1384489)) (node (lf 141300197728417) (lf 16576643140) (lf 141300197728417) (lf 141300197728417)) (node (lf 2007267) (lf 1044913185855602702) (lf 2007267) (lf 2007267))) (node (node (lf 122891) (lf 1144006673993547816) (lf 122891) (lf 122891)) (node (lf 12819243183) (lf 1026937276695609428) (lf 12819243183) (lf 12819243183)) (node (lf 1745106) (lf 103363220307976) (lf 1745106) (lf 1745106)) (node (lf 70926889361469) (lf 15972810820) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 85232590957988797898440714) (lf 7822122132363240767512) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 516119) (lf 738665113665699848) (lf 516119) (lf 516119)) (node (lf 139652943757470) (lf 999877188910170124) (lf 139652943757470) (lf 139652943757470)) (node (lf 3547567) (lf 8781496943784004911136) (lf 3547567) (lf 3547567))) (node (node (lf 10625756967207516209176) (lf 900815593455075356) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 95509714830349899919622172) (lf 884787) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 66527500738601) (lf 130849266237452) (lf 66527500738601) (lf 66527500738601)) (node (lf 3260741) (lf 891809490490933296) (lf 3260741) (lf 3260741)))) (node (node (node (lf 872488965) (lf 116555749425219) (lf 872488965) (lf 872488965)) (node (lf 128104447402121) (lf 1008916279371497518) (lf 128104447402121) (lf 128104447402121)) (node (lf 1459221259480481796) (lf 1044943973187911750) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8121131093) (lf 122056126218266) (lf 8121131093) (lf 8121131093))) (node (node (lf 86871083442310) (lf 954865385248292922) (lf 86871083442310) (lf 86871083442310)) (node (lf 1450033) (lf 136352864600176) (lf 1450033) (lf 1450033)) (node (lf 8120967255) (lf 6493974564656153624584) (lf 8120967255) (lf 8120967255)) (node (lf 141304358985967) (lf 130857453863016) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 33537319477261) (lf 9150359763266782461976) (lf 33537319477261) (lf 33537319477261)) (node (lf 9076653869361316282518) (lf 87964353036300) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1859683) (lf 17180917772) (lf 1859683) (lf 1859683)) (node (lf 3293455) (lf 1071944679627128864) (lf 3293455) (lf 3293455))) (node (node (lf 8265006124671624773784) (lf 9150593952646429409308) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139100905971885) (lf 87965494042656) (lf 139100905971885) (lf 139100905971885)) (node (lf 1117020816129196200) (lf 1153043558988234764) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3162451) (lf 1044943972181000260) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4765048839) (lf 83572548304920) (lf 4765048839) (lf 4765048839)) (node (lf 8560118009301034107016) (lf 900825491073138746) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13490512009) (lf 1153049056546578536) (lf 13490512009) (lf 13490512009)) (node (lf 2023543) (lf 96768029491236) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 125357748519012) (lf 14161207443) (lf 14161207443)) (node (lf 97318524526761) (lf 1144030862041284692) (lf 97318524526761) (lf 97318524526761)) (node (lf 8255168603) (lf 792708307382304776) (lf 8255168603) (lf 8255168603)) (node (lf 70927023808625) (lf 846761396904886298) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 86441664369572614550798358) (lf 954846691403137048) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953526425) (lf 12013371404) (lf 12953526425) (lf 12953526425)) (node (lf 134155989721314) (lf 999887084514967564) (lf 134155989721314) (lf 134155989721314)) (node (lf 3359023) (lf 8781442902787499622436) (lf 3359023) (lf 3359023))) (node (node (lf 88255274414894044026257412) (lf 1008916278297755678) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228243487) (lf 792723697793630244) (lf 4228243487) (lf 4228243487)) (node (lf 13429788193594314358828) (lf 127552879132686) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3391845) (lf 130849266565188) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1188972293469052932) (lf 85771571560476) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 59927477723173) (lf 954868681635692608) (lf 59927477723173) (lf 59927477723173)) (node (lf 12322920488879339913230) (lf 999873890375270408) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 141303956185273) (lf 11812044848) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 18143619768329) (lf 123154966904928) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466531) (lf 9372081019704308629600) (lf 1466531) (lf 1466531)) (node (lf 69825498701911) (lf 74774039199752) (lf 69825498701911) (lf 69825498701911)) (node (lf 116061638510497148659695712) (lf 7305649331493499338784) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 8191210140077751713934) (lf 9298275989428408090648) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738222026805) (lf 16577200160) (lf 35738222026805) (lf 35738222026805)) (node (lf 131407277777063) (lf 891809487940616204) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359035) (lf 1153011673151012900) (lf 3359035) (lf 3359035))) (node (node (lf 8412526037914533249156) (lf 7896161319033439420456) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 70922862567457) (lf 891811144321777712) (lf 70922862567457) (lf 70922862567457)) (node (lf 139654017630382) (lf 738668411462385678) (lf 139654017630382) (lf 139654017630382)) (node (lf 3285391) (lf 127550597431388) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548871) (lf 3416479) (lf 548871) (lf 548871)) (node (lf 31338833158153) (lf 8412670155297269645356) (lf 31338833158153) (lf 31338833158153)) (node (lf 141300197630113) (lf 127555362160708) (lf 141300197630113) (lf 141300197630113)) (node (lf 2023651) (lf 8560289127390813863950) (lf 2023651) (lf 2023651))) (node (node (lf 1206988891270258698) (lf 1008900884195442732) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 131403519221927) (lf 117661166862422) (lf 131403519221927) (lf 131403519221927)) (node (lf 6376054867) (lf 122054918258696) (lf 6376054867) (lf 6376054867)) (node (lf 68726792364093) (lf 130855172161606) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 837756402579759250) (lf 9297861658262689251352) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515687) (lf 98415418048520) (lf 1515687) (lf 1515687)) (node (lf 53332690051105) (lf 10334978060) (lf 53332690051105) (lf 53332690051105)) (node (lf 3227913) (lf 1044923081460056096) (lf 3227913) (lf 3227913))) (node (node (lf 106113677910169) (lf 7084360458003596869660) (lf 106113677910169) (lf 106113677910169)) (node (lf 139101174472891) (lf 15973376110) (lf 139101174472891) (lf 139101174472891)) (node (lf 13282196226605860044840) (lf 1044943972181000204) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3211591) (lf 1071953475720151088) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630618117) (lf 138546787516483) (lf 4630618117) (lf 4630618117)) (node (lf 101716168319113) (lf 1117002670428586030) (lf 101716168319113) (lf 101716168319113)) (node (lf 12027664488512300269574) (lf 127550328897587) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7852564533) (lf 140747824168986) (lf 7852564533) (lf 7852564533))) (node (node (lf 88520417992841) (lf 109964048859200) (lf 88520417992841) (lf 88520417992841)) (node (lf 35737416622121) (lf 1144050658216755320) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510256153) (lf 720650714417987592) (lf 6510256153) (lf 6510256153)) (node (lf 140204578824415) (lf 140753461313646) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 103914654638235) (lf 8264979098121896673304) (lf 103914654638235) (lf 103914654638235)) (node (lf 8120639541) (lf 135801497583628) (lf 8120639541) (lf 8120639541)) (node (lf 15504007331) (lf 891797393312530444) (lf 15504007331) (lf 15504007331)) (node (lf 3277083) (lf 1044923081728786464) (lf 3277083) (lf 3277083))) (node (node (lf 2617548835) (lf 1134992876326748188) (lf 2617548835) (lf 2617548835)) (node (lf 9298023808194401697964) (lf 1112497970349654048) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8255299691) (lf 130849266565132) (lf 8255299691) (lf 8255299691)) (node (lf 3178845) (lf 122052099670084) (lf 3178845) (lf 3178845)))) (node (node (node (lf 13355786375) (lf 756690508969213980) (lf 13355786375) (lf 13355786375)) (node (lf 11678351522) (lf 1144024268998164538) (lf 11678351522) (lf 11678351522)) (node (lf 647235) (lf 140754065293420) (lf 647235) (lf 647235)) (node (lf 974935) (lf 11006607396) (lf 974935) (lf 974935))) (node (node (lf 2080579607) (lf 963886878154211412) (lf 2080579607) (lf 2080579607)) (node (lf 7084346957107568115856) (lf 9371954913417183887446) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 51133398294557) (lf 846751502910849032) (lf 51133398294557) (lf 51133398294557)) (node (lf 70927023743041) (lf 1044919782925172762) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 122606352326807) (lf 8265105198911463276568) (lf 122606352326807) (lf 122606352326807)) (node (lf 16711622809) (lf 9529876494) (lf 16711622809) (lf 16711622809)) (node (lf 134155989721252) (lf 1153009474127265804) (lf 134155989721252) (lf 134155989721252)) (node (lf 3244337) (lf 846766897147379748) (lf 3244337) (lf 3244337))) (node (node (lf 125905424130211) (lf 8412724190796216795166) (lf 125905424130211) (lf 125905424130211)) (node (lf 12953575599) (lf 90164517298212) (lf 12953575599) (lf 12953575599)) (node (lf 69826438324327) (lf 6051225688587089690638) (lf 69826438324327) (lf 69826438324327)) (node (lf 3457383) (lf 108858899660870) (lf 3457383) (lf 3457383)))) (node (node (node (lf 92919001325701) (lf 963857191340261406) (lf 92919001325701) (lf 92919001325701)) (node (lf 12685025453) (lf 1008911877164236864) (lf 12685025453) (lf 12685025453)) (node (lf 15101141137) (lf 1152996279987568648) (lf 15101141137) (lf 15101141137)) (node (lf 1121531563521933496) (lf 108864268189756) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88520954929289) (lf 125353990160484) (lf 88520954929289) (lf 88520954929289)) (node (lf 11363716799950966136882) (lf 1135043453861691504) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 69825364418591) (lf 999873891315466248) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224751841) (lf 738678307067035680) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 53328528793629) (lf 8264852999531353325596) (lf 53328528793629) (lf 53328528793629)) (node (lf 33539064504365) (lf 11811577904) (lf 33539064504365) (lf 33539064504365)) (node (lf 9076870068535266394278) (lf 96764271394828) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522875) (lf 9445777891021384646692) (lf 3522875) (lf 3522875))) (node (node (lf 3154452519) (lf 8265105207707556298792) (lf 3154452519) (lf 3154452519)) (node (lf 96718788228421268288241696) (lf 1112511165563125808) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 62129856946225) (lf 8191147080333092323342) (lf 62129856946225) (lf 62129856946225)) (node (lf 3482023) (lf 140746079174748) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (node (lf 89464347826477860678582308) (lf 9150593961442522431532) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 9445602264933595480224) (lf 135805658841156) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 2056371) (lf 9445804900524521013262) (lf 2056371) (lf 2056371))) (node (node (lf 9961593097067773902854) (lf 1116987275252531244) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11745419407) (lf 1135030264822464608) (lf 11745419407) (lf 11745419407)) (node (lf 122609976631495) (lf 140746616209416) (lf 122609976631495) (lf 122609976631495)) (node (lf 140754468946164) (lf 884828) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 102265185853586) (lf 8264852997332330070040) (lf 102265185853586) (lf 102265185853586)) (node (lf 1466535) (lf 74774777397256) (lf 1466535) (lf 1466535)) (node (lf 6510321697) (lf 12616957964) (lf 6510321697) (lf 6510321697)) (node (lf 3244301) (lf 891800693324169248) (lf 3244301) (lf 3244301))) (node (node (lf 123705863938201) (lf 864776897878818844) (lf 123705863938201) (lf 123705863938201)) (node (lf 139100906021037) (lf 792718204798894106) (lf 139100906021037) (lf 139100906021037)) (node (lf 136904835915945) (lf 122052099670028) (lf 136904835915945) (lf 136904835915945)) (node (lf 3342663) (lf 891816085010546748) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1006706695) (lf 756688309945958424) (lf 1006706695) (lf 1006706695)) (node (lf 128105521225897) (lf 1008901981559586862) (lf 128105521225897) (lf 128105521225897)) (node (lf 127008023060679) (lf 135805658841180) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712114389) (lf 10737975328) (lf 16712114389) (lf 16712114389))) (node (node (lf 10805715087) (lf 1026926277821235264) (lf 10805715087) (lf 10805715087)) (node (lf 62125695672361) (lf 9150548947436481200212) (lf 62125695672361) (lf 62125695672361)) (node (lf 1549291054145634328) (lf 7305649318299359805448) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 9445881521099733975230) (lf 720660610022637594) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12617777309) (lf 9298023787849274884120) (lf 12617777309) (lf 12617777309)) (node (lf 3825541145) (lf 135802974158860) (lf 3825541145) (lf 3825541145)) (node (lf 59930430971973) (lf 1071941381091704844) (lf 59930430971973) (lf 59930430971973)) (node (lf 3244321) (lf 1153009474127888416) (lf 3244321) (lf 3244321))) (node (node (lf 1368227) (lf 9372080982320913285148) (lf 1368227) (lf 1368227)) (node (lf 9298023808193998979228) (lf 1044923081459916832) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 68727060930661) (lf 87970459942926) (lf 68727060930661) (lf 68727060930661)) (node (lf 3293533) (lf 140746079043652) (lf 3293533) (lf 3293533)))) (node (node (node (lf 13355901063) (lf 837755302262030364) (lf 13355901063) (lf 13355901063)) (node (lf 1417261) (lf 1008916280579457088) (lf 1417261) (lf 1417261)) (node (lf 876635) (lf 693629111150673928) (lf 876635) (lf 876635)) (node (lf 2023639) (lf 130852890460196) (lf 2023639) (lf 2023639))) (node (node (lf 10268893319) (lf 1117009265485086804) (lf 10268893319) (lf 10268893319)) (node (lf 864788446912512144) (lf 1026943867859796064) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 68725987057693) (lf 999873890375729160) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889590849) (lf 84669643849754) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 87421577519247) (lf 1008889886931681304) (lf 87421577519247) (lf 87421577519247)) (node (lf 94905178124558541550665754) (lf 1112479277443743758) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 61029942616103) (lf 891802890870751244) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391797) (lf 90167201792036) (lf 3391797) (lf 3391797))) (node (node (lf 125905692598437) (lf 7822257249148155150376) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819325087) (lf 90166127910948) (lf 12819325087) (lf 12819325087)) (node (lf 110621361578709332567834670) (lf 8781343811501069385742) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3195245) (lf 999907976175927366) (lf 3195245) (lf 3195245)))) (node (node (node (lf 110511187435657) (lf 1144001176435408926) (lf 110511187435657) (lf 110511187435657)) (node (lf 1433647) (lf 1116998268758130752) (lf 1433647) (lf 1433647)) (node (lf 102157552558725185994768402) (lf 6936615357632695353352) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8523833435) (lf 12617351228) (lf 8523833435) (lf 8523833435))) (node (node (lf 101165808427158) (lf 139647641436272) (lf 101165808427158) (lf 101165808427158)) (node (lf 846777897163571364) (lf 16576774195) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 105785658228184424395685918) (lf 1071931485487726600) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 1157564759124410560) (lf 7305703374689027883040) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 35736342732825) (lf 756690506821730332) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738221977645) (lf 2023492) (lf 35738221977645) (lf 35738221977645)) (node (lf 1908841) (lf 891816085010481164) (lf 1908841) (lf 1908841)) (node (lf 3375425) (lf 96763197816880) (lf 3375425) (lf 3375425))) (node (node (lf 11745435815) (lf 1026913081534218280) (lf 11745435815) (lf 11745435815)) (node (lf 106115691323553) (lf 103366106251324) (lf 106115691323553) (lf 106115691323553)) (node (lf 70926084186217) (lf 78071500144654) (lf 70926084186217) (lf 70926084186217)) (node (lf 3473779) (lf 1071978764487721054) (lf 3473779) (lf 3473779)))))) (node (node (node (node (node (lf 90117) (lf 3424633) (lf 90117) (lf 90117)) (node (lf 15503581351) (lf 900825490133614636) (lf 15503581351) (lf 15503581351)) (node (lf 141300197728441) (lf 6174572595) (lf 141300197728441) (lf 141300197728441)) (node (lf 111830139851395718072385586) (lf 8191246159524894654478) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7379454317793767399558) (lf 92368641327144) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 91277957943850287122137102) (lf 9372081002112122585152) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6241820741) (lf 87970057289736) (lf 6241820741) (lf 6241820741)) (node (lf 2072701) (lf 14898937924) (lf 2072701) (lf 2072701))) (node (node (lf 32437673631771) (lf 6346382606463792283672) (lf 32437673631771) (lf 32437673631771)) (node (lf 466983) (lf 9127223304) (lf 466983) (lf 466983)) (node (lf 123160269340830) (lf 78069889089548) (lf 123160269340830) (lf 123160269340830)) (node (lf 3227907) (lf 846764695439769632) (lf 3227907) (lf 3227907))) (node (node (lf 10625756950164884652056) (lf 8264916049926136627228) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 33538661785629) (lf 14899634270) (lf 33538661785629) (lf 33538661785629)) (node (lf 62129454243881) (lf 122052099473420) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178821) (lf 891809489417191472) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335443) (lf 136349106503747) (lf 1335443) (lf 1335443)) (node (lf 128104447402149) (lf 900822191732899886) (lf 128104447402149) (lf 128104447402149)) (node (lf 680003) (lf 108859637858374) (lf 680003) (lf 680003)) (node (lf 2007157) (lf 10335322138) (lf 2007157) (lf 2007157))) (node (node (lf 96217938927759) (lf 95667176210478) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403384938639) (lf 1135032463845720164) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510272597) (lf 693629116653715464) (lf 6510272597) (lf 6510272597)) (node (lf 70927023726687) (lf 130856782774366) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 33537051025421) (lf 900814493674995736) (lf 33537051025421) (lf 33537051025421)) (node (lf 1368215) (lf 2023436) (lf 1368215) (lf 1368215)) (node (lf 141302345490593) (lf 15570108428) (lf 141302345490593) (lf 141302345490593)) (node (lf 3211535) (lf 999887084515459104) (lf 3211535) (lf 3211535))) (node (node (lf 123708011454617) (lf 8265096193911231774748) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557073053) (lf 738678303241830432) (lf 106115557073053) (lf 106115557073053)) (node (lf 1117020816129425608) (lf 1044957166320730124) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3293515) (lf 1071960072789917756) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2617368583) (lf 963853892805378072) (lf 2617368583) (lf 2617368583)) (node (lf 8560081976655523119240) (lf 900825490670485556) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 126457260597382) (lf 1112519965414375528) (lf 126457260597382) (lf 126457260597382)) (node (lf 16443547861) (lf 10738303008) (lf 16443547861) (lf 16443547861))) (node (node (lf 11879587985) (lf 116561655496788) (lf 11879587985) (lf 11879587985)) (node (lf 11216124835161333678124) (lf 9150611997831264501844) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8255152219) (lf 8781388844198808289288) (lf 8255152219) (lf 8255152219)) (node (lf 70927023841393) (lf 792718202986954778) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 52228882915343) (lf 1135017067461705752) (lf 52228882915343) (lf 52228882915343)) (node (lf 12416622745) (lf 135804584968204) (lf 12416622745) (lf 12416622745)) (node (lf 107598678076773038304280612) (lf 87965493886988) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309861) (lf 792723700545093668) (lf 3309861) (lf 3309861))) (node (node (lf 88255274414894044227608610) (lf 900825489194090526) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523358271) (lf 1071944679626792992) (lf 8523358271) (lf 8523358271)) (node (lf 13429734148749317144620) (lf 108861181181966) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3293535) (lf 127550597431364) (lf 3293535) (lf 3293535)))) (node (node (node (lf 1188972292462395396) (lf 1008892088102420508) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 59927477755949) (lf 1135017070146060352) (lf 59927477755949) (lf 59927477755949)) (node (lf 7449862223) (lf 74771354189832) (lf 7449862223) (lf 7449862223)) (node (lf 113643749955258445950943288) (lf 11811913776) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429708439) (lf 1117010364996714582) (lf 14429708439) (lf 14429708439)) (node (lf 417811) (lf 1144037459111051360) (lf 417811) (lf 417811)) (node (lf 12839492372788973043740) (lf 891787500258377736) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70926621089857) (lf 6493992592248802672672) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 122608365592719) (lf 1116976278525575192) (lf 122608365592719) (lf 122608365592719)) (node (lf 16845856923) (lf 10737836064) (lf 16845856923) (lf 16845856923)) (node (lf 131407277777123) (lf 1153011673150554124) (lf 131407277777123) (lf 131407277777123)) (node (lf 3424567) (lf 999889283538714660) (lf 3424567) (lf 3424567))) (node (node (lf 6641602578041397330052) (lf 109962437984296) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1581121) (lf 1112511164757819428) (lf 1581121) (lf 1581121)) (node (lf 17047609574) (lf 738668410388643854) (lf 17047609574) (lf 17047609574)) (node (lf 3211631) (lf 1044957166320730204) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 90119) (lf 3219847) (lf 90119) (lf 90119)) (node (lf 26940786663433) (lf 1135017068803883052) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115288670369) (lf 122057803939908) (lf 106115288670369) (lf 106115288670369)) (node (lf 2007251) (lf 78072574083086) (lf 2007251) (lf 2007251))) (node (node (lf 221195) (lf 864785696119324716) (lf 221195) (lf 221195)) (node (lf 11879702671) (lf 116561655234644) (lf 11879702671) (lf 11879702671)) (node (lf 16376307922) (lf 9127362568) (lf 16376307922) (lf 16376307922)) (node (lf 68727329366109) (lf 17180917828) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 87421711769747) (lf 8264843990133075312664) (lf 87421711769747) (lf 87421711769747)) (node (lf 93696104730989123072213014) (lf 1112479277041090568) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1843297) (lf 1044913185854963724) (lf 1843297) (lf 1843297)) (node (lf 3383707) (lf 891800691847757856) (lf 3383707) (lf 3383707))) (node (node (lf 88521357631641) (lf 7822203199355556839452) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115557187765) (lf 1466476) (lf 106115557187765) (lf 106115557187765)) (node (lf 66528037642281) (lf 140746078846988) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293509) (lf 999895880608481328) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483101701) (lf 117655261069323) (lf 2483101701) (lf 2483101701)) (node (lf 101716705222821) (lf 1026930677881012270) (lf 101716705222821) (lf 101716705222821)) (node (lf 11953940565910645915652) (lf 1112516664597741638) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8121131061) (lf 127553684439066) (lf 8121131061) (lf 8121131061))) (node (node (lf 95667176464518) (lf 1008908580776837178) (lf 95667176464518) (lf 95667176464518)) (node (lf 26941189365801) (lf 138551887888496) (lf 26941189365801) (lf 26941189365801)) (node (lf 6510272537) (lf 6936696422425988169736) (lf 6510272537) (lf 6510272537)) (node (lf 141304358887647) (lf 140753058660456) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 51129505521677) (lf 900815593186639896) (lf 51129505521677) (lf 51129505521677)) (node (lf 1515577) (lf 98417028366348) (lf 1515577) (lf 1515577)) (node (lf 6913040483) (lf 720660604922314764) (lf 6913040483) (lf 6913040483)) (node (lf 3326223) (lf 1153009474127757344) (lf 3326223) (lf 3326223))) (node (node (lf 8265006124671624773776) (lf 9298167905236374257692) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 139100905971869) (lf 98417028661280) (lf 139100905971869) (lf 139100905971869)) (node (lf 1117020815994978472) (lf 127550597431308) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3211609) (lf 108858899480644) (lf 3211609) (lf 3211609)))) (node (node (node (lf 9597689991) (lf 1116976280136253464) (lf 9597689991) (lf 9597689991)) (node (lf 11745468579) (lf 9150449853951027707962) (lf 11745468579) (lf 11745468579)) (node (lf 128106595147913) (lf 1153057309863182440) (lf 128106595147913) (lf 128106595147913)) (node (lf 991351) (lf 103365099356196) (lf 991351) (lf 991351))) (node (node (lf 14161240211) (lf 13422952560) (lf 14161240211) (lf 14161240211)) (node (lf 106114751783081) (lf 9372081013107238862932) (lf 106114751783081) (lf 106114751783081)) (node (lf 6376087579) (lf 8560081958509419560968) (lf 6376087579) (lf 6376087579)) (node (lf 70927023808609) (lf 8781496940485470027802) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 88521357615247) (lf 9150539907251877609496) (lf 88521357615247) (lf 88521357615247)) (node (lf 16711688377) (lf 16576774156) (lf 16711688377) (lf 16711688377)) (node (lf 127558718603428) (lf 1044923081459761164) (lf 127558718603428) (lf 127558718603428)) (node (lf 3522863) (lf 846766894463025188) (lf 3522863) (lf 3522863))) (node (node (lf 88255274414894044227608580) (lf 109961766895646) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8523341871) (lf 792723702357032996) (lf 8523341871) (lf 8523341871)) (node (lf 1957999) (lf 9530343438) (lf 1957999) (lf 1957999)) (node (lf 3457381) (lf 140746079174724) (lf 3457381) (lf 3457381)))) (node (node (node (lf 92919001325703) (lf 1116978479159509020) (lf 92919001325703) (lf 92919001325703)) (node (lf 59926403915789) (lf 9298113881832055013440) (lf 59926403915789) (lf 59926403915789)) (node (lf 1843401) (lf 1044909887320064008) (lf 1843401) (lf 1843401)) (node (lf 1153058410315284712) (lf 130853695766576) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1677910025) (lf 1117015862554853472) (lf 1677910025) (lf 1677910025)) (node (lf 1466515) (lf 1117018059967430756) (lf 1466515) (lf 1466515)) (node (lf 53332690001951) (lf 1071931485487595528) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304359002361) (lf 738678305993293856) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1318945) (lf 9372062965723380514840) (lf 1318945) (lf 1318945)) (node (lf 35738222026797) (lf 11006271524) (lf 35738222026797) (lf 35738222026797)) (node (lf 128108608413863) (lf 96763197653004) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391803) (lf 999889284478255140) (lf 3391803) (lf 3391803))) (node (node (lf 8412526040113556504708) (lf 8265096200508301541416) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35737953509409) (lf 1112497971423395888) (lf 35737953509409) (lf 35737953509409)) (node (lf 139654017630382) (lf 8781388847497343172622) (lf 139654017630382) (lf 139654017630382)) (node (lf 3309935) (lf 1071984262045827164) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 286739) (lf 3441021) (lf 286739) (lf 286739)) (node (lf 57727112224777) (lf 9150539918246993887276) (lf 57727112224777) (lf 57727112224777)) (node (lf 7121298999747529801888) (lf 127551335628868) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 2023635) (lf 8781650056275731136526) (lf 2023635) (lf 2023635))) (node (node (lf 9887652997285959254020) (lf 1026915282704957484) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 105015240155279) (lf 1135024767264325718) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839151175) (lf 127552476479496) (lf 5839151175) (lf 5839151175)) (node (lf 114852675792889672658288700) (lf 140750776959046) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86871888846994) (lf 7084261376612771282968) (lf 86871888846994) (lf 86871888846994)) (node (lf 1515671) (lf 74774777200648) (lf 1515671) (lf 1515671)) (node (lf 8657838175) (lf 10737680396) (lf 8657838175) (lf 8657838175)) (node (lf 3326217) (lf 87968178536480) (lf 3326217) (lf 3326217))) (node (node (lf 123705863954585) (lf 7084387479601361141788) (lf 123705863954585) (lf 123705863954585)) (node (lf 103916399665325) (lf 15972884590) (lf 103916399665325) (lf 103916399665325)) (node (lf 13282196226605860028456) (lf 108858899480588) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3227975) (lf 8560289146082511536176) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630814725) (lf 1135043453861691459) (lf 4630814725) (lf 4630814725)) (node (lf 128105521160357) (lf 1135017068938100782) (lf 128105521160357) (lf 128105521160357)) (node (lf 12027736546106338197510) (lf 127551335628892) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7852433461) (lf 90170691190816) (lf 7852433461) (lf 7852433461))) (node (node (lf 97316511015049) (lf 954868683783176256) (lf 97316511015049) (lf 97316511015049)) (node (lf 62125695688745) (lf 1144052857240010876) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120868889) (lf 6493992579054663139336) (lf 8120868889) (lf 8120868889)) (node (lf 140203773386943) (lf 6051252716781923729434) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10738704538) (lf 900825488791437336) (lf 10738704538) (lf 10738704538)) (node (lf 4362543145) (lf 12013043724) (lf 4362543145) (lf 4362543145)) (node (lf 126459139874978) (lf 84668569567244) (lf 126459139874978) (lf 126459139874978)) (node (lf 3440927) (lf 8781695102167609573408) (lf 3440927) (lf 3440927))) (node (node (lf 11208532131) (lf 1144000075715706908) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808194401697948) (lf 87967104655392) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 68727060930667) (lf 140746079174668) (lf 68727060930667) (lf 68727060930667)) (node (lf 3195229) (lf 127550328897604) (lf 3195229) (lf 3195229)))) (node (node (node (lf 10134610055) (lf 774704907478728732) (lf 10134610055) (lf 10134610055)) (node (lf 12483674284) (lf 9150539925943575281722) (lf 12483674284) (lf 12483674284)) (node (lf 745551) (lf 1153052358504087662) (lf 745551) (lf 745551)) (node (lf 2040055) (lf 122056797306916) (lf 2040055) (lf 2040055))) (node (node (lf 5838725143) (lf 1008922874427998292) (lf 5838725143) (lf 5838725143)) (node (lf 864788446912544936) (lf 1026938370301657174) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 68725718605853) (lf 8781496930589865377800) (lf 68725718605853) (lf 68725718605853)) (node (lf 70927023611969) (lf 84669643653146) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 105014166282383) (lf 963853890657894424) (lf 105014166282383) (lf 105014166282383)) (node (lf 1531963) (lf 9530433550) (lf 1531963) (lf 1531963)) (node (lf 1892455) (lf 792723697592205324) (lf 1892455) (lf 1892455)) (node (lf 3309873) (lf 8781496945983028166692) (lf 3309873) (lf 3309873))) (node (node (lf 125906229436579) (lf 900814494748737576) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953575583) (lf 98417297096740) (lf 12953575583) (lf 12953575583)) (node (lf 61030076833839) (lf 6493947546356924235790) (lf 61030076833839) (lf 61030076833839)) (node (lf 3539303) (lf 1071965570348056646) (lf 3539303) (lf 3539303)))) (node (node (node (lf 110511187370117) (lf 1008893187614048286) (lf 110511187370117) (lf 110511187370117)) (node (lf 12684992677) (lf 9150593972437638709312) (lf 12684992677) (lf 12684992677)) (node (lf 15034024080) (lf 78074452492296) (lf 15034024080) (lf 15034024080)) (node (lf 1153058410315186360) (lf 12617220156) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 101715631349897) (lf 1117018061578109028) (lf 101715631349897) (lf 101715631349897)) (node (lf 103916265447589) (lf 1144050653250650224) (lf 103916265447589) (lf 103916265447589)) (node (lf 105785658228184424664186958) (lf 8781650052977196253192) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224751809) (lf 8781388857392947822624) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 35736342749209) (lf 6420223628153316507676) (lf 35736342749209) (lf 35736342749209)) (node (lf 33539064504349) (lf 12013928496) (lf 33539064504349) (lf 33539064504349)) (node (lf 9076843046387410583718) (lf 1071953475719790604) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277117) (lf 846773491532791856) (lf 3277117) (lf 3277117))) (node (node (lf 6912548903) (lf 9150548923247225389096) (lf 6912548903) (lf 6912548903)) (node (lf 96718788228421268288176160) (lf 1112516663121346608) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 70926084202601) (lf 846754801445732366) (lf 70926084202601) (lf 70926084202601)) (node (lf 3539313) (lf 1153052355081388124) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (node (lf 89464347826474012186542088) (lf 9298167914032467279916) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 9445602264933327044768) (lf 140749501890628) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1859795) (lf 87971265249306) (lf 1859795) (lf 1859795))) (node (node (lf 9961593105863866925062) (lf 1135001673762045996) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16040452263) (lf 1144037464077221984) (lf 16040452263) (lf 16040452263)) (node (lf 122609976533143) (lf 5903651732698609958920) (lf 122609976533143) (lf 122609976533143)) (node (lf 140754468946108) (lf 15972810844) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 1286173) (lf 9297870665461944008728) (lf 1286173) (lf 1286173)) (node (lf 1466519) (lf 135798813589512) (lf 1466519) (lf 1466519)) (node (lf 70925010313249) (lf 557068) (lf 70925010313249) (lf 70925010313249)) (node (lf 3260685) (lf 8560181050895361425440) (lf 3260685) (lf 3260685))) (node (node (lf 106113677893777) (lf 9150449837458353291292) (lf 106113677893777) (lf 106113677893777)) (node (lf 139100906021021) (lf 135800021352474) (lf 139100906021021) (lf 139100906021021)) (node (lf 128108608430249) (lf 127550328897548) (lf 128108608430249) (lf 128108608430249)) (node (lf 3162443) (lf 103360267583548) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1543577607) (lf 774702708455473176) (lf 1543577607) (lf 1543577607)) (node (lf 128104984289417) (lf 9150593962542034059310) (lf 128104984289417) (lf 128104984289417)) (node (lf 127007083520135) (lf 122057804054622) (lf 127007083520135) (lf 127007083520135)) (node (lf 16712114357) (lf 108862389141536) (lf 16712114357) (lf 16712114357))) (node (node (lf 11879456911) (lf 105562780860480) (lf 11879456911) (lf 11879456911)) (node (lf 62126769446957) (lf 8412724220483030745172) (lf 62126769446957) (lf 62126769446957)) (node (lf 12691900407449786155032) (lf 738665111853760520) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 9445881518900173848766) (lf 6493992588950267789338) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1302559) (lf 954873082366558232) (lf 1302559) (lf 1302559)) (node (lf 8120639529) (lf 6174433292) (lf 8120639529) (lf 8120639529)) (node (lf 59930430971941) (lf 1153006175592333324) (lf 59930430971941) (lf 59930430971941)) (node (lf 3277089) (lf 9445804910420125663264) (lf 3277089) (lf 3277089))) (node (node (lf 1859747) (lf 900812295054360606) (lf 1859747) (lf 1859747)) (node (lf 1564735) (lf 1044923082466983968) (lf 1564735) (lf 1564735)) (node (lf 62129722662957) (lf 90169483231246) (lf 62129722662957) (lf 62129722662957)) (node (lf 3342685) (lf 1044957166320730180) (lf 3342685) (lf 3342685)))) (node (node (node (lf 13356032135) (lf 864776900026302492) (lf 13356032135) (lf 13356032135)) (node (lf 33538393350181) (lf 1026930679088971840) (lf 33538393350181) (lf 33538393350181)) (node (lf 12175328519692063621130) (lf 720650709317550088) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2039929) (lf 140748495257636) (lf 2039929) (lf 2039929))) (node (node (lf 14429659287) (lf 1135023663994601556) (lf 14429659287) (lf 14429659287)) (node (lf 864788446778294416) (lf 9298185957018279116896) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 68725718556701) (lf 1044909887320522760) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889525345) (lf 1071941381092245530) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 105014032031887) (lf 9150593950447406153752) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819341499) (lf 98415820898318) (lf 12819341499) (lf 12819341499)) (node (lf 61029808365639) (lf 90166127788044) (lf 61029808365639) (lf 61029808365639)) (node (lf 3424565) (lf 1153011673150816292) (lf 3424565) (lf 3424565))) (node (node (lf 125906229469349) (lf 900825489865179176) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325179) (lf 98417297293348) (lf 17114325179) (lf 17114325179)) (node (lf 110620845065368920025317422) (lf 6051252710184853962766) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3244397) (lf 8781695123058330501190) (lf 3244397) (lf 3244397)))) (node (node (node (lf 110512261243017) (lf 109962438246440) (lf 110512261243017) (lf 110512261243017)) (node (lf 61026184060967) (lf 1135012667536048192) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430150867) (lf 639585920051429384) (lf 14430150867) (lf 14430150867)) (node (lf 8523833403) (lf 130854501072956) (lf 8523833403) (lf 8523833403))) (node (node (lf 101165338640520) (lf 1135043455203901560) (lf 101165338640520) (lf 101165338640520)) (node (lf 9002857885867424759972) (lf 74770213339144) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 140202833862871) (lf 9445804897225986129928) (lf 140202833862871) (lf 140202833862871)) (node (lf 1157564759124213952) (lf 792721501521838112) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 53328528777241) (lf 6641602571436743295004) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738221977629) (lf 13288128563) (lf 35738221977629) (lf 35738221977629)) (node (lf 62129454243941) (lf 103360267517964) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408193) (lf 999895880608284720) (lf 3408193) (lf 3408193))) (node (node (lf 15503532199) (lf 900815594528817196) (lf 15503532199) (lf 15503532199)) (node (lf 141300197744817) (lf 135802303250492) (lf 141300197744817) (lf 141300197744817)) (node (lf 62129722695729) (lf 1044913185855406094) (lf 62129722695729) (lf 62129722695729)) (node (lf 3539315) (lf 9445804944504986124382) (lf 3539315) (lf 3539315)))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (node (lf 15503515783) (lf 864785693971841068) (lf 15503515783) (lf 15503515783)) (node (lf 106115557105825) (lf 12013240388) (lf 106115557105825) (lf 106115557105825)) (node (lf 2023669) (lf 9445624756539425865742) (lf 2023669) (lf 2023669))) (node (node (lf 7379454317793767399556) (lf 1116985076229275688) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11142328850567594819598) (lf 963886881912307796) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7852433477) (lf 90169080578056) (lf 7852433477) (lf 7852433477)) (node (lf 70926889492573) (lf 15570108484) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 85232590831888008332066826) (lf 7084252369413516525592) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 466967) (lf 738665109102297096) (lf 466967) (lf 466967)) (node (lf 139653010940062) (lf 891790796242665484) (lf 139653010940062) (lf 139653010940062)) (node (lf 3252619) (lf 846764697050382368) (lf 3252619) (lf 3252619))) (node (node (lf 10625756967207516225564) (lf 9297933718055750565916) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723570810925) (lf 15570231400) (lf 68723570810925) (lf 68723570810925)) (node (lf 66528037642341) (lf 127550328700940) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195205) (lf 8191246178216592326704) (lf 3195205) (lf 3195205)))) (node (node (node (lf 89070240841860) (lf 1008889885857701912) (lf 89070240841860) (lf 89070240841860)) (node (lf 97318121824393) (lf 900825490267832366) (lf 97318121824393) (lf 97318121824393)) (node (lf 1459221260487139394) (lf 135802974339142) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 8389599349) (lf 108861986488346) (lf 8389599349) (lf 8389599349))) (node (node (lf 96217938911367) (lf 109963243552820) (lf 96217938911367) (lf 96217938911367)) (node (lf 131404458745999) (lf 126457259884646) (lf 131404458745999) (lf 131404458745999)) (node (lf 8120885333) (lf 9445426594857286320136) (lf 8120885333) (lf 8120885333)) (node (lf 115457138711704186634747966) (lf 140752387571806) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 51129237069837) (lf 7822194189957278826520) (lf 51129237069837) (lf 51129237069837)) (node (lf 2023591) (lf 98416625664012) (lf 2023591) (lf 2023591)) (node (lf 17248821409) (lf 884748) (lf 17248821409) (lf 17248821409)) (node (lf 3244303) (lf 1044923081460252704) (lf 3244303) (lf 3244303))) (node (node (lf 7084274890716363292816) (lf 9298113862040845713436) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 139101174472877) (lf 738678307805233184) (lf 139101174472877) (lf 139101174472877)) (node (lf 1117020816129425576) (lf 122053039210508) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3342667) (lf 108857825738820) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4764852231) (lf 1008889889079164952) (lf 4764852231) (lf 4764852231)) (node (lf 8560118005452542083208) (lf 109963243290676) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 126458200121478) (lf 1153049056546455603) (lf 126458200121478) (lf 126458200121478)) (node (lf 16443547829) (lf 130852622024736) (lf 16443547829) (lf 16443547829))) (node (node (lf 792721505079378056) (lf 117661167124566) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 11216124835161333678120) (lf 1035944470044786772) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 6241869851) (lf 9445471630853560107016) (lf 6241869851) (lf 6241869851)) (node (lf 70927023841377) (lf 8560081968405024210970) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 52228882882575) (lf 7896161310237346398232) (lf 52228882882575) (lf 52228882882575)) (node (lf 16711622837) (lf 127555362160652) (lf 16711622837) (lf 16711622837)) (node (lf 128108474425509) (lf 891800691847462924) (lf 128108474425509) (lf 128108474425509)) (node (lf 3375401) (lf 8191147092427720228900) (lf 3375401) (lf 3375401))) (node (node (lf 88255274378863047984037892) (lf 8265006123018195828766) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228341791) (lf 1071944680231256096) (lf 4228341791) (lf 4228341791)) (node (lf 13429788193594314407980) (lf 9530212366) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3318163) (lf 1071984262045827140) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740061028098481635332) (lf 1026906486611935260) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59926672416781) (lf 1144024269400817728) (lf 59926672416781) (lf 59926672416781)) (node (lf 6375989263) (lf 891787497707765768) (lf 6375989263) (lf 6375989263)) (node (lf 141303956283625) (lf 122057602613296) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429642887) (lf 1144031962760986710) (lf 14429642887) (lf 14429642887)) (node (lf 1482931) (lf 9298276029010826690656) (lf 1482931) (lf 1482931)) (node (lf 12839492374438441811996) (lf 999873890375925768) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70926620958785) (lf 6936714450018637217824) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 7010483411371519295630) (lf 1134990677303492632) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9224227824150620029082) (lf 12013797408) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 128108608643271) (lf 846773490995822604) (lf 128108608643271) (lf 128108608643271)) (node (lf 3473719) (lf 90167201988644) (lf 3473719) (lf 3473719))) (node (node (lf 8412526040113757855906) (lf 1117002670025932840) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 35738221944865) (lf 1071955128611618852) (lf 35738221944865) (lf 35738221944865)) (node (lf 16040902830) (lf 8191093037137563779086) (lf 16040902830) (lf 16040902830)) (node (lf 3244399) (lf 122053039210588) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 155655) (lf 3375485) (lf 155655) (lf 155655)) (node (lf 26940786647049) (lf 1144024268058640428) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197695665) (lf 135804584968260) (lf 141300197695665) (lf 141300197695665)) (node (lf 2007219) (lf 1071934784022478862) (lf 2007219) (lf 2007219))) (node (node (lf 1206980094170578948) (lf 109962706681900) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16040468655) (lf 1117009269243183188) (lf 16040468655) (lf 16040468655)) (node (lf 1999061) (lf 108860778528776) (lf 1999061) (lf 1999061)) (node (lf 68727329366077) (lf 13288308806) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 102815008792731) (lf 8412417942723020161048) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515699) (lf 846775145363636232) (lf 1515699) (lf 1515699)) (node (lf 6510338141) (lf 78072573444108) (lf 6510338141) (lf 6510338141)) (node (lf 3178761) (lf 87967104794656) (lf 3178761) (lf 3178761))) (node (node (lf 106113677910173) (lf 783712104586002460) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557187757) (lf 974956) (lf 106115557187757) (lf 106115557187757)) (node (lf 13282160193960349040680) (lf 108857825738764) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3342661) (lf 1044931877553274928) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630585349) (lf 123152819290123) (lf 4630585349) (lf 4630585349)) (node (lf 97318121808009) (lf 1035937877135769646) (lf 97318121808009) (lf 97318121808009)) (node (lf 1630279) (lf 135802974470214) (lf 1630279) (lf 1630279)) (node (lf 8389566549) (lf 10335649818) (lf 8389566549) (lf 8389566549))) (node (node (lf 95668115996815) (lf 1116994971833925690) (lf 95668115996815) (lf 95668115996815)) (node (lf 35737416622125) (lf 139651399532656) (lf 35737416622125) (lf 35737416622125)) (node (lf 8120885273) (lf 720650711733633032) (lf 8120885273) (lf 8120885273)) (node (lf 141304358887615) (lf 15972810860) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 51131384602653) (lf 9150395792063801491480) (lf 51131384602653) (lf 51131384602653)) (node (lf 4362543157) (lf 87968916439052) (lf 4362543157) (lf 4362543157)) (node (lf 7181492323) (lf 846761396367736844) (lf 7181492323) (lf 7181492323)) (node (lf 3162395) (lf 999887085454999584) (lf 3162395) (lf 3162395))) (node (node (lf 8265006124671624741008) (lf 9371954881531346681884) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 139100905906333) (lf 87968916733984) (lf 139100905906333) (lf 139100905906333)) (node (lf 7449976939) (lf 1071984262045827084) (lf 7449976939) (lf 7449976939)) (node (lf 3227993) (lf 1071965570347876420) (lf 3227993) (lf 3227993)))) (node (node (node (lf 10134560903) (lf 1143997877900525592) (lf 10134560903) (lf 10134560903)) (node (lf 12550791341) (lf 109963645943866) (lf 12550791341) (lf 12550791341)) (node (lf 15638012041) (lf 130849266565171) (lf 15638012041) (lf 15638012041)) (node (lf 1040503) (lf 11006410788) (lf 1040503) (lf 1040503))) (node (node (lf 945853788618670227) (lf 136352864796792) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 106114751783057) (lf 1008923971792142422) (lf 106114751783057) (lf 106114751783057)) (node (lf 68725987057755) (lf 792708308456046600) (lf 68725987057755) (lf 68725987057755)) (node (lf 70927023808577) (lf 891797393312874522) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 122606352326811) (lf 9298113859841822457880) (lf 122606352326811) (lf 122606352326811)) (node (lf 12416524441) (lf 135805658841100) (lf 12416524441) (lf 12416524441)) (node (lf 1099005867797004452) (lf 87968178241548) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3178801) (lf 846766896073637924) (lf 3178801) (lf 3178801))) (node (node (lf 95119098552483) (lf 9150539910550412492830) (lf 95119098552483) (lf 95119098552483)) (node (lf 8523341855) (lf 846766893926080548) (lf 8523341855) (lf 8523341855)) (node (lf 69826572574823) (lf 130851414065166) (lf 69826572574823) (lf 69826572574823)) (node (lf 3359079) (lf 1153052355081388100) (lf 3359079) (lf 3359079)))) (node (node (node (lf 110511187370119) (lf 1134992877669023772) (lf 110511187370119) (lf 110511187370119)) (node (lf 59927477723149) (lf 9371900858127027437632) (lf 59927477723149) (lf 59927477723149)) (node (lf 1646737) (lf 74774038544392) (lf 1646737) (lf 1646737)) (node (lf 9445854497302812360888) (lf 140749300564016) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 2214797321) (lf 1135030261064368224) (lf 2214797321) (lf 2214797321)) (node (lf 1482805) (lf 1135032458745348196) (lf 1482805) (lf 1482805)) (node (lf 69825498701855) (lf 1152996279988224008) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304359002337) (lf 8191093047033168429088) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 18144022470681) (lf 9372080980121890029592) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738222026781) (lf 11006828580) (lf 35738222026781) (lf 35738222026781)) (node (lf 131407143297191) (lf 999895880608120844) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440955) (lf 8781650068370359042084) (lf 3440955) (lf 3440955))) (node (node (lf 8412526040113757855876) (lf 954855487496159272) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 70922862469153) (lf 135801497944112) (lf 70922862469153) (lf 70922862469153)) (node (lf 62129856946281) (lf 9445471634152094990350) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342703) (lf 1153049056546455644) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 548883) (lf 3539325) (lf 548883) (lf 548883)) (node (lf 31339370061833) (lf 9298113870836938735660) (lf 31339370061833) (lf 31339370061833)) (node (lf 9445602264933595545776) (lf 135805256138820) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 2056419) (lf 9445732842930482954254) (lf 2056419) (lf 2056419))) (node (node (lf 1171471) (lf 1035922481959714860) (lf 1171471) (lf 1171471)) (node (lf 131404458762415) (lf 123158725001312) (lf 131404458762415) (lf 131404458762415)) (node (lf 6376054855) (lf 9127690248) (lf 6376054855) (lf 6376054855)) (node (lf 141304224768189) (lf 14898937948) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 102265185861787) (lf 900806797093486616) (lf 102265185861787) (lf 102265185861787)) (node (lf 2023609) (lf 74772965122056) (lf 2023609) (lf 2023609)) (node (lf 6510338081) (lf 11006148620) (lf 6510338081) (lf 6510338081)) (node (lf 3178765) (lf 1071944679626932256) (lf 3178765) (lf 3178765))) (node (node (lf 123708011454623) (lf 900825489059872796) (lf 123708011454623) (lf 123708011454623)) (node (lf 139100906021045) (lf 16577839214) (lf 139100906021045) (lf 139100906021045)) (node (lf 128108608659625) (lf 1071965570347876364) (lf 128108608659625) (lf 128108608659625)) (node (lf 3260743) (lf 999895881548021808) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074084997) (lf 1144050653250650179) (lf 11074084997) (lf 11074084997)) (node (lf 128104447385737) (lf 1144024268192858158) (lf 128104447385737) (lf 128104447385737)) (node (lf 12027736550504384708614) (lf 135805256138844) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16980582645) (lf 96767761055776) (lf 16980582645) (lf 16980582645))) (node (node (lf 9731956873) (lf 963875883037933632) (lf 9731956873) (lf 9731956873)) (node (lf 62126769446959) (lf 8265105231896812109908) (lf 62126769446959) (lf 62126769446959)) (node (lf 8120967193) (lf 6936714436824497684488) (lf 8120967193) (lf 8120967193)) (node (lf 9445881521099734106334) (lf 6936696432321592819738) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 103364831715482) (lf 7822284261949826400280) (lf 103364831715482) (lf 103364831715482)) (node (lf 4362543129) (lf 16576446476) (lf 4362543129) (lf 4362543129)) (node (lf 1876069) (lf 999883785980035084) (lf 1876069) (lf 1876069)) (node (lf 3178785) (lf 9445777888822361391136) (lf 3178785) (lf 3178785))) (node (node (lf 1351843) (lf 9298275991627431346204) (lf 1351843) (lf 1351843)) (node (lf 9298023808194401632412) (lf 87968916930592) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 62129722712109) (lf 1153052355081388044) (lf 62129722712109) (lf 62129722712109)) (node (lf 3244381) (lf 7248511044) (lf 3244381) (lf 3244381)))) (node (node (node (lf 11208351879) (lf 783712106733486108) (lf 11208351879) (lf 11208351879)) (node (lf 12483657890) (lf 954873085050912832) (lf 12483657890) (lf 12483657890)) (node (lf 876623) (lf 1153057310265835630) (lf 876623) (lf 876623)) (node (lf 2089207) (lf 127554355527716) (lf 2089207) (lf 2089207))) (node (node (lf 10268893331) (lf 1026937272937513044) (lf 10268893331) (lf 10268893331)) (node (lf 797232803100295312) (lf 9150611998930776129622) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 68725987057749) (lf 891787497708224520) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889590897) (lf 1153006175592677402) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 122606352326799) (lf 9150548914451132366872) (lf 122606352326799) (lf 122606352326799)) (node (lf 11584834534455804051482) (lf 1112477078420455438) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 61029942616163) (lf 846766893925957644) (lf 61029942616163) (lf 61029942616163)) (node (lf 3326257) (lf 90166128050212) (lf 3326257) (lf 3326257))) (node (node (lf 99517413531813) (lf 900815594260381736) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114341567) (lf 90167939989540) (lf 17114341567) (lf 17114341567)) (node (lf 69826438291503) (lf 693632414114856974) (lf 69826438291503) (lf 69826438291503)) (node (lf 3309929) (lf 1153030364848685126) (lf 3309929) (lf 3309929)))) (node (node (node (lf 110512261111941) (lf 1116979578671136798) (lf 110512261111941) (lf 110512261111941)) (node (lf 103915728511141) (lf 9298167925027583557696) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728595) (lf 6051171642093026263048) (lf 1728595) (lf 1728595)) (node (lf 8523849851) (lf 122058407919676) (lf 8523849851) (lf 8523849851))) (node (node (lf 828750302635278472) (lf 136349106503792) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 134702591025317) (lf 1144052852273938544) (lf 134702591025317) (lf 134702591025317)) (node (lf 105784551419033653416149022) (lf 1044909887589253128) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141303956119745) (lf 9445471644047699640352) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 53328528793625) (lf 7084306414808068325404) (lf 53328528793625) (lf 53328528793625)) (node (lf 33539064438813) (lf 11812134960) (lf 33539064438813) (lf 33539064438813)) (node (lf 9076870068535266164902) (lf 1153018270220419084) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309885) (lf 846773494217146416) (lf 3309885) (lf 3309885))) (node (node (lf 6912598055) (lf 8412724196293774934056) (lf 6912598055) (lf 6912598055)) (node (lf 96718788228420168508112928) (lf 135801498075184) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 62129856913457) (lf 8191201123528620867598) (lf 62129856913457) (lf 62129856913457)) (node (lf 3359091) (lf 1044957166589247582) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1335429) (lf 3211649) (lf 1335429) (lf 1335429)) (node (lf 89464347826477860678582280) (lf 1135001672419770412) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 9445602263833815416992) (lf 140746079264836) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1859763) (lf 90170288537626) (lf 1859763) (lf 1859763))) (node (node (lf 9961593105864873598986) (lf 1144008873016803372) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12819226767) (lf 1035953272043389028) (lf 12819226767) (lf 12819226767)) (node (lf 1108007568553951382) (lf 6493947543058389352456) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139105000128700) (lf 17180917852) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 18143888236557) (lf 7822176175558769311768) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564839) (lf 1044933528968298504) (lf 1564839) (lf 1564839)) (node (lf 8657838113) (lf 13288128524) (lf 8657838113) (lf 8657838113)) (node (lf 3293453) (lf 891800694397911072) (lf 3293453) (lf 3293453))) (node (node (lf 123705863938193) (lf 9371810766343270563868) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115557138605) (lf 135800021549082) (lf 106115557138605) (lf 106115557138605)) (node (lf 136904835899593) (lf 7248510988) (lf 136904835899593) (lf 136904835899593)) (node (lf 3195211) (lf 1044938474622844988) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2617319431) (lf 864774701003046936) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160329) (lf 9298167915131978907694) (lf 128105521160329) (lf 128105521160329)) (node (lf 127008023044231) (lf 135804585082974) (lf 127008023044231) (lf 127008023044231)) (node (lf 16980549861) (lf 10738171936) (lf 16980549861) (lf 16980549861))) (node (node (lf 97317584773257) (lf 1116998270368809024) (lf 97317584773257) (lf 97317584773257)) (node (lf 62126769446953) (lf 1008922872280514644) (lf 62126769446953) (lf 62126769446953)) (node (lf 1549304248956272664) (lf 8191093033839028895752) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 9408965512754617893054) (lf 738675005847797786) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 18144022454287) (lf 1008916277895102488) (lf 18144022454287) (lf 18144022454287)) (node (lf 8120639513) (lf 12013240332) (lf 8120639513) (lf 8120639513)) (node (lf 57731139018789) (lf 738678302235164684) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293473) (lf 6936768495413189017636) (lf 3293473) (lf 3293473))) (node (node (lf 1351717) (lf 7822176178857304195102) (lf 1351717) (lf 1351717)) (node (lf 4362592315) (lf 1112516662047604768) (lf 4362592315) (lf 4362592315)) (node (lf 68727060930605) (lf 96766553096206) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162463) (lf 122053039210564) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1122313) (lf 109961632940060) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 1035937878343729216) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 738665108095467528) (lf 6375989319) (lf 6375989319)) (node (lf 8121131113) (lf 103365904662576) (lf 8121131113) (lf 8121131113))) (node (node (lf 10671546515) (lf 1144030863249358932) (lf 10671546515) (lf 10671546515)) (node (lf 434227) (lf 1035951067114553440) (lf 434227) (lf 434227)) (node (lf 12839492374438441861204) (lf 74774039003144) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70926889525313) (lf 999883786920116250) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 122606218076303) (lf 9298167903037351002136) (lf 122606218076303) (lf 122606218076303)) (node (lf 12685107355) (lf 135799216242702) (lf 12685107355) (lf 12685107355)) (node (lf 108203214782563847118798918) (lf 999889283538255884) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473717) (lf 891802892347424804) (lf 3473717) (lf 3473717))) (node (node (lf 125905424130181) (lf 954873083440300072) (lf 125905424130181) (lf 125905424130181)) (node (lf 12819226783) (lf 90167940186148) (lf 12819226783) (lf 12819226783)) (node (lf 110621361578709332567638062) (lf 6936714440123032567822) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3260781) (lf 9445777909713082318918) (lf 3260781) (lf 3260781)))) (node (node (node (lf 6198790635083801870468) (lf 954855489643642920) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 61026184060943) (lf 1144019866925006912) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430134419) (lf 639585921125171208) (lf 14430134419) (lf 14430134419)) (node (lf 17114833147) (lf 140750105870396) (lf 17114833147) (lf 17114833147))) (node (node (lf 828750302635278472) (lf 1144050654458658936) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1098981675520925874) (lf 98415417589768) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 140202833862815) (lf 9529573388) (lf 140202833862815) (lf 140202833862815)) (node (lf 1157564758855778496) (lf 8191147090228696973344) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 53330676293661) (lf 6862963500321660567580) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723839311925) (lf 13289021510) (lf 68723839311925) (lf 68723839311925)) (node (lf 66527500755045) (lf 103361341259788) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440961) (lf 1044931877553078320) (lf 3440961) (lf 3440961))) (node (node (lf 11745419427) (lf 6862999537914772619308) (lf 11745419427) (lf 11745419427)) (node (lf 141300197744801) (lf 108856349327411) (lf 141300197744801) (lf 141300197744801)) (node (lf 70926084186161) (lf 78072573886478) (lf 70926084186161) (lf 70926084186161)) (node (lf 3252619) (lf 1153049056546488424) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 286725) (lf 3539321) (lf 286725) (lf 286725)) (node (lf 8486285992611741450374) (lf 9150449846254446313516) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197728433) (lf 7986708548) (lf 141300197728433) (lf 141300197728433)) (node (lf 2056437) (lf 999877188910809102) (lf 2056437) (lf 2056437))) (node (node (lf 106507) (lf 1134999474738790440) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 1008922878186094676) (lf 11879702695) (lf 11879702695)) (node (lf 16376307922) (lf 96766150443016) (lf 16376307922) (lf 16376307922)) (node (lf 70926889492541) (lf 884804) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 85232590957989897477251082) (lf 900805697581842456) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 516135) (lf 806234502379896840) (lf 516135) (lf 516135)) (node (lf 1144037465621446814) (lf 78071499702284) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3318163) (lf 8560136014899087638560) (lf 3318163) (lf 3318163))) (node (node (lf 10625756967207516225560) (lf 7084333436405832597532) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 95507501207548606221221916) (lf 16577790056) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 62129454227497) (lf 7248314380) (lf 62129454227497) (lf 62129454227497)) (node (lf 3227973) (lf 8560181059691454447664) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1089541) (lf 13422690315) (lf 1089541) (lf 1089541)) (node (lf 128104984289447) (lf 954873083842953262) (lf 128104984289447) (lf 128104984289447)) (node (lf 1459212463387459588) (lf 1044943972181000243) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 8121131109) (lf 10335518746) (lf 8121131109) (lf 8121131109))) (node (node (lf 783713206245908614) (lf 954862086713409588) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8781505959783715618958) (lf 1117019164847833190) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839167513) (lf 6051252706886319079432) (lf 5839167513) (lf 5839167513)) (node (lf 115457138711701987074490430) (lf 15570141288) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 51131384569883) (lf 8264916047727113371672) (lf 51131384569883) (lf 51131384569883)) (node (lf 2023575) (lf 135800021008396) (lf 2023575) (lf 2023575)) (node (lf 140752589668512) (lf 15972810764) (lf 140752589668512) (lf 140752589668512)) (node (lf 3260687) (lf 87968178733088) (lf 3260687) (lf 3260687))) (node (node (lf 8264866511433774596240) (lf 1008892085954936860) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 103915996946589) (lf 1112485875721568288) (lf 103915996946589) (lf 103915996946589)) (node (lf 1049465172316979368) (lf 1071978764487606284) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3457359) (lf 999907975236206660) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4764917767) (lf 1026904287588679704) (lf 4764917767) (lf 4764917767)) (node (lf 8560118009301034123400) (lf 9150593965840568942644) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15638012103) (lf 1153049059969204328) (lf 15638012103) (lf 15638012103)) (node (lf 16443416757) (lf 140748226822176) (lf 16443416757) (lf 16443416757))) (node (node (lf 10403111059) (lf 123158725263456) (lf 10403111059) (lf 10403111059)) (node (lf 11216124835161333661736) (lf 1135023662652325972) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 6376087635) (lf 792708305771692040) (lf 6376087635) (lf 6376087635)) (node (lf 70927023841345) (lf 792718204060696602) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 52231030431759) (lf 8265096191712208519192) (lf 52231030431759) (lf 52231030431759)) (node (lf 12953526441) (lf 135805256138764) (lf 12953526441) (lf 12953526441)) (node (lf 134705812644005) (lf 87967104499724) (lf 134705812644005) (lf 134705812644005)) (node (lf 3457321) (lf 792723701618835492) (lf 3457321) (lf 3457321))) (node (node (lf 88255274414891845003001860) (lf 954873082769211422) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341883) (lf 1112519960582537248) (lf 8523341883) (lf 8523341883)) (node (lf 13429788191944845590572) (lf 122055320911886) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3342687) (lf 1153049056546455620) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1188972293469052934) (lf 1035913685866692636) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 33538124849165) (lf 8412670166292385923136) (lf 33538124849165) (lf 33538124849165)) (node (lf 7449731087) (lf 74772964802568) (lf 7449731087) (lf 7449731087)) (node (lf 136905641238713) (lf 127555160834096) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1253401) (lf 1026943870007279712) (lf 1253401) (lf 1253401)) (node (lf 1532083) (lf 9372063005305799114848) (lf 1532083) (lf 1532083)) (node (lf 1826911) (lf 1044909887320719368) (lf 1826911) (lf 1826911)) (node (lf 70926084087873) (lf 738678304382681120) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 8191210140627843104918) (lf 1143997876692451352) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1548349) (lf 10738393120) (lf 1548349) (lf 1548349)) (node (lf 131407277777095) (lf 96761587040268) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522871) (lf 1071946878650384420) (lf 3522871) (lf 3522871))) (node (node (lf 8412490009117514285188) (lf 1135017068535447592) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 70922862567473) (lf 1112519960850972708) (lf 70922862567473) (lf 70922862567473)) (node (lf 17047609518) (lf 8560027918612425900046) (lf 17047609518) (lf 17047609518)) (node (lf 3260783) (lf 1071978764487606364) (lf 3260783) (lf 3260783))))) (node (node (node (node (lf 286727) (lf 3391869) (lf 286727) (lf 286727)) (node (lf 57727649128485) (lf 8265096202707324796972) (lf 57727649128485) (lf 57727649128485)) (node (lf 141300197695649) (lf 127550328700979) (lf 141300197695649) (lf 141300197695649)) (node (lf 2056439) (lf 1152999578523107342) (lf 2056439) (lf 2056439))) (node (node (lf 1206988890263601156) (lf 954857688666898476) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 97318524477583) (lf 1144030867007455316) (lf 97318524477583) (lf 97318524477583)) (node (lf 1761367) (lf 9127559176) (lf 1761367) (lf 1761367)) (node (lf 68727329235005) (lf 13288439878) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 102815008776339) (lf 702645112269930520) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564857) (lf 74771354509320) (lf 1564857) (lf 1564857)) (node (lf 70925010329693) (lf 1071934784021839884) (lf 70925010329693) (lf 70925010329693)) (node (lf 3211529) (lf 999887084515262496) (lf 3211529) (lf 3211529))) (node (node (lf 123705863954589) (lf 6862999529118679597084) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557187741) (lf 2023532) (lf 106115557187741) (lf 106115557187741)) (node (lf 13282196222757368004648) (lf 999907975236206604) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3162439) (lf 96764271755312) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483134469) (lf 123152819290179) (lf 2483134469) (lf 2483134469)) (node (lf 128104984289445) (lf 109962840637486) (lf 128104984289445) (lf 128104984289445)) (node (lf 12027736550504854511682) (lf 1112519963132674118) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8389566517) (lf 130852219371546) (lf 8389566517) (lf 8389566517))) (node (node (lf 95668115988614) (lf 1135009370343440442) (lf 95668115988614) (lf 95668115988614)) (node (lf 62125695688749) (lf 1135043458961997944) (lf 62125695688749) (lf 62125695688749)) (node (lf 8120967253) (lf 720650713344245768) (lf 8120967253) (lf 8120967253)) (node (lf 141304358756543) (lf 17180917868) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 51131384569869) (lf 7822257240352062128152) (lf 51131384569869) (lf 51131384569869)) (node (lf 3825639465) (lf 135800423710732) (lf 3825639465) (lf 3825639465)) (node (lf 15504023779) (lf 84666958954508) (lf 15504023779) (lf 15504023779)) (node (lf 3195163) (lf 8781650066171335786528) (lf 3195163) (lf 3195163))) (node (node (lf 8265006124671490523280) (lf 1116978477548830748) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 7084401006900703232156) (lf 135800424005664) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 7449960547) (lf 1153049056546455564) (lf 7449960547) (lf 7449960547)) (node (lf 3277145) (lf 1153030364848504900) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11208302727) (lf 711654512695427100) (lf 11208302727) (lf 11208302727)) (node (lf 102266259734690) (lf 1117002671233892410) (lf 102266259734690) (lf 102266259734690)) (node (lf 127556839325832) (lf 130849870561388) (lf 127556839325832) (lf 127556839325832)) (node (lf 974951) (lf 108862657576996) (lf 974951) (lf 974951))) (node (node (lf 1237015) (lf 138551888052348) (lf 1237015) (lf 1237015)) (node (lf 97318390276241) (lf 9150593984532266614870) (lf 97318390276241) (lf 97318390276241)) (node (lf 68725718605909) (lf 846751501300236296) (lf 68725718605909) (lf 68725718605909)) (node (lf 70927023743073) (lf 84668569911322) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 88521357582479) (lf 9371900836136794882072) (lf 88521357582479) (lf 88521357582479)) (node (lf 16711622825) (lf 140754065293324) (lf 16711622825) (lf 16711622825)) (node (lf 134155788370084) (lf 1071944679626637324) (lf 134155788370084) (lf 134155788370084)) (node (lf 3211569) (lf 8560136017098110894116) (lf 3211569) (lf 3211569))) (node (node (lf 99517145063587) (lf 9371909846634584522782) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953575611) (lf 846766897885577252) (lf 12953575611) (lf 12953575611)) (node (lf 62129856897071) (lf 140747018862606) (lf 62129856897071) (lf 62129856897071)) (node (lf 3408231) (lf 1044943972181180486) (lf 3408231) (lf 3408231)))) (node (node (node (lf 110512261111943) (lf 1144000076923781148) (lf 110512261111943) (lf 110512261111943)) (node (lf 11879686309) (lf 8265105220901695832128) (lf 11879686309) (lf 11879686309)) (node (lf 1843345) (lf 1071931485486940168) (lf 1843345) (lf 1843345)) (node (lf 1153058410315284664) (lf 12617023548) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3825410057) (lf 1144037460319125600) (lf 3825410057) (lf 3825410057)) (node (lf 93091568025198314593337380) (lf 1144039658134306916) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 69825364451359) (lf 8560289124092278980616) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304358969537) (lf 8560027928508030550048) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 35736342749213) (lf 7084261378811794538524) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723839311931) (lf 16577232932) (lf 68723839311931) (lf 68723839311931)) (node (lf 9076870068535266394310) (lf 1044931877552914444) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473723) (lf 8781695104366632828964) (lf 3473723) (lf 3473723))) (node (node (lf 1368103) (lf 9150539916047970631720) (lf 1368103) (lf 1368103)) (node (lf 96718788228421268288241712) (lf 999897535378866224) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 70926084202605) (lf 792711605917188110) (lf 70926084202605) (lf 70926084202605)) (node (lf 3375473) (lf 130849266565212) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128457) (lf 1008900882047959084) (lf 57727649128457) (lf 57727649128457)) (node (lf 9445602264933595545760) (lf 16576774212) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 2056403) (lf 1044913186124136462) (lf 2056403) (lf 2056403))) (node (node (lf 9961448981879698046982) (lf 94567664582700) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 131403519221903) (lf 1117015866312949856) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839052823) (lf 130851011411976) (lf 5839052823) (lf 5839052823)) (node (lf 141304224719037) (lf 15570108508) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 102265051635858) (lf 7822131139562495524888) (lf 102265051635858) (lf 102265051635858)) (node (lf 1564851) (lf 98415418245128) (lf 1564851) (lf 1564851)) (node (lf 8657838173) (lf 11811553292) (lf 8657838173) (lf 8657838173)) (node (lf 3195149) (lf 1153009474127560736) (lf 3195149) (lf 3195149))) (node (node (lf 106113677893785) (lf 8265006121918684200988) (lf 106113677893785) (lf 106113677893785)) (node (lf 103916399599773) (lf 17181335680) (lf 103916399599773) (lf 103916399599773)) (node (lf 136904835915977) (lf 1153030364848504844) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293511) (lf 1044931877821808688) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1105927) (lf 702645114417414168) (lf 1105927) (lf 1105927)) (node (lf 101716705222793) (lf 8412670156396781273134) (lf 101716705222793) (lf 101716705222793)) (node (lf 98531217821735768159698950) (lf 16576774236) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712114405) (lf 103364830920736) (lf 16712114405) (lf 16712114405))) (node (node (lf 97317584773263) (lf 1008911879311720512) (lf 97317584773263) (lf 97317584773263)) (node (lf 35737416605737) (lf 8412679184486756958292) (lf 35737416605737) (lf 35737416605737)) (node (lf 1549304248956272724) (lf 738665110243147784) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 9445881521099734106302) (lf 720660608948895770) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12617752730) (lf 8265006119719660945432) (lf 12617752730) (lf 12617752730)) (node (lf 8120705081) (lf 108863664209932) (lf 8120705081) (lf 8120705081)) (node (lf 59930162520133) (lf 1044919782924828684) (lf 59930162520133) (lf 59930162520133)) (node (lf 3211553) (lf 1071944679627259936) (lf 3211553) (lf 3211553))) (node (node (lf 15235063971) (lf 9372062967922403770396) (lf 15235063971) (lf 15235063971)) (node (lf 9298010295745849426076) (lf 1112511164489383968) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 68726792478765) (lf 84671925010446) (lf 68726792478765) (lf 68726792478765)) (node (lf 3277149) (lf 130849266434116) (lf 3277149) (lf 3277149)))) (node (node (node (lf 13355835527) (lf 810733704497758236) (lf 13355835527) (lf 13355835527)) (node (lf 12483674274) (lf 963880284305670208) (lf 12483674274) (lf 12483674274)) (node (lf 745539) (lf 9126903816) (lf 745539) (lf 745539)) (node (lf 2023655) (lf 11006738468) (lf 2023655) (lf 2023655))) (node (node (lf 10671562903) (lf 116557897138260) (lf 10671562903) (lf 10671562903)) (node (lf 864788446912544912) (lf 1144031961552912470) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332555767837) (lf 74772965261320) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889590881) (lf 891797395863027738) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 122608365609119) (lf 9371909843336049639448) (lf 122608365609119) (lf 122608365609119)) (node (lf 11585104751533025091634) (lf 806234502782550030) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 61029942616135) (lf 90164517175308) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375413) (lf 999889283538518052) (lf 3375413) (lf 3375413))) (node (node (lf 95119098552453) (lf 900822191330246696) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819325103) (lf 1112497970618089508) (lf 12819325103) (lf 12819325103)) (node (lf 110621361578709332567834702) (lf 8559982882616152113166) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (node (lf 3178861) (lf 8560289158177139441734) (lf 3178861) (lf 3178861)))) (node (node (node (lf 92919001391241) (lf 1134993977180651550) (lf 92919001391241) (lf 92919001391241)) (node (lf 103365905588388) (lf 9371954901322555981888) (lf 103365905588388) (lf 103365905588388)) (node (lf 6107603027) (lf 6493893499862860808200) (lf 6107603027) (lf 6107603027)) (node (lf 8389615675) (lf 127555966140476) (lf 8389615675) (lf 8389615675))) (node (node (lf 87971199107208) (lf 138548129792112) (lf 87971199107208) (lf 87971199107208)) (node (lf 134702859460773) (lf 9372081032898448162936) (lf 134702859460773) (lf 134702859460773)) (node (lf 105785658228184424664121374) (lf 9445777875628221857800) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1157564759124410592) (lf 792721499911225376) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 53330676293663) (lf 900812294920142876) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723570860061) (lf 1466436) (lf 68723570860061) (lf 68723570860061)) (node (lf 9076870067985174806694) (lf 103358656905228) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3350935) (lf 891809487940780080) (lf 3350935) (lf 3350935))) (node (node (lf 11342766243) (lf 9150593959243499175976) (lf 11342766243) (lf 11342766243)) (node (lf 106115691421857) (lf 1112519961656279088) (lf 106115691421857) (lf 106115691421857)) (node (lf 70926084202545) (lf 8781496933888400261134) (lf 70926084202545) (lf 70926084202545)) (node (lf 3391859) (lf 8781695136252470034526) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1204359) (lf 123154966773827) (lf 1204359) (lf 1204359)) (node (lf 97318121824421) (lf 1144008871808729132) (lf 97318121824421) (lf 97318121824421)) (node (lf 565315) (lf 140754065293380) (lf 565315) (lf 565315)) (node (lf 1728691) (lf 96767358402586) (lf 1728691) (lf 1728691))) (node (node (lf 81605370723245044522893318) (lf 109962840899630) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 16040583343) (lf 125357748256868) (lf 16040583343) (lf 16040583343)) (node (lf 1108003719927611542) (lf 693629113969360904) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140754468896956) (lf 127558247841886) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 33537319477275) (lf 7895963151853741735960) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564823) (lf 1112516660436992008) (lf 1564823) (lf 1564823)) (node (lf 17248821471) (lf 753676) (lf 17248821471) (lf 17248821471)) (node (lf 3326221) (lf 8781541979780278698016) (lf 3326221) (lf 3326221))) (node (node (lf 123708011454621) (lf 954873082634993692) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557138589) (lf 1112511164086730778) (lf 106115557138589) (lf 106115557138589)) (node (lf 136904835899561) (lf 130849266434060) (lf 136904835899561) (lf 136904835899561)) (node (lf 3244363) (lf 1153024867290349628) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4764803079) (lf 109961364504600) (lf 4764803079) (lf 4764803079)) (node (lf 6789194545579406164104) (lf 7084387492795500675124) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 126458200129735) (lf 1153057309192093790) (lf 126458200129735) (lf 126458200129735)) (node (lf 16980549845) (lf 122056528871456) (lf 16980549845) (lf 16980549845))) (node (node (lf 10805715081) (lf 1135012668878323776) (lf 10805715081) (lf 10805715081)) (node (lf 11215908654132681343016) (lf 9150593983432754987092) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1549304248956256280) (lf 8560027915313891016712) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 2105473) (lf 738675008532152346) (lf 2105473) (lf 2105473))) (node (node (lf 52229017165851) (lf 1026930676404617240) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953526453) (lf 16576643084) (lf 12953526453) (lf 12953526453)) (node (lf 64328745918533) (lf 792721498568917004) (lf 64328745918533) (lf 64328745918533)) (node (lf 3326241) (lf 792723698934480932) (lf 3326241) (lf 3326241))) (node (node (lf 29140078370853) (lf 8264898036627138740254) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592303) (lf 98417028988960) (lf 4362592303) (lf 4362592303)) (node (lf 68726792429613) (lf 103363622961166) (lf 68726792429613) (lf 68726792429613)) (node (lf 3211615) (lf 1071978764487606340) (lf 3211615) (lf 3211615)))) (node (node (node (lf 9740061028098481635332) (lf 954848892573876252) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59926672416805) (lf 109964048597056) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449731143) (lf 792708304429219848) (lf 7449731143) (lf 7449731143)) (node (lf 8658034793) (lf 11811717168) (lf 8658034793) (lf 8658034793))) (node (node (lf 14429642899) (lf 1008923973939626070) (lf 14429642899) (lf 14429642899)) (node (lf 483379) (lf 1117015860944175200) (lf 483379) (lf 483379)) (node (lf 12839366271999406669852) (lf 1152996279988027400) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70926889394241) (lf 1044919783193903130) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 122608365592731) (lf 9371954879332323426328) (lf 122608365592731) (lf 122608365592731)) (node (lf 16845873339) (lf 1071955127135223822) (lf 16845873339) (lf 16845873339)) (node (lf 108203214782563847118798886) (lf 1044925280483049484) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359031) (lf 8560181053094384680996) (lf 3359031) (lf 3359031))) (node (node (lf 99517413499013) (lf 1008916278968844328) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325167) (lf 135800692637732) (lf 17114325167) (lf 17114325167)) (node (lf 110621361578709332299202606) (lf 738668408778031118) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3309933) (lf 1153030364848816198) (lf 3309933) (lf 3309933)))) (node (node (node (lf 7379382255801213173892) (lf 1008898685172187176) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 61026049777679) (lf 9298276011418640646208) (lf 61026049777679) (lf 61026049777679)) (node (lf 117661972979858) (lf 8781289765007005958152) (lf 117661972979858) (lf 117661972979858)) (node (lf 16980598971) (lf 13288128580) (lf 16980598971) (lf 16980598971))) (node (node (lf 101165808427144) (lf 1144052853481914492) (lf 101165808427144) (lf 101165808427144)) (node (lf 1098979476296319140) (lf 74774776741896) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 140202699579551) (lf 792711602964119564) (lf 140202699579551) (lf 140202699579551)) (node (lf 1157563659344150720) (lf 8560081971703559094304) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 53330676293657) (lf 7084324429206577840156) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738221912093) (lf 1466460) (lf 35738221912093) (lf 35738221912093)) (node (lf 57731273498665) (lf 108856349327372) (lf 57731273498665) (lf 57731273498665)) (node (lf 3522881) (lf 96764271558704) (lf 3522881) (lf 3522881))) (node (node (lf 15503515811) (lf 7084360466799689891884) (lf 15503515811) (lf 15503515811)) (node (lf 106115557171377) (lf 108863664209988) (lf 106115557171377) (lf 106115557171377)) (node (lf 70926084153393) (lf 1152999578522910734) (lf 70926084153393) (lf 70926084153393)) (node (lf 3375481) (lf 9445804950002544263272) (lf 3375481) (lf 3375481)))))))
set_option maxRecDepth 524288 in
private def p29203 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44346aa501585ce40523dbc7b70fd21e228b6c4b109c545ae0899169803e02a28b3c6910b8945960148217011e418c16350ff805243fa8b1c29d0651458638780609a57196402984a086cb0b9c1ec8364823f34ac094811f025a34ca75bc2a1015d34ae75b812f024e34aa75bcd4702463ada8afc6150ae617aa8aec8c1116e1b2c45e515b8a3613828acc2e706c9455e1508250a2ab1a1c3488e0e893f196424f51538e2e202c387915181da01828a7c1b504a91d563bb8754a29b06ac0d383490829452e3348328a293085c82047f78fee180a8a3c01f0231451601081e6a2530a848945143806214e438251418912235a89fc51909bd44f645d847114bd44ee10b913981da019a09fc13f226f1454388c0ed030501a63fe871100cf01a40008066a26b120c85d51338e361cec0c45131836a07a239ac04b016a02a2396c72d10121cd2897c2a10bcd1cfe3bb873ea25b00dc030512b87ca0612894c257004202ba893c3fd065219a437f51258906448e28b84dca1e3148c87851218d66141288fc03501e608c4042511d8d56179a88dc6350d3944660da824ea22f06d40f151158a1e1382889c04b016a02aa3b9c7e90ee5444613182611b251c7e3bb871e8e771fa439d50f584ae43d412947b390161eca887d05109c144361508924a217012c05880a8a21300a404751078cb21954280510582c60f7c0575103805a14f410991018faa10a287fc08d0e2a1c5c404880b0e5a1c3c082800d00c543f605b90fb852e02aa87cc6670c4143de01480628e631fa439850f5836a09da879c1b504ad43c635585048d2b1a5434b8620a1df083c83450ed8ace178a875c273036a079a874d0df011d439e13a82d0a1cb1a44136812f0b8a406404850e38fbe1ee21fec3fd081e0ca2870c2eb05d2009286fd0190b89419e014821720cd437615080aa8ea71f143a950dba02e110a86cc14f02a60ca286bc1f320091f7e3e287dea1ab0d3407e50d381be1272847c65507b6423a35cc6550d714346172834305f9433e03087218e42202438650cd9a7e049477d416986260c3c0b447a58f4a116a865c7fd0e2119ce32986728fb3202c3ec503f8ca640fa848d09105e143261a8903e9d8704ac761435985be040c1ac50c785be0d620b2c313061e059240bc819102d431618f841aa18742dc04750c18e461e164058784a17f1e3c3eb50bda0361c5285dc41f217300c40468427216f1c7c3bb878ca16b1e4c3fe87248eb720143ad476990321da2859c1251c45326e0928c9aa16307ec2b950af9d06388c0a18dc0a15b4274178466d8ca6167c33650ab87a6106a854c3df0bc940b610c830b205a1d124fbc149061627dc39950a7825e39da178c2dd05e1429632a867d0d69428e17283a1067e190417e47478fe21d1a850c77d10072014401509f85ca0cfc17e4e21823a388284ec7591001426e0c190998e2e202c39b50978c2a1a623bfce21024a39ca384c7090efd425629785488fa31fc43e847f58ca618ec1a2866c8e171c2c3fa8602a12714bc2b950918ef61d664088758a11f1a0435c475f8e161d7c18547cd90321f32846c12b1c35422e30c8328a113191417f50878caa0f7c35c86bb0c3242161488328a107420468981211a3d4206092811d1c790bee17282fa85ff0b9417f507f8cee0d5e16f835692af1f3440c8744925319f435b4925836a094234fc0d501f51a6e49484af12490be617282f88aa31a7c303869a8a97194c4ab441d8a9618242a840ff8906371207bc0ff062603da20cc41d061e106283eca7715c61b8c573507b861e0c74122507994f22bc43638af2a0ef10341fd8328a0eb416429c87d58f161634383c7070fa941ce82b9071a0b241be3ed87878ffa1e1a836c34b0ce51eae3c2880b0f5527de402876293e7194c1a786728493092418f86ba891b0d1c1a681ac89131224305848c92ab181c30b84868493195424e86170d69090e1218311049125461a78670929725444a589550946256a4f7c3510ce5255e1a88670895312a44f989f7094627ba254c4a913e212944f544a9895212bc4f44951928a25442528946928b12a42578944929f25ac4ab84a5129d41ae31b866aa0d300bc12e9067811e419616090638e2e202c3a75061815202ac040807f01c60f7482fc34d202d41762fd9056a0b70a342f25059883e14e401684288e0b023c38c87050f0e10a282bc5390b85415619f8416a0a71c6c828c7e90f6d413e20f85410851413620f8541006610a2825c02b0426018a824c78b0e871f143a15047808a411613e809a8e8300bc3a0808f810e023a821c033041a410601f8062a07f18d4337409b8112026a81ec033041e14f40e2503b851602aa81cc021003a40de11d8080a06b0d3c11f503390221fda3c7c8090f1d40c62f885c2a05f0c2c3ab902d90321d7a815c22d010140a601090278ace110a812c0450135408e11a808089fb0f8433e84fca0431c5480fc8090e4140760788328a037202439650198fbe1f1438e4741838a1c64184c7fd0e810c16182830907e113f632a84fd0dda1ae280bc65703f60ca280ac3db0d020d920e8c1d103ba0092809c349034203f2808c57b1551403e0fd8570a01b15ec2958542859f0b3c13b500b81b61272804c239044e0ca2803c32d06d20fba802c52b0abd400e0e681d7004924b619683351259) (ReplayFast.packedGroup 6 0x10849254745804207a210ec75f0e8a0872933d17322f91c9e0a0851524ca060c39d8726a4cb11940a08098a4c70114230813d023a498604c9021011945860da9160a4bf03b485c525d806214e492dd2450119496628784dca4af159c2d352558e42018a929c25d011d14ce0dd8532a46718ec9195243a4864092042c0bd0109494631d82fca49f1254924524d850e0942925c4830fed442e0aa910aa493117c2ab842ea48f00c412e9240a48b42dc21452438e462fec0475241a186481a2f9c65f0be6164a91fc433247b09e42a985e4a4771e4c3da52398e0e164a91bc2a104ad481622f920486c70d8c08b523588ca4182919c3450cdd48c601181e6a44f489c8c0522f868a0bf2916c433216a4092915c0290426481c8cd90f68f9f02dc85d829722f6054c0a790d90f53402420582d88a871f3c3d48542a453489c8a4504384ba410c913d173221148968658060a447125446252218072018a90fc6ff0dfa487633e86bca4370f6c34086bca433150c3de879e86171f4418552178152014c194521588f612728ecc46723b1484e10b80632336109a908c4c109bd4076079901ca3cb13048f2520f8f1a483638f808ca417482421352058a7a4812904c78f0f05481e29e8428a40b10a42ab87830f1e10ca901c5170cbe2afa900c4f523ff1f043ca51fd8f222fec04651fb805a47e63c391bea1db1aac87651f78b861f6c3c38428a3eb014403f51f38d5614028f8c32901c303740708024a3df407c04c51ed8e621c9c04c51eb8d0a17f42e451e98c36153a8f3c567087d479628684dea3c7014401251e18d0a17f42e251df8056083403151dd892a1c343c78430a3b7463403e51d9807241122a2c28d05b106de0db8544a3af104405e81aca3ab161c03151d38c2e127a8e8c2890651473e241842aa39b02f411d82d8a3970fc43b5c76b0ef547262f585070aa6123c21b51c7851602b28e2c4c10f49470e02b8279015d470601891bf8906109a8dec41105b1206e3b8881aa377116427051b98d561bea8dbc7eb0bb546d680d84c5020a00543b151b38aae10ca8d8c7eb0f2d46be1048062a35b00a4046516f8062109a8afd00905b1450e2b385e4a26b0a2c16c510187ba0a1c19450d7807202622b1c265221115162a285630a6542ee05b8297015942e601c8060a0c300e404d502d80ae4372808c48f0861401e02b80ae8ad315a41035005808a251624a8430903309f481242378b5a09f42ee4225844a08dc1944811808a10c2407c0570151202e01c8715203e026a404c029205920160978dbe8ffb107c88047fb809641823fcc60f22bd1fde04390b88fe3098c8b747e9810e44d23e5c41f22851f2604390ba8e0b107c38247c58c9e435a124c65504911e0625a89448cc7193c80245618c9e15822aec64f0ab9157e327855e884f107c213442b883e10aa212c41f084910a620f842886ab0b7c1aa464b8c96198a353c64d0d4d1a9632686a4886f108421b410981160422083c08b020d10be210842e886b108421a4433884210ca2bec57d202104160458104813b022404e42ef85ba0bba04bc089012d027e044809e8133022404c4431884210c23bbc3bd200d0236043808c8123021c0484093810e024a3b8c7810ee11d2e3c0874a8ec320143b0472b8eee1caa3cdc80b0f3511a63f884688f7b1fc43e547af90221fda3d6c811101d1ea640887c88ed720443b5474990321d223bac7c50ee91e9e3f487ae802f1ff400b47a38ffa1eb23c9c7fd0f2511e640484788ec720243b1470190121c023d0c8090f79180e3fd86028f3f1fe430144798f5211e2234c7a708d1116e3d0845a8f3b1e7c22d479b8f3a116a3b2c7a308b51d8e3cd845a86171d9418547618ec60c2a381c7610615005e38180168e031c0400b502588c2022481250c98ca64322858c6572161434e23e90d292531954494466d869e19b2849c657212527be32989eea0d7194c835506d8ca641b24a8c65312a11ad632a86b4925b0cdc49646bd8caa1af235bc6550d6d19c632986708cd7194c33546bb8caa1aea066c2eb019919be329866e85fb0b9417e45738cae15ca2bbc6570aed15be32b856ea01f195c80745718cae15c22bac6570ae9402e32c900a893b196424e44a18cb212828d5c0b723530a2c8d3c14b0159469605b91a380ae40ea8d0c5dd09ee1f9e3f387c18fd21f028cfc26f1249467632f8592a3371e14387516184de079a38bc08f0e2e202c8b05199892a116c218879d10161e42147c28f06511fae3e287eaa32f09bc1458924a32b1a8c2ee5193852e1792382c03104d61504382519181121c3c39180610132463e073813b034d4636026918c87f30fe414a82d8a31b013c194518b8b5a1772816d0f700c20ce4816518992ae08628c3c4a700c11c4e3bb8712810b08ec041c083003202128c2c28d04a1460e34884e0a30300fc87b517f81da14640c4517d807e4542819c30b0c0640cc3b041ed84660ca20f2c1ed003a07928bdc055054602aa8bcc159065145de0188704a2d708f4194476786161e043b3511b8df6446c37e472f90161cba75ac5ab0b5214bc2bb4e2182ba45aa696ce211a8234b40908d7a9c43388478281251d6945be132916ea2eb085c03351738e1e2fee405871697f32fe45fd8328a2e30fb473e5149805245227cfcf9b0d0a3e7a8b7c25904be)) (q (ReplayFast.packedGroup 6 0x2e5424184270f1a1c7c8e78e4502aa02a400c802100a6015405685210a06141424f83df0c2e0ca435b848d07fa06b40d583430236024c12c826b03c639628e7c12b253d1fee7448d27004e3a4422e8ea308c2373474d8735221605747228133025612242418519133e11ac4d140279d362e4498d8ea308ca37349ad8449016a1fec01380351d12349c72c93591d5a09ac2a080930e321e1c8e7536388f6038c24e535ba6363a8c74d8c971d12349c24184651b9a00a4213878920a247949acc12b024a391471780b90296203a98dce9b08a63ab42448d272636142c290851f1c8a3ac4095868509c21eec38f8e45262a3a2298dd35908923a24241803108e6030405f8e6b1c8a099428c931aa6b33a249ad848326b14d6e64b802908a2111c7548e8920b2120c3c4878d0f4e1c4c9ad536182564d7e270920da41a1eea9add35b264e09941368e6b1cf646942028dcd0072030c3fb80610236039c0d75359a6b24c9c1328e6b26bb030c239535b992e391407b851901da251c25f851f0cbe3ac29acce45192e03dc076893a88ff032c23f531b88a604ac98d8092a6af055440753558f0e10921ffc3ff04560b6a9a9d31b01214d4603b90d4a69f057408c534d8cbe2a3201ec03d0ebd4d2e50c84b3141d4d26016925ea68f14742898f2c831314740c45345823a4bca9a1c0570881105e1a48416a6830c7c18780fc9c2f21ac42f84a510c11c5e01c87169bfb21ac25788629bf7008c0f447458e8a01f26f4c4611021377e306860521b21cd251fc20900cd2806133809293ff035406649fd8c7e1a624bfc3e10d7525f64be8ddf1bce14e46f4497d92fa14f42a08e1692fb37f429d8dfa92f7110c24f4383893a1e021bac37f07060dd451f437392fa0db44bd836912fd0db64be836d06e627fa4bec97d13fa0dec500471780521c5a99fd0150bd54cf606c80d500494cee80a85e6a67300b403053378062023a867c039219e026a99ac29b053e0ca2999c20f13f1496e2a0853b1b09440e29c8428a09f413c85b8092a18300e40228c649eeb00c492d4f5181be009279ec41f220535f632382fe9acb43046b2425b84b635f46aa826d04d63cf26becd7d1eea099c7a34d7d84c209747a8425b9a2e35546be825b1ac1357e6af85411b554cc601c8096a65f0f741ec8256a65b075c120532b808a118404f4d5584ca097c1318d54a50f18ac94353298ed22032993c0312186109a909c6570caa178a860c2691aa52f4e02c8442959f00b49094ab9884a43048124ab58a7214ec5e9494ba03e40923c0c94b0f022ad425584a7157d2ad655c84b1159d1e062598781095a2ad2992c715011d4bee09892faa647057439a532184ca17c42e2531f8276140a948d2910e3547e68fc8718a63b04942628104a637414c26f531980a2110298bc04508654c5601892c6a62712542868ab4a6231e843c1530f8e3e1fb2986c34d0489437e86f8092a6170a2c20282d6a6130534281530789064c1621387b709bd4c0e0a580a8a603052c39a52ff805200e4830809921ee01841e480d1055607c440452fd8e3a1ca4047800101314bee1ae811725f3008c12a52f78906137297ac03f08614bce018808c8e8f1d1c3cf46b58d761ad418786070cdd07f601290e103fa0ca2978c019004207aa152c2a525df054c05652ed8896014481352eb8dfa1bec31a8950a56b00bc29d92b4a2ef107c8bb52e9879e4562973c05701554b9633a86a4a5c70f0c1f852e187820fc21d5c3ab21a14b7e33e86b8a22b130488a47c58e322fec3c3904f0f8a10a296ec02f25b709ac04752d98002023295bc421256d4b5e26084f2a5ab0f8435e52d38ec61f5c2e247c5807e1c3c3c8806100c610cc19c87c4a5a31d1c3ae52cf882206b2966c27920494b2e0299076a59300a4963c12b011947be8f7870ca58b116c961d05109b94b0632985a4a57f005c38c52bd82aa02a295dd1e509824a0a95cc41105b54ade8c485ad25254ad62e192b3a032023a958c4c50f354abe0b782c28e9b407c3a65049a09210a2956d01f25294aae01691bea5531f6c3f090cb06121d540e282c7001e05e402f52a7a18210a2952c00f00c54a8e33f9158a517120c945529984be4a6281ec03320794a662d6929924f94a8682481c4a53f00b4241913f0f6e109a94ec20905a94a6e389806282c3058405452998fbe1d9294bc0330a8210aa94ac04508c20262949c7930f394a46828913e8f6b44fc3d887b520361e1c0828005084d1c9e0768726a51f13d42478440a51b09f404e528ba516109a3fdc05108861fec220504588ce4112945c7b724214a26342851b09c94a1e198864aa07b481c824903c87b71a041ed86b6a50b1e9c3ca5283a0a2116a940d21124ca1cac3dd472780721c9a93fc495152144fe241913ea4fb1504818527b892a13d293cc0e3094140c62d690308167012c05947ab884e1eac25c516b845245aa93bc4630ec50a3e054828f015549d69228092a49704ac92542a385460a9419451638532458a939c4a7030549c60b0816306510a3e1ee828ea4df11f424f52118a224842059c0b3207549b6935917ca3bb45f401f845d23b949ae3878bfb235949a61878166a367014c02a8328a313117c8d9517982b645e23e2c1f323121f12396c4c5027a04143968182a2a700e48a951ed898a04f48f68104a497) (ReplayFast.packedGroup 6 0x50eaa35c35d076951a61ec8166a8cf150412f85c2a8cb0f640878166a8c7012c01a90e0a8c3012c02b844ea11b0a4c05683d305ad4206840908d1c4d517e0f290a305b548c600d9230a8bb00dc8d79144a8b7414c049416180a60582a2cc4c5024a13828a3c15d228e02baa2bc40507710a3e02a828ea8ab0a4c05654538cae196402b84449d973b2c091812f1db53b2e76581251f45514671e812f1c6d42de04990b7084d513e805861f203928fe16d8a3f035d513620284111cf9512e205823905b551262418b7ea88f195c22252118256484297ac45f25e950ee2658762947f039c51f4eb3845650ea1dbc2e505ce0eda3b9ceeb024a3aca1c3c0930ee60e1aa22c23100f9510e2ab9392a883008c088543fa0a2120c272543d82aa02b2a1dc2f303c9485e86c9216a87319640718328a86f0ec408683b8a583195c960543585aa0b5c824c3470489071e17082dd2092071a8cac463232950ce35188f8a86304ac7ba538381ae03e2950c033254149de22f9276a3db09b49c151b5824247b2396c1210e5942f604591b486eb049485e436d86ea0db295ac26b256948160199204a83f00b48a842378be208da872c08721c940de2269036a7b702fc9ed509d86624272083c121020d4efe29193bea00b1184802536f80524dba903c033240d11e601592068847108c23c53ef889a507a9bfc57b27dd4c5e23093168aff15fc9bf536b84e64daa878c14d21e135f61a18d7c875719041d550d38cb2434a336c6370cd950be47e88c10db223faa16c40505b550ae17e81e4a8530144224902a96f71c6c9794b718be2176a581c031083e022417182e123821e0c3808039160647043c6871f00622dc49ad8b8896e3470420f803101120b8c17087830e0201145bd80370f1a1c7c047844916e209ac5c454278e3e4bcaa12c2350105508e26084f4a84316b42dd85daa83f030481c529182564a4498a4017802e1c925b8cb7120562daa81bc0c1206d40ae01a902aa83b19142a4541b851a0b5aa0cc28d26ed4afe17182e100624afc97950a9a152178a9efc03527bd4f6e226808504764f6c23954178a5e165480754158de2432299cc03f267149f612f927ca82709c41ad8289049d40ae060902aa77b145424a845d09e9411e0228461277a411aa08c13910a5503e1a8866ea81b1e143f1540b8aae1ff298cc48f263150268c38430a80f120c8f25405a64e1e0c3c6901f0e264bfa8fdd1fb0e31500e26084e0a80302ec8d1470b898e1a4e385880d0d254ffe13287caa7474e8c38c53fd8e2645f29fdc2172536416294ec27925394526014914922e64d6a9fcc421098211743b153f7807e25129fac03f0e2a1e3c4a253e588ca4a3a950d2a108511f1e0a084650a2213043e3529ba5361e3221bc495008a10842d684670112130428687a508b61e6c39587c10f2213cc21b85d5013549de0448045256d45662609276903716b42f685c28ff3097404946a58ff245621e3c3c70cf60d5c40d86a4a13b4f9484e9286928b11744a253f381b603e29f8c28d233d34b633b8692823f047c69650d18c8e43429f7c1f50b9e198a9f6c6270b120cee19d864aa7d7387c0928d16a7d307c410c53e78c5e0bc29f2c62b05dd0bee32082fa8de71bcc1a5903ea7c71c243f953e18cbe36aa9efc22d03cd4f7631a866aa7b7068c16d53d98cee431a9ebc3df0d754f564aa89fca7a718dc2a553d18b2e178a9cac46727294b6e01892db216e4a5a9c4c3df25bd42f62629389217a0242935c029007249ac03141db868219140ed82fea79f111c81353cd8c764f329e5d3cb02094f361a28670a47f118491f47738ee61c6a9e5c45301314f2613c82d8a78f432c02f53c58f0e1e729e1c65f0a2e23aa31cc6390a954f0610182a6a77f1abc0ab8504a77b42d48c453bb8912234a3f3c5df0fce13ca466c8cd277327bc4f980828f8f1f1c27a53b78746106293dc4c124f54ed60958090a76700d4179823103c54ec6160833305854ebe0978090a4a700bc9295255a4aa47629d6c32922c60d6c12753ab841a097416353a986ba044201ec13b266100ee01d803ca74f0bcc11981e28e9b1d3416053a5869a08fa9d1d0cb22714e8602b880f088204ec24784f4a73f0c8c11f42f986860be29cad39501354e760288080a73701148c45399852e4b9a9cbc63b21a147be8f78060a28b00648a253958e521fac2ee539388be4da29c8c03522c14e3e224805108851f1e3e3872b0131041e262813d020d4e368328090a717015c8135389824a04129c3d05301214e1611680bd05b5468605480ab027609e48d053838d2216b486f5381868603ea9bfc1f326fb14ac2b0537b874a15429bcc11b1ee94dde1ae82529023118440853758b5a16c490c523f808a407c3c7923f01354dce262812102094dc609685110982460a9b7c12901254a3e26087a1203e14449328141006e4a3a408c78f203e01144088099263f123c98f536d80724bfc0e090f6a45700e4915536b836a0d7412a5369807e10ca9b3c6830b814d9602e80f712814d6e132808ea6b345f4748448d88aa09ac2e140279d36009c74884611b9a123405a80b9192e349c722931b805204ac93651cf884e1edc26e4b95815206b4029805507f91fee3c587df0b8112360138e911d121fec64b8d2700623ab422e8ea308c2373474d84531722))) (q (q (ReplayFast.packedGroup 6 0x26404d83c900c12d869599056835300f42da8b610a72104401884290f161f7c38380c30a4a42149b3825905b606a4104951d27e2325a9e9d521035d4d9e0618525006210a43c6871f08224424049811b035e4d9ca5893f1292d4d9e341863927a61bfa842c525018614e401884290f161c1c3ef8411210a096416d81a904124fc4a8e8ceaa10b14e401884290f1a1c7c3c587df22124fc4709ce130b5a33aa709d0570bda33aa0d4c539006210a43c687130f06407c01c806124ba018c073811b041206a440482d296c32d8412c84110186149416d82d7041209e46498e03807249ac87b811b0e1a06ac80f8e0296c353dc5b04c7f87f242125b0c411018614946738b5f8062442401c87150e32407c865806100c6039c10494ae8b6b00f401885b512fa10a43c587df08223724a8b825904d6030c29282db05ae07e414682451bd60d3c2d685ed26ce1bfa51fc28d29f918e634184db09b21bfc31c8aba8b6b030c9f880312a2614e4214878b0e0e545c12c841105b60b5c104822b043e149451f85ad0b6a2d7c5b08593036a0a2432d825506521bf4a8c921a947f1044a898539006210a43c587df0e0e4fc4a8f951704b20b6c1048525043e08ac3c687130f124144a8d825905ae31fc5af8b61147e0a241949519280e384aa8fd3f10062544c29c84290f161c1c3ef951704b2030c29c841105b60824a8f552181ae06aaa8fce0d0a4a54762d6951b8bda164c2e0865b0d061bfa51fc259023628faa8cc151035a036c28155178f96544aa8ac5ad0bda41caa89cdc9007b00f422694f2aa231a8437d44d3810e1e2c3c1878d0fbe1d8c38f85c709a6024aa79c0c32a1d00f6a79803d0e0a3212a87c52508e5543639287932009542e09d932aa9e708bca79550980625412a83d01d23b55416241812f216d540e13a82daa3db04bc8f6550184de4e12a7fd4f10c7a16aaa7ec27105ad53ee2418de2a9f3120c6f954f5807200c42d6846729ea4e52a7bc483264d53d683085bb254d53c62d585a90a5e153aa57c1ad05b2202609d827926610f2606883c904fe20229e8c56720b54646a5787829ba300e4387872321ee418410493c8897f25146f2403d818610440188dd1007a023c12c941a807b37442088525018611cc9e886ab0b961c142238579055200c438a8719203e432c3c39191097e528c01c822f00c20b640738279007a06b28c8c7190f0e00c43e2846108ba4aac7034dd18a4a030c2398705088e1044018841f29e2096416b82db041208bc2d086fd0dfe0f7c33e86bd1ba237847b094a3007249ac2338785023646426e8c4e7010e4604387870d17f620446e8808d023606aaa78c52501861044018808f29e21c5438c8039203e432c87b80610412039c16c81ad04f2380e09d8096897f380470192ab0906143426087890f4e4144a0384dd02361a0c0d786ff01ce196c25f53d1a7a21bf2a78c0c3082253d482692ab1bc608bca7854f58a4a030c23984471b86149420880c300621e3438f8093023606bc07381ab0e261e0c3c78087083e4fdc01f806504120b64a798dd10a8253d47068e13024a05346ec54f58a4a030c20880310f1a1c7c049811b03560f740d780d70b5a53bca588b5b16ba1a0c1439126a9e7030c20894f184de0b6aa77c0310f1a1c7c0498783010e107c2d694ab09a652c26e8cdeb295637946f1814d098a3742a76c12b22b71a148ad54eb890638f2a74c64d0c9e175a9acc03126b23912a73c04b016a408aa04c03f28113096a298c24a9cb14d411a90eaa9c74bb47a45187a5ea00fc8c35273894649caa70c26522ed537e08e8182a8071444a0154dd8b5a17b482b51038062440aa05c0310bda502aa6dc45d287553668bc9006899316c42648762a9af080c2ba54d58c7a153a832d06526b5534e8868cb2a6eb16bc9ba54d1867e0ca2a67c53522ed408e01a9022a99b1e0ca65c4632875532695584c5299143e6310854721f15326a558782a98f413464254c59f1a3e0c2ab8f90a987135421354c18cb2195428354bf854250f2a5ed16b203a020aa5dc14b06ba44a299fc2a1036a4cfc88650f9865207b487c85a4a973405487a54b7877209341d95445806a03cca2254b587a21052a59c613019952c6214906f0b8d52be3c793f6a95b16b48ac54ab8b5a117c3b152a58b5a117c3cd52a1805a41342a0825f041a1e34950871325494b4e131869125a552a61ea86baa67f09cc99f8256a94f4aac73154a58f0a4aaaa51d2ab1eb952863c687132271527e2a98442a93b4aac74c549b86a60e22a4cc5ad0b89525e2d68c968a8714ac2a1855ea92b06d413982f303d517ae32a8657054217aaa49c5ad0be2521a3fec45f0ff946de35085ea8ffb155c29c85f10b5a10a48fb87fd0f160aac8db5373800a406c9b954918f161f7c2e4548f8c361522a46c5410a723bbaa45c37d213952260638024a90f00cc2a0825f23ed52160029372a9070af443f548185ca0ba4306861d0a9207a2a3fc31d02cd51f61188221065151ee06b8328a8f30004a3bc78f2311519606e9464a8eb09cc88654738b5a47da3dac483098a04843da51c3858604ec8e154718d5644baa37c26322cd45a60ae91690231137e26284dea5a716b42f892d289bf048426f5299883e4a62a36c1b528d907b611181eca8db0d74139824e8fb31f643a7543b8116) (ReplayFast.packedGroup 6 0x6ec25f8dd516064de40dd8259080a12fc6ea80c3050e00c458184290f1a1c4c3c1901f0f161f7c0da941327e2202458f8df31d512c7e3418685076e515c6738c3505e600d41169506960706d412c853527be4fc40de82a9163e3aa4018846718622c0c018808d17f6324c5c28b069863339c6198c311c970f240464b1f9d2e04949b58e2a963b2c7c58e83289bab09b46df803d1b9e3864018853908521e0c3c587df04b206ec20f8e4b0b6e1a146f08683036a504c9f8840528ae0ed41db82f306ba030c1438b5d1c1a375419494cb27a614847034e4ba7e237946e64e19897e3722143c21f050e0b426f9c5ad0bde17026f2c5ad0bda17020ddc4bf007a06ec64ccb9722ed31fe8538e96972f15045cb41bb883a0964135826d18fe3264202840b1e9e39f406185f91bca3d4c14691850bca06ec0dc8a9f05aa42c422482449bcb17e401884290f161f7c2d685c10d0a3d326f0c11b24b932660618c7f04d60964a0d841d1cb632642fc88f0993323c42f78f6e901300e485c90f701ce08240d2880905a131fe1358b978a723952585c03923dd17a632a85e8960f1c3c39192fe897f030c01e8031097e2e5c12c826b27b63264668840505ae0b6c13c8209160e00e487b870f0e1a1e1480f8429204a16eca51844711952c1e2028031010e107c5858b07197631fc51f8289084e330c80487830b5a31ec8ac8cbc99a309b41358e4a993309649ed826d045e06a416a8e7d04f215449f88c991cf600c42f7846711ee41842df92a69933334c6688bcd8bde1a1447b4b97897e00f45cb8bcc98f304bc74e4bcd979a1c145e7d4f71ed12f361548c7919322f342028705179d374622c84dc979f00c45e785ef0b5a119c6e88cbb18fe1a14213906f0b8937468848bfb1ba12f3ea7b8f66979b15e401885511be632fc6f08541196a2f3c5e685b4993331e4018823b089a4f6c23980830326066407880f30346473413c8c990f161e343ef87eb0e3e024c6f282711d96093408a4de58bde16b4233918b14be1b1c2e24c99806210a4213853528924b042d3820323a131fe2418cba98f331e43828c7f0f1a1c7c8848c8498ff32149558e5098f308ec2268473010603c407981a3239a484c63f860d0cde53c25cbc4bf007a08bc63c8b971bca326488487151d62407c233906104f2385613782d4972f08bc1548b970b9615e464c910922ee1f1429a8e931c0b111c92b4b97845e0fe422690230106013c9098b97203931e625f803d1bca31e26f0c5ef1bc137ce6f994f71f4537ce2bc86871be6442446787190f8a111c3c392ab1fa537ce018950519d531e611781a90552154463c8ded84de225a63cc5ef18f137ae2f788f69bcb09bc9ed4de18d0e23da63cc57918f2322488487c522ee1c642dc87871bc2111c4674de1a5563e8263cc5790d0e31e488487c5264e233c2238ddd89063a3263cd509191d31d62f791ec96b309bc12a47c580621f125abd1f9012512fe01e8c7918ea0964135826d27b637b45ab8b591bba101451f82d705b637ac13c8289201217bc2d68c7b1bca1aec3519195155a1f942238793097d31ee290951898eb31e401e8c7b1be512fe63a8de1007e12fa6f9c0311be638143428dbb1c1f150482694b10f12116482891249c0b00c46f98087083e37b470c907b0a8216b43c194ef22b2381470a84471bef14842394df39bc6383c82b8e0c98f731ec11d844d010a11cc0d1854498f731e401e8c7b1be637d62028a3e9be700c46ee8e7d1be653e42a0904d0d0a145ca58878908b24b0a63dd15518f600c49e8905b0aa637d42a0904d29621e0c3c684550f1e1c7c9b48093025e38026fad5091bc531e601e822f0352417c12c826d1cfa4f6c16a8c79051a37dc2d685ef010e107c2a88df325561a1428b878315c245642908df498f700c4a828c7aa56714d4875507b884e4134a7d505f845e06a4018907b01261c643c3905ea20317bca4c507b9b7e04bc6e2505f806203fc21350578a8232fa709c40529f932fe2f794728f8b11843e2497da21245cc85c45b5879244220d4c4052a0500f60d480bd007a1044018852529e611244be85b504b209ac9c282db05ae082403d8279035e475c08d813b197e14e4214878b0f061f7c383901f2a3a4cac1468f60997f00c4709808c8b6b10442928e0329e602f401885b50a7210a43c6871f0126046c9e981af035603cc036807b00e6438488082d88b6b16d4a7984490a4a02f42088031197e01ec16c8279011e384e38a8719203e1e1c82690251ebd380e32986550df932fe05e8411006206bc8eb811b0276024c38a8719203e1e1c82692951ebd25f60d494f3089202f401e84112a2e0964135938505b60b5c6f38de112fa0824146940b1bd52d7e0a69056961b18442a44639a766541a2dac4112a0106a601e85b50352104401880c30a4a2d7c31c825904d60b6c16b8cbf04120a3429c8cc308521e2c3ef87072a3918e60618525083a10440188e03192614e4214878d0e3e024c08d812f035e4f4c31c94b10b5a325c0618411051a0b5c8de85e504e241ec1a68b0d202d380e29280c3082200c4673853908521e2c3c687df0e3e024c08d81af27a6384c0618b17051a46f42f2907b20bd2d7e5af825905b60b5c10482791c052d860188b60a10b0534098905786ba04521e4c46700721c5438c901f2196)) (q (ReplayFast.packedGroup 6 0x45dc9f88395232e00c422387c5011e1c6486580ed22fa25f46e143958a6a08bc13781e5036a16ac504863b068a16e4a158a0b072a09523e2c031011e1c6486587150f1e4c9c01e844726b2461c71d43c980620864047871921961c1401e83c91dde1f146f380bb234645f47af47c58e0a00f4777871921964d221e4c0310432023c38c90cb0e0a00f41e480bb051602ac01b941f1c651d1e17294d0879300c410c808f0e32432c38283c9269200c404787190f0e41ea392c7192196507a2dac28d04ad0f2601e82a900622e8c5d28ddb0b6a3bcc3e293d11dd10866392821904da09640188747079202ec14580ab16c602347ba87190a6a432ca2e4b638516047473b946d1c551d1e12c822f079202ec70c43c9a7e20aa40188087083e1d1c0468f750fee1c5438c901f219603fc01c83c9257e2e4c013936c8e8f0864136812b1ce600f49b590808e4b0964382872501760a2c05580ad0042014c12783d91caa0b9c16a8b6f20111c963828e5504321c1415480311b762dac5b6859b011a392c3e28e5927a2393a2cdc12b1ca10f262d680390e0a00c4043841f257e02347ba85bb079111de0768b0a8433096401e859b0432390405d822f1c31086601e8e41007a09b462282191c6d0f2638e87eb0792119ca7442198b364fc4117803d1c8a166c0da82590e0a00f40188467043209e4169824f0716079429a84290f061e3480f871316c62d9c97f421988ce16b401c8705007a0aa40188087083e53d483090cf0c9a1c8c39487250f0a1e6c3f590cb0852109c23b867921ee14fc29b9421067207cc5b187470431311601e8db8988708240f24c4184d632125f3c6ab17c70a342f34bcfa13202321b2c36523091ea69f88e448c33101c169459b8e0a00f471942458d42457436686d311d500f601e82451942444a268c1310349091601e80b7048a0a5c85d90fd22f60a94973943d0296008426885e50bce15cc30a86b918fe0d9614b8257225e09c4340836489a300f41228297016e1864a7991bd0b36464a122c4d1007a02dc018824519424b9ca1e80ab015a01540a987a9179e10a429c8c451882310c6238be3242d2f3e3c1878f179e113ca794bcf99f63f849fb8ffa8f5302dc05681530156014c02a943d18f2314c62a87a9242d09166ea803d09a200c45f38cb9179e02dc65080ad015601546238153287a4b9c16c8245069e3124292921e989300c465c85ad083e31247ee8fed0852117c2694c478822102c6238c4b21b132fe3c79392979f00f405b8ca1287a02b40a98c79232e2f3a63cc41129e6149416c85a1243d2f3e6508be7007a02dc5e782d904720b5c13880ad02a6052c0558055004232fc12b92170c1e0d925e7c4d10062513463c904f179d32fe17382e904ad254690f92eb12a2181c35e4cb98b5a14e42f691f6994b08bc16d4c7f88220b5a268c03d09a21afc05b8c7f052e45ec15292e7287a17942f385730c2a1ae263fcdd518fd3286145803c98ff00f426880b700622f9c63f85ef0bf231147f584290f1a1c7c04981250516469c7704c7f97ce134401e80b7006231fc62284290f161f7c2e486870d0a0a2c055802104a209c47d14c7f80622e5c65f4be784b200f405b828b015600841284be384560b625f0c68722011f6e13a8eb289a300f48cb803d0d7e18646728ca1234a2f8426886850d7e00f43ed8be30a1e13045f3904d0f12414497b4be799863d845f2d19125552f8e34280311c1e3db23edc0b702aa1484a1e81610526141428191d30d6d13463428031197e440426885410fb6117c3c394a319712f8635f80b704b209ac63f908d2896329435d8e5b044e2f845f18be717ca485a5f1c5ef28652f865f08be3242d396e12c80b71c330a2c16a44d18d0a00c4043841f0b5a17bc88090df0fae1f6c3b1878709a2109a6f0c541296132866508dd5a32e00f267bc40521cd328635f803d1942186605b8297287a0a9490986190bcd328601e8ce5194200c47288541209a32fc3c18ceb0f1e32947f393f7234a3f4a672c0b7089a1cd4042819308e518663e786190d71329605b828b2879328601e919704da09ac12c803d016e4c2c7a64c7f84b243f401091849893150429c8f70988b150429c8f6e9867159c8f38bd30bc642a424e86170d7130c62328762970b1a148804b1f89f6178a581c45b20a2138a31cc27928d912fe30b8698876f1a8c9ca41bb8c7a1a6201ec03d0f9606ec01e84bf00623a5c63f8b5685e708b49c841bb807a1f2c0dd4287a92210a20ddc1bb04ea101425f81b5282638640618287076e0bcc08d8c9324d608240d442f3897e06ec13a81b5006200f470c80c32826101414383b71926442438a8719203e432c404403d837612fc01e82f30c724fc41368e7d1cf600c429c84290f161f7c6f286851ce518e61368e7685e72c0c6f084bf037609640da9413007a375458180c3080a0a1c1db80310a7210a43c687130f06407c3c587df10120bca1dbc035045a4f7c0f182e505ee2c3431c42f3a7e214e412c8087083e325c20280c3050e06d4a0985ad08ce37943b18683076e515c1da82f306ba2c7c34284c519492c7e58d8ca10652532c9e9852119c92c0e2028dd504b206ec0de84bf007a00c40da93f128262c0c214878501860a1c58f8fff1896311c6228c4908ce18e45838cf68c7300d41168638963f) (ReplayFast.packedGroup 6 0x1dfc091812f1c4d315608e8e2c977f2efc5e0832898a7035c0b34c478232044c1c7839705b52d9e13882508fef183c8454169869a05a40d242f78c86121c30d854c85a338340928dd884570704168822b0062023c38c8787085214d49039327012e0bcc623422b96ce08ac16881c1012e0bdc63c8c9885ef025c64a80970062023c38c8787240e030c72b8429219600e48ea8dec845708ac04b8e431d3204ac3fb422b98aa07042bc82f716ce08ac04b8c9510123232115cc5516ce101413a8097192a08ac62942f784ea02f417b4c5585a207040189241012e395a624cc49262d312e2088c7f18f60b6c144821e96df011490242d18382025c1688b6f18aa312a3fbc41f0fee025c64dc4831d3131e672181291cf12dbe16881c1012e2dbc625cf750a6a14f41798e5696df2d9c16881c1017a025c625822d03522dba625c0bd0af2025c20e8e57240e14f43c188c90f1e11247478045240a4c5c6248eac85a3025c6258b6705a231e464ccc95191b00c404687192196025c01c91511c8531e66258b6705a2315604b88099712390a168c097192a00c4404808d0e32432c38a901f0062096404b80c327e23ab423382d098a749ac10487c49013025c64a809716de0964202822b8236025c01880c31012527210fc22b043e0ca2625c1c1012e372c64a922b1cad31262a9905a988f120c7b248098f061e3480f8713101131169938b9389063a5a583c051089211020e0c1c1012e3a9a4bec323062203e2452c1fd04020ca243dc12b1ce5070604b897d04762d9c06081c1089a11cc285808301ce00c404787150e321e3c3c387a3085214d42d585a70cb6154c98b8e8f263212f20e0c23b0182096416a82db07a2113404183490b36025c43d80c1171646348158e57038206fc4649089114925f604b8c9517262d9c04b8031160e25f45c6c0ed1c852c1e04b82a91c862c1c5c4c12b1d312c1e5c68b8900623dd4935808d0a6a07041048bfb1c962c1c75684611c0a3a3a5c9c09716ce2e4c64a91090e321e1ca4e4b93812e325412c80c3012e00c474c949d0fd21e0c3c6811b16de407c389840510112dbe73c812f1d312d9e04b8dca96c73f8c8028fce963b1a2488a4ad1892a144c3518ad0961b06e412b4aa3952a1b7452c49ff82561fa24f0cf27024a3ae23e2c0c328591ea6389915085a3488494e90608523184c24340978f521f2c3d4809705220b4401887c513c239dc09480930e321e1c214853505e527863e287a905220b4401889e10252024c38c8787209a39524f0c7051e9d1f161488b6e8f53096404b82d119a208b401a80c105e6105e0da81e30c8a427c16d429185a2025c01e823b052200d4060844d206e020c2cd804f009a105c12c8773299e16aa3b9c35101f1105e21982d505b60f4483b84168b1b48cc337863703d10b4e1ea85e68523025c226858d012e08ec06082d284330a4410c458d99a20b462c6809705a2533c179458d8b1a0b4464c46ed8a3e11ca2c6c09701820b44226823b05a711cc04182d30b19166e32b86530b5116368bb8b631195160e193831501f110ce17282e903c5101e0ae80a88793101c65242d1812e02cc12c809705a215e406082f705a215e420e80310a7210a43c1878f0f161c1c1358097007a0f242cd925c879309646ed84330b0608241e480c1271e154c2c685ed0bf216f42398ef31dea2a8c3768be28b0710cc4f087731dd24c5c2c18a9e8ee703041ff801d230a3bcc2f68a9e886711241e4c3c91dd10ffe224939c8793118402284332312154c82d8ef285a3096404b803d01820b441e482f7845a00d417981b528264ecc0f182e505ee1524308861b23b64634012936b13fd0f2611680350182113481b83ff0106013407c42d184d6395404b80c1089a08ec041847305a20b4ea0a94fe85a3232c2de88ce84330a54194409784320b4404b877324b9086610c809705a602ec145826f036a02b4055824f00aa014c1ec83c9045608bc58e43c985163852169c2d3012e324a1cad0250b9e4c5a169c2d3043208bc018826f0792024c38c878708520e542368b668793025c01e877319050b4e04b83c91926096410c822f05a609b404b803d036a093c3d48f750a6a16ec2df81e50716428c09c89b08f531dcc6558caf28da326a1e4c2d1012e324c10c93f104f2025c3b98219045e096404b8031011a3dd438e87150a6a1fac80f91450792325a3b9c12b191d0f26639902508ce3234a108447293d0b4601e8097190508661688219012e00c404987190f0e531a10cc097007a1c1410c42d1812e310210cc59b194d025e01882190af241643c68713012e02ec1e487cb04b20a2c05680ab0032008401b805500a6517487b820905a2078c1e987470c8a2c321e4c219012e02ec2bc87cb04b20a2c05582d705aa01548244097812e41643c1878d0e2649743e5825904da467c1e44097a0b21e0c3c6871f0e26497480f803104f21dcc96480971b891dce13c90590f061e34389925d0f96096413683c9203e00f4622906108ce1ea21e4c705203e00f41e4859b1dca4ddc3b943c98e0a00f40188279079236ec04bc039217205b404b43c984f2376c830828d08ce3bca10cc219232e0f2210cc7c504322dbc018808f0e32432c9a48dc896df00f472047c5879208643e24b678a6a225ca2f85b911352d8e2dc88ce8f8b)))) (q (q (q (ReplayFast.packedGroup 6 0x17b42d684671be637942ee8d970d061a8420886fa848302cc24182790482342c6868539084a1e2c3f58a4f051a343a527c5ed0aae16b422f85da949713142868143090d290619386130ca60dc4883838284830904692438f8a06368a120c4831a4609e429c8ab881bb0c4c12081b5004a037406381ad034e04dc1d1838f04a9287e2fd938c941b00c45ab4a079a4e34746918ee91a491de62448ca70ef1281692d8d56925b42cc7404779883a357c544467b816608aa30fc63d212e153a1ebc01b003e02021e3c021003a02021e1c25d04ca3d921ddcc9b11850ee68928e8686e7329c68d436b8c3e127a0cfc3d107ba06b20b4c0bf089211cc0b490e7271e080c32b844900a2110405f85250a420dac03f803506e6067c1e883ba86e74e3c2248051088214942909185017e195c101816906d601fc01a808321ce0dcc8ad841d27720f1c1e183d70cf612241dc467b8912161454484b3127d0f5e2448aa915422a342dd83b4878f0f1c5588aa90da229821e3c3c70d9a1b8c55643c794ca1b2452f43c39caa36bc1358ffc87732a2c2598940876b326c743437380a202fc224807f006a05a412c831f061e0f741eb8f7503490dae12c80f303320dcca27900b07be0f5c30586170cde1a641da82fd06d639f41d9d42f076641e4525919687671b2436886c314fd05a62248051088202fc0b49023006a447c03f808121c203c486d83d107be0f5c2398525033214849dc90d32016400c012860b0c2e073c34c83b906d6283473e8a0714090b2630d900a82d3112405f847322a2112405f83b301060b2413b90e7271e080c02884410a4a14840b483f7033e0eee0ca8a1e82d3455404182c904ee0d9c126805100fe006c244820302d605a41d683a707860c3c1dd83df053e4cb4a0b85790b320f1c4968a410cf641e48c486dd15ed19ee1f887790ed2293c33d83570cee2bda520ca4b14a20fc43be877910061da4943864b0cf6189c5204a4b8dc61b348c943c794c2122449984b314a90f0e0418203054e456c2e585e12772090419583c3231629e45408a4b14fe1b0c1e3518b94ca462c8cbc6c90d8229ea8c5c3c714910f0e244918b0786294437191938db22bd2528ca51077a0fc43bc876906ae19dc4b684b315950f0e1e186cd07e20f1c3bc881725ca22ba8c5d3b9156246241e38a4ea3131b4483c4169834a045c0b483dd28710ece8a8938f0406195c2248051088202fc079918908e614942908373289e402c1eb860b0c2e0bfc34c83b3051209da8c4c19908e53dd62248051088202fc03f81ad003614942908119093a04dc305861705fe3dd28c2c5e10491456e101823b0ace0a9a8aac31b0c3e127250fc051010606941658347054e409c1204a1d85960d1ca5a4a078d921b445034a05940a28743638a1ea2a3112405f888ca1cf4e3c10186570892014422080bf22161cd47fd814f093a186c30f901d010645ac150857099a300c46684d5fa1ce357a668ccd10125449613582651e7d4406018920f085543f67438d6704be355a873c5390a7a35823a6c74d013542ee24488c2a1631c643c391c0a153125428691c12622508a853d21102564a043dd80010e3e4b1a84fc94523fe4ef2848c1390229423680f9044a11716b42f8946ea0f70574282505f8a4646e23d4d2ab005a00e43d4878ca09f09949da871d0e361f7c82891e108b253b24c9c0b926ad2646014926726b514c60ff85310ae5263e048871d0e361f7c82891bb0b8d121e2328495240237a21bcc6d929150dce0d1834927e50dc6302829086db187c306848686d70dcc1b68371131e0dac4c8437186f20dc44c94ae7a09e417c53986d115cd417e36786e71501413e37186e10d9229da5a0cb3d0a1a2d0206cc0d701b202a2824cd991a0e40146c6502b848a23ba7ffc68521d13fee05583dd015119ee33d83569fbb00d40f3834128fa4634a444fa3824a02327d0c039027a46d40028b0a88fb11f406f80cc9eeb1a641d84f7180ae110a174c2e705d60ba27b7c1251ee900ee01d87789edb083c1604f6186320c5c186831b17150ba60a6811880e30ba4173923680d701c40358024920b03b4422416d920a05d40b68996920b24dc0b8890489c7116427145b585d20b9c2da4f5fa55a1c52219c26f045a10ca7a9c2e905d6478a7a7c32d06d242443bb4f4d820204ca7a5d0591b3532966528d5c9bdb04b46f64ef58bda4392779d1590e292f8637f86fb0cd21abc194454784da2f8217ac2f50a8e0792777d05309c93ba665c94dd000251dc3eb4ee1823a3b3a76dc15d01593b2e0ae80ae99a3334438c4eb982ba140a1e4c27507913ace22f849527ee1a8c754c7950f8213ca73bc15d0225396e262812122b5392e22f92b6970b2e147e04e4188421304715d29327ed386682c9209288537ce3428df29c2b09c49bb4e0f86ba04e26f6c69109c9379e28f8d509bb7025c71c4dd9817640ea2c8c7070b2128060178a009bab42f43d84dbb81b6128267dc28b16cd3396136826b1e952e3e0178e4c8fcb1f8c3f287850f2610a4000918897172e3c5c58328964f14f47f44b25964e2c941944ad78d462b5a219c035086533463c3842a9987311c09c81129957109c653c4831a3d22562ab8894994b1a8c6b14ca1a40e348a64cc4c1090604949824c8d823a3b6a63cd437026513460a584d08eff) (ReplayFast.packedGroup 6 0x18dc7e18fcb0bfe3dfa120c2410f0218de31b8f7d0bf23e023c0c0bf27723a14745865f155118de2fe85fb1f8d090605f93b91f863f2c7bf865f0bfe2aa20fece8701ba01bc23585210a4a05a405f824103fa346a120c085016608ec7418b7716f23a2c07880f30332064c6dd83d7092a421c10c81131d1242bc35189ce83fb397c03785211d060374037846b0a4214940b48279017e125474585fd03fa020c6dd88e083fb082411a90691c9903760b48e7e80df03740b48e7f03fa037405f8473089a05a4037910b0e6a053c2508e810166442c7428e5f04823a0a1c7c12f140101be06e8dc104f2252c06e8e810e2a07f406e806f017e11cc22682790c6e12241c780f101e601b403d807321c22a043e287811d0a2de410c819f1d111f1612c87c522492a0638a81a90f0225861328e5e8f033a1472f85fb11d2235c26b8090871f09e41c781ad035e04ec08d813126561c8c397878112c2024c71180052639258612c8265270a397a3c0cb8f012609ac726438f891209e4204906d071e1e0231bce6f04da4eba1c7c48f204a42d46f441fd81ba3a1a0d3c27105b5037603780bf02d209e406e81a71d1e07f470590250e461e1464d916e83fb3a3c01891c10f061e843c4905112c21e3c80f82791d420a9c6e541a781ba01bc01880bf02d2442c98081a71fb23b5c7e8850d1931069e88580311d3247043c187890f4241444b08ea081bb01bc05f8473089a05a413c80dd22164c0439a9279034e07f41c7878b0fd62a0455c8b7f0c6d2ae69098c35149e30e2540c2791fc6293c1508fe68c6f00f40fe814f071e1e0c3c7845d092a10bc74b85390c6e0a84a624637809618da1c7d1031d2d07f60a7804b221600f401891c10f061e243c687a120a21c7c4b081fd012609941358bf117de0e3c7a241fda216049471441a7807a00c40fe848322de1e3438f81a7100b049471241fd80623f3c7c1826519720a847e940dd80de00f405f8473089a05a406e81fd05a33f3c9ff8f8283fb00f4018848322de1e3438f935b1cc1069e04982651cc103760378031017e11cc226816904f203748e087830f1a407c3c7871f15020a9c55c82650126046c4028125034e2d7c1688ee91bad069e05f816908e6113403780dd23821e3438f8031150209e43c1878f203e0a9c55c82650126049408d81a7029a36da0d3d1072242140c0d380f101e601b4039926f03f92ae601e8dbc950347043c1901f04f2409401891c10f061e843c4905112c200f45408df092c3501c08d8960950347043c6871f0f061e8401882650126046c6e3896189061434260845d092a1eac8c784f481bb00f4018827912c22a04881878b0f061fac80f878f149e40946f78b5d16b6381c7068265128a003c01b829f053640f480e8de3288a0372540cf8d1c122d8c3c88bfb26b5258601e803112c214e47c68e0926b6281e408871492c300c413c84290f06407c3c782a71b8901be05f8473089a05a40378d811b3a25845034a41893e186c2b94a079b3614e45408d8d1a0e2904281848f140e37a2540d049140f281c3c84a4184f2366c6c68d070a7204ec9958723140f1e14653842492c301bc6ce8d81017e11cc2268d9b0a7205a46c68b3f167a442c39a804b0166053c93c8d991ad6125431bc5fb15a610741c7d44522c501be0378d1a8483143424a85fb1599067e9cd809fa362293a037c0bf08e611340b482790906090404f806f083a357c21287830912067a153d32b263e37a20cfc48315822aec286819f221635b46d285fb1b45067e3c7901f033e4cac6f4813b091e140c1c78d6d0c6e36920cfccff1a1617ec686406f817e05a4239844d0482027c2418279006a01bc1898311061e03cc1189445006e012c153848914821e2c3c187df203e1e3c4a2819f091e127c6f484310c16186c67f84550a9252546858d0d0bf651bc68046378a720a8e2fd8ac0833f1e041a58345035a44c409d906b265647cc684406f817e11cc226806f02d2090404f848304f2067c078806d14821e2c3c187890fd6414431b82a324262d1c5a58a4f169918de80f848304f20f441ee83df1ff606ac282811b0942501c1c78da5053e18da151c0bf08e611340b4824100de067c244807b00da03c401a809f203a07f40d9926f12c24c0415180cd0c16186c2a481e704b2281a4b0c20304f20a6c4b0438f8f1e407c685932b200a04ec1c74a41884a29446924961890629044b087230f0a1094528c5391a4529066b88dab1b6217d42ab8ac492c3120c69185390c6e503421246378a72293c2128d0f0f060114995878f128a04ec2818da6833f290406e406f806a4384037948081bb067c01a91db231a07e406e947c813f120c6c88d931ad22ce459b8539084a1e2c3c187df0e0e407c31b8d9505420a7c14d901d150211544b08035013e29424b0cd931b2217ec20e8d5912c22b6410784b50b25027e1898b37167240746828d931ad236442fd8279288a00dc244809f157a04ec28b81ad07fa365a528c29f053640745284a81966e35a46c8829f16720a6c80e85fb20ba521ca3782591ab235e401a81b52766294699a918d01ba476a31bcd910a7217ec2d6927d206237cc6f2946f1ab209646cb86831af200d40da93b308121bfc9e686710c6e07aa120c48304f202cc1208d911b26341429c84250f161f7c3f5828d1b2a)) (q (ReplayFast.packedGroup 6 0x26fc9f689d08c472e741a18127063a104c0c881a110e90d661e2835889d70d0c5ce8127063a104c0d081a311da15bc5ce8343024e0c7420981a109d515be1a18b9d024e0c7420981a121a2236c1a18b9d024e0c7420981a321a20684469819706862e74093831d082a1afc2098191014e434426c856f139a294c1e2810306ee19dc8638771102a0bf431188788adf065c26c8343173a049c18e84150d7e104c0c880a721a218942b787ad0b12162c17e864515811eb60d086bf09b2189419d88010f5a22a443cc3771a5915be4de89d9078a040c1bb86771bd234b20cbd397173a049c1a1831d082606840cb81a321a2218c2b7885e90e3017407e44ed90da21bc360886a824f049c5ce90d109da10640d181a1032e217c9198dfc8adf12bc43544f18dae1b144db41cf839e075412744ed85ca2a9c19083fd153d0e1e2be8386824f046c55383d3014e045409340f5823603d42b744eb895e23ea274c4f109d621e4274887089d713ac27688e4954f0d0c55387469ce30f4c0b3420187a208043a34985868626126f0c34315d126e636589b8935726a44d586c1135936fe4d886d50d8226ca5cec34301f60d0c17e864505e60be2574c1a301f106ce0d981e6954f181417e477f825e048c5ce41278efe049c68c46f79abe3612278c8ef11be13c443946898ca6195437b46878d0e3e7c73c46878d121a1c7da49b1936226d436489b8954319541ea87468afb15f45538585154901e603c9012953f0d0c07c4a9d812e39e2093c77f1a22049c68f498585fa182c066438795422a742c08a9e814f029c17c4269825a09a43488de081eb136c26c88d2814f0d0c1e780a7082606d413780f485db1a8c57441df80aa02a2053c197032206840d18343079e06d41a982fd0c0a181c3a392e9130a09640ea81df04de09348a680a70225081e2b7886309aa217a053c01f040e06840c880a706860bf430490a3032e068c86883e305da3f741c38d191a3e3494348856f90da236c26b88ec870f00c46df8387025e3714047871501f60ffc2b7923f1d1936fe0188dbf011e1c5407d83ff0ade48fc7384fdd86860bf431d860921a23a1c00f820703423f7400f81a1034615a47fe88d711ea12bc4744ffd9cbe17ec74240a780aa029a7eec0fb0adf0ffc0b4856e930b0f3c1a182fd0c0e18149748645036a0b947ee80fa8a87173c2a149839306261426a898081eb0d0c17e80f50c8a4f7a7f3c34d26a201dc9cf4e17a80e48ec4a24dffa0224c2261cc0291871121e0a085110982121a695c4c522da51625b1c5170d0a5162433c6852229218601691dc90af00c4095928a8d3f00b492291088c8701142308b628c53125475490048a5f4b24095913285f7075417d443b90d610ec432862710d110ee4358869087621442c5864b0c52122442f443b90d6076c42b92870af2160442e886703f6424c29784390876218470b84ad0c8620dc2a6834d00f61a7c0e846278c4e161432546af8a8237fa0e5c6af07ba14120e1c80f1a5602a2003c1cb000e070a7c0c5410a763eca7bad0052412413276bced71e213bbea468ed71e6137868268de10f1211648874de180663782720c45d1c81185630386150a9d3ba697582d89daf3b5c778853d1e253b5e29c853b1dcd10f68698025087a03942504e25805a4fea706c02923fa4c5a3e3c46502561f1a705c0b9260538269a08c529c0f00a48ee4dff84d633426f8c023023111e6910870f0f0a11e26f7d08f04ad37a699490c685f70d0417d4ddf85ca0d0419443f587be48721f9c3c520fd0c061fa830107e5375e3688ae88c5718ac85692868f2f0fbc85092868b2316443cb4dbb841a085c72a4c7f818631fa6dbc42129b508de233823685eb08cc17a4b8f80622e3a5acc1b516b1343e22694e681bf037c9374d0d88c64682685c08b21fd1f9e23187e695472a8c54c4069842e01a2684c20d0052494c3a08719001e4f1a682c13d0a32120c262913f260a4dcc3d84d0188ba42a267fd09925e53266a5287909873454c96447c7a51e1f1c38a92d897df052c05b880e97d301143558b638bce178c13c855324592d7e13c914296bb40849644b5b888e11ca5abc4650112407c3b1801124c92d2e8bd82a5242d2cde28f8e7495ef16b42318b7095a71084a554acd824a119c09e90bd0e2a4b1c000800523692b2e0289022959343ec8bd92ca958b4764a528722957316b49904a818bea09f48774a6d890604ac98a85191ddd29ae13585ef0b5a3ffa534c467251911de014847683130fb40768188940302ec05547c581c60462120c271283105a605f844d2a1d037634286911cf901be06e82410cf6122412080dd00de11ac290852502d202fc3e2873500963fec0a7819324f2020c0fc8a0114d23a4c6ee934d151629ac7c38be917d645aa535c5fd1d1d29a61a78ddf0cdd2806461848319363a7474a8e63092a17f454847c5891209e446180310906326c3e28e630e2a4d6a4e7c9cf140229b436e8aca94031b0c3688a6a939f2b1c53486c71591252e139914e8f8b407c24180ff204a3a323c0cdb31aea17c46da424181ba01bc23580bf0912329c46141fd912e226c2dc889281bb01bc235852503fa037412080b30f021f147e38fc30bde0a347e247c584f21f146ff8fcb033e0a347e647c58bf23a1a3c0c5250f01090629282408c6f) (ReplayFast.packedGroup 6 0x1e3c1ca4f618052433a3cbc32d0f2d3d4625993269dc3085c4724eb38b5a2e5c8fb4e258c7a15226bac013001e406c80f8d7488f3084c23c4dfd862643126f4d28509711a9614686a49bc337c412a4d7d8262053408a4d75827a4f2a567c039159d2da6260850f239d284e0958b6890f7284c43d8129025a347a696cfe91f6649f47f541d38be209940e9827d0002419214fc29f04ae09441ad82769a3337448f04b9d869a2e72684c1b504e64eca509d4511a251a7633f869c8d371a6c25884b5142521ee684887b043a35ea684d4511a811dc6026948887131dd41c4475da6aa1e72165c3d307a202b2068c0d107821d7a155c3d10596106a0dfc62f037e0bbc96882aa8a8707d42a143d985de1d74806406b869a4cf403580fa875304341ec877085f70ea417d4cb9877e0fba155c2ab27d131568d980ae8207040c0b88e1a8407195c1018328987f178c10185e69863297c555836f149908760968d1883e30efc0f88333043930467da8f811ea92ec6045841f29911c8639092208d4b095c5b390150d492e7e24191ce973b07e43ec48ab915610aa143c539050d2e46018935a96e72b7c57086d914e12d56204905e8023407c2d687630022411204fc09f249d2d16139892495d3196432b843e958700f473c4ab781862d6a55ad19b22e92a9e12e8d0895434fc475e40d781ae0f8480b4a9f936e45da529c4c10d0a496250dc20d0056239250ac4c108c64b124f0c4c11029276610f82d8911316b444449d184ca40c43eb87e1203e1c7c822800126b526de1328e4286bf0d7c4a549ad96aa514c5d8499d935a266c4ce86cb132d26b64d689b70da626a24d6c6cd0dca26b24a9c03112a52736232827d0d46177a4decffb02cd260e01c8e2488874fdc91d91e480b7016c2b6844292a748fc99248e5807249523eec4c123d61a1428792c30fb9238e91f871491b74cf407c48c7a5ba4bfa457c26b221122b632f88aba4721e2a444c5ed256921e601c904a90ef42043f4487580620494262930490e71a449af4815811230c2409c851101b21a415e885a832306449c1480b87ba47c23ecc3dd28f51ef6317837d05dd18ee31d922e8f5b18ec1a282fe81cb03947a8406da67a01b23aec7bd0eb91dc61cd92a28e9b116428692f68e8f1d1c027804d29791d1e03f808104524072377c5131d651abe1758b768cdf104482f42eb85d63d82323c5790381153655b84ad158512be3648952886714644a342eb96e6025c59041db8b5a119c3d240a796ee0bac5b980b30c3a1834060843303b6153432384af014e17b44784647816607045a241db83b610ce2198b7283b718345b980c1061a0c6c226823b29e211cc04181db0a4a03e22dac4830d5d0bae5c885b516e50b9e17382eb269d1916417879a8c5b113405f8df68c5717bc87446238a4a39b22b7c02921d1029e55a80a71ca913ae13c84e990164422257c22b169112a62668ad288fb00c465c439d8a22508a053cab5014d0b963c7939a84431e1c82641e1a212406481841db8c1a0c3433741d384fa119c3a641a1875a06ba0cbc04521190446198862a814f150460840798fb20b02039c8eb11da1b04477406da7021224053839f153e378420281a1074201cc03680f51cc501ce1728343014e0e2c1cf8a9f03220fdc039908903a6078403c8de10222076c25441118cb2463423e406d953e029c1ce81a11bc201e411080a700e601e46f08a9f034210241a1908903a607840ed83f703220e7c1c583a100da0b9404083d7009e46340888aa1032d01b603688d711d2128c25788e308fb009408a847c84430ae411044db8062430c21544d78d822222209c6c3136d0b361e882cd08350d661ac8d8087870f5435c432587aa1bbc20d42fd83fa346a148d08105fa347a039c0732701073e6ba86851ae101ce053839d00e635f4323834305ca073c07c83f7052240720e7c035039d0bf668981211a2101ce1a182fd00e507f6740812b1c7106ce62a89e080e7378403c80a7073a0884053839f074203d403c8073014e0e8446388cf1d3216fc26b88f280f318ec053834300f101ce053834300e618ec03cc4130cdd01ce03980a7073a0e7c1d0834300f22ba4192407980e606cc03c80a7073a0e8426d81fd1f1d01ce9c081b31bc20f0c053807b00e6136c7c78d6b04d643ac7a144db8686029c20280f889af12bc46a43c380f2029c1cf83a101e906ce1a181b301f50c964c183c3064a286a1e1c4db09b2283a0d9c0a7153e0fdc0c881a309ae01e41ce839f07160e8403d8073078648c40d981111542065c3a343c3814e0e7454f81a300f20e7c1d0822101ea0dde1e1837689af029c1a18413881203e21bbcd9d04be356a192c4d7142908864488899095e223a0e7c2210365065ea6086530cb213a45cf8c3f039e065a147c325051d0d667708f0c85fb068407c420798be35bc1098d5281eb03d410342f99d3a049469441cf839e0be408188630dae21b217cc8af0dae22aa0e7c8730dae21da0cbc86b115a040c43a41278a2e14346d440a7814e049c0cb81f9039e0be20cbd0a3068649442b7819706862e74093831d0826068405388ad06862e74093831d082606840d180a7095e22aa0cbc56f06862e74093831d0826068c0cb84150d7e064427584db0c5a0ddc33b887910262034401876905fa19141ac8623095e))) (q (q (ReplayFast.packedGroup 6 0x14ec9994ae781da1c5a565c5fb15292a6e2d68ef294eb1304286869109b920862f885ad104245623a0c13b207915fe014936088974fd42b1401380261d02185cfbb0a763d5a0f9c44b1595010613285f10b5a09f423389d103a6411411b881914d24ec42ed81f30afe01041e6830a93330994a7b41db8e56076a4c3c1d313a2082495943198632375c53a48f99332349a451c8f927ae228a27cc7c109f1249e54d89868d371a6c4934a9ba14a1622365cae720fa1b2c37286d315e51b2e83e8ae714fa1b2c53c4a97952a29643688a9a93333a6c0928e2e87f326bc1fc89988d832aa455686c1155515a652f8569148929ce52f86df155526ae3718a96900b201474648f391e629cc47a86cb11f123ce47788eb0d9223a22f5d45329b10d962f583648feb0d1480c4689a0d61fd21c2c6db13550c6636e88f2837f0e140df428f86320a3a343c689224d0046044801087b318c41ec41f1856207c219ac6bf0d0d034619a80d0939b17dc4e641db8112076a147c323051d150e2bd854295cb196c6df419d9dde3b5a0ccc19d0332020a402c8051a392b8e3708a6095070cfc0f2499b9b2207047d44927a696249a4c6cadf131a2b824c3c98713361b7437188fa933722f436a88be8feb1fd44f981e492f31b6c4bc48fd805a00c462b4245a2ba091481586e511f9265e4cb899b135e1b944cc499b8dce266a4cbc9a9134e1b8c4cb42f985f238c253fc8f511f21b0447b4a7795c62b843638a7094e71b8436788fc937322ec86288f6931b1b0457146cd806a08c41a1807c8b13162436686e30da223f2366c8f50d9a23e24c3c8f711ea1b6445d49798dc21b9c53f4975955e1b84555497392e626644bc82b1131925ce4b982b5056625d24b9c973057a261a4dacb73136a2b943718a74936b1b7436d86d514e526ae37386cf150523ce36186db14ed135e44384d71109220e01890b689e326ac27889b91369162e32c94468b1322ec45e86c91181161e44185890b16161c47943dd87c20f742f351838d56148c37e507d95ce41f456f86cd14e144861f092dea0734aac8cd91de801f003c8ef4ee98e32432c9104d0b824a131468549bd84823e621cec9bd0151050638d90510e761c543d0812b028211941ce92109a570034930439da4e60e720a8c1510a091ab613386ac93670c4c24e46ad84ba39721fdc2950d5a0fec774456986fa2aaa1fcc6cd1365086611d9039010a0fe42cd80f101e6407410c856893371b844cd44a1824a34aa072c0e50941055e0ab9120a16342c4929517587da146c0c25171805e498a8b6c13b22d7117424a850d2845190e3508642a2cb2b7c2388aa8a2b7084c7a34883910622042c28884a2a312241b9885ea29f00b494d8428a29b32240978c8ea27f09b41328e5ca26704946405125990e09846444cf7835606bc5ce82d6817b08b405e41ff83fe15da05ec0bd19ed44560958e9aa21f4dac71650ff825e39ba819c1b501c137ee00d8dfa8cc3198432e9032a1fb4bac95c508d89120dcc4614227844e08e484647cf8bd61f3a877c7051cd1141e98e813b0a0d0dbe8428e5c86af0dbc1ab50e99c1e046258ec12f163942be022901f0f1e026c857929488f300b423c50e7996e14ec66e50db8906230a866c539219943468028fe4a19f1a1c7dc50cd89061092863c35d22d10fa685a8e6d07d23972862c6c711f1430e06f81189be30d749bb8255014637c285ec64f0ca210ba85ac3e522e142ce04592b08213406c00681088c3309c430c50af827609e48e450ad8bce028c28244a9a1d212a438a50a9824a386a2b4d18d0ad1215615888548d0302b402983e102cd172629d820f0b910d9614b80ad21f60084997825700a640245f1836505b21a040ae8ac9078517a632b85e8a127424c78850a39a8e42860e08f0ca12707046a5508da4e23152844c029005a350a83fc12f230517262e4800706fa0b1a83cc6d713cd1c0617082e30e0141b61ef85e1125141960fd85952125050e0a18465024a49820b7c9b7266d05b60b6817702e605bc485505d8d7e149a82ace630906397a102c04508c246d4002926283ff07fc10280248b1323c42c488f4a093108426091989d87412408e8ec2a093433470d503d86ba04c4a208256a0171c147be439384ae0e4c1284ff7865a402a31dc3a70c753fd62f68f9c9fd317ec8b2419b83363fa27f5c20903a53fa61d181389faf3f5c7f48f8f0bea3fba7ebcfd71f1a17b47c84fd78be217ec7f5416582ca4e0a708cfd71fee3fd47c98e111b460994812c27d204300c4921407780ee4e9265cc2b51971406618883411d69405e94b906f28cd40560bb92e0a027098c72150118a7a15047cb500d806249d21abc3bd23960d5a805c37d27cd19de02e844e86af19dc1de836f06ad35d66bb86911b0118ce08e8d7481af0d3406b421d82560872178c63305e12616018842883230d240c8432586960c9206ac0d513092f867018be097d311845f44eb58b363ad2682c1211a09132623184c8882b108495241c78066071a197c117052106fe19781be87170f3c19f838b08293ffe31a867d0d31122e31f848a9ffb0e8482a42d387a20b4a39fc73f0f490ee61dc90fc9fbb24b468d4f739fba3dcc1f68f029fbb0f9c1f48ef68f7b0cb43de4f9f827649827c0d45b09c13b260928ec885570d1c1554395a03e) (ReplayFast.packedGroup 6 0x348c2e9844716b653cc6fb8d250a1612241b98467011216b437b8829083e4aac3c1855b22b236a2414c5ad1b06362c2f786851052285237bcc6918e2318c2608685083e4b122e9cd2509120dcc68a80890b5a1bdc5dd8b130ba617bc28b868510522b1c50a861f1b0615045604b138a422c4c6944bbba37631c42908b138bde145c55e46f78b5a0dcc233808918ae2c4c37b8d7f1b1e107c2a084c10eb92c4e20885251c06030c63d93bf2012463c16c87031a3a346c5d88d108e07053498480df049a046237bce411a41174e6cb8e411b51156e2f786850a032a2c9ea8aaa871f10841c744c3a612403c28241a381860dcc24484c3089a05a411d862d26ba02141eb81990346064c07880f3239a044c8438a8b133e295454786d105f1130e20e86f711a9125e68a8373091234942bc841d0a76124e2f68ac0871f1a1450a42678842119c04484c5024a3e8c7068715203e1d8c2e99060842300bc044838f0e2a011421087010e36414438c90cb0f1e407c133812f08ce418497a936900c6461c030827f050242f424984970956156c108935309ca1c0c26185008bb74f1494b44858d2212840304481890212142ed4b0f998e2c3c58990af19b92eb60ce8bd1005e2eb45dccbbb17723cc48578efe975b06745e8802f1752491c780826b1d652ea65d68ba91e2642bc77b4f7f94363dfc8058f969eff48ac4448f7e981f0b947c98f971efa3dd47c342e585ca472a5ead3f71cc12db6135871696d7392472b8b6d16d642ba5e8cee313a23bc2584cbd517a23cfc8578f5891cb36ec4724b05996633045848b05215d206e60790af1f850b96135853b10363acc3eb82e51eed472e7bf8b6f1f1147261158e38a0e717d42d6826320e5470e8238e4e9d6717b40198eb28ccf08bc01a80c128524fbc2269037284a11cc027851f1d6a1634333940e876f359c6c38d83076e362a191c3230ae22f4a8aec2eb166527566d9819f1b2d0b5651789d5057a2892036c2a9014e08b401a826f036a457488b82db05aa184419f806d07a2476a8ddcc6d18ca318c7ba8c68a18731b48268c62a01f0f6c86142c98592403a76bca1b19ad1dce2f88ed6809b013c02687731d6946e6a868818876f09f42d683b6a36f345c50d8d14a36b132c21085ad1c5546ce227935c9157083c29e88aaa3631124a1487788fab14f410787d50855340e13e819f1a4927ce6c389f31a05469e3518e6c8fcb14e43f251a1891241544694b39a8a62ce267bc4112572380c67b50d1a1a23f4280cc09504553596a718f409aab368c8668d98884b413421284831ab5342611282d8901700d40da82991a12202a25cc48309711a5e8668d908cdf40646b4454b9aaa35920d0c4050cde460c0d086970a9543f609e94de800b04f400241a1a1fa10143378523034143f620886ab0a4643f217fc60505fd466e1358e508977196c25d5199a10a44ca008d01f00211ebe86584b500cd003e00781c48d1f3f4c2b145018d1e1eba21cc4390a01465e21c91f2a32703b47224721841a345233cc56723ce2f4c24e464d8aa61f9a0c0d1c30301177615782b90e4241822edc5df26ea1e6c2ee85db0cf214ac90c45df8c9a193c2ef518fa0124ae2352d32f0d492a7654e8c6099e331a401e8cf095872b0c630505f98ce00f46744dd3838231aa5cccdd317324bfa611cc2320bd463635585e29dbf0a4c9774ebf9dbe14f475f518b89122a22700c1b506be09cc70093aca3134fc465b518580563932548caa9152225028b0d3f11ab545768b0941d222d37a69fb84951bd1434e191947ea12f03b468947c5a1a61f1424e4e4b81da38d2398c609212d141e80f87a1013613cc13c91b688b7108426280870b5a116c39884150fc61e442ab8e4b2492175c006848f0d42141a83fc40520fd1cbe5fd872f290a4b1a1d7c6a30fcd0d8e9f88c5c826304c4202827106ba45741d7864106c61a628aec13128d527de07589f696e709b45b94b5789822d5a893d3f11c99380617a8620808301047005111a03a06b2872d0e508b22dca271c6910e3a1c6c3ef905109c651ba862c4d3252d1eee241851709ca509c3dd50b78f0a43326fdc26104ca39e21b1d2f906c5308613284da81ab03546fd40419fa24d6c38a901f0e3a1fac3a98c2100823f42857c2651fa6023a80cd1111cf209946bc4fd38e3a406438a49f384fa067a4f7c65f1ccd1d164f7923313e641ac3a24aeb8cbe14ec5754ad7892a2b5a72cd3351689308e2048e5c87ef09cc72c4041984601021bac40107ee0ca2002c12506ea00146954a05972e2812020c0411fa5065e0cb8782a0ff053470bc13103550a1e018828683b710840ed47f98276385a330c461215d124699d90f4828f00bc3fc414589e6051c0a284910cc13b2687f8e8082473b247cd81231d9d3b260978ec8a0fb418c15f4f5fa4124e6a70bcf5f012100060008e16802709ac0098374a07b17b48f6502b9b76278a80cc7530fd6407c0205017854252e48974ef3a8a63002777c76b06a93b5e2d690168b9317ec2e44e2b88ba38aa1ddc489077538c6241920b2009375e39180090f352bce24192970f6e29d2277c089008a41242d9804501121174802904924761d320edc1db10310046277801094d317ec57945c984c61722277c23709de29a26dfd27903852a462568a9096e704bc9c3907e95e7)) (q (ReplayFast.packedGroup 6 0x42820e3cee7174a2e8c7788031215e025c77140ef810a347c69e8d43038e316c6a692ab0f1a1c4c3c1901f007200cc20f8b29165a139c23380890b5a1d8c26290d70136018413f828101de27da0e3c0851a7a350c68f8483028a353422687730a824a5c69f878b01821f7c2398df31bcd051604281c7028909264db94f6838f47245d641a389060bda0a2c0851a3e34f46a58d43090600cc21387830f1e4e6c6a2814508f2316a0a2cd4b1a8600cc9c78553028a34fc2fa87d4828b46c46a141278aae1642042c085034605140e3812704920b9485882e500622daa172c27d08ce2c3c23381691c9a0974929871d0e2a1f7c3f5870300223a1a124c249005e0b9450d826704ba4cdc38e87df24fa1fac0b48fe5075e4e3c7f8855313990ebe12e9025005e172c02042e584fa34b47d885cb017e05a47dc85f70d46228a124cf5517b22f7401890af1ec9049e0a28d1f0492049c64e8483158a3422093cd1f04fa05a409382e5090600cc3b98497098238c468e8b07271e123c2a98db30bee0eba24bc169089a36a42fb848915150b9668f8169024e09f46c18d8b098217dc35182e50d46347c26084671afe125427987c30fd608dc6c3424984fa119c6ae8d57098214345628c5d02d2358c65285f704920b96583864d271d09263148d58838f02140d181450af2119c0e38e6304920b948778e5e85ef107c01785ad04d6150486242e59e7e32cc5e58bc9090650149554249828a071c73181691cda092472f8e69005e28da124c1691cda11342e58f3f1e8a00c424186a31c623d04583824909122a3a0e3c0891a3e35b46b3841f038e317c955878322b216b46b841c782d239b46b885ef0ff50516233808905ca05144f681c705ee2c645848a1b1502130494c8cf485ef1a3c5828cb6838f23944fc8a1b248e339a0a2c2e5028a071c17b825d150253dc74242f7838e02fc726848305ee112485d42f7a38639520e3c0bf038e394412e924724a640947f18fcf0e3a4e3c22487eb0aa6543c4e68fec838f3ecc5408f54828b347c17b84831a2a1dcc24b84c10a1a36ac019841f08ce022410785f50a7a071c215875d0faa22ac3c185af0b62193c2ac85d10f42051427b44978066120c6d184970bea4e3c2a987d485ef02fc13e8d571b0a360c2fa84c10a1a0bdc583938f0892123c2a9950f0fce1a8c6c542f79b0a17d413e85cb1afe174c2ab852515ba535c51c42e585ca2f441218d1f1ada081c6b78d531ace317c241850d0a7a4aac3c5870705ee14942f98e6c85ef27d417b89ea85cb0b9472f86ad1cc5303e7c9939b1f091ab67248483083a303c808844923150b9605f84671a3e35b46b78d531ace1304286853d006610a471887831ad21e845838449091e543c8d384f28347021417286ad194233bc70681a3158a42c4582c0311609068e01881a31436099a706c27d08ce2c3e726802f04ba13a45874d2d9dae3d52677cd1f19de120c5628c5d1a131dcc6364cef993a355a650c27d017e227e226806f113d1ab617280850c5a328472f8cef1c92120ca7b87c90d5a42149f54cef9e861c147c74ca1a36e317a649c4830a2e4eea58ac18b134528de13590568ff7347c6a98d67039e35c424185ad252e15043fd42e5810a0b9451b89ed162a2c2450d924719252c2612e827d08ce2a042748cda93f31a3c66b49ed8486347c5848c9d1436120c635820f0bea14f44f682f713f12c266ab84831611327650d8c629613355c72a8acf18b928de51b80bf0b962c2412e8c9d248e4cdc38e87df29ee34b264eca811d092c265c784891caa411c7288b090906230c2248e4e8ba736146bf8d8b041e4e6c2ab85d2970b27cc6c24a3789120dcc13e8d15146e1dcc6924a37883a361c92d806f146d0b9604282e5170a2f465e88e48990b421464e4bd19efe332c6668cc704d611f25c2cd6f1aa6359c23c8c5e85cb2e147248bd1017e0b94269c4491bed0b96017846705ca3e1c7be8f970842470480885ad04d6134a5e8cf791f1a14f490387830f1e4e6c7c1844920aa122420e8a88970b35bc6a98d6719421e0c3c7939b1ad21de622487789633097413e8467150213a46774b158d1e32123eec25f0fb91936247864c91cb3d0c65d868f80522392133ccc9042333a458c8b15215d068e7b28f4317ba2f643478cba810b0aa435781a317a215e41088267038202120ccc525259d021604280c301122e3c7268e831916066473f8e8716b629ac2928e8a833339042d68e86810b030c22693db02d208ec04283d7171e4d7412c81990326142c089892d01261c7438d87df20a21c0c26084e11d0e1a147454703970a3ef2133cbd10af20704740421197a208ac290862d01862d6c5038b8f1c9a39fc061862d0a421c0c68482670422388c8428e6e9a1333746848cde8e07030c290910716b618b4233808908224efc63d9009231e0b6412c82790e0613a41538c9f19ba131420a4a079626335c5638fb5140e22ba575c68515d614ec9ee8aec9a1317bc2d6803d0d0a09ac8f690df1cde41fc7ee4bd18456393474288891d0d2eee061806f1a112dbe1158fb496273d9401e8f54958f3e9401e8fd087eb1bf41fa86fe905317bc32f86850def23d49ee88f68ba7197c2c842a78e461e44153455b9b0a36446358dab176234da24bcd8f16de360a0d1cd1f05521abc06184970346) (ReplayFast.packedGroup 6 0x3d7c6aa40bd9d0e02f423380ef02a2322c72f827d04ca13a20a8c0ef0b5a02f407584670112347c6c18c631ace1304286803923b217c41db87230a4a1912077c0ef012a021405e80eb08ce030c11781a902a209bc13f8029033e154414084c10a1a2dcc5e68e7c850339d463a8fc084ff030c0758cd904fe149421b8b5b19a909be0a880c3012a0214077822f035216b405e846719ae00a40cf8f9b1f72433c136862a833f104495c82d904b213aa0a8c0c3012a0214077822f035216b405e80eb0112347c6c18c631aee39043488d7f088e53cc6c585511bd503be2d680bd01d63a040a880ef08ce02246c18c631ace361426091d91bae3b820a8ce81012a021405e80eb0b96030c0a8819f04ea076c344826f050200e40148143026304c471142818a1a13042d684670112336c66f85ed0d0a1a8c32f86e9103a208c3cd426f9f7620a47e041db84ea1014061852518fe06a41448950833f05440618e81012a0214075819f098214340ed855116e63e7473e826f0d0a197c34488fa84ff337c6678b1d21c6151a0edc4c1018614944748b731fe9067e2d68fbb1dea39d20a8ce810b5a025404280eb08ce02242e58d831b0a130428685ed02a209d40cf8d8b0d121a14351865f0dd220743cd8833214a20d20cfc50d05521abc29282e5105e046c1b992ba82a317b40758d830a1a13042d68467011235d46bb81511b161544351865f0dd22074418879a82a313042d68525082229c441791590fae1ec42e2837f09c103be64580ef1cbd02f674380bd02a2025404280bf01d602240cf816903e63a0c260850d04fe076c73f427f8b5a3ddc82a838f1cd9067e04a8085006a02fc07585cb033e071e2248051160e4e3c1ff82c900fd067e0a880bd012a021401a80eb0502071c26084cd033d071e0e3827e850335fc6c289f31acd013e1169429006a02fc0b4844d009d09fe73a8fa71f764e6c85f84c2809f40dc9f7804e82a33a1c05e8150838f261c7bd4151812a021468f81c7006a02fc2e58151046a05a42268211a0460f1c027d11f009e163475a41c7806a02fc1748feb07fd067e7be92771eed05462668e5e817b3a1c04a80852852054405e827504f24f6c73f819f1d09054604a8085045a00d405f82f304de105a0a6c031083e09f4233808923b23b8427485dd0e461ca43c287eb085212048b741498b5a2dc2075c0eb02920544562816b012a05340e394f71bf646643f4415182d602540a6814901d609f40e3846702a213a41328e9882a300c4108414982d602540a680eb038e322c8ec80290e462fec9ad8e8681df00a47708c13103503ae04a816b029a054407586470af20dbc2418031083e03bc0de81c708ce02248b787830f1a407c38f8713190e00e43f4932720c21c047d1812f04f22e64a368e5c81d702540b5814d038e0544115836f090600c420f84e708ce02248b787830f1a407c38f87130a7a00e483087010132018487b8fa304fe0a0419c80eb02921ccc5ba87608a7b107c2338089199a332c2d6847d0ec644fc2628c8486df02540b5814d02a21abc077853d0c8e398a0a8c16b012a03bc357836f0d5e054472f41c7812a05ac0e3450788ca141a008c467002117462108e2a8b6300bc5354591971a32522adc0350e890d9622e927a80e301c41b24559805a4612147c311051d155e22e90488a7b0dbc1158e6286df3a0472f8e85018614841378b790b221a249e18e8a838f05340a281c704fa02fc44f827d06de14f424184890aad065e0cb91c08aaf02fc03788a08a7b156429e84d31d1d14f68238e9689a700c44e882650a7240946138c29215d0dbe01a836f099b39fc8238e8486df02fc1ff820903a63a1a0e3c145038e0dbc2e58521017e199c0b48e6d0a2e46821b7c5cb0cce398a0e3c145029a13340e380bf09a608ac290803108ce0dba266c1450a7a398a174d4291ef1071e29e8e5e829b05142668d1f029a346c5628c56829b09f40a6844d00de0dcc2448a26829b15640a68b3305d2156a0a6c0bf0a4200d42e581b50aae156c0a69309038e1dc4a6080df277e009402783fd2221156e68f84831a3e16c42ad8dab1a06364a2adc467011216b42ad45b19a6e340c698455b883e1314528875c8aaf2e146bf44cd828a1abc2ab855b099a345c2908ab6899b345c29085cb099a0534a6085050b220f6c5ac44cd899a347a2d7c483083e1d743b185390f064aac6e9459184de030c62544cd8a420dcc2448d1b11fa34942d6841f08ce0224213878b0f061f7c3b184c51a6e14e42f68de5099a2af22adcd1f0ab6345c0a8c5cb0a42030c883822f04de06d48cf8289249a2d6495c944b07b60544194455b8ab6359c6b78d690b22317a2adc521089e172ca7981c70ab61484a79837309122a1c8cf851704f227522c8cc992735156605f84d28aaf347c0a285cb0aae148405f866702d2359c6498e6c8aaf345c29ec0bf00d913de89f910888b717b422d436f9cd2399c73085ed08b640f41b78e1e898716b42f6826d22cd0b96061852519ed071e0a684c2828b0b9404281c70289125e104861888f3107c23380890b5a176a17bcefd1c623be2172c0851a2503be042814501de071e23381c7005e0b945d482f703460ebe1248f0085ef2ecc5da8f27215e3bea172c1c70af20b941d7846705ed0ebe0e08f1285ef068c71c42e58af2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x122471c848302be08446a681971e3908460088041012a051403681c7190612240268e390906057c1088e371a2600d426994e513a10846241827d008200441b39013027221ec4c58981049a0844116d5091a99084613e85f12116138c3eb816f022a407ca858d4482bf00d413e81b50b9602549c78b07087a057c9b58e3682bf0d9c809813910f626044c5824d2782057c84841c7802201340208e34834f04ac68b404180823a6402082111a4901060d3822d0be209f4036804d08ce172c04a82371a3e00c41329025038e01041334237834e122411685f10a32120c117c8d7157a11c45454041808205242a9938e845b013468b804d1cc608464ff81a79d0208440368c8b1d0e069c68d41c78fc61fb43f58bfb0eaa4bf49578090834f09942f8827d08ce4ed438e87150fd6407c2ef814910323f4c2a9938f17f901b60268011038e38d40d3801108ce09f4562806d1a3d071e0d387a9038e347a108c04d1cbd069e68d804d0022119c0e381a71ded071e026846701da30e47b0827d1cc506a61f6809c834f09f4036c9b709d1013e238893a809b0254027804d00da08ac64541a385d62c42036c1a701da013c014806d08ce025461c925f1ec22c2c3878279027a2fec11581db1d9e4424a36826d1f3504661cd8118813b03b428c852e80db069c04e804f00da068c0ed804f013a00a401c81a70022119c04b81c703e6498409e8ed0834701b40d3809d01da013c0088467012a15e40e081a903e6068c014803908ce4984046813d0e2a1c6475e8ecf203e432c2d8906100be3b5413c849683e704ac1ac41a381da3ed47d08ed280db02740d3804f03b6068c04e81a7009e119c03641a3834e027402781a303b501b603682791c29076e04a8c3916dd068e0d3809d01da013c04b81a2835306a404a804f013a15e40e081a718723ed20d4c095009e02742bc81c1034e03b40d1cce50e2d01b68308b5d233613a2026c05d013a00442e580c1009a01b204ec1a9009e025404e81a3038233720d1c04f034e004423380c11d3204ac28c81a3005e4b1c38d873b1d4e08ec226808307ae039c0c184890276330c09983b510bd068e28c812b0182395411d844d01060f5c0738b8f03e604f4695872c813b06a402781a708ce02740ed82110346322a108c519025632dc2419315214e440438d8cbd20a24a246f684e5198a32d42df85b90a3e09c450b41db8352323c04ec5ad009e069c0088467018202740958519159a076c11d844d01060f5c0738b8f03e64b1c0d1871b0e76060c09d8cc31c4507ce28c812b171e4b1c38d873b030604ec6618e1c83b7013c0d385ad08ce004404e85190182025472a92dd034616c438a8b571f8e3eec28f847311d211241ca899a813b030404a81db25ba1c5438d901f0e7607cc11d844d08e6020c1eb850b01ce43f47138cc3027606449e4809c83e702540e08fb283b707047aa41c78b5a22247aa8acd1d7906a6027809504563a1c4448e4c834f013c0088095239103ae64d8840809f349402780eb1a3e1ea428c80ed0022017407b837305fa12244a489470e4e17bc6c5851f1b05067e4a0895908e221220a6c13910f603be483890b08e220da027cc57009e00442e580ef009b0304a14822d006a0132077c04f018201b2075c0111a2502162a08df2809f346c0428c57012a347c24181450a323454692823b018211341eb808308e6119c2d68541252e11e4027878b0f1213043ef90511be637b405e80eb188e06440d340eb9a6a147c69d40bd966e39f2042cd1b1a4a347c2418d231abe10742448492809f048409e8dd509bd01362269037009a509200bd20d23c9004605e801101d6005c0278ac51929013e008804f1cd1005e0088095010a06f405e841f0112347c01880ef033e00e40a691d905c20b8c00b419f802203ac67440ef812a08ac73440eb8022025404280bd01d6172c05f804f01de067c01881a9038e38c474741c79f2a065c7ec41a9806a07cc0e3419f80223492077c04f017e004404a8085017a03ac2e58d1f006203bc73491b9033e07cc020419f806a02fc0e38e8e81df03ac7f2404f8022025405e822b1a49004605e841f01d602242d6804f01de00440d48031033e456438a878326b64aac64341a9817a013c0778011090616b420f80eb08ce02240d484c10a1a45643b292c50f061fac34186850d224aac6388c6118be14942049511046d06a66348ac51ad9004605e8d1f006206a4731935b0e3a1c543f580108353347c075819f88ce399413e826509d23242077c04f017a16b404a8085083e0224061803d1a3e120c077822f0352067c2869159142a1e0c34892ab1585067e05e803d01d63482077c095017a00f468f804f0b5a021407584670112172c2d784c11b46355429c85ed0f161f7c6f985c11b521a440ed8e74809f02f404a808501d602fc01a804f042203bc226848921b503be2d6841f08ce02242e581c701de13048ac879d0f061e4c86690051b22134c7c340ef833e03ba108c095010a00d405f85cb04de05a422681f3046a0842137c0951a3e013c0428035017e02f407585cb038e067c68f84d31cc20546802879102a2399a0cfc4d3012a172c7088c0f0f2205463c29102809f02f42d68095010a107c07584670112172ca14803d009e347c07784c122b21e743c18793200a1a5a077cd8f1b46) (ReplayFast.packedGroup 6 0x150494b825f1eea1e2c6a487df17d247ac6a842819a963bfc0ce8c20848300141d78d4c8477099c002809504de090401a81b504fa09fc22692ed0492120c0028d45047600146a284611a920394277927e84ff09246a54241806a06d413e8483000a34fc77f803125da090477c91c117d21e2473690510a2e1a145b184e51c3604bc9b58e5c84fb001477d8d471e4a26dc97689531e3109be1158d1284cf0014133826904de09f4866878d0e3e05bc689427d800a390a137c00504ce38d2120c013048109a677d8d471e4e26dc3e542678af2001404a93f10456416c69e8d4d0aa641343c1878f262e46c46a24241800a0bda11dcbe91aa21a142fe8500846f35341158f12845f1a142fc85c0845b53ac71c42259e1a08ac6a3421f995a32c49ff8ca8843b001471a42058872178a0a2c16d120208144b740eb85ae0b6c14a821e80272c1c21e938e800b00140a280eb002600446938dfb1d5a21ec048871d0e361dd439d8e7b043a146474d421d87ca21ec8958e9b02761a44a4d9090843711248fa415f82be04840958d3882bf32346cf40278256057a002c0eb0026004474d80271d5a349c7178265000905160a280eb0026004474d8ead1a4e146482782651d62147c74d84891d12120c96d83f7141d08467f782651b3d0516075801300223a6c7568d271d4609940a2420581ce05fc0a041db8d56147c8f985052236038c8e941c78a3e071c23941d38d6611bc1ee8504823f04d408f885a83932e5c18541c78d56147c8cb85e282cb111c2b391e7163e11ca0a0c919138a05e44b840eb828203ac00982a9012a3a1c68d826505fa3a040488519209e1c54745851f0d56198473f816501ee03144828c8a82cb4bb42248acb1d09050607580131d0e346c741826505fa3a040a08090828b05049da40eb80260aa404a8489028a031407b88fd02ca071c2c880ea838f12249ad871921964d246478a6d090650c42dc88d682cb315c3d48d1e828b05140b292ed032e3a649258e8e832f0994a7b89531d190596244816504ca1f2c74b851914da120c8279431214e3aac2dc8e9f0a3e2af20b2c9ff1d31053613293ff188905162448d25194e347c28c81451a420534691844d150e2a2c28f85fd1a5105362fd822e828b121c68e844925da4f9469187832199041e24a8106809b03b462b40138026345c009804d1a3d030629c80c1084904f61468b670a62416a026c013009a00ba08ecd8f14a6365a060c7830f1e3122026c04d0026030408e8d21090e347497691b0809b004c69284e7018212242418519027a04e410e89a30a3e01342a889a4827b03040098d050482344208ec11d002236746cf8c670072507c3878785209a458208ec7a9002231bc28c8d0518b20d8c636826904822a72060c0131a3502f62fc8adf27ba2b82053c6ab0a3e14142398c3f23e611242f180e3148101b62fc8aea809b1a4434280bc805f00446934013805e004c734402f812a08ac009802f009a0514053814d1f6a03041028faa809b00bc09e811d020202540b2802f027a004c026806d038e14640cb41c799d23f442308476832f08140e98ce2809b004467c81971fdd00be009804d028a029c0a68fb501823eac9f88f59005e238c96340c19f86305c060942908922c1c20e8473091e1f1c7de849b09f6147c2f393b9052a08942c3414d80223f220a2c01303b63372026c013002201347e48fb51da604ac9f892ed1f56011423080c1089a08ec1eb8f59005e3e7c661404d802601340a28fb50026164407b8519048205320a2cca318723b62036c013088e159c8f390271f6a337424780370a324b2407680290e32432c3d1805f04120ed425d85a8809b004467c8c391fdd004e009804d13fe398a026d0190025010624192da802705140e38041009a397c9f880c1027a047404a8165002601b41028e7e80db3d548b88fa4802704f422484730a1601b407380831d0239341048e850a76004a036c13d023a01b40af826b1ea90596060844d0476020c0998165109d01360a28e228083071c0a28041009a0724663404d838e4fc40e38145008208449e8804c8423084466a820519ad084601481d324c614647d2404d827a04740e48cb719ae336c017826b25ba1464262872f26be439c38e87150e6e0132020cec1193e010455041d3823a03b40148bcf21f90136342868b0e8601320e4c11d0052454c046419781da146403641459d02071c0cb8e5f028a071c5c792c7028204ac28c80c11c9a3a0c13581c9083a3a1429d88e711e2147c2fc8e8a8393030422692ed047639fc1eb87f91985071e0088e88828b071c0a28197a7e2397a0a2c011028a325c0088027032e09b47b086391cf5071e64580411c99065e0088ae7192d057e84d8090828b464c64b410788621e543d384bc80db04f4397873721f90136095901b005e04f40838633030a3d3c0e44043915e45cc43c404181da2db2008c04102be347c02680111c7200c40e389b700862ee423e8e4280870254020815f1a3e071c0088e3902de1c5480f904500861c743f5875304fa26dc810814500da06f423385791c8617c44e881d302924ec410d895726f9057e0208095028a00442338089038e057c70d8133052213142448e390906065c71b8273130226dc6894197883e404c969822c82bf00440368041038e320c04a8145009a)) (q (ReplayFast.packedGroup 6 0x34820a6d3cf00b200142238ae900b6479c2b38225036e1abc6b592ab0f061e24828814d02ca12640e982410bc5053624191e7083e35b433c89e10e9a11ec2d98a8a81d7004c07589831a4503ae9f88d16818318f484a40518d061a4461140418a42441c061840504ea31ec07540338a1a13044f091cf0b662b62009c095002600cc02880c100823304671822b199a09744a9404180a200c40098033008209949ad94f70e32088465d4041800a00f402040c180a2004c0198095018233041158ccd19d20974241924709b633d429a80dc8183014401880130066001401e80c1088e4f3c01b80dd0a6a039433c914321da09e4020935b18421c7438a84830fbe407c65d8ced013617f424640419966010466440e58c1647a206ec44700b6159c70290350b450306028801300662e5ca7080e480a3004c019800518da31740288c65218246ec23090c30a421e0c3c4878f20a24c5c2188553091e4c2462c8c67090613148c6815718e10146009803318da31742a08afd083e00146338483252e1e2c3c187890fbe41440288225088e4f3c2b38c5f00b640a402c825f23d631c414f8525231a1a1c63486830e9a2782028c013006631b462e8c6b083a03040288c5e8183004c0198c6d18ba120c94b878920a20014061821f08b2055c638841117ce28fc6348af3158501461218a6880670014019803100a2030406e862d029a04f609e8e8e829b001431686af043207c206ec0950456037472b92471d4d04f6018823b04ba0ddc7188f6a81bb00c400281f10a42086c11b40c180a2001405f84490775014600280bf00660144060862d089a037409e82650e0a53dc4a98f5c827b001401e8031002223242a08f451aca38c47a140dd806601440608005017e01bc2f285e7089a18b40b4803d0c2a419435c83c7053d03065cb8005007a00c44c287830f121e343c790510e3e4d6c0608521043639b406e8461008a10c42479309027a05347c68b631d8905364c2878d0e3e00c4135935b000a00f473681510d0a398a09ecf4316c63aea06ec031172e26143c6871f26b6001401e8f411f0e0b44135868502a103060028031172e26143c6871f26b61e0c3c7803d018200c44c2878d0e3e4d6c002803d1cc103068028e6480a300cc9768449083a2e5c244814d151100ce00280c11ac200cc0288d9301ba18b46ce8e311b490376060800500a2364c6b080dd1ae200cc6d58d5f041e36748df8e310f163694383821b1b664f842ff859281bb2d2400282191b56481c3c1878f236209a46c940c1800a0144060813d043618b46af84250f061e3c13480dc82af1a1489140dd9b2217ec06e413d800a02fc0ab80510182357c20e813d084a1e0c3c78005045e09a698b855300de1792117c5fb1b1e363406e850d0a4a2b6209ece551b223dd46d140dd9ab2365c826820f115903060028051027a18b46af841d084a1e2c3c187890fbe1e3c82880c101ba36446248d6e81bb120c002821b01ba39b40e785171ba208ba06ec0bf1bea416c2a880dd0aa62bb498b85f91b2d03066b58d8d0182366a09ec00500a21abc13482191abe416c212813d0aa61e0c3c793171ab2363c6c68af31af1086605f821884d3354c6b48f751ad9014697687788027004c0288c9484831ac487c40518026090402842678d0a145c68c424181ca099412094f712a63382120c0e504ca1f2c8bb94f70a6a2c6c58b8ce71c0a4f3c8a1823300b24cd2072c005007a321a009c05101ca004a11bc031000a3e247c78e6d08c2011424191bf0a2e1e0c43a878f1bfe3b1a10dc0bf046d004e0028035036a004c10d423ba66e1c543c794f721a1086e64d821a83e33e247c78e311f290396072805082a317e414340e58912001401a81b500264fc40cb905501ca18b4002852127e202fc053855b1cda398c28b89ef157d03960028035036a004c072848927e202fc018841f01121abc82a916f0f0605442bc844d046a166c811874705a60f7454289dd00de00dc52a89c70ca2034c513870103e105460028035036a004c9f88150843745bc993878304b2407c49292cd1d1d054673081511cc90536002803d029a4152028cd2518ae001405f805102af11348464051800a06d401a8013017e12241b980511a421484053855b1a46347c9018d2880a334748028d231a3e42dc3c84013817e0144224858b0436016c7a9801302ae407211bc169014d055e2908156844b030c223816529e630ca10fc00520be030c20f8c6b0a7243343c587830fbe27841178cf118e214846fb86ab040a113a10cc44d043103160da8273274e3962002c011000a0314722421d8052158c10b8ee8833b2d8c70d40c5818a001471c40c58476067410f821d043e089404a80c5000a09fc00282490906001462d92ab0f0648fc6a28567088e05945e9843f242a230a112c0051df6351c6578f25006226dc0b780390d3e254c38c85351e32432c8d78e04843f001404a90932146416c9e885530382316c6a292ab08c248249b4419d847600140ce82690906087c567821c843f087c62d419d8af208ec002809527e22f8c11b822b044a416c69e819d0d42433462d855300661e2c3c1878d0072084c79e87070f421c4c032858f0bf212b425a8d5117ce352423292d68477001404a826704de09f4241824104760a04976821d0492120c0028d3d1a8a) (ReplayFast.packedGroup 6 0x1bc38e87150fbe1d4c3a18e5f04ca397c003923f1cfd001e80f80050a4201d40148039220e02240b284470ace479c24d849903a6450c14d85e304f21ac4998906108a2115438091e11836307404a80dd1eb614d41068aa7038a001c2e382bf03623fdc0688756812b06dc87c4075998e337c13285fd0a2e1a1450b90e515c2333c1d68399134e35f48994051800a148487886ab21da014401c802900de1c6438d90cb20a242e45f48ecd094212143418b551f310146663913319aa099404886610e29011602d80330026016402080050086148402880451cbe0874742406f89ee4214036405180b6004c01980590082010c6458961000a43c4036871b20a21c64865871700de3b0402884a080df00a401c800521e21c5c10e8ed1094212143418b551f3901b60148fa30ac63b0202dc043000a1484883801300660164020805b19ae3de413285630e3a1c543a9806d1f7217f4037923f1f4901be6028f79088e4f3c2b3914317a6006413c82c305820f9c1068f9b018a3d52036d0ed17d23e9202dc04100b200cc0098cd71ef208747d9404180263a1c00280430a420164019801300b60894036807500de09ac8c48029008101d673f87150f1e2fec153923d262d01be8848c8a80db14849f88a0680b70014021805b0186016401980130129010615486af011a43fc0208e4c808b336c0228cde80b7030c290935d0822016c0d081c703b501660098e870026010c0028521017e086c3168e811d0a3a2c28b86850cbe0162022c5170179010e0198013008601b4022806f00ea3ef466c8f7b1f4e238c2b1407588ca01d47d58fb519ba1254260850d01364fda03ac57901321254232807520090266232800519aa3ddc7d28039005209942b184c10a1a050c274871516e63b3413c901f1f321d0404c40eb8bfa232a022c04300260114002806d05521abc10c8579008600cc0098e8308ca03ac802849500eb1e443ca879917f61f04389872b00ea335c6018c07118e4422075c00519aa2b1c01c8029098214340a18b73137a3b3203ac4c10a1a01d2036c0131d0e01b4019801300de03ac742406f8086004c7408e83000a1194260850d1cfe401424a87950f8213cc350806f0bcd01b6021801300da01167de8fb51f561194260850d092a0114218809b8f2a1f0403ac64309e501b6021803300260014036809b236501b60028e8100da3a0c0028e8b1cfe292c802879102621ecc764886680db0aa435780c30a4a53cc20883fb00de380c5dd91bd01e201d415486af0186149420891d707f601bc5dd85e50a620382021c033002600140218225088e4f3c8f38037091e3a1c9768c8b0ace01b472f8e830ac6130428685070e2901b67bc8fb104ca11945af84e880873a14743804300da03ae645821d1cbd010e03680050186010c04ac0951d0902f6342865f0179010e036809b000a030c154816b00221afc20880431f863eec7d984c10a1a2dcc47488b706024f8c300404380da3a1c6458043224d026e74280050a4a030c04ace871d16197c00285f91916010c47a86f720d619cc34290cf0fb62c4a036c005017e11247428473000a02fc29288cd0cbe3a2a02cc8ed27ba23aa019cd1b0027004c01c803300b201b4009803300b2065c01c815100db073c1024059800a01b42908095002600cc115805901363e245f482368137016404a822b0e0a026c0758e4881370014290802d0f1a1e64955916f1f061184408870d2811016604a822b1cd2025411587051c921abc075878d20b24aac4c28f8d17da14d49e781651c0a01640e981ec80db004c019806d0136065c0e7813c813702541158e690e0a026c7a08f4517ca3d0a04dc09b0f322f54732409b8e56026a036c095002600cc115802d00ba05340f882070e1e48840368dba840f2fec3c2910925560dda102ce992072395a0f8c151039f326c74c93270f9204940b4d10f1bf50546016898304ca4d6c993869f0e3214d48659221041238145c9414d812a004c019822b00ba05340a88f47245601b47cb4151829a0254115802d083e1c147a28f4309064aaca7b850d09821e0c8e785b71029053604a822b1cd203ac3c694a681d71c7c27b92f31cc64dac9f5409b8e3e13dc5a28279246a3992019c0330026347c9558d1d247e1e0a02dc411231a165c8c140339a4a016c009803325423452019c05b002600e402e80050066148404d8225088e03748768d6b0c3e39b40e785171531026e0168d5f083a10a43c68713013600b46af84290f161c1c29080c326ba08140e386b101d6120c0a68daf0a2e1a1455d89fd15b5053669485170bf22b62075cd5b1b36368410985f9233900ce02d801300ba0014019822500db111c06e80e50cf100ce02d8013005a01740028d5f083a10a43c4878d20a21c4c07584830066090c1038d6d0a1a294c31189f48067120c01684290f12414402e8005018601b46d180330a4a0542036c0050186120c01684290f12414402e814d02a235740368da882a329d4529905b051a39f42b6827128690536002802d0a4a3484019c48308521e0c20f803281d700e46ad904b1b35026e6a9904b1add016e692801301d606dc22393cf0ace479c02d8ae900b2053404d81650932074c2f186b1164243e204dc039088e479c016867908f6347c24192ab15161e0c3c6901f0e264884159809b08ca))) (q (q (ReplayFast.packedGroup 6 0x1a449b883e5025a0e243dc41a3801609d40d18c8284eb0a8405c80ad02961242131c0d1045e33cc6698c6f098204bc0198274844f002c8924009a2ae0e6491b400380060024a564205845e04ac6419133023605448a68e0b0296007c9d4402f8982118c2d68087083e00c401794ad16061c7c3c180930b7e10aa0f6c0d11921071e0058259038e0814666910d04ba33020e3c2590016099413594d303d9034662b8c95038e099406841c780d6320c64581a3991e04ac50640d18016321a061c51f038e0a1a038c51f04c5002e64a81510176468c005822718cd002e645800b0186089c634400b80e2025c57f8afb18d6319400590cc80e3322c04b815101760aa40d180c318d2319c260807118de1f3c14b939921f6320c0568c65006e04ec84f407182a2322c63380bb00e2120c0618c6915f62bfc068869118c20f2462e92970016468c63240d18b5a322c6338483018631a428684c1083e28540018b9e80e3054405d80c3044e31a46388c670982143c0388c6f0b5a1a8c2f78d0d006e015c0688c6480e3054405d807084eb143443940c382a2030c113c0971915030e05d8b0115fa030c638851f08e605841478226818709d41178c6f0b5a01ac64180bb0516468c0568c6502ba108422f8c810116030a13ac2751916025c1034287889e11ca0f1d2ab1b15013628c804d06e6251a0e5d4a12555055603589ff03a501ae03581e301aa01ac10381cb00d606844cc81548477049450641ff88be116a0f1c06b040e08ac03581a0839701ac070415581ba01ae05c81610a42264c035828702aa141428191d3047501ae0aa852300d60c6c4c9836b0a0501ae29180b9287a072c05c852302aa0584a608b95287a4af400c801f114a0d44035850281cb36ec8ad406b81724af4010801f003201ac0b0899303c60a1c885849f0c3607fc05c950f089e03942d241e382aa148ca608289132602e40ef816106d62e541fe81ab277e02e495e80210032007ca1e8161114a01ac1a181e3049a09cc8b481368513148c0aa8502850f02e4a5f42858c6a1a62141c0ed1c8d0a06286930680d34bcc034871884ff4aac04b878d1cda1c7c2b1427da346113a136c2a128ea1242134c26d025e09a213ac2a101763b6c10c4227a0ee058c8d1828b089e089c16c42718a2634320b1c16328a909be00591c084771adc0b1823a84d34ed4829940284c71aac856426184ca17c42d68087005212a42b140d188ba0342120d2d50d7a08ee1ef80ac846f39bc2418e72845f01e4675422589824a7a0bac93314b205d44e14109898a10a48a781090f0500ae106802b04be17c4954903084432ad482c421f807e453a10ed0cd0ffa51e43c1421b805a146400640858f6e4332024c60b291d011e8378084801b4aac24180ed0f1a1eac389848f283e00dc220400b892a1174241850d09821e0c3c4878f0f421e9c8288945085e0d9427984b709721374005800d008e01241e686750c4a0cf49fc84230ece14b4301400189820004982421985160a3c8d1903b00e202b401086a4820b0a5c87d80ad1592014c0ad89d8802b005422b8104800b00144d64213800a11a207fc00501fd081e0028cfc840b001463e41f3800a0a0a0f8c005050907b60028c7683d300146e741db800a371a0e9c0051b71073e0028b50838b00145a941b1800a370a0d0c0051b81065e0028dc882cb00146e64151800a31ca0a6c885056e22620a1c8b3117a129445a413d827a23642568840827b129c252884a80df4b2438d873b00dd04c6010923681c300146e540d5800a36f203cc0791cc6001464780b31bf2341c33d8c8e81a31254754894480f3323c74c80d11a3e01e406e8131006a1cd40da80e122260a6402580b51ff6518c06a887b288a4c0490b877f17f104c668791130e6a02d4a3182731016195c61288951869035601a804b036a00948898279016a17c4048938d0e3a08243ef807d206214d487581e901aa1b3498088da80f317c403c8131009602d439a9113089a3fec13c8299027a2f7c5ed8f551ab600c4047871d0fbe1d4c81882c1058614d41048083203a1f6477580f107da3da209ec04b016a444c7fd87350be216b409e877328ce1f8438f8b91194d04f613c844d0be236046048c0520d2494c104871d01061f7c3a9901d0fb240c41618f0d0a6a0fb40788fb8826300142f885ad1bc6341c929871d0fbe519c6fc407980f23954a498fb280f317c42d6807904f2444c09840798be216b403c8f5516c2356a03cc53b041e01e42e14131800a378c95a8d0681e319a42d540dd800a3712068c005191e371439a911306ee518c0688dfb04ca30dc40540d186ee518c88987351b3a2cfc131880b1af50316a4c906f084d02668388098818713149418e5a817b0f441ef86fa80eb16b403a409b8fca293a04cc5391bc9025684c9174811326ec4ef817713b501d62f7919480df1464388405b84c24dba02cc39722d204ca007c20d0056432c184800e80a321a41d688f6808b4c540b7403986b207cc854402f883e4712008cf4b1b39001e29a80dd172d001600880071d1200e4002802e807300440038eac800b001401e8007002200e2021c4d5228100be003802e80833e442fe8ff2807339ac4cc8e9a806700a40188c8a8027182c25f400780263a1c009803300b2010400280430a42016c022805100ea) (ReplayFast.packedGroup 6 0x2e341318c9b1275041605f8107028a02ec0ac815b051e02cc00190fb27320a5c01b8dbf015a17a409d814b044e41dc082832922be151420e8213089e0824986834f0a162a44244855920b6179c2a986a109fa0a040f681e90b723a3a0f4c1e9127d07b624481ed050e1c343c7813d08690a1e03280ed1c7d07b622e93f7092a13e43ca4107817e051408380bb21f600840f6428192862abc2568a92845f500405f41e18a26147471f4107817e02ec8d480bf020e02cc07b41c79a92025c78741c39f4e025c6c741a59e5a3f647fc80ed109a45f4424870d0b9a32fa083c0bf0386041c0a2815b0d76078405d80b3000606940e3822f0a4e4d1c5ad8dbf04c60a047968fe513fe3692140c6a315a2257c13dc0ed1e39098e7898fbd1f56381c6c3422f817e02ec20584d1091215441da89ce838f02fc0d281450386041c0ad86bb1ff2313c6d88fc91fde071c626826f17de3a420d2c0bf028a070c083815b0d76078405d81a5038e102c26884890aa2273c1b9803d1d11071e05f80b30006149c0d880ed0a3a071c4af86c90da2256c1a58936836306c46a741a5817e051405d85ef034a149c5ad88e9109236fc25588e0834b02fc2f785ad017602cc001814b2896102c0d2825909a2122408d8551139e0dcc014803d066a437a0e3c16b01da14742938958838702fc0a281e11d4a02ec0598003045e070c223822b017e02cc00181c704c63ee478b931b1b15098e05f80b30006025c5f28da0838702fc0598003017607840a28ea5045e11cc293814b17de070c911822a845f02fc7f890011f961304955850d17ca118c3c18fdf0f42111c9d0422b9f5e025c6cb4107817e056c11380bb02b20a3c1948107183e314404b8b4e820f02fc05d8159051e05140ad86bb044e0ca408391a90cb22efc0028bb7178e17bc56b4107817e02ec0838159817e014c0ac80a8820f02fc0ad822701760a3c3fb8329017e194c32c815b028a1aec059800301da14741158107187a303404b8b42820f02fca2986590d4630bc01f845d092a12bc083422b92ce253c4b586d513fa25b2113c2a90d5d078605f80bb03c2471a109c0bf28c211ca0f0c0bf029602fc05981450176149c23981e1089d081e6ec80be840b36bc79a8fed28623f1a0f0d1a3017d056e05f80bb0526056c05641db825e073a0e9c02901261c5438d878f0e764fdc89b8f18839f00a47c041c7a35602fa0e2cc11172e2c9c7b241c1a8e202fa0d8cf15012e3cda0cdcf0b012e3c72077c4a3123d037e09e88428197212441e82bd1071013606f806b009a04cc14880cb22a1037e05f806b009a04cc14880cb016a000c07b909709120dcc48440cb80d6037c0658e3881bf01ac06f804d0266066c0778002833701ac026813301be032c05f80b5016604ac28c819b089a397c742886310d2147c2ff8e8a833702fc05a885c81df04ac28c806b00ba03b407b80ee81bf3a04065c0bf00d612240658003016a4c8c840813301be217c74c925d1726113442e40df817e02d4241885e8197032c018806b29d6109c3c6871f0f9205bc84081451c69032e035805d01ee013405f89ff01da00c484081330f924bcc41b89070e3202ec8658e6322fa44ec6ee84471725013605f932300d603dc24481b108de032c68f804d1a25032e05f814502ca06c4237907b0d423ae42368489264601ac07b800305ce057427380870052037c2168057200e3dc424d82790aa64414101832b019604548488de102360d9c0cd83ad011a1c7438a87eb038a071c0e7905503820ed40e98919126220944ac895d07e617c426785b30ede084c3b141d389aa24e40bb891a839f245c4a381771269070682a81cf1936070474d41cf9f6e07047da41c7891208b44a3894d126a252449786db06ad037e0d8846f01bd032e05f8003005205140b2848900d603dc0ae835d10f604e404681130e3a007c06580c70fd63b2c4bd8279049a154c0e28903121237ec82a41c58006464c7258591038316b42f885d8836302fc03591691c1e388206fc0bf00d6057475c80df21d239da0d0c2651935065e4e08a0302e6248a0b2c0bf054205920b6c161093d059605f815d00d602bc8a3801f1c1e39da0aac0bf01761bb20a2c0bf017602fc0ae91c6828353ac99340ffa02e02fa070c26503c10376224800281ab05140b6814102f605f448940bf81ba06841038155040e068405f81970456081205fc1a1017e000c2bc81c101ba4aac3c6871f01aa158c07040bf834203740ed81c5039e09bc0d880bf25da059404380ff083e45bc3c194ad01c102fe0d080dd03b607140e7826f0362112428684c1091203fc0cb9291150e074c29280bf2772071a102c1a101aa4ffc07041ed851a37bc5f141e98a9a12cc2538ad4838f07a40d080ff2699068e31a867082a30ac44f1412d825601ba068c27b04160b02001c00302a102160a58e168007000c62b4033810a501a001cc8f000600cc0959133040a52ec6414033992a04b46208c8b00660344049871b20a2068ca038cbc834732542da8c8a825b000ca3a8205045e322c64a8c97090603440178c90801713041404003825a315c64a8c89044e323c00581ed000617c464340038d2216b48f685c500061f5a096cc951916002c131812d04b2071c886854a825b002c13a8c83054243d41a980d1034631a462f8c6718c2)) (q (ReplayFast.packedGroup 6 0xa9405f4303901e02fa180c03d21e90bde8bd80be85e744bc05f42eb9c4202fa174c7f1017d0b9e89480be85cb436405f40af815e02fa171c03d174d028605080be80ab015405f405380a602fa170c03d1ae10b6e01e8f8e85b300f47cb42d7807a3e52169c03d1f250b4601e8f8a859300f477e42b1807a2cc2154c03d17ed0a9e01e8bf4854300f45f9429f807a2fc214ec03d1f210a6e01e8d6a853300f47314297807a3bea14ac03d1cbd0a4e14c80be814b029405f428f854202fa146c03d08310a2e01e841a851300f47c64277807a09da143c29d017d0a0601e8e6084fb00f45f54247807a091a11fc03d047d02d605a80be8097012c05f4243807a090a138c03d1aa5096e01e8f46847300f47a2422f807a3d22058c0b1017d02e605c80be815b02b405f40a9815202fa055c0ab017d05760ae80be8297052c05f414f829e02fa0a9c153017d028e05180be845700f46b94219807a34fa0f6c03d1add015e02b80be833b00f473440ef81de06740f689ea82db02fc0b68dbe8427084c25184a71089084e46f84b11085081e01e8e3483e700f473541ed894e27c20e9c259286e06620e3d163017d047e01e8419216a047a0e1cf330be23cc2093c1272885069601e8e6481cb00f46dd80e51f2d067625884ab13d1027e01e83771f063e347c58f91013e3e3a0ccc03d04b5058e1a887d882c302fc02a81f9015505566cd8d4b1b46364428c80ed1bd104fe28a850d1a8d03be48e80ef1241041e01e8311063a106a06fc3270642059a061c90d121e16e448840bba2ae02fa05bc03d1a2d02ce01e8780814f00f477b89b71a85025e04993371d9101be05380c2807b02fc03782a90d5e02ec147820702c601ac0f68107007a02cc90b840b012e01bc05b80bf02c6041c037803d01be24b405d813703e62172059c0bf020e021c06f80b30006303460c8b9b236a3bca04bc239226901be0838163012e02fc05d806f2346074a037c0bf0176471c037813f03da3c5209fc0bf00de02ec0ce813f085a2ebc15486af051e172c0cc816124e2055483b81c6827f02fc8d18f0a80df02fc06f8107033a00e405d8163034a468c05f80b30006041c964871b0e7602ec14780df17fe3b34262813f00de027428c81c302760f8c2bf81610152147c3418be10425069605f80b300064c6c083419d817e02ec083816301be02cc00181a5007208bc0e9819d04564c6c78b41d3817e037c08380390166000c0148f0d24da3e920cec0bf020e02cc001808701be074c9648e1b1e16067426282190f622b4c78a41d3817e02cc00181070052037c38a87190e361e3c8659051033a53b472d928908a65024766419d820e037c0ce41a5812e041a0b1ce87017e500405f80bb051e0a0413e82a905d606940b08163186e0ca20d2c27d186e02fc14580bf01760aa41758281051e02b486c80bf04e2280402980df017602b473880b31c1204ec0f68003020e00a416b81a504b202fc13e810701be02cc00181b303a50a0605f8287017602cc001827d020e037c7938ed9268a03b438c90cb26720a02143c0bf017609f406f80b3000601ac0f6840b1db23f947f784cb234a071c7e894f30dde3fc2140d1a31fa109f606f810710ee09f406f8e2c84fb041c092806b1d4202fc0598003020e00a40054015a0360054a1d40b7817e0a2c05b8e12820b218c0828836820f041c692426395ca26c420989ae820f098c0838207817e02ec76f41f3817e02ec0f941c7817e02cc14591a305b208e42274107817e098c0f682a90d5e02ec1478107242e0c9c13e4107817e098c0f6806b0176102c10381070a4a487c3348212820f02fc131806b0502081c20581ed0176154435d9135017e015c05981ed000608e41a79461038e041a140c0bf017640ec0108cfb017d041e0838dae83db02fc05d81ec84fb02fc154915d01760a3c06f80b300060ca45928b3f16722cd45d88b4c84c7013405f826301be02cc0018d991a6a352409084c5253e360a131c4e704c509c605f80bb01be1a045004263817e02ec06f828b207602b4010805328d2095a113cdb7299636520f9c0b304f907b606f821883d30c4c93441cf817e16b402b86a30bde09c20e3c6c1038e2acc3648aae838f1b0c36a8ab0836326d44bc81b10dbe1b5c53c41b192f229ec3728af083370c6453b41838c021fbc3f987490e1207cc1818cb882b733fc0c14145817e45e462a41079b16365c70c8db4820b05fc42d40df817e500406f40fd8a1a13040e740df817e037c08380bb02b202cc082816b21aa03f42069134820b02fc0828107028a02ec0ac815b051e0aa435781991c16052c2928411015a07f410941998362071c0cc819b1a89071e0e38f2c833302fc0598003007e4fdc3c887850332098c6a18f0d0b5a021c2ab4199817e02cc00192ab1e4e025c6a340df817e041c0cc81450166000c06f80ed1c7e38ec71e8be51c71037e05f8145020e02cc0f4844f033202ec6df815902b60a3c0f68b8b0cd2122406f41fd87ea380c8a54199817e02ec0a5819883db02fc0a28107016607a422780bb1b7e05640ad828f091207b41b9884083db02fc24480b30006025c0fe81ed045a066c78784431e1907b60148843011a04f438c86530cd2432c194917d17fd07a605f80bb0166000ca7981e9107e02fc059800301da376c84b41e98912) (ReplayFast.packedGroup 6 0x30452d862710021d640fd860d0c1218fc52a81b9039a15dc1348277007a08cc1b08144839b003c23680b9016a11bc52c815f14c20bec52183310dc228940c18a5d0182296c31388010eb2073437e855104d30d9c17841b983f615cc2b881cd0bcd03062ca80c08307154c2e781f50b020f2414082af14060bec52192870ffe1f349bf855f14b614a40ec94d482bf289424685e50792297414085cf03ea0abc501815f14c60804532818326fe296c0ec859f0839060e1e587d30e9607c20afc48d07920a041578a0314ba173c0af81bd03aa07645218a5b0c6216e42a1415f869e01fc13b823f0b3e115c52d839706ba16e44ca815f1e6d003e237846d016a02e40c18a2904d217941e48a2d05020aec4fd800f069e06e403f8277047e167c22b8a2b07320e5c51989890b7205f426c8f2683730aec4fd86e7041206f40ea81d9144228ac19686310af614ac0dc83d905de16e42f887570eb228cc3e688170ef60804331855d146a0c1c91392e30d4e14446cf41b986ce0da41be8a23146618d434e400f87920a0415d89fb145a179451486e71462160400781bd03aa076451085a3213a0f940e1400f93f60f2414085e500fe09dc2d18367001e28841c987f5037208fa007c53514624274007871907be442484b892a84d311b4237818314521b9c05a81fb091a28c413483d7057627ec167807f047e09dc2bc834106ce044451042cf87ae0aec4fd81bd03aa07645108a2b0b0a0de484e8a3306ce1542134c18308da02d42468a3103f611bc51486e701721bfc37e8269057627ec17d8a21039a41945158585059e26241bdc3ad02710b3e1bd909d096a06f403b892a856b0ea41d690f3059d073633e80b508da0e541ab84ff25aa0c9c03f81d7039a10f2134c6af04b60a040bf835701ae24aa0c1c46f08da02d415a83bf04b60674140839507920d5c24684970d0612641eb86fd0cfa13fc96a85cb064e060c0f682d305b209a414444998dce26aa24bc1b10dfe0f5a246c59909190b564a084b51551054616a849702a2297a24bc2b3056a276a249ca730dce1b6c531448d83f60d3c1214467831a0c2a0a2c5e902890d861b08466809f05ac05a848d01da02d4244837301ee013c4a3440390fa100c469448d8a3214546cc44038a4e235c20182bd1165092e9ff8b8882bb012c05a83c701520d6c43d848d006a08d404091310092124c125828f004a03340ae846b132e487c40983d68927445c246449181ba0e52246c19904ee214a243c34910e108d601a80b5046a1134040435b809602d4055424781022e7400140fb836a09cc05180e3049e51b4211835b0932059a02ec05d01f503de02e80f684870174123423f80ba08fa03fc05d0485000e03f800281030204001407d80fa000a041c083000503ce0798002846308c4001407b80f6000a11ec23d000508a61148002846b08d4001444d889a000a05ac0b5000500d601a8002816302c4001404b8096000a08fc16b023d016e1b3805a80b3016409c4127842e049a034c06903390846108829c89032e5c75f447ba0ce0672110c2210339058e329816288f3085c89c4477a0e60672234d2290339119e147830088cb085c83a4461842e4102100c6eb1ffd014e029820088b702e4a874459a292067203fc04b00fd0206025808080fb012c03e445785262c32129c28f04a511561c48c2c88a70e24615445187122f5a227c06b02ba386a10bc2170339111602b8444882f0e24600427d871209f21c6c0bb071a105a006c5190019086610c8d4d04be34f21accd2f1a8604841ac43d587aa11261a3828a88872e3484b82650f9603b471c400d84b60a0414a802d0019067612d81a7016e0a5492e819c84b7110c20c41a7834e0a62003c28100ae4f3c02e8295000e096a1ffcb9704b70ffc12d4419883201ac02e80f70891106620c841b8532106c14a802d0016069220cc28100ae0fcc02e8489083203dc1e68840889301ac24483cd08322102140c28105320a545f2804d0349110e05c8206888325fc9eb80ac887f04ec1814327888e0c9a21cc0b9085d0ce6001828f0671016e1f28dfb20fa016a07fd3a30ac502fe0169109264e1c5438c878f2196502201ec03d01fd021604280be8483090405f4437a18e02fa038c071017d04c609880be84eb02fc01e82748013002405f426d817e00f413644359b7e02fa02cc059017d10c601e90aa808300f4020406d807a01b2003c03d000d069e01e81a6885f40b405f442b807a19ba212cb39017d06060c080be8847380405f441b807a4faa20cc03d1c95105e91b80be882717ac05f4411969602fa1cec39d017d103699f80be87d300f41f4440ba8ea02fa203cdf1017d101601e8ec287ff00f48084077807a01da1fec03d1ee50e2e01e838a87f700f47eb43f79d6e02fa1fac03d1bf90b2e16580be864b00f419243f39c1602fa0efc1df017d0f7e01e8fe687bb00f472e43d7807a39b21dcc03d07710f4601e8636879b00f482a40d981b202fa1e4cf71017d0f1e7fd80be8777101c05f43b789a202fa1d7d271017d0e569a180be871f309405f4389a8a602fa1bfd0dd017d0dbe90b80be86d745e405f4365a8c202fa1b1d147017d0d5e80380be867b441405f4339a22602fa195d2e7017d0c9e9c580be86334eb405f4311a21a02fa185c03d276d0c269d080be854b)))) (q (q (q (ReplayFast.packedGroup 6 0x3423680b51f96086c7f8400d800a11bc23680b5017200ac1408395007a003405e80410dfa033c1eb404181b60d44438400d817202d4236846f000a00ac01e828107920e2435780a30bce01041eb86fd001a0fec2b5866908260ebc20d400d88da003405a40418bde2a5c28d829c807b11b405a8281072a0a54016819d017200f407184ff07c2059c02d8327008207b4095828880b713fc96a921b0c2e1f12020c295064e0b4c0058288807b11b405a846f019100ae0a880a30112085415e820d057229644e18a0302e226541bd8a63001f093409c8a4906ce0e9c1e28a430c5e0bbc3ab87691e9a4f62002c46f08da02d405c8209001e09e4051802b000a01042468201079214142f18063009e00f402d40638502018c03b85f11c8501de7978f1f1a9e3ca45e18bc504dd018e78985f11e29010602080b9016a11b4237800f014600ac10486fd01aa096c06b80631a863c4c2b185f100ee1c62031c0b9016a11b4104800f08de028c01580410dfa035406b857904b6390c2f880e900c626dc34f40e984b617c437e85350b76168c2f08d4f1e2a53dc79440d784b6035c0748f311a96070c2dd85e1244e0f2478d40e98bf615f42fa85e11e6d035e12d80d70bf6390a06bcd4b153e3c4206ac00f08de028c23680b5019302e407b80bd811a05d448a817712790236073817502fe05cc4e44041800a02e405a846d08de003c051802b0412154402080bd0192023407380670e1e2fec0678fcb1fe236cc01692c6819f12645718a588193010405c8e42817b00142a880b5001e07e41a7828506be08fa059c3ed152e1b3c5324041800a02e405a846d08de003c051802b041202cc05e848d04020f242f182810bfa010205ec209017202d4236846f001e028c01580b3000a154404680bd05020f5c1e4906d0d9502f605a80e700ce1c3c3c28bfb0bfa158c0f18da0816702d405c825b0bfa17ec2f88d511e6a057c1329226811b03540ba83ad0932065c15d83d6800b00140078279041211bc23680b5017202cc37f80bd091a0f2402d8d870396367202dc2810052016c73c80c90e1e2fec884808d04b2101c0d940c980ce460413d40b3816a003c236846f018e001405c80a3005602cc75740c789262a8a059c28f00830f5c2f880b3008227fc7e640bd816a0014236846f04121bfc24683c9007a0286026804e807b03fc1404005817202d4236846f001e028c050802b03f209e4104825b007600f406b8a9914161b9c06785fb0be203a40eb900321c204241218005165e35446a786ff0df61aa499a81b70cca03243104005816a003c0fc80b908de11b405180a10056082413c803d01ae2a64373825b0076033c2fd8a0b0be203a4084824303ae438480191090e32432c8c0800502be1bfc05e848d06520f24063840d1e3d057e79d83271e4104261a782330dfe3cd2074c1f900fe08fc147828706260c3479d8be103f9033e10480ce81af02e405a846d0412003c13c846f014600ac01e825b00761b7406280cf9e72353437f9227091a0f2478e40c5816a096c05c85b90bf617c4031910922ee1c6478880779e2a432c19391811e15018e05a80b91a86352c6a7821f064e351201ec25b0076422415f8a630e9e2fec3c291091a9a350c2dc842880770aec72185bd14c500ae13c8209152a297c4e583c102ee096c844802b155600ec1c089b71c86029c10c8d411a8e4dac2df894b09b2386c1a981088077422412d82c10e9e2fec3c291091a86530c6a3402ba112096c13c8209007a00ac50482c1049a0bec3a78751149a29145fd90cb05be0da4196910900c60fc4596803a8057096c12c89b70432404c0da8d4104aa4dac1cd8e1b21062682007c46f08da02d405c800f152a297c517802b007a01dc15686af04b60a041eb817f07920d5c4a0848d01ae1bf203bca0900ee05f40bb89a1056a272a03bc03d0d06082403b8aa9018a033c88487af0e31033e6a88d471a9e44742868d48818b42240678d4d1a86351c24180c4819f096c884871d0e321f7c8658ab900ce3d447894077945e082424682010bca0f245528aad0baa3c7c9138d4e807b1b943698aa904022ab2015ca5f145e0efc54a8aab00562aa41a7848d0bca0f2455282810c9e07d41568a09007a09dc11f8457072e26840be84d91e523c3479394931dd500f6555849314be06f40ea8a450ad20b7419687bd0eae1d643af877b019e0c140749351128100ae5558a95092628bc52f865b0c4a125c37f82ad1412051401e81fb005601fc0ec838702bd00ae0fb81fb03de28bc1568a09066e196c1df85790446168c32582770a6a1ffc400880708ae0e4c1b387490eb21c241cb8a4505de0fc40f8802b134100f632d8aab14be00f42bc815f00ee0b520afc1bd03aa0de4522403d84860d3416a400f841211bc23680b50172003c52c8a2502be2984370803d092e1bfc53182af028a16e42f88a5b030617ec1029417064e41920c1c5e5079202cc9138fe0828b3f2c7f88db301831354993403d88de11b40078a59017202d40af8a610dc228940c18a5d0182296c01e8a03055e16ec14a825b02230b844ff82da807b003c23680b9016a11bc52c815f14c22894370818314ba030452d858505f6290c01e814506ce04420a2c69d060100f6007846d017202d42378a5902be298417d8a4306621b84512818314ba) (ReplayFast.packedGroup 6 0x12c1ad8077046a02a40a7808106fe071c5a68b47043a1092040c0b902d6019c24180c701ae012c054813b07e608d401a807700d600c41328489019a020406e842711061e0c09288050f4245ac71440cd817202a40a783f3078e005c0b0836f0c0a18443098549019a400c5088539170d035605c804b0152053c1f9803500ee0d6c00b81b5038e52cc01240c780ce120c0b580c701aa00cc06bc01104ca034a019c067090602e402580a907e604ec01980e91caa43343c187890f4241448b58a5301ad03a605c804b015204ec1ad827907e61304226845b05f2055c3dc87b10fd61e8403a916b11f20c9c40240338172012c05480670a1a120c00b803300023954228844d0912036c04181931629036e11e822905c9035603380c709064a5c3c49051280e1e0c3d0825f01aa15043ee80b902d6034c02580a922da035e40282f901ba116a063c48300d6031c3b980d706b60a3c75140d784be05ac06940d582d60fcc02580d3a64e0042063c06b1ca5019e0b580c7002205ac063825b04ca4c9c2b187190f0e416438a878f00d6031403340cf84ca4c9c2b187190f0e41645c940c786b601e41478e9a818b2e4c74a844727ee3772033c16b04b653dc34f80b908b6232c446806704e605ac12d94f7264e326c38285fd1ed1019e05c8551119e09d42dc8ff10bee3fba032cc9b0f9101260b5825b01721224132806b00920ae464d916f118621f43c684470b421c4c21a88d900ce12b446840499936235a008c25b009a344c02480c50022368c6c88be51b35004612d804d1a2600b40088049042e17d40638d93007e049ca2187910f321e14389842709660192063c02d29261ff4a8a80c71ab24dac21540c99b3a364c5f28da4818f172c016841f0b5a1ff482c8d8f1a62089c3c14099850e054c05640499a4a02e4181814f00ae0fcc00885cb018a17c406382170132119423b90590a72154c32785550f161114383849d26c6164c23a86170092197432f824115822bbc241867516761a4a063c5ad083e366c6d18d37299a4aaa008c0b91a4e10bc06380c51b1a36648c88010818f031c21c8d26818f03140648be52556120c04486770f161e243ef9051018e116c75240c9a556120c33b878920a2364c22d811c818b02e40168017018a109406480cf098214349558483173e1e24341905101a603546ca82a505ee10441898d93023a149434340d5864e111c6d8845b0d0a36d2069c0c50192033c955878920a21e0c3d0850d0982120c05c841f08c6034c223830881a7364c08e85f1295a149441640cf819e132c6ce80d31a3a02e422381cf08b63682069cd8d064e367a067cd8d00ae0fcc69940c9818a363c02b844707e636646d2845b1a6a3a942628685005a145c5cf40c5818a3482063cda502ae099c262825905d24bec69a40c5807e00b44a287910f0a32aa060d1fb02dd02f64db80be802f1abc1b680c10236031405c80b5017a032406380cf166630145d58029002e027460583ed0a3e306a067c30d063621c43e4893b01da2caa063c0bd018a02d405c80c102360db406387c9061a0c6c438836d180a2eac0768432819302f418680c5016a0c6c05c88710182046c1b68471018e1f245d580c9019d031e186831b10e2031c59580cf81da251a062c0c5017a030408d836d019211ac46940c9818e1f24602850d0a32302c0358baa818f2cf45a0851900d62caa062c36d017a230a060c0c100d6455405c836d0c1a0c3418d80bd11a2217c062805d16fe2ddc5c1813d17ca230c338844716f9031630e804b21c200d430680c1017201ac1f9854f22aa12441b68fdd100a512446888d51186125422681c9187503065908b6516fe27fc5bb40bda8922dda02ac055052602aa059c2cb081e0dba046c161048502266cf8da717ca365203bc03501e600f2031c30d062e0a2a02dc16d0a1100f6118807c807705ac1da848901ee2e34420402b8c922be41378454801f13143da812102764a7c02580b50151003608c8112800b11bc23680b501720014006825b02a2028c015803b001e00f44ed89c30572280c1bd824d132a292408a8102807b0af415d89d313760dec1268977022a040c4eb403b93be0af452c400f817211b401580b5001a096c01d800502a2028c01e8215057a08345018a63001e265426c8f0d1e4e351c2dc869e801f003c4e1403d88da02e44f380c51e4e35340608f12805711b400280b5001a096c0a880a308de02e454a8a5f13c6272c19982b7042e0834504802b1556031c01e89a100c640543be805b10062aa4312833a80c70934618405b8efa1d6c3de863b148900f626c8f0d0282351a015ca0913960dec12689a1022a040c526400d800a11bc23680b50172003454a8a5f13c605dc0bf817d042e272c4a089a1014605445178281077e0e540208aa9092e1b941d483ab149a29141b48796801b0014237846d016a02e4006802b007a054402d80a3018e022405e8215057a082c10682b914b2270c5018a6302e205144ca86ff049a04e41d3804114920d9c5218a5705be0f1431782ef0ca2034c817402b801a0014237846d017200ac37d805b02220a5202dc1510146022415e82b914b2270c501817106f62652015c46d08de003402d8005016a0f5c7e58ff11b6600ac0a8802d25923f7c0518719007e0234912405b952e02cc28d82da8057)) (q (ReplayFast.packedGroup 6 0xfcc0ca818d1fba13c200fc0a9001a005c35f808100660fcc0ca818d00e63f740ba84f0801b00340a28d130d7e005c02c825900aa011c0da805b001a007c05b405b863e0c8418783190aa1007e35f801f0aa2016412c80bb008e051435f835f086e0a1434c863d0c8203940f2401f80b2096435f83ed008e051408f835f02660a4442d80671ffa06ec0f2400d80b209640a286830d7e029c20c8265136e056c0b380950a3615fc09d84c1098a0c0c05480ad003e02ec1438551002624a4006805b1db9059e0a28059014e10644db826517121afc2a880a70832056c0a292f30e3a1d4c02c8259017626dc1f680470d7e0d7c0b3911904221a6413c85f70c7a190462182c482b70164053841904ca056c7da416787360e4442d415b80b2029c20c8145035226da053c05904b20514341804b015204ec0ad8295014e09940b3851b025645d439b87b3076a13920b3c07901763eda0adc05904b2059c0ad80bb02e1056e02c814502ce05dc1f68047046a1afc9ee816f0a3a056a0b7c65902820dc40a1415b808e059c02c814502ee0fb40bd8035009602a435f823527ba04ec0be815b21020eec0b7852711e505f607384b300fa019c45e417b809602a409d83c7006a005c8b787890e76061c073807d01b60584084832882ef26dc14b41678062012c0548059028a1a0c0b389b70906145c43a8b69089e0b220b3c6830a3604ac5bd812b287d0256095809525e5011e02c8259017605340b38177045609c414d848305c2011c94b417782ce345402c825f1a49059e02c8259017605340bb81450d06059c20c87bb02e105de35f801309160514341805902ee03a4536837682ef046c35f8419080a05c417584830a2e149c469417180f20a720b3c25d136e4bcc536871b1ece1cec0c48078829b0ee402c414580b200cc1dc86bf0aa24dac35f8551002e01540a2801906be02640b4869906de18f4a4a41458d7e01642a8835f00aa026412c806b02de00cc00b80a9029e05a4142869906de0dd417a8fdd07a21b2c0c783f8826304c40a640eb86960202039c06b0caa05da02cc05900e600cc68d407380b200cc7408059006601ac741805900663a1c260851700b200cc5bc8073028a1afc342937b01d61004737827703b60352075c2cb006601ac00b86bf06de10440ef84411d120654176407380e611ac02c8033052a03ac743407380b201cc03586bf02e2059a0bbc4110881055e09888be829b26e444382bd117d04c64dc86dd0d862302039c0590066051435f8073219240fc1a782950aa20eb41db8fdd102501ce02c86bf00d605bc2c4405980e6051435f813100b2149c0f08551029a10640bb88b6829b05340ab41778d7e0ff41f483e702e73c140b6c483018d016602c813502d9016602c82ea826301cc098814482d318143078698829b012c1ad83c7029904c60b486bf02e601641cb8131088105d6835859d08e505ce0b486bf02da05c6220908f026105b6175829102d905be9c49121015905b6244885b10be0f341f6822c82d31afc0ab83ad02d2013429341698d7e05a41e6822d07da091442d88b7219205ec41e41698912237445986d311a5055e35f81570a4e059e0b388c1117e1b1445b416782ce23fc36f88ee82cf1b1c36988ec82af0164175829101eb21bc42d86c710d901ce0a286bf06160a3404083a50696055c02684890d7e149c03980f50a3a38f20abc04d01020d241a583f50a4e0f0c30b89550705053635f852727121ae43038473029a06c20a8c11b065d0536226866a828b05340a2889c829b225c0a6888b0dc61b7444c8201113505360a6832511322234370846b1121053600b86bf00d600cc14a8145113a19548478441054a104496f889b066a10041d8888b06820d1436c814c828b225c36186c90da2226c44c86f3111502ee05d802106fd04c6098837e80b301ac02c4141862a0c841454127824e066c36f86d315e9049e0cd8a7d0d8a29ea090c2651fd1047614193391d2504662b283c8822b224441d817f1115044e1ff82948223211c473889302f605fc13b8865074622e2084c0352065040e025841d03a200d403e40ff97822cbc5d782e3178e2ef4132847c81d326dc10c40e580ce249a06dc0350079034e7948f23019b0c9c9fb8f18818f00cc00889b701a50206165828a80ff005c1e394390151019e1658448809301e474d4001890634840008d1c806700cc69280331d3200cc05c806b002e01fc024804b06b602a40a7802b00ce113406d80e90105019e02583f30066019c11d8e2c80cf01ac019802b0172012c1e38031002e0154033812506de01dc00582d704ba3daa015c02b1879019e02583f300ce1202024c483006602e40b580d30f920124092848911860d94063407f890600cc05c816b1ede020406680d30092107403f80e511010336019804b018f0fcc716408180663dbc241816b00ce096c0b480d280cf02e404c8055002e012c03b83f317420dba019c0670172005c24180810832012c1ad80a90276053c06380cd00662bcc94b83dd0f061e243d0905122d6294ca03827d07ae046c2928409035e03a607981c6819b01ac0d240c78172020420c804b0152053c09d835b00ce01ac00b8077018e071c13e8d01053d031e05c8081083201dc02580a9029e0d6c00b82b1038d02060338483017205ac00b80c701ae) (ReplayFast.packedGroup 6 0x1f8c27a8149091e154c222400d800a001c0198d7f1b1614940358d831b0202e421a848906e64c4a003cd131c72003410389b7266e1c543c7804d000e004c00c80c101a500664db93370e321e1c38e87df0e2a013420f808706ce00642d680e1157214fc29b92ab000a2ecc5da8f2308c613243858762803303047934013840e00344db93370e321e1c009905925563c9a009d2ab1e49003671c8d1306b6004c147800c80270924103400d80f23ca2003c207000a004c2858007001a3c3478b851f1e1e13046898b731e250036006822d018d004e0068013000a3c5c0b68f2a80270f8c0068d13136e001c884871d0e321c6c3ef87530e86432c8288013025e0064789908b1e2a007c78885fb08b2172423d8f0b1dce09e402b835704da0c4487981c1021a51948018972803f3c4c3488d13025e42241938f0b007e03f42428f0f02ca386a00cc0071a260304009cd13136e442438c87870e2a1e3c7938f0d009a41647918f25002603347944013936e442438c878720b2107c5da8bb30e3a1fac3a987df0e3e1c5404385ad157217c4070846309921e94341868d01a214dc26386fb0f3e1a843e885d7017e1582006c0b500960dfc1f180071a2600340978139002609dc11a80ff016a012c054810906b6005c0e382311025004e0038d13001a04bc05a90132821003605a804b001301e41bf8f28800f001c73c83391e1235044db8f03292611f477282351e0d001e0b98f02800b001435f8551001a02e40038273000e001435f80090c82004a004c0190012001c00286bf25e20d7c2058285003e00849b5805a8043013482e401f800a1afc852833d1251006600380050d7e18f4009c35f0d31002602386bf000a05a40098007001a0e841d280170172041c1fa80090032108c7124019a5e2079415580ae801300340028391074a001c0519118800f001c1798018800f00640048007051e002400680b900b2001435f820100420f5400f92df004611bc4cb402387360d8c0994021803200140048021074a0e44129400780b200143418281033a014c00383271caa0b6414481ed04d6263a010c973075a0e6c1294009800a00841cc800d01720064004802302a1008600680b90032094c1ae82908033003405a800d08da1afc0318047000a004c00c804d00420e54191849c80c7011c35f80050c3e0064006804d08da169ca7f82850cfe018c22b857680c7001435f94ff00260e5400286bf136640fa02dc00d017204cc148899c808f001435f873080430a04023902a8033001435f8019214a24a419e831d061e08fc025401980320034010834f08de1b2a010c059047e07dc0fc800504a20e6412b40198d7e0d1c00c8107047e016200cc00507220e941a3800d016208fc0fb81f9049d001600680b90d7e00140a08107051a00641a383f500c6016402d823e800b0014006401f863a0c3c11f4019801a02e4006846f003206c4026801f0d7e0a3403383f700420e32033c01f00b21afc00c94a900ce0a0412d835704f2020408d81f3052a096c03a8225034901d614a829b05b60b44979930f00e902060d3826280cf019c2fe85f71d59019e35f94a90032149c0f0898c80b302d4006401f801a028c1ad80590032007c040806712ea1b6c36b8aa881031afc2188349010200340518095147a2b8415980ed04b5025635f8431067e085c00680a3012a291c51d81bf1432119c4d491650566069c12d40958daa00342368a94810302044ae895b0daa2562040c08112d21b844b240818db61b5c4b1401f803e019e236800c803f00644f2907913bd006600686bf0172019c00f834b00320b341e780af0042095a00fc6bf009a019c0408059003d020684782e70d69019e00680b90d7e00141a5843080b706d41398318803f007c093405988de0032029c00d016a0a0412d83270a360a22023c00d016a0a042ff85f71caa3f146d690431fb5007e1c2819a80330d2c145400d80b20064023801f02660a44026805904b202ec0068019003e1afc22084ed01d603d2023c059003206641ae825900aa011c9bb82870d7e02ec21b844104aa016400c800d003e1afc010801d015204ec029805b010203ac1a4807d083203a41bb80950e42135a02dc059001a00640e987ad0b11014e0ac806703a60d0417f8dde808f00640a6401f80660ee200cc05b0032016412c801700aa026400f8653014e0dbc1a781e4803f1afc02c8259036a007c00683b30032016412c86bf008e4bc41c5911900b2096400c804725e2451435f81b5003e016c019800d00a6287459a839f26d624b427640478d7e016412c81b5003e011c02dc01900b2096400686bf00b602b400e801f076602040338a82815b016c00c805904b2003435f81b5003e079c03383b280b7006402c82590d7e016c0da923303d5016e35f80eb003a00d420c800d00b2096435f801f02ae0aec4dc401980b2096400686bf036a007c00c805b006a07740988418814f194c1a2836e80b7016412c805b222e006435f81b5003e48cc2c4405b80321afc02c8259036a007c006866d0765006602a8059002e1afc165801900b6019c1a3803306de01ce14a8b3504ca305a02dc6bf00b209640da91170716095200cc6bf00b209640da801f006a077400c401f81760f6c12a401980b2006400f834b0832003426b82b914fd011e054800d0066))) (q (q (ReplayFast.packedGroup 6 0x3b4061403f803210b414080bd007e3ec40358f0d1322360201fc019017a10b414080eb007e01346cc87250ac503ae01980bd009a3c8a05ec0eb006610b4140845d01de02f400840ef90c203ae21682810032112c6c04043a0c6010a073c2090085000e001913c81cb000c0904005800a047200bc017048d02ce00b80b281b300140af40d3802e03ea068c01702c503360028ea4819700140f140c9800a09fa063c00302850276001809c818b000c0c040c1802e104a05fc017082102ee00b82028163005c3ec40af800a0f5a056c017287102ae00b836a814f000c9d540a5802e071a051c00322fd02660018184812f001473e4095800622ca047c0031175021600188b68103000c5334075800622c2034c00314dd019e0028da080cb00147f94063800a3caa030c0051e2d017e0028fb880bb000c52a405b800a391a02cc003030d01560028fcc80a7001476a4051800a3f1a024c0051e69011e00182c28087000c15f403b80060b1a014c0051fa9009e0028f68804700146c5401d8022360200cc01d1d0e019400c401d9d0e00cc4048019809a000c6ce8d8700223694288804f01da032495583030f1204ec39d8186802736041108d9c800f26fc051887e80070134003816b000603dc2448019005a004c2bc801d00460f3464d8265011e1c5438c878f219603b44ff80c522720af44a04023800e03b4003816b01ee2524011932705760a62011c9ff000d00760b580f7194e03b4027884080333a1c00380030026346c00c8327088e0f242a9801d052a0994014808f0e3a1fac026812d02760d5c13c8e89052a2bdc741401d8032004c2238327052a001c001801d02d63edc2f8936480330a5468d8265000600a404787192196007400c8060803b000c0768006803300fc73f4013800e0064050801d1d02000c0148023000e004c96340239d0a0076003801d004627fc74b40239a46007600380030046000c0ce800702d6092c22180688033001c0018019003a3a5c0018419004e4ffc74c401d800e000c20c8019003a009c9ff803a804f000c003802382d6349484b8220803b348c003800313fe00660b582fd091203dc076884106e63a148d680138e32432c23c40038046000c1dc801306e606841e64013800a000c011819906ce011c24480b5009602a4003816b11b20cdc46b82bb034e217c099810d020222a41de8eef07dd000e023804d016a012c1ad83c700320f8c001828f243d000e00180b501b2001c0b580f90686013402583c70152314c080801706b6160c5ce80e70a161224011813b051e004c453888f000a093413b8367115200741de804306a90076003816b0805004e1b980270091000e0238489016a001c0b5800302660a4441b801310bd000e05a8007003a000c41d817910a5000e00e835b049a11ac05a80030036045a00ec35b051e02d40238489009a012c0548019000e05ac1f18139021a11ac001801d04aa0eb437c82410c2e1f1409e88c4808f008c05a804b01520d6c00c8017000e05ac1f186530f5a011c02a805300a209dc02c86f1296e04cc1b5834f08d6020a02cc35b003202d402580a90046001c0b58017008e014c1f1805902660a440824059816a0154329804b0152005c00383e306d619a41a7841d0222044c065817f290623a2029c0b50032012c0548023000e05ac00b835b00aa0a3c3d68653091201340cc80530de211cc06e844d086a15d420e81a30a6607a423f869480a70664003816b07c652dc0e9813280a31224003816b07c6223c1e683e5107604540bc86f110a631e411b404792fa058a021c76b0eed008e002800702d602d40268023020200d402580a906b6005c24481b500aa0094085810f0086217c42c83cd077a0fac1f283550eda200c21d865302c600f41b54043800e05ac9b5887a8047012c05481090739007e0028d28803300146948005003e0062010c0050031007e002800d000e215c74e4019809a3a92006c0051d15001e0028007006600347454013896621aa006c00d000e00cc14a80b9002e01ac1f185250026012c1ad80a9029e00640c580210912007c104807d010600d406e844d086a3a14109820f11a63d542868f5680430a5413283b9182e01dc0e3401f80960fcc09b8489017202a40c585250066005c0358b79003e0584172834f0d360eb437f401f810603bc06e84348033001c009804b006614941f180b9035e03cc054814f06b6005c5bc81c68027001c292800d006602e41f18013029602140d68ec90031004e00380331d0e001c0198e81000e00cc14a800d04ca0f8c29280b91fba00640d6813b235a1c743a98013003e3a142fd8469058209e41958e7e803f00cc7ee91ad0e32432c22d84472302342c7664013800e00cc14a800d04ca149405c8fdd00260af444b88e90086014200cc007001a46b438c90cb005202e40738019031644b40544019800e02e406c801910a20d3402e4019800e00cc14a80b907c62032009c007006600347ee8029052a149405c801700d60f8c6fd8097026e1c640d581af2196054c073805504ea004c0558163243d004e0068029000e00cc14a80b9006e029442a805e801b00140038033017201ac6c08d8b1b061494743800d00ae0fcc697850d00260dfc6c44013800e02e4181813b065609e42608033052a118c2d68013103e42ca009c4630f7e) (ReplayFast.packedGroup 6 0x5c41358239005e08ba00cc003000a001c00c807906fe0a7200cc001009a00c4049871b20a2120ca038cd10472150416b4015801a001c0ac400f801a00141f9400d801a000c007844d08b60a442448133002a0f344cf4015801a000c000801b001e08d4226845b171e0a4497987190f0e00548df8376802b0054009800d000e00640018001001e113422d86ed0522006c979871d0ea6314c073808280370054009800d0006001c00c8001001e113422d86ed18a6020c1048235171e0a4414a83b90086024a007c01b00663f7400d800f00663a1a007c00f003600cc7268001001e006c01983b9052a051c38e87531d0a00642fd8f6c804f000c002800700f20dfc7db401b80020064007801b052a0ee401c80271f6a3d547d9820f143d009e000801b0072003c010c3b91c72007e000801d0a32007c048401b80260014003800300220064000800f009a07a4869807f09220a4400d828f0fd2027a00dc001201a220c24181c4801f004c001800f0036009c0108b9b0052035406f4029800e003400084171812147c03781ff1831009e00d8c150041006e000800f003600cc0138021186a2ef49258452804f1f2c000401b80020044132828f00420a5415082a904fa006404d400f8002006c0108c17186e2e841538033001e26da010c011000e000c0098109014a013403b81e880373a1c00080330366326c4414001809a3484003801d002200840008d87052a130400d84351afe12548b587bf051e362420a85f11055006e009800700220054001800d166a124406e83c901c64d8c24e80170176182c30d803506e6153c00d823d0cd253c200dcd87052a361450282a2800300cc09f80030026001c653802701ba000422684891646006c0c880948037000c003802900fa006c01a81031abe2352014c013000e000c0b080ab01b60d1c20e8d5f01010006019802105220002013c00d0026000c00280070912017454386f503222a34041893b02c20d1c256807f150900860028007000601e41bf8d9e803f426404c400d8022007400f828f004e003401980af005204ac022871b0e760264288802080530034019805a804f000c03c80648047146404c401d8276004a00cc279002100560028007078d004e002800701510046001835a800f000c05a40058096000e0018281003200442b18719002600cc86580070009004e003800c8023007c003c04d000e000c14080190022004c07285631f524fd47dd40139a360046003801325561e343898483002200b40198003002a118423c8d44802b0044019800302a9004600182810026266400c40078032000c14080130022001c24180d6800f001c00a82f70022000c00981c1086a00746898b351afe360c29280b30a1a1254034401d802a000c0038011038210d400c82810ac61c543c7801d05ee484c05f80b3091219a4063401d80063c2c9fb8f0e802b004400c800700060a0400980b91a26158c132871529ee1e3c78593f700e23c3a008c013013a0284009809d1a36004c28c80ed25561e243c6873b0e260164a0f813b006e02a2003c04d00060a040098019002a007401980110112001c027851901da17c40478159090e067a00ec003050200640098d831afe3624260850d092a17c42d685d1105a209c415847108690056001828100260064043856304ca1c5404e94f7002a3c2c7d68fa70172208200ac013013a000c14080190ac61c543c793f71f7e3c3c2f88261017214944744007800600640098d13000e34bc6bf83591b12022c262842108be028c2d6873e800f000c009802d2556003c3c693fd1a61000e009800304b6027405b80038026006400e8007064e0054689856304ca1c643c3802300060324030402380264aac78a4015800e111c035845b0029001e003801d0046004c00c8d1313323c42011c00700663a12003c01d0046004c00c821701ca0044689806b017214946c1832b0606143409d8007010a0d1c04640238032009c07280110045009e024803300a10056193801d00ae10b400c8013019a009c05c803307e60c0c02a802300da014c09d85ad08c61c540928014804f004c00c8d1300c203640438563083e2a6a00ec019003a1cdc5fd85630e72432c3c2802700264aac23c8d84804f006400e873717f6158c39e87eb0f0a004c223832701420f24065832b0aa6086c37682791b122bdc6c1401d80260074095804d0a3203b4027843f00b100760518013804e00a46cd801d01da004a014c029004e067414440298082009c0678018804f009c0148041006600fc6c69097088e0c0c41f839501c6121c03a4027807600a420c801904ca009c19380031d3500a60138019008200cc01f802904b63c64689832704ca000c7944029853200a401dc03f1d1900a6193802700323a6c0508265000700642d685f1088e0f242b583950ac603842b7871d0a6a1a0c3a9803b008e082413c80f106ae02b41f083d300061bea013c041006600fc1c78019015e00a40318067088e0464193856304ca0f241ca80650e3a1c6c2b585f10ea61cec0538047004e09e4195835701a6025c09480ed0189010601f8fa500be0a541c780191b0203942b182651f661c74223832702321f7c3a9845b07920e547db8f0d0ad617c455c80e1014e00ec02386830a6a3d54104827901e216ac1958357018201040698123026a)) (q (ReplayFast.packedGroup 3 0x572000c01900e62e040078001009a284c00c803100360994005829e80370004026802a8033003c0008b791702284c50640098002003c0088019001204ac00d822d040e38cc7218773051e3912004c003000a001c007801900f20024002800700020dfc88a401b801e0bf200cc0190036003c010401b804e006600092f30e321c6c3c3873b0032006c8268e9880370134007801d1ec63bac28a809880330064000804d001e4bcc38d9051003e120ca038cd11e5a15047764019801e000400e801925e61c6c39d80e900460dda00cc0010022000c026803100320a3c0b884830036002c16b401b8022000c0268001051e) (q (ReplayFast.packedGroup 1 0x400580050079002e0088015014900160038011000a0034009800f000600540008009006a25f405883430322034400b807b036a445c01282730216) (ReplayFast.packedGroup 0 0xc0038009006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29203 : (runProg 6 (evenMask 217) (s29203,get4 s29203 0) p29203).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h36 h38 h44 h74 h85 h102 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u98 := (R u104 (R u102 (R u101 Z1932 101) 102) 104)
  have u110 := (R u104 (R u102 (R u101 Z1933 101) 102) 104)
  have u118 := (R u104 (R u102 (R u101 Z1934 101) 102) 104)
  have u70 := (R u104 (R u102 (R u101 Z1935 101) 102) 104)
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29203 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3859,(R Z7852 u118 118),(R u1 Z3 1)⟩,⟨(R u91 Z979 91),Z5443,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1644,(R Z6536 u98 98),Z1644,Z1644⟩,⟨(R Z2884 u40 40),(R Z7139 u110 110),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z190,(R Z4793 u8 8),Z190,Z190⟩,⟨Z1168,Z5751,Z1168,Z1168⟩,⟨(R u44 Z2119 44),(R (R Z6748 u10 10) u74 74),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u121 Z3144 121),(R (R (R (R Z7251 u10 10) u74 74) u98 98) u110 110),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z618,Z4904,Z618,Z618⟩,⟨(R u27 Z1363 27),(R Z5956 u70 70),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R Z2429 u103 103) u109 109),(R Z6890 u70 70),(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,⟨Z3317,(R Z7431 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R Z798 u8 8),Z5093,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1515,(R (R (R Z6212 u10 10) u74 74) u110 110),Z1515,Z1515⟩,⟨Z2652,(R (R (R Z6995 u70 70) u98 98) u110 110),Z2652,Z2652⟩,⟨Z3620,(R Z7651 u98 98),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4035 u8 8) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1018,(R Z5511 u36 36),Z1018,Z1018⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6577 u110 110),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2945 121),(R (R Z7177 u10 10) u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z332,(R Z4817 u8 8),Z332,Z332⟩,⟨(R u85 Z1190 85),(R Z5776 u36 36),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R Z2221 u108 108),(R Z6773 u110 110),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3211,(R (R (R Z7284 u10 10) u74 74) u118 118),Z3211,Z3211⟩⟩,⟨⟨Z675,Z4945,Z675,Z675⟩,⟨(R u91 Z1389 91),(R (R (R Z6034 u10 10) u70 70) u74 74),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u104 Z2470 104),(R (R (R Z6912 u10 10) u70 70) u74 74),(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3382,Z7460,Z3382,Z3382⟩⟩,⟨⟨Z820,(R (R Z5153 u36 36) u120 120),Z820,Z820⟩,⟨Z1539,(R Z6284 u118 118),Z1539,Z1539⟩,⟨Z2693,(R (R Z7026 u70 70) u110 110),Z2693,Z2693⟩,⟨Z3666,(R Z7699 u110 110),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4742 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1037,Z5592,Z1037,Z1037⟩,⟨(R (R Z1813 u97 97) u103 103),Z6694,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u121 Z2979 121),(R (R Z7198 u10 10) u74 74),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u104 Z398 104),(R Z4858 u8 8),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R Z1224 u8 8),(R Z5803 u120 120),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u37 Z2278 37),(R Z6803 u118 118),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3265,(R Z7333 u98 98),Z3265,Z3265⟩⟩,⟨⟨Z733,(R (R Z5017 u36 36) u120 120),Z733,Z733⟩,⟨(R u91 Z1422 91),(R Z6082 u70 70),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2560,(R Z6935 u70 70),Z2560,Z2560⟩,⟨Z3491,Z7503,Z3491,Z3491⟩⟩,⟨⟨Z896,(R Z5212 u36 36),Z896,Z896⟩,⟨(R u27 Z1559 27),(R Z6340 u118 118),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2774 u38 38),(R (R (R Z7043 u10 10) u74 74) u98 98),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3754,(R Z7762 u98 98),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4760 u8 8),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1109,(R Z5714 u36 36),Z1109,Z1109⟩,⟨(R u37 Z1971 37),(R Z6720 u70 70),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u44 Z3072 44),(R (R Z7229 u10 10) u74 74),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4879 u8 8) u120 120),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5848 u120 120),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2353 u38 38),(R Z6850 u110 110),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3281,Z7393,Z3281,Z3281⟩⟩,⟨⟨Z768,(R Z5043 u120 120),Z768,Z768⟩,⟨(R u85 Z1487 85),Z6164,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2618,(R (R Z6956 u70 70) u118 118),Z2618,Z2618⟩,⟨Z3574,Z7537,Z3574,Z3574⟩⟩,⟨⟨Z929,(R Z5376 u36 36),Z929,Z929⟩,⟨(R u91 Z1598 91),Z6382,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2850,Z7086,Z2850,Z2850⟩,⟨Z3817,Z7796,Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3866,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z989,(R (R Z5469 u36 36) u120 120),Z989,Z989⟩,⟨Z1648,(R (R Z6548 u98 98) u110 110),Z1648,Z1648⟩,⟨(R u121 Z2932 121),(R Z7159 u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4798 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1176 85),(R Z5755 u36 36),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R (R (R Z2165 u74 74) u98 98) u108 108) u110 110),(R (R Z6753 u10 10) u74 74),(R (R (R (R Z2165 u74 74) u98 98) u108 108) u110 110),(R (R (R (R Z2165 u74 74) u98 98) u108 108) u110 110)⟩,⟨Z3174,(R (R (R Z7255 u10 10) u74 74) u98 98),Z3174,Z3174⟩⟩,⟨⟨Z643,Z4912,Z643,Z643⟩,⟨(R u27 Z1372 27),Z5975,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R (R Z2434 u103 103) u109 109),(R Z6896 u70 70),(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,⟨Z3339,Z7442,Z3339,Z3339⟩⟩,⟨⟨(R Z803 u8 8),(R Z5105 u36 36),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1524,(R (R (R Z6221 u10 10) u74 74) u118 118),Z1524,Z1524⟩,⟨Z2662,(R (R Z6999 u70 70) u98 98),Z2662,Z2662⟩,⟨Z3637,(R Z7657 u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4607 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,(R Z5544 u36 36),Z1025,Z1025⟩,⟨(R (R Z1735 u36 36) u38 38),Z6587,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u57 Z2949 57),(R (R Z7183 u10 10) u74 74),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z348 u69 69) u103 103),(R Z4840 u8 8),(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨Z1201,(R (R Z5783 u36 36) u120 120),Z1201,Z1201⟩,⟨(R u44 Z2229 44),Z6781,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z3239,(R (R Z7288 u10 10) u74 74),Z3239,Z3239⟩⟩,⟨⟨Z685,Z4963,Z685,Z685⟩,⟨(R u91 Z1393 91),(R Z6041 u70 70),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2488,(R (R (R Z6916 u10 10) u70 70) u74 74),Z2488,Z2488⟩,⟨Z3388,(R Z7477 u110 110),Z3388,Z3388⟩⟩,⟨⟨Z826,Z5175,Z826,Z826⟩,⟨Z1544,(R Z6309 u98 98),Z1544,Z1544⟩,⟨(R Z2698 u120 120),(R Z7030 u70 70),(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3697,(R Z7737 u98 98),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4747 u8 8) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1041,(R Z5653 u36 36),Z1041,Z1041⟩,⟨(R u104 Z1851 104),Z6699,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2999,(R (R Z7203 u10 10) u74 74),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4862 u8 8) u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1228,(R Z5813 u120 120),Z1228,Z1228⟩,⟨(R u37 Z2290 37),(R Z6823 u110 110),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3269,(R Z7343 u98 98),Z3269,Z3269⟩⟩,⟨⟨Z747,(R Z5025 u120 120),Z747,Z747⟩,⟨(R u91 Z1426 91),(R (R Z6090 u70 70) u118 118),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2588 u98 98) u118 118),(R Z6941 u70 70),(R (R Z2588 u98 98) u118 118),(R (R Z2588 u98 98) u118 118)⟩,⟨Z3536,Z7510,Z3536,Z3536⟩⟩,⟨⟨Z908,(R Z5270 u36 36),Z908,Z908⟩,⟨(R u27 Z1570 27),Z6353,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2779 u38 38),(R (R Z7049 u10 10) u74 74),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3776,(R (R Z7766 u98 98) u118 118),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4764 u8 8) u120 120),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1113,(R Z5721 u120 120),Z1113,Z1113⟩,⟨(R Z1983 u40 40),(R Z6726 u70 70),(R Z1983 u40 40),(R Z1983 u40 40)⟩,⟨Z3096,(R (R (R Z7235 u10 10) u74 74) u118 118),Z3096,Z3096⟩⟩,⟨⟨Z570,(R (R Z4885 u8 8) u120 120),Z570,Z570⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5852,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2388,(R (R Z6871 u110 110) u118 118),Z2388,Z2388⟩,⟨Z3285,Z7402,Z3285,Z3285⟩⟩,⟨⟨Z776,Z5054,Z776,Z776⟩,⟨Z1501,(R (R Z6176 u10 10) u74 74),Z1501,Z1501⟩,⟨Z2627,(R Z6973 u70 70),Z2627,Z2627⟩,⟨Z3589,(R Z7556 u110 110),Z3589,Z3589⟩⟩,⟨⟨Z933,Z5382,Z933,Z933⟩,⟨Z1622,Z6458,Z1622,Z1622⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z7092 u118 118),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩,⟨Z3823,(R (R Z7837 u110 110) u118 118),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3875,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1003,Z5475,Z1003,Z1003⟩,⟨Z1652,(R Z6554 u98 98),Z1652,Z1652⟩,⟨(R u121 Z2936 121),Z7163,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4806 u8 8),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1181,(R (R Z5764 u36 36) u120 120),Z1181,Z1181⟩,⟨(R u44 Z2171 44),(R (R Z6759 u10 10) u74 74),(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨Z3178,(R (R Z7263 u10 10) u74 74),Z3178,Z3178⟩⟩,⟨⟨(R Z665 u69 69),Z4919,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1380 91),(R Z5990 u98 98),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2439,(R (R (R Z6901 u10 10) u70 70) u74 74),Z2439,Z2439⟩,⟨Z3353,(R Z7449 u98 98),Z3353,Z3353⟩⟩,⟨⟨Z809,Z5116,Z809,Z809⟩,⟨Z1530,(R (R Z6226 u10 10) u74 74),Z1530,Z1530⟩,⟨(R Z2672 u36 36),(R Z7005 u70 70),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3644,(R Z7676 u110 110),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4715 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1029,(R Z5548 u36 36),Z1029,Z1029⟩,⟨(R Z1787 u36 36),(R Z6657 u110 110),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u57 Z2955 57),(R (R Z7187 u10 10) u74 74),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z384,(R (R Z4849 u8 8) u36 36),Z384,Z384⟩,⟨Z1206,(R Z5787 u36 36),Z1206,Z1206⟩,⟨(R u44 Z2236 44),(R Z6790 u118 118),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z3251,(R (R Z7292 u10 10) u74 74),Z3251,Z3251⟩⟩,⟨⟨Z700,Z4995,Z700,Z700⟩,⟨(R u27 Z1398 27),(R Z6056 u70 70),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u121 Z2529 121),(R Z6923 u70 70),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3446,(R Z7483 u118 118),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z833 1),(R Z5188 u120 120),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1548,Z6316,Z1548,Z1548⟩,⟨(R u37 Z2714 37),(R (R Z7034 u70 70) u118 118),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3742,(R (R Z7754 u98 98) u110 110),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4752 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R Z5671 u36 36),(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R u37 Z1878 37),(R Z6708 u118 118),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z7209 u10 10) u74 74) u110 110),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4868 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1248,Z5822,Z1248,Z1248⟩,⟨Z2336,(R Z6833 u110 110),Z2336,Z2336⟩,⟨Z3273,(R Z7358 u98 98),Z3273,Z3273⟩⟩,⟨⟨Z757,Z5029,Z757,Z757⟩,⟨(R u91 Z1430 91),(R (R Z6101 u10 10) u74 74),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2593 u98 98) u118 118),(R Z6945 u70 70),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3547,(R Z7519 u118 118),Z3547,Z3547⟩⟩,⟨⟨Z913,Z5292,Z913,Z913⟩,⟨(R u91 Z1584 91),(R Z6361 u98 98),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2817,Z7054,Z2817,Z2817⟩,⟨Z3789,(R (R Z7784 u110 110) u118 118),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z181,(R Z4776 u8 8),Z181,Z181⟩,⟨(R u85 Z1123 85),(R Z5734 u120 120),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u104 Z2055 104),(R Z6730 u70 70),(R u104 Z2055 104),(R u104 Z2055 104)⟩,⟨(R Z3102 u108 108),(R (R Z7239 u10 10) u74 74),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z596,(R (R Z4890 u8 8) u120 120),Z596,Z596⟩,⟨(R Z1330 u10 10),(R Z5869 u120 120),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2401,(R Z6875 u118 118),Z2401,Z2401⟩,⟨Z3302,(R Z7408 u118 118),Z3302,Z3302⟩⟩,⟨⟨Z781,Z5066,Z781,Z781⟩,⟨Z1505,(R (R Z6185 u10 10) u74 74),Z1505,Z1505⟩,⟨Z2642,(R (R Z6979 u70 70) u118 118),Z2642,Z2642⟩,⟨Z3596,Z7563,Z3596,Z3596⟩⟩,⟨⟨(R u27 Z941 27),Z5390,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1629,Z6476,Z1629,Z1629⟩,⟨Z2863,Z7113,Z2863,Z2863⟩,⟨Z3830,(R (R Z7841 u110 110) u118 118),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1011,Z5491,Z1011,Z1011⟩,⟨Z1656,(R Z6564 u98 98),Z1656,Z1656⟩,⟨(R u121 Z2941 121),Z7172,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4810 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1186 85),(R Z5772 u36 36),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2207,(R (R Z6763 u10 10) u74 74),Z2207,Z2207⟩,⟨(R (R Z3205 u110 110) u118 118),(R (R (R (R Z7280 u10 10) u74 74) u110 110) u118 118),(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z4930,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1384 91),(R Z6007 u110 110),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2448 44),(R (R (R Z6906 u10 10) u70 70) u74 74),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3375,(R Z7455 u110 110),Z3375,Z3375⟩⟩,⟨⟨Z816,(R Z5144 u120 120),Z816,Z816⟩,⟨Z1535,Z6247,Z1535,Z1535⟩,⟨Z2682,(R (R Z7022 u70 70) u110 110),Z2682,Z2682⟩,⟨Z3651,(R Z7688 u98 98),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4735 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1033,(R Z5568 u120 120),Z1033,Z1033⟩,⟨Z1799,(R Z6668 u110 110),Z1799,Z1799⟩,⟨(R u121 Z2975 121),(R (R (R Z7192 u10 10) u74 74) u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u104 Z388 104),(R Z4853 u8 8),(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1214,Z5793,Z1214,Z1214⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6797,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨Z3260,(R Z7304 u118 118),Z3260,Z3260⟩⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u110 110),Z5010,(R (R (R Z723 u70 70) u74 74) u110 110),(R (R (R Z723 u70 70) u74 74) u110 110)⟩,⟨(R u27 Z1402 27),(R Z6068 u70 70),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2553,(R Z6930 u70 70),Z2553,Z2553⟩,⟨Z3471,(R Z7487 u118 118),Z3471,Z3471⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5192,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1552,Z6333,Z1552,Z1552⟩,⟨Z2764,(R (R Z7038 u10 10) u74 74),Z2764,Z2764⟩,⟨Z3747,(R (R Z7758 u98 98) u110 110),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4756 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1095,(R Z5710 u36 36),Z1095,Z1095⟩,⟨(R u37 Z1885 37),(R Z6715 u70 70),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7213 u10 10) u74 74),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4873 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1252 u120 120),(R Z5839 u120 120),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2345,(R Z6843 u98 98),Z2345,Z2345⟩,⟨Z3277,(R (R Z7385 u110 110) u118 118),Z3277,Z3277⟩⟩,⟨⟨Z761,(R Z5038 u120 120),Z761,Z761⟩,⟨Z1470,Z6116,Z1470,Z1470⟩,⟨Z2601,(R Z6950 u70 70),Z2601,Z2601⟩,⟨Z3564,(R (R Z7528 u98 98) u118 118),Z3564,Z3564⟩⟩,⟨⟨Z922,Z5354,Z922,Z922⟩,⟨(R u91 Z1591 91),(R Z6377 u110 110),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2828,Z7066,Z2828,Z2828⟩,⟨Z3811,(R Z7788 u118 118),Z3811,Z3811⟩⟩⟩,⟨⟨⟨Z185,(R Z4783 u8 8),Z185,Z185⟩,⟨Z1148,(R Z5747 u120 120),Z1148,Z1148⟩,⟨Z2086,Z6737,Z2086,Z2086⟩,⟨(R u57 Z3117 57),(R (R (R Z7245 u10 10) u74 74) u118 118),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z4900 u8 8) u120 120),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R Z1354 u74 74),(R Z5942 u118 118),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2407,(R Z6881 u118 118),Z2407,Z2407⟩,⟨(R Z3312 u120 120),Z7425,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z789,(R Z5084 u120 120),Z789,Z789⟩,⟨Z1511,(R (R (R Z6196 u10 10) u74 74) u98 98),Z1511,Z1511⟩,⟨Z2647,(R Z6983 u70 70),Z2647,Z2647⟩,⟨Z3614,(R (R Z7646 u98 98) u110 110),Z3614,Z3614⟩⟩,⟨⟨(R u91 Z967 91),(R Z5404 u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1640,(R Z6510 u110 110),Z1640,Z1640⟩,⟨Z2870,(R (R Z7131 u98 98) u110 110),Z2870,Z2870⟩,⟨Z3839,(R Z7846 u118 118),Z3839,Z3839⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3860,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u91 Z980 91),(R Z5454 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1645,(R (R Z6545 u98 98) u110 110),Z1645,Z1645⟩,⟨(R u57 Z2929 57),Z7140,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z192,(R (R Z4795 u8 8) u120 120),Z192,Z192⟩,⟨Z1173,Z5752,Z1173,Z1173⟩,⟨(R u44 Z2128 44),(R (R Z6749 u10 10) u74 74),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z3158,(R (R (R Z7252 u10 10) u74 74) u98 98),Z3158,Z3158⟩⟩,⟨⟨Z621,Z4906,Z621,Z621⟩,⟨(R u27 Z1364 27),(R (R Z5961 u10 10) u74 74),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R (R Z2430 u103 103) u109 109),(R (R Z6891 u70 70) u98 98),(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,⟨Z3321,(R Z7434 u98 98),Z3321,Z3321⟩⟩,⟨⟨(R Z799 u8 8),Z5095,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1517,(R (R Z6214 u10 10) u74 74),Z1517,Z1517⟩,⟨Z2654,(R (R Z6996 u70 70) u98 98),Z2654,Z2654⟩,⟨Z3632,(R Z7654 u110 110),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4039 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1019,(R Z5522 u36 36),Z1019,Z1019⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6579 u110 110),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2946,(R (R (R Z7178 u10 10) u74 74) u98 98),Z2946,Z2946⟩⟩,⟨⟨Z334,(R (R Z4822 u8 8) u120 120),Z334,Z334⟩,⟨Z1193,(R Z5777 u36 36),Z1193,Z1193⟩,⟨(R u44 Z2224 44),(R Z6776 u118 118),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z3219,(R (R Z7285 u10 10) u74 74),Z3219,Z3219⟩⟩,⟨⟨Z679,(R Z4956 u36 36),Z679,Z679⟩,⟨(R u91 Z1390 91),(R (R (R Z6036 u10 10) u70 70) u74 74),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2471,(R (R (R Z6913 u10 10) u70 70) u74 74),Z2471,Z2471⟩,⟨Z3384,(R Z7474 u110 110),Z3384,Z3384⟩⟩,⟨⟨Z822,Z5158,Z822,Z822⟩,⟨Z1540,Z6293,Z1540,Z1540⟩,⟨(R Z2694 u120 120),(R Z7027 u70 70),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3668,(R Z7721 u110 110),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4743 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1038,(R Z5598 u36 36),Z1038,Z1038⟩,⟨(R (R Z1814 u97 97) u103 103),Z6696,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u121 Z2980 121),(R (R (R Z7199 u10 10) u74 74) u118 118),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u104 Z399 104),(R (R Z4859 u8 8) u36 36),(R u104 Z399 104),(R u104 Z399 104)⟩,⟨(R Z1225 u8 8),Z5804,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u37 Z2284 37),Z6804,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3266,(R Z7337 u110 110),Z3266,Z3266⟩⟩,⟨⟨Z739,(R Z5019 u36 36),Z739,Z739⟩,⟨(R u91 Z1423 91),(R Z6084 u70 70),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2563,(R (R Z6936 u70 70) u98 98),Z2563,Z2563⟩,⟨Z3495,(R Z7506 u110 110),Z3495,Z3495⟩⟩,⟨⟨Z905,(R Z5258 u36 36),Z905,Z905⟩,⟨(R u27 Z1560 27),Z6341,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2776 u38 38),(R (R Z7044 u10 10) u74 74),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3755,(R (R Z7763 u98 98) u118 118),Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4761 u8 8),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1110,(R Z5715 u36 36),Z1110,Z1110⟩,⟨(R u37 Z1972 37),(R (R Z6721 u70 70) u98 98),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z3074,(R (R (R Z7232 u10 10) u74 74) u110 110),Z3074,Z3074⟩⟩,⟨⟨(R u91 Z557 91),(R Z4880 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5849 u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2354 u38 38),(R Z6853 u118 118),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3282,Z7399,Z3282,Z3282⟩⟩,⟨⟨Z770,(R Z5051 u120 120),Z770,Z770⟩,⟨(R u85 Z1493 85),(R (R Z6173 u10 10) u74 74),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2621,(R Z6958 u70 70),Z2621,Z2621⟩,⟨Z3575,(R Z7552 u110 110),Z3575,Z3575⟩⟩,⟨⟨Z930,(R (R Z5378 u36 36) u120 120),Z930,Z930⟩,⟨Z1606,Z6384,Z1606,Z1606⟩,⟨(R (R (R Z2853 u103 103) u117 117) u120 120),(R Z7089 u110 110),(R (R (R Z2853 u103 103) u117 117) u120 120),(R (R (R Z2853 u103 103) u117 117) u120 120)⟩,⟨Z3820,(R Z7833 u110 110),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3868,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z995,(R Z5471 u36 36),Z995,Z995⟩,⟨Z1649,(R Z6550 u98 98),Z1649,Z1649⟩,⟨(R u121 Z2933 121),(R (R Z7160 u110 110) u118 118),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4802 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1177 85),(R (R Z5757 u36 36) u120 120),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z6754 u10 10) u74 74) u98 98),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨Z3175,(R (R (R Z7256 u10 10) u74 74) u98 98),Z3175,Z3175⟩⟩,⟨⟨Z645,Z4914,Z645,Z645⟩,⟨(R u27 Z1377 27),Z5976,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2435,(R Z6897 u70 70),Z2435,Z2435⟩,⟨Z3341,(R Z7444 u98 98),Z3341,Z3341⟩⟩,⟨⟨Z804,Z5106,Z804,Z804⟩,⟨Z1527,(R (R (R Z6222 u10 10) u74 74) u118 118),Z1527,Z1527⟩,⟨Z2665,(R (R Z7000 u70 70) u98 98),Z2665,Z2665⟩,⟨Z3639,(R Z7673 u110 110),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4633 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1026,(R Z5545 u36 36),Z1026,Z1026⟩,⟨(R Z1737 u38 38),Z6588,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u57 Z2950 57),(R (R Z7184 u10 10) u74 74),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z349 u69 69) u103 103),(R Z4842 u8 8),(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨Z1202,(R (R Z5784 u36 36) u120 120),Z1202,Z1202⟩,⟨(R u44 Z2230 44),Z6782,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z3245,(R (R Z7289 u10 10) u74 74),Z3245,Z3245⟩⟩,⟨⟨Z686,(R Z4969 u36 36),Z686,Z686⟩,⟨Z1394,(R Z6042 u70 70),Z1394,Z1394⟩,⟨(R u57 Z2490 57),(R Z6917 u70 70),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3390,(R Z7478 u110 110),Z3390,Z3390⟩⟩,⟨⟨Z827,Z5176,Z827,Z827⟩,⟨Z1545,(R Z6310 u98 98),Z1545,Z1545⟩,⟨(R Z2699 u120 120),(R (R Z7031 u70 70) u118 118),(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3726,(R (R Z7738 u98 98) u118 118),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4748 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1069 85),Z5660,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1854,Z6700,Z1854,Z1854⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7204 u10 10) u74 74),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4864 u8 8) u36 36) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1232,Z5816,Z1232,Z1232⟩,⟨(R u37 Z2291 37),Z6825,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3270,Z7351,Z3270,Z3270⟩⟩,⟨⟨Z752,Z5026,Z752,Z752⟩,⟨(R u91 Z1427 91),(R (R Z6092 u70 70) u118 118),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2590 u98 98) u118 118),(R Z6942 u70 70),(R (R Z2590 u98 98) u118 118),(R (R Z2590 u98 98) u118 118)⟩,⟨Z3543,(R Z7512 u98 98),Z3543,Z3543⟩⟩,⟨⟨Z909,(R (R Z5273 u36 36) u120 120),Z909,Z909⟩,⟨(R u27 Z1571 27),Z6355,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2806,(R (R (R Z7050 u10 10) u74 74) u118 118),Z2806,Z2806⟩,⟨Z3780,(R (R Z7767 u98 98) u118 118),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z175,(R Z4765 u8 8),Z175,Z175⟩,⟨Z1114,Z5723,Z1114,Z1114⟩,⟨(R u104 (R u102 Z2048 102) 104),(R Z6727 u70 70),(R u104 (R u102 Z2048 102) 104),(R u104 (R u102 Z2048 102) 104)⟩,⟨(R Z3099 u108 108),(R (R Z7236 u10 10) u74 74),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4886 u8 8),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5857 u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2389,(R Z6872 u110 110),Z2389,Z2389⟩,⟨Z3291,(R Z7405 u110 110),Z3291,Z3291⟩⟩,⟨⟨Z777,Z5055,Z777,Z777⟩,⟨Z1502,(R (R Z6177 u10 10) u74 74),Z1502,Z1502⟩,⟨Z2630,(R (R Z6976 u70 70) u110 110),Z2630,Z2630⟩,⟨Z3591,(R Z7558 u118 118),Z3591,Z3591⟩⟩,⟨⟨Z934,Z5383,Z934,Z934⟩,⟨Z1623,Z6460,Z1623,Z1623⟩,⟨(R (R Z2858 u103 103) u117 117),Z7093,(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩,⟨Z3824,(R Z7838 u110 110),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3876,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1005,Z5478,Z1005,Z1005⟩,⟨Z1653,(R Z6555 u98 98),Z1653,Z1653⟩,⟨(R u121 Z2937 121),Z7165,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4807 u8 8),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1182,(R Z5766 u36 36),Z1182,Z1182⟩,⟨(R u44 Z2172 44),(R (R Z6760 u10 10) u74 74),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z3181,(R (R Z7264 u10 10) u74 74),Z3181,Z3181⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z4926,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u91 Z1381 91),(R Z5991 u98 98),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2441 44),(R (R (R Z6902 u10 10) u70 70) u74 74),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3359,(R (R Z7450 u98 98) u118 118),Z3359,Z3359⟩⟩,⟨⟨Z810,Z5127,Z810,Z810⟩,⟨Z1531,(R (R Z6227 u10 10) u74 74),Z1531,Z1531⟩,⟨(R Z2673 u36 36),(R (R Z7006 u70 70) u118 118),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3645,Z7678,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4723,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1030,(R Z5549 u36 36),Z1030,Z1030⟩,⟨(R Z1788 u36 36),(R Z6659 u110 110),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2956 57),(R (R Z7188 u10 10) u74 74),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z385,(R Z4850 u8 8),Z385,Z385⟩,⟨Z1208,(R Z5788 u36 36),Z1208,Z1208⟩,⟨(R u44 Z2239 44),Z6794,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z3257,Z7293,Z3257,Z3257⟩⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u110 110),(R Z5002 u36 36),(R (R (R Z719 u70 70) u74 74) u110 110),(R (R (R Z719 u70 70) u74 74) u110 110)⟩,⟨(R u27 Z1399 27),(R (R Z6062 u70 70) u98 98),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2537 u97 97) u117 117),(R (R Z6926 u70 70) u110 110),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨Z3463,Z7484,Z3463,Z3463⟩⟩,⟨⟨(R u65 Z859 65),(R Z5189 u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1549,(R Z6325 u110 110),Z1549,Z1549⟩,⟨Z2755,(R (R Z7035 u70 70) u118 118),Z2755,Z2755⟩,⟨Z3743,(R (R Z7755 u98 98) u110 110),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4753 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z5677,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R u37 Z1879 37),Z6710,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7210 u10 10) u74 74),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4869 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1249 u120 120),(R Z5824 u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2339,Z6837,Z2339,Z2339⟩,⟨Z3274,(R (R Z7359 u98 98) u118 118),Z3274,Z3274⟩⟩,⟨⟨Z758,(R Z5032 u120 120),Z758,Z758⟩,⟨Z1447,(R (R Z6103 u10 10) u74 74),Z1447,Z1447⟩,⟨Z2594,(R Z6947 u70 70),Z2594,Z2594⟩,⟨Z3550,Z7520,Z3550,Z3550⟩⟩,⟨⟨Z918,(R Z5317 u36 36),Z918,Z918⟩,⟨(R u91 Z1585 91),(R Z6362 u98 98),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2819,Z7056,Z2819,Z2819⟩,⟨Z3792,(R Z7785 u110 110),Z3792,Z3792⟩⟩⟩,⟨⟨⟨Z182,(R Z4777 u8 8),Z182,Z182⟩,⟨(R u85 Z1126 85),Z5735,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R u104 (R Z2062 u103 103) 104) u120 120),(R (R Z6731 u10 10) u74 74),(R (R u104 (R Z2062 u103 103) 104) u120 120),(R (R u104 (R Z2062 u103 103) 104) u120 120)⟩,⟨(R Z3103 u108 108),(R (R (R Z7242 u10 10) u74 74) u110 110),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z608,(R Z4891 u8 8),Z608,Z608⟩,⟨Z1344,(R Z5870 u120 120),Z1344,Z1344⟩,⟨Z2403,Z6876,Z2403,Z2403⟩,⟨Z3303,Z7409,Z3303,Z3303⟩⟩,⟨⟨Z783,Z5074,Z783,Z783⟩,⟨Z1506,(R (R Z6186 u10 10) u74 74),Z1506,Z1506⟩,⟨Z2644,(R Z6980 u70 70),Z2644,Z2644⟩,⟨Z3602,(R Z7633 u98 98),Z3602,Z3602⟩⟩,⟨⟨(R u27 Z945 27),Z5394,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1630,Z6480,Z1630,Z1630⟩,⟨Z2864,(R Z7122 u110 110),Z2864,Z2864⟩,⟨Z3832,(R Z7842 u110 110),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1013,Z5492,Z1013,Z1013⟩,⟨Z1657,(R Z6566 u98 98),Z1657,Z1657⟩,⟨(R u121 Z2942 121),(R (R Z7173 u10 10) u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4811 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1187 85),(R Z5773 u36 36),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2214,Z6764,Z2214,Z2214⟩,⟨(R (R Z3208 u110 110) u118 118),(R (R (R Z7281 u10 10) u74 74) u110 110),(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨Z671,Z4935,Z671,Z671⟩,⟨(R u91 Z1385 91),(R Z6008 u110 110),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2451,(R (R (R (R Z6907 u10 10) u70 70) u74 74) u98 98),Z2451,Z2451⟩,⟨Z3376,Z7457,Z3376,Z3376⟩⟩,⟨⟨Z817,Z5145,Z817,Z817⟩,⟨Z1536,(R Z6256 u98 98),Z1536,Z1536⟩,⟨Z2683,(R (R Z7023 u70 70) u110 110),Z2683,Z2683⟩,⟨Z3661,(R (R Z7691 u98 98) u110 110),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4736 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1034,Z5569,Z1034,Z1034⟩,⟨Z1801,(R Z6678 u118 118),Z1801,Z1801⟩,⟨(R u121 Z2976 121),(R (R Z7193 u10 10) u74 74),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u104 Z389 104),(R (R Z4855 u8 8) u120 120),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1216,Z5796,Z1216,Z1216⟩,⟨(R u44 Z2246 44),(R Z6800 u110 110),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3262,Z7308,Z3262,Z3262⟩⟩,⟨⟨Z724,(R Z5012 u36 36),Z724,Z724⟩,⟨(R u27 Z1403 27),(R (R Z6077 u70 70) u110 110),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2554,(R Z6931 u70 70),Z2554,Z2554⟩,⟨Z3472,Z7488,Z3472,Z3472⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z5198 u36 36),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1553,Z6335,Z1553,Z1553⟩,⟨Z2766,(R (R Z7039 u10 10) u74 74),Z2766,Z2766⟩,⟨Z3749,(R Z7759 u98 98),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4757 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1106,(R Z5711 u36 36),Z1106,Z1106⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6716 u70 70),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z3052,(R (R Z7214 u10 10) u74 74),Z3052,Z3052⟩⟩,⟨⟨(R u91 Z548 91),(R Z4874 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1253 u120 120),Z5841,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2348,(R Z6844 u98 98),Z2348,Z2348⟩,⟨Z3278,(R Z7386 u110 110),Z3278,Z3278⟩⟩,⟨⟨Z764,Z5039,Z764,Z764⟩,⟨(R u85 Z1475 85),(R Z6146 u110 110),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2606,(R (R Z6953 u70 70) u110 110),Z2606,Z2606⟩,⟨Z3566,(R Z7530 u98 98),Z3566,Z3566⟩⟩,⟨⟨Z924,(R Z5363 u36 36),Z924,Z924⟩,⟨(R u91 Z1592 91),(R Z6378 u110 110),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2829,Z7068,Z2829,Z2829⟩,⟨Z3813,Z7792,Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z187,(R (R Z4789 u8 8) u36 36),Z187,Z187⟩,⟨Z1155,(R Z5748 u120 120),Z1155,Z1155⟩,⟨(R u121 Z2093 121),(R Z6742 u110 110),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z3118 57),(R (R Z7246 u10 10) u74 74),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z4901 u8 8),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1355,(R Z5953 u70 70),Z1355,Z1355⟩,⟨Z2414,Z6883,Z2414,Z2414⟩,⟨(R Z3314 u120 120),(R Z7428 u110 110),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z790,Z5089,Z790,Z790⟩,⟨Z1512,(R (R Z6197 u10 10) u74 74),Z1512,Z1512⟩,⟨Z2648,(R (R Z6986 u70 70) u110 110),Z2648,Z2648⟩,⟨Z3615,(R Z7647 u98 98),Z3615,Z3615⟩⟩,⟨⟨(R u91 Z971 91),(R Z5421 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1641,(R Z6512 u110 110),Z1641,Z1641⟩,⟨Z2872,(R Z7133 u98 98),Z2872,Z2872⟩,⟨Z3841,Z7848,Z3841,Z3841⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z982 91),(R Z5460 u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1646,(R (R Z6546 u98 98) u110 110),Z1646,Z1646⟩,⟨(R u121 Z2930 121),Z7144,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z193,(R Z4796 u8 8),Z193,Z193⟩,⟨(R Z1174 u21 21),(R Z5753 u36 36),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u44 Z2131 44),(R (R Z6750 u10 10) u74 74),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨Z3172,(R (R (R Z7253 u10 10) u74 74) u98 98),Z3172,Z3172⟩⟩,⟨⟨Z640,Z4910,Z640,Z640⟩,⟨(R u27 Z1365 27),Z5973,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R Z2432 u103 103) u109 109),(R Z6892 u70 70),(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,⟨Z3322,(R Z7438 u110 110),Z3322,Z3322⟩⟩,⟨⟨(R Z801 u8 8),Z5100,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1518,(R (R Z6219 u10 10) u74 74),Z1518,Z1518⟩,⟨Z2658,(R (R Z6997 u70 70) u98 98),Z2658,Z2658⟩,⟨Z3633,Z7655,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z4095,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1021,(R Z5532 u36 36),Z1021,Z1021⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6580 u110 110),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u57 Z2947 57),(R (R Z7179 u10 10) u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z343,(R (R Z4828 u8 8) u36 36),Z343,Z343⟩,⟨Z1194,(R (R Z5779 u36 36) u120 120),Z1194,Z1194⟩,⟨(R u44 Z2226 44),Z6778,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z3233,(R (R Z7286 u10 10) u74 74),Z3233,Z3233⟩⟩,⟨⟨Z680,Z4957,Z680,Z680⟩,⟨(R u91 Z1391 91),(R Z6038 u70 70),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u104 Z2481 104),(R (R (R (R Z6914 u10 10) u70 70) u74 74) u118 118),(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3385,(R Z7475 u110 110),Z3385,Z3385⟩⟩,⟨⟨Z824,Z5163,Z824,Z824⟩,⟨Z1541,Z6295,Z1541,Z1541⟩,⟨(R Z2695 u120 120),(R (R Z7028 u70 70) u118 118),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3670,(R (R Z7735 u98 98) u110 110),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4744 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1039,(R (R Z5613 u36 36) u120 120),Z1039,Z1039⟩,⟨(R (R Z1817 u97 97) u103 103),Z6697,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u121 Z2981 121),(R (R Z7200 u10 10) u74 74),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z400 u70 70),(R (R Z4860 u8 8) u36 36),(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R Z1226 u8 8),(R Z5807 u120 120),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u37 Z2285 37),Z6805,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3267,Z7339,Z3267,Z3267⟩⟩,⟨⟨Z742,Z5021,Z742,Z742⟩,⟨(R u91 Z1424 91),(R Z6086 u70 70),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2571,(R Z6937 u70 70),Z2571,Z2571⟩,⟨Z3508,Z7507,Z3508,Z3508⟩⟩,⟨⟨Z906,Z5261,Z906,Z906⟩,⟨(R u27 Z1565 27),Z6343,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2777 u38 38),(R (R (R Z7047 u10 10) u74 74) u110 110),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3756,(R Z7764 u98 98),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4762 u8 8),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1111,(R Z5716 u36 36),Z1111,Z1111⟩,⟨(R u37 Z1973 37),(R Z6722 u70 70),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z3089,(R (R Z7233 u10 10) u74 74),Z3089,Z3089⟩⟩,⟨⟨(R u91 Z558 91),(R Z4882 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5850,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2355 u38 38),(R Z6869 u110 110),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3283,Z7400,Z3283,Z3283⟩⟩,⟨⟨Z771,(R Z5052 u120 120),Z771,Z771⟩,⟨Z1496,(R (R Z6174 u10 10) u74 74),Z1496,Z1496⟩,⟨Z2623,(R Z6971 u70 70),Z2623,Z2623⟩,⟨Z3577,(R (R Z7554 u110 110) u118 118),Z3577,Z3577⟩⟩,⟨⟨Z931,(R Z5379 u36 36),Z931,Z931⟩,⟨Z1620,Z6394,Z1620,Z1620⟩,⟨(R (R (R Z2855 u103 103) u117 117) u120 120),Z7090,(R (R (R Z2855 u103 103) u117 117) u120 120),(R (R (R Z2855 u103 103) u117 117) u120 120)⟩,⟨Z3821,(R (R Z7834 u110 110) u118 118),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3873,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1001,(R Z5472 u36 36),Z1001,Z1001⟩,⟨Z1650,(R Z6552 u98 98),Z1650,Z1650⟩,⟨(R u121 Z2934 121),(R Z7161 u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4803 u8 8) u36 36),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1178 85),(R Z5758 u36 36),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R (R (R Z2169 u74 74) u98 98) u108 108) u110 110),(R (R Z6755 u10 10) u74 74),(R (R (R (R Z2169 u74 74) u98 98) u108 108) u110 110),(R (R (R (R Z2169 u74 74) u98 98) u108 108) u110 110)⟩,⟨Z3176,(R (R (R Z7259 u10 10) u74 74) u110 110),Z3176,Z3176⟩⟩,⟨⟨Z647,Z4915,Z647,Z647⟩,⟨(R u91 Z1378 91),Z5986,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2436 44),(R (R Z6898 u70 70) u118 118),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3351,(R (R Z7447 u98 98) u110 110),Z3351,Z3351⟩⟩,⟨⟨Z806,(R Z5111 u120 120),Z806,Z806⟩,⟨Z1528,(R (R (R Z6223 u10 10) u74 74) u118 118),Z1528,Z1528⟩,⟨(R Z2670 u36 36),(R (R Z7003 u70 70) u110 110),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3641,(R Z7674 u110 110),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4657 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1027,(R Z5546 u36 36),Z1027,Z1027⟩,⟨Z1765,(R Z6592 u118 118),Z1765,Z1765⟩,⟨(R u57 Z2952 57),(R (R (R Z7185 u10 10) u74 74) u118 118),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z350 u69 69) u103 103),(R Z4846 u8 8),(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨Z1203,(R (R Z5785 u36 36) u120 120),Z1203,Z1203⟩,⟨(R u44 Z2233 44),(R Z6783 u98 98),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z3246,(R (R (R Z7290 u10 10) u74 74) u118 118),Z3246,Z3246⟩⟩,⟨⟨Z687,Z4988,Z687,Z687⟩,⟨(R u27 Z1395 27),(R Z6043 u70 70),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u57 Z2499 57),(R Z6921 u70 70),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3441,(R Z7480 u118 118),Z3441,Z3441⟩⟩,⟨⟨Z828,Z5177,Z828,Z828⟩,⟨Z1546,(R Z6311 u98 98),Z1546,Z1546⟩,⟨(R u37 Z2703 37),(R Z7032 u70 70),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3727,(R Z7739 u98 98),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4750 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1070 85),(R (R Z5668 u36 36) u120 120),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u104 Z1863 104),(R Z6701 u118 118),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7205 u10 10) u74 74) u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z4865 u8 8) u36 36),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1235,(R Z5819 u120 120),Z1235,Z1235⟩,⟨Z2332,(R Z6826 u118 118),Z2332,Z2332⟩,⟨Z3271,(R Z7353 u98 98),Z3271,Z3271⟩⟩,⟨⟨Z754,Z5027,Z754,Z754⟩,⟨(R u91 Z1428 91),(R Z6096 u70 70),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2591 u98 98),(R (R Z6943 u70 70) u118 118),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3545,(R Z7516 u110 110),Z3545,Z3545⟩⟩,⟨⟨Z910,Z5282,Z910,Z910⟩,⟨(R u27 Z1572 27),Z6357,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2811,(R (R Z7051 u10 10) u74 74),Z2811,Z2811⟩,⟨Z3784,(R Z7768 u98 98),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z176,(R Z4766 u8 8),Z176,Z176⟩,⟨Z1115,Z5724,Z1115,Z1115⟩,⟨(R u104 (R u102 Z2050 102) 104),(R (R Z6728 u70 70) u118 118),(R u104 (R u102 Z2050 102) 104),(R u104 (R u102 Z2050 102) 104)⟩,⟨Z3100,(R (R Z7237 u10 10) u74 74),Z3100,Z3100⟩⟩,⟨⟨(R u44 Z583 44),(R Z4887 u8 8),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1307,(R Z5858 u120 120),Z1307,Z1307⟩,⟨Z2392,(R Z6873 u110 110),Z2392,Z2392⟩,⟨Z3293,Z7406,Z3293,Z3293⟩⟩,⟨⟨Z778,Z5056,Z778,Z778⟩,⟨Z1503,(R (R Z6179 u10 10) u74 74),Z1503,Z1503⟩,⟨Z2639,(R Z6977 u70 70),Z2639,Z2639⟩,⟨Z3593,Z7559,Z3593,Z3593⟩⟩,⟨⟨Z935,(R Z5386 u120 120),Z935,Z935⟩,⟨Z1626,(R Z6472 u110 110),Z1626,Z1626⟩,⟨Z2860,Z7094,Z2860,Z2860⟩,⟨Z3825,(R Z7839 u110 110),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3879,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1006,Z5479,Z1006,Z1006⟩,⟨Z1654,(R Z6556 u98 98),Z1654,Z1654⟩,⟨(R u121 Z2939 121),Z7166,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z300,(R Z4808 u8 8),Z300,Z300⟩,⟨Z1183,(R (R Z5770 u36 36) u120 120),Z1183,Z1183⟩,⟨(R u44 Z2175 44),(R (R (R Z6761 u10 10) u74 74) u118 118),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z3188,(R (R (R Z7278 u10 10) u74 74) u110 110),Z3188,Z3188⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z4927 u36 36),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u91 Z1382 91),(R Z6005 u110 110),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2442 44),(R (R (R Z6903 u10 10) u70 70) u74 74),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3372,(R Z7451 u98 98),Z3372,Z3372⟩⟩,⟨⟨Z813,(R Z5138 u36 36),Z813,Z813⟩,⟨Z1533,(R (R Z6228 u10 10) u74 74),Z1533,Z1533⟩,⟨Z2677,(R Z7007 u70 70),Z2677,Z2677⟩,⟨Z3647,(R Z7679 u118 118),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4727,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1031,(R Z5550 u36 36),Z1031,Z1031⟩,⟨(R Z1789 u36 36),(R Z6660 u110 110),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 Z2973 121),(R (R Z7190 u10 10) u74 74),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4851 u8 8),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1210,Z5789,Z1210,Z1210⟩,⟨(R u44 Z2242 44),Z6795,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3258,Z7296,Z3258,Z3258⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z5003,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R u27 Z1400 27),(R (R Z6064 u70 70) u98 98),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2541,(R Z6927 u70 70),Z2541,Z2541⟩,⟨Z3469,Z7485,Z3469,Z3469⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5190,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1550,(R Z6327 u110 110),Z1550,Z1550⟩,⟨Z2757,(R Z7036 u70 70),Z2757,Z2757⟩,⟨Z3745,(R (R (R Z7756 u98 98) u110 110) u118 118),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4754 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R Z5708 u36 36),(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R u37 Z1880 37),Z6712,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7211 u10 10) u74 74),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4870 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1250 u120 120),Z5825,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2341,(R Z6839 u98 98),Z2341,Z2341⟩,⟨Z3275,(R Z7361 u98 98),Z3275,Z3275⟩⟩,⟨⟨Z759,Z5033,Z759,Z759⟩,⟨(R Z1468 u21 21),Z6112,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2595,(R Z6948 u70 70),Z2595,Z2595⟩,⟨Z3551,(R (R Z7525 u98 98) u110 110),Z3551,Z3551⟩⟩,⟨⟨Z920,(R Z5330 u36 36),Z920,Z920⟩,⟨(R u91 Z1586 91),(R Z6363 u98 98),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2824,(R Z7062 u110 110),Z2824,Z2824⟩,⟨Z3799,(R Z7786 u110 110),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z183,(R Z4781 u8 8),Z183,Z183⟩,⟨Z1132,Z5736,Z1132,Z1132⟩,⟨Z2064,Z6734,Z2064,Z2064⟩,⟨(R u57 Z3106 57),(R (R Z7243 u10 10) u74 74),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z612 u74 74),(R (R Z4898 u8 8) u120 120),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1348,(R Z5871 u120 120),Z1348,Z1348⟩,⟨Z2404,(R Z6878 u118 118),Z2404,Z2404⟩,⟨Z3309,Z7410,Z3309,Z3309⟩⟩,⟨⟨Z784,Z5077,Z784,Z784⟩,⟨Z1508,(R (R Z6187 u10 10) u74 74),Z1508,Z1508⟩,⟨Z2645,(R Z6981 u70 70),Z2645,Z2645⟩,⟨Z3603,(R Z7640 u118 118),Z3603,Z3603⟩⟩,⟨⟨(R u27 Z954 27),Z5397,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1632,(R Z6484 u118 118),Z1632,Z1632⟩,⟨Z2866,Z7123,Z2866,Z2866⟩,⟨Z3833,(R Z7843 u118 118),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3888,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1014,(R Z5504 u120 120),Z1014,Z1014⟩,⟨Z1658,(R Z6567 u98 98),Z1658,Z1658⟩,⟨(R u121 Z2943 121),(R (R Z7174 u10 10) u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z324 u8 8),(R Z4812 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1188 85),(R Z5774 u36 36),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2219 u108 108),Z6767,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R (R Z3209 u110 110) u118 118),(R (R (R Z7282 u10 10) u74 74) u110 110),(R (R Z3209 u110 110) u118 118),(R (R Z3209 u110 110) u118 118)⟩⟩,⟨⟨Z673,Z4943,Z673,Z673⟩,⟨(R u91 Z1387 91),Z6014,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2454 44),(R (R (R Z6908 u10 10) u70 70) u74 74),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3378,(R Z7458 u118 118),Z3378,Z3378⟩⟩,⟨⟨Z818,Z5147,Z818,Z818⟩,⟨Z1537,(R Z6272 u110 110),Z1537,Z1537⟩,⟨Z2687,(R (R (R Z7024 u70 70) u110 110) u118 118),Z2687,Z2687⟩,⟨Z3663,(R Z7693 u98 98),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4740 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1035,Z5570,Z1035,Z1035⟩,⟨Z1811,(R Z6680 u118 118),Z1811,Z1811⟩,⟨(R u121 Z2977 121),(R (R (R Z7196 u10 10) u74 74) u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z396,(R Z4856 u8 8),Z396,Z396⟩,⟨Z1219,(R Z5798 u120 120),Z1219,Z1219⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6801,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨Z3263,(R Z7310 u98 98),Z3263,Z3263⟩⟩,⟨⟨Z726,(R Z5014 u36 36),Z726,Z726⟩,⟨(R u27 Z1404 27),(R (R Z6078 u70 70) u110 110),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2557,(R Z6932 u70 70),Z2557,Z2557⟩,⟨Z3473,Z7501,Z3473,Z3473⟩⟩,⟨⟨Z883,Z5199,Z883,Z883⟩,⟨(R u27 Z1554 27),Z6336,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2768,(R (R Z7041 u10 10) u74 74),Z2768,Z2768⟩,⟨Z3750,(R (R Z7760 u98 98) u118 118),Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4758 u8 8) u36 36),Z141,Z141⟩,⟨Z1107,(R Z5712 u36 36),Z1107,Z1107⟩,⟨(R u37 Z1969 37),(R Z6717 u70 70),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u44 Z3066 44),(R (R Z7227 u10 10) u74 74),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4875 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5843 u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2350 u38 38),(R (R Z6845 u98 98) u118 118),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3279,(R Z7389 u118 118),Z3279,Z3279⟩⟩,⟨⟨Z765,Z5040,Z765,Z765⟩,⟨(R u85 Z1481 85),(R Z6148 u110 110),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2615,(R Z6954 u70 70),Z2615,Z2615⟩,⟨Z3568,(R Z7533 u110 110),Z3568,Z3568⟩⟩,⟨⟨Z925,(R Z5373 u36 36),Z925,Z925⟩,⟨(R u91 Z1596 91),(R Z6379 u110 110),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2830,Z7084,Z2830,Z2830⟩,⟨Z3814,Z7793,Z3814,Z3814⟩⟩⟩,⟨⟨⟨Z188,(R Z4790 u8 8),Z188,Z188⟩,⟨Z1158,(R Z5749 u120 120),Z1158,Z1158⟩,⟨(R u121 Z2106 121),(R Z6745 u118 118),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z3132 121),(R (R Z7247 u10 10) u74 74),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4902 u8 8),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1356 u74 74),(R Z5954 u70 70),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2418,(R (R (R Z6884 u10 10) u70 70) u74 74),Z2418,Z2418⟩,⟨(R Z3315 u120 120),Z7429,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z793,Z5090,Z793,Z793⟩,⟨Z1513,(R (R Z6198 u10 10) u74 74),Z1513,Z1513⟩,⟨Z2649,(R (R Z6989 u70 70) u118 118),Z2649,Z2649⟩,⟨Z3616,(R Z7648 u98 98),Z3616,Z3616⟩⟩,⟨⟨(R u91 Z973 91),Z5431,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1642,(R Z6533 u98 98),Z1642,Z1642⟩,⟨Z2874,(R (R Z7134 u98 98) u118 118),Z2874,Z2874⟩,⟨Z3854,(R Z7850 u118 118),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z985,Z5461,Z985,Z985⟩,⟨Z1647,(R (R Z6547 u98 98) u110 110),Z1647,Z1647⟩,⟨(R u121 Z2931 121),(R Z7158 u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4797 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1175 85),(R Z5754 u36 36),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R Z6752 u10 10) u74 74),(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,⟨Z3173,(R (R (R (R Z7254 u10 10) u74 74) u98 98) u118 118),Z3173,Z3173⟩⟩,⟨⟨Z642,(R Z4911 u36 36),Z642,Z642⟩,⟨(R u27 Z1371 27),Z5974,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2433 u103 103),(R (R Z6895 u70 70) u110 110),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3326,Z7440,Z3326,Z3326⟩⟩,⟨⟨(R Z802 u8 8),Z5104,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1521,(R (R Z6220 u10 10) u74 74),Z1521,Z1521⟩,⟨Z2660,(R (R (R Z6998 u70 70) u98 98) u118 118),Z2660,Z2660⟩,⟨Z3635,Z7656,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4573 u36 36) u120 120),Z35,Z35⟩,⟨Z1022,(R Z5542 u36 36),Z1022,Z1022⟩,⟨(R (R Z1734 u36 36) u38 38),Z6585,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u57 Z2948 57),(R (R (R Z7182 u10 10) u74 74) u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z347 u69 69),(R Z4829 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1199,(R Z5780 u36 36),Z1199,Z1199⟩,⟨(R u44 Z2227 44),Z6779,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z3236,(R (R (R Z7287 u10 10) u74 74) u118 118),Z3236,Z3236⟩⟩,⟨⟨Z681,Z4959,Z681,Z681⟩,⟨(R u91 Z1392 91),(R Z6040 u70 70),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2484 u108 108) u110 110),(R (R (R Z6915 u10 10) u70 70) u74 74),(R (R Z2484 u108 108) u110 110),(R (R Z2484 u108 108) u110 110)⟩,⟨Z3386,(R (R Z7476 u110 110) u118 118),Z3386,Z3386⟩⟩,⟨⟨Z825,(R Z5174 u120 120),Z825,Z825⟩,⟨Z1543,Z6304,Z1543,Z1543⟩,⟨(R Z2696 u120 120),(R Z7029 u70 70),(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3684,(R Z7736 u98 98),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4745 u8 8),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1040,Z5635,Z1040,Z1040⟩,⟨(R u104 Z1850 104),Z6698,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u121 Z2982 121),(R (R Z7201 u10 10) u74 74),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4861 u8 8) u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1227 u8 8),(R Z5812 u120 120),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u37 Z2287 37),(R Z6819 u98 98),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3268,(R Z7340 u118 118),Z3268,Z3268⟩⟩,⟨⟨Z744,Z5022,Z744,Z744⟩,⟨(R u91 Z1425 91),(R Z6088 u70 70),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2582,(R (R Z6940 u70 70) u110 110),Z2582,Z2582⟩,⟨Z3512,(R Z7509 u118 118),Z3512,Z3512⟩⟩,⟨⟨Z907,(R Z5268 u36 36),Z907,Z907⟩,⟨(R u27 Z1566 27),Z6344,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2778 u38 38),(R (R Z7048 u10 10) u74 74),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3757,(R Z7765 u98 98),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z4763 u8 8),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1112,Z5719,Z1112,Z1112⟩,⟨(R u37 Z1974 37),(R (R Z6725 u70 70) u110 110),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z3093,(R (R Z7234 u10 10) u74 74),Z3093,Z3093⟩⟩,⟨⟨Z565,(R Z4883 u8 8),Z565,Z565⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5851,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2382,(R Z6870 u110 110),Z2382,Z2382⟩,⟨Z3284,(R Z7401 u98 98),Z3284,Z3284⟩⟩,⟨⟨Z773,(R Z5053 u120 120),Z773,Z773⟩,⟨Z1500,(R (R Z6175 u10 10) u74 74),Z1500,Z1500⟩,⟨Z2626,(R (R Z6972 u70 70) u98 98),Z2626,Z2626⟩,⟨Z3579,(R Z7555 u110 110),Z3579,Z3579⟩⟩,⟨⟨Z932,(R Z5380 u36 36),Z932,Z932⟩,⟨Z1621,Z6396,Z1621,Z1621⟩,⟨(R (R (R Z2856 u103 103) u117 117) u120 120),Z7091,(R (R (R Z2856 u103 103) u117 117) u120 120),(R (R (R Z2856 u103 103) u117 117) u120 120)⟩,⟨Z3822,(R Z7835 u110 110),Z3822,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3874,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1002,Z5474,Z1002,Z1002⟩,⟨Z1651,(R Z6553 u98 98),Z1651,Z1651⟩,⟨(R u121 Z2935 121),(R Z7162 u110 110),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4804 u8 8),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1180,(R Z5760 u36 36),Z1180,Z1180⟩,⟨Z2170,(R (R (R Z6758 u10 10) u74 74) u110 110),Z2170,Z2170⟩,⟨Z3177,(R (R (R Z7262 u10 10) u74 74) u118 118),Z3177,Z3177⟩⟩,⟨⟨Z656,(R Z4917 u120 120),Z656,Z656⟩,⟨(R u91 Z1379 91),(R Z5989 u98 98),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2438,(R Z6899 u70 70),Z2438,Z2438⟩,⟨Z3352,(R Z7448 u98 98),Z3352,Z3352⟩⟩,⟨⟨Z807,Z5115,Z807,Z807⟩,⟨Z1529,(R (R (R Z6224 u10 10) u74 74) u118 118),Z1529,Z1529⟩,⟨(R Z2671 u36 36),(R Z7004 u70 70),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3642,(R (R Z7675 u110 110) u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4659 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1028,(R (R Z5547 u36 36) u120 120),Z1028,Z1028⟩,⟨(R Z1786 u36 36),Z6596,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u57 Z2953 57),(R (R Z7186 u10 10) u74 74),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R Z4847 u8 8),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1205,(R Z5786 u36 36),Z1205,Z1205⟩,⟨(R u44 Z2235 44),(R Z6787 u110 110),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z3247,(R (R (R Z7291 u10 10) u74 74) u118 118),Z3247,Z3247⟩⟩,⟨⟨Z691,Z4993,Z691,Z691⟩,⟨(R u27 Z1396 27),(R Z6044 u70 70),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u121 Z2516 121),(R (R Z6922 u70 70) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3443,Z7481,Z3443,Z3443⟩⟩,⟨⟨Z829,(R Z5187 u120 120),Z829,Z829⟩,⟨Z1547,(R Z6312 u98 98),Z1547,Z1547⟩,⟨(R u37 Z2712 37),(R Z7033 u70 70),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3729,(R Z7740 u98 98),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4751 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5669 u36 36),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z6703 u118 118),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7206 u10 10) u74 74),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z512,(R (R Z4866 u8 8) u36 36),Z512,Z512⟩,⟨Z1239,Z5820,Z1239,Z1239⟩,⟨Z2335,(R Z6829 u98 98),Z2335,Z2335⟩,⟨Z3272,(R (R Z7356 u98 98) u110 110),Z3272,Z3272⟩⟩,⟨⟨Z755,Z5028,Z755,Z755⟩,⟨(R u91 Z1429 91),(R Z6100 u70 70),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2592 u98 98) u118 118),(R Z6944 u70 70),(R (R Z2592 u98 98) u118 118),(R (R Z2592 u98 98) u118 118)⟩,⟨Z3546,Z7518,Z3546,Z3546⟩⟩,⟨⟨Z911,Z5291,Z911,Z911⟩,⟨(R u91 Z1580 91),Z6359,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2813,(R (R Z7052 u10 10) u74 74),Z2813,Z2813⟩,⟨Z3786,(R Z7783 u110 110),Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z177,(R Z4767 u8 8),Z177,Z177⟩,⟨(R u85 Z1122 85),Z5725,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u104 (R u102 Z2052 102) 104),(R Z6729 u70 70),(R u104 (R u102 Z2052 102) 104),(R u104 (R u102 Z2052 102) 104)⟩,⟨(R Z3101 u108 108),(R (R (R Z7238 u10 10) u74 74) u98 98),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4888 u8 8),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1329,(R Z5859 u120 120),Z1329,Z1329⟩,⟨Z2398,Z6874,Z2398,Z2398⟩,⟨Z3297,Z7407,Z3297,Z3297⟩⟩,⟨⟨Z780,Z5062,Z780,Z780⟩,⟨Z1504,(R (R Z6180 u10 10) u74 74),Z1504,Z1504⟩,⟨Z2641,(R Z6978 u70 70),Z2641,Z2641⟩,⟨Z3594,Z7562,Z3594,Z3594⟩⟩,⟨⟨Z936,Z5387,Z936,Z936⟩,⟨Z1628,Z6474,Z1628,Z1628⟩,⟨Z2861,(R Z7112 u110 110),Z2861,Z2861⟩,⟨Z3826,(R (R Z7840 u110 110) u118 118),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3880,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1008,(R Z5490 u120 120),Z1008,Z1008⟩,⟨Z1655,(R (R Z6560 u98 98) u118 118),Z1655,Z1655⟩,⟨(R u121 Z2940 121),(R Z7167 u118 118),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4809 u8 8) u120 120),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1184,(R Z5771 u36 36),Z1184,Z1184⟩,⟨(R u44 Z2179 44),(R (R Z6762 u10 10) u74 74),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z3197,(R (R (R Z7279 u10 10) u74 74) u110 110),Z3197,Z3197⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z4928,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u91 Z1383 91),(R Z6006 u110 110),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2447 44),(R (R (R Z6905 u10 10) u70 70) u74 74),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3373,(R Z7452 u98 98),Z3373,Z3373⟩⟩,⟨⟨Z815,Z5141,Z815,Z815⟩,⟨Z1534,(R (R Z6230 u10 10) u74 74),Z1534,Z1534⟩,⟨Z2681,(R Z7008 u70 70),Z2681,Z2681⟩,⟨Z3649,(R Z7682 u118 118),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z88,(R Z4733 u8 8),Z88,Z88⟩,⟨Z1032,Z5553,Z1032,Z1032⟩,⟨Z1791,(R (R Z6664 u110 110) u118 118),Z1791,Z1791⟩,⟨(R u121 Z2974 121),(R (R Z7191 u10 10) u74 74),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z387,(R Z4852 u8 8),Z387,Z387⟩,⟨Z1212,Z5790,Z1212,Z1212⟩,⟨(R u44 (R Z2244 u36 36) 44),(R Z6796 u98 98),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨Z3259,(R Z7301 u110 110),Z3259,Z3259⟩⟩,⟨⟨(R (R (R Z722 u70 70) u74 74) u110 110),Z5005,(R (R (R Z722 u70 70) u74 74) u110 110),(R (R (R Z722 u70 70) u74 74) u110 110)⟩,⟨(R u27 Z1401 27),(R Z6066 u70 70),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2547,(R Z6928 u70 70),Z2547,Z2547⟩,⟨Z3470,(R Z7486 u118 118),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z866 65),Z5191,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1551,Z6332,Z1551,Z1551⟩,⟨Z2762,(R (R Z7037 u10 10) u74 74),Z2762,Z2762⟩,⟨Z3746,(R (R Z7757 u98 98) u110 110),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4755 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R Z5709 u36 36),(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R u37 Z1882 37),(R (R (R Z6714 u10 10) u70 70) u74 74),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7212 u10 10) u74 74) u118 118),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4872 u8 8) u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1251 u120 120),(R Z5834 u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2342,(R (R Z6842 u98 98) u110 110),Z2342,Z2342⟩,⟨Z3276,(R Z7367 u118 118),Z3276,Z3276⟩⟩,⟨⟨Z760,Z5035,Z760,Z760⟩,⟨(R Z1469 u21 21),Z6114,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2600,(R (R Z6949 u70 70) u98 98),Z2600,Z2600⟩,⟨Z3563,(R Z7526 u98 98),Z3563,Z3563⟩⟩,⟨⟨Z921,(R Z5353 u36 36),Z921,Z921⟩,⟨(R u91 Z1590 91),Z6368,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2827,Z7064,Z2827,Z2827⟩,⟨Z3810,Z7787,Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z184,(R Z4782 u8 8),Z184,Z184⟩,⟨(R (R Z1147 u70 70) u118 118),Z5737,(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨(R u57 Z2070 57),Z6736,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z3112 57),(R (R Z7244 u10 10) u74 74),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z4899 u8 8) u120 120),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1351,Z5872,Z1351,Z1351⟩,⟨Z2406,Z6880,Z2406,Z2406⟩,⟨(R Z3311 u120 120),(R Z7424 u98 98),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z787,(R Z5078 u36 36),Z787,Z787⟩,⟨Z1510,(R (R (R Z6194 u10 10) u74 74) u98 98),Z1510,Z1510⟩,⟨Z2646,(R (R Z6982 u70 70) u98 98),Z2646,Z2646⟩,⟨Z3613,(R Z7643 u98 98),Z3613,Z3613⟩⟩,⟨⟨(R u91 Z964 91),Z5400,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1635,Z6488,Z1635,Z1635⟩,⟨Z2868,Z7126,Z2868,Z2868⟩,⟨Z3835,Z7844,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4023 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1016,(R Z5505 u120 120),Z1016,Z1016⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6568 u98 98),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2944 121),(R (R Z7176 u10 10) u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z326,(R (R Z4816 u8 8) u36 36),Z326,Z326⟩,⟨(R u85 Z1189 85),(R (R Z5775 u36 36) u120 120),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z2220 u108 108),(R Z6769 u98 98),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R (R Z3210 u110 110) u118 118),(R (R Z7283 u10 10) u74 74),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨Z674,Z4944,Z674,Z674⟩,⟨(R u91 Z1388 91),Z6016,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u104 Z2469 104),(R (R (R (R Z6911 u10 10) u70 70) u74 74) u110 110),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3380,Z7459,Z3380,Z3380⟩⟩,⟨⟨Z819,(R Z5148 u36 36),Z819,Z819⟩,⟨Z1538,Z6276,Z1538,Z1538⟩,⟨Z2688,(R (R Z7025 u70 70) u110 110),Z2688,Z2688⟩,⟨Z3665,(R Z7696 u98 98),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4741 u8 8) u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1036,Z5587,Z1036,Z1036⟩,⟨(R (R Z1812 u97 97) u103 103),Z6688,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u121 Z2978 121),(R (R Z7197 u10 10) u74 74),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4857 u8 8),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R Z1222 u8 8),Z5799,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6802,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨Z3264,(R Z7317 u118 118),Z3264,Z3264⟩⟩,⟨⟨Z728,(R Z5015 u36 36),Z728,Z728⟩,⟨(R u91 Z1421 91),(R (R Z6080 u70 70) u110 110),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2558,(R Z6934 u70 70),Z2558,Z2558⟩,⟨Z3475,(R Z7502 u98 98),Z3475,Z3475⟩⟩,⟨⟨Z894,Z5201,Z894,Z894⟩,⟨(R u27 Z1558 27),(R Z6338 u118 118),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2771,(R (R Z7042 u10 10) u74 74),Z2771,Z2771⟩,⟨Z3752,(R Z7761 u98 98),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4759 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1108,(R (R Z5713 u36 36) u120 120),Z1108,Z1108⟩,⟨(R u37 Z1970 37),(R Z6719 u70 70),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u44 Z3069 44),(R (R (R Z7228 u10 10) u74 74) u98 98),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4876 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5847 u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2351 u38 38),(R Z6847 u98 98),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3280,(R Z7392 u118 118),Z3280,Z3280⟩⟩,⟨⟨Z766,Z5041,Z766,Z766⟩,⟨(R u85 Z1482 85),Z6162,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2616,(R Z6955 u70 70),Z2616,Z2616⟩,⟨Z3572,Z7535,Z3572,Z3572⟩⟩,⟨⟨Z926,(R Z5375 u36 36),Z926,Z926⟩,⟨(R u91 Z1597 91),(R Z6380 u110 110),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2831,(R Z7085 u98 98),Z2831,Z2831⟩,⟨Z3816,(R Z7795 u118 118),Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z189,(R Z4792 u8 8),Z189,Z189⟩,⟨Z1167,Z5750,Z1167,Z1167⟩,⟨(R (R Z2112 u97 97) u109 109),Z6746,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u121 Z3138 121),(R (R (R Z7248 u10 10) u74 74) u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z4903 u8 8),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R Z1357 u74 74),(R Z5955 u70 70),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2427,(R Z6889 u70 70),Z2427,Z2427⟩,⟨(R Z3316 u120 120),Z7430,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z796,Z5091,Z796,Z796⟩,⟨Z1514,(R (R (R Z6210 u10 10) u74 74) u110 110),Z1514,Z1514⟩,⟨Z2651,(R (R Z6992 u70 70) u98 98),Z2651,Z2651⟩,⟨Z3619,(R (R Z7649 u98 98) u118 118),Z3619,Z3619⟩⟩,⟨⟨(R u91 Z977 91),Z5432,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1643,(R Z6534 u98 98),Z1643,Z1643⟩,⟨Z2877,(R Z7136 u98 98),Z2877,Z2877⟩,⟨Z3858,Z7851,Z3858,Z3858⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29203 ok29203)
