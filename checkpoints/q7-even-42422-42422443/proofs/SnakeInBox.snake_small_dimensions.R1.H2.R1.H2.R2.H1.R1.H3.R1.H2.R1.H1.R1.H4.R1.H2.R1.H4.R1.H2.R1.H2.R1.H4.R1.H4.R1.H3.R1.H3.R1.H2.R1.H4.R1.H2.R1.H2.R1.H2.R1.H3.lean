import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s27526 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3309873) (lf 90119) (lf 90119)) (node (lf 11745435815) (lf 8043618180232095678508) (lf 11745435815) (lf 11745435815)) (node (lf 5973286981) (lf 1130524467245318232) (lf 5973286981) (lf 5973286981)) (node (lf 129757942939812) (lf 8560145018799807512602) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 1646745) (lf 3285391) (lf 1646745) (lf 1646745)) (node (lf 1433647) (lf 9371954891426951331886) (lf 1433647) (lf 1433647)) (node (lf 14966988999) (lf 693632411967373326) (lf 14966988999) (lf 14966988999)) (node (lf 16175177901) (lf 8191147092427720228900) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013723795) (lf 1008901982968873006) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 9298140900131284402234) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748119) (lf 8559964871516177481748) (lf 119311441748119) (lf 119311441748119)) (node (lf 1126035163149123762) (lf 8117540274411494113342) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 120957017686156) (lf 16644087928) (lf 120957017686156) (lf 120957017686156)) (node (lf 33539064504365) (lf 9298276023513268551766) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101305037) (lf 7010501420816051503126) (lf 15101305037) (lf 15101305037)) (lf 115457101795695841518534718))) (node (node (node (lf 1597579) (lf 3350935) (lf 1597579) (lf 1597579)) (node (lf 11342766245) (lf 139649520484396) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 6051252709085342334988) (lf 1663051) (lf 1663051)) (node (lf 1108013067185733798) (lf 6789194540624220913696) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 7453250302387237781643) (lf 3506553) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015240155279) (lf 8043699249423435006004) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071978771065159822) (lf 7969714093854136991758) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16175194287) (lf 8191327237512327004198) (lf 16175194287) (lf 16175194287))) (node (node (lf 963853893275631750) (lf 1035926879268028468) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416508055) (lf 8855419052257054507084) (lf 12416508055) (lf 12416508055)) (node (lf 9076770979996205891734) (lf 8117306064141126238228) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800663) (lf 8560289170271767347292) (lf 8523800663) (lf 8523800663))) (node (node (lf 6375858203) (lf 1135024762768031830) (lf 6375858203) (lf 6375858203)) (node (lf 17114325167) (lf 9372081019704308629600) (lf 17114325167) (lf 17114325167)) (node (lf 15101321435) (lf 936831191234347030) (lf 15101321435) (lf 15101321435)) (lf 3162371))) (node (node (node (lf 319495) (lf 3260753) (lf 319495) (lf 319495)) (node (lf 3959775243) (lf 6862999539014284247086) (lf 3959775243) (lf 3959775243)) (node (lf 44535388921869) (lf 972854491232043020) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712016041) (lf 882793492458733600) (lf 16712016041) (lf 16712016041))) (node (node (lf 783705509597364358) (lf 3539327) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 62125695688749) (lf 8265123228703135580212) (lf 62125695688749) (lf 62125695688749)) (node (lf 15101206733) (lf 855761998687207438) (lf 15101206733) (lf 15101206733)) (node (lf 16175194321) (lf 855785088431390776) (lf 16175194321) (lf 16175194321))) (node (node (lf 12416393365) (lf 1135009369000722439) (lf 12416393365) (lf 12416393365)) (node (lf 1405189058262892584) (lf 139652339056726) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 1117012018962432152) (lf 8191210134026410508308) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 16712130793)) (node (node (lf 2617548835) (lf 1135030260460388448) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 1130507970409906202) (lf 13624713411) (lf 13624713411)) (node (lf 53332555800609) (lf 8191291199919214952470) (lf 53332555800609) (lf 53332555800609)) (lf 3178773))) (node (node (node (lf 598033) (lf 3539291) (lf 598033) (lf 598033)) (node (lf 33538124849165) (lf 136351119769646) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724033677) (lf 5903633721598635327502) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056431) (lf 7674737335355692335136) (lf 2056431) (lf 2056431))) (node (node (lf 10805715085) (lf 1080958477495304236) (lf 10805715085) (lf 10805715085)) (node (lf 16174686377) (lf 8265060181606887161914) (lf 16174686377) (lf 16174686377)) (node (lf 12470404365078690807826) (lf 8560226076996030562318) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 974931) (lf 972881979022753852) (lf 974931) (lf 974931))) (node (node (lf 120409073868939) (lf 1080976068271767559) (lf 120409073868939) (lf 120409073868939)) (node (lf 136901614280857) (lf 138554572243056) (lf 136901614280857) (lf 136901614280857)) (node (lf 9224371956933029675210) (lf 8117261029244364079126) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2056379)) (node (node (lf 11342749859) (lf 7527055302971760164908) (lf 11342749859) (lf 11342749859)) (node (lf 12027736550504451858438) (lf 1130525563401519142) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15101304993) (lf 8117288053041151606810) (lf 15101304993) (lf 15101304993)) (lf 3260709)))) (node (node (node (node (lf 286731) (lf 3227961) (lf 286731) (lf 286731)) (node (lf 15503515811) (lf 9371783753541599313964) (lf 15503515811) (lf 15503515811)) (node (lf 7047159881) (lf 1130531064717836382) (lf 7047159881) (lf 7047159881)) (node (lf 57731273252903) (lf 8560289133987883630618) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1812045835) (lf 3457393) (lf 1812045835) (lf 1812045835)) (node (lf 34637904994319) (lf 9372026949020989390894) (lf 34637904994319) (lf 34637904994319)) (node (lf 14966988943) (lf 7674539167076483022862) (lf 14966988943) (lf 14966988943)) (node (lf 16980484301) (lf 855774093315112996) (lf 16980484301) (lf 16980484301))) (node (node (lf 1243006692703223812) (lf 1080959577141149742) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 33538930286613) (lf 9298239979323086733370) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804250415303) (lf 6789122476433113088020) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389566517) (lf 8560280146579838173246) (lf 8389566517) (lf 8389566517))) (node (node (lf 6375612443) (lf 16912449543) (lf 6375612443) (lf 6375612443)) (node (lf 1423171021246464044) (lf 9371954915616207143002) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1826911) (lf 792716001816215574) (lf 1826911) (lf 1826911)) (lf 9408965512754617893054))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 9371909854331165917228) (lf 11879653541) (lf 11879653541)) (node (lf 12175256454401242972170) (lf 7674566187574735667212) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 62129454243881) (lf 7674638256163890004000) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9887797121270329483268) (lf 3391869) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 96218744414351) (lf 117659824472116) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750395977) (lf 7010501416418004992014) (lf 53331750395977) (lf 53331750395977)) (node (lf 2089199) (lf 855780690384879664) (lf 2089199) (lf 2089199))) (node (node (lf 3825410071) (lf 1135006071070359604) (lf 3825410071) (lf 3825410071)) (node (lf 12819161239) (lf 9371954907919625748556) (lf 12819161239) (lf 12819161239)) (node (lf 66526963769431) (lf 7674638249566820237332) (lf 66526963769431) (lf 66526963769431)) (lf 2040055)) (node (node (lf 6375858191) (lf 1035947770123173978) (lf 6375858191) (lf 6375858191)) (node (lf 12819308721) (lf 9372081028500401651824) (lf 12819308721) (lf 12819308721)) (node (lf 140202699612375) (lf 1044917583901851670) (lf 140202699612375) (lf 140202699612375)) (lf 3416479))) (node (node (node (lf 1368199) (lf 3424599) (lf 1368199) (lf 1368199)) (node (lf 11611234443) (lf 102266258800686) (lf 11611234443) (lf 11611234443)) (node (lf 51132458639373) (lf 8191291194421656813580) (lf 51132458639373) (lf 51132458639373)) (node (lf 892971) (lf 990879885126238240) (lf 892971) (lf 892971))) (node (node (lf 3288473615) (lf 810742494416699397) (lf 3288473615) (lf 3288473615)) (node (lf 91882494582086001678942224) (lf 9371927873127721943092) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16174948553) (lf 999877188910546958) (lf 16174948553) (lf 16174948553)) (node (lf 16175177937) (lf 999900278654730296) (lf 16175177937) (lf 16175177937))) (node (node (lf 7969822190145161576596) (lf 13690830853) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1515701) (lf 136354072559706) (lf 1515701) (lf 1515701)) (node (lf 104576584825608357357961290) (lf 8560262109091584475156) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 136905641238745)) (node (node (lf 12013838499) (lf 1117024657909678192) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 1130524463084568602) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517664) (lf 8560262110191096102934) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3293461))) (node (node (node (lf 1187975) (lf 3408225) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 8265105211006091182126) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793800333) (lf 675618013457858574) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056363) (lf 8117504229121800667168) (lf 2056363) (lf 2056363))) (node (node (lf 14027202705) (lf 1135001673023848492) (lf 14027202705) (lf 14027202705)) (node (lf 3959857203) (lf 123157785346106) (lf 3959857203) (lf 3959857203)) (node (lf 14698569923) (lf 8191345238716696985614) (lf 14698569923) (lf 14698569923)) (node (lf 679987) (lf 990906273405468732) (lf 679987) (lf 679987))) (node (node (lf 14832378011) (lf 1135019265209892940) (lf 14832378011) (lf 14832378011)) (node (lf 34638710399003) (lf 139654889193596) (lf 34638710399003) (lf 34638710399003)) (node (lf 9224371956382669815962) (lf 6125039690877872898070) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 14020088513050675347548)) (node (node (lf 99517413531813) (lf 7527082324569524437036) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023060679) (lf 138002668585020) (lf 127008023060679) (lf 127008023060679)) (node (lf 8302034753247350751392) (lf 7969786158045244817434) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3227943)))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1204357) (lf 1204357)) (node (lf 3288670247) (lf 9298077842039919706156) (lf 3288670247) (lf 3288670247)) (node (lf 15638012103) (lf 8190993956846249820172) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563297027211302) (lf 738678303845810208) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10403029131) (lf 3391859) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122169870) (lf 7527109350565335220276) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14966939791) (lf 8559982882616152113166) (lf 14966939791) (lf 14966939791)) (node (lf 7584211047) (lf 999889283538452516) (lf 7584211047) (lf 7584211047))) (node (node (lf 12147925139) (lf 837768495663366196) (lf 12147925139) (lf 12147925139)) (node (lf 101716973625493) (lf 117661435084876) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976631447) (lf 7674566191972782178324) (lf 122609976631447) (lf 122609976631447)) (node (lf 2072821) (lf 8191345268403510935620) (lf 2072821) (lf 2072821))) (node (node (lf 4228128783) (lf 17046757502) (lf 4228128783) (lf 4228128783)) (node (lf 69823216705583) (lf 9150666044325327929434) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701911) (lf 8191147084731138834454) (lf 69825498701911) (lf 69825498701911)) (lf 2089185))) (node (node (node (lf 565253) (lf 3293511) (lf 565253) (lf 565253)) (node (lf 15637815465) (lf 9371927868729675431980) (lf 15637815465) (lf 15637815465)) (node (lf 13758980235) (lf 7010501415318493364236) (lf 13758980235) (lf 13758980235)) (node (lf 16175145191) (lf 8560081971703559094304) (lf 16175145191) (lf 16175145191))) (node (node (lf 13758505101) (lf 3506557) (lf 13758505101) (lf 13758505101)) (node (lf 131404458745999) (lf 131953475846196) (lf 131404458745999) (lf 131404458745999)) (node (lf 62127843418129) (lf 7674638246268285353998) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129722499121) (lf 8191210149419573297200) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5972893717) (lf 12483338298) (lf 5972893717) (lf 5972893717)) (node (lf 1107989974287270038) (lf 9372062994310682837068) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 12691900407449987383320) (lf 7674674278363839266836) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 16577781975)) (node (node (lf 6509830169) (lf 1135026961187028997) (lf 6509830169) (lf 6509830169)) (node (lf 1515697) (lf 1130491477332590612) (lf 1515697) (lf 1515697)) (node (lf 1843297) (lf 8191210135125922136086) (lf 1843297) (lf 1843297)) (lf 3227913))) (node (node (node (lf 204807) (lf 3277145) (lf 204807) (lf 204807)) (node (lf 12550758563) (lf 8043699246124900122670) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939109294114897932) (lf 5534689832924518449166) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 811083) (lf 7969849211738563002400) (lf 811083) (lf 811083))) (node (node (lf 5435957261) (lf 918828891043889196) (lf 5435957261) (lf 5435957261)) (node (lf 97318524526737) (lf 9298194940028278063156) (lf 97318524526737) (lf 97318524526737)) (node (lf 123709085556937) (lf 8117423154432903200782) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175145137) (lf 8191291218610912624696) (lf 16175145137) (lf 16175145137))) (node (node (lf 3959644171) (lf 963882479369502796) (lf 3959644171) (lf 3959644171)) (node (lf 1515689) (lf 131956428636256) (lf 1515689) (lf 1515689)) (node (lf 104576584825607806998102042) (lf 6493947550754970746902) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 9187586568371679461560)) (node (node (lf 801734203301724323) (lf 1135039056553410672) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 13490495683) (lf 137999447195680) (lf 13490495683) (lf 13490495683)) (node (lf 15101321437) (lf 6493974574551758274586) (lf 15101321437) (lf 15101321437)) (lf 3522847))) (node (node (node (lf 1187973) (lf 3359079) (lf 1187973) (lf 1187973)) (node (lf 130304007577765) (lf 8265123225404600696878) (lf 130304007577765) (lf 130304007577765)) (node (lf 8117504253868195217548) (lf 7674521152677973508110) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389533805) (lf 8191327234213792120864) (lf 8389533805) (lf 8389533805))) (node (node (lf 1812111379) (lf 1144008871808172039) (lf 1812111379) (lf 1812111379)) (node (lf 1482931) (lf 138550948364346) (lf 1482931) (lf 1482931)) (node (lf 48934106587207) (lf 5903633724897170210836) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007251) (lf 1044953867785797692) (lf 2007251) (lf 2007251))) (node (node (lf 10805747853) (lf 14630821978) (lf 10805747853) (lf 10805747853)) (node (lf 94905178115550791936065562) (lf 9298140915524447191126) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 68725718605901) (lf 7010483406417541988374) (lf 68725718605901) (lf 68725718605901)) (lf 114852565098911132447113276)) (node (node (lf 6641602578041397330052) (lf 8264952087519248678956) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15503909063) (lf 972881979761164350) (lf 15503909063) (lf 15503909063)) (node (lf 16443580613) (lf 855768595756974106) (lf 16443580613) (lf 16443580613)) (lf 3375405)))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 1204359) (lf 1204359)) (node (lf 3825541157) (lf 126455380754476) (lf 3825541157) (lf 3825541157)) (node (lf 14564335817) (lf 7674521151578461880332) (lf 14564335817) (lf 14564335817)) (node (lf 135805189808295) (lf 6494001599448057430048) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11476787339) (lf 3408249) (lf 11476787339) (lf 11476787339)) (node (lf 97318524510351) (lf 8264979113515059462196) (lf 97318524510351) (lf 97318524510351)) (node (lf 16040845455) (lf 7010483402019495477262) (lf 16040845455) (lf 16040845455)) (node (lf 7449927727) (lf 8191210143922015158310) (lf 7449927727) (lf 7449927727))) (node (node (lf 5838659603) (lf 12080701492) (lf 5838659603) (lf 5838659603)) (node (lf 1098977826827436180) (lf 131955086458956) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804116066455) (lf 8560009907512451268628) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523817079) (lf 8191327260602071187536) (lf 8523817079) (lf 8523817079))) (node (node (lf 4228079639) (lf 1080981567239487574) (lf 4228079639) (lf 4228079639)) (node (lf 12819325103) (lf 9372081016405773746266) (lf 12819325103) (lf 12819325103)) (node (lf 6376087639) (lf 7969822184643240591382) (lf 6376087639) (lf 6376087639)) (lf 2040049))) (node (node (node (lf 1613957) (lf 3457357) (lf 1613957) (lf 1613957)) (node (lf 3154485291) (lf 9298194935630231552044) (lf 3154485291) (lf 3154485291)) (node (lf 14698504387) (lf 7969786150348663422988) (lf 14698504387) (lf 14698504387)) (node (lf 16712081641) (lf 7969822190140798730272) (lf 16712081641) (lf 16712081641))) (node (node (lf 3154255887) (lf 3408255) (lf 3154255887) (lf 3154255887)) (node (lf 8781505959783715651726) (lf 8043744285419708792884) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12396644407632368042000) (lf 7010591488410552565774) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 13577312605488510795824) (lf 8191291214212866113584) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10268893333) (lf 1080966172666970119) (lf 10268893333) (lf 10268893333)) (node (lf 1515577) (lf 126458199326806) (lf 1515577) (lf 1515577)) (node (lf 136903762043033) (lf 972858889278554132) (lf 136903762043033) (lf 136903762043033)) (lf 66527500640313)) (node (node (lf 15100813465) (lf 1144034161180262490) (lf 15100813465) (lf 15100813465)) (node (lf 4765294659) (lf 1130517865746268182) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 8191237156723686408214) (lf 53332690018385) (lf 53332690018385)) (lf 3244301))) (node (node (node (lf 335877) (lf 3391835) (lf 335877) (lf 335877)) (node (lf 26941055131661) (lf 117659421818926) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 7674512145478718750734) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958125) (lf 7674728328156437577760) (lf 1958125) (lf 1958125))) (node (node (lf 9731956877) (lf 981879285692973100) (lf 9731956877) (lf 9731956877)) (node (lf 16174686383) (lf 9298276004821570879540) (lf 16174686383) (lf 16174686383)) (node (lf 132506252353681) (lf 8117459183229922230286) (lf 132506252353681) (lf 132506252353681)) (node (lf 974965) (lf 8191345261806441168952) (lf 974965) (lf 974965))) (node (node (lf 14698111123) (lf 1008918475643289676) (lf 14698111123) (lf 14698111123)) (node (lf 12416622761) (lf 131956831289446) (lf 12416622761) (lf 12416622761)) (node (lf 121510733373595) (lf 7231817313704694988822) (lf 121510733373595) (lf 121510733373595)) (lf 1007675)) (node (node (lf 10773096719422698307588) (lf 1135043454465704056) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1630279) (lf 1130522264463933472) (lf 1630279) (lf 1630279)) (node (lf 123709890961617) (lf 7231844337501482516506) (lf 123709890961617) (lf 123709890961617)) (lf 3293473))) (node (node (node (lf 1253521) (lf 3342697) (lf 1253521) (lf 1253521)) (node (lf 1062946280693907620) (lf 9298140893534214635566) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898083468) (lf 8559964868217642598414) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389500973) (lf 6789194542823244169252) (lf 8389500973) (lf 8389500973))) (node (node (lf 10403094675) (lf 11678048302) (lf 10403094675) (lf 10403094675)) (node (lf 1532083) (lf 9298122885732774887482) (lf 1532083) (lf 1532083)) (node (lf 103366625961301253300994070) (lf 7010438369321756573716) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2023603) (lf 7969930293024530235454) (lf 2023603) (lf 2023603))) (node (node (lf 87971266199692) (lf 15436128358) (lf 87971266199692) (lf 87971266199692)) (node (lf 1126004372998078618) (lf 9371954913417183887446) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101305051) (lf 7969714098252183502870) (lf 15101305051) (lf 15101305051)) (lf 14093884496544902529118)) (node (node (lf 88859811084653856798556166) (lf 9371756731943835041836) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416071) (lf 1130525565549002822) (lf 5436416071) (lf 5436416071)) (node (lf 15906414757) (lf 7674701303260138422298) (lf 15906414757) (lf 15906414757)) (lf 3457327))))) (node (node (node (node (node (lf 155655) (lf 3326257) (lf 155655) (lf 155655)) (node (lf 15503532199) (lf 8264979109117012951084) (lf 15503532199) (lf 15503532199)) (node (lf 7047028805) (lf 999917871176597592) (lf 7047028805) (lf 7047028805)) (node (lf 134155989450916) (lf 8191291202118238208026) (lf 134155989450916) (lf 134155989450916))) (node (node (lf 1646761) (lf 3375473) (lf 1646761) (lf 1646761)) (node (lf 26941189349391) (lf 8855473078959908634670) (lf 26941189349391) (lf 26941189349391)) (node (lf 16040730823) (lf 7010456380421731205134) (lf 16040730823) (lf 16040730823)) (node (lf 2072813) (lf 7010591500505180471332) (lf 2072813) (lf 2072813))) (node (node (lf 14161207443) (lf 1035923580867362862) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 9371927876426256826426) (lf 1482805) (lf 1482805)) (node (lf 122610110881991) (lf 5903651739295679725588) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007157) (lf 8191327250706466537534) (lf 2007157) (lf 2007157))) (node (node (lf 2214813719) (lf 16644104312) (lf 2214813719) (lf 2214813719)) (node (lf 68723570860085) (lf 9372081014206750490710) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980386013) (lf 8191093041535610290198) (lf 16980386013) (lf 16980386013)) (lf 17114783967))) (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (node (lf 11879653543) (lf 8043744281021662281772) (lf 11879653543) (lf 11879653543)) (node (lf 6107537483) (lf 6493974566855176880140) (lf 6107537483) (lf 6107537483)) (node (lf 1108016365720617126) (lf 792721499374354464) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 131404458762415) (lf 8265060178308352278580) (lf 131404458762415) (lf 131404458762415)) (node (lf 1071978771065127054) (lf 8117288046444081840142) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 17114718439) (lf 8560289140584953397286) (lf 17114718439) (lf 17114718439))) (node (node (lf 1253401) (lf 1080962875541815348) (lf 1253401) (lf 1253401)) (node (lf 16577405079) (lf 9371927886321861476428) (lf 16577405079) (lf 16577405079)) (node (lf 9076798002144061472918) (lf 6789194534027151147028) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 7986798679)) (node (node (lf 4228046863) (lf 1135024762902249558) (lf 4228046863) (lf 4228046863)) (node (lf 12819325103) (lf 9298240003512342544486) (lf 12819325103) (lf 12819325103)) (node (lf 15101321431) (lf 972859988790181910) (lf 15101321431) (lf 15101321431)) (lf 3227907))) (node (node (node (lf 581639) (lf 3342675) (lf 581639) (lf 581639)) (node (lf 11745468587) (lf 7527082325669036064814) (lf 11745468587) (lf 11745468587)) (node (lf 51132727140421) (lf 999876089398919180) (lf 51132727140421) (lf 51132727140421)) (node (lf 9150666052579047833768) (lf 891800691847692320) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1187857) (lf 112159246352389) (lf 1187857) (lf 1187857)) (node (lf 62125695672361) (lf 8486484157588052852788) (lf 62125695672361) (lf 62125695672361)) (node (lf 16174948557) (lf 936826793187835918) (lf 16174948557) (lf 16174948557)) (node (lf 16175194289) (lf 936849882932019256) (lf 16175194289) (lf 16175194289))) (node (node (lf 14563877013) (lf 1135009369739460666) (lf 14563877013) (lf 14563877013)) (node (lf 11511308765289616048152) (lf 123159932829786) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9150593986187843141784) (lf 7969930269934786052116) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 16712130777)) (node (node (lf 3422871587) (lf 1117019160485757030) (lf 3422871587) (lf 3422871587)) (node (lf 14161584323) (lf 1130517866014703642) (lf 14161584323) (lf 14161584323)) (node (lf 53332555735073) (lf 8560226081394077073430) (lf 53332555735073) (lf 53332555735073)) (lf 3195157))) (node (node (node (lf 598057) (lf 3195229) (lf 598057) (lf 598057)) (node (lf 90673421238059478307651620) (lf 138550143057966) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306960662733) (lf 6051207674188580175886) (lf 130306960662733) (lf 130306960662733)) (node (lf 1958091) (lf 7969885240535582031904) (lf 1958091) (lf 1958091))) (node (node (lf 11879456909) (lf 1080958476085460999) (lf 11879456909) (lf 11879456909)) (node (lf 16174686353) (lf 9298077849736501100602) (lf 16174686353) (lf 16174686353)) (node (lf 14698602707) (lf 8117540248023215046670) (lf 14698602707) (lf 14698602707)) (node (lf 974899) (lf 999903577189630012) (lf 974899) (lf 974899))) (node (node (lf 981886983751221386) (lf 1080976069815566412) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 16711622825) (lf 139654083887216) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956933029675162) (lf 8191048005539336503318) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2072701)) (node (node (lf 99517413499043) (lf 95669054717996) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490512067) (lf 1130525564072607792) (lf 13490512067) (lf 13490512067)) (node (lf 15101272273) (lf 8191075029336124031002) (lf 15101272273) (lf 15101272273)) (lf 3326245)))) (node (node (node (node (lf 548875) (lf 3277113) (lf 548875) (lf 548875)) (node (lf 15503581351) (lf 112161729380396) (lf 15503581351) (lf 15503581351)) (node (lf 13490512069) (lf 5534662810227242549260) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563847118798918) (lf 6125057710773940551712) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 2885787659) (lf 3482023) (lf 2885787659) (lf 2885787659)) (node (lf 34637770711055) (lf 9298276001523035996206) (lf 34637770711055) (lf 34637770711055)) (node (lf 16040730767) (lf 7969687072256372719630) (lf 16040730767) (lf 16040730767)) (node (lf 16980484269) (lf 936838887815741476) (lf 16980484269) (lf 16980484269))) (node (node (lf 10182836929063844724740) (lf 1116988374025961518) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339638464533) (lf 9372026955618059157562) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441649815) (lf 720657308266528788) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980582645) (lf 8560289153779092930622) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214780943) (lf 16912539772) (lf 2214780943) (lf 2214780943)) (node (lf 1423205656064065580) (lf 9150621008329054142554) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 53332690034775) (lf 7010555464011580047382) (lf 53332690034775) (lf 53332690034775)) (lf 2089213))) (node (node (node (lf 106501) (lf 3162439) (lf 106501) (lf 106501)) (node (lf 12416524453) (lf 8265123224305089069100) (lf 12416524453) (lf 12416524453)) (node (lf 1679563) (lf 7969714092754625363980) (lf 1679563) (lf 1679563)) (node (lf 66528037642281) (lf 7969786161343779700768) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11610988683) (lf 3416479) (lf 11610988683) (lf 11610988683)) (node (lf 105015105904783) (lf 119858847760436) (lf 105015105904783) (lf 105015105904783)) (node (lf 62127843418185) (lf 6789194530728616263694) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718383) (lf 972874282441343024) (lf 17114718383) (lf 17114718383))) (node (node (lf 5972893719) (lf 1144013270325116980) (lf 5972893719) (lf 5972893719)) (node (lf 16577454231) (lf 9371981929517390020684) (lf 16577454231) (lf 16577454231)) (node (lf 53332287348761) (lf 8117360107336654782484) (lf 53332287348761) (lf 53332287348761)) (lf 17114783975)) (node (node (lf 10551960982613844508694) (lf 1080983766262743130) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 1564857) (lf 1130491476795719692) (lf 1564857) (lf 1564857)) (node (lf 17114587355) (lf 7674701301061115166742) (lf 17114587355) (lf 17114587355)) (lf 3514795))) (node (node (node (lf 1630343) (lf 3490135) (lf 1630343) (lf 1630343)) (node (lf 11745452195) (lf 8855274920576303972398) (lf 11745452195) (lf 11745452195)) (node (lf 100344827939109294114947140) (lf 8117540246923703418892) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909411) (lf 999887084515196960) (lf 909411) (lf 909411))) (node (node (lf 5435957263) (lf 810742494416699399) (lf 5435957263) (lf 5435957263)) (node (lf 11216124826914660876304) (lf 9298167918430513791028) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16175079633) (lf 1044913185855340558) (lf 16175079633) (lf 16175079633)) (node (lf 16175177905) (lf 8117423177522647384120) (lf 16175177905) (lf 16175177905))) (node (node (lf 1269787) (lf 13691297868) (lf 1269787) (lf 1269787)) (node (lf 12416622761) (lf 138553095848026) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825608357357961242) (lf 8191345242015231868948) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16712016089)) (node (node (lf 11476983971) (lf 1135039055815114757) (lf 11476983971) (lf 11476983971)) (node (lf 11953832472922519257092) (lf 1130525562596212762) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 12986944728738600452128) (lf 8191345243114743496726) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3326229))) (node (node (node (lf 1253511) (lf 3440993) (lf 1253511) (lf 1253511)) (node (lf 97318390292621) (lf 9150548926545760272430) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886822541) (lf 7010438366023221690382) (lf 130305886822541) (lf 130305886822541)) (node (lf 1663147) (lf 8191291205416773091360) (lf 1663147) (lf 1663147))) (node (node (lf 7674638256168252850316) (lf 1135001673158066220) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3557187619) (lf 126456320278586) (lf 3557187619) (lf 3557187619)) (node (lf 14698569875) (lf 8560280120191559106574) (lf 14698569875) (lf 14698569875)) (node (lf 111830139851395718072385586) (lf 999913472794427452) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403094669) (lf 1135019265344110668) (lf 10403094669) (lf 10403094669)) (node (lf 94905178124558541550665770) (lf 8265123247394833252438) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810525) (lf 6493974572352735019030) (lf 1810525) (lf 1810525)) (lf 14020088513050675347516)) (node (node (lf 11611218085) (lf 98967589650476) (lf 11611218085) (lf 11611218085)) (node (lf 14430036163) (lf 138003205521468) (lf 14430036163) (lf 14430036163)) (node (lf 843875) (lf 8191147086930162090010) (lf 843875) (lf 843875)) (lf 3260711)))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 1335429) (lf 1335429)) (node (lf 3825541159) (lf 117659287601196) (lf 3825541159) (lf 3825541159)) (node (lf 14027399365) (lf 5903624713299868942348) (lf 14027399365) (lf 14027399365)) (node (lf 131407277777063) (lf 7010501426313609642016) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11476770955) (lf 3424627) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 102266661453876) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16040845511) (lf 6493974567954688507918) (lf 16040845511) (lf 16040845511)) (node (lf 8523751535) (lf 7969849213937586257956) (lf 8523751535) (lf 8523751535))) (node (node (lf 12147957909) (lf 918833288956182580) (lf 12147957909) (lf 12147957909)) (node (lf 828761849185206420) (lf 119860458373196) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 118211661586583) (lf 7969714097152671875092) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549813) (lf 8117540278809540624454) (lf 16980549813) (lf 16980549813))) (node (node (lf 6375612431) (lf 981902375571374166) (lf 6375612431) (lf 6375612431)) (node (lf 8523341883) (lf 9298239996915272777818) (lf 8523341883) (lf 8523341883)) (node (lf 6510338135) (lf 8560081966206000955414) (lf 6510338135) (lf 6510338135)) (lf 2072825))) (node (node (node (lf 1155205) (lf 3342663) (lf 1155205) (lf 1155205)) (node (lf 15637881001) (lf 8855446056262632734764) (lf 15637881001) (lf 15637881001)) (node (lf 1663171) (lf 7969732107153134878732) (lf 1663171) (lf 1663171)) (node (lf 16712016103) (lf 828750296393383968) (lf 16712016103) (lf 16712016103))) (node (node (lf 13758734477) (lf 3539325) (lf 13758734477) (lf 13758734477)) (node (lf 7010555477762724118670) (lf 136351522422836) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62128917192777) (lf 8117360104038119899150) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129454063665) (lf 7674737344151785357360) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3825475609) (lf 12483354682) (lf 3825475609) (lf 3825475609)) (node (lf 1107986675349635222) (lf 9372081008709192351820) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 136904298930391) (lf 8117396136133673811988) (lf 136904298930391) (lf 136904298930391)) (lf 2023655)) (node (node (lf 6509830161) (lf 1135026961791287386) (lf 6509830161) (lf 6509830161)) (node (lf 1515681) (lf 1130517865612050452) (lf 1515681) (lf 1515681)) (node (lf 53332690051161) (lf 8560145016600784257046) (lf 53332690051161) (lf 53332690051161)) (lf 3260681))) (node (node (node (lf 335879) (lf 3293529) (lf 335879) (lf 335879)) (node (lf 12550758539) (lf 8265060175009817395246) (lf 12550758539) (lf 12550758539)) (node (lf 114912724082885) (lf 5682263785514463297550) (lf 114912724082885) (lf 114912724082885)) (node (lf 811051) (lf 8117423164328507850784) (lf 811051) (lf 811051))) (node (node (lf 3288604689) (lf 11543814188) (lf 3288604689) (lf 3288604689)) (node (lf 132503030849709) (lf 9371981916323250487348) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178579145) (lf 8191210130727875624974) (lf 132505178579145) (lf 132505178579145)) (node (lf 132506789224625) (lf 8117540271112959230008) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 6107127819) (lf 963882479503720524) (lf 6107127819) (lf 6107127819)) (node (lf 1515673) (lf 136354475212896) (lf 1515673) (lf 1515673)) (node (lf 122610379350227) (lf 6789095455934860443670) (lf 122610379350227) (lf 122610379350227)) (lf 1024123)) (node (node (lf 1351717) (lf 1144046255673950320) (lf 1351717) (lf 1351717)) (node (lf 13758931139) (lf 1130507970812559392) (lf 13758931139) (lf 13758931139)) (node (lf 15101321433) (lf 6789122479731647971354) (lf 15101321433) (lf 15101321433)) (lf 3211553))) (node (node (node (lf 1253509) (lf 3424615) (lf 1253509) (lf 1253509)) (node (lf 130304007577741) (lf 8486484154289517969454) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707800064226900869260) (lf 7969669057857863204878) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194637) (lf 8191345248612301635616) (lf 7584194637) (lf 7584194637))) (node (node (lf 3422724115) (lf 837765197262700590) (lf 3422724115) (lf 3422724115)) (node (lf 12550840499) (lf 139650460008506) (lf 12550840499) (lf 12550840499)) (node (lf 52232775721031) (lf 6493929535256949604372) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007219) (lf 999920069864292412) (lf 2007219) (lf 2007219))) (node (node (lf 14832378005) (lf 14630838362) (lf 14832378005) (lf 14832378005)) (node (lf 94905178124557991190806554) (lf 9371927891819419615318) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725987057741) (lf 7231844335302459260950) (lf 68725987057741) (lf 68725987057741)) (lf 16980549853)) (node (node (lf 1368103) (lf 8486313016404165951532) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 1130522266477199422) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443580581) (lf 936833390257602586) (lf 16443580581) (lf 16443580581)) (lf 3457325)))) (node (node (node (node (lf 1597575) (lf 3522875) (lf 1597575) (lf 1597575)) (node (lf 3825606697) (lf 131952938975276) (lf 3825606697) (lf 3825606697)) (node (lf 15638077641) (lf 8117243009348296425484) (lf 15638077641) (lf 15638077641)) (node (lf 1108016365787996358) (lf 7969741125347505913888) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 13624270987) (lf 3424633) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155303) (lf 9297996781644673400884) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071978771065159878) (lf 7231844330904412749838) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 8523735087) (lf 8117504232420335550502) (lf 8523735087) (lf 8523735087))) (node (node (lf 10256777027746147745798) (lf 963869285229969460) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1098979476296204436) (lf 136353133035596) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9076798002144061571270) (lf 6493992585651732906004) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147495) (lf 8191345275000580702288) (lf 8121147495) (lf 8121147495))) (node (node (lf 6375563287) (lf 1080981565829988359) (lf 6375563287) (lf 6375563287)) (node (lf 17114325179) (lf 9298194964217533874272) (lf 17114325179) (lf 17114325179)) (node (lf 8523604059) (lf 8191183113528157863958) (lf 8523604059) (lf 8523604059)) (lf 2040033))) (node (node (node (lf 1105927) (lf 3490125) (lf 1105927) (lf 1105927)) (node (lf 3959791659) (lf 9371981911925203976236) (lf 3959791659) (lf 3959791659)) (node (lf 14698504331) (lf 8117360102938608271372) (lf 14698504331) (lf 14698504331)) (node (lf 16175145161) (lf 8191183119025716002848) (lf 16175145161) (lf 16175145161))) (node (node (lf 9961448974183116652550) (lf 3441023) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781505959783715618958) (lf 8265105214304626065460) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12396716473473078755344) (lf 7674674275065304383502) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 13577312605488242360368) (lf 8117540266714912718896) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10805780631) (lf 1080966174210916410) (lf 10805780631) (lf 10805780631)) (node (lf 66524279119913) (lf 131955757547606) (lf 66524279119913) (lf 66524279119913)) (node (lf 1117015867454570696) (lf 990873288056471572) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 13872496543863466164312)) (node (node (lf 1319057) (lf 1080987064797626464) (lf 1319057) (lf 1319057)) (node (lf 5033746499) (lf 1130524462816133142) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018337) (lf 8117459187627968741398) (lf 53332690018337) (lf 53332690018337)) (lf 3260685))) (node (node (node (lf 598021) (lf 3440987) (lf 598021) (lf 598021)) (node (lf 33538393350181) (lf 119858445107246) (lf 33538393350181) (lf 33538393350181)) (node (lf 121509793849485) (lf 8191020979543525720078) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056429) (lf 7969876233336327274528) (lf 2056429) (lf 2056429))) (node (node (lf 10805715087) (lf 981879285827190828) (lf 10805715087) (lf 10805715087)) (node (lf 11879686313) (lf 9372080995515052818484) (lf 11879686313) (lf 11879686313)) (node (lf 8855446076609772716176) (lf 7969930266636251168782) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 958547) (lf 8560289150480558047288) (lf 958547) (lf 958547))) (node (node (lf 12550627467) (lf 1008918475777507404) (lf 12550627467) (lf 12550627467)) (node (lf 12416622745) (lf 138553901154406) (lf 12416622745) (lf 12416622745)) (node (lf 122610245066955) (lf 7305604289999667413014) (lf 122610245066955) (lf 122610245066955)) (lf 2072827)) (node (node (lf 10773132748219717271556) (lf 1135043454599921784) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 56630687883331) (lf 1130524463487221792) (lf 56630687883331) (lf 56630687883331)) (node (lf 15101305049) (lf 7305631313796454940698) (lf 15101305049) (lf 15101305049)) (lf 3178789))) (node (node (node (lf 1384593) (lf 3391851) (lf 1384593) (lf 1384593)) (node (lf 1062946280693907596) (lf 9371927869829187059758) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027415751) (lf 5903651735997144842254) (lf 14027415751) (lf 14027415751)) (node (lf 7315497005) (lf 792723698397610020) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013707411) (lf 963865986695086126) (lf 12013707411) (lf 12013707411)) (node (lf 1466531) (lf 9371909862027747311674) (lf 1466531) (lf 1466531)) (node (lf 103367511432038939215151126) (lf 7674521155976508391444) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056403) (lf 8117504245614475083838) (lf 2056403) (lf 2056403))) (node (node (lf 120957017735316) (lf 15436144742) (lf 120957017735316) (lf 120957017735316)) (node (lf 1126004372998013082) (lf 9150621006130030886998) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 139103053766861) (lf 8117288050842128351254) (lf 139103053766861) (lf 139103053766861)) (lf 14093884496544902529086)) (node (node (lf 10847144904496058220550) (lf 7527109346167288709164) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5973286983) (lf 1130522267685158992) (lf 5973286983) (lf 5973286983)) (node (lf 16443285669) (lf 7969849208440028119066) (lf 16443285669) (lf 16443285669)) (lf 3211569))))) (node (node (node (node (node (lf 286727) (lf 3178809) (lf 286727) (lf 286727)) (node (lf 11745419427) (lf 9150422824656682041388) (lf 11745419427) (lf 11745419427)) (node (lf 5973352521) (lf 1130525566756962392) (lf 5973352521) (lf 5973352521)) (node (lf 134156257886372) (lf 8191327230915257237530) (lf 134156257886372) (lf 134156257886372))) (node (node (lf 7379454317793767374980) (lf 3408241) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34637904994343) (lf 9298194936729743179822) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027382927) (lf 7231817309306648477710) (lf 14027382927) (lf 14027382927)) (node (lf 1941709) (lf 7674674287159932289060) (lf 1941709) (lf 1941709))) (node (node (lf 12013756563) (lf 1080959577006932014) (lf 12013756563) (lf 12013756563)) (node (lf 33538930286643) (lf 8855446063959214129210) (lf 33538930286643) (lf 33538930286643)) (node (lf 135804653084887) (lf 6051252713483388846100) (lf 135804653084887) (lf 135804653084887)) (node (lf 8389599349) (lf 8560262132181328658494) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214813711) (lf 16912449541) (lf 2214813711) (lf 2214813711)) (node (lf 68723570860077) (lf 8855446081551400173658) (lf 68723570860077) (lf 68723570860077)) (node (lf 16980353229) (lf 8191102048734865047574) (lf 16980353229) (lf 16980353229)) (lf 17114718431))) (node (node (node (lf 1597587) (lf 3195205) (lf 1597587) (lf 1597587)) (node (lf 12416524455) (lf 8486466138791496826924) (lf 12416524455) (lf 12416524455)) (node (lf 6107521091) (lf 720652910220017676) (lf 6107521091) (lf 6107521091)) (node (lf 1908841) (lf 7010555469509138186272) (lf 1908841) (lf 1908841))) (node (node (lf 9887652990688889487364) (lf 3219847) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131403519221903) (lf 9298077846437966217268) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071978770662473870) (lf 8191075022739054264334) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1958119) (lf 828759092486406192) (lf 1958119) (lf 1958119))) (node (node (lf 1677910037) (lf 1080962875676033076) (lf 1677910037) (lf 1677910037)) (node (lf 12819259543) (lf 8855446073854818779212) (lf 12819259543) (lf 12819259543)) (node (lf 9076798001593970114710) (lf 792714902304587796) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16712130791)) (node (node (lf 6375530511) (lf 1008926172224684122) (lf 6375530511) (lf 6375530511)) (node (lf 17114325179) (lf 9298276032309361573990) (lf 17114325179) (lf 17114325179)) (node (lf 17114603743) (lf 990874387568099350) (lf 17114603743) (lf 17114603743)) (lf 3293443))) (node (node (node (lf 1171591) (lf 3359063) (lf 1171591) (lf 1171591)) (node (lf 11611234467) (lf 98967723868206) (lf 11611234467) (lf 11611234467)) (node (lf 44535388872717) (lf 8191210129628363997196) (lf 44535388872717) (lf 44535388872717)) (node (lf 909421) (lf 936836688792485920) (lf 909421) (lf 909421))) (node (node (lf 1140973581) (lf 117656804573189) (lf 1140973581) (lf 1140973581)) (node (lf 62125695672337) (lf 8855419039062914973748) (lf 62125695672337) (lf 62125695672337)) (node (lf 14027432081) (lf 972855590743670798) (lf 14027432081) (lf 14027432081)) (node (lf 132507191877809) (lf 972878680487854136) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14563942553) (lf 1144016568389681157) (lf 14563942553) (lf 14563942553)) (node (lf 1405189058262794264) (lf 126458467762266) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1117015867454455960) (lf 8191291198819703324692) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 16712114409)) (node (node (lf 11208532131) (lf 1135033558256893959) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 972862188551864346) (lf 14161600707) (lf 14161600707)) (node (lf 53332287299617) (lf 8117540252421261557782) (lf 53332287299617) (lf 53332287299617)) (lf 3227925))) (node (node (node (lf 79791760605869320014184452) (lf 3318163) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421184014633310388236) (lf 139649654702126) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 121510062301325) (lf 6493929531958414721038) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958059) (lf 8191246169420499304480) (lf 1958059) (lf 1958059))) (node (node (lf 14026940557) (lf 1080958477629521964) (lf 14026940557) (lf 14026940557)) (node (lf 8855234388183685070992) (lf 117660227125306) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14430134467) (lf 8191327224318187470862) (lf 14430134467) (lf 14430134467)) (node (lf 811091) (lf 999907975236206652) (lf 811091) (lf 811091))) (node (node (lf 10805797013) (lf 1117004866700378188) (lf 10805797013) (lf 10805797013)) (node (lf 16711622809) (lf 138555109113976) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029609626) (lf 8559982887014198624278) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 68727329366109)) (node (node (lf 11611185315) (lf 8486285994806401679404) (lf 11611185315) (lf 11611185315)) (node (lf 14430052551) (lf 1130517868027969592) (lf 14430052551) (lf 14430052551)) (node (lf 123709622460577) (lf 8560009910810986151962) (lf 123709622460577) (lf 123709622460577)) (lf 3162407)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309881) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 8043699245025388494892) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399367) (lf 5903597691702104670220) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563847118798886) (lf 6493992592248802672672) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5033271307) (lf 3539313) (lf 5033271307) (lf 5033271307)) (node (lf 91277957943850287122169894) (lf 9372062977818008420398) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14966939847) (lf 8117261024846317568014) (lf 14966939847) (lf 14966939847)) (node (lf 15906480301) (lf 972867685371576356) (lf 15906480301) (lf 15906480301))) (node (node (lf 1243022086067363844) (lf 1135002772535476270) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 33538661720085) (lf 9298276008120105762874) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415255) (lf 7010483405318030360596) (lf 135804250415255) (lf 135804250415255)) (node (lf 2040053) (lf 8191291225207982391364) (lf 2040053) (lf 2040053))) (node (node (lf 4228128791) (lf 17046683653) (lf 4228128791) (lf 4228128791)) (node (lf 1564735) (lf 9298194960918998990938) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 7674638250666331865110) (lf 69825498701915) (lf 69825498701915)) (lf 2089209))) (node (node (node (lf 172037) (lf 3211591) (lf 172037) (lf 172037)) (node (lf 15637749925) (lf 8855419034664868462636) (lf 15637749925) (lf 15637749925)) (node (lf 13758980291) (lf 8117288045344570212364) (lf 13758980291) (lf 13758980291)) (node (lf 13282196222757367775272) (lf 8117360113933724549152) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 13758472331) (lf 3441021) (lf 13758472331) (lf 13758472331)) (node (lf 105015105872015) (lf 123157382692916) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192781) (lf 792711603769704462) (lf 62128917192781) (lf 62128917192781)) (node (lf 1958063) (lf 999895880608219184) (lf 1958063) (lf 1958063))) (node (node (lf 2214797333) (lf 918836587491065914) (lf 2214797333) (lf 2214797333)) (node (lf 855785096216887446) (lf 9298239989218691383372) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 12691792317210438467608) (lf 8191147083631627206676) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 17114783959)) (node (node (lf 10551960982613441822734) (lf 1080983766396960858) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 1564849) (lf 1130525561656688652) (lf 1564849) (lf 1564849)) (node (lf 17114587351) (lf 7969849206241004863510) (lf 17114587351) (lf 17114587351)) (lf 3383707))) (node (node (node (lf 57349) (lf 3211609) (lf 57349) (lf 57349)) (node (lf 12550791339) (lf 9297996778346138517550) (lf 12550791339) (lf 12550791339)) (node (lf 100344237589254090412032012) (lf 8191327223218675843084) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 909387) (lf 1044923081459990560) (lf 909387) (lf 909387))) (node (node (lf 2214731789) (lf 918828890909671468) (lf 2214731789) (lf 2214731789)) (node (lf 97318524526761) (lf 9371954894725486215220) (lf 97318524526761) (lf 97318524526761)) (node (lf 15101206673) (lf 7674701296663068655630) (lf 15101206673) (lf 15101206673)) (node (lf 132507057660081) (lf 8191210153817619808312) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3959644179) (lf 13690830855) (lf 3959644179) (lf 3959644179)) (node (lf 12416622745) (lf 139652607492186) (lf 12416622745) (lf 12416622745)) (node (lf 104576584825608357357895706) (lf 8560289130689348747284) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 16711884985)) (node (node (lf 12013854883) (lf 1135039056419192944) (lf 12013854883) (lf 12013854883)) (node (lf 1459205866317692932) (lf 1130494776672829472) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 12986944728738332016672) (lf 8560280124589605617686) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3162391))) (node (node (node (lf 1384583) (lf 3490145) (lf 1384583) (lf 1384583)) (node (lf 95119232770189) (lf 9298122879135705120814) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960629901) (lf 7231799294908138962958) (lf 130306960629901) (lf 130306960629901)) (node (lf 1126030764565676202) (lf 8560226086891635212320) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 1204243) (lf 1144008871808172037) (lf 1204243) (lf 1204243)) (node (lf 3959840803) (lf 131953878499386) (lf 3959840803) (lf 3959840803)) (node (lf 981902380672499858) (lf 8560289127390813863950) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023669) (lf 990910671452045372) (lf 2023669) (lf 2023669))) (node (node (lf 14832328853) (lf 14362386518) (lf 14832328853) (lf 14832328853)) (node (lf 94905178124558541550665754) (lf 8855419057754612645974) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555817037) (lf 6789122477532624715798) (lf 53332555817037) (lf 53332555817037)) (lf 14020088513050675216444)) (node (node (lf 12148088997) (lf 7896017206044386557996) (lf 12148088997) (lf 12148088997)) (node (lf 15503777987) (lf 138003608223804) (lf 15503777987) (lf 15503777987)) (node (lf 15906709701) (lf 7674674281662374150170) (lf 15906709701) (lf 15906709701)) (lf 3309863)))) (node (node (node (node (lf 1597573) (lf 3440955) (lf 1597573) (lf 1597573)) (node (lf 7046766631) (lf 119858310889516) (lf 7046766631) (lf 7046766631)) (node (lf 14564270277) (lf 5903633720499123699724) (lf 14564270277) (lf 14564270277)) (node (lf 128108608413863) (lf 8117306070738196004896) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13624254603) (lf 3252619) (lf 13624254603) (lf 13624254603)) (node (lf 97318524510375) (lf 7896044232040197341236) (lf 97318524510375) (lf 97318524510375)) (node (lf 14966907023) (lf 6789122473134578204686) (lf 14966907023) (lf 14966907023)) (node (lf 7584210991) (lf 8191327236412815376420) (lf 7584210991) (lf 7584210991))) (node (node (lf 810731505810817156) (lf 918833289090400308) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1098979476296319140) (lf 123158993305676) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 135804653068487) (lf 8117288049742616723476) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007221) (lf 8191345269503022563398) (lf 2007221) (lf 2007221))) (node (node (lf 6375858209) (lf 1008923973335646294) (lf 6375858209) (lf 6375858209)) (node (lf 8523341871) (lf 9372026973210245202010) (lf 8523341871) (lf 8523341871)) (node (lf 8523620447) (lf 7010591492808599076886) (lf 8523620447) (lf 8523620447)) (lf 2072817))) (node (node (node (lf 1220741) (lf 3195211) (lf 1220741) (lf 1220741)) (node (lf 8560118009301034123428) (lf 9298167914032467279916) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1794251) (lf 8191093036038052151308) (lf 1794251) (lf 1794251)) (node (lf 132506789404873) (lf 7010591498306157215776) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7527046280383705464964) (lf 3359103) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959783715651750) (lf 138550545711156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192721) (lf 8191147080333092323342) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312605488510992464) (lf 8117459201921619902512) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5972959257) (lf 981886982408585274) (lf 5972959257) (lf 5972959257)) (node (lf 1107989974287171734) (lf 119861129461846) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 123709622509721) (lf 855765297222090772) (lf 123709622509721) (lf 123709622509721)) (lf 2023639)) (node (node (lf 1297089471455625232) (lf 1135026961187028999) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1450145) (lf 1130525562193559572) (lf 1450145) (lf 1450145)) (node (lf 53332690051153) (lf 7674728322658879438870) (lf 53332690051153) (lf 53332690051153)) (lf 3293449))) (node (node (node (lf 598023) (lf 3342681) (lf 598023) (lf 598023)) (node (lf 6862972516324592599178) (lf 8486421103894734667822) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082829) (lf 5903624714399380570126) (lf 114912724082829) (lf 114912724082829)) (node (lf 614443) (lf 8191210140623480274976) (lf 614443) (lf 614443))) (node (node (lf 5436088337) (lf 11543830572) (lf 5436088337) (lf 5436088337)) (node (lf 11879702697) (lf 9298239976024551850036) (lf 11879702697) (lf 11879702697)) (node (lf 123709085556881) (lf 8560145012202737745934) (lf 123709085556881) (lf 123709085556881)) (node (lf 16174948529) (lf 8191327247407931654200) (lf 16174948529) (lf 16174948529))) (node (node (lf 6107389979) (lf 981896877879017548) (lf 6107389979) (lf 6107389979)) (node (lf 2039993) (lf 138553498501216) (lf 2039993) (lf 2039993)) (node (lf 122610379350219) (lf 693636810013884438) (lf 122610379350219) (lf 122610379350219)) (lf 1040507)) (node (node (lf 29140078370853) (lf 1144046255204073479) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758963909) (lf 1130512368859136032) (lf 13758963909) (lf 13758963909)) (node (lf 15101321425) (lf 720660606801412122) (lf 15101321425) (lf 15101321425)) (lf 3244321))) (node (node (node (lf 1384581) (lf 3457383) (lf 1384581) (lf 1384581)) (node (lf 130303739076749) (lf 8855419035764380090414) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 8117243010447808053262) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194605) (lf 8560280130087163756576) (lf 7584194605) (lf 7584194605))) (node (node (lf 5570207763) (lf 918829990421299246) (lf 5570207763) (lf 5570207763)) (node (lf 12148170915) (lf 8043744288718243676218) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 6789077440436839301140) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056439) (lf 1044957166320730172) (lf 2056439) (lf 2056439))) (node (node (lf 14832377997) (lf 15033475168) (lf 14832377997) (lf 14832377997)) (node (lf 105015911211163) (lf 8855446079352376918102) (lf 105015911211163) (lf 105015911211163)) (node (lf 1567320846489067596) (lf 7305631311597431685142) (lf 1567320846489067596) (lf 1567320846489067596)) (lf 1139548161054703836)) (node (node (lf 56628003266595) (lf 8855247897879028072492) (lf 56628003266595) (lf 56628003266595)) (node (lf 1646665) (lf 1130524465500487742) (lf 1646665) (lf 1646665)) (node (lf 15637979301) (lf 972862187813437466) (lf 15637979301) (lf 15637979301)) (lf 3522861)))) (node (node (node (node (lf 1204363) (lf 3195197) (lf 1204363) (lf 1204363)) (node (lf 7046832169) (lf 136350985551916) (lf 7046832169) (lf 7046832169)) (node (lf 15638143177) (lf 8191029985643268849676) (lf 15638143177) (lf 15638143177)) (node (lf 1108016365787996326) (lf 8191102054232423186464) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 11476885643) (lf 3449251) (lf 11476885643) (lf 11476885643)) (node (lf 97318524477583) (lf 9371783757939645825076) (lf 97318524477583) (lf 97318524477583)) (node (lf 999913480043151502) (lf 7305631307199385174030) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16175194343) (lf 8560226090190170095654) (lf 16175194343) (lf 16175194343))) (node (node (lf 14429659287) (lf 981883683739484212) (lf 14429659287) (lf 14429659287)) (node (lf 12416606359) (lf 138552156323916) (lf 12416606359) (lf 12416606359)) (node (lf 8191327264458147414166) (lf 7010501419716539875348) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147479) (lf 8191345279398627213400) (lf 8121147479) (lf 8121147479))) (node (node (lf 4228079631) (lf 1080981567373705302) (lf 4228079631) (lf 4228079631)) (node (lf 1564847) (lf 9298240000213807661152) (lf 1564847) (lf 1564847)) (node (lf 8523604055) (lf 8560117995003019984918) (lf 8523604055) (lf 8523604055)) (lf 1974497))) (node (node (node (lf 122887) (lf 3211601) (lf 122887) (lf 122887)) (node (lf 3959808043) (lf 9298276000423524368428) (lf 3959808043) (lf 3959808043)) (node (lf 1679437) (lf 8191147079233580695564) (lf 1679437) (lf 1679437)) (node (lf 16175145129) (lf 8560118000500578123808) (lf 16175145129) (lf 16175145129))) (node (node (lf 11745239183) (lf 3473791) (lf 11745239183) (lf 11745239183)) (node (lf 8781505959233624260750) (lf 9298122882434240004148) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396716473473078722576) (lf 8191183109130111352846) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 13577312604388730732592) (lf 8191327243009885143088) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12416393367) (lf 1135009369000722437) (lf 12416393367) (lf 12416393367)) (node (lf 66524279119897) (lf 136353804124246) (lf 66524279119897) (lf 66524279119897)) (node (lf 1008925627905540248) (lf 999880487445430292) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 13872496543863466164280)) (node (node (lf 1843361) (lf 1080987064931844192) (lf 1843361) (lf 1843361)) (node (lf 5570617411) (lf 1130525562327777302) (lf 5570617411) (lf 5570617411)) (node (lf 53332689952801) (lf 8191246163922941165590) (lf 53332689952801) (lf 53332689952801)) (lf 3293453))) (node (node (node (lf 204817) (lf 3473755) (lf 204817) (lf 204817)) (node (lf 26941055082509) (lf 123156980039726) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301381) (lf 8559955861018387841038) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941707) (lf 8117450185926272122912) (lf 1941707) (lf 1941707))) (node (node (lf 11879456911) (lf 1008900883457245228) (lf 11879456911) (lf 11879456911)) (node (lf 11879686289) (lf 112162668904506) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 8117504219226196017166) (lf 1728595) (lf 1728595)) (node (lf 958515) (lf 891817184522125372) (lf 958515) (lf 958515))) (node (node (lf 14698111115) (lf 1035940073407561804) (lf 14698111115) (lf 14698111115)) (node (lf 16711622837) (lf 139653412798566) (lf 16711622837) (lf 16711622837)) (node (lf 122610245066907) (lf 7674539171474529533974) (lf 122610245066907) (lf 122610245066907)) (lf 2089211)) (node (node (lf 10773132750418941878276) (lf 1144052852877934716) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 12027664485213765386246) (lf 1130525562998865952) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15101305041) (lf 7674566195271317061658) (lf 15101305041) (lf 15101305041)) (lf 3195173))) (node (node (node (lf 1646737) (lf 3457387) (lf 1646737) (lf 1646737)) (node (lf 1062944631225090188) (lf 8855446057362144362542) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966989003) (lf 6493947546356924235790) (lf 14966989003) (lf 14966989003)) (node (lf 1974509) (lf 7010555471708161441828) (lf 1974509) (lf 1974509))) (node (node (lf 14161191059) (lf 963865986829303854) (lf 14161191059) (lf 14161191059)) (node (lf 1466515) (lf 8265123232001670463546) (lf 1466515) (lf 1466515)) (node (lf 103367511432038939215052822) (lf 7969669061156398088212) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056371) (lf 8191291221909447508030) (lf 2056371) (lf 2056371))) (node (node (lf 120957017735308) (lf 16107217008) (lf 120957017735308) (lf 120957017735308)) (node (lf 1126002723126591642) (lf 9298194958719975735382) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14832853197) (lf 8191075027137100775446) (lf 14832853197) (lf 14832853197)) (lf 14093884496544902398014)) (node (node (lf 10847144907794660253702) (lf 102266124582956) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7047028807) (lf 1130524466708447312) (lf 7047028807) (lf 7047028807)) (node (lf 134156258181316) (lf 8117423161029972967450) (lf 134156258181316) (lf 134156258181316)) (lf 3244337))))) (node (node (node (node (node (lf 155659) (lf 3211577) (lf 155659) (lf 155659)) (node (lf 127005338427555) (lf 9297996777246626889772) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047094345) (lf 1130525567025397852) (lf 7047094345) (lf 7047094345)) (node (lf 1892455) (lf 8191345245313766752282) (lf 1892455) (lf 1892455))) (node (node (lf 1006739467) (lf 3441009) (lf 1006739467) (lf 1006739467)) (node (lf 26941189316623) (lf 9298239972726016966702) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040845521) (lf 7305604285601620901902) (lf 16040845521) (lf 16040845521)) (node (lf 1941677) (lf 8117396144929766834212) (lf 1941677) (lf 1941677))) (node (node (lf 14161240211) (lf 1080959575597105159) (lf 14161240211) (lf 14161240211)) (node (lf 33538930286629) (lf 9298167921729048674362) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610110881943) (lf 6493974571253223391252) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121131061) (lf 8191345265104976052286) (lf 8121131061) (lf 8121131061))) (node (node (lf 4228128795) (lf 16912523388) (lf 4228128795) (lf 4228128795)) (node (lf 68723570810925) (lf 9298167939321234718810) (lf 68723570810925) (lf 68723570810925)) (node (lf 1135030266232520908) (lf 6789194535126662774806) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 17114587327))) (node (node (node (lf 1597603) (lf 3293509) (lf 1597603) (lf 1597603)) (node (lf 15637749927) (lf 9298122878036193493036) (lf 15637749927) (lf 15637749927)) (node (lf 6107521035) (lf 7231844329804901122060) (lf 6107521035) (lf 6107521035)) (node (lf 66528037642343) (lf 7305703374689027883040) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9887797105876965343236) (lf 3375485) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015105904807) (lf 9371864822732938641460) (lf 105015105904807) (lf 105015105904807)) (node (lf 1712209) (lf 8560009904213916385294) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 8191183127821809025072) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214797335) (lf 1116991672560844852) (lf 2214797335) (lf 2214797335)) (node (lf 12013854871) (lf 9298167931624653324364) (lf 12013854871) (lf 12013854871)) (node (lf 1777753) (lf 7231916391796985692180) (lf 1777753) (lf 1777753)) (lf 16712130775)) (node (node (lf 6375858199) (lf 1008926172358901850) (lf 6375858199) (lf 6375858199)) (node (lf 17114325167) (lf 9298276037806919712880) (lf 17114325167) (lf 17114325167)) (node (lf 14967070935) (lf 999881586957058070) (lf 14967070935) (lf 14967070935)) (lf 3326211))) (node (node (node (lf 1237127) (lf 3408215) (lf 1237127) (lf 1237127)) (node (lf 12550774955) (lf 8855247898978539700270) (lf 12550774955) (lf 12550774955)) (node (lf 51132727140365) (lf 8191237151226128269324) (lf 51132727140365) (lf 51132727140365)) (node (lf 893003) (lf 972865486348320800) (lf 893003) (lf 893003))) (node (node (lf 2214731791) (lf 783720902088310828) (lf 2214731791) (lf 2214731791)) (node (lf 11215841098488869093392) (lf 9298140896832749518900) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15101206729) (lf 990869989521588238) (lf 15101206729) (lf 15101206729)) (node (lf 132507057856721) (lf 990893079265771576) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14564139161) (lf 1144016568389681159) (lf 14564139161) (lf 14564139161)) (node (lf 11511308765289616048152) (lf 131956025983066) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1794139) (lf 8191327227616722354196) (lf 1794139) (lf 1794139)) (lf 16712114393)) (node (node (lf 11476967587) (lf 1135033558995271782) (lf 11476967587) (lf 11476967587)) (node (lf 945866985711370435) (lf 1130522264061280282) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 12986944728738600517712) (lf 8191327228716233981974) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3277077))) (node (node (node (lf 1106053) (lf 3375457) (lf 1106053) (lf 1106053)) (node (lf 90673421238059478307651596) (lf 8043744282121173909550) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306155323533) (lf 6789077437138304417806) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056395) (lf 7969930276531855818784) (lf 2056395) (lf 2056395))) (node (node (lf 14027071633) (lf 1116987273641295879) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 119859250413626) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 8560262105793049591822) (lf 14430134419) (lf 14430134419)) (node (lf 811059) (lf 972891874627551292) (lf 811059) (lf 811059))) (node (node (lf 10805797005) (lf 1117004866834595916) (lf 10805797005) (lf 10805797005)) (node (lf 1531963) (lf 139654620758136) (lf 1531963) (lf 1531963)) (node (lf 9224362949183415074970) (lf 6051252714582900473878) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 68727329235005)) (node (node (lf 12148056227) (lf 9297942734051098345516) (lf 12148056227) (lf 12148056227)) (node (lf 15503794375) (lf 1130525564609478712) (lf 15503794375) (lf 15503794375)) (node (lf 15101206689) (lf 7010555466210603302938) (lf 15101206689) (lf 15101206689)) (lf 3211559)))) (node (node (node (node (lf 1138821) (lf 3326265) (lf 1138821) (lf 1138821)) (node (lf 2751782949) (lf 8265060173910305767468) (lf 2751782949) (lf 2751782949)) (node (lf 14564270279) (lf 6493893502061884063756) (lf 14564270279) (lf 14564270279)) (node (lf 108202919607636519910162470) (lf 6789140497428692369440) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 9597722763) (lf 3359091) (lf 9597722763) (lf 9597722763)) (node (lf 91277957880799342247591950) (lf 9372080992216517935150) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 13624729743) (lf 8191048001141289992206) (lf 13624729743) (lf 13624729743)) (node (lf 1957999) (lf 990882084149493796) (lf 1957999) (lf 1957999))) (node (node (lf 10268876947) (lf 1135002772669693998) (lf 10268876947) (lf 10268876947)) (node (lf 99517816152213) (lf 9372080998813587701818) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976631495) (lf 7231844334202947633172) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712114357) (lf 8117540277710028996676) (lf 16712114357) (lf 16712114357))) (node (node (lf 6375612439) (lf 17046741118) (lf 6375612439) (lf 6375612439)) (node (lf 4228341807) (lf 9371981937213971415130) (lf 4228341807) (lf 4228341807)) (node (lf 6510338139) (lf 8117360108436166410262) (lf 6510338139) (lf 6510338139)) (lf 2089201))) (node (node (node (lf 303109) (lf 3227975) (lf 303109) (lf 303109)) (node (lf 12416589993) (lf 9298140892434703007788) (lf 12416589993) (lf 12416589993)) (node (lf 14698520779) (lf 8191075021639542636556) (lf 14698520779) (lf 14698520779)) (node (lf 13282196226605859799080) (lf 8191147090228696973344) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 11611021453) (lf 3473789) (lf 11611021453) (lf 11611021453)) (node (lf 131403384938639) (lf 126455917625396) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750395921) (lf 7010555459613533536270) (lf 53331750395921) (lf 53331750395921)) (node (lf 1974385) (lf 8117423173124600873008) (lf 1974385) (lf 1974385))) (node (node (lf 3825410069) (lf 918836587625283642) (lf 3825410069) (lf 3825410069)) (node (lf 1107989974287270054) (lf 9372026965513663807564) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 12691900403601495359512) (lf 7010591491709087449108) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 2089207)) (node (node (lf 1318945) (lf 1117012563415990362) (lf 1318945) (lf 1318945)) (node (lf 1564833) (lf 1130525561790906382) (lf 1564833) (lf 1564833)) (node (lf 1144037465621479638) (lf 8117423158830949711894) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3211529))) (node (node (node (lf 139271) (lf 3227993) (lf 139271) (lf 139271)) (node (lf 11745452171) (lf 112161863598126) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947084) (lf 8191345237617185357836) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 909355) (lf 7674701306558673305632) (lf 909355) (lf 909355))) (node (node (lf 3288473613) (lf 918828887084204039) (lf 3288473613) (lf 3288473613)) (node (lf 11879702701) (lf 9150620987438333214772) (lf 11879702701) (lf 11879702701)) (node (lf 16174948497) (lf 7969849201842958352398) (lf 16174948497) (lf 16174948497)) (node (lf 16175145169) (lf 7969930289725995352120) (lf 16175145169) (lf 16175145169))) (node (node (lf 6107127827) (lf 13691314252) (lf 6107127827) (lf 6107127827)) (node (lf 16711622837) (lf 126458870415456) (lf 16711622837) (lf 16711622837)) (node (lf 104576584816600607743361050) (lf 5903651740395191353366) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 136904835801273)) (node (node (lf 12013887651) (lf 1135039055815114759) (lf 12013887651) (lf 12013887651)) (node (lf 1459208065542299652) (lf 1130504672277626912) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 123710025212113) (lf 8560289131788860375062) (lf 123710025212113) (lf 123710025212113)) (lf 3490079))) (node (node (node (lf 1646727) (lf 3514795) (lf 1646727) (lf 1646727)) (node (lf 97318390243469) (lf 9371909855430677545006) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132676) (lf 7305586271203111387150) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 8117540257918819696672) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 1144008872278605868) (lf 1543675923) (lf 1543675923)) (node (lf 3959840787) (lf 136351925076026) (lf 3959840787) (lf 3959840787)) (node (lf 1761367) (lf 5682272796012252938260) (lf 1761367) (lf 1761367)) (node (lf 2056437) (lf 999917870841004092) (lf 2056437) (lf 2056437))) (node (node (lf 14832328845) (lf 14362402902) (lf 14832328845) (lf 14832328845)) (node (lf 94905178124558541550600218) (lf 9150566962934502342742) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057755) (lf 720658407778156566) (lf 68725987057755) (lf 68725987057755)) (lf 14020088513050138345532)) (node (node (lf 12148121765) (lf 8043591158634331406380) (lf 12148121765) (lf 12148121765)) (node (lf 127008023044291) (lf 1130517868430622782) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906709669) (lf 7969822186842263846938) (lf 15906709669) (lf 15906709669)) (lf 3326247)))) (node (node (node (node (lf 1138823) (lf 3473723) (lf 1138823) (lf 1138823)) (node (lf 3288670245) (lf 123156845821996) (lf 3288670245) (lf 3288670245)) (node (lf 15638012101) (lf 7231799293808627335180) (lf 15638012101) (lf 15638012101)) (node (lf 131407143297191) (lf 8191093047033168429088) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10403045515) (lf 3375481) (lf 10403045515) (lf 10403045515)) (node (lf 105015240155307) (lf 8043618184630142189620) (lf 105015240155307) (lf 105015240155307)) (node (lf 16040648847) (lf 720654009731645454) (lf 16040648847) (lf 16040648847)) (node (lf 8523735143) (lf 8191147093527231856678) (lf 8523735143) (lf 8523735143))) (node (node (lf 1237015) (lf 12080685108) (lf 1237015) (lf 1237015)) (node (lf 1098979476296319124) (lf 126457528238156) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122609976533143) (lf 8191075026037589147668) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023543) (lf 8117540284307098763344) (lf 2023543) (lf 2023543))) (node (node (lf 1812127759) (lf 1035945571099918422) (lf 1812127759) (lf 1812127759)) (node (lf 1564859) (lf 9298276025712291807322) (lf 1564859) (lf 1564859)) (node (lf 69825364451415) (lf 7674674279463350894614) (lf 69825364451415) (lf 69825364451415)) (lf 2072801))) (node (node (node (lf 1351813) (lf 3375437) (lf 1351813) (lf 1351813)) (node (lf 1400875) (lf 9371954890327439704108) (lf 1400875) (lf 1400875)) (node (lf 1663115) (lf 7010555458514021908492) (lf 1663115) (lf 1663115)) (node (lf 136904835915977) (lf 7674674284960909033504) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 8781442908838841073806) (lf 139650057355316) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12396716473473078755400) (lf 8560081961807954444302) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 13577312605488510992432) (lf 7969930285327948841008) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5973155865) (lf 1080966174076698682) (lf 5973155865) (lf 5973155865)) (node (lf 1107989973884518550) (lf 123159664394326) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 136903762043081) (lf 936830091722719252) (lf 136903762043081) (lf 136903762043081)) (lf 2039929)) (node (node (lf 1319065) (lf 1135026961925505114) (lf 1319065) (lf 1319065)) (node (lf 104465954111648) (lf 1130491477466808342) (lf 104465954111648) (lf 104465954111648)) (node (lf 53332690051105) (lf 8117450180428713984022) (lf 53332690051105) (lf 53332690051105)) (lf 3195149))) (node (node (node (lf 139269) (lf 3359067) (lf 139269) (lf 139269)) (node (lf 1417261) (lf 9298077843139431333934) (lf 1417261) (lf 1417261)) (node (lf 121509793849541) (lf 7010429358823966933006) (lf 121509793849541) (lf 121509793849541)) (node (lf 109412288176133264657432618) (lf 8560145022098342395936) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5436219409) (lf 963864887183458348) (lf 5436219409) (lf 5436219409)) (node (lf 11879702673) (lf 9372026952319524274228) (lf 11879702673) (lf 11879702673)) (node (lf 132506252353737) (lf 8191237152325639897102) (lf 132506252353737) (lf 132506252353737)) (node (lf 8892402629997261095088) (lf 8560262128882793775160) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12550627475) (lf 981896878013235276) (lf 12550627475) (lf 12550627475)) (node (lf 16711622825) (lf 139653010145376) (lf 16711622825) (lf 16711622825)) (node (lf 122610379350171) (lf 7010456384819777716246) (lf 122610379350171) (lf 122610379350171)) (lf 1007707)) (node (node (lf 88253503491431971867082756) (lf 1144046255808168048) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 918844288368394372) (lf 1130517866417356832) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15101321377) (lf 7010483408616565243930) (lf 15101321377) (lf 15101321377)) (lf 3277089))) (node (node (node (lf 1646725) (lf 3211625) (lf 1646725) (lf 1646725)) (node (lf 792728653582860428) (lf 9150566940944269787182) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854107422429315212) (lf 8191029986742780477454) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389501005) (lf 8560289137286418513952) (lf 8389501005) (lf 8389501005))) (node (node (lf 10134659219) (lf 11678031918) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 8265105217603160948794) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 675621311992741908) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023635) (lf 8191246185913173721150) (lf 2023635) (lf 2023635))) (node (node (lf 14832279693) (lf 15033491552) (lf 14832279693) (lf 14832279693)) (node (lf 1126004372998078634) (lf 9298167937122211463254) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123709890977997) (lf 7674566193072293806102) (lf 123709890977997) (lf 123709890977997)) (lf 2089087)) (node (node (lf 10846892702916925472774) (lf 9297969755648862617644) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 4899528773) (lf 1130525565012131902) (lf 4899528773) (lf 4899528773)) (node (lf 16443613349) (lf 999883785980313626) (lf 16443613349) (lf 16443613349)) (lf 3359023)))) (node (node (node (node (lf 1335435) (lf 3309885) (lf 1335435) (lf 1335435)) (node (lf 7046897705) (lf 138550008840236) (lf 7046897705) (lf 7046897705)) (node (lf 8560262142083443769540) (lf 7969687071156861091852) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1071984270166769830) (lf 8560036935707285307424) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 13624369291) (lf 3473785) (lf 13624369291) (lf 13624369291)) (node (lf 131403519221927) (lf 112162266251316) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071971074081079438) (lf 7674566188674247294990) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1974511) (lf 8117540261217354580006) (lf 1974511) (lf 1974511))) (node (node (lf 14429642899) (lf 1008905281503756340) (lf 14429642899) (lf 14429642899)) (node (lf 12819308695) (lf 139651667968076) (lf 12819308695) (lf 12819308695)) (node (lf 9076798002144061571222) (lf 7674584206371291693076) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800679) (lf 8560280160873489334360) (lf 8523800679) (lf 8523800679))) (node (node (lf 6375563279) (lf 1117010364392734806) (lf 6375563279) (lf 6375563279)) (node (lf 2089151) (lf 9372026976508780085344) (lf 2089151) (lf 2089151)) (node (lf 123710025195735) (lf 855766396733718550) (lf 123710025195735) (lf 123710025195735)) (lf 1144052860462170336))) (node (node (node (lf 188423) (lf 3244369) (lf 188423) (lf 188423)) (node (lf 3959775267) (lf 9372080991117006307372) (lf 3959775267) (lf 3959775267)) (node (lf 51132727140427) (lf 855760899175579660) (lf 51132727140427) (lf 51132727140427)) (node (lf 16712016073) (lf 855771894291857440) (lf 16712016073) (lf 16712016073))) (node (node (lf 11745222795) (lf 3506559) (lf 11745222795) (lf 11745222795)) (node (lf 1450033) (lf 9371909858729212428340) (lf 1450033) (lf 1450033)) (node (lf 14027432137) (lf 8560117990604973473806) (lf 14027432137) (lf 14027432137)) (node (lf 132507192074449) (lf 8191345257408394657840) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14563877015) (lf 1135009369605242938) (lf 14563877015) (lf 14563877015)) (node (lf 1405154423310975000) (lf 138552827412566) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1117015867454570648) (lf 7969849205141493235732) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 13872496543863466033208)) (node (node (lf 1335331) (lf 1135030260326170720) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 1130491477735243802) (lf 13356277955) (lf 13356277955)) (node (lf 53332555800657) (lf 8117504223624242528278) (lf 53332555800657) (lf 53332555800657)) (lf 3162383))) (node (node (node (lf 335889) (lf 3490139) (lf 335889) (lf 335889)) (node (lf 33538393350157) (lf 131953073193006) (lf 33538393350157) (lf 33538393350157)) (node (lf 130306155323589) (lf 5682272792713718054926) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941675) (lf 8191237162221244547104) (lf 1941675) (lf 1941675))) (node (node (lf 14026940559) (lf 1035922479140667399) (lf 14026940559) (lf 14026940559)) (node (lf 16174686381) (lf 8043699252721969889338) (lf 16174686381) (lf 16174686381)) (node (lf 6107619411) (lf 8191291195521168441358) (lf 6107619411) (lf 6107619411)) (node (lf 974947) (lf 936853181466918972) (lf 974947) (lf 974947))) (node (node (lf 14698373275) (lf 1035940073541779532) (lf 14698373275) (lf 14698373275)) (node (lf 136901614280873) (lf 136355548954736) (lf 136901614280873) (lf 136901614280873)) (node (lf 122610245001371) (lf 7969687076654419230742) (lf 122610245001371) (lf 122610245001371)) (lf 2056411)) (node (node (lf 99517145063587) (lf 6862972516317008347180) (lf 99517145063587) (lf 99517145063587)) (node (lf 12027736542807803314182) (lf 1130531060557086752) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 123709890896033) (lf 7969714100451206758426) (lf 123709890896033) (lf 123709890896033)) (lf 3227941))) (node (node (node (lf 1384601) (lf 3539307) (lf 1384601) (lf 1384601)) (node (lf 1062946280693858444) (lf 9298167915131978907694) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027415695) (lf 6789095451536813932558) (lf 14027415695) (lf 14027415695)) (node (lf 16175177933) (lf 7969786163542802956324) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403111059) (lf 981880385338818606) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 9150566947541339553850) (lf 12550824099) (lf 12550824099)) (node (lf 122610110882003) (lf 8191029990041315360788) (lf 122610110882003) (lf 122610110882003)) (node (lf 1728691) (lf 8560226103384309628990) (lf 1728691) (lf 1728691))) (node (node (lf 120956615032972) (lf 16107233392) (lf 120956615032972) (lf 120956615032972)) (node (lf 9224227823600260169882) (lf 9298239994716249522262) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353243) (lf 8560009908611962896406) (lf 16980353243) (lf 16980353243)) (lf 14093884496544365527102)) (node (node (lf 11342766243) (lf 7896044227642150830124) (lf 11342766243) (lf 11342766243)) (node (lf 5436416069) (lf 1130525566220091472) (lf 5436416069) (lf 5436416069)) (node (lf 134156258181284) (lf 8191210137324945391642) (lf 134156258181284) (lf 134156258181284)) (lf 3260721))))))
set_option maxRecDepth 524288 in
private def p27526 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfcc1e28700a0b3094c128870120af13942738028a0ab06040bd80910169414e34b860ca0a31d5c3ac8b00a09f012c28e504d8e3e1c845be504b881e10541e350498d3e10ac2505041808e012419b4dd9993635cc0cb8dd89fff37846bd81971945206e40d882320811eb63a987ac91533ffc454477b8ea61dea823c12f1f2d1dae3a9876a8fe7222c3f9476d8ea61db27a0c23d1e813e7626f85970a951dee3b58f9d0ef541162cb8778902300d40198011001e06040bc855702c51eb63d68810a0870b7c13f504191823f4281fc035006e0c4e1ae8312a07b137438047f7916e1fda3d7c7af00c940ee1aa8397065d40e617c832e8c731c3431c85fca06f1a5c30547b1912a1ec40324b29827a02123e6c8a30f99224645588910dd5213642687c3914a1f0a3dbc571165114563db8515059540d61c18a02941327e41c18a088803100429847afa0521eba819c7d5036940be2b7902ea06315c42b7895aa05f15c458a502d96962d542b68b1c89b313640424893913a224c375484f912a213a3dfc8a30f7d40ae38f86970942127c2c483d90f023ef43055029914a1eda073c0e701091ece03287b310a11f7e44a87dea04f037c0425025828e0212811c2e305c20212810c23b070a0dba80fc2d3203b1a8415c4f5f86de3d7c2a8501b866e0cbc07f813d024140663af86a9086a1e2437b8560a02f159c33684eb09d2092480ac2450051404e18082ff1f7d3d7e40d882310c1215e2e58f5f10ad212644e8848a02303a4042500f9046206a806c2cf056922d616782b890eb222c43a477b916a20443aa877b0dc60daa805c7210b3a1de2804cf63114d401e35b82bf056940162119000a007137c2c58548a0031d640aa858f0a993ffe45588689ffb1c7c34b87789ff710d43364f5b90da3d6a7fcc6ad0cd90dde3b0824d05f20dda7fbc4c3093d3fd6215846e9f871d84794837d1e560bfc1808fc29fe71ecc0324f298ec219ac12882531e513fc63ea8809912a2022429c853101b21944064fef89be13ea7efc6931fbd3fb6349877890fb21f432b4feb8d0210d47eb4fe98d420ad27e0c7610dfe0bfc1808fc10ad11ea63d488a89f631d5c21186771f611eb63d688a70ed53f9e3b0824d07320dea7f2cfbf0cd93f7e3ab886d1fbe3d6a7f0c68d1fc13f8e1238fe1816609ea7efc8570ef21eb436c88a70ed13eee45b88569eb71d5c2a6854b0c9a3eea0b0c76102c210ec7ad8fde8eff1d543bf4fdf8ec2094c0b0837c9fbb0fc47924fd9872e3f627edc69f1ef53f663b082f906f121b63a988b511721eb43d488a710b23f623d5c7ab10d93e560328f95068d3f662a6854b0c8e1b6c3b44fcd867214fe15f83b68a7719e47e687788a4714ec040853e8a3b148c37b851c9faf1a7c3364fd5886e10cc0144fd38eaa1da47d48fd18eaa1c7c34b877a8c2317ac3084fcf8d4a0fc439886229f9b3ea43b74fcb844e08842ff4fc99e621de242fc7ab10bd3f1e3b087749f8b22ac42c4fc388763f0621c80289f7f10c4216802886ef0e641bb4f5d9eba21627dec87311753eee37087789073222c41c4fb98d6e3ede45488ab11093ed679688829f6719d47d386b70fee22dc4414fb191721ea442c88b50f5a229c2b887690db615227d7c6931f5b1d543bd4fab8d0a19b27d4cf9d11693e9617c8fa490e722744394fa784720b04146487b90f6195a7d2c6650cc20e5c1bb4fa3816609f27d0c6591f411de63aa87789f431c442ff4f9f90ae3e7645b88a68ff3222c3fc42938eaa08f41c882930f021fe444588bc9f3703dc08a4f998e520d543a84f97868a01947cac80b0f6722043d9431b85fa1c04081833086270c4c379831a9f27138c2b140fb81fa03ec3804f9185e60dda7c7c73502413e3617883309e4b1ccc7924e619cc2398c1fc8e669f173e2c710821f1c613e2e10d821d1c7939861fd84051cc13e2601a814101093e1e0e281f11f0b1c5418b4f838092090c122820c9f03088c1108278854f0a9c1ba8f7f83960952246c48d1efa0fcc24083bf08dd3df6205840d08dd3dee3b082470cd93de63528f77885619b2705c211042e382a7bac049044a02127b9c21b067d3dc60b58d0a9edf157c3364f6d885e19b228ac8a50ff5143e28a850f0e013dae025841101091f7645287dc9057228c41544d189a202121b2c753102220643d687ab114e217c2a5854d0db6191c3b8436386c60d940424f69883602127b3c0790a793d9635684a49ec722dc4084f619e9e171a7afc8b710cd3d763d488b89eb71bfc2b44f279e4e15a27acc68b04f53d5e39a87009eab1d7c21785669ea70d7418b4f5182aa0dca7a7cf2d10cd3d361e980289e971d7c27185a7086a15827a4c75f09c6169c21a85689e871c2433c83870ed53cfe3aa8f4890271d547a187ad114e3cfc40987a911723d263be877f0db219143b54f3f86da1b7479f4f4791723d1645588129e871d5440888b506da1b8c3be4f4185d20daa79fc36f0c921daa79ec2f91e771d841bb4f39882e190a79bc75510ae21643d687a9114e22e43b486450ef13cd60aa823d0a961ba41b94f338eaa1df445c87a910b2108c33d8f330dca1522799c7550d3608e43bd8f318cae22e443dc8ab10f53cbe3ab815506dd3cb645b88b49e57159c37f837c9e53159c793c4e909d600a2792c6a70416188a791c72f0f11) (q (ReplayFast.packedGroup 6 0x152c42d8861109220848078fef21a6045c885c6dd05ce1cfc19c8330a2130e3c6fd51078e36224a882c2fb0419434e1c7823d112943161c7823d10c2403c44a49f585e20d3c18a41ab8ec6151c2e885870f0e1e14864872f0eba15ac3c685ad218a27d40d59104a19f060c7f741aba19e217442f87f911621da43b686490cde1914323867915da0e0c88381ab21a6286a883c349156106ae198832f022e07cc0d58a5e93eb43144fa9105a1de152a869c0b321a5440e121827a948f1c5438041ab82aa0e3c14681ab057e06bc1db49f5a19e217c45887690cf219bc324876d10c2403c17382fb05fa0bc45768383112a248c49289f5071e3efc5239101848619b287fc15506e14326864878b16c1432617c83a50ad61e341bc8f3b0296091c87f90c90a9543fe867885f11621da433c8a1a835706ac2a647d183de0c620d5c7d1035543f67ea866ca1f71c5483650f98ed23ea43be50a18d4a428287bc7150bf9439e384867921cd43d633c8768a1e714a439f50f18e4a188a541c69b150543661cc90d8a1df0554576506b8cee41aa876cf371eb543ae179837ca1d307bc2ff50e7870e1dc2872c7610e4e1c3c1ae82f320b20c5c0b6837ca1c721b43be50e18caa153286fc25306f54376312861ca1b705541b98655200143661268f90a1af208439f50d581661a34869c243059e09ea868c183030e36b2867c70516bd43363728854a1971c1482950c98b5a43127a9c70f1ea5431e335827aa18b137c59d47d18fa22182325c64b0ef1430e3548788a18301e426d50bf85e60c5a85ec4350ac142ee1cd8378a173371c0c58ce48bcf179c2f18e70a16f07bc343860482c305847e08378a16b01e42a250b3885e426a858c23b05d20dc2857c68b0ee942b61238f3aa15710bc2be8566a15322a42e450a790be22fc3be50a58e321c1484c50a38d1216143ba501b885e406a850c3f109351d2635286f10dda0fc430d87490a35427e1e183d6a13b0e64834509b8d1a02cc23a50999e6e1524323864d0ed23ea43bc5097830e172284ac7690c8a1de2849cf2d0a9219343bc509187b2186a847cfa90ed54236353861a839307240f8508b82be3f0a844c2e90706421e3b5900906d91b9e3738894a10b22c43b4508381fe3e3a840cfc50a9141fe04d849ea0fb211444b43d58d0a0f542fe507b912222e2831c68320c541e604b80c0a0ef1ea444c5075828e1512839c24706f941c64008064a0df41ac2a6506d83de0c52835cf9f0ee141a61268f3aa0cf087c109888ea0cb1c3c18b50638e2217f2830c4c10856126a82fc2d705aa0212438c56d084621c2810c56d204141761748372a0a715cc821c6770ed1405e21a9016a0771c1481bc6770ae240ac7cf8768a057137c2b890218846152280dc5770ac1405e2bc8560a0070b7416d80849f67108c2a64fa780ca20041654fa38cee15cc7e94f9d8b3e138c2b04f878a521cea7b8c23d06e53d7e2fe86010dde1c54114866d04d207c27a8c2310c851276331849c9e830efc1f94f358eaa40aa795c75f202d3c9e3ac8f5e8a771d4c29d48b7871e3cd204dc045013522ae820901a914b0b047d948a38ebe3c9a44ec0371f0d0a4e34d8292891b012c246489b8ec23caa44ac7591ea1223e2f5905291171d647a048898bd640da440c681208521fe17c903a90fb1d547ce48798eb24082438c757200521be34a8fa690cb1a347d1486382ce3dc2307c5eb0c1d0dbe3ac836e8c1717ac30541d9805e07620edc02f03b5075e01781d6879700c41e543cd80620f32052c02b0149029e01580a6815300ac054411b807e046a085c02d021502ee01e80ba83f301040fc41fb808207ea0fbc04103ed0436016810c879f00c41e741dd805e07720fec04103f90426016810887bf010c1ef43dd80860f721f0c04307c11df63aa877c8c1b17ac30646eb916e1baa422c8b710e1210645b88448fd722043f547e191021f823ddc8810f751ffe44087fe905f220442047a3912a1e8a3f4c8950fd11f1644a87c49047225441747f590461fd23e8c8230fa1212e437884a907721bc41d47cf90de1f3a42ac88b10f9210e44588889043227444d44e190421382414c821105120d641088789067208442a4825904220ca40fc865103d200643288008fdb21943f64429914a10a240ec8a510c51f9645288248f6b229440e47a191461e823d3c8a30fc91bae44786ea8caf21fc32b44e190861382214c835085101963da8064801b1e9c00647a58f4a00323d1c7a3001921662cd839302aa0db4374875506de1954371864f0f0222e445588590aa10dae3ac836a86e71d641b9436d8eb20db21b8c75906e11da63a987688ee31d4c3b8476f8ea61dba3c0c7550f0115363ab854c8aa31d5c2a845498eae15222a5c7570a95153e3ab854ea093130c8244fe38d1a3f8a80fc243203d40662d590189f1f011c7c74f9b806a3e6a7c9c75f1f253e463b08f90854f0274153420d809208321f9c04b07e51e263ae87889e471d7479145658ebe15922b1c75f0ac50dfe3b0837e8ad31d7c2b445618ebe15822b3c75f0acd048602381208183011406040b5806602d208ac035022907c601b81f087af00e41eb43798ec20de21bdc76106f50df63b0837c9e871d4c7a147758eb61dd2828c75320a118e633e86388f431e84006409b8182026404d866ca0b7) (ReplayFast.packedGroup 6 0x474e20980e508c2136a40dc3911036222a8aec0e522b941c683882c6a3a3088c10651cf8e221dd28e6c15d02b200a2874c6930e323eb257ec71521d12bde2cb858d15ed214e57a859115f91ece3d9852c8a5f0d14429852ea39719648e4c65f0571471e09f850b238b103c2a04519886a1282289c5130a321c028e1c1391f3547060e281f089ef137c27b51bf85f21ccc19842ff85fe094479d51bd8c0a08b42fe51bb8cca197c31e86d6a3731a141e986049d231a3413e423f8e4a08fc3804c4398863a4412e8eaca36f1b541db4fc382be15f47e151b581b641e28d9c6cd0d8a19b27e0c6ff1f81228e335825104a6228a8d8c4df0aa1435e86b88baa35f10bc2b050998e520cc2835c72109be4262815d02b0ae241aa8d6d08f0ef142662b79098a357068c64b4f29827604821bfc6ff0aa61574794837e9f3f3e7c2a751a98e3a15bc29490778ed241dc39d51a78c161cec1ec85270a3546768ce86b4a34b211445351a3915e210c35a4fc18ad210ec7e051a187e21cc428d50458e424112819c7b1206527263b089c89f27167c7c9519f841a0cba80dc59f20351fee06782c7014a40a43fd519d9042221a8cdd09f07ae0efc28d51998c661d428cbc75d0e5e46561788700a3271a4c33984ad0d69464611d836aa31f189415f86b6a31b1ccc380518b8df20c5213cc1ef0d0e09e2892d125117522363fa888ca3130bdc0888316a30f1a1423784770bfa0394320863f0109461613f827b03c6092401451838dee1d428c0c729069e3e328bfc70907061daa8becfb50ef145ee173814b06e545e627190aaa1d31a1c8745177942e28542b78a1ea2eb136c06f84a4a2e73de41f9517182060404380510188561ab4880516f8d4e0ad28a0c13f228145b6077810a88f31964331847288e311e432e8470a2d711b422d866ca2d30bfc128837ca2cf042c19f9165901a1f223e5c3f7077204243e583caa2c71a1c2ff516189460f5a363c65f0cd611d235fc41b09b61b1c35f866c86230c4408a4f778e2a1812251c6851eed127624e84a29b7b010c01f8dbca2931a8c3c442c980ca200416447dba2921f6a8afc0e909b5457623284daa2b70cd426d50b38afa42ca8acc6590cc611d28abca1d0a52284a880c68d22011f2e41487ca9f7319c47dc515585e244ba8a9c7330d4e082c30e51518d16453e3898774866b1154233866c865b0cd437c832ca29b10ac23a514b8bc6136a8a4c7a703f1451e06c912aa28b0414380514381de04228a0c50b024144fe2f1854486470c8c18e8700a27b1f7c3dc80a4a2770efc1eb513983f644de3d387daa26b18cc5c851339f5a44c67a3836a9f733ee43b4512f8e520cba896c56f0b1a438a895c08f016944a621585812135449e5a7856f16894496410873ca247212c45050a58b2e4292890c4df169513de38e85290b1613da88fceef1dce16f472346e38dc60daa5f4cbed0b722fa288ec0c9018e38a288bc0d50196324a25dc21103f912de25b80610975439626f8b4c9e83415c28f4b958e3e3f447de8888972708f41484b9188163d02562c1c103ad1dce3bf8f4f0b95046608c85571fb113f63b082f91ead046627e81190ba216bc3b98ac493571a9410486228ee726b44d58772958b174408c84fd172a1e7c5628377114e29d479689ca970b1a6c3c04b6d832e326227ec78b0b4a16ac27e4a2d85f20cc227ec119170a2e4c2b5839b05f21cbc8568a2d0cf216b45b687850f1a2e4438285290e3a1da445688b1109220843d5873f0e76172419c8625035e0cbc198811706ee13f481e83b707b20944111861b04191dce3b082f90e6a0e5c3b99116958b15ac4d589ad172616bc87282f9072e2b1485690e71459446e382876ca1770be485d43c5878a13b2428cff310a1446638c877c90a321442975117a0b23cea88ac7210ef9444e1058336a22319dc3b7510f81fe0482885c6e10c9a15223d2c34f0f49432645f88b120db1dfc3be86450db21da2797c23d1e5d272617c870083571c6487c4119823227240d5500590c2217c80788bf20d927262c189c90ad643242c28aed163240145a850c99392218442f900f117e2d8c8648aeca1df0ba411d90fe9393160c4e4503d85f20e5c79d49c98a8e16bc4e4856b0eb61dcc17c83970e6a0de40a5903d0a9527262a385af0eb6217c45f87730f2627224e9c6a50e620fc430d49c985f20e5c39a90411e7641a482c89c913a6241438c8ba6835704642b581ab22162d845b190ef1eb5443645c8f451129442e5b082f9072e15ac1bc814b1eb62d8a5d3c3950ef906ae2a3811910c2217c80788bf035617445d385aea19305548364ba7974e05545b1906d87261dfc3be864f0dc60dca832c2f10e1e41b25d3cb0b1ffa2d641f88f251496272e1ca89ca97470d24543c2f11f09273e1c1888a93971a6c3bf47a585e241920d5c54705f20e5c2e8879f0b5e1ca41aa83310a2e14440d583550e5221fc1cb82f90ec23e9479d9069076e09441118701041a08fe3a2861a835705a41bc41198f0e17440d590c90e5e15ac3c5878d139e272c5848b9d174e05548868a870b5a2dfc26f85290e3a152c42d88611f762124410900f10ce13dc7f785c907b2045c08c818d1e4a2e8c2f583db221605543ab836d112a224c120823b047e1c1c1c5881f0f4944360aa872f0b5a2dfc26f85290e3a))) (q (q (ReplayFast.packedGroup 6 0x1f427b6c67f1ed932ce7168cb30316363a977c0e301694bb60b5827ca5d738bc6e8819b1ad535ce0f1827c9937326c0d28d72a5d335e40d28ca0a5cf325c6b781a51c95499e6518d7b034a39ca664d267031e062c66452e5997a38ec6b681a5192932f665e8d9b0326319a971c58101660602970ccf11a2e069462a52df985e30340d28c14a5bb064c63252db8c4e1ada7e0c4c109413d36126837a9147228c7e0837c88d71c547a6445988b211ac33652d98cb2198c23752d78d2a1ada96ac18101c641527a6c6850bfa3d342ff52d383ce00a2968d2b7257a0f5a967c3c107ad4b360a18114a597012c1f78028a593089410652c787de146a422c84511054b1635682b4a0ff1994335907ea58704fc090516f841645ba889c73322254b0632185fea37b0f5c7d0d1bd0c8617f2309d1c10c263e8295ed2b70106105c95e52bf9f96083295ec1f10bfd41f638d86910c4e183483e873ca57711c423a80391f7d13b601084eca57317fc79c86049e9b079c7a652b78c0a46f40f850818e321c8459e5045a08a137c2cb90811171462e376918aa56b04f409052b384161ccc8a9832f0c4a0ce439e518f8d4e0ad48c7861ca56315e4957d073239a158c2b284eb255b10ec01452ab84120742839c4e90872158226ac2f320e5134626a84d0a1c7166c0aa857121c5449689290e8a00f1a9c8a9820b0c4a401a954c2430d0219b2793c59b02aa1dfc3be864f0c9a1b847935129898244a2953cf431f52272a7edc681086a3f6a80dc4e3203541be211857120dd423e34a869b16c51fd63fa88b289b3423c7d644d789ae1362940d17f2012273a8c8c2e907024642902c12d240914be09b852ea2b703948ad51878e1a461a79ac5eb1e693cc63aa8f30813f199c04f5161881645828b3c12f22cd41663b09058a0b7012c82d48b78eb222da91ec13725012bde38c923c90a72bdc42948a58d2a229244ec2211139039e02380e6a4bb0d2492e42bb845e0aea1efc40307bd184e11386128233162408c45e78baa179a952c685254949a620d9268a2570364895520d82724832562c20f15890c460a08310a2ab0d3c8aa49ab8e6626aa88ec0cb2239445e06b9116a0cf1c7c833488f8e3e223a444c71f111121fe394887ea3bb03648ee51498e56452285bc715216d3cc62f58f311fa1027e8a2809f02c532f60c5818f1979499617b9264a0273efc809815706f94a962c291cea02b02cc2178f2b08ee19b40ac815d07a64052951c2d322054a8680788b30ed946e638a81ef10ca46e4124824500520bdc0888318a53f15fc92b529d885e15f42b2529ba43a186a94cc79916a54a5e3ca8b549ebb3d743c05293a5262d5433787110eea1e545a886730b0a2c52949c67116a24a4c94ac78f16ad4a4e33c8a170ce22d449298ae90f322d4c38c928f155a0ba41c18393252319143249132a51f0bc41a490faa51b1ccc311528b883a1512812c22f2049187e353861ea51308a40f85287a45e0f5a942c4190a814a0e3569078a5031ce41a250f7a1ee07c210ac2150382076293fc70d0bfd49f60248209005114ce299851ca4f71ab424f5279826e1ec293bc6810dad49d606e9078a4e7199433584a4a4e31c9c292523581ca48d27b4c2311ed149be04f809d0cd949b623d866ca4d703a411886d305c949a63698f50a4cf369c0c98c68a4cb0bd401452638d3e10ac33f866c81cf04ec07352618b0a453a92fc0dd013549761788314857708ac13b42b385761994159525b8d2a0a4292cc63322a5495e34191ce8e273e44389865f0ee949063949240a4ab23043bf525385f20e5c856524b8276492c09084eb0ac149460f281d0a49f1a1423a524d85f20e5c920524b827649268f7910f0acd407616c901ca48f1bdc198524586923e32921c6f3066149061aa8330a47f19c48bf523d8e0a46b28a1c125228548ee7c791ef0e0148e628b8120a46f0f5c90e83c1093545861df9160a46b118405a523388c20f5a918c09507e545160839144810f021c06280a6a45f1a142ff522d84da19b2915c1c103ed48a62078084a44f1d1c3a1917084ff1f24406834684ef09dc32f827ea44b008c106918d85fa4632309c613041a1a84321522388de40b2910c3b907b9487e20883f28e9f051c3a7841d0a81291e1788a46a43b0efc20583d6a437105429e52198112029a396c72d0b5a430a90bc3f907b9485632e84a4a42745c40905211864a0cac380520f8fa606d2906c0f70241002e00580a6a417004400c8084a413003c00b8084a40f04bc1848f7322cb459408640958d4a1872049c093012a19b2902c02d036a1f4c3ea87c30f62000c08451c1844247021efc3b90c120f7a901c13f221d038601980e1010944ae233912aa40311fc245866ca29710648a551ff893a10ac24d915923bb1ab48ee502f8e0a1daa816d02f205a2d0c2b98b12a05f40bc816448f891e125c33651fd85320a9433651fb81ca115404a80b4a3f3009c1f6820ca3ef01fc04086150c8547d6109833ea3e704fc2838120a3e30194406833e909b04c4084884d0a5947be288810302413d9e03e8f66a3db10d42b351eb841a007c06051e9841e07040ed51e78e9a148a7b4c0e91ed1479622280d10151478e184812f021547863ee8807067d477e06c91dd811e03028edc1430a8947662ee915ca3af162c8eac4df0a95) (ReplayFast.packedGroup 6 0x3cb42ca8feca34b1c6c338862720ed3d763389321234a1da243ec5971eba21f2a23c349288b06f41db5443a79a12b47b0500b8d26402aa20c49b081e0fcaa1fc7270ea144b616f8fe0a19315b47d890c90efa217c37093f8a10b21a44338fc51e5a4fe4370877c9eb749bc8a2486d90da3d6c896877f10be1b643229084a87b03fca1dc09702c550e62c894378e423fb2a1ac24b09c150ce1f2849ca86310ac261846ea06f166481b4ff9849a3fe29bdc85f26f550be4218816a85b108c42a4859872621620edc20f03b54c3e342930e9edb1d7c7b6523d843e48f2835c58d20d54d8e33e9362a7230e749c846118e3e18429adc67f26b54aae17d92aaa8573dac0428045093950a6211856d089d4d463959350947f0e0451f5427830a2e4aa12c68325a54d9e97d875f0afa4d9aa11c6310c0150862cf84e3086a3d2c8d085d9214142d603e90b4a83f21a42e3541d8d221ad2a0dc0b304ed50661d0872ca82f0f243129062a7eb1cc49fa541585a649daa09cb430a522cd2a08c69f093d503e25686730d71503634986b4a81719cc5085409885611da9b1c69d26c528362b78573141943f634f90fc8ad310d42b44ffb8b1a15bc87c44e18ebe3fea006c4e10019501e211856d200150163318476a8071d6434d823d10a950063ac823b0cea21529ffc23b13cd3c9e29485c690b321647a38f26a7fb16745b853fb8cd60ada9fcc58d2041076e0e087db03b54fde372854ea7eb0fc429253f380e6044c96a53f1892219b29f7c26904e219b29f6cf8903014ea607c92cc87d318d4398869d07d2186a8c7c73b0d6a149c8c74fbfa0ae3efc9d48028a7d702b42188474a7cb1a147df93e500514fa60af9318a7271a449c953e78c4e22229f2c3d308dd3dde33e87151eed4a4694884d8a7c708f49cf4f798d0a3de29eec01927b94e7e1b590090ee14d9e9cf90149407280c7a18a98a59715f49b34623a596188a9f0c57f211522d635588b4a7bf19c43b453dd80d604529edc22f1f114f6603c82e4a7af0b7c7f153d587d60f1a9e9c039006611da9e8c5450a4109e61678278a77b4ef4874457b885e15ec34486f10ac1081e1258206a79f0e1c26c4279848609e21bcc30106f14f3638c8feca7970e3c445533f8e664cfa9e4c12106594dd61ca8fac8d131a249ba53c787264642899c3910d3608f489953c589c613f29e1c373029647b29e0c39321d1224e1788349065d194e0aa875921a6194c40a88930aa14efe983931ca77b22e47a29190a7771a843af867f26c14ee616c82b2a76f3d2c0b48f48a76b15f47a553b38cca09ea9d8c57d235d4ebe33e85fca75b081419753ab8dfe4c3421c856894d3167453453a9a5964e9e1e983c6a55b41cc9568560a74b057421d8568a747087c8b353a18d0209ea9cfc6651fc14e762b58f4a8c231a5c308539b859e0eda9ccc15f1fb14e5e1a88330a67301fc1a89338a72b470c0bc53938c4e4c747e686b6a5430e0c950539184860b3c8b74f2f82aa0d94797538f82f606040488162a58307c495e92c0a71b0e3c940538b84460b929c4c39f0e593cbe1c78f2ea61b0bec986538781be41e28a8c57f22a13dde9698f76a70b19ac2b3538382be3d2218cc037006a0c629c0c5ab21854dfe0a58f489e631a5c798537d9c4a362c0c58caea6f722c4821529b8d3a4a6a9bcc63113a54a6e318929b0bf94dde0aa859b200a152a5b5c59d16d54dd62bd8774a6e71a7c26186d6a6e32084959536f8d363eb298bd3170acd4db6110820ca6d71c444e452a1a542222a954c6a125514da620a8544a6cf02cc0be53658b564be29b1c6310dad4bde97b9048a6c310bc855931789d213ac98b866ca6bf19fc261914ca6bb33446d7818b1ca54d6e2619359885611ca9abc1f3264132ae0c58caaa6ab4bf423b535385e2044c1a68316a6a31a8c30d52d3807200dc3024f77a5a63dda9a7c0db01354d3631289d2a69710bc23a5349828204529a3c83908954d16399832ea68718c48a951078bd6441a82cc73520b14d06293834ea63315e498c533f8d4a186a99ed2650e014cee21a8564a31f129c2f4470f8d663c2a103c207231d0d3e394870f069e1d4299cc121066145868b0849aa3071bc48c15337880e1ec299ac6ad09414cce20384b8a6631c9430d532f8de61be43a8532d8d0a49fa995c62522a54ca6024804b0c454b6e34892daa64f06240c285490caa0a42992c1c506654c8e0e2820ca6431a44313871b0c194c7e34386009f2715e40af8f92a63b189c38d873ca6371a1430047238bd61c8a98cc4350b42159298bc24f049600a298ac43b0872499401481e3062927d638789f4a62702cc3638fe0a623138c380530f804e0f4c95b530d85fa00a2310c7330c410dbe2a7865506dd3fee3568ffaa617082c19752618d12498286ec6ad0935224e32888928e471c8c449428d8ff2210c14686b703e64372984d1c709394c1e0f98339065d1876351872b0c394c160f9833920f94c0e07c81148ca71d6442d88611126403c3298372a5c710541eb41b98372044c97153018b4a430a97fce77194e06946bf52fd8cba19ac13e4fc188563f02276c4ed02c54bee01b803304ed4be635583a71e454bde05880ad01814bce22086b89eef3ddc97985fe87870f0c97952f5a16e2bf4979c41707ad4bc60128162a28b45140b147d18e2a)) (q (ReplayFast.packedGroup 6 0x1cd438a82f126210c6601980390aed0a4e16792fa809b0134042858925f2263c0268085052616544ba42938b124be40268085052610d44c7859d1f3a25b2163c6711fa50a4e026808512e216242cd92f9131d0156388942480a70e4c17483832521014638a82f1063101362c492f9009a2642027c049008e1bfc37b8336809b012c7928045008e16247b284350856197402687350a4a427c2c494bf0096011424e80470b3616544d384cb0a663e82026c59d0b36264a000c2930d0a0002002c0dd27150006149867d007a31dc6de848f009e30746de80011b9e00144b0804d00a50006028804f183a0004149803d18ee01046c282270bda17bc6dc8d83088a233c12e8d9101ba0b92029c04f183a36f44b08445227636e2028c6870525013e01e8c770002477a026c40d081637042228db8800301046c2803d18ee0a746c882810002014c6d38497009a1fec60e404d858e35f40208d85007a31dc14e8d91092e0a04149804d009e014402a8617228e09d40b88d8319fe0c3489c46178082361410592f90526010c34688f10c22237a163c0411b0a00f463b829d1b220b1c24bc293007a31dc12b825f183a1a148a342c7807a31dc0208d85055a36c414e8d91050236f4000804f00a2014c16388010fb21fec0da8c1d030e358c242816f1b82170c6e5448f890a3702149c03d18ee125c05e803d18ee36f45de848f007a31dc24b80dd0082361430b80df1b8201ec6de86650396083430a8dcf0dae00144838397073e24e44ea83f105261c844cd4617892e01ec0208d851b7a238c0e586170c320832471c03d18ee36f45de848e8c2f00f463b849701ba36446d880df1b82036460e807b008236146de86650cd6072c791820d0c2a373c36b8005120e27541c8924512723dec47191c104ba360a24bc03d18ee36f45de8617092e026a002c0050d66364230bc03d18ee01046c28dbd177a0aa424740058d5e00f463b80411b0a36f45de80dd04460a741728005091e3e0c0208d85007a31dc06e829d177a36f400286170135001635780411b0a00f463b829d0446037417280050762366a002c273183a00f463b82570002013c029913d1b7a00145de825729ba123c13494daa9bb095c13894db9b4e360c18381d6a8d719e4a3551d184364742a6cc82d0fca0f32a6bc3f91fe50436086920f8f86483a150c0dd0541535610d9166a4f30fec93c4771870a1dc2a69c13b221d449e5088a0d141d3ede8938b5a961f10642a14a9d82522a741a287eb8fd6202a052c089019e02923f0c8990e750a86150907886870d0c3f081d6953b084c0fb4a3f8d6e3edc8064a0994122c3c51f8ada941328241c38385153953463db8ba0a99f089c10654cd8436034c16554cb8ae62c7aa64c56d17310cfe8b2833ea98f0ba48c8823b030e0dc2591c30b22cd1ede591856f0f6d2c8e5c48573164547460699464a04f47441974e8f86120c2c74744d78832135c2a24fbd8832409a308cffd1f7a1842a62c6870c6649faa61c58f0a993d5e9868f56a14b137c85254c18cee1c1431391a3208552fe37686f12789485632c9214a34b1c148d251af89c646baa47c435291d52ee354842b0949507e2b794bb283d52f67fe8aeaa9773f143d490210db6524aa5cc06f00d614f27fbc69f009601142158ff6a96f01ac0378544a96b1a8c3959328a967103c20c849aa96339dc3048e64a78b011c02585248e931d249e245778aee130423854af8e6a52b617d8700a95716e472754a9a3fa026aa53c393174e3d1c7b8526d890649b2914c04b24514f4e335865f27a552962158461077e127aa51c5ab29431aa4a4fc39f1e45527609e910ea9370e1411d839129331a6c3bd5497898e17a2a4ac22f05c94f3e33c93cea92715c482141e38e2a078c92e50df818241e486f5491830a334aa47c6a90949523611482e4a66b10ac99a539f9fa23ef4447533d85d21c249cf52a38dba1daa21dc7150ebe10ec99e47818e3e1e023d6c209251911463d68370889b1144323844c9fe33fc40da513185be4a8c1ce8171076d1dee3bd948d0dba44c2a46cfad0db21dea806c6710ed50c5e38a872d06920bc43979245241a0c5a6c4c243201933066608e3f0316367a656cd89031632b2a45c3d308ed52267dd8f2d0a9a152c32686e10f01521e34991aca90b4d442f8c5f1078d4036355900ca14f429c2a653118ebe4c429a6c1f3269a2292a41cf250416125415954818b7a3be2a3fc42310f551f61ec84f6a8f70e7c92254799942068c6bc5139842e0b1c3fe87df0f6200140eb4ac5838244e4562547782aa43fc374854aa6ab1a349aa547589be05542a8547389020f1aa38caf3070a28827c3c71d1f0d4a8e34092a2a8df071c12a51a78e36469a7cec5791f3951b63968b10a8d70e4c1c284d8a8d3166c5a150939f76424aa33c3eb09354e162b5815f270a43aaa32c133036a3fc419f54638d261a6c52f54619e0e0644674545f8726193aa2ec5951395516e7d4877ea8b30e443bf46e3a7ea0fc485089ab023e3f52327c77f0efa193c37154578ae22c6a3f0c7e110155156349877ea8a74364577545182963f62983cfbb1ec622da306c8ad104222bc43a871b0e061bcc376860d260e1cf27b6c6a11ed94dd634d9374a89f010c0208610a89b0fac29250178b42405aa25c1f3065d51263388769114e) (ReplayFast.packedGroup 6 0xec415948c78b7e39aa459c4c120c212748ee915890e30c94380481989324fc2408c71523851d26007831b1fc91cfe1c986e10dd244343be463984be02921b1c00f06c5085e10b828524550f361dc83f707990d5e1ab912e8b4b1ca43a8454f80fa01ec3214497865a441419844798e321c7c5c543198e0a2d2218ac7050e122aca146c0cd24310a26016802b182501de25688710b163eec4338f2680eb19d411c82c104c501ce38a831480e304ac0948ed280ab05a407f94d3236a025c1bb8f4b02c5014612780bf0141013640c900f10be22cc2a786470edd00e60078047165100de66e828b1d35003e028800e8067329c1438e1e802b1c241c193e2802719ac23940118e124f7a007c479009a003c01c878d1215003e01b8013001e0afc02a804d0065003e00780150e0e004c15f804d00e6004401c839b25f61cb4463812111f63d0c38e88ad10421cbc17c87910662240419c90f2807300dc00982bf05824bec46940358ce24e32007c03700260afc02a804d001e00ce18c890c801f00d40198011001e1cbc1cf872d270216940b183b302f100de01c84970f1a2d7c00a8073006a00dc03b872f073e4c0439689bb0a8626642948d3f1d260c347704039892e01544e6804d120a004c354801500e2003c1c6828901820e3c49b872f1e461e449298119270226ec4708039070e331a009c39f002500e62b7897080271cb401c86a9002a1cbc79193010b4a1e341d983b100264bec03980770a860134485890111f6231c29483871d55004e00880730242005438484971022013401a8033002601d417c903d066e08dc0f9820d030215ac08c93df0d2a22bc3fc828f0c1a19c4146460d8322068c6b545a58e5e00440398121002a0cc437982f911be24c49c686388073015402680730022003c03b890d00720ce41cf872d134204843c689d90e5e0cc43c8938105f226fc2a189b302c624fc2948155221100e602a8497139a005402a800f009a01c4060890d0d2a1aa4a5085890b4a16ac2d689bf1366268426f878d13b21c1c294871d0e7e227c44c889711421fe44218fc510821eac81084f709f625a41ec842b093e129c35c85cd0c92062c0c6925a802b00e400a839f125500e600a892b0f22247c02a89290f1a24b44938497124619c4039801100ee1cb448d8543024214a42c9860d0e564e0448e903b2352244c31280388c1b003c026807101820054495878d124e125c491807500ee248432186271e0a339c0d18dc88a671cbc1d29038892f1e3c23cc98f002b015400a431985824bec4744015802a261a033c2e922650056026801511ed00e601b80392635005646b8067007200cc00a86710d260c6416085330c1a125c2b593df115e210c35c84a708f21d240268071001e272ca2e80c10b12166c7e089a491af0c6400a86710d260b0403385330c1a125c2b593df115e210c35c84a7006600e4217868508e51d263388033007222f445c88430f521ae49ef84a70ad611c218cc01500ce1834299831911721ea49ef856b092f4f4c81e4319802a019c30687490eee23d446c88dd11ae50dc18c849691bb019c306874911ea236480d945d11b923d62cd89ca919b0e0c29245338e0614ca3a4c033006e091c74840678c720e5403380150e9223d44668975130243a445c87a9292635144b848cd8e9200544b290e9119a22e247ac70513011d2603380150e92256446688b928aa3ebc7e8872112ba25442cd942112a923367a287a911991d2681f860d0e9222e43d489170e12524c9cc89708e930054a2a8faf1fa21c844b6860d0b12166c4bc874912e118363068639809a23da306c0150ce2014449883912502245a292c3911f51019e00a869300ce19c401b8039117a22e442187a9129612b482986b50e061492033c04d28ba23da00ac97d1d0219dc0268037007241bc00a88f50c7219f43008e0f122e260447b88d30c0a18944bc83871e861c6434d84d9071a183200ace81087a019c008800f002a3dda89cc7190e7d41be019803711013f9e390859123593a06740897c9f5308f4a4c4fa1870a1dea740c03300724d6c4a5492d8e0a1c2449348f58e12245a466c051009a23d448989cf1e8624b492988cc9c671c649ba49cf8722273a707c0370072508a6decfed1b0b3ea49ef4d838b3652f26a2c035006606f42bc818096db3d8c796859528bd275668b8d450b8a351a488c8bd10865032299c03700721a1430242938d261ada026c055122240fc03a807300e201dc0268533122e261c14988d31e86229c7968ffd24b225e2488c53300e601c403a8077009a24444538f2d1ffa24444538f2d1b064d0c4bc491193aa2db433c89810e0a0ddc02889109b0701d4039807100ee01342998981279a25f25b6c29311a5275602a898692233d0c3b583851221266e2118571208925867f382f91fba082c39988aa92731b847f649078b1a4f32477c25f1d01238e294871d0e7d215e42b887091bf19bc96948cf8ce21dba3ecd0010caa51da30cc67720dd185e0cf81971af9180e652819b18c117b6707830d1c6515de6eb8b6d1ae114ce299878d131d14ce4c783770a660044007936502c514ce4c087910f161e3c4ba898712fa1c1429988ad10424be42bb86250c4e454c4bc45779f0e16b44b64533806a00cc9ef856b02fd14963128602892f23bc2c888dc891f)))) (q (q (ReplayFast.packedGroup 6 0x4e6481e92531f4a19ac95b92bd243a427c27e85af22ea48da870c6750eae08e434a82c10d7222147e293f710f543263c58b628a07140c29150c1884615b4a614e818b423a0285fc0970579426e04090c0952f19cc256941c93df27bc1c28a969b0b3614a1c49c3a652270a845c5910b1a2dc2541c6970d262a0a842c24524a103f62b380fd02292c8e0788b22a0ff03bc8f1452d82560fec27a852ca0df19cc42192f310a90df638c858d0ef10c061be916906023dd239fc3830e7d41b62bf90aea0c7138c2d3800ea0bf1cb4090416182be058282dc049038a36d282cc70d0e01415e2c687810efa1dfc42f910aa0ab1a1c93f503f85e201ca812c14324352e160b78f4a96ff0e445c247818b1a22fc3be858d117e1dfc390858d117e4464a2a903f204a2d7c3c08b5920aa3f743c98b7ea0ab4094a31503f917e22c42c6856f20d940963cc87950b1a22fc88c90250f022e9481f877f0d36408a812c58d117e4464458856f20490db6374836ca04b1df439087810efa1dfc36c86450d361da4812503f8b1a22fc88a5025974a408e5c08fdd15151e0634b8780a043101409b91f0a03741248ef935e9f3f108ca4985711f3d40560f392bea0270ccc039901184424c8a801c09301691b8e20d84da8a371ccc35293291f9e0fc44e98209001e1bec4dd84372142129406f809901361a1435f400f93a63f3c113820907e21ccc35293290dc6146c9fa811f027e261c00784a48fa31aa479144d589aa091c17987d10d0e07bc9764ff985824b5a7f2c75728593f5605992fd21353f1e23080ad1ed13f0e21683c69f831d0c07d444d805600c422648358602261a401c0e305c91ebe9fd927a81f703ec966462f8c5e20d4401444d895a1132052c0cf04221ebc0524fbf84223ef61849166801f003c7de44d7801e135a21dc00f08753ea600792289eaf003c7ab4161801e0582371c00f0dc53dde007942a9eeb003c87e4f6b801e3efa311c00f0c453da600793e49147003c4514f5d801e4f827a0c00f26193cae00792ac9e0b003c9d54eb5801e4c5a74dc00f20b13a4e00793ba9d23003c9b04e81801e4ac270fc00f262911ae007846a9c1f003c96a44d1801e13426dac00f255d039e00780e69b13003c8094d45801e46e269fc00f24f9331e00792649837003c8124c17801e4052609c00f21152ca60078fc2958b003c8e64a9d801e3da21bfc00f06fd27660079184939b003c8c349bf801e3d024ddc00f20ad26ce007905e934b003c82a49a1801e400a4ccc00f1e55263e0079022930f003c7ea4981801e3dd24bec00f1ed500a60078028810b003c042487d8d3621f24bcc445183525d612f8fa68d57516c80646a38d561a8c1064971801e1064808476780861d9a00ac2e9002925b6021927892d3084c54e496587064cf24b0c58d210921f6390887c92bb163486448f58cd223d203bc56d00ed25663b08ff88ee319e43b84955841e2b124a8c7051eb9252e092916c927f03c48f143f787ee4882028c43700a1001614e800487470e8c4b04937841e48aa498c72f28f524b627293d4925716aca474929874236223bac3a10ee9249e38a935292471c5485f49218e2a497248fc7152311247638a9196800300fc0004913830e4c9a329c38f0ca5242e342936691eb197c83f48df8726438a45ac7092541226e33e929a8ef71c648924775848622d22f9c5f30c2a416a3b3c0d529ad1cfe3d48f4505d245fc324836a8bff0cdc1978103256911d6022804b093a1cfc2d78435093e1a7c4bf89770096011424e873f0b5e10d43ba8991093e199434784750bfe16247fe88b90f521d9c4c5871112151dd6022804b1322127439f85af086a127c332868f08ea17fc2c48ffd117a22e43d487671086006c03783d7129e12b433986b50c4a418c4c54767a0a6253c38f90b311aa51ac499815f113517fe0258045093a1cfc2d78435093e1a944bd44758e7e012c022849d0b5e10d424f86a512f625dc0258045093a16244c8890108ea1b647f688bf0f5617fc4a784ad0ae623d22ffc7030eea262a23ac6d90096011424e858913223fb445e88430fe61c0c39f85af086a127c34f868f0cca49ec48084750146242c8598767121e23ac33a82390582099435b81d30c4a17fa3b3d0b30db216247f688bd0ce21c2446f88f9123223541ca90eb0472244c49987670ef5237e36e86d90b12052c2ae88df294e23e2485c04b008a127439f86890b5d1cfe39f89059e9625ca39fc97712161cfc2b6894e8e7f242c4bb8991008a012c24e8589120a1cfc211891712652416024887f008a012c480891d120a3f1a48ec0450096247424f866b2079247634f879e9237061463a491782aa4014800473f925e05549bb900521c21cfa485c90b00960114215849f0d4a1a3c480927b1fee264424e858912fe245c45e8ffd0efe0e54481491792f611d447c83950166244e47c88430ff201a4025806d05ca235433a82c110de3ad430486b6921725dc7a5890b121b25cc2b7898a921701140258901239d1c2e385890580d6012c023806f0dda1bc49e849018cb2197424f48fb8322068c6bb48f78dda1bc429048f5808a011c6df8cdd0316172a474cc2d1cd2111472e48e18706204a46fcf5502be24ca46ecc17088e36d246cc04b008e138c93848d78322063463b48d380920114023839d065a) (q (ReplayFast.packedGroup 6 0x1f043e6811a865316ec2de8bfb0a16063c5dc40598b2e2b3202ac05517ba2f5c2da8bdb00b2015c3af875d0cd2199c330865b0eb616542c78b7306522e64250850b176e069c0cd8bd3177e0a840b78bd104f60e14518430f881e142c09f854281b716f42db8bfc811300b40158bb502ee2eb202ac0550ebe1d742d88b6b00aa0c3c2d885130716036c602843d0b7e301c0b4817302ea2f2c5da8bad17d203c40688089014e1ee43e291e307662f9a289c5130ebe199c32d875b2446301a289c75f0cce196c3ad858702ea11ca1c5c14524350da63af85b10eba2daa06dc75f0eb616c48168587180e16e46004055875e199c33084a101b6126c1f286fb0dea4f1418786fd0a2601542dc83290716147c0a2939701090ca63af875d0ec20ca202ac5130cce198425080db09360f94187875d0dfa1bd432d875b0b6201541d98be7076a0da43cf86d706620cbc09d8c4286d30ed45f1821b01ae1d743b08947128a1cdc3cc8b0b09661acc604874b180a04dc7cb405587662fdc37e86f517da0da45e580550661144e333866109360f64850859517ee0e4c3b08aeb0dfa1bd430883b328950e2e2858bf300aa2f1c1b48bea8653163c581430f861e0ebc5f7430f97fe199c33084a1034e06845dc80551785029633386610941016e3ae875f0b5d00be017805b10220cac438920c80b700bc1d781390b62129c3ad865b0cce1d7c5ee85b517b605b42c38177177e10f45d584730112034420a9025014e1514277850b0f721d2c5ea882317be0fe41f0860906522f3202ccbdd0b722f62017c3af00b205dc1d6802f075e01640b6831f0652016c7388c2f1c3a38bc6f18e3b080a010409b80a504be392a02dc32901ee0c7c09c8f8f241a13bc25383af00b205b440891cf0b722f647158c2b1c36377c71c8513019e08447318e61223e470c31c825f06061ee43de88091046200440f834107c20b2c8d2838a80b3473c73785b91ce5015e3308667093500be1d78057005600c42d88059061e17ec0178c2b02ee39ba017c0f7005e40942868501259a1c545d8817717b6016c70a4bb18e2a00ac0178bab00b630822fdce5d02ee309a187c05901ee015c01885b50bf60c3c72f91f31cb517ee5ee91f317b10c3e2da805901ee04e42d8830f24e2473a187c0f7005e409428685010a0e4b3470b82898e2a016e187870080b3015c01685b11a2600c40168d0f082a04fc0178d05176214f42fd850d10e1015e01685b90b7e44041d792651a2a345c016831f1a1249e40408079051200c40168d0f08d200bc682805700b601642fa83d71a32008439c90fd016a341c12b86b30c5e0b2a93cc031005a343c0178d05176247bc7c783250bf61c02932c02b027249945d58c2f24e32044192923aa4cb04e419281771ce62f6c408923aa2030ebc07b8031005e00b45d88d0f1a0a0cac2fd9170a1fb09bc9774edb9c76084c70e4e8386120c347414e9b866a02d26d6c21f266d173e2e7846321350f0692b85850781256617c8e9a8c273a9c76886b31db50f0692983c089fb3944667818b1b590f061cb86830e220bfc9688025256e4af484f83c088af1cc429043c185fe0f0438887950d061e4c9b584fd0e664b0495f807f06a24f221e0c3c107320bfc12692570e221e5434187930ec2256495b92bd08ae184a4acc76122010f061cc82ff1e9a093492b87950ec205bc1e082cf21f90f0638886830f264adc95e92d10782184e33686a70c264b0416a92c4906b0e6484e895905fe20d264bcc971baa065c6b7525d9aae375c0c58c82a4b7496c0ce81870332318292dc577030a060c6354c77838a1812438c50110e1185e30186170306062463b4603a4b6185c301525b98f6353c0d28de2a4a3104c26d52378c7e190404240e381c652521b5c385047619e4951836a922f163c2b68423122d48ae33988431072112ca0b86b4a32b1c543999194a4531c247d1522189be16642a5521984861a1c3364fa184763e82289d17102420c9428951cf8b6a16fc73851cd8cf2526a8dcc7210b221df2136c26d2353071c0f8519d8cc2199c24f5197803a03028c4d1711e51461e0a2853c8c2f061430b518580fe4f6272ccc7d1ba2062c6a84c8d822e3ffc0c1818b191930a672c8449185145d68ba858d0b22288a8baca310b1628a28b6cafb0b162c0a8b4c4050a612e2606e808496f31e342d74b6b96e62dac5bc85991711459e0238049065944f67ee8aea988701241138084986b08c41724abb9ec25152266c23b06e5131e26684c70109165e2cb858d0b222ae22cbcac10b2e2aea566cacd1592162c55f4b6b8b362daa477cc4311de096c1308c3c91df23bc61a43a98cbe196415b83a905793fc610f81331fe20d1a89dc07d01060b92899c25d18812dce2ca85930b1e2dca897cd630316323a892c08300fe14f288ac2ab08fe19b24efc39513bd29061ca8a408ecb191c36d87650a914436390859d0ef9442e34f85189d831654a2a48a99d123b041858d3490270e4c409486d872616540aa886c8877086c8194439887210ea305c5cb11521dba278c71d10e62084883860b09e21cea884d19d1f0d438e8718713872e3f641a491090e25438e871878b156d44260b68922a20b164c79350e3872e438a87ec2471eb1438e17f90e2a1e719cc25686bca1c7495c2c287970f161c443ca86830606) (ReplayFast.packedGroup 6 0x3ae25f5ce2f01ae39aa168cbeb1c6d0b3616882cd0109031e06a80c719bd3b0e6748e730316372a69dc15f0b5d34ce1c3838115c5348669d8d33060e3482742c7470f3d38c60f590549c4700b482341cd809602541f681cc9c1345f435c4d7b9af63a140c4818f1ac135ee6f08d7b033639ca6cec3871409364e20e8f50996306f4291474d8e9a4bfa5dcd11501351ef66588e088d7b2ee435e46bb8f7a1aea5dccbb925ba3642606cc0d25d5346e20c8470995b32b47114cb79c62364c0c58cb693cb2bac4f989e5250228e2613c4470886309a661ccc303163682185cd1b061532fe65f818b1b39370e0c58dc294e315cc2b68a7894a729fc538857114a513b62ae84ec9c0710c40c04d23885649ea68dce031a460c1c68d47bd81a61ef2752c68d04f52ec632c940490c72ec44314c8d84de4c7a644c35d00e520466468c89030a2042644cc89030631c2666cccd1aba32240d18df8999b3a946668c709d4b06740cb8daa994f329c6f281971afd3a2e6ec896b0ada26da72cc56d145d37664ad89c10ae2269a329c4df0ca5124624894a8984337646108185030631b26bbc41909b5356672c8d59030a060c6324d599926065c6b54c8d9aee327c0cb8ddc92373564646891b1ffd33360cc8ccc862707bc1894e859c0e39ee0c18dca9cf319ac24d4e63831a06446344e5d8afa3d6a72dc0ef1f7d39366bd81a3194538967278d7703323772710ce2503323742676c4350856161a3a6c74d19da31e270dc0910169004e32f80128863155c2c340a1886202826ddc03f1b7534966928e4c857b0c9c15e4e15998e3e12708c78d0f22148a704cd7f1cee066c6f24e0386160c341848e789bd73c6c0c78dbe99f333e478547c9807e1f226e0c415259d33b60c78cec9abf020c6af4dad808600fc6ba4d8b80fa01e42a04d5f80fe15026accc8d1ac1303e6588c0f18191a8e0e286a2981b30340c781831bd5308e6118e689aa335ec72981991bc134c60998f949a5709ac139866c9a4b388c3598e449a3f19748634bb78cb24eca3f0c70711221f82092cbb702493466905920902c52a8e4c3849e861739ec752830b1a492a865528aa10ade2a8a516c3a51459345613a922c85730ae4335849e940b28f41c18a049a1334546848d3706163a2a68acd0906120c1c68f4d0f8ce219d4a054d0d8e124032684ce851a620c347614c57803e315a683c18d031633323e4c0430f9104960928cf102523422682cd05030e060c6c54d059bce06346a84d03832a063c6d94cfd930e126a67cc18d1b9d33d60c68d4099df389471781a71ad532e601092f0996b06346e54cb19962060c0c48dce996335940c78e08990b066c6bb4c0f8d66303a62acca718aa35fa62fc42b093d31560d18e56979b33c468681a318a915de5e6857698b3095462bc02302c5314e0c98dc0978f2f1c64f45ed82d617b2615c1991ba9303e607818303123702611ce2d0d6639d2610cc850316356260ec19318bd07360e6802891f731c447d8daa981f380c0c78d5c97e700c406a8bf29763034c5d845778aee496c63d81a31a9d2fbe5f78d1090c7208c5d845ed8bda218a606cd5103123642604c183031a063c6ff4bb7825a2eda5ffcc710d6631e2411c0d710452fee937802897e70ffc8194bef9a0e1acc68c4beb9c421acc71e494584320c2c4a24be9861225121d3c3a706592f5601f8bd497cb012411180848bdb17b4184830b1c21218e4318d09060e34125efccb9031a319a5eccbd91bce068c6a84bd9833a065c6c54bd78b7a171475e4bd18cbe092c12190f690e32f444384bd5807a3182097cd5f031a37ea092c12f025a04946b64b89808a2e225e8cbd1030a060c6284bd199e2065c62a4bcda4b649740c8818d18bd1aee35d8c93018a308a5e1cbc3193d2f1e6bb81a51cd52f0e47d8e4e9773062c0c78cb4976f04cc0938cf49767011406c80849763447488b8cb0871734ac69485c31a0d046e1c5811b18a11af66498d6b034a38ba35dc0cd018e303a322c6bd0c8a1aea51fc6710e0a28fa475c6710cea23aa305c56f0c152ebea0484da9757344467d818b18b12b3605e80ea928f086c4a24513825a144a4a2c12f22ca0d1a438cc531a06062c67748238192327a40fc643296a0212205c04b08160212408c18b1ab920266e6818d1e11200612f80a88f9b13d442647c9807a31ba3dec0c9019e30323a6c1930316373a2fec193031633fa2fdc18b1839165e1ae879e8a2704c40928d788a17049c09a8cfc8717062c0c88cf886d3063463c433f831606446d943298306365a187c7a709750436096810c8543037c928428da44e048208dc18d18ad036e07284da811304bc19f40578cfe50c202ac6870e1a17f2000c055023600042de80db176605b40c48bc28003046c02a80570ebe1d6c2d88bff176a03542e285c3180a301c207814302da02240bb91db1796161c29e8bad0e961d3421e850b18122f9c1468001026636b43dc411b80aa015c2d8811b061e2ffc2e282a118090c3e2d885bb0b7a2fec150c40f0e9a41d208dc05502362f9c2de8be48237046c1b4805500ae16c45ff85c5180a2fb418482a1177a0c3c8a0874b01da4e8c60442a197da0c24096907f031a062c0c187c917ee2ebc5e5880d05423dcc5f1411b80aa04b402b84ef06522ffc2e28c050a162ef40778bed23c6))) (q (q (ReplayFast.packedGroup 6 0x1384155824b093e2b141f68aae89db3ba43ca84ed062a28241db838d159e4d8c5574acf95223e8c7e98ad90cf227ea1ffc04301d616d42af815d0ebe0ffc16c88e1873a0eda1ffcee90f2a28242da858902961e54568869f07fe13b670786cb075a48343368f7f06590ffe312869f220103ae021815901d6132426789a503bf05047c48359022903ae8db839d0086133c4d284c9086a1b3c0ae81590ebe077c26480ea83bf249c81f808503be09545fd40eb822a01fc3648bfb04aa46a401383d70c01010e0ac875f0d020b7c02183ff0b6a13b42af8dd325521a7c12286d7158a2b3c24a8411059202bc07543ff8086132426782c986a60d44042404385be1a0412b81590f2a1abc3af83b7071a010c2da8ee909da157c6e992a90d3e091436b8ac50c4a4d8c94794cf159e0f6490e849510c623845578f352126532c78b8ed31d7639bc6718e9f1e1e086c099803d050e00c41ff82c891c323845b44acf85be1a0434f86d7093e0f1c8ef85f511012abe5758383155d23865ca8b5a80870b7c1db86cf17022bf41c6825702961abc3af84351cce133c88e92a9048a41e490e8db5267e162447090932996010c7698ebb1cde3c4c78f821b01a604cc1fe898d1f4d238656788e119392b3e18a912f22323ff4567512f91721ea48298a9ea23b056421a8e67048a36d456284ed28e52e0673382451b6a0b7c3678afd0b120edc11b838d02961e545b48b8111723d1455a905d15e13fe65488ff895a329345688b80948329344efc39314820e1c4ef51179e023bec2e28e52949b0e4c5264d9d8cde06ac6ce8ab283571c140d551158c4a440633e86d6949b0e545264b818efa44643908b8095a322ec45c88211e8a2b42548c57315b22a441c389fa95b30e0c1c289e895a32b6436e8ad115361c1c5864ad995b23fac57c8f8716193fae1748ad095b32af47c38ad895a33dc49ff8372918f2bac51c8ad118ae2e922dac5b5118d3ba67fc8ee89fbf3f7c7f550f79caa3c0c2e08f06a18f48348c050a980fa020408a89a4a1272d042948b669edb092c7b64525a5261492823c8b918933d143d4836a86c31a7c21a875f098619fc237934b189252921afc36106bd3ffe99780729fd73bb472485bb1de53ba67768e490b8a3ba2463c8c71fd616ec2de8f16918f39bc73985b91cd116d62da88c69fbf3ffc7ef46c18d82411a845c22921ed3fe67fc85c10b863b9a83dc24500513fae78d85c51e393c6618383428647470c38a83230b49231e78c88c71ce1399e3af8fea8b6b16cc2db85b51ccd3c662e085c31e3141563659002a08f1b24819c0e5200518b6845862d17053ffe2d985b71c8d3fe672385bf1c893f7e72585c11ddd18b62c5862c9faf329474dc1a31af92fee3608bfa9ba71a047eb4aa5954a315c5714d5396c215cc58c4a4b8726292a62bc595072646447a391188a4b149452e4bfb8d9219b2538c0e51d35295e62b8cb901fe2fea528ca7114a215bc52b4c7f9aa631fc0c58dd29bfb05545c34a038efa22e47a287a9140637f439f836b13e137f656591911469280e5018b069aa3107420c86d699ff33fc6a84d619ac206340c58cd09ac336bc0c88c7499ff33fc0c681831bf933fe6b081871b5d33d667a8cfe987b034c0668c3c987730ec71680cf185930ee06980cd1875346e0a19368960b105468d4a7d871e22d2519cb9d14662c148e68a7c9f7f1c1c55a4fb5a01e49527cbc045009612727cac20900510bde17a82f704aa3dd21d1cb450746296a3b2c76f0eca1db27c2c70915593c163aa871f20f63ff26edc67f26e50d7e1af80849ab7424c4334015871e005266fcf4716fd206e40d8a7e94970e545254c9d95ba2a4c9148aea990f2c2c1c78a88990b10ac8fe933498df19c429242a38ce23f7a14bc297054619b2632c4890aed067e0cf8c98983b42a43b74bd997b23192607cf490b0d30365e98c9d1aea065c6ed4bd397a6321c0c58d5a97a706140c18c6e8c07185c301912f031e30725e0d3a51e092efe5e08bdd177e06845e9481b97422c1c565881b17352fd67a083308f7b303c60687bd19be30a43598c8497772fd45dd46ab8d261aaa2ffc6ff0bfd3b0e66492e68c2f052c30b486d8ade21b25c2cb851e913ad633a8ff8945b1cbc516482381a6208a285c12d0a1538c62099232885b10b49d3492d8c8238c2351c2210d4510ce219892c8e93459c3a44c178d0e305a3ecc58f0fb1014e3848052868708641a14e918d22530270fc75f1d6936263af8e909b0f1c5470f46238e62188a657c66b1b1131f66d78dfd03363c1a632ccaf18ca066463e4bcba4ce3e147614bc1979606240ca8bc097972fdc0c38bca99573d449338195031e36ba5fac18d17e9324e6558d868c1b4df43068c65031a324a7c2c18f032631d27add177058233627a8d4611ce531560ff833286d3315419f836899b32974531856f14b5010e021803d19b136ee0218dba9e1b24344bb4f0b982a09746b34de5a2e6072c9184ddd816640b2623c42b25b2126a316d08b17310ae635682b8880f101c3164445988e3c6c62784451e21312615882ab08b1309e7d78fb505251c3e77e870f1d6123a661388e8988f377462384431891377622384491e19196632c865f056930a673b8e2f0d6639aa613cc27185137467a0934499bf37446f286b31bb92fae5f580d501a6) (ReplayFast.packedGroup 6 0x8d617d808d8e52416201bc1d10b6a157c2c48ee91826010c04683ad056e495c3cf870d006e0b3c16b8e0f241a08d4504925905ce0b6a11ad3f304690b9e1678d0f0d260b3c15f8f99065a18940f98005052649ec443888307b221cc796860f1fda50e45128aeb070a413216dc39315d900de92b83ad056e16d42ae855f0b123ba43af82e707a200dc70790c7141100de77485b50b120eb415b83d105b600dc1ff8324806f1a1c93a870d24ae0eb415b82bf241a060418987291f3209ac55790590c4a19b4193868f006e3ee41f1c709156d00de5478b33095a00da1e8d257149a0f8c707920d07a10f8e38682bf07c60ffe35293ef29890f8e3388f990c4a0a4c4418f2d1ffa50e459c43d1a3022902192c729092d0bde105832c85cf292c64342b785ee445c2df85c11c9d02360e88043076e0e740464235a46e3ffc0f381ed158a02141e883e3083d077e8d482b6811b495c3cf870d076e0e342da855d0abe05640a585891dd2304c3af8729148e3e6482c86250c7e18cc32082e7064a08d41ff8687011a06045db827b022a08dc03c907903be2abc5b48af30ce2259455b43ff9412515445e884323260ffc75a8d3314850ffe4f089e9142200d44fd4235871a052c2da85891dd2354c5ac8235011a06045db811500f241e479a8ba915122b5c45a8b0a811b05ac05781490109022e046808b10a9077e4638f35117a22e457588431e8a3dc48c98a5483a3010c1ff81d1253a05f47aa846723a61bc4965842f18261d7c2438d8909da18120e8c3ff0ebe074424480df1b6a41e41258685240107460e883b103a20ffc0ef8181241a15ec9d883ad0dfe491a2bdc1df03020744074815907fe010c24384bf0af616dc217875f0d0a305c3368115049646122dbc2f5022601cc11480848af70ffc240855d085a2b12251cd610b821592153c6ed2485077e0e8815907fe010c3af91d30166119c2db81df0af64ec43cf9183286a49aa0efc0b3090e0cd412581cb230a04840ef42359412231c45c8f451436089415341df875a0cb20e8c23507fe242c2178c1300861d7c25f84c503be15ec7ef8db527621e7c37886ff0dee0d8c3a883b7071a074423b8bb10cbe128a0e8c6250bea44d4319807324e63d9450481d103e6165447788c7117a21d44478a3916b219c44f241df87fe08d421781df0d0a11da153cad51fd62c220efc48707fe131425f8235121610bc021875f08be19b40c0815903be0604906815d18260edc1538689073a1ca412a81cf06651a260c0920d0f3e1a2437686f306651b063608c3904c239fa360c25f04b630ca11ac3ff1216010c8e980b102d6119c11a857b1b6a1e7c3a281c50af63f7c60993b10dfe3d4c5048737097e0d8c2ca86c115221d0475f4a918b823b6c71d8be91a2d1d169d886f10c091d0676c92071a951b0676a8d47240e3af211ac3ff08ce010c0b580b123a6242c0ae8c130ebe15742438481097e16dc19a824b28de072c0e78235059201fc1db814906561eb438086010e8a190a11ac0b102b2048404282c9046915960c6819118e508d611a83330dda1d04344879e87ff010c21a86c102fa159406d84890836159c0bd8043241a0ffc8c18a9095a339c40c68dc6959f0b0453245b7886a36d4562855d28e516ce2db85bb0b66394a2dbcf010b6e39424ccc3550f3d0c460c0831104ed1b0602186c113312abea658b68954b039470d499982b2266484d8121086a0bc41a4903f154a158482d86f706652a9617887150ebe157438087291523495c3cf4a59825235e24efca610a5229624ccd09b2152045406d81808d834a3c36048c795061dfa360c0432136056408a818123a6036c20d8055086a1b042b0879f0de242ba360c4350ebe157424382b9158a0914336868b0f3d196689d915e8c6339d4675861183163732021cc13008517ce1268399203911bea378255039e01ca1b0c6a11c3d019e1c180668573104c20683c680870ae42da80430cfe4d2c05890b327d60d84749867f269610bc3af85f286c3010c15c90b30cfe4d2c05885b527d610bc237875f0be60b647b68ddb158a105c1b082c9076d17ce931869f0cfe11bc8ef84ed04aa23d4a52848d1efa18c46f286ed250d0ae62618042844b0e141c38a9280871e64021817d02f6089415c443980e6462c37f84390acd13b6336809328dd0ae6075920d228e0ae41ffc3ab0aed0bde88b8ef90b86394215cc75f0d3e03ac1ff8435228e127c90e856709d61bfc90685b50b123ba43ca83b705ee0e34039811514120ae403c8ff91b3a400a1ffc2e320a90bde2b386f70dfe1bc43af93af082217cc19942b9a28e483477487951412246c50f8b65102230842218aa4844b010c0be875f0d8203ae34f84350d022662021c799008603ac11283490d3e16d42af815d0ebe0ae416c86cb0cda0bdca37807285731a7c2da855f02ba1d7c1db839d207e51bc33e866c844b03ac2da869f0b123ba402181590f2a42a450483ff07620eac2768a91222e277c11284e10dae092c1198ac50cb20ae415983d907da07cc3088aae89db1a7c0a584ed044a138436b824b04662b1432c82b905660f641f681f30c22231a32cd147017a4fb2112d1cb0cb2451c05e822527d913b688a8ad087ff010c0758ee90f2a28242da869f0abe16240ae875f07fe2a4418a84ed05b20edc1c68d9d159e)) (q (ReplayFast.packedGroup 6 0xdc0a583c306c110e61e185b687ff052c01b83ff07872d5c2ce8b3686c30ffc0f18db4815f495c057435b9ac239349ae42db86920eda057c0af182616ba075cddd02f902be27685890b5e47b402d855b015d036e71f8d9f030637c2057d1ed09d61bdc37f817b241a05f401b80af01d6036c92293490661036e8f684e909d61bdc37f86f102f648340be838d073a036c05680290f3e0d547cc83330c4a07cc0e28209087218b440d82db173e28dc4528a8085b718b45198a030db21aaa06dc17d073a47b427486f70dfe1bc40bd879f06aa3e641e182db0836036a075c69f16ae2d542bd8ae90a4a3a4c1b082d9073a451c8e440afa3da13a427586f70dfe05ec906817d006e03ac96580af015600a412281e3022a0d6c0a08331073a47b427486f70dfe1bc41aa8f9907861afc16d46efa30a0eda366c6cb076d1b264cc83b689db34ec27685890c1f00dc0a585b689db183c0c084ed0226443c36482df075a46043cf46c983de09da360c72924991a261c18c6e8c5f2b2c5608571154116de5aa8ae9142e0e142db462d8c5e18b41c390348c5f2b2c54c838513e118b651a8381160d183e0b58ba309db00dc69d814b0b1213b42dbcb5515d2204c5ab44ed806e13b22cbc70d1f310d6e5ab8b55062a42045a8929306b6521a2bdcb5515d20e1450b44ed9a760d6a1ffcb5515d22d5c409835b96aa2ba41c18aac86af381473881831b8d00de92b8036864b04ac192434fa8262d22021c043076d0c9609b8d6c864704cc0938d9880b31b0474691331d5500de01b8059241a05ea054c0a919c50c4e5ed832317f900de02c803706ae0c941d6831316e60ffc67f432580b205f41ab85b501ca05ec1a7808f09160d6c1db8325018205048a38243056a2604264899887ff0ffc23bcde3033235f21ffc1870b8238121adc35700b205f41a780370b6a122c04780e516e60304155835b1c0e39ec739435b8b6a16dc19a902c869f01641ab86028647171460041d18dea1bf419840b18d9a0b7c81940a999ba17146514059806e01641ff83570b6a0c8c0548b73241a06042d980b123f6119c269879f06aa0edc0e88c0723fa3d42054cfdf087a0d3c0b580a906262dcc65a8e72815311dc01585b507560eb461d84ed04be45d40548f1d1db21ee410d896d1796121478a434f8b6a06048fd8461069e16d426183250f3e0ec42bd434f8b6a06047ef83ad0756130c1ad879e8647165c0c0920d0b2e0d5c1ff8059006e183c5b981810b6a131425f83250762130c3cf84a3069e0c8c7ef82ff251245dc1308e170b823a52191c0f928760c8a307c59703020d5c7ef83ff00b200dc5b985b5098a0eb41a7862d073241e4307462d81f250ec1a7860fa2ee097c35e44d3a36e134c164459786ae165c02c803702d616d41ff917708ce02c47ef84c3097e0c943cf83630e6e0744356860f0c5a15bc1c2883515cd183e2db8335052a2a4476a8d471d420c2410980888b2f05ac01b85b30b2d16de60285c117b916ce07f8397271d165e1ab83ff0b6a130c3cf83ab00b205ac23091fb0af705244e644a382262a7404282291ffd0c9626183b7064a1e7a1ffc05906ae16d4552818101f20ffc251815b083e037c23f80c1073241a441a82ff0dfe1b2401482b909b5128e1ab80590b6a2a940c080f9006e50ec25144ed9d7e3aec2dd8e2c89470d5c02c85b5154a0ffc20f818088ef313c62585bb1859107e9068bca87ff00dc816434f985e17046264327a6c62e42188ca0d1cb2449a02cc037064e00dc02c80b321aa06041888357075a2dcc93a920d06470c4c2518fd6862302cc0c080f90d1a3f8c7f08d1f0492091423b80290b5e50ec1df927280b30c4401b902d21360d3c54e83570f3e0ec41d6932f23060ffc02c818101f20454191807304d209c49008caa80b30eb41d8932f215a0ffc7ef816b04d609cc7a9920100b23d421ffc6ef0dea1d421a7c311006e16bc3cf83ff06aa0d3a1ffd09b0836036c0c0827701f207bc08a434f8f3e40b47ef909b06b6060407c834f02290d6e39b816b16e63afc76c8d4b0612251a188c03706220c9e2d785b48623130c16f8681006e0c9c1ab8fdf07560c441ad876102ae091c17f8f7486b740b41ad8cb91c610c460c080f906210d6e36782df0d5e095c0b580af07fe0164264835906b602121ffcf211d7e39cc78e8f111a96087409a80d3081200c41658fa70ffa000c3e2810886af00dc2d74327a4a600dc2d78fdf0d9e40b416f86af04ae2bf402c83571db23c8475f8e731e3a533410d84090c5d0166316832700b20e0c8b643d187223dc21abced91e421ce478e432790a618b41c18058864b131425f8362862716cc87b42e7882611da0e8c0e924d60b94997822306ad03f6488945480870d2408a4037a4ae0744021879f006e05ec8f6843505ce05042cb80fc85cf13a4275817b02fa16d42c48ee91826460c17390b3016202b401483130d5a1a146c44313862630d41db43138c4a13a437b86ff0de248341c682db0bea44d419989ab087207cc50488c7117a21d4421888f16b22bac50c83851d6a2a12173d18309d21bdc37f86f102f605f41e182db086a1d7c3568e1f0c7e18cc90c83f3228e240216dd20d23be0ccc31f863307e6533c4808c76806f00dc0219257133100de0e885b50aba05740ac80430ebe00dc92b8f690f3e) (ReplayFast.packedGroup 6 0xc02529d1671ba129465288a52839b1be40e645ed82ce17b2560c6791f41086610c8b22954300749774a9981d2106460d4a919bb23a2c818857312ad1ebe35687ae951f01bc03484da9513148c01b4a599f1a40fc196873326d929561a4867d0e2a40fc922832d0e664052187c735148e14447c64133861e2012094c1330251292e3af8f6e948712542904a37941e088c1964129825204dc6bc4a339a0a38846b54a259bde060c6cc4a1198fe284464a81971ad928460c2818318cd215642a8330941f0cb48df820c941b32fc71e49fb9e123c0439c8eca81b7036c4fd8c2b1add0cfe66a833f1cad280e6aa818b190127ee0c681871aa9040609d810087af3c0467181a31b890c9601383d686470c941918a591c7127c639a8332937f17d413b4981a3523eaa080c121004604048cf47fd8e6a2fd23f4c7e90ff925d634d82908c2b1854a67450ba23e26044ba412b8a1604aa107ce0b1c32083c70647d5805226eca26454f8a3a012c4df451f8dda1bc428f41e1a61e00a40f0922e8a2716e4715412b8a261f540958cf08823104430a854e93d336843598da8864b04d419245398d66332a098c5390a6e0212096c12d1a1604c4723412d826a04b469c49e59baa17146fa49e19d0634741838d2e939b09144dd4999880a1eca4c0c5bb0b72391242bc58b095a215a4baceeb0b8a392a4b6cf611ff9259629491a4928f189c54b49238eaa1a6c11c8fc892231c643828dbc92172b3c51048878c4e13c44438a9687ab1c3431f83d480ab1c3431f8055082a1d4234cc5eb0d323f92477c6251169231e2638cfc916b1ccc99f809507da3e52126c24d200d099e33a82c10472099a31bc5eb1e090f9e35283e70c6e4cc2445c7050e7522263828aee90e71c649b747e185d21f821b7c2bf25b507be0f794c486db0db41b746198e12186242ad2c9066d214e9ab8b4e909f189c51f44f38ce21c14349900d235a22bc45688751042189c44484f30e7520d6392870d233111de1c88cdf11150f467a383d0833737540cd8d6e873311dc1cc8e54903712446eb81a71a9d204e8b38bf48fab142c2898d12882310448fb8c428fa7459c1988bf50dfe3f0a0f8c22b03e11f1659f852916c9107e20f8b108e8b027462c474195de14a457243c38786389237ecaa90a522aca377cf4d21bd04360868ddf1ca206646bc46e3924632e470a41df8d5a46a42f7881903bd1b1e10d87fa8c7b086c4ba4515819e086c28a455b8c7a18ec04240eb81d6156c72846638826427a31cc413259d156e0758ddf033a328228ac25f0a2a18e2078c0f10ab5197632e86630dad1b160c8819d1bc1081604791df040a00a2050c24f0141077e8e081de88ef0e6423b46bf9c0e372c0cc8c7c8d773c0c6e381991c0916ce2d9898a8c5f126c941849c8c1f1bdc37f8c548bf71ca45234417882e310a2dbc32d0e52426462186f30ea116ce2b9894e8af7072c14a82548acb1594a3c455b86125352296c465000245aa269c4d3030e5242269cdff0322323a1ccc39909a5149616c927489a730246b181951aad12fe07486d30dc5128e5db92768923066c0d08d70887343f4137801f2511107e2948b1a87870f0c0c381831b550f0e6fc818d1ab902c636280b08733061c0c18db0869f06140c18c68864f126406e86cb092104be60f8df504be37a2086d0d1025d03ae0758dfb030a333a075c1870322322a057c5fd18b500de92b80eb006e304c5b5403781d63f640758c13015e00dc0868f1d1ce604d41a7816b241a313c6e580cd036a1f4c3ea9029109e14b478a832706c31b043cf4327a41a372c6278e731de6107c0c68f07073249d42428ebf064e37ac12f91e51e210d3e1bb818123be2f2c2d98f50821b03ac609810d069e05ac089902d006e02bc1b083c322ee4364179920d02b61d84215843908e2456436391608873044c18184bf098a03040428ec30f3e0d6439b84a300e64b9435d86bd045a097c3a68ff1185d0d86609935f20590d3e075810d241a056c0ab8c13015e00dc1a7843906c20e6484e82ff0de64c3c014436189a600dc05780eb18260434906834f02b6055c08a917700f2461406086bd1d863d6c1b08b9c89db30bc2fd8c1089a700dc05780eb182604340b5920d069e4d7c21cc14b29a218bc21c84d3070e392c6d3818d1dc60e649538a5289a72ddc5938b870e42137c211855110be22fc5d3837714a510e651a8a2b0ae2283a1ffccd31b62062c72a434fa4a603aa086c0eb02ae304c057803703020ffc1a78eef1c9634f421c810d1dd603945528b3709da52742d984d302420ddc37744ed9b4e3b0c27a84851dc9043609a80d5080a04340da92050fa61f543e1884f228645a46d3833b293a3b2221ccddd03010ffe075834912450d3e0758c13069e00dc8bb8b5506c30e1c556434f830203ac6098ddc81d702bc1a780eb26762daa075c0af01d6392c1a78df702f648340c18da681d70d3c0bd80af06c202bc1a7817d01d600dc99d817b22ee2ba41c28ba1241a37f4301839323be0e746ff40eb869e02bc075817b06c348346bd40eb815e0d3c99d80ea869f0d845b5834f0c1d0f0e34680b3229a12fc26289a1010a07a4a0d434f86c202bc01b83ff1a8a2dac8168f1d069e0d7448f83c3271d0d3e5a98b5716aa0d3c8528b36878703e4a1d841e86c3052c01b8439015e))))) (q (q (q (ReplayFast.packedGroup 6 0x40f2225c047209d0a8621e83c9243a112c21084a50542126a148c0b916ae1e2c2288ae911c21f7c5aa877f05222ab23efc0b916ae214c52e86950f1e2d423bfc45115d202e45ab850f87363e443328ba71e450a462288ae90522056c0ab80b916ae0e1c7a188af10861dfc5a8878d0a1d1dfe05c92948a1f2d4c4298a5d252625dc16092db147e23bc5a7429188a22ba405c90bb16ad02e64298a5d072a1144574897701723d743c98b4316a651a438c8291142e0f0492b92610ad63ccc58a42918172114457484d5078102e62288ae911c2143c5a8885314ba0e5434d897708a22ba4439856b18262d0c2cd877f117a210c3fc87f316aa2b5c949823905824a9c4378eb505221ae405c9333107e20f43ef9029010e47a413248738a1e2d445aa845115d23f649cc814b05462d0a287cb5508a22ba4287856b10e64e642c3487388a22ba44298a5d072a4a4c4bb8b291686166c0d592988a1f1144574945112ee11445748c131686166c3bb8b37155a1c54179887311723f142878b15205a3eca287c97708a22ba460988530ec2406c2d7850f0856130c9af91df282121ce4298a5d072a21cc94c4b3792ee11445748c131686166c5aa885314ba2cdc81693d7254e285a59bc59b10a629741ca845115d2522445390e711c3494c50b485388a20ddc574445188a22ab45b788e10c4a2e2c5ab839308a22ab44298b3716a21a4c5608b550f2649845a98b150e32189c5a7915324ae4a7c52e856b1e662d0a470cb8b16ae0e4c2288aad166e2d44349928f142e2b045aa879311c22d4a429c59d0b36214a470c451155a2e8c1a48b8b16ae2cdc5a8839321d222f442187192526309c15f928f24ae285c75a8a5d02e623825c5cb8b08a22ab45d3c75d073e0d24498830f174348345d14b8b8e5e1144556839f1e46224c3518920966f4a543cc929708a22ab459b8a5d239a2dbe9478a16966f1144556929717460d241788b530e321c141ce9131142e0e4c5608385131a1a5c4569371169d214e59b848f168511462288853253e2d52429c451252645fc4538f2d10a62d5c1c98b6e90a74a4c9c68a5d26ca1146174830325262d0c0aa8b8b16aa3e141c1917f271a114442c88af14ba08ec5ab88750f1a285c3c78b5312524e444298b5097172d0c0aa82e925261e2c3c9879516ae2d4c5a89469072644643838719277a22f445d94a7142e210c4108a5d0d160b3c1ce939122062d3c9c9817524ad2dbe7e88b4f20c6443459b4b318d22213a597c78b163d2cae595879716292cae588879316561e5458c4b2b963614a42c887211fda22fc94f9257162615ac42548b5a67e012c45a4b238b2a0e4c1c18b6d0e7e229c45c8f3e8fb315bc3ec4a678e362c8a425c85f0f56212c8eb90cf0b9129665f88787180527d61a48a58931b19e43b540958e66025222fc24920f50af690882bc88a7117c229866c92a31c1483b44d3a2aa40444fa44918de60cba1ccc39909a612423a9c6811ef5160e0a590a68a9b261ca338028858f08944fe838313d500565738a5b002a2aaa020c7910b0615e40208b4b008215e45a3854d008217742e885790f3615ac18c93df114e3cb44568821115e21d4349900b0ea60b1c1c6839315fe2bd439a87ad15d6189c5d386ff234d1d4e2b5831927be229c796900b115a20841bb903d1fb20944129815700520b1c1ca8a670e6a25444dd92c6858f4f7c4538f2d201643a41638b6f0f5a2e2a2a6c0410af22d32020c5830b0215ac020854d0ea62bc458e89118726166c9bb815508461b84853475397621e6c2cd8ad71f622bb45af83932231153602085810b0615ac3a98b1d0846166c5b0879b16ca4f3445c8fc528a215323a9c0410b021e6c2b5875316322c6c2cd89108ea7166c56b8fb106ee272c52f40418b062da43a985d10af216042d8856b0f3601023d6c6a5214246841f887ad09ce261a020cba1163e2bcc5b1898d16ce05547cf84dd21ca2d0402091a116b91d4e2c18b690bba17442c0856b0f362e843a98b2f166219c49ef88af115a210c410903d072e3f645cf825104a64e4c0ab802907da2caa3a9cba10ad62d8c1bb903d1fb2299411b814b211e1d4a5d8cb1915ba05541514a839fba299253ac23d20b929ce33c89228a9f047c2a7495188f24dd45418a7514ee29cc7d6931d12a20e3419c81f30e6a40e25d4d42f1d692e9e9df895085230b041484ba18e0a2d9a5cfc2f91e763e9473c4b9d8db24f7a59cc1a71ad91a86350941493332ce44cc4b99a106484a5c1c43521b90c060c88d94848f1a04123830093332e0c2cc8b9880831c149ef88ad104222bc4218671234a254474892db263a010410884b113311d4e21186710ea64f7c7cf90cd115d2e062cd8ad6933304dc4cc42a38b360a8a057c0af25c12ce62cd93fc964f2c9c9748193031e31ca593d0b91ce12c8e2f586270fc1206e8a98aea83370fbc69f4189833606240c78d5489230e64248881b1812355a585ccf51a2d1cf638c873c89a7065440d419f833e134c0d08195035231ea269c19f09a6378c0ce8ca4833f2c2c591819f1bad2c8e0c4819319052c2e2698e548ffb459c3fe48578ada215a102c04504090c462d8831096131bfc5e04491831212422ffc6f70bfd2b663828fbe95af15c47d88fed0db2108c370937b0a912b5610d8088959f11a47e343018ec2) (q (ReplayFast.packedGroup 6 0xcc00d84a700d20124022806f0b2a06ac26d842b1f9e12947b2868f05d61c7c78683da85d700cc2ca801b094e2d644d489030ade0e5455d41ab806616543b1804b008e01b428e85270036129c0248fcf1fee2a442e38f4f0066006c2538ffd1352507c4af406d80da0ebc1754129803601a4037842080db168c03681290e16428a094c5a3035601b40948017276a00640b180330eee011c1b041ab8036130c036c5a3003611f45478129002e00642d381630ec21e54548843100d601a4022804700da01bc1ba8bfa8253006c1fd8045008e15dc463858909de006c2d3847d090e11d43b181290e6e112c786891b08ba119461083ad07560fdc6ac8a1102f220c410d93dd101a0c0c1a041298ec601140238577071a00cc3bb801b0f3e130c0948a910e321c140d58f370c8e19e433b895b12ae23448008753125d11d62d3843b00661ddc035804b008e01bc2a288f708963fdc851879e8897006c0228047151e1e543fa443b8f26262a210c70b0f2a428c26d43fb8bc6175422543db9ec21de2182c6a50096012487842878ad6006c260898b050e24144b740339322012c00c8017008a011c01987910f1e2d3c495878702c615dc175c3b322cd0a1e2b8894e80671cbc1d28032829f08e434c4129935e259c7d88ffd0efa1c5c4e1403ba3d244dc49b403385f2410200dc12900663e5c0258045008e0bac0a7830500361e1c3c2878d16a600ec4d785ad093e267c2158967095a215c0d788fa8077012c022892a8037264401981290ec6053c3cf8f9705d60c142c4804b00920114023801b007611d45c5856b1a461b04349867107b61da44538f2d28aa1de47fe82870dc24ddc57543db8db625cc9bb8932803716241ed801b28aa272c1c988d311e5006e00d856b08e9006e45c87a900360044467891912664bd41c288d487b7011c360430596be1e340258045233a275c4de8475023224ec4368b23135a24942a985fa85d704a40198f97029e1d8c39b879f0f0a1c142c4804b008a16ac2d6849f08562a4417593df11621eac182895b134e40ec4ca4305a96a0c144af896516210c162568e911e4e265a175c963135a40ec4ce4153809201149dc414f825200cc3c787630096011423a8ced282104a60198f97029e054c09482eb060a277438c8397008a17cc4ee858908ea15ac487839500d2012c022941111ea108421a837b0b0626da182c78f0253270439b806b00d20124022806d00de27443cf94b50f0e1e1440f89c70252189c6708e9d1dfe0a2c5d842eb92861e3c4e08589009601144ee89ab11a6271c4878ffd11723f147a282eb08ea1554a0842eb936e243445b41538f2a054a143c9b9126a0e4447f41538f164a947cb80330e6e012400d806f0d061c4494f8b8b2379053e4c58793130504a60258045095a317c4b5403b8afa11d2019c03300761e5c3ce89d080771e6c01989db1f2e168c0368bc10c0e2f0c3cd806f0d5e190c01985891ffa22f442188750bae174c2e885b127ce4c84313803b25b61914339812924ae268a094c3f9008e04a406584b9107a20742ba86111ce900ee0258049008a0afc3d7803b02520a1c3cb890e825301140238c7909ea339a01dc797134500ce7cb8bc117861e6c2c48ffd1176208445e884310ea1c7c30385d70ba616c4025804900760114023806d00de053c35786710c86168c4c1870527ce4c7431392db02521cec15f88230f5e054c1fd88fd118a10ec01941538e0a208438f86270e764c7434b875509e613c418284f523a235fa0a7cf9717822f0c2c48ffd029e16242d085a3133a264c7fb8fb112a5053e7cb8bc117861a5c0a7899b0b421e744d6414f9f2e16840a7842100960114a08897e829f3e5c5e08bc30f3616247fe88b91f8a22ec38f87550bd6175c2d8804b008a29cc4b1896728221c143358957118600ec022804709be46c40a588c702a605540a7881107b612dc41f892f220e1e8c17590eb122929ce02580451fee44a469188e514e624225e1c79113212f064bd804b00921a9494649db8f2e276a5d8c8d3121d236646c8544974f260c294896e97173f3c2d749ab8096012434e928c918f012c02280471819158621a856102d215a23d6c4e30ebe1c9c82c453582fa4ea40c044e79936064c0c78c6c801f274c7e782270e621a9499489ab001e081c2738535118d131e4e98fcf044e112c08e84c70f592dbe07280b496af46449308ab28a2716f42894b55909622c25a8c715198e1c025a7c04500963e5ca5d8a8e939b1a34336824913990d6657e90b721f60d6479c4b438b1e4c1a49cc58d10ba22f449c854890331d743ba824310324be259bce5f19ae062c6dc4b15808217a247dcbc31a0e23ea574c21b043e1ada0cbcdb3032e33521e1c5bf07852ab66d381831c95146e26e937685e70bcc64442079fba146a05fc735200e082c79286a7040e093c1f786231e82047c88940a1817e02b40504a5d87f62132032c405026e019250bc69f23a509fe184827f20fd28060a1920d01ee470c7c78501148d27be5db8d1f243125f633e900292ef477c23f92a9228d23be119897c91c3171476a48738b7a16ec7674853819a0314652437592360d6c1ba8d188feb161c816891a8ca7166432947df8fbe27bc1c3838314011f7e5808a2f07022b1a3bfc419227d098e33c898d0fea098a228c71512b2) (ReplayFast.packedGroup 6 0xe7c1d1851d002a2e8c4908931123a135408991ef0d461e2228ec78f0a3a2d1a1f8c2250f222d32112c3db07462b9c385822507e11d4e3cb829087b7495c1ed87f507b61e4c3a98b4d16921e8c148856b07462b9c2ca83931d8222f442185851626464ca2186250c4e504c4e98b448ea71e2c1edc3a315ce1e8c3858b4d0b0e2d2c2b5878d0f1e0c645a393df07b622bc50a87f3070a147452d807503a624843a947a38f3a17421d1c3a30f460f023fac795168d1e8e38983a3a4a62d2c1bb8a5b142a08e41d18b4906321e8c5a3869505821f545558387147e098c427862503a62d1481e8fd91f4a1ccc32f825304a2055c30d8601077e00a23eac3770f5f1c543b0903d1fb20e5c228892704a22e644fa47a3969628541d18b4906320ddc3b087a3070e2aac38a8fd9072e11444938b9914a91e8e4c688a71e5a0ddc52d878f1c662d321d1c79916962d1c3cd87a3168e0e8c5a5450f872e11441a48ba3241a46fa1d1c3a30a1e2d323b1cba112611356397889287471d8c26a8a1521b2296c16082390d2a0a44338877707460e5445e87f9108625d44378eb5281e1ae405b81f31626129c21587af168a189c43f8b488f5f1a945c584a08f471d8c55587090f1a2d341d188b90f523d0c9ef82db14291d4e5a583670ce200521edd129254a2d2c86a83670ce20b6c1ed801485b71d8c816925321aa2b9c52d803505b51476a0c867106322d243b488ad1042131e1488b35098e3e1a16dc3db155508960de879d168e1e6c5a484c70e321e5c5a58705073a0b6c39d852700820e743ce8b470f2e2d2c3cd8b490e0a131c16d87190ce21a4c1b3851d168a4e44399820b142a224c112898d15ee22bc2c48843231d0b6e338889f1132210c3d48293247e0afc16d8aaa8a3b1c14338939311063cb49e044c78c4a189c8a98b4487e32d2c52d879d239a2d1c50a8671119a4a3c555400f87e2168c00784c70a390e8e148870b0b2a272c5738ffd07451c2e5a5829107262c8c2ca8aab0e162db44538f3f11723d141b58a1507b640b48888b128e172d2c1488b2315560e149478a14801f168c00746e38e0e1c649e7400f87e2003a370cc3d1c5e033c61746998cca197c06f809a8c8f04fc289428d827e0a322f0c69b28b111de1c084768bbb3c9495983ed08f917462e885dd0bc2176c3084645857e503a00bc01716a1185e00b89cc8c23005c58a40bf802e02fa228c01708a1117e00b845e8a9b005c2a64041802e0102123c017048d180e00b8a988bf7005c55145f3802e2a220f0c01703c104c600b81308baf005c3ea455b802e156a2e0c0170dc516ce00b93da86bf005c1af4037802e00da164c0170591165e00b8a56859b005c1664591802e2c222c1c017257515d600b8ace82c3005c0b0452d802e3a02289c01712e1135e00b84d689e7005c7ab44db802e3d72268c0171ee9132e00b8f6a8973005c7b444b7802e228a23ec0171e8111d600b8f2a88d7005c4ac444b802e361a21dc01708d5108600b84d087f7005c6da43f7802e32ba1edc0171a890dfe00b8cc681c3005c0704375802e304a1b1c01716510d8600b8ac4860b005c54e42eb802e0dfa143c01713b106ae00b89ba82a7005c4d94129802e268205cc017131d021600b89868053005c014406f802e0212036c01706c501ae2e085bf193d01a629683350b69013e5eb8eb680972f5c75c404990e623847684047808e3c0c2e28efc808f16eca4040459c5e144c7144033a34640ba00dc3ad0aed00660c78c98802f006c034806b009e006400b84cb13a1005e027801700d206f40198049008a011c0368153056615dc49d82cf02960e4c4728879201e2304025406d873a005a025c03300da1c84025877c809f005c02280490036129c019804b00da1c8405c8671009e0afc03740b9806601b4390804b0036129c094804f057e02e2094c01700d619cc47590d512d502e600b8049008a01be1ce82b2809f1a4c704401986ee005e019804b00d2006c260806f002e006456b894e8033006400b806f00d2006c26084cb00da00cc4848963072a15c443e401980d206f400d8045008e175430b401780de02e4338801b094e00cc349804b00da1c847f688bd10861ae4034801727d223fc160925311b5005e00d8069037a006400b8045008e013c0b185d50c05013e0348049008e405c37f86f7009e0eac19940b980d2006c265897e80df262c035c79700d1012e019859b006616742c48069037a012c0228047132615e45e58797050d01a61488069003601ac3cc8a8e80d7006c261804b297200cc035806d0b2201a418284a712f625fc7fe8671117a210ca0686250b2d01ae21d8069809600cc00d84a705222e9c034806d0e4216444b984df00d615ac92b8f0c80db012c4b7406b9ab6171a034c04b12de00cc39080690b12012c1488ba70036129c94f806b0b662a3c2e383db10ce1a6c796877d071a054c47c406b80661ddc94f801b09861e7a034c04b05222e9c035801b161e00cc02280470b2a2c9c6e38ce5075e068c781404b80d6012c023806f00da147405c88d9017201a409489c10096011c036851d0a4e00cc00d84a7136e16340d58305138e3c344b641ab8172012c023806d296e147205cc3fb003501a600d83fb0096011c036851d00d601bc46c8069017200ca034c7630096011c036851d0a4e))) (q (q (ReplayFast.packedGroup 6 0x45bc12785dc884f05a47ec4425884a109c3d0451b843e388a287c59928e901ae0358cdb0b863282275c32d09b7420c19743c18b62136a1d1c3a309d61e5c28783c10019143e871829109b71a4c26d84ad084648ac49c44eb8ea6438c1d183bd0f260f04006879516be286c38c83770cf6108c2c6946314be1de449188b90dca3f149fc43c1a4c20f021bdc25302b60dea270d3c707263ed226dc56d0521131e2b78764883f13048a343f195d616b410341ff83ca421495581ff25710f461e885e0877b4a3c1de4287848a35ca010c021003a02ac14343db849210dc33643bda4a607d60fa837da53e00520fac78b06fa2adc57981f507434a9400641f583ea1a2c3a982e9077a299434a83f107410ef62b684ad084619cc16791030146113c41b8fbb280d0e8640b90d286fb1e4c1be8aef06fa2acc1d08797002a07d4148858d05d20e4c0aa8ec1200a22e4a038f45001a434c86a8a6086fb0df41d0c71120d90df600a81f50d261d4c1be88bd03ea1a4c9529257001a15ac1ed875283eb07d43a9439b83560d9a1c8c51f090223da15dc2bb04ee0884196427d9f06404413e436b8b5e145ca084049809238e471b85b91c7507d63ca81f483d30d2c0f4903e86cf1cd452341f583ea1a2c3c98b5f002a136c836857f22a21e2c57686f115622d8c1c982e90e3216543be88b91e8a4f0c11b823d09c2297a0fac1f524a62bb20fac1f50b0a003448b90c883eb1e4c5af858f0d16453c558878b16c61c649298aed02aa245c174800d294e435452f406781be2ee2006c00d163e0e7c0068b1f28da003458f824709de07d458e867106ce0a443c68b1b083e1c74382806715ba0e6c28791a512a24f7c58b8625115a45242d59351109251f400a406783ea2c740068b1f09de091c3388067149e4e343b18a9e86cf00341b541f5801a2cba033c1f500ce2c420fac00d28322c7a033c00d163e1e2c0068b1f0f1a2c6c58e8705048e19c438e84ef07421e44148841f00ce46949ef8951162e22b4312872b109220849a8938128fa131a033c56b203240b2006c00d149e019c58d81f521b22b741ce8247072643a445e887517460bcc0f9820b26422c5a179c34911260cb439a920c83eb003452781f506ee2b720faca9f00ce2c6c38c82470d260d9c02983bc80cf1e4c58e80670f360a442878add03ea2c8c54f40678f361e4c58e8067162e1c7c179870903ea2a7a179c291163a512412341f58f262c740068a4f048e1a4c86c827915ba282c0f7c3931581019e319800d22a6293a006c247001a019c31281f5163a19c41798b1b0e4a07bc54f8709119a2b74386879b0522143c6c28b1113921b041aa85010b4907be00682f31636091c0fa8b1d05021a4c3d78add07222b040f78a0a88970f9c29e42f383ea2c74033862505020bcc57e8a0b239a1ebc56e42f3848e07d458e86710d262a7c1ca86e3119a112a0fac7970522135428d406780ce07d456e8391048e0bcc58e8793163643a445e88431d6a13aa179c2470d262b0427541f580ce0a043d74067872a2a7c12381f515ba019c58d87930d122c72033c247153e0e540fa8add05e6282c006871900ce0ef658e87970a360a42179cba9232107d61239253141619d416088a5184e07cc38c887f163500361238b170e3e003458e867103ea2b74179925314160b041ca8c2685e707d456e800d163a0bcc54f83bd070e1c2a1dec00d163a0bcc54f8709162e091c338871f0d260e5426c42f3962e091c3138b1b03ea2b7414082f3202221fa0fac247001a2c741c886931582282c33888cd0779003658b871f048e1a4c3aa8949129a1e4c58d8627072a4dd49cf8b95117a22ec45c81f510863d1475a8a0b24a62b7411e800d077b4a3c54f400d8e0e0ba482e84f1112a441c0a68151077a0032123cb190f2a091a225c70b15b90dae3c88b1e848f2c643ce8b190f320a4458e844b0d3a2c7c1238add164621b4351424785220dac58b8b1d1636112c34e8b1f0b2a3ff445c87a90e0a1c6c58c8713002a40b487690f50296091c50547138e0a2c6427187131fb6282a389cf4321ea4e1454f469d8f1e2c62225c29116362c64588844b0b261c141b58b170e361a5c8358ffd002a22e43d4869d15ba494c50590f50ad60dd234ec705164651ac54f84eba51e282a1b5cb1906d64de4275450f8ad60dd481640e1836e0382275c44b0f322c6c5958b1d16221c7454f879d052213ac5058067a4a64e4456e8067149d13ae3838679070e3d0c7f388ad0d362084527932b1f0d0dae58c836b0f2a2c721b5c71506d61cc444d444b8f1e2c7a1b5cb110f1e2c7c2ce879916361c4c3af871d0d3a46541a4850f09d613a456e83930efa22e47a287a906d6282c49082df08be4e842258d148e272c4400a879916361c143c78b1f20d61e74148470ba4a6282a351ca9f0d07123c00a451da6ee1ba428e451b95ba146c56e8a9f0f262c6c174929f002a1e5492b858d163215ac9e688b91f8a3d1428ec39321b5146e94f8683229e15ac3ad801516561cd428d8a4689ab1c4c1e043f18ada0f6e21184ad24550c661c2823b04c50b6e32081ed24fd00561128b4d0f1a0f6c5a58225169a1e3c5a383f1073e0e8c5738b490632005450a8385131a22b4410872d2826148c2638ee1071e296a00ac3db169608945a6878f168e0fc416d86710e5e) (ReplayFast.packedGroup 6 0x122c9f793311c2e083418381bf068500166178853000a034423f8e6a800b30bc0688e6b10a61b8403480c30112077426182e5230a44ec0028485045e08a470e8e651c76385ca5881c100d239dc02e806100be07ec3f787a7104a20141f08345247a13bc39b85431ce107760448c2f01a239ac370865902271b8461780d10daa39aa044cc2f01a239ac42986e100d239dc03080c317ba0a0414e82a5053238748d984851cca02249288e5f07be0ee4a6c4089985e03447358bdd08a6397c617885301a239ac2428e6500d252c473b805f07be20c43f681fc80d32f7403481dd0112044c61786e110a649ac25f82a5053211fc7d54113811207740348bdd022639541138e2f0192329412c91de844f47ec93584bf08ce0a5a089c1dd17ba01a404491fb071a044c9358305046212fc018846723fa329411982270f1a207a119c6471d35089e034811308361b4c044915d071a39c403483050112018402f83b1006e38ec11384ef0e6e14ba089c06903ba2f7471780c9194a44ac90081130d31089e018881e822701a43678069083638bc0648ca500ba07741c68281044e2f741368e1d018602248a3843d0d12397c03084851cca0ee41e588270fda24dc25d8e170c0e08cc089864306be38ea136c08f055e0aa45384113976638bc1c682330606044c56a8d1684674704136865a8113077403480891c5e1b84064841f1949089e1138233045a387471d8e1701961c2a12cc08f05620aac53840cb9c2e38ec1838e4a81130774034805d00c2017c93583050da60a040208e730f3649a40448607185e214c14e8e1d076238ec72581fd0fce1e9c3f2880523ea032c70b85f51cbe11241e7408980d207748fd926b050208c4182841b00be030c5ee92690c0e1a9c12c8e1d061a17bc819898106060d2c0898e3b0112345a186ce1703b6032c7254259a4d649a435391fb0da6001414a8411242a19b20eec06900ba017c12b825910a6329461780c91c5e0c141378e171c96032c1868e3b23c20772186c259194a03241d88e2e844b090c112425997ba01a411282430d310896343920080d3096403482cf17d501a61128e3b018e2fac12c82a51cd603446178bdd0532451c16c830d06fa0334034829086fb2f747bc8d92861b031c5f58259054a39ac0688c2f17ba0a6422c8e5f00ba017c39b874b068a39c4034880f1066100212cce6b01a230bc8ef80c68283498c8a340cb861a0c1c68b81411c75031e0638e6b01963292112c3b117d507d62808366819b1e7430840a38d5e1842025c04b1c5d00c626a92a5006200343ca829106fa09645764031819a0a441be80310f2a21640fa80cd01460f041d0403185220334018875b24c24a7c1d1822506ce137400a890711723f149fc800c844b033494f926116560f0411243a3a53e49843ca80cd05222bb400a8917001909661e080cd8f2a1e2c5b183a10f2e0a44018878b253e033400a807716810336871878b253e0054579803121c60e843c58797052212b494f83bd019a2d7492b856b084628840aa90e11505033633985eb0c4e1a4454b8af3144200544428759047651fa051caed15620e0450d4031a53e028c01883a30f261d4a051c7930f162d9a018c78b0f262d9c1d18031044a0ef43c9879516be1e5c5a9858d28aa028c45c8f450f262bbc5ab800c81471e4c50e40318f261e545af86930f2e2d4c33984ad044a16343c08837084625842b680fd10be20ec0188403208a24e422785490b8e1dcc42180a30dca033409a940f1fca0afc10e823704b221447ac88e68b7b38046fc86b31bcd16e625389d50b7a16e468944d18ec213441298028869b27c41a5c34b069a01ba41bc4230ada12b49a38938904722b445d9094903f01fc04086cf0c8645243cf481d85f64eb240bc1a9034e31d2408cf07034a334232dc2b323ba0ad213dc24304f6196c4f7480d9d1e3a1c1868ec68f6f057c25b463d805618f22fec16d006d084e10d82131d2d144e04b938728ce00a2057d2e10bfa31440c780ae8a0b050498144738cfe11ca27fd4d10f6e532459944378ae2005200bc80d0f3a050c05c841505c2144c1718fa905be1e641da85230d861b2c24e8ff5233a5044219850509fe400c21b80170a6920363ca880d028605dc05c841526b520363cc879d0a4605b460747718cfe4d62023c0471ca252ac72a454f803a008c39a854e815302a42cd859d144502a65188599145101ae03580a886cb08ec1c2858f02aa0d943ec837110be1b7445887708bbf05542c7911b0bb30d944538fbb0fb1147682b88b91e8a1e0442f851c808317642ef804089d34834887817881371a7c04d43c789d20f1a3fac0ef1f79185e37d86168d3319a434c47e185fa008c07f88548c7b033c31e45b78eb21f820f0c43b03c101b603685b68fd71d1c7e047a19c0605e21f4c2d907d11e2617f8377141d0fa61f490108ecb0e4c1ca8a488ea70e4c577473193c222a2248c6ed092104a605982771faa4d54209812880cf122c033472b883a08b47bb461583961852389d20d06ce470a388c26b04e64802385d1f50fd624da262c41b098a01ba371c45d0082457a351d02910ed1a7600a857116b51a2e357909a8bcb10642f291868d1311840728a1712fa474a2f0c6af008117768f68b788b4b0a7493a458580ea223475a457f915e22f45ce8fec8a3f)) (q (ReplayFast.packedGroup 6 0xc060188b0685a700c45bb42cd80622e9215ac03115150ac60188a7e855f00c45be42ab80622b6a152c03115790a7e0188ac6853700c44fb42978062161a14ac03116590a2e0188ae2850f00c44f34275806228ba139c031144d09c60188a3484df00c4503426d806228e2135c03116c909a60188b6084c300c45ad425d80622cfa126c031156908ce0188a1e846300c4578422b806226120cfcd0b1a72171469b413d9dce3bb42238c4081ef38fc2e28ede80873ba42ab850a8083067c1cc804102fa05e43d180f702724834103822b076e0374021939505e6088c8f54043853a0bcc08a40418fa22efc0cf839923be477406c8231228e04f40bd80f702724834021804105aa2e2406883e523fd04f6018842b0f4611942368c8509361b241db86d7027a23ba118c243059e196c117c321076d08ae09e83491f3605e2031c0d7105e1ffc25e8063059508a618f920d150d089e17d9324844b203469042158ed6229c796900b115e210c35589cb1ffa0e34535824d16f507fe282818083fb15bc2c987050e3a14a45aa93de83f71c74294884a83f307e40fd8c3704b630c20fdc26104be39f20fcce891d52097461f404f82e605942b3404b93ca37ca022c045009616ec02741e9906a4afa0a7c67b029d076e45e88bf10861eaca0685c70c4a4d020a0c13f028107662b781550b1e2d0c45393df0db61b74862854a83af4d347e741cd84721fcc837826683831d54796864b0dd506fe0ae855d295a095200fc01f1ada32540d18e3480631e5c01841b989be2aa20a0c729242504ce2cd8014820b1894313810482271894313915313e5041640d8a4881c7073430d40cb903a0c6c3a4824f0051031e1bb903d1fb23e9417f866b04a6055c289802907d61292058c433005102ae38e80aa815b0d241788733073a4c2a055c70705d2194a049c6ff05f6041423a4091848a0bec0ff40699b2a38d40c78ecc809b1db43b786db0dba1924026837080bf1cd4988405d9f76137c28786510dd500ee0f481b90d1a02cc21082870b0500ce3388032803f2f7c0c58300800b007c063800517d600ec04790fd17ba477c3428c848077007c0638005011e030c01d80c08083477c14c82d3028100ee00f80c717d60a7470e82810162385a00fc005018600ec02080ab003e38bc06480c11949007e5ee803b000a02cc034801f1a5618e4646401f803e3874111803b000a02cc020805d1cbe104c3528325041901765ee803b000a09ac139926d1cca010400f8e1d044609bc70b825700be1a9410681bf03b21f8c41483cc808300ec5ee80411c5e03241128ca480830b3c01dc041194a0324717801f1c3a001401d822310060a6c5ee829f052a29c4048819e8083007c70e800501862f74047826d018100ee00286d51c5e0324652808f0076130c5b7403b800a1b5471780c9194a2f740598976803f017465280c91c5e007c14583ad1ca9007e00f805d194a03247178005018600ec020826f2919010601d801f00ba32940648e2f000a01a473b8e17126e1f9c3ee821523d2095c07180ca8077017465280c90daa38ba00fc05d194a032471782d90d5a00ec00f828100ba32940648e2f000a010420680ad04de47ec252404180ba32940648e2f17ba001401d801f050201a40618093015a08a45e8806f066a456c21c804104de4fca049c05d194a03247178bdd000a00ec00f82810186118404990030bf202b670b80cb03b5024e140826f061a0b3201dc01f0502017465280c91c5e00140618bdd045e180c356803b1cbe118420985b300de024c3718e0f04de0c32049c2d312f900ee1e4805d194a0324717822f003e0a040348e7700be030c01d81f90fce1fbc3e1882507be399420685b30072345c8a18d7c8077017465280c91c5e07cc0028069037e070470b826f0752422a00fc0692962120c03494b108f61034140805d194a032471781f3000a030c5ee8d2b0226007c1278093015a46cc8ad8041075200ec114928927e601ba01dce17019600ea089c05d194a03247178069296211ec0028bdd1a562dbc91a8a7108ce092c7af40b180760ec4065405d80ba01a424294b080bb001402e91de80c300c47db405d8162122c002808f17ba0174717829914e2095c1378e170196255202ec2810162122c002808f00be2f7402e8a7104ae480413a8e17019607043ed81d680bb0a040588e3b091600140348e7700ba017c5ee866b0486451c03084bb1ce21e9c4028f73068a0c0c0658737130201fc3bf40b197ba001424580b108ce118419a91df00d2044c1158bd0822701a430040b197ba030c00280b10916023c0f980b50226090c1d582b48227477c00240b1811e08bc05880d10e224bba068c46708aa02cc8fe82e48163130c05840618e7204cc1a240058dc230bc0688e6b000a16c40348e7700ba018402f83b10bce38ec39c8345101e20cc2984089a0f205f2002c113011200140eec0310f3d00160348c2f10a6034473580050dc22f7423f848b27de0774376916283bb0eb486140898e6e00143708c2f10a6034473580891c3a095c02e8bdd1c96077470b826904e248020eec1c107623c6471d4089985e214c0688e6b022612143708069018600c40ee879f0e6e02220eec29d04464d448f540898dc230bc429829d000a088c0688e6b090a095c034805d17ba0ec471d8e4b08fe) (ReplayFast.packedGroup 6 0x46342798b0b244a0fcc4a58e991dee08443e3428b9b4e3b8c0c68e4a81bb477c06e837101fe025c9c3927520f250f403c84e9086a3e74247872d076e11b418e83550d3e0a2c148854d008e142c842840686e303748ef817905e6470a06ed1df0642037493a83b681bb0c840bc920d01ba0eda146c6af039909c62ad84c90d4105d604b80ff05fe1534887807906ee41e20b9c8a711623d8c3d5909706e10516a2a911916bd04062278271088e0e540fc4083837a0514041853c819f033c40040838a660ebc0dd81bd0766106420a840f0a46020c0b3816929a62c143a1810116f2157c0ae83c7102504060808445001904065b584350c5d020e0a281bd03761064291840f083a14cc1d783b30e861d1c0b981750106423408085230e860a342ee86ff06610a362078419267647fc5b584110d7d05fe333805b296504060a0866100b6144a041c1bd0a460ecc1d7874301060f9c080849682e70ebc0de856302e605fc1d985230a92154c2aa904b0e861d7c1f3828d0106125c02888128ac70ecc1d781bd0a4605cc20c85490ebe0a343a1840f01060f9c5c184968a9305fc1ea82968a6706f43c6852288871b1c0048968832f110c0cb427384e627fc1c189ec84273a9c6968d911d5a084c3fa446b8b121edc5b544498b2a29a2203c76508350c462358f3c84e30c442038270888723742248443183114c624182908a5f1ff417b83f28a2b078c2964089a3be0222280c1650bf913660db81bb00dd0d3e64b834f1405132e4088dae88a73bec78d81951cd1101e203845288cb0d8485544518cee15cc60e43299c6e0ca46f64407862215c451543c5899250ca18bd49300290c3e0bc846502f50a760af8296851f060472e8178842308443b342678a2e48e4012923081bb037414e8223040e47aa131c73f11720e0c32790091e7d08e635783a4842b00d450e41cd8f46077203ace131b02062c6544035806a073403a41d5870e0e041d441cd96ce073459e859d04d647349538ab30faa2bba0e6c26b072a47340ea8ab3070e07320eac45115dd07363aa82390d2a0b0433a8f430e1222bc26c82630fe61fe442186df0e3e075413389751d6a1ae40e683c480eb00d433a86af151a0ad4349807514920e5c3d79399156629dc1c387090b36077410a80878b46031a03ac035151a132c15a40358d5e0e7c3c88b530e5e00d415a831715660e1c68688a71f763d8c1d28a490fb24e0453b40358e5e0e7c3ae86af006a01d438a8349248a2e8c18d813920bd01d65598381070e140201ac2390d2a0b041cf879116a619d401a8607061e2acc03a81d504d6343445787f30ff2210c1338eb50d72503c31284070c3a21dc0f99029010e0a3a1e2c0870d46101a03ac39f006a0c3c55986af0b0a01d431287f10fe618743fb88af03e621bc7a1838f0a010c3e397924522921d741a4830f0e2a45c48ca83c503a624821e2c5850c4a4d449c083c4806b00d435783a515dd14061d283a8806b1404559803504d51406397839f1126404449044cb8d2607ba262c393210d10b63c783a4884316543b943a586ee0e9417c90ad0eba40f47ec8fa5293e0bfc335825302ae00a42168421076246145168533247647bc91c8223290a0832216d03d04a63f640ab83a50f220bfc014865f1f4a527c3ea875d23be4d3c83c8079260613541e98500884340f41298fd902ae0e943c882ff00523e94a4f9399084205a40b6816f076e0d441a984c523de48e421684d4898b0e9417f8fa505f21cbc19b8855098a0a5a210c42105f240f47d283a505fe3f640ab872f066e2154516835106a613141d98253005219ac3ea90ad23f2127c55293030301131612980290cd647e424f84c5116911c612984ca88433f640ab83a508420d4c82f44219fb2055c1d283b70276417a0f4c70d03d10d967168d8f031a3aba14ac56f002907b63428ba3124e248408881e703da108408fd3eb09710076012801d023e204a145c69f0a8a4a2c32e94b282e706ec0b941979b7e25e46db4173837a148c3c6817102e640941b285230e961e641d9920d02e205940b983b5075e40946bb81970dfe49020cbc5dd0ac62dac2228471088e0a54387819707261bbc5708adf0ade0a2a14acb25164215bc14a44719db23c8478d8ef31c0e313c75f86b30a290d962f28470834b15bc1b24019834a0062103c00f040d115ea2b801487df0fbc22b4513a586484c01286672881065e6668bd90d66065c2898c9103322ffa289c1a3033a35920cbcbd9199a1acc0cb85bc8a03122400944e789ce2cda0c4c189155a37da27fc5a1292d00c6018899889bb00c434e44d580621e8225fc0311d0912f60188cec897700c43ef448380621f12188c031062111fe0188a4c88f700c4520447580622aba236c0310d91119e018862c88b300c456c445580623362229c031224d113e0188a50888f00c427f4431806210c221cc0311409107e0189022883700c45044411806240b2206c03122ed1006018912087c300c482843df806227121e7c03113690f3601889b0879700c44c443c9806229e21e0c03115090ef60188a6c877300c451e43a980622c321d1c031170d0e860188af886fb00c454d435f806225021a5c03112790d160188b96868700c4580433580622dc2192c03117190c7e0188b68861b00c4531430780622b2a182c0311735)))) (q (q (q (ReplayFast.packedGroup 6 0x66e0dc854a82c30f0c086414986d20cfa071c6f901c504e62b785de823f0bc41a6411987261472048c687012100660d38018820f13941f740938126164206ec22d03bd030637982bc8173066c090409b8eb2299a01dc03b16c60e9401d8b6315da026c13480b90ade1e4414840b98136055405c8269009a229c7dd8f6324420db43ec838d0f221cb45ba40b984d202e41c2838315624a3c50d40b981720e9457640b996c600ee04d826901722bb4436803b052102e604d859b04d21f5492983771562286c9538a5e80771e6c5af87190136166c13488590726237c1318385048e2ac450d8581069200ea04fc68503ce047a04dc09b002a09a4271848f15624e6457680b92762091c33b809f073e0e745b188cd14bd02e6134859f0b520a445918b62813f4e64576848f1562138c9d8824726fe09a433b838305d21c2404f87352185027e2628b6281370054134809b0f362d7c3c8809f27322cec5b18a5f15da0e4c2ce911904c622e45588c4905e202b41ac8a1a813f1e44134879b16be2cec5b183950e3a16749b788b91e8a027c57687d524a62ac49538a1a813f1e445b18395211e09a44e78ac11562145450d409b852209a404d8ab129462d8c591811915d9026e59d87d50ec62bb41a482f10b2609a45b183930e421df445c8c4921f6286a043d3090bd100ee48f803a80bf0e5c04340438e0e137c3ab871d112216dc4238625212213da01cc58b09be1c7419b832f022e0ce427d912311c5009e32d827a802f27542dc8d430b763442000c017007205b4013857d0f3a1e3c1d683b5000216bc02040018086005c01c81770f321e7414886c30daa009c33f82d900be497c3b886f50df6000468d8a4280bf010c00b803902da0eb41da8576808700e41d6920d238604e449082f307d202e201cc027002e1b44361867f075a0ed401c82ff07ee010c0bc84691ebd010e01c87610d86009c33f83ad05fe0fdc3368253002e0b6417190df0daa05bc0ab847300520efca084039804e005c2be879d05221b0c36a878f0cfe0b641d683b5007249d402185970cce0dac000404385b2009c00b857d076a0eb417087990f1e0ec436a86c30f3a00e493a867f05c6412425e849f01ba140c0a4840a807315f40bc91df08b64bdc1b58576803b03fc08381d1065a0a9c91240178f321e7414886d507621e3c013867f05b20b8c1d683b50be64fac0608039235e16d400b817b0e6a00740b182ff097100e616c82e3004e19fc36a93eb01821e3c3cc83b50f3a17cc36183b1075a00e4215914d00ae0daca5287fc8073009c33f86d527d61e3c3cc83b50f3a17cc36183b105be0b641d6917906ea292c2bd8255039e124402f4027804e0eb401c82ff0ec21b5416f82d905c60ed486f80430d861b2c801817d02ae13441f585fa808700e41d680270f3a0a5c2d38160804f00e43cc879d004e1ddc1da939900d500e636a87990f3a0a44013877705be0b6417183ad076a00e470d9275008610c426a85f3002e0adc774847b0e6a1c5452a848f013e0daa021c2d9007249d436a879d05220b7c1da80431c1e005c2da4043a2160a5a01cc3ad076a010436a879d05220b7c17183b500720a5c208869f1c1e0dc40be80170d96010a01cc79d05be0b6417183ad076a1d7c36186cb24be400c26a817d0aa61c4c2bb4027804e00e43af858905b20b8c34f86d50d96026c28c4039804e162401c406b852e17ca01cc79d05be0b6417183b505220a5c70786d50d9600042da809b002d009e193879d0daa009c1da82df052e383c1d6878f052211d416c82e105c60dc400b82b700d61b1401c835a80870c4c80140279e921b2c17182d90ebe026c36183ad0f1e0a4423a83b5004e19b452585591ea1009e0ae815f0d960b7c36886d507620a443c782d9076a11bc12a946f0836009c02192e30c010dc616f83b5228e0dc2193c79d05b21e641d683b50522148c3c785f321260a5c3af86d5078a10c419380ea878b00ac88540a58522455c29883850e8102168158b40807300e41f283c50b4e029201cc0ff0d3e021401c85a70a2e46dc36685fb233a0f1a052c69f099224048ce88f5207a165a042c69f01fe00e48db86cd0942442c0528085078f0bfc2cb43718a4a05f2145cd090b860892093ccbb1b2e062c71b40df824e037a108c1d51d85081e29a857d09a907569728309015d04661ba815f023212da0e6c1431f5106d63578802824f075455940df88722aca06ec16f26b20a5a03ecf0b1ad501ee22f8ea480cf118c03340638d5e0772015c02b17ee1d7c3b08bbf287a0842015c02b0082025c86f925301be01ec17f8f3d05f22e7c3ea865f02ae031c01491f9077e22ac37692b68057010483c807900fa477c93a938717d6037414582111b623ac46228e551dfa00ac093825f076e0d54031943b260606042bc90b5008e0a42031c7d101f2081c0c087a3039a150c3578047036a018c3eb420785fa008c39a820710a9084614587d124ea4e1c8ef83b706920d543b28407176e347c24d8211004a03e40c081cd24ee4d8c90f87e10a12153a108d38724ea477c5db827720f201e404b943b260606042bc81cd216a0a449d081c70a9a424c568402ba30241e403d807d24ea4e1c04b91df1d62311477e802b042250ec2478d8b008e0a442bc85e8842339546d881270e2a0c0c01280f9020e) (ReplayFast.packedGroup 6 0xa491d91ef247217c203ed03d0cbe3e941bb876124be033400e838d085a113c7ec9387056e41e406182ff24a61f54073825305f201f49cc81570b5e00a485a810680fb477c1c6802b035206540d3861519de01f46b38d69041e0b2c3f4821681d30bac28885ae81cf07c494483b6819b1f549298fd902ce0ddc8da82f907660ed400e838d085a4e640db815702d20334073806309d6470423a80c702023ca41b440e7819a06dc7ec838d09921b02066c38d05fe40f47ec81572732197c1bb83b3003a10b42d78311054e12448f981e9036e4e64216801d071a0bfc81e82531fb2055c01485af086606ec1bb83eb11ea104c1d983110922310c15380e704d2088438181690faa05949298167076a09c408082251566073c1ca8ad313f22b241558aa72926053c457401d837a0af41048377071a010400e80cd270e0064929805f032d00761c6820900820ddc07484d7076e0e34104801906ee010426b82bd003a0bfc01592c9032a069c0ee8d69050a33ba074c79b24a6178c15e8497071a0824020801d06ee03fc90182f90a1a1f5417f815b042a12e4123401d857a0e3417f801d04120ddc21683b30762494c020815b01d20064a4e80ff06423e9431140e9871a0104039802b270e06540d381dd0d4a003c0ba8d6b058202a200ec1bd071a007417c9344803b0e3415e925306ee0edc205841d092e08241018be51fb206d400e80e90faa0e9c2f44215a04e0eda104c05f0411041e39a810710a908261c682ff06f63f640ab8029207a19ac7d282bd092e1f5492985d5037a0ddc0cb820504120fb424f81ffa3be07fa104c1bd071a0ddc15e879b24a60be47ec8197040a0d4481e865f05fe1f5442a86ed07ed08161c682ff06ee28dc1db4197a93a443c20e83b6831f0d541db416b8856493a04cc3a501320b642158473078a05ac128815707a600a20b5c57d0e8902464748445031e065a039c5a1086a1e6c98c82bd0af214b480b8f9d02b241cc37f86f700e606f4048949d240604842ff9339103a028c27f807920b608240ef90790cc60fcc1ad92150c0102460de8073202e16842bc90732632056421a8f9d00321bdc37f85ff0662491410281fe80e7405c37b86ff0de216842bc9319086a3e74296879b057a06f41d683ab073a077c039816b241a480c0c080a301222a920b5c5a1202e15e437b86ff0a5a183c1998227041205ac0c091df0d7a02bc97292071d8505ae80b86f70de215e415e93190f3616843af816b01f609dc05184ff270e0d6c59392e50e9a1ce410a40738452089c03944d7a4ea0062158cb5307460b4c15880ab060d135630580148127024c0b4859089a34e24135879116a600542b78b3d0ce208e43b18483114e3eec910815515dd090634885eb02aa19cc21184ad2182217441c88431fca5004a14940f0d6a08f412086290ff50ffe18a876c83274b7c276818f0326302a00cc01907fd133e6708dc31cd9120e18a876886570a4414a848283eb04fc38a81f50656484a265c589217a2daa084d20f02111326063910e835319943358699093500660d48018897f159427e411b82362f3200cc01918d6064c6b8447b8e8611ec38043ff897e0ffa262c58900d2065459c44c3941a1acc64941e583ca12e222bc45704d5130647d860d0d66052225fc8d71fad0bc68c0839d05e112f69c48e1080671a443138032894b1c14383837c874f4b340c0432f9982398c197434d98860d34a6743698996205c67481a31b950cbe8d58d6e835300640ca81a918c1093e2c785d9119d064603a8191031a318a077c0ef09ea16fc52e40c1873e1cb43e886a90e5e1d747929483041612541f683b1074e17fc19780c1049e294a070c4a5270e126a01dc369017a0c4c00083b701c206dc01d4055925a1a1c02a80e1859e0edc0709102896f0e7428f428f81660a3a22dc24308b50276455847d013a42fa178c2f12025128e7a485a702ba175a250d1a9238211ba013c243004d09c616c84c100c5077635781dc828b1abc0a2403b84e200ea000c0010075034635780d088e711cc01d40918d5e024224bc6af0ba111ee35784be88eb406c01d42a18d5e0a82237cfe9007511b6251803a88b7399c01d444f8d5e11b2224cd510075111e6ed803a88731abc2e7405780ae00ea213c6af175d1076357918488171abc89d43f78d5e4b021f7c4d700750fa6896803a87cb4d8c01d43c78f1e00ea1e2d35f00750f0e954803a874b498c01d4379a4ee00ea1bac6af22950dc635791d886db46ec01d436b910200ea1b4d01f00750d6e357864286b318ec01d434d8c6a00ea19fc79900750cde367803a864f1a7c01d43138d0200ea172c67d00750b8e35782e485c3133c01d42df899200ea16cc4c300750af63ce803a856f1b5c01d426984061882131c0151442003411985710545091e282824700be362a123c9a50f460a720e7c737039e00041db84270e6e073c00083b7036e098c5228455044a3f6417c90ad113a136c1234263a6060de408a42479e76197c3c4832d054e3f2a116c3eb0a4107760ee822d048e09562ca8290848f166c7c98014845b0e9453241dd874a08b45378593150207749f48a7a83bb166c0ee422d82664fa422441df88561304459924f23be12843528b9125b107762cc8a6e839f0e940ee41b98522103402c85bf1a121bf20b0c16119fd)) (q (ReplayFast.packedGroup 6 0x57c0ad80fb040e0cfc2ae847b0aae0eb4892874b00f24c4c0e480a905220b1c2e18d248153039c14880a9049901e6018833f0f3601e2071c0310f361e3404885af086a02ec93d8f67224a0cfc041874b098223ec17190b300f102ee018879b01223d9c89280830e961cdc07381cd0176007c0a4811b043e2fa419740bb867e020c3a583ad0176049c26182d081770eb4041874b0176086c10f8cb68177020c1d68863024a124c1ec879b00b61e342d78589067e1d2c39b8527000e32b46ac8cb70aae15740ac815d196611ec0718b91017633cc6c68d6b0612170c7f840bb807e09fc6938d2917de0e2c5f94007875a218c0928007017609fc5f78bab03161acc62e40bb9a4a330c0c58538800f2ffc05d800713d102ee68086b319f5001e1c68309068e201440387bf0f861ed48f1893f000e03cc07a80bb05820a0c543838907a20dcc55f8815109213e2048c0310f363d9c892833f01061d2c39b80e70122006424e92e50e9a0eb40e6821f0d7a3b0c09280af0d6609fc5e38c5318e10246018879b1ece0cfc041874b01220eb43de8197873a41e2048c0830732039c04380898b4a0cb2043c08301ce0eda018c523057a017c29185e30bb6174c65880731b1600c404881df001a10dc0448087179502461ce8090806302441ce85230bc6174c04883ad19621e44039803117d6176c1c685b11b16357c07381df001a03943398693028a22f4421819706062484493872b1852184c5749464832f14d48ef849d010e3b0c0e681d5049902462918d8b01ce020c0cb80910ba60062048c07300be066465c809720f20244207852e81231ab42e985db0bc6126c8308dc1001a02449cd80b48333174c1cc41978a46020c90185d3008106565fb818d1779061648f815d087505d621a875f008215dc0bd8179093215f4695914682b701cc29187290ebe039c0fa892708960bc2073c0e7057a479a073ce1101ce0d5414640e786aa039a0a3c07315fd039e0a391c5250a039c2a084150a46174c62340e7828e0d543a783b31c22148c94285d30692017c03983b107560034020920302ea056c21b80e682eb308c22988090d660d920adc00d0672149c21b80e508ae1c649e6845921ad055e86387a4829f1c34a1f413b8d1a0a3a083c58f009b05542b785d90099040643694bc81cf01cc01840e580ee0c7a066c6e71fc901dea51839f001a4e243c880cd095a0f84708867300ee19342118343066a1f443c6876304d60a7c29482e90e0e221c1929109018218941e4933f071e120477c4077801a4e243c880cd095a0f8470886730fa201dc1a183350f1a1d8c135829f0a520ba438380e501820c94348888681cb16241e48695071e08f477c8a59091221ec32b8ccf10d2403c2e6818514e901de3c6856d04d601dc3b183a1054a090480082e9055e2184060900f21a60ef2066c3e106020b4c1d184df0846143c3c6876310b609ac15883070e0e030417487230609010e1748042818f0f9c4e9853c80d301a40c68d9a818737d46d181991dc102e625e806280e314ac0388dc4816319a41248245073502a614585ec8133000415b407d9de23b5c6e487f51a9101e614884ad001901d622a82c10819017e7ec805f00ea0ec403c407580be0e5c03e82bd05fe1f5492981bd01ce055c1bd8029207a197c7d282f9213a4e640a5801d085a0edc24b80990baa174c08380a9065e183403a85fb04b60fb424682628153125c0ff4099803200ac0d491df07d607e4054407d82ae4e6402f86c1072e00742168063000202640b281b700fa0ecc23585af1dc6350475892071d990266216805f0d82018c0008157072e0dec17f8029207a197c7d282f9213a4e641db8099003200ac34c854d08d502662d78107089241d203cc397065a088c3c4405f81fe01e402f813b29a601f60b28167076a0e5c0de939906f606ec81e816905fe00a40d5866b072e0bfc17c909d0faa494c00e807d05720b24037854509d6080c8e094cf03f21cc420689fb156501f61f588f480bf01f41cb82f924a6427402f80e880fb03fc1cb82f924a60ddc04c82ff207a03a433582530e6a06ac01482b900fa2a9407284710592085203ec39705fe03fc81e82530052494c04c837701d206ac03e8432813302c41bb839724a603a4063839724a603a481e866b0cbe3e940b7842d0ec2145c24f925f053a113c04c40b186ee0e5c929876106f640f417f8fa501d219ac0d580b10a2e127c38991df030102c61cb80c680f3494c3ea887f23820d541cb82f9003a1d8484e82ff207a3e9412991c30e6201e41da816703f227aa00ec761071a0ddc066925305f20bfc7ec903d1f4a094c00e86c110fe01e6394835501fe03a410a811d035602e411f401da07a094c3358fa51fb20e3417f82f9019a00741bb842d00f202c400c820506a60d449cc81570b5e00a41f58107093e018c1f740b181620e3417f903d04a63f6407f8029077e030a058c38d06ee03349298fd901d20bfc07f903d04a602c2074c197293a03a2061d03d00f2030c93940e980020eda03ec76100f9030e1c682ff207a094c7ec80ff005201e43358fa524a6033400e842d0ec203a49cc85af07d6127c219868900fb1c4c0c0845d053901e681e82530cd6197c7d28fd9071a0bfc17c80cd003a0ddc216876124be41e49c3844f00f20adc03e80ff02ea) (ReplayFast.packedGroup 6 0x1c06d8489092a50ec07680f9025600940058d6f19ee36846d180d50b8a0422005c18d1a1639147218e471cc203bc27a8e49228621340b787c10f8e12b425a8c2510561eec00583dc804b367c76f8ee11dba34d407b84050f99008e3c687910171006601187870046007c3c687830b5a38442d584d1076606ec0db82390eba00947628ee100322e84906910f24263ca469c8df5092208640ce8e8d198a47042fb8819232d00661da8eab07663b1410d81bd0032030c244809702ce05940b491b51dce1704776827b0d6606e406e807c804b06f414885310656504c3a08155049d008e1d787d0803f0e7c39687632946007c9c48023004a1ddc11c80e50f220c0486a878d0561009611c80232712007c118801504ba1ddc11c80e50d1a4354708875d0f1a134435483db073e1cbc126871d0a52137c0aa83e10e0e0ba4055809b00ba0f0444b804311c62f1419c8cb90b2e204a011c0230f1a1342011c79127120a440118383004a164c2c78ab8804b1cdc33880150ade055424188a71f76066a011c7370ce208e401180150ade120c45881fb04722b92011c5930b1e2bd200fd389047200b4020878d01be007c294802b00c200c479480250046040c0fe8465097501860338031847200b4020878d01be14a401581170e3a48342c994a309763fbc0188847029603fc7e2938f0ad64752020c23900c100ae11c8061047200ac3c680de80570e7c0158239058d00ae7088067021a12fc04b8239005a164c38e85b10eba1cbc01585ab097632e48a288130e060ce447188a10082212a015d2f90055019e11c802d037a119c3c680df0a521c74033837d04de12941d783b30b260ed40d7877701ca38443ae872f00d212ec03b8117241a46247f786f309222124420889d10d6225c18585cd0d663e1a03bc26f054e0cc4196831b05f6470402c86850aea1812033c067049901a6217857d24960cc419686ff23823d540b3805880cf0e041194041847200e623384bb0ade10341188381049900c611c879108ce384400f87370eba0e7c02080310f061e1401c817b091248340b040398e6e00c4233857d0976029422c810d241a05e48ef916b05320aa41db831d007200b6016825c80630294075401f847201dc018802d003e0182018c239294612ec01880618f22119a018c00d047201dc3829493114e3eec45788430b62251ca0383f0803f007c45887ab001a08e403b8573095a4412016c273070e0e1454a401f84720034865807680333b846d181a31989001e2d782390f0e000c25f878d09a2001c14885310e82504c0ec89de800f0cbc25f878d04721dd40524005944221644fe400380621d1c3cd8003027e050429e866102fd000e018879b1ece0cfc3c680830e961d0c39b80e7000e0dd420c853d0246050c001801f005a01e40448dad000a16bc244815d0236052410f801918c235d41fe8e23018a305423087d28033087c08d827f065d00160448dad0e6e006458580051cca39dc1fe851a803301e400c938721aa025c2458b6b0ebe15f41fd824b14e20602016c01f08320cfc3c6879b01061d2c39b83ad01523e2c0438061015e1af4761821117aa00b413f83471afa31844058b6b01923fcc2be8403030211842734061861e0eb49c390d5017606042be806716d62f7200fc78d0f36020c3a38743179e007c054830f25ca38ec245938700c211ac09d8090803f007c26284891c75000e018879b000e106429e81431ece0cfc1ba808301ce000c067801f098a122403440cf8f1a1e6c04180a9061e32f49c390d500c2060412c86fb09962f9a030c57d00ce2dac5f3400380621e6c00384190a7a050c0918f67067e0dd43c680830e961cdc0738061075a0c3c054808700064e1c14082ad21aa02ec0c0857d00ce2dac5d68be317c22ef45f6825f088502ee156837104b21bec2658be317c22ed45de8e5b17d9000e10f843d015e1af46648211005a034c1a3880720521f0c067810b0326000c2308d310806139a054c083061e1e343cd87470e8616bc02d84870aae0d8c0ae813b030229c41ce81be810f0c3c1d6874d270e0ab486a808716d61d7c2be809184b20602043c2131b9e353477a8e5b1d450186003803101061d2c03081491a06122467c40618106001c03c805f00621e6c20c853d02863d9c19f8375085644943c6874b0e8e1d0c39b80e7010e01842d7805b090e12240c2813b1302046c4a2819080c3022403c801909ae122c2d2861f01220dc406886fb0ebe2eec265806117f218245f04091830215f42318e5d16d60652044c4850902006203ccc650731001e03c808301ce14fc03c808301ce02441db800700f2039c044409180f20244018879b00b61e342d78083146605d48c087ea80f3024400380310f361e342d7805b010601e4054815b0fd502a60bc839d23bd01e600380310f363d9c0cb400780621e6c3c680910b5e016c2c4833f01061d2c3a387430e6e039c29380bb0f92038c1d6886300f2133c093821f02b603ec5d58e2307fa001c75940798106038c1d688630062024405d87c9067e1d2c03c8d590d66329c5e983f901ce020c50883ad1ab2086c018879b00b61e342d787470e861cdc0ad8e2301f621c203cc08301c60eb4018879b0f1a02442d7833f0e96155c03c8cb30d6618c203cc0e300621e6c041878d012216bc3a1805b0e8e))) (q (q (ReplayFast.packedGroup 6 0xd401f8063000a002c032807d1176208445e88430ce2020602f8281037a04141ce82931f9a1cf203ec07d2799019601a800b00be0014349803f0ce2018c50e81ef00ca037c80688af114e210c796900b001e2cf41c68073017e360c57f4065800a00fc3498a1d03de514c00540358016017c0028693007e1c1418a888904f207bc50e400b807e002c3828315006a4a3c50e400b807e00140058395001e22e43d493df00c601cc0328007062e0032032c03f000a002c1ca800f11721ea4031808100ca00ce019800c810300fc0058005072a003c45c87a9201a017c163400b800a00fc03f800f11721ea49ef805f001501fe00e83931491002e0028693007e29240f789e3251e001c005800c80fb01cc09940798d262ba4315877a806701cc18b400f800a1a4c03194551f5a43a4805859b167a01cc0078478800b01dc002803f00664a3c49081d30e0a01e403380e3063101e602f8060806700fc02f80050ce201a402a938d00c1002e01f806300e60202002c05f007e19c403181bd073a01dc3828005272243541678027001a0edc24b81f306720d24190907d01222bac1c180db02964224039809b0ae218640d38da4800b00fc031805f00ee1c141408005001a01fc060900d115e22b4453887510423d8c052800b017601e4047808500fa1c6c313803316624c7444584b1095604dc19d9070810b01cc7e78089206e021a005c00d00fe1c1402f80c1201a22bc43a88a71ec602940428095014608ec075815500163e7a051c0731f9e02ac81b80b8810b0034382805f018240344578875114e3d8c05288ad10420e740de85b10bd61c6c348862700662cc498e888b094e0afc161852701460acc2f08589228e035403985a3010a02aa06ac4b1280210fc2208c2d298e5192052c05f018207cc105932100fa02560488aeb21620554039809a80ff1c141ce805f06922484a2281d3057e019c18c8060800b00fc0318065062a0194039801500be030480688a71ec6001403090ef00d101962c081ec807f025c031805f00ca0ea41c9807f014a051401f88b9056a3d1404a815514ea03369478ab2814b166c04a403f80fe43540068065014a00fc22b40a580be01941d4806312220256039834480ff017c03283a9072603543498063077219d411d803f068a166c42c814501be22f445c8f45019a07b4006403f80e6018a01ec03f007a06b2032c06300e6005404a845900c601ec1c9806500e643a445c8f450e3209340aa859b0726018c82e8a750caa029403f90a680cb025403d806500c606f414d870705d2039c039827481cf0e4c87488b91e8a22ec41088bd10861a4c8698895050e08dc324839d200e4e4c136409580ca4a3c119407b80be08c2032c05f00c619d404a838d07260e54082807b279a22f445d88430526503415f8821288e019203dc59b00f5019616282bf00c616c404a839500be0e4c08284a50e321cec293837d0e7a0cf419d835f069611fc1c681bd094e101403280a30fda16249e688bd117621d43d980e701df520c57540e78d261d5499084f1038607da04ad0e9117a210c33a825700be018c0de809501ce0c341a480ad073a0edc1b7826081db0a7c2708342812b43a445e88430ff219d41608eb510de4b6c0f9809481d701cc00a40958c4a025413040e982320f2453a829e81cf09ac04b8231049a4ef411940a580be0c34894800d01030c5418b88a71e5a02045c08054810329dc052876521d101fe0de82cf000e00343cd839d2722115c15e8027076e4c1426e407b80e60d0a003c56b000e01fc0f58128800f02cc2b5807b0102001c0c080f902f9001e34680b3000d02060db810f030101ee059856b00f60ed40be818105ba0004894928f0d1a14d48e181150a0a00dc040806301ce109c1c8943f07a617d422f886481cf1a347ea93eb03c901ee34680b30ad6347ca45807a800f06ec1da806f2626347c1734005800e0012072c00707c5038e003890a81bb001c13840d9800e113a06ac0070519018e0038062810b001c04240d3800e101a068c00728e101ae003806a819f001c28040c9800e17ca062c007212500de00380368187001c5b940c1800e106a05dc00711d902e60038afa816b001c55f40af800e16ba055c007160502a60038ac8814b001c53d409b800e2e3a04bc007063d02460038ad2811f001c4fc4089800e28c2043c007145101f60038a3a80f3001c4784077800e2d9a034c007156d019e0038a2080c3001c579405d800e2d0202ac00714c9012e3af86f10dee138c9094043800e0e742274041800e000c01b402b8e520d540154031891e007a015c39d00a900960f382f51911008e1ae9064803f1ca45d18111124e0d240018121106a0bc200cc75f0e521c3427187ad295e484417e84a280171ba487f4007878e1e443c68023003e08e4a5085ad0f0e16ac2688007004a3b82003d4a10b5a08e400f801900461e443c385ab000e4834354875d001600ac88780ff1972165c040938f087224041f980c101d21a34218402b801652842d68239003e006401187910f0e16ac3c684d101d600961488531282604e43a0400b803e008c00c94a10b5a08e43c887870b561e34003920d025a122424a943d02f205ec06c808f23be002c05a8291087a11a4025819f030e390c7238e410e8205343e5400b80320b3c1178928800f) (ReplayFast.packedGroup 6 0x9400285b10afa002400e8b2303de00cc4f5401d80121a4c01780110032000c00285b1003a402c45c87a9004a15f41b189fd1e862a4c019c041075e055a012d0d5003e00d200ec36315ca00741c98034803b2b940f78a1280330034004802f0ae600440028025003a16541c980030afe210c8c98ae50c4a00646c24025807200bc25680090ae61a4c0028033004a0024017888511061ea479690530db23eba01cc02f095a00240088671000a0e3400185951d8203f445c86250f52414c00cc7031f31004600880150072006400240398036002401793b5001a15cc34980050b2a15fc9db8843004b19140c7401f872a01fa00dc0110029002600880150012000c01780250d26006c01a801f001900de2d885cd0b8e06bc2b58036806b16c42be8007216600dc2538033835e108200fc0050012000c00f802f004a3b0445e88432326189499791830ebe023200dc009000600bc0128ec1117a210c43a8839003e16542d88693000a1cdc21a801b0c4a4cbc8c18033001a12b4a07821d006a0c0c38a8ba11ea61d4402780cf0e4a00dc2b4856b089a2aec2108409036600e4698944f07bd00e61948489142100d601786930b2a08cc12684e100f500ce00280090006007c00d862523064cbc01785b1086a1d7c2be93b121560564067815d00663d4c243932d13021c340f0401b800a002401785b1000610d43af80251d8222f4421801f0b2a464c006857d00364cbc8c193b121560564067815d1ea600cc253848701fa19bc336870d03c246a499640338066059c0b5401b805e009476088bd1086464c006857d003500ce2d8803680370024001802f0b6200141ea864109b200da004c05f000a1c9c01780251d8222e47a288bd0ff216540088693006600d421593b50012192433a803904ea0a7c38683d5125a4354059800720ba13641e4814b02f2470c00d82bf0d623f845db8abb0cd2092430b8527045a13ca00dcb93016e006c6ac4009806a4ed401780251d8222f442180110d2600f4253803f0d6e0afc031800904ea02cc34689bf26b100260318693005e009476088bd108600fc35b803d006a4ed421e803309de21d400880051d6a0b0c00486330649002611d8b95111e3cc41dd9217105a20c421487ed001207da031c693005e009476088bd108600fc35b82bf007a129c01a93b5085600cc45c8f4510ea007c2ca8011000a274c1928b95111e0f640f9806304ea03b475a8715079250fc3568d230a6e126c05e8507023d018e5ca85eb087a13bc86a80b3000e3f841e48bb70cd2500c30b83bb06ce485c074882d02a210a201fc02f007a12cc25a84a7006a4ed401980251d8222fc3d588b91e8a22f43fc801f0b2a004434980050c4a1acc4e983250bd618a40a7932d0a4e00fc13a90d5000e008c1e480e9284e172201fc1d3079e0f3421e87f30b2a1d5411d80ed04ca247c04f808b0ad6029c2e487b903621ec201ec035276a00bc0128ec1117e1eac45e8843003e16542d88693000a1ae407e82bf0c4a053c29385cd0b8e06bc003804300e900e633a8649000a1c9c38a8039004609d201cd17922f64c4201ac005003e00bc0128ec1117a210c00691930c4a12b42ca85b1006a104455d8527029d00d6006802f004a3b0445e884323261a4ca07821d057e12b427788bf0f9e20e42ca80050e6e4edc7a48f4b0b4e052c2b5816f007a113455d84210dc2102409a8850806700bc0128ec1117a210c00f80110d2600141a193b5001a503c15f93b700320eda012c01d072608c200fc3550009004602f80110462014c1488119003e15b4006401f872605542cd87810f9e00f476088b91e8a216408c80070ad640142d8800506aa017c0088547045600e42068921123e19d426686e905da0bbc2a88425100a007c07e84a7013d007e4938ba30e2a0c0c002872906aa1cdc3128f990006031c13082f10c522804283834117cd00462cd8005006a272c45c87a9004a017c0198053052215bc008801f15250096012802f80a60a42012c00506aa00cc02f87270b3600d44e588b90f523f1445e88430ff20e541408ad7001a19c4349856f054600449ef86db0d0a0f5454982db1746249c0ed8023004a13644fe81d705823ad44378aeb05e2134c10689130c4a18241d6802f04ce389a01ac59b15ae0034002803f073a014c34283d5006a0b6c49384d902a60362029c79b000900d62cd8ad7001a00d47fe88b90f5200fc86a805f1f8a00143cd82c7098e0a4201fc03300be292201ac59b15ae0034002805f06aa1ca40198aeb14920e741058f250d4e3f741f68a53013a0282019c00510da003e3cd82908017001c006400580c600fc002800b00be019486a800d170200cc0a3803300ca001401f8393001e22e439f80cc8067001401f800b00ca43540068b81006a1a4c33880630e3200cc1c98053001e22f445d884310424a3c0de839d27224e4c0398ac2806743540198671115e22b44218821010101960058005007e19c4031806500f201f402f8281020a2e8c1a4839d015a0bcca228aeb03e60afc4478845052501f603c8065006a002c0028693007e19c403181bd03de0e4c007839d015a22f445d884310424e4c50c4079800a019438c803500161a4c01f867100c601f445e88bb1086208404281ef0726014c03c88c91196044c35a82930e7a222c06b9020810b)) (q (ReplayFast.packedGroup 6 0xcfc00380150ad6032200ac003067e017c00a82c707fd0056001833f0026007402f800700020a4445388b11e5a1eac2e384a7002a42043be8ffd07260f94575401580260a4400e88b10f5617244538f6300be008a009c003000e0cfc14880c52102017c3a08531003a005c1c9928f0efa411c8ab40058006017c003833f052200140098531018a1d0443694130051004e0018013000e001405783b3075e007419f852300023bbc76a8ebd1b8e1aec10d87f502ca351a009c003000e001405783b3036e007419f852300022e8488791c3002e38147778ed51d7a03c46a3400587660ebc0db80050dfe0082002c003000e009c21a83af036e06bc00e805f067e0004148804f1746005c002910f249242ac2b5800d0b9221a443387a91e5a004c04b801b1ffa007c1c980ee800b000c21a804f1746005c1d983af035e007402f833f052200142b5857d0b92003443488670f523cb4009809700363ff400f839305ee2baa002c00307660ebc1968007004e10d40278ba3002e06ec19f852300be000414891ed02ce00140ae800d005e122424a9079027a005400c8201005a016426c802b07ea3b4c6258ebb1b7601c431e402f80060ecc1d7832d1746005c003833f0a460004018847d05f600cc8e08059005d00ce00183b3075e0cb40dd81b70002116c1b582bb23f20d3499f90108063000c1d983af065a2e8c00b833f000e148c00083310e6600c40178313002a0aec13e403184ae227402c40178006017c003833f0522005c37e402f80060ebc19f80070a460a448ab83d7005700342b98232804f06dc1d783b30ac2024c010c04b248d007612a8291000e164c02e401380060cfc00940178006001c19f801705210066001800123821284159846f09120db200bc531018a2c8c3a0401580060c4c000802704863e0401d4013862a410a005c003067e004a003c003000e3d2c7a4816d02ba169c9db8435276a0c9c3af833f00020a4400583ab073a03841f5921d003a11f4172866d0396071c4f88601238e0cdc28580450092481c00b400b80061cd40038f4902b20c9c9da8b850b4e4edc21a9383002a1d7c19f800105220edc1a9835105ca002c336854500de466c1708433159a011c285845f01a500562478007802a001c0108291023201ec0018019000e0084148811900561c642ca805f00021c14411882113fa19e487a8ffb114e007c79684b7020100661488021000e046400c805f251e2a4a00cc05f000e008414881190462000c00c80210522165402f833f006204047d8802e8063000c148802100320cfc9c8801f12ba00be009800c8033001c01082910232017c00c89fd000e00ac01087190522165402f8387254e14ec52486972279006600380210522046403d400780560084148805f002a15bc2b6800d000e00640178291081a315c118401980060a442b6800d0ad60004490801900ad00be14880150ade0932010c01500be018404b82910b1e01341c180690522025c2c7804d02aa15bc02f8349123e03440018ba312421cd402f8001062602c40f1802107d2058c0d5829717920a22015c003067e01dc014c0150006017c19f8291005221b4577402980060cfc135401381ba000c00083e9016611b44df8012804b0a442b99111114e3cb45b68ae523720a4200dc0971ffa1df44e59119059a1c8420f40198bea111a007c4a706f1002e00182e5064e0b7c1ac8098800b000c2be93b500e60f140b380c8800700140018096800b0064002879b052215bc007800b0006163c02f80d100aa3cbc030401980be005400c803100090066001801b003201a200dc00300c1006600580030182039480688a71ec6003c9e58054801f017c00580030032030433880050036003c012879b052201042b5857d0ede02bc4538f630186008c7254025801e006c02f800b000600640608671001a014c1488573095a1dbc45388b11ec61eac012868b005200ac0a5802f0b26008c2e5402f8182021c05c90b1016900ae0c48489069d00a609084e91542010a012c0530522017c005800300320304338800d0ae61dbc4538f63095a006c0118e44801f0014007801b0b6200a4012829500060064072802b057e0eb416a83b1000a04c402f800b00060064060900d115e210c393870d029e189431f90f31f7201bc006868f023a1a1498781d1019500ae2d8801b008500a616b8042804b000c00c939d09c6001402f800b01821d7c072900d115e20e42d886710d5a4ed47a485a7001a05640ae84ad054210cc11a8028804703040338061298e01a200dc1af037a06dc0dd82910766006c9db805f0006018402f800b00060064060829501ca40344538f630ce2001408380a901120ba485891910476068426a8173095a149c006814f07aa1904037401b875e000c04181bd052206ec0db805f001600140338061034a1c3400a875f0e523e648c4863f00d9006600c83ad003600143cd829100be002c001806700c20694341401d86c23d2200cc39d000a45545d1800506ba0edc0db81bb00361c540b881650032105ca1f82010261006602884330031006e0ab8004803300141ae891f06fe00a40e28c888023017c00c400b8016001c004800d052215c4075400b8016004402f8003003301a40308a7d00a9004601580048017008c00240098ae6002a001c01b0d2600bc00880190006) (ReplayFast.packedGroup 4 0xc15e80030016001419f80070012032400e8ba3241a004c291816d06ae02bc2be800d00020d241db838d251e017c1358a1d00ee2bbc1c280248017000c0048007003a2e8c9068013000a0cfc29180c902da0d5c02d80af0aa6291c38b91950afa00341a4832300020edc1c6856b06060a44005877d117a22e445f88750f521eac86580370b9208ac1e58261095e12a4512906723e1002e0018005067e001c00480c9003a2e8c90680130a4605b41ab80af0afa00340bb928f00be0004148809700ce034409784510306368a004c009049a000c005833f0012004400380972102004c00e852300be0004148801504620c3400b8b7f117622fc41087ab0e7600dc3128327001d005e04b8231061a11dc119400b80120934001833f00120044005801580060cfc004826a80231164135400b8006017c11882e9000e097404b8291001610043af84350786315c119400b8006001c19f80972102007400086370382098444b84b68013000c0098005003a001c19f800105220c5400a80090192002c3af857d0022003484088230cee410c41090f9114e0e3479683b70ef20ce434d9139002e10d41e1401780060cfc530400b8006001419f8007001601aa008c003002a116c14880150012004200ac003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27526 : (runProg 6 (evenMask 217) (s27526,get4 s27526 0) p27526).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h42 h64 h78 h91 h94 h96 h103 h106 h114 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s27526 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3550,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z948 91),Z5107,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1833 4),Z6676,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u114 (R Z2609 u113 113) 114),Z7368,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨(R u68 Z172 68),Z3823,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1129,Z5297,Z1129,Z1129⟩,⟨(R u103 Z2008 103),(R Z6922 u94 94),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2783 117),Z7509,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4226,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),Z5564,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2219,Z7051,Z2219,Z2219⟩,⟨(R u121 (R Z2945 u113 113) 121),Z7787,(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z4578 u42 42) u106 106),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1505,Z5814,Z1505,Z1505⟩,⟨(R u78 Z2389 78),Z7206,(R u78 Z2389 78),(R u78 Z2389 78)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z999 68),(R (R Z5156 u42 42) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1871,Z6779,Z1871,Z1871⟩,⟨(R Z2663 u113 113),Z7423,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨Z225,Z3863,Z225,Z225⟩,⟨Z1163,Z5355,Z1163,Z1163⟩,⟨(R u103 Z2027 103),Z6941,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2836 117),Z7624,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z541 u79 79),Z4294,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1375 91),Z5683,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2239,Z7091,Z2239,Z2239⟩,⟨(R u57 Z3011 57),Z7849,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z721 15),Z4614,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u96 Z1588 96),Z5852,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u103 Z2429 103),(R Z7251 u94 94),(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3317⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3692,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1043 53),Z5194,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1928,(R Z6843 u94 94),Z1928,Z1928⟩,⟨(R u114 Z2707 114),(R Z7445 u94 94),(R u114 Z2707 114),(R u114 Z2707 114)⟩⟩,⟨⟨(R Z328 u79 79),Z3886,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1186,Z5390,Z1186,Z1186⟩,⟨(R u103 Z2058 103),(R Z6992 u94 94),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u128 Z2893 128),(R Z7688 u94 94),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u68 Z586 68),Z4415,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1416 u27 27) u32 32),(R (R Z5760 u42 42) u106 106),(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨(R Z2292 u106 106),Z7142,(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R u128 Z3083 128)⟩,⟨⟨(R u1 Z814 1),Z4668,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),Z6260,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2467,Z7280,Z2467,Z2467⟩,Z3412⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3741,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1093,(R (R Z5274 u42 42) u106 106),Z1093,Z1093⟩,⟨Z1963,Z6902,Z1963,Z1963⟩,⟨(R u117 Z2743 117),Z7468,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4174,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1226 96),Z5525,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2105 u42 42),Z7025,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u57 Z2921 57),(R Z7736 u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z645,Z4499,Z645,Z645⟩,⟨Z1436,(R (R Z5784 u42 42) u106 106),Z1436,Z1436⟩,⟨Z2342,Z7184,Z2342,Z2342⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u114 Z894 114),Z5061,(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R Z1790 u39 39),Z6440,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u128 Z2496 128),Z7303,(R u128 Z2496 128),(R u128 Z2496 128)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3583,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u91 Z958 91),Z5114,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1838 4),Z6704,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2623,Z7395,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z180 1),Z3829,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1137,Z5309,Z1137,Z1137⟩,⟨(R u103 Z2012 103),Z6926,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2787 117),(R Z7522 u94 94),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4240,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1300,Z5582,Z1300,Z1300⟩,⟨Z2223,Z7071,Z2223,Z2223⟩,⟨(R u57 Z2953 57),Z7792,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z4583 u42 42) u106 106),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5822,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2401,(R Z7228 u94 94),Z2401,Z2401⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1008 68),Z5164,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1893 u39 39),Z6787,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2673,Z7428,Z2673,Z2673⟩⟩,⟨⟨(R Z254 u14 14),Z3874,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1167,(R (R Z5373 u42 42) u106 106),Z1167,Z1167⟩,⟨Z2041,Z6950,Z2041,Z2041⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7643 u94 94),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4306,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1384 91),Z5692,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2248,Z7112,Z2248,Z2248⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u15 Z725 15),Z4632,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u96 Z1637 96),Z5871,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2439,(R Z7255 u94 94),Z2439,Z2439⟩,Z3331⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3719,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z5225 u42 42) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1942,Z6871,Z1942,Z1942⟩,⟨(R u53 Z2725 53),(R Z7449 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4125,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1205,Z5396,Z1205,Z1205⟩,⟨(R u103 Z2062 103),(R Z6998 u94 94),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u128 Z2899 128),(R Z7694 u94 94),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z595,(R (R Z4473 u42 42) u106 106),Z595,Z595⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R Z5765 u42 42) u106 106),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2316,Z7165,Z2316,Z2316⟩,Z3092⟩,⟨⟨(R u65 Z845 65),Z4710,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,Z6280,Z1712,Z1712⟩,⟨(R Z2477 u64 64),Z7285,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3418⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3759,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1103,Z5278,Z1103,Z1103⟩,⟨Z1968,(R Z6907 u94 94),Z1968,Z1968⟩,⟨(R u117 Z2750 117),Z7475,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4182,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1242 57),(R (R Z5544 u42 42) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2126 121),Z7031,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2928 57),(R Z7755 u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z682 78),Z4506,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1450,(R (R Z5788 u42 42) u106 106),Z1450,Z1450⟩,⟨Z2347,Z7189,Z2347,Z2347⟩,(R Z3179 u64 64)⟩,⟨⟨Z901,Z5076,Z901,Z901⟩,⟨Z1799,(R Z6548 u94 94),Z1799,Z1799⟩,⟨Z2502,Z7338,Z2502,Z2502⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z976 4),Z5136,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1854 68),Z6728,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2639,(R Z7401 u94 94),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z206 65),Z3835,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1153,Z5328,Z1153,Z1153⟩,⟨(R u103 Z2018 103),Z6930,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2807 53),(R Z7528 u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z472 78),Z4258,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1328,(R (R Z5663 u42 42) u106 106),Z1328,Z1328⟩,⟨Z2228,Z7076,Z2228,Z2228⟩,⟨(R u121 (R u114 Z2977 114) 121),Z7812,(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4588 u42 42) u106 106),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1568,Z5832,Z1568,Z1568⟩,⟨Z2407,Z7235,Z2407,Z2407⟩,(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3649,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1015 68),Z5171,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1907 117),Z6797,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u114 Z2693 114),Z7432,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u78 Z269 78),Z3878,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1175,(R (R Z5378 u42 42) u106 106),Z1175,Z1175⟩,⟨Z2046,Z6976,Z2046,Z2046⟩,⟨Z2875,Z7657,Z2875,Z2875⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4382 u42 42) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1390 91),Z5706,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2268 u42 42),Z7122,(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u15 Z765 15),Z4641,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6112,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2454,Z7262,Z2454,Z2454⟩,Z3353⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3729,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1067 117),Z5250,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1950,Z6884,Z1950,Z1950⟩,⟨(R u53 Z2731 53),Z7456,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4144,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1211,Z5410,Z1211,Z1211⟩,⟨Z2067,Z7005,Z2067,Z2067⟩,⟨(R u128 Z2903 128),Z7720,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u15 Z613 15),Z4478,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R Z5770 u42 42) u106 106),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2321,Z7176,Z2321,Z2321⟩,Z3102⟩,⟨⟨(R Z859 u113 113),Z4716,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u114 Z1741 114),(R Z6312 u94 94),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u128 Z2483 128),Z7295,(R u128 Z2483 128),(R u128 Z2483 128)⟩,Z3467⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3784,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1115,Z5285,Z1115,Z1115⟩,⟨Z1972,Z6911,Z1972,Z1972⟩,⟨(R u53 Z2755 53),Z7480,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4187,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5549 u42 42) u106 106),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2191,Z7038,Z2191,Z2191⟩,⟨(R u121 Z2933 121),(R Z7761 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4558 u42 42) u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1472,Z5794,Z1472,Z1472⟩,⟨Z2356,Z7193,Z2356,Z2356⟩,Z3183⟩,⟨⟨Z911,Z5081,Z911,Z911⟩,⟨(R u103 Z1808 103),Z6581,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u114 Z2600 114),(R Z7353 u94 94),(R u114 Z2600 114),(R u114 Z2600 114)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z984 4),(R (R Z5152 u42 42) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1862 68),Z6758,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2659,Z7411,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z213 65),Z3859,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1158,Z5333,Z1158,Z1158⟩,⟨(R u103 Z2023 103),Z6937,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2819 53),Z7602,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u15 Z506 15),(R (R Z4276 u42 42) u106 106),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R Z1339 u94 94),(R (R Z5668 u42 42) u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2235,Z7080,Z2235,Z2235⟩,⟨(R u57 Z3000 57),Z7834,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z717 15),Z4606,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u96 Z1581 96),Z5837,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u15 Z2414 15),Z7243,(R u15 Z2414 15),(R u15 Z2414 15)⟩,(R u128 (R u96 Z3308 96) 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3675,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1027 53),Z5185,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1914 117),Z6824,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u114 Z2703 114),Z7439,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R u15 Z289 15),Z3882,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1179,Z5382,Z1179,Z1179⟩,⟨(R Z2052 u39 39),Z6983,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R Z2883 u64 64),Z7675,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4407,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1394,(R (R Z5756 u42 42) u106 106),Z1394,Z1394⟩,⟨Z2278,(R Z7132 u94 94),Z2278,Z2278⟩,Z3072⟩,⟨⟨(R u78 Z797 78),Z4648,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u1 Z1663 1),Z6212,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,Z7269,Z2459,Z2459⟩,Z3375⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3735,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1079,(R (R Z5268 u42 42) u106 106),Z1079,Z1079⟩,⟨Z1957,Z6895,Z1957,Z1957⟩,⟨(R u117 Z2737 117),Z7462,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4158,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1217 96),Z5415,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2076,Z7018,Z2076,Z2076⟩,⟨(R u57 Z2914 57),Z7727,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4486,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 Z1431 96),(R (R Z5779 u42 42) u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2330,Z7180,Z2330,Z2330⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z887 u50 50),Z4722,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1765,Z6332,Z1765,Z1765⟩,⟨Z2491,Z7299,Z2491,Z2491⟩,Z3473⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3800,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1124 u94 94),Z5290,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1976,Z6915,Z1976,Z1976⟩,⟨(R u53 Z2762 53),Z7501,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4216 u42 42) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5557,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2211,Z7044,Z2211,Z2211⟩,⟨(R u121 Z2938 121),Z7782,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z4570 u42 42) u106 106),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R Z1496 u94 94),Z5801,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u78 Z2378 78),Z7197,(R u78 Z2378 78),(R u78 Z2378 78)⟩,(R Z3232 u64 64)⟩,⟨⟨Z940,Z5087,Z940,Z940⟩,⟨(R u4 Z1825 4),Z6644,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u114 Z2605 114),Z7364,(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3551,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z952 91),Z5108,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1834 4),Z6677,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u114 (R Z2610 u113 113) 114),Z7385,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩⟩,⟨⟨(R u68 Z173 68),Z3826,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1132,Z5303,Z1132,Z1132⟩,⟨(R u103 Z2009 103),Z6923,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 (R u114 Z2784 114) 117),Z7513,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4236,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1288,Z5565,Z1288,Z1288⟩,⟨Z2220,Z7053,Z2220,Z2220⟩,⟨Z2946,Z7788,Z2946,Z2946⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4580 u42 42) u106 106),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1507,Z5816,Z1507,Z1507⟩,⟨(R u78 Z2390 78),Z7212,(R u78 Z2390 78),(R u78 Z2390 78)⟩,(R u128 Z3243 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),Z5157,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1879 53),Z6781,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2665 u113 113),(R Z7424 u94 94),(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨Z228,Z3866,Z228,Z228⟩,⟨Z1164,Z5356,Z1164,Z1164⟩,⟨(R u103 Z2028 103),Z6942,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2843 117),Z7630,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z546,Z4298,Z546,Z546⟩,⟨(R u91 Z1377 91),Z5686,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2240,Z7107,Z2240,Z2240⟩,(R u57 Z3013 57)⟩,⟨⟨(R u15 Z722 15),Z4616,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u91 Z1590 91),Z5864,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u103 Z2432 103),(R Z7252 u94 94),(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3321⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3706,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1053 117),Z5196,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1935,(R Z6845 u94 94),Z1935,Z1935⟩,⟨Z2717,(R Z7446 u94 94),Z2717,Z2717⟩⟩,⟨⟨Z334,Z3926,Z334,Z334⟩,⟨Z1195,Z5392,Z1195,Z1195⟩,⟨(R u103 Z2059 103),(R Z6995 u94 94),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u128 Z2894 128),(R Z7691 u94 94),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u68 Z587 68),Z4416,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1418 u27 27),(R (R Z5761 u42 42) u106 106),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2293,Z7158,Z2293,Z2293⟩,(R u128 Z3084 128)⟩,⟨⟨(R u1 Z825 1),Z4700,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1694 65),Z6272,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2469,Z7281,Z2469,Z2469⟩,Z3413⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3743,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1098,(R (R Z5275 u42 42) u106 106),Z1098,Z1098⟩,⟨Z1964,Z6903,Z1964,Z1964⟩,⟨(R u117 Z2744 117),Z7469,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4175,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1228 96),Z5530,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2121 121),Z7027,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2922 57),(R Z7738 u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4500,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 Z1438 96),(R (R Z5785 u42 42) u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2344,Z7185,Z2344,Z2344⟩,Z3158⟩,⟨⟨Z895,(R (R Z5063 u42 42) u106 106),Z895,Z895⟩,⟨(R u103 Z1792 103),Z6484,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨(R u128 Z2497 128),Z7304,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3585,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u91 Z961 91),(R (R Z5128 u42 42) u106 106),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1848 68),Z6714,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2634,Z7398,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z181 1),Z3830,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1146,Z5310,Z1146,Z1146⟩,⟨(R u103 Z2013 103),Z6927,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2788 117),(R Z7525 u94 94),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z464 u42 42),Z4242,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1302,Z5583,Z1302,Z1302⟩,⟨Z2224,(R Z7072 u94 94),Z2224,Z2224⟩,⟨(R u121 Z2973 121),Z7794,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4584 u42 42) u106 106),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R (R Z1526 u14 14) u32 32),Z5829,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2402,Z7229,Z2402,Z2402⟩,(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3642,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1010 68),Z5165,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6788,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2684,Z7429,Z2684,Z2684⟩⟩,⟨⟨(R u78 Z262 78),Z3875,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1169,(R (R Z5374 u42 42) u106 106),Z1169,Z1169⟩,⟨Z2042,Z6971,Z2042,Z2042⟩,⟨(R u117 Z2847 117),(R Z7647 u94 94),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4310,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1386 91),Z5701,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2249,Z7114,Z2249,Z2249⟩,(R u121 Z3036 121)⟩,⟨⟨(R u15 Z728 15),Z4634,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5972,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u103 Z2441 103),Z7259,(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3337⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3722,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1062 117),Z5231,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1945,Z6874,Z1945,Z1945⟩,⟨(R u53 Z2726 53),(R Z7450 u94 94),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4127,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1208 u32 32),Z5401,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u103 Z2064 103),(R Z6999 u94 94),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u128 Z2900 128),Z7701,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z599,(R (R Z4474 u42 42) u106 106),Z599,Z599⟩,⟨(R u91 Z1422 91),(R (R Z5766 u42 42) u106 106),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2318,Z7167,Z2318,Z2318⟩,(R u128 Z3095 128)⟩,⟨⟨(R u65 Z849 65),Z4713,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1734 u42 42),Z6284,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2478 u64 64),Z7287,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3420⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3760,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1105,Z5282,Z1105,Z1105⟩,⟨Z1969,Z6908,Z1969,Z1969⟩,⟨(R u117 Z2751 117),Z7476,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z384,Z4184,Z384,Z384⟩,⟨(R u57 Z1244 57),(R (R Z5546 u42 42) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2128 121),Z7032,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2929 57),(R Z7756 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4508,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1469,Z5789,Z1469,Z1469⟩,⟨Z2348,Z7190,Z2348,Z2348⟩,(R Z3180 u64 64)⟩,⟨⟨(R u114 Z903 114),(R (R Z5078 u42 42) u106 106),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u103 Z1802 103),(R Z6552 u94 94),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7340,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z978 4),(R (R Z5148 u42 42) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1857 68),Z6733,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2646,Z7402,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z207 65),Z3837,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1155,(R (R Z5330 u42 42) u106 106),Z1155,Z1155⟩,⟨(R u103 Z2020 103),Z6934,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u53 Z2808 53),Z7534,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z478 78),Z4266,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1335 u94 94),(R (R Z5664 u42 42) u106 106),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2230,Z7077,Z2230,Z2230⟩,⟨(R u121 Z2979 121),Z7823,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z714 15),Z4592,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u15 Z1569 15),Z5833,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u15 Z2408 15),Z7236,(R u15 Z2408 15),(R u15 Z2408 15)⟩,(R u128 (R u96 Z3303 96) 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3651,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1016 68),Z5174,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6801,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u114 Z2694 114),(R Z7434 u94 94),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u78 Z274 78),Z3879,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1176,(R (R Z5379 u42 42) u106 106),Z1176,Z1176⟩,⟨Z2047,Z6978,Z2047,Z2047⟩,⟨Z2878,Z7667,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4384 u42 42) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1391 91),Z5707,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2274,Z7124,Z2274,Z2274⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u15 Z767 15),Z4642,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6148,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2455,Z7263,Z2455,Z2455⟩,Z3355⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3730,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 Z1069 117),Z5251,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1951,Z6885,Z1951,Z1951⟩,⟨(R u53 Z2732 53),Z7457,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4150 u42 42) u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1212,Z5411,Z1212,Z1212⟩,⟨Z2068,Z7006,Z2068,Z2068⟩,⟨Z2904,Z7723,Z2904,Z2904⟩⟩,⟨⟨(R u15 Z614 15),Z4480,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R (R Z5771 u42 42) u106 106),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2322,Z7177,Z2322,Z2322⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z864,Z4718,Z864,Z864⟩,⟨(R u114 Z1744 114),Z6316,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u128 Z2486 128),Z7296,(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3470⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3787,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1118,Z5287,Z1118,Z1118⟩,⟨Z1973,Z6912,Z1973,Z1973⟩,⟨(R u53 Z2756 53),Z7483,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z395 1),Z4200,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1268 121),(R (R Z5550 u42 42) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2194,Z7041,Z2194,Z2194⟩,⟨(R u121 Z2934 121),(R Z7763 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4560 u42 42) u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1473,Z5795,Z1473,Z1473⟩,⟨Z2362,Z7194,Z2362,Z2362⟩,(R u128 Z3196 128)⟩,⟨⟨Z917,Z5083,Z917,Z917⟩,⟨Z1815,Z6584,Z1815,Z1815⟩,⟨(R u114 Z2601 114),(R Z7356 u94 94),(R u114 Z2601 114),(R u114 Z2601 114)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3596,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z987 4),(R (R Z5153 u42 42) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1863 68),Z6760,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2660 u113 113),Z7418,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u65 Z214 65),Z3860,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1160,Z5338,Z1160,Z1160⟩,⟨(R u103 Z2024 103),Z6938,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2821 53),Z7619,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z517 u27 27),Z4278,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1340 u94 94),(R (R Z5669 u42 42) u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2236,Z7083,Z2236,Z2236⟩,⟨(R u57 Z3001 57),Z7837,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z718 15),Z4607,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u96 Z1583 96),Z5845,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u15 Z2417 15),Z7245,(R u15 Z2417 15),(R u15 Z2417 15)⟩,(R u128 (R u96 Z3309 96) 128)⟩⟩,⟨⟨⟨Z88,Z3677,Z88,Z88⟩,⟨(R u53 Z1032 53),Z5186,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1917 117),Z6825,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u114 Z2704 114),Z7441,(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨(R Z304 u39 39),Z3883,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1180,Z5383,Z1180,Z1180⟩,⟨(R Z2054 u39 39),Z6986,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R Z2884 u64 64),Z7678,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4408,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1409,(R (R Z5757 u42 42) u106 106),Z1409,Z1409⟩,⟨(R Z2289 u106 106),(R Z7133 u94 94),(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4658,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u1 Z1672 1),Z6220,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2461,Z7274,Z2461,Z2461⟩,Z3376⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3737,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1087,(R (R Z5269 u42 42) u106 106),Z1087,Z1087⟩,⟨Z1959,Z6898,Z1959,Z1959⟩,⟨(R u117 Z2739 117),Z7463,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4160,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1219 96),Z5417,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2082,Z7022,Z2082,Z2082⟩,⟨(R u57 Z2917 57),Z7730,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4488,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 Z1432 96),(R (R Z5781 u42 42) u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2332,Z7181,Z2332,Z2332⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z888 u50 50),Z4724,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨Z1779,Z6336,Z1779,Z1779⟩,⟨(R u128 Z2492 128),Z7300,(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3488⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3803,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1126 u94 94),Z5291,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u103 Z2004 103),Z6917,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2763 53),(R Z7502 u94 94),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4218,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5558,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2212,Z7047,Z2212,Z2212⟩,⟨(R u121 Z2940 121),Z7783,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z4572 u42 42) u106 106),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R Z1497 u94 94),Z5808,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2382,Z7198,Z2382,Z2382⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z941 u27 27),Z5103,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1827 4),Z6656,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u114 Z2606 114),Z7365,(R u114 Z2606 114),(R u114 Z2606 114)⟩,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3581,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z954 91),Z5112,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1836 4),Z6680,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u114 (R Z2611 u113 113) 114),Z7389,(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩⟩,⟨⟨(R u68 Z174 68),Z3827,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1134,Z5305,Z1134,Z1134⟩,⟨(R u103 Z2010 103),Z6924,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 (R u114 Z2785 114) 117),Z7516,(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4238,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1289,Z5568,Z1289,Z1289⟩,⟨Z2221,Z7068,Z2221,Z2221⟩,⟨(R u57 Z2947 57),Z7789,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4581 u42 42) u106 106),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1509,Z5819,Z1509,Z1509⟩,⟨(R u78 Z2394 78),Z7224,(R u78 Z2394 78),(R u78 Z2394 78)⟩,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1004 68),Z5160,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1888 53),(R Z6783 u94 94),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2666,Z7425,Z2666,Z2666⟩⟩,⟨⟨(R Z249 u14 14),Z3868,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1165,Z5361,Z1165,Z1165⟩,⟨(R u103 Z2029 103),Z6943,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7633 u94 94),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4300,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1379 91),Z5689,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2241,(R Z7108 u94 94),Z2241,Z2241⟩,(R u121 Z3027 121)⟩,⟨⟨(R u15 Z723 15),Z4622,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u91 Z1592 91),Z5866,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u103 Z2435 103),(R Z7253 u94 94),(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3325⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3716,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z5198 u42 42) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1937,Z6853,Z1937,Z1937⟩,⟨(R u53 Z2721 53),(R Z7447 u94 94),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3938,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1198,Z5393,Z1198,Z1198⟩,⟨(R u103 Z2060 103),(R Z6996 u94 94),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2895,(R Z7692 u94 94),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z590 68),Z4417,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5763 u42 42) u106 106),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R Z2294 u106 106),Z7160,(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R u128 Z3089 128)⟩,⟨⟨(R u65 Z840 65),Z4703,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),Z6273,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2472,Z7283,Z2472,Z2472⟩,Z3415⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3756,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1099,(R (R Z5276 u42 42) u106 106),Z1099,Z1099⟩,⟨Z1965,Z6905,Z1965,Z1965⟩,⟨(R u117 Z2745 117),Z7471,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4176,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1231,(R (R Z5542 u42 42) u106 106),Z1231,Z1231⟩,⟨(R u121 Z2123 121),Z7028,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2926 57),(R Z7751 u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4502,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u96 Z1439 96),(R (R Z5786 u42 42) u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2345,Z7186,Z2345,Z2345⟩,Z3175⟩,⟨⟨(R u114 Z897 114),Z5068,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u103 Z1796 103),Z6512,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2498,Z7305,Z2498,Z2498⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3586,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z966,Z5130,Z966,Z966⟩,⟨(R u68 Z1851 68),Z6716,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2635,Z7399,Z2635,Z2635⟩⟩,⟨⟨(R u1 Z182 1),Z3832,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1151,Z5311,Z1151,Z1151⟩,⟨(R u103 Z2014 103),Z6928,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2789 117),(R Z7526 u94 94),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4246,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1305,Z5584,Z1305,Z1305⟩,⟨Z2225,Z7073,Z2225,Z2225⟩,⟨(R u121 (R u114 Z2974 114) 121),Z7805,(R u121 (R u114 Z2974 114) 121),(R u121 (R u114 Z2974 114) 121)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4585 u42 42) u106 106),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1553,Z5830,Z1553,Z1553⟩,⟨Z2404,Z7232,Z2404,Z2404⟩,(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3644,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1012 68),Z5168,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1903 117),Z6789,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2690 u50 50),Z7430,(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R u78 Z263 78),Z3876,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1172,(R (R Z5375 u42 42) u106 106),Z1172,Z1172⟩,⟨Z2044,(R Z6972 u94 94),Z2044,Z2044⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7649 u94 94),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4374,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1388 91),Z5703,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2264 u42 42),Z7115,(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u15 Z731 15),Z4636,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6020,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u103 Z2444 103),Z7260,(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3341⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3726,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u117 Z1064 117),Z5233,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1946,Z6875,Z1946,Z1946⟩,⟨(R u53 Z2728 53),(R Z7451 u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4142,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1209,Z5402,Z1209,Z1209⟩,⟨(R u103 Z2065 103),Z7003,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2901,Z7702,Z2901,Z2901⟩⟩,⟨⟨(R u15 Z611 15),(R (R Z4475 u42 42) u106 106),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u91 Z1423 91),(R (R Z5767 u42 42) u106 106),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2319,Z7170,Z2319,Z2319⟩,(R u128 Z3097 128)⟩,⟨⟨(R u65 Z851 65),Z4714,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1736 u42 42) u50 50),Z6300,(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨(R Z2479 u64 64),Z7288,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3422⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3762,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1108,Z5283,Z1108,Z1108⟩,⟨Z1970,Z6909,Z1970,Z1970⟩,⟨(R u117 (R Z2752 u113 113) 117),Z7477,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨Z387,Z4185,Z387,Z387⟩,⟨(R u57 Z1253 57),(R (R Z5547 u42 42) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2131 u106 106),Z7034,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2930 121),(R Z7759 u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4554 u42 42) u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1470,Z5792,Z1470,Z1470⟩,⟨Z2350,Z7191,Z2350,Z2350⟩,(R Z3181 u64 64)⟩,⟨⟨(R u114 Z905 114),Z5079,(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u103 Z1803 103),(R Z6560 u94 94),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u114 Z2598 114),Z7347,(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3593,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z980 4),(R (R Z5149 u42 42) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1859 68),Z6749,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2649,Z7407,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z208 65),Z3854,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1156,Z5331,Z1156,Z1156⟩,⟨(R u103 Z2021 103),Z6935,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2810 53),Z7558,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z490 u106 106),Z4268,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1336 u94 94),(R (R Z5665 u42 42) u106 106),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2232,Z7078,Z2232,Z2232⟩,⟨(R u121 (R u114 Z2981 114) 121),Z7827,(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨(R u15 Z715 15),Z4596,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u15 Z1573 15),Z5834,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u15 Z2411 15),Z7239,(R u15 Z2411 15),(R u15 Z2411 15)⟩,(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3663,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1018,Z5176,Z1018,Z1018⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6803,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2698,Z7435,Z2698,Z2698⟩⟩,⟨⟨Z277,Z3880,Z277,Z277⟩,⟨Z1177,(R (R Z5380 u42 42) u106 106),Z1177,Z1177⟩,⟨Z2050,Z6979,Z2050,Z2050⟩,⟨(R Z2880 u64 64),Z7669,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4392,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1392 91),(R (R Z5753 u42 42) u106 106),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2275,(R Z7128 u94 94),Z2275,Z2275⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4643,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6160,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2456,Z7266,Z2456,Z2456⟩,Z3357⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3732,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1070,Z5253,Z1070,Z1070⟩,⟨Z1954,Z6886,Z1954,Z1954⟩,⟨(R u53 Z2735 53),Z7458,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4152 u42 42) u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1213 96),Z5413,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2071,Z7007,Z2071,Z2071⟩,⟨(R u128 Z2905 128),Z7724,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u15 Z615 15),Z4482,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R (R Z5772 u42 42) u106 106),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2323,(R Z7178 u94 94),Z2323,Z2323⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z875,Z4719,Z875,Z875⟩,⟨(R u114 Z1750 114),Z6324,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u128 Z2488 128),(R Z7297 u94 94),(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3471⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3789,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1121,Z5288,Z1121,Z1121⟩,⟨Z1974,Z6913,Z1974,Z1974⟩,⟨(R u53 Z2757 53),Z7484,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z396 1),Z4206,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1270 121),Z5551,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,Z7042,Z2198,Z2198⟩,⟨(R u121 Z2935 121),(R Z7766 u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4562 u42 42) u106 106),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1487,Z5798,Z1487,Z1487⟩,⟨(R (R Z2374 u14 14) u42 42),Z7195,(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,(R Z3209 u94 94)⟩,⟨⟨Z930,Z5084,Z930,Z930⟩,⟨Z1818,Z6588,Z1818,Z1818⟩,⟨(R u114 Z2602 114),(R Z7357 u94 94),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3599,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z989 4),(R (R Z5154 u42 42) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1864 68),Z6761,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2661 u113 113),Z7420,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u65 Z218 65),Z3861,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1161,Z5339,Z1161,Z1161⟩,⟨(R u103 Z2025 103),Z6939,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2833 117),Z7621,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u91 Z529 91),Z4282,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1370 91),(R (R Z5670 u42 42) u106 106),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2237,Z7086,Z2237,Z2237⟩,⟨(R u57 Z3002 57),Z7843,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z719 15),Z4608,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5848,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R u15 Z2420 15),Z7246,(R u15 Z2420 15),(R u15 Z2420 15)⟩,(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3690,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1038 53),Z5190,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1924,Z6826,Z1924,Z1924⟩,⟨(R u114 Z2705 114),Z7442,(R u114 Z2705 114),(R u114 Z2705 114)⟩⟩,⟨⟨(R u103 Z317 103),Z3884,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1181,Z5388,Z1181,Z1181⟩,⟨(R Z2055 u39 39),Z6989,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z2885 u64 64),Z7679,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4413,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1410,(R (R Z5758 u42 42) u106 106),Z1410,Z1410⟩,⟨(R Z2290 u106 106),(R Z7134 u94 94),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4660,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u1 Z1674 1),Z6224,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2463,Z7275,Z2463,Z2463⟩,Z3378⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3738,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1088,(R (R Z5270 u42 42) u106 106),Z1088,Z1088⟩,⟨Z1961,Z6899,Z1961,Z1961⟩,⟨(R u117 Z2740 117),Z7464,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4162,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1222 96),(R (R Z5522 u42 42) u106 106),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2083,Z7023,Z2083,Z2083⟩,⟨(R u57 Z2918 57),(R Z7734 u94 94),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4494,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 Z1433 96),(R (R Z5782 u42 42) u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2334,Z7182,Z2334,Z2334⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z890 u50 50),Z4732,(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R Z1787 u39 39),Z6340,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u128 Z2494 128),Z7301,(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3489⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3806,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1127 u94 94),Z5294,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u103 Z2005 103),Z6920,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 (R u114 Z2780 114) 117),Z7503,(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4220,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5559,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2214,Z7048,Z2214,Z2214⟩,⟨(R u121 Z2941 121),Z7784,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R Z4574 u42 42) u106 106),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R Z1498 u94 94),Z5809,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u78 Z2383 78),Z7199,(R u78 Z2383 78),(R u78 Z2383 78)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z942 u27 27),(R (R Z5105 u42 42) u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1828 4),Z6660,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u114 (R Z2607 u113 113) 114),Z7366,(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3582,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z956,Z5113,Z956,Z956⟩,⟨(R u4 Z1837 4),Z6692,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2613,Z7392,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z176 1),Z3828,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1135,Z5308,Z1135,Z1135⟩,⟨(R u103 Z2011 103),Z6925,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 (R u114 Z2786 114) 117),Z7518,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4239,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1299,Z5570,Z1299,Z1299⟩,⟨Z2222,Z7070,Z2222,Z2222⟩,⟨(R u57 Z2950 57),Z7791,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4582 u42 42) u106 106),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1518,Z5821,Z1518,Z1518⟩,⟨(R Z2395 u106 106),Z7227,(R Z2395 u106 106),(R Z2395 u106 106)⟩,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3639,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1006 68),Z5163,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1891 53),Z6785,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2671,Z7427,Z2671,Z2671⟩⟩,⟨⟨(R Z250 u14 14),Z3873,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1166,Z5362,Z1166,Z1166⟩,⟨Z2030,Z6944,Z2030,Z2030⟩,⟨(R u117 Z2845 117),Z7640,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4302,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1381 91),Z5691,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2242,Z7110,Z2242,Z2242⟩,(R u121 Z3028 121)⟩,⟨⟨(R u15 Z724 15),Z4624,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u91 Z1597 91),Z5869,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u103 Z2438 103),(R Z7254 u94 94),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3327⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3718,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1058 117),Z5204,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1939,Z6860,Z1939,Z1939⟩,⟨(R u53 Z2724 53),(R Z7448 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4122,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1203 u32 32),Z5395,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u103 Z2061 103),(R Z6997 u94 94),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2897,(R Z7693 u94 94),Z2897,Z2897⟩⟩,⟨⟨(R u68 Z592 68),Z4419,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1420 u32 32),(R (R Z5764 u42 42) u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2295,Z7164,Z2295,Z2295⟩,(R u128 Z3090 128)⟩,⟨⟨(R u65 Z843 65),Z4704,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1706 u113 113),Z6276,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R Z2475 u64 64),Z7284,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3417⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3758,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1100,Z5277,Z1100,Z1100⟩,⟨Z1966,Z6906,Z1966,Z1966⟩,⟨(R u117 Z2749 117),Z7474,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4179,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1235,(R (R Z5543 u42 42) u106 106),Z1235,Z1235⟩,⟨(R u121 Z2125 121),Z7029,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2927 57),(R Z7754 u94 94),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4504,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1447,(R (R Z5787 u42 42) u106 106),Z1447,Z1447⟩,⟨Z2346,Z7188,Z2346,Z2346⟩,Z3177⟩,⟨⟨(R u114 Z899 114),Z5071,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u103 Z1797 103),Z6524,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u128 Z2500 128),Z7334,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3587,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z973 4),Z5131,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1853 68),Z6719,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2636,Z7400,Z2636,Z2636⟩⟩,⟨⟨(R u65 Z202 65),Z3833,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1152,Z5312,Z1152,Z1152⟩,⟨(R u103 Z2016 103),Z6929,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2806,(R Z7527 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u78 Z467 78),Z4248,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1322,Z5586,Z1322,Z1322⟩,⟨Z2226,Z7074,Z2226,Z2226⟩,⟨(R u121 Z2976 121),Z7808,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z4586 u42 42) u106 106),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u15 Z1567 15),Z5831,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u15 Z2405 15),Z7234,(R u15 Z2405 15),(R u15 Z2405 15)⟩,(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3645,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1013 68),Z5170,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1905 117),Z6790,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2692 u50 50),Z7431,(R Z2692 u50 50),(R Z2692 u50 50)⟩⟩,⟨⟨(R u78 Z268 78),Z3877,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1174,(R (R Z5377 u42 42) u106 106),Z1174,Z1174⟩,⟨Z2045,Z6973,Z2045,Z2045⟩,⟨Z2859,Z7656,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z560 4),Z4376,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1389 91),Z5704,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2266 u42 42),Z7119,(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z758,Z4640,Z758,Z758⟩,⟨(R u128 (R u96 Z1642 96) 128),Z6092,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R Z2450 u79 79),Z7261,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3352⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3727,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1065 117),(R (R Z5248 u42 42) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1948,Z6878,Z1948,Z1948⟩,⟨(R u53 Z2729 53),Z7455,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4143,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1210 96),Z5409,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u103 Z2066 103),Z7004,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u128 Z2902 128),Z7718,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u15 Z612 15),(R (R Z4476 u42 42) u106 106),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u91 Z1424 91),(R (R Z5769 u42 42) u106 106),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2320,Z7173,Z2320,Z2320⟩,Z3098⟩,⟨⟨(R u65 Z854 65),Z4715,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1738 u42 42) u50 50),Z6308,(R (R Z1738 u42 42) u50 50),(R (R Z1738 u42 42) u50 50)⟩,⟨Z2482,Z7290,Z2482,Z2482⟩,Z3465⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3763,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1114,Z5284,Z1114,Z1114⟩,⟨Z1971,Z6910,Z1971,Z1971⟩,⟨Z2753,Z7479,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z389 1),Z4186,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1254 57),(R (R Z5548 u42 42) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2189,Z7037,Z2189,Z2189⟩,⟨(R u121 Z2931 121),(R Z7760 u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4556 u42 42) u106 106),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1471,Z5793,Z1471,Z1471⟩,⟨Z2351,(R Z7192 u94 94),Z2351,Z2351⟩,(R Z3182 u64 64)⟩,⟨⟨(R u114 Z908 114),Z5080,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1805,Z6580,Z1805,Z1805⟩,⟨(R u114 Z2599 114),Z7348,(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3594,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z982 4),(R (R Z5150 u42 42) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1860 68),Z6756,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2658,Z7408,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z212 65),Z3858,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1157,Z5332,Z1157,Z1157⟩,⟨(R u103 Z2022 103),(R Z6936 u94 94),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u53 Z2817 53),Z7575,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z493,(R (R Z4274 u42 42) u106 106),Z493,Z493⟩,⟨(R Z1337 u94 94),(R (R Z5667 u42 42) u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2233,Z7079,Z2233,Z2233⟩,⟨Z2999,Z7833,Z2999,Z2999⟩⟩,⟨⟨(R u15 Z716 15),Z4604,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5835,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2413,Z7242,Z2413,Z2413⟩,(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3671,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,Z5177,Z1023,Z1023⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6820,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2700,Z7438,Z2700,Z2700⟩⟩,⟨⟨Z281,Z3881,Z281,Z281⟩,⟨Z1178,(R (R Z5381 u42 42) u106 106),Z1178,Z1178⟩,⟨(R Z2051 u39 39),Z6980,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R Z2881 u64 64),Z7673,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4406,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1393 91),(R (R Z5754 u42 42) u106 106),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2276,(R Z7131 u94 94),Z2276,Z2276⟩,Z3052⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4644,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6176,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2458,Z7268,Z2458,Z2458⟩,Z3373⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3733,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1076,Z5256,Z1076,Z1076⟩,⟨Z1955,Z6892,Z1955,Z1955⟩,⟨(R u53 Z2736 53),Z7459,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4154,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1216 96),Z5414,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2073,Z7013,Z2073,Z2073⟩,⟨Z2908,Z7725,Z2908,Z2908⟩⟩,⟨⟨(R u78 Z631 78),Z4484,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u91 Z1429 91),(R (R Z5773 u42 42) u106 106),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2325,Z7179,Z2325,Z2325⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z885,Z4720,Z885,Z885⟩,⟨(R Z1760 u106 106),Z6328,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u128 Z2490 128),Z7298,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3472⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3794,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1123 u94 94),Z5289,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1975,Z6914,Z1975,Z1975⟩,⟨(R u53 Z2761 53),Z7486,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4214 u42 42) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),Z5552,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2210,(R Z7043 u94 94),Z2210,Z2210⟩,⟨(R u121 Z2937 121),Z7779,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4564 u42 42) u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1495 u94 94),Z5800,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2376,Z7196,Z2376,Z2376⟩,Z3211⟩,⟨⟨(R Z938 u27 27),Z5086,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1822 4),Z6592,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u114 Z2604 114),(R Z7359 u94 94),(R u114 Z2604 114),(R u114 Z2604 114)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3603,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z990 4),(R (R Z5155 u42 42) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1865,Z6774,Z1865,Z1865⟩,⟨(R Z2662 u113 113),Z7421,(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u65 Z219 65),Z3862,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1162,(R (R Z5353 u42 42) u106 106),Z1162,Z1162⟩,⟨(R u103 Z2026 103),Z6940,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7623,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u91 Z535 91),Z4286,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1373 91),(R (R Z5671 u42 42) u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2238,Z7089,Z2238,Z2238⟩,⟨(R u57 Z3010 57),Z7844,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z720 15),Z4612,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z5849,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2428,(R Z7248 u94 94),Z2428,Z2428⟩,(R u128 Z3311 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3691,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1041 53),Z5192,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1926,(R Z6839 u94 94),Z1926,Z1926⟩,⟨(R u114 Z2706 114),(R Z7444 u94 94),(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u103 Z323 103),Z3885,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1182,Z5389,Z1182,Z1182⟩,⟨(R u103 Z2057 103),Z6990,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2891,Z7682,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z581 68),Z4414,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5759 u42 42) u106 106),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R Z2291 u106 106),Z7140,(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R Z3075 u64 64)⟩,⟨⟨Z811,Z4666,Z811,Z811⟩,⟨(R u65 Z1689 65),Z6236,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2465,Z7279,Z2465,Z2465⟩,Z3382⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3739,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1090,(R (R Z5273 u42 42) u106 106),Z1090,Z1090⟩,⟨Z1962,Z6901,Z1962,Z1962⟩,⟨(R u117 Z2741 117),Z7465,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4171,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1223 96),Z5524,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u57 Z2095 57),Z7024,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2920 57),(R Z7735 u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4496,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1435,(R (R Z5783 u42 42) u106 106),Z1435,Z1435⟩,⟨Z2336,Z7183,Z2336,Z2336⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z892,Z5059,Z892,Z892⟩,⟨(R Z1788 u39 39),Z6344,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2495,Z7302,Z2495,Z2495⟩,Z3491⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3809,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1128 u94 94),Z5296,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u103 Z2007 103),Z6921,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2782 117),Z7507,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4224,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),Z5563,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2216,Z7050,Z2216,Z2216⟩,⟨(R u121 Z2944 121),Z7785,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z4576 u42 42) u106 106),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1499,Z5812,Z1499,Z1499⟩,⟨(R u78 Z2384 78),Z7200,(R u78 Z2384 78),(R u78 Z2384 78)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u91 Z945 91),Z5106,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u4 Z1831 4),Z6664,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u114 (R Z2608 u113 113) 114),Z7367,(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩,Z3548⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27526 ok27526)
