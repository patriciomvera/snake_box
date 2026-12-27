import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s40148 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277077) (lf 7969849201842958352398) (lf 90117)) (node (lf 88859811084653856798556166) (lf 1026919677798285317) (lf 7674701321951836094524) (lf 88859811084653856798556166)) (node (lf 55531042086981) (lf 1144008871808253996) (lf 55531042086981) (lf 55531042086981)) (node (lf 69825498701903) (lf 1144040757645852756) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 1253509) (lf 3162439) (lf 6789095455934860443670) (lf 1253509)) (node (lf 34637904994343) (lf 1135020364721520718) (lf 34637904994343) (lf 34637904994343)) (node (lf 51132727140365) (lf 9297996778346138517550) (lf 51132727140365) (lf 51132727140365)) (node (lf 134155788370116) (lf 1022418280549646358) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 14027071633) (lf 3252619) (lf 8191327230915257237530) (lf 14027071633)) (node (lf 93091568025196665124454420) (lf 1144052852743716988) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709085573325) (lf 1135006070466052148) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718383) (lf 1022439173955239998) (lf 17114718383) (lf 17114718383))) (node (node (lf 102264984453258) (lf 15301927012) (lf 107763145932836) (lf 102264984453258)) (node (lf 855787295844155546) (lf 117661435084876) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 135804653068487) (lf 8412643141396086767674) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144050661371723990) (lf 8191237151226128269324) (lf 1144050661371723990) (lf 1144050661371723990)))) (node (node (node (lf 1204359) (lf 3178789) (lf 122055320911886) (lf 1204359)) (node (lf 7046832169) (lf 113258623778870) (lf 12617318460) (lf 7046832169)) (node (lf 98530627489893313900199942) (lf 1008900880974118956) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140202699579599) (lf 9298194964217533874272) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 13624254603) (lf 3293521) (lf 6936714444521079078934) (lf 13624254603)) (node (lf 96218744414351) (lf 136348368306260) (lf 96218744414351) (lf 96218744414351)) (node (lf 936861435992506508) (lf 1026916379263664174) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9076870067985174806694) (lf 1022425977802244128) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14161240211) (lf 3383707) (lf 7674674284960909033504) (lf 14161240211)) (node (lf 9002857884217955877012) (lf 98967723868206) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839167571) (lf 102260219002934) (lf 5839167571) (lf 5839167571)) (node (lf 679987) (lf 124808529248336) (lf 679987) (lf 679987))) (node (node (lf 6375858203) (lf 810742499852582956) (lf 7969849215037097885734) (lf 6375858203)) (node (lf 16980091061) (lf 15033172052) (lf 16980091061) (lf 16980091061)) (node (lf 66526963769429) (lf 9372080998813587701818) (lf 66526963769429) (lf 66526963769429)) (node (lf 1040507) (lf 5682272792713718054926) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1220741) (lf 3211569) (lf 7010510426915794632724) (lf 1220741)) (node (lf 12550774955) (lf 927843783054671877) (lf 12751536190) (lf 12550774955)) (node (lf 5436416071) (lf 9150620983040286703660) (lf 5436416071) (lf 5436416071)) (node (lf 12986944728738332016672) (lf 1022431474018287628) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 7527046280383705464964) (lf 3342681) (lf 7969849206241004863510) (lf 7527046280383705464964)) (node (lf 1369121227708629008) (lf 1144031961552699397) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 100949364644899552838074382) (lf 9372080992216517935150) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 909355) (lf 124805576458276) (lf 909355) (lf 909355))) (node (node (lf 5838921751) (lf 11543830572) (lf 107762877497376) (lf 5838921751)) (node (lf 66524279136309) (lf 113261777895476) (lf 66524279136309) (lf 66524279136309)) (node (lf 48933972254741) (lf 1035941170838618166) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121131093) (lf 1859688) (lf 8121131093) (lf 8121131093))) (node (node (lf 1335331) (lf 810743599364210734) (lf 108863462883376) (lf 1335331)) (node (lf 17114325179) (lf 139653010145376) (lf 17114325179) (lf 17114325179)) (node (lf 1008925627905540248) (lf 9298122895628379537484) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14093884496544902529118) (lf 6125039686479826386958) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 139269) (lf 3277113) (lf 7231979442191768993812) (lf 139269)) (node (lf 90673421238057828838834188) (lf 963882479503720524) (lf 118761215164496) (lf 90673421238057828838834188)) (node (lf 5302231115) (lf 918829986595913774) (lf 5302231115) (lf 5302231115)) (node (lf 1013431976446263456) (lf 9530466318) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 3288473615) (lf 3424615) (lf 122055857782806) (lf 3288473615)) (node (lf 12148170899) (lf 1135032459483644004) (lf 12148170899) (lf 12148170899)) (node (lf 8191291231262545068174) (lf 9371783757939645825076) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7315497005) (lf 1022420481854636088) (lf 7315497005) (lf 7315497005))) (node (node (lf 5972959257) (lf 13691297868) (lf 7305658340891777351716) (lf 5972959257)) (node (lf 1531963) (lf 15435874358) (lf 1531963) (lf 1531963)) (node (lf 65426780905495) (lf 1035953265466703926) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523817079) (lf 8191075021639542636556) (lf 8523817079) (lf 8523817079))) (node (node (lf 99517413499043) (lf 1116988374025961518) (lf 855785091249979448) (lf 99517413499043)) (node (lf 104466222612640) (lf 9297942734051098345516) (lf 104466222612640) (lf 104466222612640)) (node (lf 122059885199514) (lf 9298185947122674466894) (lf 122059885199514) (lf 122059885199514)) (node (lf 3547567) (lf 6936723447322287325198) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286727) (lf 3227927) (lf 104463134605326) (lf 286727)) (node (lf 1035920284480454790) (lf 1035926879402246196) (lf 104466221613116) (lf 1035920284480454790)) (node (lf 97926681115943860034904068) (lf 8412553061706957799468) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6376054863) (lf 8486511197877514797142) (lf 6376054863) (lf 6376054863))) (node (node (lf 1384593) (lf 3162443) (lf 84672461881366) (lf 1384593)) (node (lf 91276186993368266130636814) (lf 117653516222469) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827885064449117683724) (lf 7896125293534955274286) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1892455) (lf 972859989528608790) (lf 1892455) (lf 1892455))) (node (node (lf 1812111379) (lf 3449251) (lf 122056126218266) (lf 1812111379)) (node (lf 103916265447573) (lf 11543167020) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101206735) (lf 9150548929844295155764) (lf 15101206735) (lf 15101206735)) (node (lf 1949872) (lf 1022425980218163268) (lf 1949872) (lf 1949872))) (node (node (lf 6375612443) (lf 16643981317) (lf 122056797306916) (lf 6375612443)) (node (lf 33539064504365) (lf 136353133035596) (lf 33539064504365) (lf 33539064504365)) (node (lf 9076798002144061571270) (lf 1135009369000935482) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872496543863466164280) (lf 114358605185036) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1335435) (lf 3162407) (lf 7969669061156398088212) (lf 1335435)) (node (lf 12416524455) (lf 117656670355510) (lf 107764890763326) (lf 12416524455)) (node (lf 127007486189767) (lf 1135001672419541036) (lf 127007486189767) (lf 127007486189767)) (node (lf 53332690051153) (lf 9372081021903331885156) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 11476885643) (lf 3424597) (lf 6936723451720333836310) (lf 11476885643)) (node (lf 131404458745999) (lf 138547391594580) (lf 131404458745999) (lf 131404458745999)) (node (lf 1695823) (lf 8412679163596036030510) (lf 1695823) (lf 1695823)) (node (lf 66527500754985) (lf 1022439171941974048) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10182836929063844724740) (lf 3506559) (lf 7010609512704666730528) (lf 10182836929063844724740)) (node (lf 34638441930791) (lf 113261375242286) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430134467) (lf 1116994970222805046) (lf 14430134467) (lf 14430134467)) (node (lf 2007251) (lf 1022438076188426328) (lf 2007251) (lf 2007251))) (node (node (lf 6375858191) (lf 94566926155820) (lf 114360350015526) (lf 6375858191)) (node (lf 1564735) (lf 16912449620) (lf 1564735) (lf 1564735)) (node (lf 103971162662587912732344344) (lf 8486430127586663841868) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 14020088513050675347548) (lf 7010438366023221690382) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 122887) (lf 3375413) (lf 6936804515414115024916) (lf 122887)) (node (lf 11745452171) (lf 1026922976333217799) (lf 118760409858116) (lf 11745452171)) (node (lf 5973286981) (lf 9372080991117006307372) (lf 5973286981) (lf 5973286981)) (node (lf 123710025212065) (lf 15234859020) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 3154255887) (lf 3408225) (lf 7969876227838769135638) (lf 3154255887)) (node (lf 11879686313) (lf 1035951068523839584) (lf 11879686313) (lf 11879686313)) (node (lf 122609573945543) (lf 98961684086836) (lf 122609573945543) (lf 122609573945543)) (node (lf 1958115) (lf 1022425978204897318) (lf 1958115) (lf 1958115))) (node (node (lf 963853893275631750) (lf 12080021509) (lf 8191291205416773091360) (lf 963853893275631750)) (node (lf 66524279119897) (lf 125356405981236) (lf 66524279119897) (lf 66524279119897)) (node (lf 102762974726248130400632900) (lf 125351037141046) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389566517) (lf 6124958620587021942796) (lf 8389566517) (lf 8389566517))) (node (node (lf 11476967587) (lf 837765197262700590) (lf 8191327243009885143088) (lf 11476967587)) (node (lf 12819341497) (lf 139653278580836) (lf 12819341497) (lf 12819341497)) (node (lf 1117015867454455960) (lf 9298194953222417596492) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 115457101795695841518534718) (lf 7231844330904412749838) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 204817) (lf 3440955) (lf 104463537258516) (lf 204817)) (node (lf 103915460059277) (lf 1035940073541779532) (lf 8191345279398627213400) (lf 103915460059277)) (node (lf 1679563) (lf 1008901980485500974) (lf 1679563) (lf 1679563)) (node (lf 811075) (lf 1022413882368851988) (lf 811075) (lf 811075))) (node (node (lf 5435957261) (lf 3359083) (lf 8117288053041151606810) (lf 5435957261)) (node (lf 1482805) (lf 1117019160485757030) (lf 1482805) (lf 1482805)) (node (lf 8781650092016033906830) (lf 8265060178308352278580) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449927727) (lf 972878681226281016) (lf 7449927727) (lf 7449927727))) (node (node (lf 12416393367) (lf 13825531982) (lf 96768029491236) (lf 12416393367)) (node (lf 94905178124558541550665754) (lf 112162668904506) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103367511432038939215052822) (lf 1135033558256894006) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8523800679) (lf 90169349013516) (lf 8523800679) (lf 8523800679))) (node (node (lf 125905692598437) (lf 1135002772669693998) (lf 107764488110136) (lf 125905692598437)) (node (lf 1597507) (lf 7600869300864496861228) (lf 1597507) (lf 1597507)) (node (lf 68725987057741) (lf 9372081009808703979598) (lf 68725987057741) (lf 68725987057741)) (node (lf 3227913) (lf 91268994875406) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548875) (lf 3408159) (lf 8117459183229922230286) (lf 548875)) (node (lf 2751782949) (lf 1135006071070359604) (lf 108864268189756) (lf 2751782949)) (node (lf 918844288368394372) (lf 8265060173910305767468) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15101321423) (lf 9150611998930776129622) (lf 15101321423) (lf 15101321423))) (node (node (lf 1646761) (lf 3359055) (lf 7231844335302459260950) (lf 1646761)) (node (lf 91277957943849737030778894) (lf 123154362794068) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510062301387) (lf 9298077843139431333934) (lf 121510062301387) (lf 121510062301387)) (node (lf 108203214755541699262988326) (lf 1022439171270885398) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 10134659219) (lf 3375485) (lf 90170691190816) (lf 10134659219)) (node (lf 134702591025301) (lf 11543412780) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027432137) (lf 9298167918430513791028) (lf 14027432137) (lf 14027432137)) (node (lf 974965) (lf 1022435875957178438) (lf 974965) (lf 974965))) (node (node (lf 4228128783) (lf 16912449541) (lf 96768163708966) (lf 4228128783)) (node (lf 1423171021246464044) (lf 117661569302606) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 9076798002144061472918) (lf 9371909862027747311674) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905641107641) (lf 5534689832924518449166) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1597603) (lf 3457325) (lf 6125039689778361270292) (lf 1597603)) (node (lf 1400875) (lf 125353251864630) (lf 8191291221909447508030) (lf 1400875)) (node (lf 127008023109831) (lf 8412724198492798189612) (lf 127008023109831) (lf 127008023109831)) (node (lf 53332689952801) (lf 1022398488668962828) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 9887652990688889487364) (lf 3424599) (lf 8191183113528157863958) (lf 9887652990688889487364)) (node (lf 8781505959783715651726) (lf 139646903238740) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 61029271347279) (lf 9150593962542034059310) (lf 61029271347279) (lf 61029271347279)) (node (lf 13282196222757367775272) (lf 1022408385884373028) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 99516071190675) (lf 8925921287) (lf 7231979448788838760480) (lf 99516071190675)) (node (lf 34638307680279) (lf 125356003328046) (lf 34638307680279) (lf 34638307680279)) (node (lf 51133264076883) (lf 112155823800374) (lf 51133264076883) (lf 51133264076883)) (node (lf 2023603) (lf 124809066119256) (lf 2023603) (lf 2023603))) (node (node (lf 10551960982613844475918) (lf 1035922481221517356) (lf 101166881374256) (lf 10551960982613844475918)) (node (lf 4228341807) (lf 126458199326806) (lf 4228341807) (lf 4228341807)) (node (lf 123709622509769) (lf 1008918473160163404) (lf 123709622509769) (lf 123709622509769)) (node (lf 114852565098911132447113276) (lf 8191029986742780477454) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1171591) (lf 3359031) (lf 8117396136133673811988) (lf 1171591)) (node (lf 1417261) (lf 1144016568389681157) (lf 8117504250012521594950) (lf 1417261)) (node (lf 7047159881) (lf 7600869301964008489006) (lf 7047159881) (lf 7047159881)) (node (lf 123709890961617) (lf 1022431474152505358) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 783705509597364358) (lf 3375461) (lf 8191246163922941165590) (lf 783705509597364358)) (node (lf 1450153) (lf 1135030260326170720) (lf 1450153) (lf 1450153)) (node (lf 131405666967695) (lf 1116991671687888948) (lf 131405666967695) (lf 131405666967695)) (node (lf 1859755) (lf 1022438072832983078) (lf 1859755) (lf 1859755))) (node (node (lf 1677910037) (lf 1089590) (lf 118757993938976) (lf 1677910037)) (node (lf 11511308765289616048152) (lf 139650057355316) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 102762974726248130400518164) (lf 1008923970718318646) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16980582645) (lf 7231790286609372577804) (lf 16980582645) (lf 16980582645))) (node (node (lf 8338730055520019054755) (lf 95666437783598) (lf 11812012080) (lf 8338730055520019054755)) (node (lf 12819308705) (lf 138555109113976) (lf 12819308705) (lf 12819308705)) (node (lf 14832722075) (lf 1008919572671791182) (lf 14832722075) (lf 14832722075)) (node (lf 140204243140798) (lf 87970459942926) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 598057) (lf 3309885) (lf 108861583835156) (lf 598057)) (node (lf 103915460010125) (lf 1135019265344110668) (lf 122060555403356) (lf 103915460010125)) (node (lf 13893197963) (lf 1135002771930923054) (lf 13893197963) (lf 13893197963)) (node (lf 1859779) (lf 1022431474555158548) (lf 1859779) (lf 1859779))) (node (node (lf 9731956877) (lf 3285391) (lf 91269800181786) (lf 9731956877)) (node (lf 33538930286629) (lf 1144040757645852679) (lf 33538930286629) (lf 33538930286629)) (node (lf 44535523155985) (lf 9371864822732938641460) (lf 44535523155985) (lf 44535523155985)) (node (lf 1958119) (lf 15235219512) (lf 1958119) (lf 1958119))) (node (node (lf 14563877013) (lf 14362001413) (lf 101166076067876) (lf 14563877013)) (node (lf 105016045559979) (lf 123157785346106) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610110881991) (lf 1144052852273938486) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798647) (lf 96766418878476) (lf 7986798647) (lf 7986798647))) (node (node (lf 8412526037914533249156) (lf 837768495663366196) (lf 8191291218610912624696) (lf 8412526037914533249156)) (node (lf 13356277955) (lf 8412526040109193527340) (lf 13356277955) (lf 13356277955)) (node (lf 16980386013) (lf 1117010363385823316) (lf 16980386013) (lf 16980386013)) (node (lf 3195149) (lf 101164599672846) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204357) (lf 3211553) (lf 8191327224318187470862) (lf 1204357)) (node (lf 3288670245) (lf 102263641554998) (lf 118759872987196) (lf 3288670245)) (node (lf 1026932878649892996) (lf 8265069181109560524844) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 140202833862863) (lf 9298276023513268551766) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 5033287691) (lf 3490127) (lf 8191075027137100775446) (lf 5033287691)) (node (lf 97318524477583) (lf 125353386082388) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724033677) (lf 9150512897748741242926) (lf 114912724033677) (lf 114912724033677)) (node (lf 1108016365720846534) (lf 1022431474957811738) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 10403111059) (lf 3473789) (lf 7969786161343779700768) (lf 10403111059)) (node (lf 6936804533563976614036) (lf 126455380754476) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101206729) (lf 9371981916323250487348) (lf 15101206729) (lf 15101206729)) (node (lf 974931) (lf 15235334214) (lf 974931) (lf 974931))) (node (node (lf 4228079639) (lf 17046741118) (lf 101166210285606) (lf 4228079639)) (node (lf 103916399665325) (lf 136353267253326) (lf 103916399665325) (lf 103916399665325)) (node (lf 66526426882133) (lf 9371954898024021098554) (lf 66526426882133) (lf 66526426882133)) (node (lf 1121531563521802424) (lf 7969660050658608447502) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 172037) (lf 3440943) (lf 87970862596116) (lf 172037)) (node (lf 3959808043) (lf 138546787041285) (lf 118760007204926) (lf 3959808043)) (node (lf 8486466157489772093574) (lf 9371954890327439704108) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 53332287299617) (lf 1022408384273760268) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 112711552835723) (lf 3178841) (lf 8191201127926667378710) (lf 112711552835723)) (node (lf 26941189365777) (lf 1035945570965700694) (lf 26941189365777) (lf 26941189365777)) (node (lf 100949364644900102929465414) (lf 9298185929530488422446) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 893003) (lf 1022431475628900388) (lf 893003) (lf 893003))) (node (node (lf 98966046916740) (lf 139647037456389) (lf 8191210140623480274976) (lf 98966046916740)) (node (lf 93696104730989123407855638) (lf 139649654702126) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51132995624981) (lf 1144026463994478646) (lf 51132995624981) (lf 51132995624981)) (node (lf 1108019663920054450) (lf 14764761180) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1297089471455625232) (lf 1144008871808172037) (lf 855780693203468336) (lf 1297089471455625232)) (node (lf 69823216672815) (lf 125359358771296) (lf 69823216672815) (lf 69823216672815)) (node (lf 136903762043033) (lf 1135019264605585484) (lf 136903762043033) (lf 136903762043033)) (node (lf 16980541628) (lf 8117261024846317568014) (lf 16980541628) (lf 16980541628)))) (node (node (node (lf 139271) (lf 3506487) (lf 7969840197942238478356) (lf 139271)) (node (lf 33538393350157) (lf 927853682350473292) (lf 120959567364166) (lf 33538393350157)) (node (lf 14027399365) (lf 8486313017503677579310) (lf 14027399365) (lf 14027399365)) (node (lf 1013431976714764496) (lf 1022438071222370318) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 927837190347636870) (lf 3506533) (lf 8191327228716233981974) (lf 927837190347636870)) (node (lf 3959857203) (lf 1117018060839911524) (lf 3959857203) (lf 3959857203)) (node (lf 122609439662223) (lf 837768492375031860) (lf 122609439662223) (lf 122609439662223)) (node (lf 7315693645) (lf 1022425978875985968) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214797333) (lf 12483338298) (lf 10738270240) (lf 2214797333)) (node (lf 136901614280857) (lf 688182) (lf 136901614280857) (lf 136901614280857)) (node (lf 52232775720983) (lf 1144031961552699446) (lf 52232775720983) (lf 52232775720983)) (node (lf 16980549813) (lf 8191029985643268849676) (lf 16980549813) (lf 16980549813))) (node (node (lf 88253503491431971867082756) (lf 1008901983103090734) (lf 8117414170323392626744) (lf 88253503491431971867082756)) (node (lf 12685025441) (lf 6862972516317008347180) (lf 12685025441) (lf 12685025441)) (node (lf 122060556353738) (lf 8412724217184495861838) (lf 122060556353738) (lf 122060556353738)) (node (lf 3260675) (lf 7010501416418004992014) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1253511) (lf 3227973) (lf 122055723565076) (lf 1253511)) (node (lf 846771849111306380) (lf 1026933973664432206) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535388921869) (lf 7896044228741662457902) (lf 44535388921869) (lf 44535388921869)) (node (lf 107598678076773038304280644) (lf 15234924564) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10805715085) (lf 3424627) (lf 103364428267546) (lf 10805715085)) (node (lf 33538661720085) (lf 1144050653720461432) (lf 33538661720085) (lf 33538661720085)) (node (lf 101553310987325458780586000) (lf 9371873829932193398836) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114718439) (lf 15235252284) (lf 17114718439) (lf 17114718439))) (node (node (lf 1269787) (lf 15033475168) (lf 7231979450987862016036) (lf 1269787)) (node (lf 103916399583387) (lf 138550948364346) (lf 103916399583387) (lf 103916399583387)) (node (lf 135804250415255) (lf 9298077849736501100602) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130775) (lf 8191210129628363997196) (lf 16712130775) (lf 16712130775))) (node (node (lf 30239724216359) (lf 98964972666932) (lf 118759604551736) (lf 30239724216359)) (node (lf 14161600707) (lf 9371756731943835041836) (lf 14161600707) (lf 14161600707)) (node (lf 1826911) (lf 1144037459110920276) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 8191201123528620867598) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 548869) (lf 3293461) (lf 8117423154432903200782) (lf 548869)) (node (lf 127005338427555) (lf 1026919680013271092) (lf 7969849227131725791292) (lf 127005338427555)) (node (lf 97926090784102505085681668) (lf 837764094328520748) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510338127) (lf 1135043453861691476) (lf 6510338127) (lf 6510338127))) (node (node (lf 1384581) (lf 3211591) (lf 7010456384819777716246) (lf 1384581)) (node (lf 26941189316623) (lf 1135020364117164039) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132458639373) (lf 9371783754641110941742) (lf 51132458639373) (lf 51132458639373)) (node (lf 134155788370084) (lf 855766399216762902) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 14027202705) (lf 3375481) (lf 118757591285786) (lf 14027202705)) (node (lf 101716973740197) (lf 1144052852877934716) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027448525) (lf 8265105214304626065460) (lf 14027448525) (lf 14027448525)) (node (lf 16040714415) (lf 124807321288766) (lf 16040714415) (lf 16040714415))) (node (node (lf 2214813719) (lf 15435874309) (lf 114360215797796) (lf 2214813719)) (node (lf 846779546229620890) (lf 123158993305676) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122609976533143) (lf 9298086856935755857978) (lf 122609976533143) (lf 122609976533143)) (node (lf 2039929) (lf 8117459182130410602508) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335431) (lf 3227941) (lf 9530310670) (lf 1335431)) (node (lf 7046897705) (lf 113258757996598) (lf 7969876249829001691198) (lf 7046897705)) (node (lf 98531217821732469624815622) (lf 1026915279752036396) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1144037465621446862) (lf 9372081019704308629600) (lf 1144037465621446862) (lf 1144037465621446862))) (node (node (lf 10403045515) (lf 3342673) (lf 7010501420816051503126) (lf 10403045515)) (node (lf 105015105904783) (lf 136347495596039) (lf 105015105904783) (lf 105015105904783)) (node (lf 990906280989769868) (lf 1035923578652622894) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 66527500755045) (lf 1022431475360464928) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7748434236364146507923) (lf 3408255) (lf 7969822190140798730272) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 11677384750) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5704933443) (lf 963872580610506806) (lf 5704933443) (lf 5704933443)) (node (lf 111830139851395718072385586) (lf 13959454800) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 4228046863) (lf 94566925910060) (lf 8117423167627042734118) (lf 4228046863)) (node (lf 16980091053) (lf 15301640276) (lf 16980091053) (lf 16980091053)) (node (lf 53332287332377) (lf 927853679062138956) (lf 53332287332377) (lf 53332287332377)) (node (lf 1007675) (lf 5903633721598635327502) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1351813) (lf 3244337) (lf 7231871355800711905300) (lf 1351813)) (node (lf 11611234443) (lf 102263507550266) (lf 8117459212916736180292) (lf 11611234443)) (node (lf 5973286983) (lf 9298194935630231552044) (lf 5973286983) (lf 5973286983)) (node (lf 12986944727638820388896) (lf 1022435872064864268) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 918828891447050372) (lf 3293533) (lf 8117423158830949711894) (lf 918828891447050372)) (node (lf 11879702701) (lf 1026943869269082208) (lf 11879702701) (lf 11879702701)) (node (lf 114912858300615) (lf 837768490630168628) (lf 114912858300615) (lf 114912858300615)) (node (lf 811051) (lf 15235055652) (lf 811051) (lf 811051))) (node (node (lf 84023517546404981246148614) (lf 11677319173) (lf 8117459193125526880288) (lf 84023517546404981246148614)) (node (lf 66524279136297) (lf 12080283700) (lf 66524279136297) (lf 66524279136297)) (node (lf 64327403610133) (lf 1144027563506122806) (lf 64327403610133) (lf 64327403610133)) (node (lf 8121131061) (lf 5534662810227242549260) (lf 8121131061) (lf 8121131061))) (node (node (lf 2617548835) (lf 95666437537838) (lf 7969930285327948841008) (lf 2617548835)) (node (lf 17114325167) (lf 126459138850916) (lf 17114325167) (lf 17114325167)) (node (lf 1117015867454570648) (lf 9371909871923351961676) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 14093884496544902529086) (lf 6493974567954688507918) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 204805) (lf 3309881) (lf 7969849205141493235732) (lf 204805)) (node (lf 97318390292645) (lf 1008918475777507404) (lf 8191345275000580702288) (lf 97318390292645)) (node (lf 5302214667) (lf 927837185984872494) (lf 5302214667) (lf 5302214667)) (node (lf 1013430876934635680) (lf 1022399588717477908) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 5435957263) (lf 3457383) (lf 10067181590) (lf 5435957263)) (node (lf 12550824099) (lf 1144039658134208517) (lf 12550824099) (lf 12550824099)) (node (lf 8781587041621250719886) (lf 7600977391653600460852) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1957999) (lf 1022421581366280248) (lf 1957999) (lf 1957999))) (node (node (lf 5973155865) (lf 13691314252) (lf 747687705076613156) (lf 5973155865)) (node (lf 34638710399003) (lf 16643981366) (lf 34638710399003) (lf 34638710399003)) (node (lf 103367511432038939215151174) (lf 1117018059967332406) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147495) (lf 87970325725196) (lf 8121147495) (lf 8121147495))) (node (node (lf 125905692565667) (lf 1116988374160179246) (lf 104465953177656) (lf 125905692565667)) (node (lf 104466222547104) (lf 810742494550982700) (lf 104466222547104) (lf 104466222547104)) (node (lf 1810525) (lf 9298194954321929224270) (lf 1810525) (lf 1810525)) (node (lf 3383707) (lf 7010510423617259749390) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548871) (lf 3277079) (lf 7969876223440722624526) (lf 548871)) (node (lf 1035923583082487942) (lf 1116991672560844852) (lf 7969876248729490063420) (lf 1035923583082487942)) (node (lf 112713432342723) (lf 9150422824656682041388) (lf 112713432342723) (lf 112713432342723)) (node (lf 8523604055) (lf 9298167937122211463254) (lf 8523604055) (lf 8523604055))) (node (node (lf 1646737) (lf 3375437) (lf 6789122477532624715798) (lf 1646737)) (node (lf 91277957943850287122169894) (lf 117656670355540) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939107644646129676) (lf 8265060175009817395246) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 57731273252903) (lf 1022435872735952918) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5570207763) (lf 3473785) (lf 6125057710773940551712) (lf 5570207763)) (node (lf 134702859493557) (lf 102266124582956) (lf 134702859493557) (lf 134702859493557)) (node (lf 123709085573265) (lf 9298122882434240004148) (lf 123709085573265) (lf 123709085573265)) (node (lf 15973613744) (lf 1022435875822960708) (lf 15973613744) (lf 15973613744))) (node (node (lf 2214780943) (lf 16644087928) (lf 11006705700) (lf 2214780943)) (node (lf 68723570860085) (lf 138552156323916) (lf 68723570860085) (lf 68723570860085)) (node (lf 8191327264458147414166) (lf 8265105217603160948794) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872496543863466033208) (lf 118756651761676) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1597579) (lf 3309863) (lf 8191029990041315360788) (lf 1597579)) (node (lf 11879653541) (lf 123154228576310) (lf 8191246185913173721150) (lf 11879653541)) (node (lf 127008023060679) (lf 8265105209906579554348) (lf 127008023060679) (lf 127008023060679)) (node (lf 53332690051105) (lf 9298276032309361573990) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 13624369291) (lf 3490133) (lf 91269531746326) (lf 13624369291)) (node (lf 7010555477762724118670) (lf 138546787287047) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523139655) (lf 9298122879135705120814) (lf 44535523139655) (lf 44535523139655)) (node (lf 66527500738633) (lf 124805308022816) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10182981044251920580612) (lf 3539327) (lf 8117414157129253093408) (lf 10182981044251920580612)) (node (lf 34638441930775) (lf 11677630510) (lf 34638441930775) (lf 34638441930775)) (node (lf 14430134419) (lf 1135009369000722486) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 999917871176597592) (lf 2007219) (lf 2007219))) (node (node (lf 10551960966120767406094) (lf 963864887183458348) (lf 118758396592166) (lf 10551960966120767406094)) (node (lf 34638576148527) (lf 17046683732) (lf 34638576148527) (lf 34638576148527)) (node (lf 103972048106303450790821912) (lf 9298086866831360507980) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 14020088513050675347516) (lf 7231799294908138962958) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 188423) (lf 3424565) (lf 7010591491709087449108) (lf 188423)) (node (lf 12550758563) (lf 1035930177802911802) (lf 8191345268403510935620) (lf 12550758563)) (node (lf 7047028805) (lf 810743594062610478) (lf 7047028805) (lf 7047028805)) (node (lf 123710025179345) (lf 1022405085873045518) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 3154239499) (lf 3440993) (lf 8191237156723686408214) (lf 3154239499)) (node (lf 11879686313) (lf 1035951068658057312) (lf 11879686313) (lf 11879686313)) (node (lf 114912858267791) (lf 963869282075590708) (lf 114912858267791) (lf 114912858267791)) (node (lf 1958091) (lf 1022431475763118118) (lf 1958091) (lf 1958091))) (node (node (lf 117657945956486) (lf 12080685108) (lf 114359947362336) (lf 117657945956486)) (node (lf 11511025036863824265240) (lf 126455917625396) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 102762974726248130400632852) (lf 126450682986550) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852564565) (lf 6493893502061884063756) (lf 7852564565) (lf 7852564565))) (node (node (lf 12013838499) (lf 918829990421299246) (lf 118759067680816) (lf 12013838499)) (node (lf 12819341489) (lf 136354877866086) (lf 12819341489) (lf 12819341489)) (node (lf 14967087315) (lf 9371981929517390020684) (lf 14967087315) (lf 14967087315)) (node (lf 140204310388959) (lf 7674566188674247294990) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 335889) (lf 3473723) (lf 7305793440084505690132) (lf 335889)) (node (lf 103915728511141) (lf 1117004866834595916) (lf 120960775323736) (lf 103915728511141)) (node (lf 13758980235) (lf 1026916379263418414) (lf 13758980235) (lf 13758980235)) (node (lf 811043) (lf 1022418280415428628) (lf 811043) (lf 811043))) (node (node (lf 3288604689) (lf 3391851) (lf 8191075029336124031002) (lf 3288604689)) (node (lf 31339638579221) (lf 1135033558861054054) (lf 31339638579221) (lf 31339638579221)) (node (lf 1712209) (lf 8412634130898297126964) (lf 1712209) (lf 1712209)) (node (lf 8523735119) (lf 1022435875017654328) (lf 8523735119) (lf 8523735119))) (node (node (lf 14563877015) (lf 688133) (lf 6936804524210208047140) (lf 14563877015)) (node (lf 94905178124558541550600218) (lf 113262180548666) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103367511432038389123694614) (lf 1144040757645852726) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523800663) (lf 7010510422517748121612) (lf 8523800663) (lf 8523800663))) (node (node (lf 125906229502117) (lf 1144009971319816197) (lf 8117459206319666413624) (lf 125906229502117)) (node (lf 4765294659) (lf 810742496564248620) (lf 4765294659) (lf 4765294659)) (node (lf 68725718556749) (lf 1008923970718318676) (lf 68725718556749) (lf 68725718556749)) (node (lf 3260681) (lf 7969786151448175050766) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548899) (lf 3440927) (lf 108861181181966) (lf 548899)) (node (lf 3288670247) (lf 1144013270325116980) (lf 114361826410556) (lf 3288670247)) (node (lf 8412634141899923931268) (lf 8412634126500250615852) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114603743) (lf 9150621006130030886998) (lf 17114603743) (lf 17114603743))) (node (node (lf 7379454317793767374980) (lf 3408207) (lf 7674566193072293806102) (lf 7379454317793767374980)) (node (lf 97318524510375) (lf 125351037140997) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724082829) (lf 927837186387722286) (lf 114912724082829) (lf 114912724082829)) (node (lf 108203214782563297027211302) (lf 124804636934166) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10403094675) (lf 3391869) (lf 7010510433512864399392) (lf 10403094675)) (node (lf 103915996881045) (lf 117659287601196) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101206733) (lf 9371954894725486215220) (lf 15101206733) (lf 15101206733)) (node (lf 958547) (lf 1022438074980466758) (lf 958547) (lf 958547))) (node (node (lf 6375612431) (lf 16912523388) (lf 7010591501604692099110) (lf 6375612431)) (node (lf 12685107381) (lf 123159127523406) (lf 12685107381) (lf 12685107381)) (node (lf 9076798001593970114710) (lf 8486511182484352008250) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905708437720) (lf 5903624714399380570126) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 7158066364012550996100) (lf 3522861) (lf 7010483405318030360596) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 126452763508790) (lf 114361960628286) (lf 3154485291)) (node (lf 7896134315035445444742) (lf 8486511174787770613804) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 53332555800657) (lf 1022399588180606988) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 9887797105876965343236) (lf 3473751) (lf 101165136543766) (lf 9887797105876965343236)) (node (lf 8781505959783715618958) (lf 1026938369496236037) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232238784527) (lf 9298167915131978907694) (lf 52232238784527) (lf 52232238784527)) (node (lf 13282196222757233557544) (lf 1022418281489170468) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 810731505810817156) (lf 9060384773) (lf 7674701306558673305632) (lf 810731505810817156)) (node (lf 30239992635415) (lf 126455514972206) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972369477) (lf 963882476215304246) (lf 48933972369477) (lf 48933972369477)) (node (lf 1859795) (lf 14496325720) (lf 1859795) (lf 1859795))) (node (node (lf 10551960982613441822734) (lf 1116987274514333740) (lf 103365904662576) (lf 10551960982613441822734)) (node (lf 69823216705583) (lf 136353804124246) (lf 69823216705583) (lf 69823216705583)) (node (lf 136904298930391) (lf 1026932871938080844) (lf 136904298930391) (lf 136904298930391)) (node (lf 14020088509751603462204) (lf 82472901722126) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1237127) (lf 3408183) (lf 101165002326036) (lf 1237127)) (node (lf 24741897609229) (lf 1144016568860000314) (lf 114362497499206) (lf 24741897609229)) (node (lf 13490512069) (lf 810743596075876398) (lf 13490512069) (lf 13490512069)) (node (lf 123709890961569) (lf 972855591482097678) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 927820697673220230) (lf 3391845) (lf 108861718052886) (lf 927820697673220230)) (node (lf 1450129) (lf 1135030259721961479) (lf 1450129) (lf 1450129)) (node (lf 122609439695047) (lf 1135006070465806388) (lf 122609439695047) (lf 122609439695047)) (node (lf 1663147) (lf 124805710676006) (lf 1663147) (lf 1663147))) (node (node (lf 2214797335) (lf 442375) (lf 8191345248612301635616) (lf 2214797335)) (node (lf 12416622761) (lf 12482723894) (lf 12416622761) (lf 12416622761)) (node (lf 1761367) (lf 1026938369496236086) (lf 1761367) (lf 1761367)) (node (lf 16712114405) (lf 81373255860236) (lf 16712114405) (lf 16712114405))) (node (node (lf 1351717) (lf 95666572001326) (lf 7010609525898806263864) (lf 1351717)) (node (lf 12819243169) (lf 139654620758136) (lf 12819243169) (lf 12819243169)) (node (lf 14967005387) (lf 1135020364117213262) (lf 14967005387) (lf 14967005387)) (node (lf 140203706269886) (lf 6125057700878335901710) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 79791760605869320014184452) (lf 3350935) (lf 8191327227616722354196) (lf 79791760605869320014184452)) (node (lf 846773498580123812) (lf 1144026463994478597) (lf 14764802140) (lf 846773498580123812)) (node (lf 1663171) (lf 1144009971319881774) (lf 1663171) (lf 1663171)) (node (lf 1859747) (lf 1022435872601735188) (lf 1859747) (lf 1859747))) (node (node (lf 10805715087) (lf 3482023) (lf 96767358402586) (lf 10805715087)) (node (lf 33538930286613) (lf 1144040758250029158) (lf 33538930286613) (lf 33538930286613)) (node (lf 53331750412361) (lf 8265069185507607035956) (lf 53331750412361) (lf 53331750412361)) (node (lf 2089199) (lf 1022431477239513148) (lf 2089199) (lf 2089199))) (node (node (lf 12416458905) (lf 14362001415) (lf 7010609514903689986084) (lf 12416458905)) (node (lf 105016045559963) (lf 125356808634426) (lf 105016045559963) (lf 105016045559963)) (node (lf 135804653084887) (lf 7600977394952135344186) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986667575) (lf 101164465455116) (lf 7986667575) (lf 7986667575))) (node (node (lf 8412526040113556504708) (lf 918833288956182580) (lf 114361557975096) (lf 8412526040113556504708)) (node (lf 13624713411) (lf 8486313016404165951532) (lf 13624713411) (lf 13624713411)) (node (lf 16980353229) (lf 1135024762163740756) (lf 16980353229) (lf 16980353229)) (node (lf 3244301) (lf 7010609502809062080526) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335429) (lf 3244321) (lf 118756785979406) (lf 1335429)) (node (lf 3825541157) (lf 112155286749189) (lf 8191345264005464424508) (lf 3825541157)) (node (lf 1630279) (lf 8412643133699505373228) (lf 1630279) (lf 1630279)) (node (lf 14967038159) (lf 9372081014206750490710) (lf 14967038159) (lf 14967038159))) (node (node (lf 9597722763) (lf 3211601) (lf 87970996813846) (lf 9597722763)) (node (lf 105015240155279) (lf 126452763508820) (lf 105015240155279) (lf 105015240155279)) (node (lf 121510062301325) (lf 9298086850338686091310) (lf 121510062301325) (lf 121510062301325)) (node (lf 1108016365720846502) (lf 1022408385615937568) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 12013723795) (lf 3506557) (lf 8191147090228696973344) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 136350985551916) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101206673) (lf 9372080995515052818484) (lf 15101206673) (lf 15101206673)) (node (lf 974899) (lf 1022435876628267088) (lf 974899) (lf 974899))) (node (node (lf 6375563287) (lf 17046683655) (lf 7010609516003201613862) (lf 6375563287)) (node (lf 139100906021045) (lf 138552290541646) (lf 139100906021045) (lf 139100906021045)) (node (lf 66526963769431) (lf 9298185936127558189114) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905708208312) (lf 8117234003248553295886) (lf 136905708208312) (lf 136905708208312)))) (node (node (node (lf 303109) (lf 3457327) (lf 7010501419716539875348) (lf 303109)) (node (lf 3154468875) (lf 138547391594550) (lf 120959030493246) (lf 3154468875)) (node (lf 8486466157489704943750) (lf 8486529189186280128556) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 12986944728738600517712) (lf 1022421578413490188) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112711552868493) (lf 3211609) (lf 103364159832086) (lf 112711552868493)) (node (lf 11215841098488869093392) (lf 1035945571099918422) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 100949364581849158054887438) (lf 9371972905825460846638) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 892971) (lf 972867686110003236) (lf 892971) (lf 892971))) (node (node (lf 98966248267908) (lf 11543085061) (lf 855771897110446112) (lf 98966248267908)) (node (lf 93696104730989123407757334) (lf 12080037940) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 46734814781461) (lf 113255335444534) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 15235514460) (lf 2007157) (lf 2007157))) (node (node (lf 15100813465) (lf 1144008872278605868) (lf 104465416306736) (lf 15100813465)) (node (lf 8523341879) (lf 126458870415456) (lf 8523341879) (lf 8523341879)) (node (lf 136904298930377) (lf 1144026463994544204) (lf 136904298930377) (lf 136904298930377)) (node (lf 16980345020) (lf 8191048001141289992206) (lf 16980345020) (lf 16980345020)))) (node (node (node (lf 204807) (lf 3522871) (lf 8117414150532183326740) (lf 204807)) (node (lf 33538124849165) (lf 927853682484691020) (lf 122059079008326) (lf 33538124849165)) (node (lf 14564270277) (lf 9297969756748374245422) (lf 14564270277) (lf 14564270277)) (node (lf 8302034753247350751392) (lf 124804100063246) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1187857) (lf 3539301) (lf 118757322850326) (lf 1187857)) (node (lf 3959873587) (lf 1117018059967332359) (lf 3959873587) (lf 3959873587)) (node (lf 131405532684431) (lf 7896044232040197341236) (lf 131405532684431) (lf 131405532684431)) (node (lf 7315693613) (lf 1022435874480783408) (lf 7315693613) (lf 7315693613))) (node (node (lf 3825410069) (lf 12482723847) (lf 6789149506826970382372) (lf 3825410069)) (node (lf 16711622825) (lf 14362001462) (lf 16711622825) (lf 16711622825)) (node (lf 48934106488855) (lf 1117015860944044086) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443547829) (lf 82472767504396) (lf 16443547829) (lf 16443547829))) (node (node (lf 88255274378863047984037892) (lf 1026916381478387758) (lf 103366441533496) (lf 88255274378863047984037892)) (node (lf 12416589985) (lf 783720898799976492) (lf 12416589985) (lf 12416589985)) (node (lf 122060556353690) (lf 9298167932724164952142) (lf 122060556353690) (lf 122060556353690)) (node (lf 3416479) (lf 7231862345302922264590) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1384583) (lf 3260741) (lf 9932963860) (lf 1384583)) (node (lf 846773498580074636) (lf 1026933973798649934) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 42336231399437) (lf 8264979110216524578862) (lf 42336231399437) (lf 42336231399437)) (node (lf 107598678076773038304280612) (lf 1022405086409916438) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 11879456909) (lf 3473779) (lf 8191210137324945391642) (lf 11879456909)) (node (lf 93091568025198314593337380) (lf 1144050653250650119) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12396576851988690042896) (lf 963869282075836468) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16040911055) (lf 12617474108) (lf 16040911055) (lf 16040911055))) (node (node (lf 1270046982567772170) (lf 15033171975) (lf 8191210142822503530532) (lf 1270046982567772170)) (node (lf 105015911211163) (lf 139650460008506) (lf 105015911211163) (lf 105015911211163)) (node (lf 122609976631495) (lf 9371864826031473524794) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114783975) (lf 855760901994168332) (lf 17114783975) (lf 17114783975))) (node (node (lf 56628003282983) (lf 98961684070407) (lf 120958627840056) (lf 56628003282983)) (node (lf 8338874188302428700867) (lf 837764092583657516) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690001999) (lf 1135032458745249876) (lf 53332690001999) (lf 53332690001999)) (node (lf 3178773) (lf 103363622961166) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 90119) (lf 3326229) (lf 8191210130727875624974) (lf 90119)) (node (lf 783718705347707014) (lf 1026919677798285319) (lf 8191210156016643063868) (lf 783718705347707014)) (node (lf 97926681079912863791333380) (lf 7896044227642150830124) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8523620447) (lf 1144050653250650196) (lf 8523620447) (lf 8523620447))) (node (node (lf 1646725) (lf 3260743) (lf 8117261029244364079126) (lf 1646725)) (node (lf 34637904994319) (lf 1135020364855738446) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939109294114947140) (lf 7600977388355065577518) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 125909249589412) (lf 1022425977131155478) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1204243) (lf 3408249) (lf 8191345245313766752282) (lf 1204243)) (node (lf 103915996995749) (lf 95669054717996) (lf 103915996995749) (lf 103915996995749)) (node (lf 123709085573321) (lf 8412679166894570913844) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040730801) (lf 12751495230) (lf 16040730801) (lf 16040730801))) (node (node (lf 2214813711) (lf 15435874311) (lf 118758262374436) (lf 2214813711)) (node (lf 855786745484361882) (lf 125358016593996) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 135804653068439) (lf 9371873833230728282170) (lf 135804653068439) (lf 135804653068439)) (node (lf 66527500640313) (lf 108861046964236) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1597575) (lf 3260709) (lf 5903633724897170210836) (lf 1597575)) (node (lf 11342766245) (lf 5637586949) (lf 8191237178713918963774) (lf 11342766245)) (node (lf 98531217821735768226848774) (lf 1035922479140995116) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1843297) (lf 9298194966416557129828) (lf 1843297) (lf 1843297))) (node (node (lf 11476787339) (lf 3375445) (lf 90170020102166) (lf 11476787339)) (node (lf 105015105872015) (lf 136348502523988) (lf 105015105872015) (lf 105015105872015)) (node (lf 990904631520952460) (lf 1135002771931168814) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 57731273498697) (lf 1022435873407041568) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1220629) (lf 3441023) (lf 8191183119025716002848) (lf 1220629)) (node (lf 31339772796967) (lf 102266258800686) (lf 31339772796967) (lf 31339772796967)) (node (lf 5704933395) (lf 1008908577555300406) (lf 5704933395) (lf 5704933395)) (node (lf 2023669) (lf 15235416144) (lf 2023669) (lf 2023669))) (node (node (lf 6375530511) (lf 837764097616855084) (lf 855775195645329446) (lf 6375530511)) (node (lf 139100905971885) (lf 15435874388) (lf 139100905971885) (lf 139100905971885)) (node (lf 66526426865689) (lf 7896134317226884448332) (lf 66526426865689) (lf 66526426865689)) (node (lf 2072701) (lf 6051207674188580175886) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1613957) (lf 3260721) (lf 91269397528596) (lf 1613957)) (node (lf 11745452195) (lf 1008908577555300357) (lf 8191291225207982391364) (lf 11745452195)) (node (lf 7047028807) (lf 9371981911925203976236) (lf 7047028807) (lf 7047028807)) (node (lf 123710025212121) (lf 1022439170599796748) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 918828891648401540) (lf 3318163) (lf 8191210135125922136086) (lf 918828891648401540)) (node (lf 11879702701) (lf 1026943867054456839) (lf 11879702701) (lf 11879702701)) (node (lf 122609573945547) (lf 918833285130797108) (lf 122609573945547) (lf 122609573945547)) (node (lf 614443) (lf 1022418281623388198) (lf 614443) (lf 614443))) (node (node (lf 83573018345606) (lf 11678031918) (lf 7969930276531855818784) (lf 83573018345606)) (node (lf 66524279136281) (lf 117659824472116) (lf 66524279136281) (lf 66524279136281)) (node (lf 51132995510293) (lf 117653516222518) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389566565) (lf 5903597691702104670220) (lf 8389566565) (lf 8389566565))) (node (node (lf 87650737709102135901454371) (lf 837765192095219717) (lf 8191291214212866113584) (lf 87650737709102135901454371)) (node (lf 140200551866543) (lf 136354743648356) (lf 140200551866543) (lf 140200551866543)) (node (lf 1117012018962432152) (lf 8412724216084984234060) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 14093884496544902398014) (lf 6936696425724523053070) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 335877) (lf 3359035) (lf 8191210134026410508308) (lf 335877)) (node (lf 97318390292621) (lf 1026932874287022156) (lf 120960238452816) (lf 97318390292621)) (node (lf 12175202411205714526218) (lf 95663149203502) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 827491) (lf 1022405086275698708) (lf 827491) (lf 827491))) (node (node (lf 2214731789) (lf 3260777) (lf 6789122479731647971354) (lf 2214731789)) (node (lf 12550824083) (lf 1144039658604183652) (lf 12550824083) (lf 12550824083)) (node (lf 8781650092566125297806) (lf 918833285667848244) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523735143) (lf 882806688678707256) (lf 8523735143) (lf 8523735143))) (node (node (lf 10268893333) (lf 13825064965) (lf 91270471270436) (lf 10268893333)) (node (lf 33539064487979) (lf 16912449590) (lf 33539064487979) (lf 33539064487979)) (node (lf 103367511432038939215151126) (lf 1144039658134208566) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147479) (lf 6125057699778824273932) (lf 8121147479) (lf 8121147479))) (node (node (lf 125906229436579) (lf 1135002771930857477) (lf 7969876246530466807864) (lf 125906229436579)) (node (lf 104465954111648) (lf 6862999537914772619308) (lf 104465954111648) (lf 104465954111648)) (node (lf 53332555767885) (lf 9371981930616901648462) (lf 53332555767885) (lf 53332555767885)) (node (lf 3178761) (lf 7305658328797149446158) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 155659) (lf 3293463) (lf 8191237152325639897102) (lf 155659)) (node (lf 1035923583015338118) (lf 1116991671687872519) (lf 8117450201319434911804) (lf 1035923583015338118)) (node (lf 125907840311491) (lf 9297996777246626889772) (lf 125907840311491) (lf 125907840311491)) (node (lf 8523604047) (lf 9371954913417183887446) (lf 8523604047) (lf 8523604047))) (node (node (lf 1384601) (lf 3457357) (lf 6936696430122569564182) (lf 1384601)) (node (lf 91277957943850287122169870) (lf 117656804573268) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114897932) (lf 8412634127599762243630) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 108203214782563847118798918) (lf 972859991139221526) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1812127763) (lf 3187075) (lf 7010501426313609642016) (lf 1812127763)) (node (lf 101716973625493) (lf 112161729380396) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027448465) (lf 8412724202890844700724) (lf 14027448465) (lf 14027448465)) (node (lf 15973613744) (lf 15235317828) (lf 15973613744) (lf 15973613744))) (node (node (lf 4228128791) (lf 16643981319) (lf 7010555472807673069606) (lf 4228128791)) (node (lf 68723570860077) (lf 139651667968076) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076798002144061571222) (lf 8412679170193105797178) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872496542763149099064) (lf 8191345237617185357836) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1335443) (lf 3375405) (lf 82473304375316) (lf 1335443)) (node (lf 12416524453) (lf 123154362794038) (lf 108864402407486) (lf 12416524453)) (node (lf 118211393151171) (lf 9150548925446248644652) (lf 118211393151171) (lf 118211393151171)) (node (lf 53332690018385) (lf 9372081023002843512934) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 7453250302387237781643) (lf 3359063) (lf 96767089967126) (lf 7453250302387237781643)) (node (lf 8781505959783715651750) (lf 138547525812308) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232238784583) (lf 8412724199592309817390) (lf 52232238784583) (lf 52232238784583)) (node (lf 66527500738601) (lf 10738229280) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 83418980840614172431630340) (lf 1105925) (lf 8191201133424225517600) (lf 83418980840614172431630340)) (node (lf 31339772698647) (lf 117659421818926) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728707) (lf 1144016568389681206) (lf 1728707) (lf 1728707)) (node (lf 2023651) (lf 1022439175700070488) (lf 2023651) (lf 2023651))) (node (node (lf 10551960982613844508694) (lf 1008900883591462956) (lf 120957419880486) (lf 10551960982613844508694)) (node (lf 4228341815) (lf 123159664394326) (lf 4228341815) (lf 4228341815)) (node (lf 103972048137830297584074776) (lf 9371873843126332932172) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 14020088513050675216444) (lf 7674521152677973508110) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 319495) (lf 3473717) (lf 7231952420594004721684) (lf 319495)) (node (lf 12550758539) (lf 1116994971095728186) (lf 120959433146436) (lf 12550758539)) (node (lf 5973352521) (lf 6862999539014284247086) (lf 5973352521) (lf 5973352521)) (node (lf 123710025179297) (lf 1022407284896333838) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 5301985295) (lf 3490145) (lf 107762206408726) (lf 5301985295)) (node (lf 11879686289) (lf 1117015861816655968) (lf 11879686289) (lf 11879686289)) (node (lf 131406606508239) (lf 1008905279020384308) (lf 131406606508239) (lf 131406606508239)) (node (lf 1958059) (lf 972868785621631014) (lf 1958059) (lf 1958059))) (node (node (lf 117657878806662) (lf 12080021511) (lf 8117540257918819696672) (lf 117657878806662)) (node (lf 94300641405253634983526424) (lf 136351522422836) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 102762974708232082422267924) (lf 136347495596086) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7852564533) (lf 8190993956846249820172) (lf 7852564533) (lf 7852564533))) (node (node (lf 11476983971) (lf 927837189676056622) (lf 120958090969136) (lf 11476983971)) (node (lf 12819341473) (lf 138553901154406) (lf 12819341473) (lf 12819341473)) (node (lf 14967087259) (lf 9372081008709192351820) (lf 14967087259) (lf 14967087259)) (node (lf 140204243271902) (lf 8117288046444081840142) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 598033) (lf 3522875) (lf 882786897804951572) (lf 598033)) (node (lf 97318390243469) (lf 1135019264605519877) (lf 122060286967896) (lf 97318390243469)) (node (lf 13893198019) (lf 1035923578652377134) (lf 13893198019) (lf 13893198019)) (node (lf 1876195) (lf 1022420479438716948) (lf 1876195) (lf 1876195))) (node (node (lf 5436088337) (lf 3457387) (lf 87971265249306) (lf 5436088337)) (node (lf 33538661834773) (lf 1135033558995271782) (lf 33538661834773) (lf 33538661834773)) (node (lf 44535523156041) (lf 8486421107193269551156) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523735087) (lf 124806918635576) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805780629) (lf 1089620) (lf 7010591500505180471332) (lf 10805780629)) (node (lf 94905178115550791936065562) (lf 12482936890) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610110882003) (lf 1135043453861691446) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800631) (lf 7231871351402665394188) (lf 8523800631) (lf 8523800631))) (node (node (lf 6641602578041397330052) (lf 1144009971790233646) (lf 108863999754296) (lf 6641602578041397330052)) (node (lf 5033730115) (lf 7896017206044386557996) (lf 5033730115) (lf 5033730115)) (node (lf 1567305453124878412) (lf 1026938369496236116) (lf 1567305453124878412) (lf 1567305453124878412)) (node (lf 3293449) (lf 96766553096206) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490079) (lf 114358739402766) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 1144013270459334708) (lf 8117540273311982485564) (lf 3825541159)) (node (lf 1026930679425286276) (lf 9298077842039919706156) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123710025162959) (lf 9298194958719975735382) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 1006739467) (lf 3440975) (lf 7969714098252183502870) (lf 1006739467)) (node (lf 97318524510351) (lf 125353251864660) (lf 97318524510351) (lf 97318524510351)) (node (lf 112713566560397) (lf 8265069182209072152622) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407143297191) (lf 10067140630) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12013707411) (lf 3416479) (lf 91270202834976) (lf 12013707411)) (node (lf 134702859460773) (lf 123156845821996) (lf 134702859460773) (lf 134702859460773)) (node (lf 123709085556881) (lf 9298185932829023305780) (lf 123709085556881) (lf 123709085556881)) (node (lf 958515) (lf 1022439174492110918) (lf 958515) (lf 958515))) (node (node (lf 6375858209) (lf 16912539772) (lf 7231952430489609371686) (lf 6375858209)) (node (lf 12685107373) (lf 125358150811726) (lf 12685107373) (lf 12685107373)) (node (lf 1777753) (lf 9150593969139103825978) (lf 1777753) (lf 1777753)) (node (lf 136905708437688) (lf 6051198666989325418510) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 1089541) (lf 3359023) (lf 7969714097152671875092) (lf 1089541)) (node (lf 3959791659) (lf 126452897726518) (lf 8191327250706466537534) (lf 3959791659)) (node (lf 8486430125394151096454) (lf 9150593961442522431532) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 53332555800609) (lf 1022401787203895308) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 81000834017446539126980612) (lf 3490135) (lf 7010609507207108591638) (lf 81000834017446539126980612)) (node (lf 8781505959233624260750) (lf 1026938369496236039) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 43435743043599) (lf 9371954891426951331886) (lf 43435743043599) (lf 43435743043599)) (node (lf 909421) (lf 1022420480512458788) (lf 909421) (lf 909421))) (node (node (lf 83572884127876) (lf 8926167047) (lf 7969849211738563002400) (lf 83572884127876)) (node (lf 34638307581975) (lf 136351119769646) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972369429) (lf 1026932871938015286) (lf 48933972369429) (lf 48933972369429)) (node (lf 1859763) (lf 15235481688) (lf 1859763) (lf 1859763))) (node (node (lf 1318945) (lf 1135001672419213317) (lf 7231979457584931782704) (lf 1318945)) (node (lf 8523341883) (lf 138552827412566) (lf 8523341883) (lf 8523341883)) (node (lf 123709622509721) (lf 1035940071327039564) (lf 123709622509721) (lf 123709622509721)) (node (lf 139104664395965) (lf 5903651735997144842254) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1368199) (lf 3424567) (lf 7010609506107596963860) (lf 1368199)) (node (lf 33538393350181) (lf 1144016568994218042) (lf 8117540278809540624454) (lf 33538393350181)) (node (lf 14027399367) (lf 7896017207143898185774) (lf 14027399367) (lf 14027399367)) (node (lf 123709890896033) (lf 1022435872199081998) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 7600842263877932630150) (lf 3424613) (lf 114359276273686) (lf 7600842263877932630150)) (node (lf 1466419) (lf 1135030260460388448) (lf 1466419) (lf 1466419)) (node (lf 113813078204559) (lf 1144013269854765108) (lf 113813078204559) (lf 113813078204559)) (node (lf 130857051963562) (lf 15235072038) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 3825410071) (lf 1105974) (lf 120957017227296) (lf 3825410071)) (node (lf 12416622745) (lf 13690830902) (lf 12416622745) (lf 12416622745)) (node (lf 48934106587159) (lf 1117010363385823286) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712114357) (lf 5903633720499123699724) (lf 16712114357) (lf 16712114357))) (node (node (lf 55528894308389) (lf 963865983540641797) (lf 7231970454783723536440) (lf 55528894308389)) (node (lf 12685090993) (lf 139654889193596) (lf 12685090993) (lf 12685090993)) (node (lf 14967005339) (lf 8265105228598277226574) (lf 14967005339) (lf 14967005339)) (node (lf 1148553160883421374) (lf 6789140487533087719438) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1106053) (lf 3547567) (lf 118757188632596) (lf 1106053)) (node (lf 792728653582860428) (lf 1144026464464650316) (lf 14899019870) (lf 792728653582860428)) (node (lf 1663115) (lf 7600896323561772761134) (lf 1663115) (lf 1663115)) (node (lf 1876069) (lf 1022438071625023508) (lf 1876069) (lf 1876069))) (node (node (lf 11879456911) (lf 3359091) (lf 8191183115727181119514) (lf 11879456911)) (node (lf 31339638464533) (lf 1135043453861691397) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750412305) (lf 8486430114392524308532) (lf 53331750412305) (lf 53331750412305)) (node (lf 1958095) (lf 1022438074309378108) (lf 1958095) (lf 1958095))) (node (node (lf 14563942553) (lf 14362402902) (lf 8117414159328276348964) (lf 14563942553)) (node (lf 103916399648939) (lf 126456320278586) (lf 103916399648939) (lf 103916399648939)) (node (lf 122610110881943) (lf 7896125300132025040954) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114800375) (lf 103363488743436) (lf 17114800375) (lf 17114800375))) (node (node (lf 8412526040113757855876) (lf 918833289090400308) (lf 8117540271112959230008) (lf 8412526040113757855876)) (node (lf 14161584323) (lf 9150395803058917769260) (lf 14161584323) (lf 14161584323)) (node (lf 139103322218701) (lf 1035951066443415636) (lf 139103322218701) (lf 139103322218701)) (node (lf 3260685) (lf 7969840194643703595022) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1597573) (lf 3277089) (lf 8191345238716696985614) (lf 1597573)) (node (lf 7046766629) (lf 112159112134710) (lf 120958896275516) (lf 7046766629)) (node (lf 56630687899719) (lf 9298086849239174463532) (lf 56630687899719) (lf 56630687899719)) (node (lf 17114587351) (lf 8486529217773582450784) (lf 17114587351) (lf 17114587351))) (node (node (lf 10403029131) (lf 3244369) (lf 6125057705276382412822) (lf 10403029131)) (node (lf 131404458762415) (lf 126452897726548) (lf 131404458762415) (lf 131404458762415)) (node (lf 121509793800333) (lf 963865983540953134) (lf 121509793800333) (lf 121509793800333)) (node (lf 1071983720075411622) (lf 1022413883174158368) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 14161207443) (lf 3539325) (lf 96767761055776) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 138550008840236) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8265082710607389065360) (lf 918836583665713206) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 811091) (lf 1022438075651555408) (lf 811091) (lf 811091))) (node (node (lf 4228079631) (lf 17046757502) (lf 103365233573926) (lf 4228079631)) (node (lf 139100906021037) (lf 139651802185806) (lf 139100906021037) (lf 139100906021037)) (node (lf 66526426882121) (lf 9371972912422530613306) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905573990584) (lf 8191020979543525720078) (lf 136905573990584) (lf 136905573990584)))) (node (node (node (lf 565253) (lf 3522863) (lf 90169885884436) (lf 565253)) (node (lf 11745468587) (lf 139646903238710) (lf 999903577860980798) (lf 11745468587)) (node (lf 1646665) (lf 9298185928430976794668) (lf 1646665) (lf 1646665)) (node (lf 12986944728738600517664) (lf 1022424876948422668) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 774698310208405636) (lf 3227993) (lf 7231979443291280621590) (lf 774698310208405636)) (node (lf 11215841098488869093392) (lf 1135024762163740677) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 100949364644900102929465358) (lf 9298194936729743179822) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 909411) (lf 1022435873675477028) (lf 909411) (lf 909411))) (node (node (lf 1237015) (lf 11543814188) (lf 104464342564896) (lf 1237015)) (node (lf 93696104730988573316399126) (lf 102266661453876) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 51133264076869) (lf 1008919572671742006) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389599349) (lf 14898978910) (lf 8389599349) (lf 8389599349))) (node (node (lf 15100813457) (lf 1144008872412823596) (lf 107763951239216) (lf 15100813457)) (node (lf 8523341871) (lf 136354475212896) (lf 8523341871) (lf 8523341871)) (node (lf 136904298930329) (lf 8265105227498765598796) (lf 136904298930329) (lf 136904298930329)) (node (lf 139104597278908) (lf 84671925010446) (lf 139104597278908) (lf 139104597278908)))) (node (node (node (lf 335879) (lf 3211577) (lf 8191201126827155750932) (lf 335879)) (node (lf 90673421238059478307651620) (lf 112159112200268) (lf 8117540284307098763344) (lf 90673421238059478307651620)) (node (lf 14564335817) (lf 9371756733043346669614) (lf 14564335817) (lf 14564335817)) (node (lf 1013431976714764448) (lf 9530269710) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1140973581) (lf 3359079) (lf 8191345243114743496726) (lf 1140973581)) (node (lf 12550840499) (lf 1135032458745249797) (lf 12550840499) (lf 12550840499)) (node (lf 131406606491791) (lf 8264979113515059462196) (lf 131406606491791) (lf 131406606491791)) (node (lf 8389501005) (lf 1022438073504071728) (lf 8389501005) (lf 8389501005))) (node (node (lf 5972893717) (lf 12483354682) (lf 6936723459416915230756) (lf 5972893717)) (node (lf 16711622809) (lf 15033172022) (lf 16711622809) (lf 16711622809)) (node (lf 47834326425623) (lf 1135030259721961526) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135043461982748852) (lf 6051252709085342334988) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 88255274414891845003001860) (lf 1026916381612605486) (lf 7231979461982978293816) (lf 88255274414891845003001860)) (node (lf 855787295642878112) (lf 8264925065921484406828) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 122060556288154) (lf 9371954909019137376334) (lf 122060556288154) (lf 122060556288154)) (node (lf 3482023) (lf 7305649321597894688782) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1646727) (lf 3293509) (lf 5903651740395191353366) (lf 1646727)) (node (lf 1433647) (lf 1117005965339246599) (lf 1433647) (lf 1433647)) (node (lf 51132727140421) (lf 8412553062806469427246) (lf 51132727140421) (lf 51132727140421)) (node (lf 107598678076771388835266596) (lf 1022407285433204758) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 14026940557) (lf 3506547) (lf 104463939911706) (lf 14026940557)) (node (lf 93091568025198314593337364) (lf 1144050653854679160) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12396644407632502259728) (lf 1008905279020630068) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16040911023) (lf 1022431477373730878) (lf 16040911023) (lf 16040911023))) (node (node (lf 12550627475) (lf 15033491552) (lf 855774096133701668) (lf 12550627475)) (node (lf 855787295844221098) (lf 113263388508236) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122609976631447) (lf 927843783457488954) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114783959) (lf 104463000387596) (lf 17114783959) (lf 17114783959))) (node (node (lf 56628540203047) (lf 963869285229969460) (lf 122058139484216) (lf 56628540203047)) (node (lf 1613893) (lf 1116987273641377836) (lf 1613893) (lf 1613893)) (node (lf 69825498701911) (lf 1144039658134208596) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195157) (lf 7231979438893234110478) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 155655) (lf 3162391) (lf 855762001505796110) (lf 155655)) (node (lf 8486285992611741450374) (lf 1035926879268028468) (lf 855787290273235004) (lf 8486285992611741450374)) (node (lf 97926681115941660810297348) (lf 8264979109117012951084) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 69825364418639) (lf 8412724221582542372950) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 1253521) (lf 3342663) (lf 8191048005539336503318) (lf 1253521)) (node (lf 34637770711055) (lf 1144027563506122757) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344237589254090412032012) (lf 918829987132964910) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1099004218327990436) (lf 1022431474689376278) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1543675923) (lf 3424633) (lf 120956614574106) (lf 1543675923)) (node (lf 103916265447589) (lf 98967589650476) (lf 103916265447589) (lf 103916265447589)) (node (lf 14027448521) (lf 8486466143189543338036) (lf 14027448521) (lf 14027448521)) (node (lf 1949904) (lf 15235268670) (lf 1949904) (lf 1949904))) (node (node (lf 4228128795) (lf 15436144742) (lf 120957285662756) (lf 4228128795)) (node (lf 1548349) (lf 126457528238156) (lf 1548349) (lf 1548349)) (node (lf 135804116066455) (lf 1008908577555513402) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543863466164312) (lf 8191291194421656813580) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1204363) (lf 3309861) (lf 6124994653782087483412) (lf 1204363)) (node (lf 11879653543) (lf 8926167094) (lf 882809987549134910) (lf 11879653543)) (node (lf 118211393167559) (lf 1116987273641623596) (lf 118211393167559) (lf 118211393167559)) (node (lf 53332690051161) (lf 9372063007504822370404) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 13624270987) (lf 3391829) (lf 6494001593950499291158) (lf 13624270987)) (node (lf 131403384938639) (lf 138546787287045) (lf 131403384938639) (lf 131403384938639)) (node (lf 990906280989720716) (lf 8265105211006091182126) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 66527500755017) (lf 1022438072430329888) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 46732801155093) (lf 3473791) (lf 101165807632416) (lf 46732801155093)) (node (lf 31339772796951) (lf 112161863598126) (lf 31339772796951) (lf 31339772796951)) (node (lf 1761491) (lf 1026922976333217846) (lf 1761491) (lf 1761491)) (node (lf 2007267) (lf 990910671921840216) (lf 2007267) (lf 2007267))) (node (node (lf 6375858199) (lf 927836090164428844) (lf 104464745218086) (lf 6375858199)) (node (lf 1135011022429913260) (lf 16643981396) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 66526963769417) (lf 8412643151291691417676) (lf 66526963769417) (lf 66526963769417)) (node (lf 68726792364093) (lf 6936651389728249266190) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1105927) (lf 3309873) (lf 96766955749396) (lf 1105927)) (node (lf 12550791339) (lf 1026922978548154426) (lf 114362363281476) (lf 12550791339)) (node (lf 5436416069) (lf 9372062976718496792620) (lf 5436416069) (lf 5436416069)) (node (lf 123710025212113) (lf 124803965845516) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1171471) (lf 3375457) (lf 104463671476246) (lf 1171471)) (node (lf 1450159) (lf 1026943869403299936) (lf 1450159) (lf 1450159)) (node (lf 114912858300559) (lf 927840484519755828) (lf 114912858300559) (lf 114912858300559)) (node (lf 109412288176133264657432618) (lf 1022424878693253158) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 963853893275631750) (lf 11678048302) (lf 8117504229121800667168) (lf 963853893275631750)) (node (lf 66524279119913) (lf 123157382692916) (lf 66524279119913) (lf 66524279119913)) (node (lf 64327672045589) (lf 123151745450038) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389566549) (lf 6051171644292049518604) (lf 8389566549) (lf 8389566549))) (node (node (lf 11208532131) (lf 837765197128482862) (lf 114361021104176) (lf 11208532131)) (node (lf 139650796044462) (lf 138553766936676) (lf 139650796044462) (lf 139650796044462)) (node (lf 9150593986187843141784) (lf 9298167931624653324364) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 14093884496544365527102) (lf 7010483402019495477262) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 598021) (lf 3391803) (lf 855765300040679444) (lf 598021)) (node (lf 95119232770189) (lf 1035940073407561804) (lf 122059750096976) (lf 95119232770189)) (node (lf 13893214411) (lf 963865983540707374) (lf 13893214411) (lf 13893214411)) (node (lf 843875) (lf 1022407285298987028) (lf 843875) (lf 843875))) (node (node (lf 3288473613) (lf 3309929) (lf 7010483408616565243930) (lf 3288473613)) (node (lf 837768498751226002) (lf 1144039658738401380) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8781650092566125265038) (lf 7896125296833490157620) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449927759) (lf 1022431476971077688) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805780631) (lf 13825064967) (lf 7010555471708161441828) (lf 10805780631)) (node (lf 94905178124558541550665770) (lf 17046683702) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103367511405016791359471638) (lf 1117019159478976566) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147447) (lf 7010501415318493364236) (lf 8121147447) (lf 8121147447))) (node (node (lf 99517413531813) (lf 1135002772535476270) (lf 8117450199120411656248) (lf 99517413531813)) (node (lf 103366442483872) (lf 7527082324569524437036) (lf 103366442483872) (lf 103366442483872)) (node (lf 68725987057749) (lf 9298276019115222040654) (lf 68725987057749) (lf 68725987057749)) (node (lf 3211529) (lf 8117315068041846112270) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286731) (lf 3277083) (lf 107761669537806) (lf 286731)) (node (lf 1384489) (lf 1135006070465789957) (lf 107764756545596) (lf 1384489)) (node (lf 125907840344261) (lf 9371783753541599313964) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101321431) (lf 8486529212276024311894) (lf 15101321431) (lf 15101321431))) (node (node (lf 1646745) (lf 3490125) (lf 7010483406417541988374) (lf 1646745)) (node (lf 91277957943850287122137102) (lf 123154228576340) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912724082885) (lf 8486421103894734667822) (lf 114912724082885) (lf 114912724082885)) (node (lf 108203214782563847118798886) (lf 1022438071759241238) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5570224147) (lf 3219847) (lf 8191093047033168429088) (lf 5570224147)) (node (lf 134702591025317) (lf 113261241024556) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085556937) (lf 8486511179185817124916) (lf 123709085556937) (lf 123709085556937)) (node (lf 1704112) (lf 1022431477910601798) (lf 1704112) (lf 1704112))) (node (node (lf 6375612439) (lf 16644104312) (lf 792724800862027814) (lf 6375612439)) (node (lf 68723570810925) (lf 13825114190) (lf 68723570810925) (lf 68723570810925)) (node (lf 9076770979996205891734) (lf 9298122885732774887482) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775325369) (lf 122055186694156) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1597587) (lf 3440941) (lf 84672327663636) (lf 1597587)) (node (lf 12416589993) (lf 125351036895237) (lf 7969930293024530235454) (lf 12416589993)) (node (lf 127008023044291) (lf 9298122878036193493036) (lf 127008023044291) (lf 127008023044291)) (node (lf 53332690018337) (lf 1022395190134030348) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1155085) (lf 3408215) (lf 7969822184643240591382) (lf 1155085)) (node (lf 8781442908838841073806) (lf 139646433132549) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523106831) (lf 8486511175887282241582) (lf 44535523106831) (lf 44535523106831)) (node (lf 108807751456828358694338600) (lf 15235022880) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10182981059645284720644) (lf 9060139013) (lf 103364830920736) (lf 10182981059645284720644)) (node (lf 34638307680295) (lf 123156980039726) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728659) (lf 927853678659469366) (lf 1728659) (lf 1728659)) (node (lf 2023635) (lf 999917872787210328) (lf 2023635) (lf 2023635))) (node (node (lf 10551960982613844508686) (lf 1026915281966759980) (lf 122056931524646) (lf 10551960982613844508686)) (node (lf 69823216705591) (lf 125358687682646) (lf 69823216705591) (lf 69823216705591)) (node (lf 103972048137830297449857048) (lf 963882476215369804) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 14020088513050138345532) (lf 8117243010447808053262) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 581639) (lf 3522869) (lf 7969822183543728963604) (lf 581639)) (node (lf 6862972516324592599178) (lf 1135009369605242938) (lf 122058944790596) (lf 6862972516324592599178)) (node (lf 7047094345) (lf 7527082325669036064814) (lf 7047094345) (lf 7047094345)) (node (lf 123710025113761) (lf 1022425976594284558) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 113811198697611) (lf 3514795) (lf 8117459187627968741398) (lf 113811198697611)) (node (lf 1450157) (lf 1135030259721961477) (lf 1450157) (lf 1450157)) (node (lf 122609573945487) (lf 1035926877187260468) (lf 122609573945487) (lf 122609573945487)) (node (lf 1859787) (lf 1022435873809694758) (lf 1859787) (lf 1859787))) (node (node (lf 1253401) (lf 12080701492) (lf 8191327234213792120864) (lf 1253401)) (node (lf 11511308765289750265880) (lf 138550545711156) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 102762974726246480931749908) (lf 138546787287094) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852433461) (lf 78074720927756) (lf 7852433461) (lf 7852433461))) (node (node (lf 12013854883) (lf 95663149137925) (lf 122057602613296) (lf 12013854883)) (node (lf 12819308721) (lf 139653412798566) (lf 12819308721) (lf 12819308721)) (node (lf 14832787611) (lf 963883575726997582) (lf 14832787611) (lf 14832787611)) (node (lf 140204243271870) (lf 8191075022739054264334) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 598041) (lf 3244349) (lf 107762072190996) (lf 598041)) (node (lf 103915728511117) (lf 1135019265209892940) (lf 14496366680) (lf 103915728511117)) (node (lf 1695947) (lf 1116988373153005614) (lf 1695947) (lf 1695947)) (node (lf 1892579) (lf 1022425976996937748) (lf 1892579) (lf 1892579))) (node (node (lf 5436219409) (lf 3506539) (lf 90170288537626) (lf 5436219409)) (node (lf 29140480991253) (lf 1144040758115811430) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750412365) (lf 9298077846437966217268) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449731119) (lf 12348842040) (lf 7449731119) (lf 7449731119))) (node (node (lf 12416393365) (lf 1106004) (lf 8117396144929766834212) (lf 12416393365)) (node (lf 94905178124557991190806554) (lf 117660227125306) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 119311441748119) (lf 1144050653250650166) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798679) (lf 747674510937079820) (lf 7986798679) (lf 7986798679))) (node (node (lf 8412490009117514285188) (lf 98964972421172) (lf 7969930289725995352120) (lf 8412490009117514285188)) (node (lf 5033746499) (lf 8264952087519248678956) (lf 5033746499) (lf 5033746499)) (node (lf 15101305037) (lf 1035945568885194836) (lf 15101305037) (lf 15101305037)) (node (lf 3326217) (lf 7969822180245194080270) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138821) (lf 3522847) (lf 8117540248023215046670) (lf 1138821)) (node (lf 7046766631) (lf 102263507337270) (lf 8191327249606954909756) (lf 7046766631)) (node (lf 1026932878448541828) (lf 927836086876094508) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 140202833862871) (lf 9371981935014948159574) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 1812045835) (lf 3457359) (lf 8117288050842128351254) (lf 1812045835)) (node (lf 105015240155303) (lf 125351037140999) (lf 105015240155303) (lf 105015240155303)) (node (lf 121510062301381) (lf 8412643134799017001006) (lf 121510062301381) (lf 121510062301381)) (node (lf 135805189808295) (lf 15234940950) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14161191059) (lf 3441021) (lf 7674638256163890004000) (lf 14161191059)) (node (lf 134702322458773) (lf 125355869110316) (lf 134702322458773) (lf 134702322458773)) (node (lf 14027432081) (lf 9298194940028278063156) (lf 14027432081) (lf 14027432081)) (node (lf 974947) (lf 124807858159686) (lf 974947) (lf 974947))) (node (node (lf 1812127759) (lf 17046683653) (lf 828753597881057318) (lf 1812127759)) (node (lf 16980091067) (lf 126457662455886) (lf 16980091067) (lf 16980091067)) (node (lf 53332287348821) (lf 9298167921729048674362) (lf 53332287348821) (lf 53332287348821)) (node (lf 1121531563521802424) (lf 6124985643284297842702) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 106501) (lf 3408175) (lf 8191075026037589147668) (lf 106501)) (node (lf 3154468899) (lf 136348368306230) (lf 972881980096708670) (lf 3154468899)) (node (lf 8486466154191170060422) (lf 9298167914032467279916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 53332555735073) (lf 1022407284762116108) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 9887797121270329483268) (lf 3539287) (lf 8117414151631694954518) (lf 9887797121270329483268)) (node (lf 1450033) (lf 1026938371845161046) (lf 1450033) (lf 1450033)) (node (lf 52232104501263) (lf 8486529190285791756334) (lf 52232104501263) (lf 52232104501263)) (node (lf 893027) (lf 1022425978070679588) (lf 893027) (lf 893027))) (node (node (lf 810731505810817156) (lf 138547525812229) (lf 8117423164328507850784) (lf 810731505810817156)) (node (lf 93696104730989123407855654) (lf 138550143057966) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51132995625029) (lf 1135019264605519926) (lf 51132995625029) (lf 51132995625029)) (node (lf 1728691) (lf 124809334554716) (lf 1728691) (lf 1728691))) (node (node (lf 6509830161) (lf 1135001673023848492) (lf 8191210149419573297200) (lf 6509830161)) (node (lf 4228309039) (lf 139652339056726) (lf 4228309039) (lf 4228309039)) (node (lf 136903762043081) (lf 1117004865827668044) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980541660) (lf 7010456380421731205134) (lf 16980541660) (lf 16980541660)))) (node (node (node (lf 1630343) (lf 3473719) (lf 7231970434992514236436) (lf 1630343)) (node (lf 26941055082509) (lf 927853678659469317) (lf 8191345269503022563398) (lf 26941055082509)) (node (lf 14564270279) (lf 8264952088618760306734) (lf 14564270279) (lf 14564270279)) (node (lf 123709622460577) (lf 990869989991612430) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 927837190414786694) (lf 3457381) (lf 8117540252421261557782) (lf 927837190414786694)) (node (lf 3691421747) (lf 1035953267547095140) (lf 3691421747) (lf 3691421747)) (node (lf 122609439694991) (lf 7600896326860307644468) (lf 122609439694991) (lf 122609439694991)) (node (lf 8389501029) (lf 1022424879364341808) (lf 8389501029) (lf 8389501029))) (node (node (lf 5972893719) (lf 12482723845) (lf 122056528871456) (lf 5972893719)) (node (lf 16711622837) (lf 13825065014) (lf 16711622837) (lf 16711622837)) (node (lf 52232775721031) (lf 1135024762163740726) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980549861) (lf 6124994649384040972300) (lf 16980549861) (lf 16980549861))) (node (node (lf 55528894341157) (lf 1008901982968873006) (lf 7969840217733447778360) (lf 55528894341157)) (node (lf 12685090977) (lf 6641611587432091074604) (lf 12685090977) (lf 12685090977)) (node (lf 14966939803) (lf 9298122896727891165262) (lf 14966939803) (lf 14966939803)) (node (lf 3162371) (lf 6936714440123032567822) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1187975) (lf 3195205) (lf 120956211920916) (lf 1187975)) (node (lf 846773498580123788) (lf 1026933971449659397) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1679437) (lf 837765193840148526) (lf 1679437) (lf 1679437)) (node (lf 57731139018789) (lf 124804502716436) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14026940559) (lf 3391859) (lf 101165404979226) (lf 14026940559)) (node (lf 64325255864341) (lf 1135043454465704056) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395921) (lf 9298086853637220974644) (lf 53331750395921) (lf 53331750395921)) (node (lf 1958063) (lf 12617277500) (lf 1958063) (lf 1958063))) (node (node (lf 14564139161) (lf 15033171973) (lf 103365099356196) (lf 14564139161)) (node (lf 103916399648923) (lf 136351925076026) (lf 103916399648923) (lf 103916399648923)) (node (lf 119311441649815) (lf 8412634134196832010298) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130791) (lf 7231979437793722482700) (lf 16712130791) (lf 16712130791))) (node (node (lf 1368103) (lf 927840488210939956) (lf 8191327247407931654200) (lf 1368103)) (node (lf 13624729795) (lf 9297969755648862617644) (lf 13624729795) (lf 13624729795)) (node (lf 138553499295948) (lf 1135030259721961556) (lf 138553499295948) (lf 138553499295948)) (node (lf 3293453) (lf 8117414147233648443406) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138823) (lf 3424547) (lf 120955809267726) (lf 1138823)) (node (lf 3825606697) (lf 112159246352438) (lf 122058407919676) (lf 3825606697)) (node (lf 56630687948871) (lf 963864884029325356) (lf 56630687948871) (lf 56630687948871)) (node (lf 17114587343) (lf 9298185957018279116896) (lf 17114587343) (lf 17114587343))) (node (node (lf 11476770955) (lf 3260753) (lf 6493992586751244533782) (lf 11476770955)) (node (lf 131403519221903) (lf 136347495596037) (lf 131403519221903) (lf 131403519221903)) (node (lf 990906280989769924) (lf 1008901980485746734) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1108012517094375590) (lf 1022418281220735008) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 12013756563) (lf 3359103) (lf 7010591498306157215776) (lf 12013756563)) (node (lf 9002839869819446395028) (lf 139649520484396) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728595) (lf 927843783054671926) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 1022439175163199568) (lf 811059) (lf 811059))) (node (node (lf 6375563279) (lf 783720902088310828) (lf 7231979452087373643814) (lf 6375563279)) (node (lf 12685058221) (lf 14362001492) (lf 12685058221) (lf 12685058221)) (node (lf 66526426882073) (lf 9298194943326812946490) (lf 66526426882073) (lf 66526426882073)) (node (lf 1024123) (lf 81373390077966) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1155205) (lf 3178801) (lf 6789149498030877360148) (lf 1155205)) (node (lf 11611234467) (lf 918836587491065914) (lf 122058542137406) (lf 11611234467)) (node (lf 4899528773) (lf 9371972904725949218860) (lf 4899528773) (lf 4899528773)) (node (lf 12986944728738600452128) (lf 1022425976460066828) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 918813498284261508) (lf 3277145) (lf 7674701301061115166742) (lf 918813498284261508)) (node (lf 1369121227842846736) (lf 1135024762163740679) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 100949364644900102929432590) (lf 9298276001523035996206) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 909387) (lf 1022438072698765348) (lf 909387) (lf 909387))) (node (node (lf 5838675991) (lf 11543085063) (lf 8191237162221244547104) (lf 5838675991)) (node (lf 1515577) (lf 112162266251316) (lf 1515577) (lf 1515577)) (node (lf 51133264076821) (lf 1026933971449659446) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121131109) (lf 15235530846) (lf 8121131109) (lf 8121131109))) (node (node (lf 123156108083344) (lf 810743593928343557) (lf 8117459201921619902512) (lf 123156108083344)) (node (lf 12819325103) (lf 138553498501216) (lf 12819325103) (lf 12819325103)) (node (lf 1117015867454570696) (lf 8486466156383682871372) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2089087) (lf 6051252710184853962766) (lf 2089087) (lf 2089087)))) (node (node (node (lf 598023) (lf 3227961) (lf 103364025614356) (lf 598023)) (node (lf 90673421184014633310388236) (lf 112159246417996) (lf 8191327260602071187536) (lf 90673421184014633310388236)) (node (lf 1663051) (lf 837765192095285294) (lf 1663051) (lf 1663051)) (node (lf 1013431976714698912) (lf 15234875406) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 2214731791) (lf 3408231) (lf 120956346138646) (lf 2214731791)) (node (lf 12148170915) (lf 1135032459349426276) (lf 12148170915) (lf 12148170915)) (node (lf 8781650092566125297862) (lf 9297996781644673400884) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389500973) (lf 15235153968) (lf 8389500973) (lf 8389500973))) (node (node (lf 3825475609) (lf 13690830853) (lf 7010510435711887654948) (lf 3825475609)) (node (lf 1116994424494424216) (lf 15301640246) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 52232641372183) (lf 1144037459110920246) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023543) (lf 6493974566855176880140) (lf 2023543) (lf 2023543))) (node (node (lf 95119098552483) (lf 1035923580733145134) (lf 8191210153817619808312) (lf 95119098552483)) (node (lf 104466222612656) (lf 9150368781461153497132) (lf 104466222612656) (lf 104466222612656)) (node (lf 120960373571738) (lf 8486529207877977800782) (lf 120960373571738) (lf 120960373571738)) (node (lf 3514795) (lf 90169483231246) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1187973) (lf 3342661) (lf 6125012669280108625942) (lf 1187973)) (node (lf 26941189349415) (lf 1135020364117164037) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388872717) (lf 9150422825756193669166) (lf 44535388872717) (lf 44535388872717)) (node (lf 134705543946405) (lf 1022413882503069718) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 11879587985) (lf 3539315) (lf 8191291202118238208026) (lf 11879587985)) (node (lf 93091568007182266614972436) (lf 1144052852273938437) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12396644407632368042000) (lf 1116991671688134708) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17114718415) (lf 972881979761164350) (lf 17114718415) (lf 17114718415))) (node (node (lf 12550627467) (lf 15301910628) (lf 104464611000356) (lf 12550627467)) (node (lf 855787295844221082) (lf 13690896460) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 118211661586583) (lf 8265069188806141919290) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 7305793435686459179020) (lf 16577781975) (lf 16577781975))) (node (node (lf 88858040197222780681601030) (lf 1008905281637974068) (lf 12348883000) (lf 88858040197222780681601030)) (node (lf 55531042054213) (lf 1135001672419295276) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510338135) (lf 1135033558256894036) (lf 6510338135) (lf 6510338135)) (node (lf 3227925) (lf 7674701296663068655630) (lf 3227925) (lf 3227925)))))))
set_option maxRecDepth 524288 in
private def p40148 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2404a08c81b03714cbe99787f0a81f16f4a06c51b0125502e3b487711ae15026492940792122152a02c74d11f3242447c8722a807240445e5401917a240440d534f8ede158c9a7868ca7ff243c3f853fd81fe024a9fdc38d071626829fcd29710a51fae03987eb117d4fd69fa87e8a7ef22f49fac90111394fce1ea8708904724044114ae795ca2b9c04953f187aa1e529f7c0f701254fb60bb8092a7d70b1c1f253e98b6616329f3c2d305a2024a9f2c235071a0daa9f1c2c527c31bdc15843f98a4e0fe421953df8e5e17629eed3b90bbe1b54297852d048608fc01953738e024dca9edc77b0df21f3a9ecc7a3075e23329dbc773276d4e969d287ce9163242445853d7919e22629eac177045e4f4e0818092a7a321d443653cf90ae4f3647988e2a6971e8c1d7934aa7971e8c16d83ad06cd4f262188698a78f247c43287c38f421f0c38d8366a78b4b4c48853c3a6be1b529e0c3970f754efe4888891924222429a8c66726a14ef63b486e50f814eee07a80d2a7731b3c39985dea76f050419e53b5883e1a329d9c3bb24754b2e965837ca763050486153af8a06138a9d6c0cd275707f4148536989d61c1a93ed27b070649f41719368a7531fac039527b8da6092c126927a90bf240442f48eb819a4082449c8eb122a224a431c8c510c54e9e1998290a74b1cc41be53a38dee1c32476c8ed0d8d4e8637987cca73f17c43dd537f88de4dfa9cec7290bb14e6e0a090e0a7331df43e653638e6e0b8c17293630bc14e5e2ed87370709244e3a38cfe8fb71f6c48947e38fc624443d55395848e0efc1c05393848e1b52238c47111614e4637692e6a59305fc23a92c9271d1f1e3d087c6a71f09340bf8382a71b022c04781bea7171bd438353898dd61f1a9c3c6f30fa54e1637a931c919b1db43e247df8fbe23329c1c11902994dd62cb85648b871b7c9ba87c08b7f16fc04785c2906b4cfc41a45918efa0f043e8458b8b221cbc2c553818dda1e843b683b90f854dfe37a86d488e32424492446d88e211b4019537d8f421ea4433937b8f421da437287c2a6f3199c34953778cde1bec218877f0d411ece36e87470f654dd643387aea6e70f143e75371844a1a0a9b7c66f0ce6081a9b6c7e311d21b1a9b5c6c712222484474536985ca4d9e23a9362a6cb02ac0be936388e600ca9b0c8e112494d7e338867300654d763b586070f812236479888ca6b717d43dd53598f421f0a9abc66d0eae1a0a9aac66d2639219e99f891e907b199c36388eb0fb620dc46f892305221a4c25b87c88fbb199c433886b0fb61f7441b88df11da0a4434984b50d8d1f863f0883ca6a720e4470c90911c14d4620f8692a69f238c47988b2a69b1f2499c828aa6970b6c1b3534984720b6c1b7534782d605129a2c5210ac54d0e29385d88f831e843e053418a4e164a99fc92112214cf6479883aa6771e8411c83b305221f2499cc83b11e6249a0a3c0d901ae009c0438146a66f015410286fd25f94cd61a7807310c21fae47887eaa6670fc421a4323808608940e381f086330c643958322a66301541138297040902f601f826f01794cbe4878818a65b149c2ed532b822e045439c532985ba0df2993c7310e6e16222b6c56d0ae61ce2992c04102de024a991c1c703dd0fde02b83f708ce10ca990c38d25154c7e262864b0a39134e2699277087210dc26483f1093d49de2298455093d134e2699276a63b090436a531b8df64c6623386d480030044000854508054c5e02a8229012504ce0898132a62b06041bd85d70da94c4e089816f02654c4698080bf261f08f4986c4690da94c2e48788408af716042bd8738a61306040908738a60f0f3c88e530584e24c02981c273260300fc05e52ff87a20f6c8dd52fd844a01540e38208a5f70a5c97cc055044e082a440c90d11014bde3ba92f0a5eb143c04952f386de06cc408c867122a2042978c70107861f3a977c3b1019a06ba976c24104f209cc1c1809d01f602fa975c7570f714ba61ad835d01254b9e3d0876d07761f22972d2e50f6224443f1886511ea0d9c3618722a5cb1adc35d92e38e460d9c970c8f9121221a296fc11102714a8630892a0a5bb021c2e052db911e1b1c3ef88eea5b314842cb8562a5af149c94485e125ab11cc21a52d392422192968c7a105b61db41b792990f854b3e956863aa59b1de43cb52cb8e561ee2964c7370bc14b1e369824b049a49e693c85e0a58b09041ca8380a5871e841d986ed04721f1c94c836aa52319943a686db25214b061d187b8a57f0b7419052bd8cca179436c84010aa20bd433e52bb8b2e18ea95cc66d0d014ade0e982b704b94ad623485dea5671ca42ef52b186ae0c72957c45b0f254ab694088c6a55705040d652a98f5e1aec1b352a7881a00ca952c1e701254a8e293861b254311bc2ec529f8a4e186c94ec46f0bc14a6e3a486df071e1eaa94ac7a125354a2e3d092950fc6244494588670fb6248c94dc7c50f8e1c4435a87aaa5170da438a928aa533248c94bc91510cd4a563d08865123e0da438d87c4a5270b641b3529183ae19f2947c4ef0c754a360da8640a5170dac35d87aaa51311bc29385e0a50f1e8437682330f861b1c491891511d54a1639e86dd0f554a0e1f884530ea61052940c921123d49fe3ef8928a4fb177c39b8382a4f7177c93cc52d0a5e00ca93bc3f70875) (ReplayFast.packedGroup 6 0x114a1388550dbe12d44ed8a4715ae08cc94981fd0ee21ba443587dd11e629e441dc83b0dea513414544b5932600d4514895110aa0b5c1d4879f03ae12d44e3823506ce2194490893113a112d64c980351452254442a81d70cca006c00b86df0e9201d4041820522ba0ea43cf807f007e00740218045010a08cc525929310ca2484468882d1222513c33e82610f621b2c37986f50bc6120c06a8435094a299c52c84b514e9292e0eb915d008650c45254855808a509c42a8a9b8f5626ba42ac945075200d401f804310aa26ae42687e3059e09d411886ed0dae1d2446b8958934f07f4347485580ea020c00d820522ba00d43ba93a10c261b5c16b874907521e7c4ac82392526219443489211212244442a87b1153626c40fe87710dd21f749db89a70c4226aa54dc5e30de601fc01f8043008a021416782750e1a1b4c252861f0a3928a601f8043070e247c9fd89f1071e269248fc2cf04f5238e37688d78f3e4cfa3f1c7490f3e0114a13899f134a26bc94986d70fc521364dd87ab859e465201ac0350eaa0b74a12403580ea020c00d820522ba010c01f9453008a509c01a94510f56213446b838f1382284c50383b903fa457c12d8f6a91af0104021899f137626844d883b903fa457c17c9040909b01d4041801b040a00fc0218045127a238c3b6884d1382280c50386ed04660ee433281fd233e457c7b5867704ae1a3c9a9828a909b01d4041801b040a010401f8043109a276c56b83b903fa457c8cd8f6b2082095c17a918d07aa464a426c6df03ae0b5c3a4876d00ea020c00d820500861a4c1dc884d05f60ca48b2484d8cca1e7c426884f11e621d446b891d11fe19f43d887230a6e2742471c04313da284c5728aef03ae07f41db915e8f57010c01f9453146227bc4e189a30dae075c119838f0f5609744e180750106006c10280430d260a048b247ab8f3e20cc43a891d25351a4e021917e806b01d4041801b010208148ae8043007e514c3cf8045284e01fc00c80170f060ea41e080d1028a511401a876d0d261eac1c789c1140e1bb411981fd11c642747e98f65034a09649a648e384661bb412a825b269a3d5c0d28f488f57005c03f807501a20104021899f134226c40fe916505e20be481f8f97204e0f440c590308d270114a138083003601d4021803f28a608148ae83c1288a0ea43cf869313b6280c4d78ad704660b5c0fe929b0dda1db448c8917122223cc48489211076215448f829114520cf2349c045284e020c00d80750102010c01f9453040a45741e094450eda00640a2801700fe03441d4879f0dae1d143498a9b1382281c37681fd2216238c47989190f55238e1198665007e011441d88e305161a3c12b86771ed92a6e3b6801700fe01d406883a900860b5c0eb910b1c9a277c3768a9b0ef22ae40a090a11f4a0f2c141909e95371d14332879f1536288449088f5123e1c8c3e4851f0bf2182c5644a9b8e8a19943cf8729153624c449088f5123e1c8c3e485210bf22b263028ab927d22b22726c1fd1289288642482fb067e1e52498c7450dae19943cf88d11092244433e83010a8a1ec2349c7450dae1db400b807f00ea03441d4915d0f3e010c4cf89a113621bb40fe910b0f560b5c3328919122e23cc48488e310aa1a4c3478337083619dc17a904291d31d1436b81fb8f3e1eaa01ac043007e514c1e094450032020403a8145002e01fc0688083003608143cf8041006a00740228085146224c44f789c3134628cc36b86ed071e08cc0eb8769221607ec47486f5144210d40668fd71fb63e947ee8f95079a0f240a8843f1e8e4cd47ea48e98752010ca2788e9124239f4726891f145306943e448e98cca0ea4a27892111d2247c36387c908be17e4305860d0daa28a4510837b2511511600c808100ea051400b807f01a2020c00d8205008627b45098ae5147a26ec577838f03ae07f4885515d8cde5112885d15d213a3f4c1e6818b2215514e167824104e951463ba906aa89f20b412e944d856e1c22a25d16b21420cb48ae5449909a20c64798830894f00fc0228513094d511e37a850909cd1eb63cf87aca52708e494954458eee50a2a21d3c7288307dca1fc2b7051550f637a85090e194f1e3788708a67f1eac99f93c6912f23cc44b47e38fc62192a12c04100865092a1dc657037d0b9e1738738a8731e8c11c83ab06cd50de495937aa86b235c479884ca8670b1411e8274a86307f48b2542f84ba2354484882ea85b212417d542b8d9a1c32a09d33d10d54b8683082f523b9465e97087229f7f084476940b780e6504c05b4f5d8dea14243834f479eba00fc0218f4701ca3efa7aec03f00863d72836c6f50a061c1a835c6f30f9d410e0208045208641ac345906ca32b00fc02187090d9a09d27aec0df01ba3d7225ac2330db6075c25a515b808601148ad91970cee4652a14c6f10d3545863bc85b30f2520f637b82c70e1112d63b486eb0f420ee40fe8fd322c212d441e54278cda1d4c340542586ae0c7aa11c8f311ad5086372868c8fd324043f48072a83f13f49fad3f500e5507646a8909122d506e0b48092a80350042d64807921a201aa0cc5bd01254ff60b993fca82f0ccc47bc91511ee1c8a985c8bb0ffb243c3fe47f18fe24c2c1604c0f90820b02603c38b180d2fe65fc838b181d505622485aea8274ffc3f348bd917a)) (q (ReplayFast.packedGroup 6 0x4b5e8fe878524d94b461f88436a57b1bfc30f87cca553057c99a52938b321e1a510c74d14411f7637787dc816f00dc05b50a18f424d322e1c79f0b853f6e3d192f29faf1e7c9724f6d8f3e4aa2564c74d2579292e02890a09243199c9a749158a32503a487c03f262124361db8f6c8d0319b434049098ede4ed2483c6ed2675134e02b84d29203015c96b48ff875e4b4247ec7a1159112462488fda91f7199c7eb48f58f464a4a479c667284123c611793fc91df1de452548ed8f464f920a3c053028d239e1d59348919b1e8446648e588ba4c7a46ec3d1260d1a46333869086d71e8c1b546798cca19e2094c03902511a36333868c83b700ec0ed41dd807607720ecc03b03b1101601e8404880700f42014407807a101a05ac037016902c601b80b0816700dc05941438096050a096c03902590806026820083ff01340ff412f807204ba204c03d081104ae01c812a8847013c2114421809e1082212c04f08491f163d087c48d1f199c34748a7922a229a469c91511a51fb649087ec919f248446e48ad924222b2428c92110a10056478801490f723c443d482591e220923fac8f10fe9227e47888e4908b23c4422488591e2227a43cc8f1110921d648088789013240440447ff92021ffa42dc87510b5213e43a884e906721d4419481790ea205a45ac8cf116922ae46788aa911f233c4474815919e205246ac8f311d9071648481c4918b2424483484b9212212a454c909115121fe48488d490e721cc43f48c190e62302451c8731145221e4398886911323144734871918a21c2423c8c5108d20ae462882a904f23144134877921e21da232c90d08c91f5e48687d690532434414472391fe1c8a40fc8fd0e451fbe47d87228fdb23d439146c791de1b1a232c88908c9071640f81c480e71fbc03947e78fda01ca3f2c7e700e51f663f28072802b1f6400a53bb88021b643a5848b015e09e40e9867ca71324ac3e453838f424e221b3c7a306cd0dbe3d1836e86d31e8c1b4436d8f460db23d4c79f0f511ec63cf87b08f5f1e7c3d752858f3e4a123e4c7a10f9119ee332867a8cfb199433e44c380ae130a7d2c0511f4929d63388a74a68f014c9a3537180a24eea9b7c66f285128a62818a2887f3015c1fc535d847a4f8a99bc225266d02f607d80bca6a719b49b8533380ae4cca99fc05327054c8e375935ca627089499152df80824c4a099c0410265081602a8204840f0154103420980aa0822106c055041910de02b84368877015c21d443580ae10d2219c057086510e602b84388417015410541ef808607ba061c03f018502fe01f80be83a319cc0e843fb8ce20fea09cc041027104d6020813481ab014406a40d980a20362350c66f0d414b5602092de8293014c0a4414d80a605320a5c0530295035e02880d681a3014406840d380a2034a060c03f0181031601f80c4826f010409b414580a6051209dc04102751a0e33686828d3f19bc34f469d8cde1a7234dc66f0d351a66337869883db010c0f641f5808607d20f8c04303e107ce02181f2882701142094411808a104220bc045082d105602284148833011420c529b8f3e4a6a342c66d0d091a1e33686869fab01447ea4a138086284a957c05526dd4a0e02292829127224c363527f84b209547b44ac9877a182c564518d8b36406a885c46f0da91f5e3eb8014a1430344052909f814e1b52821d1d123961e148d850278e72048c813503f8da2093412587390a5314a42958032a06344bc90986392431409e36886cf015a4d7a7eec4c50c2614727edc4c50c8e14727ebc6e50d1d22663d086eb097a1f2493f88989fab03dc2638fa48987130c96a4fd38e4e1cb43c94fa5814e034a7cac05100aa0aba7b6c6ed0c1a0334973933905213d96306860b1bad3d263a987929e8f11a42f0837b0da939f636d81d704b939363bc86f515df19bc9e44ae580ae162a564c6e90ed21f2255cc46109de12f254dd0090506469a340c753255e1a023cec6ed0dca32f23cdc79b0e4a1e7253ac45708b60fea533c5bb283129660b581690f2d292e2dc858e94531bd423384e4942f443c81b82f52249284e03d802303e126ae8749097032e3f324d3c6f51263140c38648e38dea1434386486d8dea141c3834035907a00d2432c235075e4d2c42ac86d10ea50da426c911124221949e5483ba502234201ac0350eaa0d5ca1286938e621e5225ac9a3133e0eac4d240758cce1ba43b889a6806b264c01a8045284e28a425a945100ea270450189f114261b5c3a282390fc501d625a9451132600d45148045284e1d2403a86df0d26276c5238ae504661f8e1d988e28d27264c01a8a29096a01d4a2881d710761f8c4e389ed075e1a4a3f1c8550fc520ee4c98035145212d403a89c328a220ec3f1c04303ae45fa03ac045284e2a6c3a49451006a00fc03a801b0086020c36b87e3040a4574426899f138e27b44ef82cf04ea0ebc372823111ad213601a884d10ab0eac1dc8a52909b00d401f804313551f8e4e19451006a1f8c41dca17076628f23f1c6d70e92514401a803f008621343f186ed059e09d411888d7006a285a25ac993006a28a43cf8045284e01d400d808307522544102915d096a270450189f1140e1b5c11c82db06ce07f43b886e910d61f74479883b13ed12d603a80830036264c01a8a2912a208148ae83a90f3e) (q (ReplayFast.packedGroup 6 0x5866413880284cf1b541338682ac2f0fc4208561585c200cab09c77d0f9d584604d80f101a51f0e94092d30f85583e38b871f2c1b4d64b05d29906cd582604f960781fa02fab02c22b03e1580e11681eeac031d1c2f387acabff113431c80ed283d57f635a9358abf71e2cafcc7ed120557dea0e8678abeb1c6c1b348a191122282af9cf111d9e1a2c79855f18a7e04aaaf7c7e711121acaaf6c6df0e8e07eaaf5d4950f5957a6294858c91e71da49bd936111e5579e11c828ca5a3114c96855e583860762af1c26d03dd57863a2937c9023011401f84a086d70ec411c92ef10220daaaefc1fd121957760b8813aabb705d42e0808b037d526e332949aabb30e5c96082412baf1cac1c155d585ca0e0aae9c0f9018957460b3814aab9f03cc06b55cd81e20312ae5c6ed0f9157260cb8fc6ab8f212c17e55c59122222aae1c73d0f5957062909550a8fb1d1ca3e55bf86fe0e0439886cd0f9d56f62cb863cab771b64abb55b98fea2002adbc247070956ce9d495b2ab6b1d843e2550d878a5432ad9c8bf0b550e761ce87b8ab6304640a455af8dae55b2ad6c2d7067156ae0a08338ab531b341c255a787361ee2ad2c5950f25568e3b0956ca1431bb485055a18df62bbe3bf8aeeab3f075c3a6867aab3b0eec466559b85ae23e2accc3bd0f89565e1de958eab2b1c6c3e455938dae1ea2ac8c38b11e9563e37687c6ab1b0e54a7b558b8eb21ee2ac4c3c1072e54443dc55878ec623e2ac2c0ff037d560e3ac83a10f71560635d87b0aaff08f413b557d847a0ac2abdc1b507b955e611e86d4aaef100433e557583d60c82ab9c3770e7155c60fe93b6aadf11b436a52d78eb64b5aab6c7a92ad7219c3e248a7914e248aab4d03f0705559e2d99556aa1f1f443e987312a1d55963bf8738a9c31beca7055638eb64ae234fc7530d3d55063a486df2a81558645388aeaabf07f419b555d8eea1f42a82c7012a09556e36f87a8aab31b94a9f892525cd54d61df9534aaaf1de4aa455558dd64b9aaa9c7752a9155460a0954f8b321592aa6c5990a91552e35b87b0aa931d541ab8796aa8f050420f856aaa8b1d6c0f58682aa871dc40fe8075279f4f3c19b5541871e1ec2a9fc6670ee223e2a9ec2dd06fd54ee19388f8a5cb1bbc9725539849a0e02a9bc2b72a5d54d612394daaa6708d41c693caaa6323143c5552f819a1bbc146486f90de1ffc094552d829a4cfc08d837eaa571fb44885529812202342e4552783fa469aa92c0cd0dde2ae2a91d4b10ac95486196878aaa3f05043b993758a424dd2a8ec73d28bd4ac63aa92b0aa371b4c13b551985b60da2a8bc16b02955456114820aaa27022404681beaa231c9439587cf2a1f1b341be550d8e02091c9d2550b837e02241af53c382fe05f41bd93c2a4af156c92b550985ba0c72a83c167028954161e187d4a94f1484a53463f8c0a1bac9c184ef0c7e2ae2a81c7fd0fc954060f58686a9ff1c0c36a54fd867e1e2aa7dc5210a9153e63b585970f8a4ab431e54f784820df231fc1910c7d53d616e8738a9e722a446288f90a960bac3c553f5889e088c27dd3f509f553c63ed87a8a9df1b5c3a287a8a9db029406c54eb8482536aa74c09f2601539e2398417249d53960f08272a84311a4a1054e38a0217bc32f469f8eee1a7aa70c43109bd537e3a3876b0b2e5376463863ca9b70e4c99454d98e72535e1fa8410a9ab1dec37c87cca90f0efca4354d390ce1f02983c3570f29232648b841b260d11c62388564918f232446387db250253463d494cf8d6a1f02a66c41b0ac5532e20094c98e9614842a488a5115a531e2b1841b0d3153160669008a9871e2c19f83e08d3f1a6434f86fd29734d4ca5c8204a98316543c354bf90ce07eaa5ec1cb03d952ee455891aa973071c34154b787e210caa5ac5e928be13bca14d429123552ce0c18564a96322d440f54af8306431a9ebd3d709814a260479289084e16c49f4858aa95b150483c54ab8e8e517aa54c40310e601caa53c5990ac552963ab87b6a947292c27154a1919e240aa4fc5970bce1d1c29085630f521f6c457440f881e4ae2a4ec7a1076a0b643e4949b91ee248aa4cc33f0635525e05180d0a92b1f6c4825493823252460b48144a91f06f4974548d8e7e1a8c3c4548b85620acc1228208a91305bc09b5487848e0df2a42c0a301b1520e8ac91510f0a449a15fc7e7108e0afaa40c6a3269b1b649a652d783d60c6a93ad2d724e951fe43b8402a8fb1b7c3d8547b8446085447d547988024932403c143100e1f62a3bc757257151d63ab94738be21edaa38c0a301a551be08c8180a8db1dbc49288b10ac651ae2ca879aa8d31c049cc54678786519638087d2a8c719e42a4946191562362a2fc5e928bb1b743d4545b8be61edaa2cc77d25e1515e1cb92eaa8ab11bc2f885d8a89f03dc06b54458dfe4e62a1bc59b24d950c608081bea8531f7c31d52bb8bce4aeaa12c6510bb150862f785d8a8333f440c68fb2a81f087c99a53fd845607d29fdc7510f290b2616682c901254fa608c8144a7cb1b7c9be53e38e8216843c353c98fce211c16053b58dba17a49be452b8b1616242958144a69f183c9a1534d880219e29a4c59b0f0d4cee11c836ea63f19b495c86850eb608ac36a826303d94c463ba86ff0f994c1e4588562a5e703d406b52e584662352270c6cb09c1) (ReplayFast.packedGroup 6 0x7eab5ed6b9166a0e7459b86d72dde2ce42fc96870dca4ef43b496e712460e1c3ed94292d790e763a8839ca8530904b778b3925da2cb4a1487290e561d441be8b3716560ea436b96bf16665bd616793c6ad7f5a1c9be96bf0bce2cbaa14c4eb25da2cb43bc85f9073a2cdc36b87930b2a16cc5958b2f0bce50a4b3056f38ef219b43a98f490d061e54340856d0b7208b4171809303da0e54167824104ee03f438756b9a5da2cb4b5c860f165d5af694d96d916095ae6b5e8b372de2248c3ed8925118a5bbc59c96b30bce2caab59d68728be2c9c94d8b050ec2564c59896b32d725aa2b78d6ef167217e4b6b56bd8bf25af2564c7b5165e16843b08927124a508c45488c52d522b242f98b268af715ec34c54998dae1a8ca4c56efa5da2cb4b76c77d2dd71bccb5b56e98736562ab73d4bf0f815b965978553072e1ee4965958325d61d44125824116422cc459a85bf03e62c140eb859b23095b86b70879b0b7616f4b71d3e70e1d5b8628d864b2dbf1464b6ed2e90f355b6e28996d9859e1c3ab44c5130e0d4bb697687b5166e5a1c4a289470c26184459c8b292646248c3ed96d9164e1b743d481fb0bc60e1c93e96db08c21bac2a986f116662c8c99f841f2d120504869847d25a24332b6dc17d128e25140bf935f0bae1ed459b870727864c7438485190c9e2c149f383e125360d5459056d98f6a2cdc23485132db21c3a484c66712115ac63a887b8a5db154cb588623167217e49768b372db6244494096d6a93f106ca4f52ed8aa65ac4311846f0dea2cbc5958597072e1ee4ac187bb25d61c9c3958751164217342f98b31263a16fc976965303e64612b6dc46f165e5a1ca2f8b27134e140cb6cd68705a60b3c58286df253607ec3d48b21070e178c16e938f2602128ab6bd59d16455ac659785532d62052c0b4816b02ce2c8c1e083e128a20e4c59a8b212dab166c1a091f8ad632c8c0a0861f16522cbc2a983c128a24f6c59a8b330b36107cb5890db08ae434ab69c7370b96175493d8384ad1b5a3447c56d18ea2516ab67c16902955b360438144a6c7178423a9362ad9718443af87690ec21dac5998b35165a10c42d996c98a4e1622b34cb2b0c221ed459b96870a4e59a2b63c4310efe1622b62c5d524f959c6b3887c0a8231fa4a0856c3ad822caab34d6c10f522444940966926b15b063da8b370bd6508459356bf8bc61ed459b85eb164e11a430785d8ad7b5aecb5e958916715af63a88b350f6a2cbc3b08b2b0b421d64590968716460d043c5890325025672b5dc3970f715ae62d08b2aa63719bc98d54ada49e52b493656b787821f3ab58cb33165a2ca421c841f21a558563b486e5067e1b5c36e86df16622c9c58296b3164a58540f596b11641585636f8b05059e1b7459386d7166225144a396b116421d6ca80839f081a09cc18d823f04865852b58c6df160a1b5c59886bb07160ed4b5896b5a7a224ac9ac56b3859e09041ca827704e62c8c0f58b2106822cd4a1384990e1d5ac61b382d505b22c843ad81eb073e0c6ab57c60f26595ab623784dead57183ca1056a9ad0e1e2ab4cc7b5166d210607382bb01624ffc4205697acee1e1aa50c78729421a32976c94503a6075c9768b048f6b17c43dd94730eae2cc43328751166a1d645908b2b0e525a1c1c387b52d320e8c1cb9697160a2c9436d823503ae5aa4468882d0cf6097435182b7278e2ccab54c7a32d0e4b4c3f6836d0a4205e4596860f0bb55a9e9ac86c106cd5a9642588c511f20bf4b51c5350f155a863bf8698ad3f1bc4383569d8de64e62b4cc7632d322ccab4dc7850a915a663b28761165a2ce430b94d48fdf23543f7569787420e5c59082d916495a5630c94d4a62318649885693911e2362b48c6130f995a3e16b87ecad1b0b5c5915689883e4c8c3038927112e12e2b43d6892d0e2c82b44d6892b062cdab45c23506cd5a263a38b2aad0f1d3c595568584e609e416680bead070ff425252ab87764aaaa4cc927124a508c462867b0f12074ca4c56818e620c6ab3fc60f0b1159ee16e967aacfb11a49c784a5093e03f4980567ba57e0c6c0b78134acf307ac139567791a62412b3ad28126b159ce13d827703c2090c01956718eda2c8ab37d2810f8159b63a4838b03f559ae95687c0acd30eec59156678d1649ca946c4eb251959960bc836eacc7149c39c56618bce1d1c3d4543b820250eab2fc2f503b159760a4965b823a046c39c5659813603c498080bf2c220344b2bc4670e0655e2b2ac1070259594e171824b07055946094834b10c6200ab27c16d026959360b4822906bd20a698c841083ff20a40ff827d01a1592e07280370096041cb24c7e52c8f1ff409540b5a7fe21dc05a840904a219d40fa44e78eb61a1a270c4e109cd211e37c87d4857b1f9c42382bcac8b18e49364c2d811a171a613c6cb0945307e61385a10b36307a613cc270b2e30b2439c8731009590e0ba85c6ac8304649a3563f82360e0ab1ec4450fd158ee0a095d121b558e63ac87bcac6f124c36a5635843600ec0258155275158ce0ae81070ab6050ab18c49901fa00ac05f562fa79a1fbab16c11f0e7158ae083812aac53072c0f85627844a0812037c06f00da01c40ec882710061fdc006c129001a02c2b12c5770291588e0898134ac4356e4095561f821204aab0ec4c90b0610cab0dc09d017d)))) (q (q (ReplayFast.packedGroup 6 0x24d400389fb155629f433a83231fbe19dc8114aab80a618bc3168fd1202a059c0808093262e08947f882f51fbd001e2a085530016001c02d805f05d21d640968aab1002201443d88c1080616a423b85e90c4a17dc80f4317952e013c8098a050aee406c34b92d5062e0c443aa875b1fbe3fc4551900f20461e1433b8ada95470fc420a4a97809e404c50285772036160c81085530d2e01347f480910856115422992fd0412408c80a900f1fbe00b4316867714fa15047cf92d52c9e1d6c3308ac494fb002c02d805f0b52101c506c87b117d2816502808f02952816502901b2046053434b804f202600bc08884371f3e29f433f875b082a403c2a08aa3152e1e1433b8ff1061e3f7a33fc697009a3fa4b268ff10f0a2a8c506854105ea403c7ef867f082929f60279013009a3fa434a87250eaa4a0c3a99671201e3f7c2a08677152d28160279013009a3fa4811869702d6115c0a485c502221d5494187910ea63e7c8078ff106463f7c17a867714091a5e0268fe9009e404c72f8a7d02d615dc22b8149005e596c34b843695f711bc2724ab58afe161c39c4a7d809a3fa402790131cbe2ad42bf85870e72596c0e78a7d041202340a24a7d809e404c2c190211cbe161cb2d901b009a3fa421896b329aa408c53e878529223fc253ecafb0c1a29f255ac04d1fd2013c8098ab50d2e397cb5fd65b02992ad680d804d1fd2013c80992d1201e5afc97e8fdf0d0e408c33b8a97156a166456d56bfad7e05a43cd56bf829200b43cd96bd84520822b5cc11102ca0522b59c6970f255aa60e381ecad1b03ec980567186461a6ab37c2e304960df2b35c17f2a7159a6080810307c555a607d81030941530e28b949f81f2128a650c50309c659642514bdb97b632840eb8c52a73716843b0966b0c792b26079949687f31c1436a439d873a0fe459695931672182c1fc8b2d0ed62b2459b879f2d0e2cac290939b070e0e541c98b0516421b7caf696e7122e1af4b46539b87f22cb41ce8945128e527c93e8b23267e4e6aa4fc3f9165a1dac5648b3716560e74b4385e3293e17bc59395690dba2cd4ab687a90b320ea448b926d118a194ca61549f87f22cb43b58ac9166e5a1c2f188c716560e741b08b2f0bee537c95d859708ee11a427596692cde4c8c3e08b290d6a1b8ca4f84deacdf0fe4596876b124a22c40c69374acd314843b5879f0f8a55b449289230d6e1b5c36f88a911621f6c47b85490a96158c3d6844707d61014176839110e221f2564c3f9165a1ed4ac483970f722cbc59c92eb0ea21d643dd96e50c0a1dac5988b3516422cac1d48ac90f89585623485ef0bb94d8e39b9362ab4f54c4492559387824e1aab4c39d128a251cab485bb0b7a4f9c387839d07f22cb4ab48b2b0b76251c4a285bd27ce1ed459b851b0a261944284865725d22c9c59483e50bd60f0459c814b1646181c0a090dcaad325144a394292aaf1984a69c70f07b61e6aa14c51b2dbd15ee365870687f30fe4597942916521424b768b390af62cdc1ce85272d9650842378b2729c21b7459986e52cd150a61fc8b2f073a149cb61857b166e5bb459c94291666149c1fc8b2f073a5a1ca108b270dba1ea448892810c1a4ef2a14c5270efe19bcb768b390dd60fe4597857b166e0e7459596c128521ce416e8b2129a62444940860d2ce150a6b768b390af62cdca148b2129a62444940860d2dad534e378929b160a52661678708a8535bb459c86eb0af62cdcb43875b0eaa2cc459a95930ec2244494092ed8c1a1f021fcc3f9165540fe233850329c11c6eb3789028bab11a42ec43f987f22c84b768b390c0a15ec59b839d2d0e25144a385e70baa517cac996612c024a6c5938b310d6a0e1c5828241059e09cc13b8b2303c602e43b685290f82249423488c50bb25acc24e942716691756b768b390c0a244494093bd16661c6c59a87610baa1f0238dd6ed167218144889281277a2ccc7268b290dd659c21fcd6ed167218142bd8b3705ba1c6c59a87790eaa2cac81f891125024ef4599866f0de2393434c873908560fe238dd6ed167218142bd8b370e361f6c595903fad0e179cb3095930dbe2cc4aa28b048e371d84491871a8af70e742bd969d167115ee2bd9429166915ee1cb87610f6a2cbc302857b0e374ef43e08b330bab1bacad08b288af75ba459087b90eae2cc45958ac90f750e769768b2d2dde2ce41ce871b166a40fc2bd95a7166d15ee9768b2d2dde2ce438d8b352de2249449188c50fb615ec3bf8b3316561d843078b2f0b425984b0a96a88af75bbc59c871b166a5bc42bd8b310cda555c9768b2d073a40fc16e8945128e55a42ea87388af75bbc59c871b166a4bb4596839d207e1d8416e96872aae5264599866f0efe1bc42bd503f8ec217e43ac875b166e2cac59886d70c1e186c5978b292cc21baca69471ba5da2cb41ce82dd0eaa251c4a28779207e1c6aaabc39307391c6e3aa82dd0726555c1ab83830b72588c18e439d96425bbc59c92ed165a25144a396b9166a5bcc598839d160a1c6c59b94298ea25aea38dc6db03ae1de42fc968725360e3c48b891110964a049de8b330de2393434c8b290ae21bac3cd96e7067e1c6c17d439da5da2cb4b5c8b350ef25bbc59c85f92d0e0e7459b86d72d7a2ccc33786f11c9a5a7c34c931d165213aca14841b08be1bac1c384b9277e) (q (ReplayFast.packedGroup 6 0x2f5430285e5171611a42f195db176a165c9f094c3037e059c86c8e8b19414f8605c85e7176a05045b24e8d8bc602e42f385e5171611a4b8981b52ce6576c9f08e8ca18303cca385063ae6a56c42ef4e8d8bce2ed42ff85970a422d943b9814126ea22bc45a906316f2574486090291d123a341db8547166e23dca9a82d7169d418e3d183ad05b63bfc8318547103d4f86b398bb50bfe0ea41e083c316ca2de459b877302821e8c9ba88af116e4a5c40b88e7036205e406685dd0c3e2e6a05cc5e3175217a45bf8469017259ccaed93e1079a0f441e08b6d16b259cc5cf81412c76166c5d387752aa61e5c5a187290716177c99f90baa7c34f8483556738a4e18742ec53e196b21df45cf95db28a258ec2cd8ba68173178c2f48b7f08d206d45d58605017217742ec81790a4e2e7c5ac92abab3a4aac3d3c815125102e65d586050bd22dfc234896f12da178c0da80b9298606fc0ba816702e62d64ace83bb125220543d396d30bbe05e495581af173e031c30d8b8f019a2cac12392ef858e4f823d3cb592b3a248c3ed929712de25b42f18b6d24ee1e9cb368b432a662c4416792ef073e1cdc17085df03020274b3952ef96b2567449488152e2606d41cf9799063a2e7c39287290c36163c2ef8b8f10f205e4977935d16551e9e35d87a7279532866508622af332d64ace8929102a0eec0da855302824aac0bc85df0a5e053486340b9975618142f48b7f2a260f4c05c89a70c455c4e0b681352c46045c2ef40b987a20f4c1e683a908d225bc2f181b50a4e186c2ef8b8f02f21bac9c1892312524a5c40a81af019a2cac1df8b6d16b223fc4768231162209dc05c971301f2243e37b890ea4ef00ac017852d0302177a650c6f50a06328424f83f124ee5a7c21b5001819a0ef4800579781f25e5604e9300af271cf4b735791974217ac5c1578f847223fabc6c6f10d315e2e94093229243107c3518920ac570544b1557898b060522bc3d3a9117e16b2bc2c4112ed20fcc26f562d81da5042090c1212c595e0e2409781812a03740595637ac6e02fabbfc45701255df63bc92dcaef711542658432a6171364b0845ab82564c2c2d55779910e01cab88c0fd2e215dde26780f701a55dd63f980b308ee1042bb9c1752e915dc63448208941b28342d4576fa57207c2a00d40103715db607c80beaed703e4980576987e2114c208576788b617023eac097016518863be86210fa95d962208420901b218c4065763903206e2bb0c09b01e202fabafc6ff0fa55cc604e9302ac7b044cb98532b809e58f200bc017003e024a187d32b02690c0e18783030e7100369ff800caebb120c059575b810e022c2e4575988ba040428e48df91ee237c9bc5757860607c2baac3f125a210cc37d869aaea70564b0f40a1813e028436a57518aea5d32b54c2252d51592601c9648ae9f00e40ae844d2c915d360b595b0ae9703c49805749807e03e404944c7898e134436a47d58dfe1f52456c7650a421d043c58903115a159aba3c73d03f55116310944487eb0fd420b44db89aa136c36a4295852a0a7c36a574581fa124c05080c0ae87042417a8128ae8319240df573f82d615d40a4573d8fce218c1a5573b806207c2b9cc10902ba14fcb9bc12b261616a2b9ac57d023a0522b99c4d71f495cc60b88134ae5f136421952dd81164b72b96c22d0d0521e626c9470800721e49d4800308415cae252851cae53029414a80d4ae4f114c26c94b6ae4b00f422493a886230c4496a570f8eb21d5c0f84ee18e4e4b02749c55b1d25234e46988de9d67028c9af4e6d8da25c3a735ce6d1d663b8417c8e6aae47037c728570f84f2581413b4e659cca05747524fbf85e6056c0944ec1ae1e3efc76055e585f25792b90c16102b239cab8fc0f101360342b8ec043007e09e2b89c6d10e6a19b4339872704ee09cc4fd9712ae374ea43c2886106a15c660729717812e02c2b02c66d0ce65812b8ac1710b915c4e18e81f09d6b059408881349cdb3ad473682f11ccd3ad617982f51d695c4624d80beae1f087410b8eb0ae1b03940768e40adf35be45de570b809a085cb84c7e90fca1fcc006c7fd00195c1e5c386a317095c166f68df0ae07007c03b80beae030c34b7d56ff81360352737c17708ae1722731ce6f0ab6398a6dbc8d510d60db26dac16d027536ce6db8db50d4636cab7ec11302715bee3368673152d5be6336866f2def2eec3518bb890934b4c42456f3804e02fab78c04f00963a12b77c0eb279137be5d286a3174537b6336866f1bde1a8c6f656e58e5a1ccc33786710b1e16342648434adbf3d0479a87851de15b5e33786730411518e36c840128c55b2e78685411e695b0e2679610ad8319b43388414ace322243f342bd85060af2b26c94b129e024ab12c945128e024a165c2cb0e114c5e1968e7a93f701044fd4eed9d8239dc17a8eeca5ab05bc09d4f2da52e0da242ac3b310aa23d278ac20905593a460fe8b5c95b70c8c1564ac581fa1472555c60d1ba92a5e11681f094fb1d3433b82fa940b3c54796855b1d2127ee089809d26bd001e02580071f651fae3f585a8926b0bd434bc1371f3d19fe0b59624862f115c2e240078d2e013c8098a050aee406c54b83171f3e001c807928307e22a8c3ad867f2045001e18b8f9f152e013c8098a050aee406c2c190210aa61a5c0268fe90a82) (ReplayFast.packedGroup 6 0x4bd2be9c84d03f55f461c68b10af9f1bd430884e4af9b09041394db78f4636da9e7c1fd279e5f2e3518074af9352fcbd8c9110d825ec2a21d44322b95f1e0fd88672b395f1694d88672b2d4e1623793848f4f1bb430680cd0f4e1f22b55c5272d555f061c497c0906720cc48e54bfa97e4d62a06c51928195f0eb3693c52b215a2e16c83892d155f0616c823506ce21ac434883110961d340eb8e7d05f60adc19f83deaf7f0d043b3878891bf199c46f45ab82ba16aa001c04f000559460ad965084cf19b413355ff82c257faa7cc5fd29f155463b99550aab31e84aac56b58eda5ad2bdcc0872c455e660b197988d2b1d1c34a57938ec25e4a456c5991159592e0a9964aad8b172cb62560f8d7a583aae0c7732b815ede16d97b8aeab1be4bdb54c388a2530a955c45925555d0e0ad9742835f126c0d755e588a65d5293bc47324ed084610895e4a87705b4a1d565f8436597abdec6052b39538e30894e2a91b1d8ca4655258c065492944c6112511071633581c4af77133ca275757845a5d5abacc6572eb124263738908ac3b1154b0e55e38456578aa3dc76928f551563089454aaab1834aaa48fb8ed223ea473c7a311cd2c961ce8b24ae97026cba556ff82da588a003c049000d2a8e2298aa281e303c4b7f48478ef6211aa80c75b2a0152de22994b6898711542615337838e4cda999c45326654c4e0219312ad6b0ebcb5a934aaf7308d41d78366af6f1dec34c500f85c2403ab9bc15d2e6d55fe162957eaf6b4f4448e87acaf671dd49d057b1a5a60d9abd7d7690d315eb624b92b8a74b0f049d257ab8c3a5a72bd4c5f30f755e9e35a86bb2c195e9624d870caf47033437783bd0c1a1f24493933d112e0a4436284c0a7db08bc9f657a18dfa1a72bcfc22b03d95e7647b8853066d0c460b78310941b18cc506579b81fa0312188c311061d5e663c2834eae6b012c0ab87e8ae5307b4ab181eeac4f1d4c341509f81ea0354b94909eabe303dc2679470abb704240ae95f0a9f7058c3f454c382c61e142d7400b807a21d43f4800b0805527e07d9794a7f303d4a4b53e1a7fe5e02997d32f03714c6607e849b2c354c263668272a557011407e8499012600942094845908a2072864c0ab01521b52857c2831609403e16f8032a017071cb1350018dea4c627fad2791fdf05f40194feb85b60cf49fc8366941b111c29e847d141a100a7ccc77d20d53c2e16f82e108d93a362338a2919430a54477c0f514951a562f594fa8b03118424244bf8f161c642a442b38ce219bc399872d0b120aae22a843483570acc36682aa817302e40d58ba086d717742ef85270c4506be04e93b9014106ae05c88170356178c4be8bbf2f2206bc25f8bbd0b02178cbc888ef0d2a177c0bc81b502e63284746877506d649dc3cb8387078254421b5c5f925ee1dd430f8b2f17260dacb758b709d1b05cc04388ef0d2a177c0bc9713271a328497b87750c3e1e5c59780d717261d4c0668415201e3e7c2a0901a994317e45d681b517824aac5ae469592fa1a52477c97d0bb21a56394872f0b0205cc3cb4581a71a544c2c044bf817206bc5d6881703561664b1d8b5c835f02e45df97910bc6205c0d581b50a4e59cc2ef85d9178205e42fc861b17261bac4778bbd0ec21f044948815097e1a542c7872d16ba0eec0d780cd165e1bdc36a8231048e23fc5b8469592fa4e34a8981670b0306fcba48101094512feb398bc10a4e176430d85f90bbe4e342c18581097e25f44bc84a301f20274980849f15464ccc1f8866d194205f498e824100661a5417181e303a13286336817916e206041da928b02420e2c3ad8b46897f106c5c986eb0ec21f04493889709d6115425f84b92dca033435c8b2f2f261bdcabc86d5162a091c487c38d16e123be4778101037e05cc3cd48ef8ef2149c2ec861b0bbe23bc93b890f0b1e059ca4f81be921f527c0df808f086a19bc251809d03020484941849e91df1de429385df12fa25e40be817f11de163c24f935f25060fc439c82e3006523be29385df02fa541a40bcbbf08d25e420d5c175037e03e408085e3177e128cbc840b98bc602e42f385e5171611a40d58175215d06ae65080b90bce178c2f28b8b08d2149cb8981ab0a7e14f42d08bd10ef2530c0df8f4920de023c0b38aa311dd06ae05c85e71942178c2f28b8b08d2149c2ec861b1736177c74697130a8e06ac40b8f0b1fd61514a6184a52cb202744878f989fd72e6c23494c3094a596404e900b121f03344878b369e1739cc2a28f0a902f2f5423494c3037e023cb6084690c0a149c2ec861b1736177c2a394c3037e05cc0a781792e2606d498490c9166e52141de90011f323fbc0d783cd07a6041c40b8ff51fd624ac179821f2aaa5942864c1790c0a06d437b86d50152091c5bc90c9076a43643d3c7a7035d4c2623485270bb2186c5cd85df0a8e05e40d180cd166e1bdc36a82310152091c5bc90c921b2248c94b836f05b62d92864c181023e1d7c3b0858f26124a0c5e8454782ce4fa20d5c0b90bce32842f185e5171611a429385d90c362e6c2ef81791d1a2f54b8990290a8a151c29c90c9035642bea6181be83573a240b990af03561d7c3b0858f17a24a0c3cc41ab8c0a06d486c87a1124a24a447c881505d606ac0d68b4f019a0ed459b953516f1436637586050f81328605c85e71d1a))) (q (ReplayFast.packedGroup 6 0x4a5cb4558e78dde11849b652e39dfe4b8ac5ec38d317a51f2c72c2cf07c5638e3a085a50f16057c0aa81acaf935f245a358e18d9a09dabc9c6ed2f2557f6afe87a8b1bf166491c58dd8e8216941a4878aafb75f64bed85d8b1b71ea436f8b14b1b302e458a839f07c14bb637592ecb1af1a8cacf53798dca4de23f1c38d046a1b7c3f157c9876a0e2c16c97a72f9259b2737c58d1cde164aa63c7650b32148445894c6b1ab0e34af657b587165ed2c69c0f301a563462f5945cb18f2494466586b8e82329c65985eb28ba631cc3558cface61b2c9cc58cda43248843c291dab197116438558c98db262a2b8ec6d308e611d4b8e8032b18f1d046598cad28ba1b74c548916b18b1b2cc5a58c3af36605438658c18efa1ce2c5fcb8308022ee2c5ed3c511d930e6711860d1bb530466088c3718721b74ad1580f8d0e603ac5dc8a9122e5172c5cc3050e7162de2fc956cb16b149c30e85e0b1675e445df58b18bee4a8ac57c04300820c82c56d84110d162ae0bc929eb1530cfc200874110fe22a4abb934d03a61e1418c81250aa1629e37694beaf5f1bc4bd75827911a508c33286d9304e4eeabd7d7af2571629620c84590e0d628e83b926b0a824932391c7a10e4562063d19297310162863769358848b4ee412285deb13f4b5483a58618a06618489b589da2a2626e86d818322052aae3058aaa992b1bb464a58998dda59d6b3a8910b12f2efca778bb8b12b1bdc98756a790d25a9a391d60f0e4623e49e896a7924a5a9ab07c6c32c1d32563758c94af6b5ed447a58939ff6064c89753938dee4e4ac48d219241e150482f55798dee55e2c47ce8d134d62363809392b11705fc0be935eb113454480d818b21b53576688912d1ab94e6630e9398b10f487c7fd81a5217562160668ffab1070de436a5881b0aa23dac3fc0cd0c124062122c52d0a5e091436a572b810a011401f807f2e56204289bc5032b35203e80190c3031644da00ac015101d61ce2818467094155d622c84189b8b1ea4a7786dd1b894b5e2cc9872862355d418892d6885f10bc34c5683815e5a0ab47c7672d1d61f637c8698abf31d94afc9292b0f7116c20c52dba5b61602343c04500861a1ac07d80f0d0561be1fe986eb0f3066c19c58778e8222a4462878b0e326192c3ac461306961ce20f8562aa9f1484aa758718a2617bc23484a2b0df22a42a4586d8bd62e32c35c917118a601ac34c7870a7a19e2b4dd34d08025a6aac3c6672b0d4ade95b8682b0cf1664c32d84d0a9160be0f584e7305e55d2c31c7ad109e2472c30d74b09c52ad602b8529156a048ac2fc7ff11396176bb492b89faf0b6c3a38fd6b0b71144bc3536785be4d9ac2cc7470f3e615e29082e6b0ab1b0c38f8366b0a711bc2ee4fd78a423f5ac28c4010b01613e38184e4ab571dccad5584d87fa4ae2c25c4492f0d6126a9f8bceb08f1ddc34c584588c223527ebc7731fad1a8602a80570d41610ec2089170f5961063b382d720a160fe0e38206b07b17ac5b4583b821204a2c16c039007a153a173c66730590926017803105cd0916124824500655186a30867cb0731b6c33c58378a9222ac40f58358cce1b9c46a58338c1e5b22c18c40d25714a4e3a09292b00f1d04c03554d8a425532885c703221560be1fe81250a9d600e38184dea5271d949495801847a600cc00933704e560b63b788f8b05707dc34d58298df21dec34d582784622352b52d4132a5d41463a096a4a09f116c208504da09e413482858258da609e2c11c043007e09eac10c02b005e0602aa7c7652a9d566e23384a2aaeb1d6caba4203840642e28f2c1ef063d44b63b3959aa1cb5da434250b98efe4dba848c4610915423637088d49f933f240d290909f8b3f1484681a52259413e828853f0a8a47927fccfcd212e06948a94fa79ff242e40c98fa69ff3063c0c58ff8a09b413429e904ea1174394892819b211540de8129037034a3e4a7aacf611e8a06947aa581f82de588ac0ec24105ba0e641c15363848e0e02963d2c726c60e0abfcc75b2ff1606e39785e0ab6f125436a43c5878a56dac0cc0a1017d5a16b42809d04f1605e3f688d0b02b03ec06258138d96127a1f9c3f3082d604622d8414a2571ddc34d4ff79fee44ac0c590b6aff34ae4bfc8682b01f0794019580d81425a32c05c073114613e2c04cbd3176e601e3b285990f1510be02b842f0065601604885c4a94703f4bca52f5855a06ac3819470a3eb1b3436886d32945479e97a85d8815702ac04e84a2a0a347d4828854123cd600e13b97610355600613b97612af94e5e9cb86d30bb90dde39b83770bbd5ffeb548682a64f4c9cbfed3470b2522b620f88acaff74b1c9b1838491bf1dcc333841f11be207c19a88b50ad55fe60f292a6afef4f349bc4a298dea119c51484df2e962a8c25057f5813a030ab01c2dd2fea044c95f960306395fd616e967b03de0234116813506395fce167870cafe308e416d81fd066e0a2cbf7d33d10ad5106378870b28824dbab40d17f04b63df2a72c7252d0108fe11f94e4afdb091c99457eba90a03640528382afd306147fd57e7ad9e052c0b2831cafcb1bdc1628708afc711a49e157e1856e1c3abefc6d70e8a19ea9b3c73705c24d9c2f057dd88de4f0abedc47500655f6629684730bb15f5e234931cafab19bc54e935ea5eb1ccc36a45158a2a) (q (ReplayFast.packedGroup 6 0x4c7445884690f421d0468196650a3e44b2645c767065e1d041c982dd06fe4cfca7898b30bee32b448892811ffa61ac6454cad995a37141dc93b11c1553c6197839329d659bc16e837f2c061ca499486d30f0616fcb3285cd14520e7455583b929e248d2b32c5d931f6188a7cac4691f29340e46f8d02aacb17dc9518c95065e62cc29393290da617642fc95650f813e5612386f71f2a0ab49c986730cde1cd410483850106622ab07c4690ece0cbcb37966b2c1e579c23487670bc60e74951836b1ffa5cac0be8927279a48dc3788efeac1f521c39a9392abcf0e74ac0cffd2acb248c3ed9896a5c70cbca75966f05ba0dfcb01872526521b34a9a84690a4e1d9cb3e92a30bb22a8c64a85f90d321f0449393cd246d32b665994ef195948de1ce922997725f2c5dd4ffd8772628277fc77f085d38762cc8d0f8e826402686c2c3323930c6293956491f70d041d782db0ec21e8cb53960f30812196bbc97648a630ebc16d85d90bbe17e40bc99130f890cbe5ae832f16e2219429895830ece30c41a088fb25d620f41c38b2f05b60eac47a8e0710d123ee5b8876710ca2f047cc83ad11f530c63d187831a264e1c7cc85f90b7e642c681486596ba1d843c1832f18ae14c4ac18b7105b60ebc43288fb25d60e1c70e87830b7e1e8c3a08d0317de14842cc823525c523ee5b88783065e315c298958318621e0c2df8d031a1e34342cc86a3246d21965b883af05b61d843c1832f18ae14c447d92eb070e219470ec341107a381c434968b11ea2f72703d407066e2eec0fe8b2e90cb4bac1c3878318ae560c687886517dd376611a96b491f70cbc5b88761075e1e0c62b853111f630c641e8c3098af560c1d182cf07c60f7c0b9835f059708b498482ca98630d0416d8c571c3a30c4656968b1b7b07f44349407066d315e1a082db0f46199462b968b071262b262bcc33279e2f7247dc32f16e21d846de8527075e0b6c29895831a1e343467486e50d4652044689281119e4b4c3e488fb00ea17e40fb8c57058e1bdc38681ab055a3f5411896650bc136f629383af05b611a42f987bb2546177c2ec838702f217e41b4883d27a232549c44531a7b62f042988b5c9b271e0c2df86651dfe166470347ef924a1f22298c5310de219bc19795830fde11bc36a82311b2636f43ab92c12ffe3756c2e869c9b7b1e0c2df8b71075e0b6c3b087a3314a375443499151b7937562378b71075e0b6c197934b06de0e1c0bc87b90e5256042f04dbd9b7a381c20092289b2717cc28189a7226e5fcc6c5c2d329d11fbe29886f1065e560c5b88d8b278e0b3c16987ef0eae5a7cbff8d928fdf4f1c1638c9505a60b3c1d782db0ec21d043f78dd50a4230ac65383892c1937561a087830b7e0b6c3d187411baa381c6568c310b3208e4c754dd585b61bc43d186652f3a07dc3838d938d3a115428e47ef9a0633cc29087ee9b171e0c29885bf16e20ebc16d87610de219bc19787a308d217cca2d930d0f761ca411883870bb24d2c2fc886927a2645449598ed1ba91fbe3d18c5717de343467482390db6199423087ee8a63149c41e877f16e20ebc378866f065e560cad08c951b1614c4c5293c7056e0b3c16888ef03ea364c6798dd918320d04be081d707aa45b26c9c3af1b260ebcaaa892712464cf494b968b17ba0334af34d9398ae343467480cd08023ff26c5c6f10cde11a42f9930d0bbe1eec05483a3049e35fe016818091bf182cae045318eae5eba197c531065e0eb45ae432f8a62365cc6c879f1f32362c2908d250ece1d049c393db0bf2187c6c98d7f0dce107c46f9551065e22cebfb88b2b1b3349429883bb1b315f26a2e88672645557e29385e12f924cb2298c5311f32557aac0c5f9324d14c6298955f8f0616fc91c94f18b322eb2298cb5d0a622dc27b6d2970fb656041b34531977e3c1c16d87670f461d04c8c8bc1162a53c41678bbb26f624944919407118a54fc94b87db0a6263447b68b83070e62541ef8b2f067e557abe4c4690bed14c63a085312f921e2c19f98d8b24f1e0c2df87a332162eb281fc61b207d53c616d9919324e17dcc5992a329e21bac5c954f1a6b264a449186bb29e1649e16d99190de219bc234930d0462649cc9486b52ada64ac2fc903eb2571bac64a9895183164a69ac96b512460e2c3ed8b47162a5514c4b59278bc64a8c1b58b9302f21bac47f59258466577ac91d6112be2128ac90c53111f164563a09914b23f08e4c73591d847a59e2c8dc6f50e1938263c185bf0cce3bfc2cc8e08b1bf1e0c70585bf31bd646611a838d31aa4f141b359178f4608d4846c4612119645629085991dfe23e2a40c7412901644e94c836e88631dfc21896c72c82164ac88c6c106dd643e1a091e2b21b1e7c47b88f91246245cafe590b85b6166429087670e820eb4aa88eff29616426c188032b20f0b3c4d34a298a0628a2afcc7410a4257e2c33c52130cd641604e976cb2070b64180584d91521d04c268550b2031fb44529864a86b50d418058ff877a4d62c7ec3bd22e563ee37a850330c22a8c24f484985b208d40eb836d10920c02c7cc3b52d155f8627597e0a7470b1c9d154b38c1652cac7bc5990a421d04454984d0a9963d616c87612c1b0ecc37682392c1963ce8648180aaef1b64abb81d331e34c2438458efa5a62342c76c6eb0f9163ae1c492e2b1d3) (ReplayFast.packedGroup 6 0x2e0c37686650db2234c5dd86f127ca2eb4276955508c2249c972982716291c7e0f59501093a09ea278d39d0f6d13b65dd95a11725102ea42901f0b9a40821b8c0bb29920efc1b885f731661efc3b383a90e8220442058ad3159e371c6598e0b0dda3ff44938925267a225c9e694072546376c61c80cd08c2130425e841b09da13c45688e1f0e3e2b0c71081fd00ea649419b828f0d520d149e4471f915202ec1df8cb30dda371c3df87a107521d04390871f05aa35741c9982f182208cc8464ad1af963884561c6f12d4120463b380bb07522444653928126b24a8c64a440bb1a22e0a1b8cdc5017653241df87bf0ece0ea41b88ad3159e2b546598e0b1c3e1bb47fe92290cda249c492933d112e4f34462840b1c4207f403a86a70d52204437a8ddb019a6494486828f186e1b14aa284bd1a2203bcc6e93c890232b4456a930d2fc608c494f890d1bb5102e336950c86e302eca6483bf06e211a46e280bb29921d9cab28ffd124a248c45887db1586306437a85030816204433687350da22b1cbee838298331d9c7fe892511622aac456440b81761d04beb930d06f63064aad840a983311a42f1825512fa49ea561c7671ffa248c3ed846901761d04ac08c33183219b439a86d115862b1cbf1838298671d9c7fe89230fb61d0437a8c330f521aec5c995df177530ce29387671ffa24a440a8925118a249c9e6933d0dda1efc05d83a90bc60dac2ec897b12ee2e4c5dd81790bf20334c9281fd00ea638c3d3828f0d4e1aa4b774c198a4e5f5c9868f4704620dec30d92b50bc6556c60c95df18655606293866f0de25f5c986837b256a178cc6d556581765324a95c3bf073948a656885f91872557c37a97dc9b8b02eca6483bf24520dc61c3839306e20e546e2866f0de24c32914c767245232cc7058ffd124e4f34be58e210cde5436378877f207e4c346ed8231121a53c60fb936ea45302ec33a876712fa25e45978ffd124e248c9e687db245253bc37885e32fc649f2a64c7bf0176505e41e83c6a7cb166430594c891a75f2c4699480a7671bd4c4749d78042275a744c8af11ee394c0a38e88a763187c237981b25794eb608d814ca6e74a9c1b353258dd65554c8b8926a63f0e34a9992a7a78a1ec2872cf332a551af6c8686b70d7a59d43d44e0b9c1602ec1d490e5254d4b8e15781f7066d4b2e4928f3311f14a9e46f8e0aa46f22bc8d1c66511ed44b646f90e58c1622c4c634f958f3e1d041a0838b2cda5f4c48b86c330813826c1583369a070b6c0bc933f11ce3a248cb4cafb1a2219c7fe4cad90960bea645c38b11f530ae3ad8e1c97bb1bc4a634acbac76436cb6783e693b30504197c0cd21b6051c80d4255808a00fcc39972a81772d7419780bb2b2617e41978255072a02ec30e861f17ba27645658839073a2c545c98bbb04660edc37793ac97bb02ec197824726e61cc439683850bae6232565c8b1115927669ed80ba93af01e409b48adab822eb212ac32f017656fc4eb832f2cde02ecac495931f324f6c2e6861f2a5a083412a80b907c20cfc5d68bbb1726050445649d7865e543405d49ad845e4c9212ad23b21be0cd48d640bb978226b419780bb0f060e5cb378c570f724bac965872b03e60934123837f2dfa0e741dc920922fe41a417c8bef2d020954b4691ba935b0cbcb7480ba8817237c61543798816127a1bac6652a5653ba05dc32f1782322c4eb832f01760e541c38c8b135a2f041ba8dc508d219b4378969f261a1c24281824b06f24c7c24b836a81770dd464589ad17820cbc4ec8241059e09dc05d83e293b30cbc4ec82e502fa0dfa4ecc3bb065e59acb378bdd041a469c4ec8acb0e561a1cc844acb87760cbcb35966f0ece1d046568caf1a06637a4eccacb03fa2762657c32f2cd659bc3b38741195a340c65398da995b178c65680452cf9322e1978375048e19b416386f727260ac47ea870c935b0cbca9a8375195e26b21bac32f178238241ba89d7b16617dc1ce83b924750dd61978f95072a0e1c4eb8bc11c121e0c3ae8c8b0776371478386f118620dd49864f9597823824b078c8a9c133824c5985f727653826704832e81770f7c05d8eff82e606fa704c2c71f29275e5e0832f072654d43b38e0913ae5592704c32f2a6a322a653c767122e244445892811ffa237c65349d7865e0e4c16e837f02fa4ca4366966b2cde53aca9a87670e824b8c2f1958113ad381e37886991c0e4dba5eec6f117ba1c94bff868730621a7402b803297bb1a8434d900b040a1a1404192a6935b2f04197953507261d6c16e837f02fa59ec805933f26521b34b35966f29d619b43b387410f061e844d698b30bee37543c08bdd29ea0ee47fe851f1c12430c8d19417124526b63ad8687135a1a7402b97f89c0f402c8724dc58ece0e741dc8ffd124a248c3ed8dc51a220d0416b8e069b8b57b458a4d93ab8e245a681d66b2cde0df436689d71ffa248c3ed98db177d275e4eb8eff17b932be5e0832f07261d6c16e837f02fa59bc3368c31041a59aca7587670e8226b4c5985f717ba0ee48d181fd177526b63ad868705ba32b45ee8ffd12461f6c4d6955b15aa5fe24d6c9ad2ff12f766598bdd195e0eec9f24cad8bc659f4206897d0065322e6568c8b316532b63b395e7065d322e2348c8b0ece0cbc2f1839d07723ff46c98927124a4f3491b866f0de2))))) (q (q (q (ReplayFast.packedGroup 6 0x1b2c23a882b04ed2f6e1c48b42862f0b3c13d930904e65824bf94201af422f320edc20103b60e1c2aa8bdb163a0e7c5a741db870e0ebc16d87672d4e2314a03884b2c1a0c5c1a087432f7e0bf417d8339066e085c0ed88032c55076e0e181da840308041c397b727a224ac62a42ad847a1bdc16282ac984b144c9d1482bafe6146c05f420197b60c5c1c382010aaa37dc5ed8317070e1d9c16d960d0aaa32941cf82c7185208d4b5a86eb287a374a2aac7670aa908065ed8317070e1d9c1008d010aab1cf440842018e8615520edc82b104e0804a4681da98471e0c6118c1f291a42e46124bdb870e1d9c16d960d062e0e845ed8743107a314a5edc3171e0a0e841d18387075e0b6c3b396a71096583418b834105f6074c41e935717b53c161d08b428aab0e1c3b383af05b61c8cb5388c5280e212c18b83412f7e0bf43c58339020e11442aa973691f705e42ed48df8c024a3a18bc8df062e0e1c47d839f01761d04a718c5512464a5cbdb8b1c98ab18149ec48fb91be1d041c394e3107a3c1246fc7670e820e1c1d782db0e46148447d960d07460e8441e8bd718aa08d4b5a86e50dd63164ad08c50862f0e1c3a094e311be0c5aa71c767102147962ed8f2d8e521eda46fc3610be20e8c1c387b70e4a237c30796af269e1b2c23a8181005a006401081192bd216c42da93e70e11237e2f887b70e5251543a083af0ece0b6c3d188df2a325edc9a5985502f21b042ed85f90f92249447c85211625237e9e8892b11be55545c848df90d222c446f4dc78dd6181c3e44317862e1d9c1c387411b8e59941cf8f2d075e50f4b3e4e0791be2ed218bc767070e1d046e39665073e3cb41d783d507b20b1c16882d30f0659f423785090c221bd4a7197cf0cc2137c9fc80d1062e115c2f0802b005205c439487370e5e10dc70391e4accb371c3a08387075e1d9c16d9675287a59f4b329880acfb248c45787671eca1f2437588df1bad59d61b082cf074d580e28492ff8c22197a796c3af05b64a5cc4097b70a4230ba6e3cf2d25fe3cb46e3860f070e0ebc3b382db287a2d3c5cd83410c1a55548ef892512460f5ca03929722720ce40c195189e5b371cb55860f070e0ebc3df876705b60d841e383cd07960f2437b943d074e2d3c5c58b9b2fe60d0430684612aaa13ac44c9125124606147964f058ece0b6cb0688fb18b5371e1c3839f1e0a0f646e34f058e820e1c1d7876705b63c1497f83e5067e0c2439196a720d22314b5152ff8c1e0ebc163928925e62e6c6818b36a51311bc284929f27f25f3a782c39f070e0f2c6e3d43d17362c74bdb92992aa9322e376960290230b6c1d797a703f6204456842cb9872371c16582db075e64643a087670f7e1e8494495d1037a322c167883d287a0f1c06b8f05218e40240d2923f27b2192432689252476648491c528985b60ebcc8c87bf191632be16796749917388458945378a7214dc83742cb85b60ebcc8c87410ece322c3df96ab2cfa06ec6579289129e252c583883d29920b2cad65289837a06ecb55860f0f7e5a841a983d125fe48fc94498233002532402880551536251a944c93d1282024c3069289161d59f6b5582db075e64643a087672cfa32be16782c7161a32bc58257659c42342ab95c6cb0e115a8641e95ac855f5d84157567d8f7e59d6a0b83e2a64b0224043835e9b8f4c946e356658a422ed2b17ce211c29583e7108c2e9b8f0ebc6e355e784c61b52992cc39107a4c94af382cf1639579e30787670f7e56b419f83af05b60f1c91f83e3037a50f406b90092bce501c4928ffd26b2580e3758c9aabcf069419c5325ad560944af39815075e1efc1e38f0524125a048058b8b166e469c99281fd1f29579eb5583af0f7e0f1c128920907c646ecae982591ef9577e1e383e2ab8f183492755bfa53e3072ad6c3c707bd56061f3933107c15596289870e8d3b1bc434e550d8cce58bc03a54c9a81a1c3aa58c77f0de24f962158698a79f0ebc16d890512064a5c940885106de61e49ec53cb87ce4f261f0939d858e0f1a914c665080260da7cacbcd2b422e6a7a3c3af2d162d3a774c5e325462e6a744c6ed2f1d38861dd912c9c3f1d043c18b5106826022705c24104ed371e8968bb49b8b1dfc2c64d5d8eb63252681c0cd0c1a4012653cd770bd6366a64ac74130cd30e605d8b5c98670d04ad64c31b18a4e6260cc75b301d2b4e1a087a31f2a1aec35b98ad27952b46bd394be9023244436092d326950dc623398fa81772b441b8945715a20dc405d88110786560c975838707925eac3c185bf0ece02ec1d4874116e22cbc5a38bad0f460b6c47a83410a4216644348ee911f122b6092831886e30dc405d8ad3115930460a090da97070b3cb3c48ad817620441e186f327321e0c2df87670e822efc5b88b2f175a1e7c16d85210b32050468193b1172603343048e8911592b5611c937295a30dc405d8ad315a20dc43b380bb07521d045b88bc117721e8c16d83c30cca2cbcac18b4706824f3c5dd86f929aa4e642fc8bad115a1484a584ad186e202ec5688ad387822f02568c0bb10220f0c37993990f0616fc3b38741177e2dc45978bb9175a1e7c16d86650a4216640a0881f1a0622d49d895c10c122e4a408c371178113b63378c3086e30dc4a64839701760efc3dc87bb25d61c942f185f30f421d9c5978bb9317e) (q (ReplayFast.packedGroup 6 0x34043a085a10a961e2c092833f06820c74bb24d019a02632ca6b4dfb85b60ebc491929706de05e449487df124e22342aa81b703d61c8c3d1903f1d123b3435a848507fa34042d086050c7534066fd8c292d164ae43ad8d00a07f13ac3854ecd8e3a24a43ef89271d1223543708c290b42148431d8c2f0c0256fa744c45f08c217842fc863b0b42166c6e9929f1be5307616386f712521f7c4929407124e225c2aa81b703d61c8c1d7876705b608c43608235187a3054336910b0e1630742758601157218ec063878525c524fe12c884091ff1bac8464555907a06dc0f58723075e1d9c76681b703d61c8c3b38925118a505c81f86a30f460b6c492873f0ece199447c851f0aaa11a449487df118a20f40db81eb0c4a1c8c5d48b37179a168429082391d120b3c378878b176a14c40bc955f0bc617e449f4555924a2314493883d036e07ac31287230ece0b6c3d185f7207e199439f88f90a3e23fc2aa93e3194a0b2c6dc48ff8ece1c8c0f581b711fe20f449487df178e1a8c1678927166e2f345c58e8905961bc40bc845f08c2155438585e11736178c27585f90c3618ec2cd8bb4a07f1c8c47f81b7178d24fe3c294c90e1523fe47f903f127e55149655417a7c62ea2965c1b70e462d3a81fc1b703d61c8c1d787671d9b4d649ec8ffd19161e742fe95a1195524fe3a18341036e07ac3918767127e249247fc1db1a1a06dc3918b4f047a19b488581b703d61c8c1d7876706821d0c47f893f918a1e2c2d08ba891ff24949ac86eb1735155636294e28623179476641b783d60ebc3b382db0e7a4b2c18881b7161a1b742f4956d282e18042378b0e836f4b2c2aa893f12760e2c583873d075e1d9c16d8469207e1af4a8c94170a3e1aec35a86d72fa24d6447f8b170b421494492892902f21d6cc2687870f161f7c2f08345068617e4094939b0c7620040db844f275140fe2aa85e72fa123ee378870a862315541c5873d03d60ebc3b382db0622178c47d903f2b5e5514abd55af8bc61814ab6557b8dba1b5c5c2503f967e1b74ab694170c0211bc5a048fb8622076c47d903f059e1c7a81fc2db075e1d9c39e83110bc61af428f8469282e1ad435d88ff02f217842fc86d72a3207ac0ed87bf06c20b3c41e8ba30b421e2c19f903ea82f1af428f956d0f5217e448885e125024b4ca0b48fb88d20c4416d83af0ece1cf42f186bd0a3e54642aa838b03d6076c3df836116860b3c2d085210f0e1e2c5a2833f11f62d24336989516421bb474481790bc217e481fc3c72af64e6a47dc73d0dae1a8cab68b4b0c0240fc5a043118e7a07ac1d7876705b60c4436e85e928be55b435e89110bf2147c94092d326b21b0447d836e86231cf40f583af0ece0b6cafe831116fe179c35e852117024a8caa28b7d170a1804ad74311abfa076c3b38469059e58243369679046214c439b872f062158260f584690e7a0ebc3b382db0f4620f4b0482391ffa14c4492851f11f21af433285e7174558265958b310bce1af428f85d90dae62daafec55507161cf40f583af0ece0b6c59f84691686179c35e851f0a62176435d98b6aadf231c31d5519920a240c3ed92812bf95326275863a9d9b23147665417a6b205e4c8853cf8dea55ba9e5c1d90cf933f636e984497070d4c1aa94c8905720ac2ec42cb8cca1b6478241eba79e1c8c0ed8361059607ac6fb855525960e2c610954519f907ae0f5872303b64f2ca8c86cd282e15541c597d117062d0aa0bcc292db636e20f5c4770e46076c5d4855507165f445a181eb062d4f3ea0b872303b60d8416593cf17465824a8c8ba0ac131cfc33283af0ece0b6c3d186e30de21bdc9ac8927124a248c9e688f90fb6147cb0386d729de178ca7e8b2aac0f37fcbe58ca4aa331c8cb0385552fa254645bf5607985236e4a8cc5132fe5505e39181db06c20b2ca0b54fd84723c14a71c45f0a61505e9e78ba317421b643328723075e1d9ca0b85552fa20b3ca1e8b8f0dd611849ac89271e0a5f9459554178db2199461482cf287a374c375846126b2249c782883d19494f3e39181db06c20b2c9e5d2cb0e462ea29c1c46f0c221782965c38d0aa93c163d186ed04722352656c73f05b60d040eb968b071232b44344ecd8b4262a43c54c238e865efa5f8c32d1d992f6e300863a8e471c8c0ed92eb29c61efc3c183610f72315cac1873b17b62fac6108c2318a92f6e0ed9583075e1efc1b08bdb282e4822391d4e318721684965874103b65ea497583af0f7e1d9c3c183610f721eecac187270bc64e0c3918c572a3211bc37a98a50daa08c45f88341279e1e2a5f8cbf117ce4f2c5f64c578f721c9cbd48c571e0a55e41e3472386c21d9c1d781db29c630e43dd85e32706560c2d092cb0e825ea497582db04a2546437a98a50e460e245a28b3f16924f2e30d84010c0a493a391c7232432483caee853b20bd4e0e2d087410f7e18049c195e9124a06d446294fd27954b2e61c85a10e821d9c3c182db0f46154c2fe85210b7e4b2c9ec4c2386820ebc3b382db184557a637586012735308e4928923280e231494b83370f165a2c0fb8c22aa33076c3dc873b075e1d9ca8c878b06822d02a8cc905252e2d04b458b0ea9c7076c9cf528fa78e4bf25f0c2db06de239c11a8be09bab1bc46ea4f05859e1b4c365847504ee581cbf94c5386aa5032415c2cf0da6) (ReplayFast.packedGroup 6 0x17dc48b8477115222c4462854927c61e2c1fe844b0686101443e882703ba3aecab18baf282e2f0a683c7410f460dd447c89172ab6343c58b8d058de652623f6c4bb0bea12c43a0876705b618943f686670d6e1ea448b88a911622314c168f391856166464a980725263ccc2a483450686194c328844b1d5a58b47914c2b8bea12c470e8bb08fdb1d043d1837511f21fb448b88a52ab61ea45698d5d299a55ea569cbaf2a8a2c4a25dc4b10f0612ec68284bb0cce17d42588f391a0e30ac2cc8f330c8a2b4a683c4bb0be23ce2682c0bb0b7e16847994c2b9c3a385225dc5f509621d043b3878305b61e8c47b87ed115e241445284bb017616fc2d093e30f1615241a08c2b263e0ff4a1c94771a0a1a8c33b8d0729c64612615c2db0e821e8c3b384bb017623dc25888af263e2256ac18bb489770b6c3a087a30ece23dc48288f9112a17d4a7e9807068230ac8c38e1d1a2e1bcc7ae9689107a1c1c67b8cef18b613ac23080cd083e1b9c25d51878f460b6c3b385f50e8223dc45795f90fda22942cc8549120a601c1a0918725c62d228c3c5990e8248a43518677230e53346764c2b85b61d043d187670fda2294a7e85990a9223dcafc85f5115e560cadf8c2b178d56fe2cc874124521a8c33b9187299a37228c3d41729aa46143229186ab5f08ac1f354fd89622ed425887a305b61d043b388f929fa21a45a283ad2d162c4c1d1939eaa0b184ca3354fd87424e7aa71c323305153363799688a993191c38354398ece0b6c3d18d0b06821e2c4828f3311ed505e37c877b30fa1a6c20d900b0ac617e4a8252db8ef65354c3e85f92999387637c877b2d2117d625881b725b61d040db876705b61e8c2fa94171c3a0dd439f9439122e22a42a483fd17924ae43ad8b50a87351745c64e1d836e2f54a0b84b10f0638747998f390be216fa70ed58309621d040db876705b61e8ca1c45f58e8206dc3b382db0f46505c81f85f50e7e532405d874106ea2d445e4875b1c3a1adcb30891730de4ae2a64c741282e17d439f87670f460b6c1ba81b7184a0b6c5a88b3917920eacaa29919163d17d62fa9495836e2f52a3cc2cf2d1917d6a0b84b10f0617d42df85f324d517d6ac184b10e8206dc3b382db0f4617d479c943991ee241470f54178b3240fa98fc5ff2aa1343e3ad85a11a1d4b8e3ab8e1ca5b714845db52cb9336504281fc4b1036e2eda64ac04f0096159a62bc2db075a060c1b74bf791523252258d7ab09612f865f094ee95a753545e644b198ae06dc2588bd50bce2fdcc3644b198ae06dc2588bd516a20e2c56944b198ae1d040db8bd50962551458f85818dbe4c7a258cc57036e2f543b38bc90dae53bc48c89171222231496984b101764f8c3519533179e5bd458f44b1911a508c5e486650c1e5aac5c6840129022f3c378877f1a021a645ce8aa30b02493c27584b12fe6645c58f4ffd880230ba7a3c603173937ee48c888d185d32b629e906e98af37ec2f194a50bc606dc3c183610f6e1d645a88c5717922c7c1d68cac9d9b1a8ca40967727c537ee3a081b70ece1e0c1b08dfb01761684ac183ad16a20d043c58c57120a63a458f4c578746315a6fdc1b706c25aac5c685f124ee529420b947917912f863518be09a03183c293846f25465b1c32894e098ab0e84b1c4c3d88c24b6a617c4ef0b01307630194b497ef5aac61c4bf18b42246c3ef93690c75224e230889297c352549f1473f8ece0d041c595eb0f151c8e24284eb0cc1155616d94388a63185cb4e441384720d9a122c3f1082507ae2cd8df283b71bd427141b7836e1c8c3b381db03d63ff459b41eb83b615540db81eb0e460ebc3b382db0f46249c492892312524cf49e692970fbe2f840bc82450cca1cfc47c851f163a08d436d8b371e0a53f437697cb08be178c5e685e10bf22ea42d085210c762ed4275877f288109161d781b70e4615540ed8923252e2f840bc892511622ea41228b9b253e381a122c1db0ece07ac49288c50e4615540db8ba90b421d043c5834125962c745e3875b0d06402c45886250f060b6c3d18601048a2ed42df852126ea2fc447c4245966e649485c8bcc83b707ac62a8555036e07ac3918767124a231412281db0a6208c411a8ba927c61a8c37b8c430cde4c32298c1db08d21e8c16d8925048a19943b3873f11f2147c49487df12464a5c0db81eb0e460ebc1b7853102f2178c2f08ba90bf21684188c63b09d64e8a100c2c70e15076e16d8925048a1d9c39f83af280e23142aa81b703d61c8c0ed82010d7608d460a8c1d17ee0c445d442018f460b6c49282450cca1d9c39f88f90a3e248c94b88c51162501c4938555036e07ac39183af06de05e458e8b8b11fe2e6c237929f0bc22ed42fc859b276e05043c381f70ad21a8c20d8200983b1cfc3b38341066e1e2ca4681f70b36310c85c8c2e848b249446281b703d61c8c3b3941712464a5c2aa81b70e461bdc1638c1d0e1630f42348555036e1c8c1d782db06de05e458e8f47132626545e3875b2f5a091260ec555036e07ac3918d01046a3a2460e4d01858e1bdc4919297124a22a42aa81b703d61c8c5d487410b422c747a38bc717161d6c2f292b91a020ff46fd8548987b08c411a930d0cda30f2744cc150bca30a2680c2c70dee248c94b8925118a22a42aa81b703d61c8c0ed83af0ece1ca428f87370a4e))) (q (ReplayFast.packedGroup 6 0x32a4a9a8b72995357e43ad8ca912461f6cc6a8d5d0e4e2e14c4a8b16996f1d6c5e14ca9a6f62f0a64bc3112a6a1d6c646c3b50776349a4eecd81017634fa188c31118721d6c65b87290eb657e496b85f913ba276c39d87252842323436e85eb1aba4df448c83a9279a58242ca8599195216342c4841b1b7a07dcb0a860d192d585639585090dea2bec94f842d014604640c080332cde092c18a81d0ac131ca496b85f9284232346ae8917118a24649e685eb0e761b749be87610f16183464b850908de1bd426f841b1b7a0ca463552d78ec24ef4492892311621f6c6ae8c8d28425aac3088ca9192e148496b431186221d6c5984311ac12585439d95f90bce16843b1875b2c5618144638310ac5754d4adf56158eb6358405d953516e958263ad872525e231ac05d906b078231f2afed7e30bed57e63ad8759178d57ae75693f9287934d65d78e2116bd0b9e6bb82e71a6956fe6b280bb1b3956f63a995bc84a7094c24555bd8de61dd434055bbace21ac2acfc75128e5561e0c8901eaac7179c3a385a10ec25372aa8c6ff09bd51be051946eaa7f115c21b550d8bfe56f2a7fc2cf04ed1a063848f490d021c1c9ead3d50f2953f6adc962aa9e740840c590e0a9c716fc93654958e5e1fb2a3bc7db29dd50e63b087c0a82f0b5c3a788f6a7bf219c6ae5379884e13829a6c46931694b8e9718d1e8527089c0e6829304094b8ead08d228983225c26052db84de527a95bc14b028a1de4b2d52778ea21eda8d1d1cb208e15048de518782da04ca81fc80102591c8e2ca85410e453ff62338503093d3dbe07684fa8187030cbfa824d07053ce635181fd1edd3cce12394fe9e4f128ca4f870a821f043cac342af8dee08f416282af04ed3c8e95b93c69ddf041cb244ebb8db6635a756c5092f9d387e11197989a1b0e7c6864dc78ed6371a12ac4a704a938763a595ba9b7b1da49bc4d5d8e8e634268bc74b2699343e36d959e9a0f072cbab4ceb8e8653ca629c6d91ff9313e16d8dbd0aa930ae30985f10f6e13c439286cb2d21309e9ef969095a71b2c9a7489587ce1c341a98c528fc31f8445b487d8d961762215c77f0de2568438487070d320b4c215851c8e7f117428e45f5805a093a29cc513184e5a2229bc4690be613c2258c5130e19077611c96a50aa902ee3b382db0f4612c40ee82e70a7214dc39f8341103e17d405d88278bca2cfa40fcb3f0bd62d3a2fac1b703ba0b9c29c87a305b61d9c25885370e7e0d045a8861329aa14842f18741294a519c2fa8b491696234c3da45f58ece0b6c3d18ceb19da17d4627473f8b3214843a087830e7d14de29c81dd096214dc05d85e5170114de29c81dd096214dc38ecbb50bd62e0229bd03f0962077417385390bc61d043b38361294a1c7493b8613082e5354a3391e52dfa14dc41386650cce383a38ec3870f7514e625887410ece1e0c16d87a30e3a02ec2df85a11e6614e4290881f116a4c7a29cc71d017616843c184b10b7e3ccc0ee82e70e821d9c16d87a3168a0d043c591f9120a23dc29c989e8e7f601c48288f71dde3ccc0bb980506bd1c7638e81dd06c2184c39f482785b61e8c47c88690aaa2cb23f6c61328411c7681f852105ce12c43a081b70ece0b6c3d187ed292a387c38e8b508fdb40fc29081dd0bc61d040db876705b61e8ca5287ed0682601c5e491a312091fb617381b716a11c7648287db11ee1adcb36436f87123122173c1b703ba0dbc38e84b10e821d9c16d87a305ce179c2f58c391702184c29094d528ce2e1c593950d07561a8cc8c8b852a8a2c32173c1b703ba0dbc38e85e309621d0416d87a318aa2ed45c585210bca30e430994d528ce2f3459b82e7075608e437481fd10720a2c379944c8e3b178cc368c5517a90dbe0ee871d0bce30e4a6684b1036e2edc1b781dd0e3a179c61c83610e7f508429796150bc6144c05581808e3b07742f18c5509621d043b3878305b61e8c38e80bb0b7e16847998bb5017214848a888f70c5622bcaa8471da99a1c721b7c5f906dd1c760db958317a917d6351950c86df166429084b10e821d9c16d87a30282570445788f71e66545c74a41dd89620774290871d168a1cfc3d281dd0a42147c2fa84b10e821e0c3798827017616fc2d08f3524d617dc234930d06de17e45f8955b29de2b4a1b7c2311e6a1bcc3b382db06c2519c9c385e1075205e4864818106de00b4434824f118a0e7c3f6878a904f17d439f81dd0a42147c258874105b6184ca6a938728420ea441399191232508c5c08bb129022b4a413d45d17011fb619f94d527421c9439897e721b60cb4a7292fd23551c7639f81dd0e3a1d043d183410716610a39fc1dd0a4212c45da85f50de61e0c258873f0b7e02ec2d0926b03ba1fb43b385f30a421d045a2834123f21e2c96a890520ea4a5c29d9249314a4bac1c38555107a2cb23f6c4b103ba148444a473f83ba14842588bb503ba147c2fa86130be2176436587b709771c94b4841dd8bea12c43a087670f060b6c25d81dd0fda02ec2df85a10e7e3ccc3a087a311f2245caad8d05160d1fb60ee84bb0bea1d043b382db0f461fb448b88b12a7e30ac2cc873f25b62d2a3f6d45d0f5a556c1c58b07167e19ae28986698de65fca0eec7410ece1e8c16d84bb06ea1e942fa84b10f060ba43f680bb0b7e168468386670d6e19a43358f270f52) (q (ReplayFast.packedGroup 6 0x8f422f827727762e24249870a986b1d545d38cbb027e228410086d70eaa598448892812a6a4d2c1ce4c138bee493246ac6d72cc122869908c12827f1d5409f932117a51ac6c8391f4827f32ec3aa873b0d6223546c08c351ab61db409f95351b2a20461c68810827f1d5409f86b111aa360445051f5984a144c3ad87270dea40044d382d323ea2a8cc0698729b0317bc28987291963325c23484a3293e1c3a055c5ef0a26325c05584690946536cb4686cd0961235635896db11a9306e2f7849e91ab1d54358813f0e4e6254450ccb12702356a358c755177a329c1008cbb0eaa1ac448c8c8d29dd0c0e39487270e4a0b3c1f3830331e11ac66c095231976508c1008e1d1a2e087420085eb111a1b5c3cf866504a6510460d85090d62117c35f870f056e0b1ca9b46b1911a2354242848b0dca113c07486b1114213f260dc20119761b5c2f5840128463874332879f04a6306aa9bd33d0eaa2cd41de828d018e3ab2a91c73b0402508ca8c87551635094e446846104a623faa8cc2cf073e55daa20c6c504a536063aa8b88991b32345d3413f8eaa2ef449187db040232eca778927194e35742f18929102a508c36b87550e761ca45c48989131a4a846c084692842144c64b8c2518361dac305849f324605e459a83fd077a033433e86790f4e40540d9821d089e03b409f94109a534e04694534ba7022d8a96bc24125ad4cae3e387c50d8257d2990d2a50eaa2ef43aa8ba70eaa2d8c39293a10bf21bcc9cc9321040219943aa873b1aa62eca990c7252dd61d545bb52d7b03a0e64b4252a58de612ea44ac2cf073e2252277c4010db217942775289a5121c3a8cbc9272b2d3f6e984870c987b1e84375846111aa21ac493959506cd13be2778c3c9bbf1ca439297fd0b1122ce459856a9b4f1e8416d9197269536762cb8e189b032eccb558b889aef0ed49904d538a42165c69fc7a305b605043b995229a6b05047ed4cbb8eb21d545e84cb78e4a4af2653c755174d32362f58b8898371d545cc4c138eaa2f4a100c2010eb61d545e249dd8eda2042100c2010eb62e8a197c1410b360cba188c6f726190b9e39292f0840327743ad8b312bf2329c1738c3906221bc430287610b42179c39d88c70c7613ac10049dd994e1d84afc82e7187216842f383110e4a1bb44ee9359124e248c494933d0fb61f7cb3086bb0c0a18ec275944093bb0ef465343158dda63fa173c31512224a041738ca70eb62cc49c08b5e862b57e46ae875b170a1d6c65396ab1a690b9ea9a83110dfa329c3b0875b0e4a0b9c2fc8315122e2444a6392810f821bac609861513b90c5665395f905ce0c4437e875b0e4a3574b0a8d772d5618446c68d812646181ca63892485cf329c3b095f906221d6c39d8729062a0ea4a1082e70dba17acab6860d0c1627746808c12862b1d6c1888729196e57e46538315067e601c609873b0ec21e2c2ca96c70dfa1c9434d81f70b1a04f4a1082e71aba245ca0385eb0dba1d84646833b2ada183469f43158622329c3ad8c25058e32341ef83e5237648fc306860b073e0c54ae98c1322fe3df46808257183532deafc875b120a1f6c6ae8c2505cd32a6a4892d6987711a42f04c139b1a02ec6a94c098c1e163253dc37b27865a140f0936494f349f432492c694ef17bcbf192b48ac700e401e855086231d6c5af83110eb62f0c0fe95f9194e0c44376876118260ea49ac89230fb6357449288b10eb629dc36f966118721ca42b14a77994e304c1d48c09072657e418886ed0ec24d6449187db1aba2494458875b0e5229dc2f38c390ac7158c5e14a778dda1d84afc935912461f6c49393cd267a1d6c39d87270f521aec148828b01c2243453b8c3b270a377a53bc2b700ea36f4354870f0e120b0437a8843183629dc53c8a7b1b4e4cacbe685110a2e053c9524ca799761d6c5e44c1399761d6c5e4831104fa30241c9966f041a32dcb1c960898131d6c5e18cbb062257e43ad873b0ec6304c6ce8ca71872179c2d08ca9276a54649be878b0dbe0cfc604839f2c5932a63ad9670994f32ec3ad8c131b3a32a418896712bf209f43ad87590e761ca4a9b85e3194e4a8495a8d81298b5214a6256398772549aa9bd23b26fa17bc36e8d7698271d6c6098cbb2b7d304e18882390ec632a4afc875b0e761ca41d9937b124a248c45888c50fb63574c6a85631872179c2d096010f160e1c19f953707be58e41678c12ace30ee46934ca999761d6cadf8ca918721684afc85e707520c443ad873b0ec21bb49ac951912461e2c3ed951d2cc25804aad86bb070e54dcb1c8c131b4e599637a9498ac7341b45ca5537867e1bb43b09359124e4cf4af481b52a6e0f9ab16cd7718120b3c4d383e71b0206d4af44ca9875232ecafc875b0e5258b46ce8b750ec24dec492892311621f6c6ae8ca91aed58b63ad80bb1ac232ec3ad95bf075257e43ad872926f6249449188b10fb635742b1c763170a5aaca108baf0bf2184429085990ac6107c5ca562b8c7a18ec0af80ed2e7932ee65d9615817658263ad8b5ea5af3ad418c4cbb8eb62dcc39296ea98d71bccb4843118eb60c4496b8cbb0eb631ac05d8c7d2a230f041c99510a5af4b5c188875b2c561c94380c7010f9d4b5e3ad83112a6a0f0cadf4ca9ad5650846c685f90c2214842cc8563083e360264bc5ef25690c46188875b192e) (ReplayFast.packedGroup 6 0x29bc1dd959d1c42249c4928dc1284623149a796af30d2117c9b286a3250e37241018c9098cf178c60ac13f002602ac61c85130402094446187610eb21cec394872725425aac2348c972726127c64583fd0f82249ca118f2730721bc4351962f1ad12a0e3ac813f0156004c61c88c314f60c0e120981d07260c0c16781bd04ee0274ab280be94f730545ff96ab2c1d230e09f80ab04021cec46186d70ec21a8c9de8927124a248ca1188c50fb629dec3494ee918704fc10086d7002602ac61c87610e76230cab685eb14ee2e1c5b096ab1c422ec253bca7b04fa080409f876111861f1449187db11d20e1c39d80ab0dae55b42f585e3002630e43328725150629dcb55934f2d5e117c36986cb250e1a6c586900b2d0929de3ac8a76950704fc3b087c5124a231445880ab04021cec3d086650e4a2a0a53dc8c3068a29ec5ba9535164929ee100813f0ec21f1439d80ab0dae55b449288c511620d140098c390f4219943928a7b1507154c290954f300e54ec5414abf8de25a2253dc5eb0eb229dcb558b272a6a60f253bc6f12d121c72461c0ab027e1d841a280131872080439488c3122e2494a7787c10bc61bac37683bb254229da461c0ab027e0d140098c390e4a29ec49187db1aba0ef44618abf07765aac5aa4abf87762a0e37894c716b529ee055813f0ec20d1439287c10dc61bac37688c3298e0eec53b95a11a4654d46334a779a3e54d463148c396ea54d41dd8c6c914310b426f43ed8de242e434c81f707d920ae39487252cfd0d161a2813f0ec208041da882b2ad623a2415c82b027d20fe2378eac905706dc63f4345827e1d641a286b1836e2d92232c46105950d161da813f0ec202ac39d82010dae55b42f18387002630e439483452db20c0c289864f10550d1609f876101561cec10086d72ada17ac2f1838d002630e43948b0d0a2632c2055c13f0156030e0db8b58815702ac06180131b0e11941c3834518060b3c181943d037a35f441e8c7701ae033481085ed8c9e5b62232c2010dae1cec2324479871a2db21a2c0ab068a2db2232d7c71a410d1609f80c304021d841c688e912224a04064c3b50f89030e3ac813f015636240db8d4e815702ac3ac813f0ec254d46529599124e4f341008d4f2c0e0e4c0098df701861bc406440c38eb254d46528c2904660804332813f0ec20ef436d92872b32249c9e68d4f2c0e4cf437687a10de2030c6e9908d2a5e36e415b84b081871d641c9872b0a121ac43088db90186499c23c8f8e81931d645568aa90e5253acc0e8a7714f502ae23280132a6a0e4c05582410192327c4e982cf2f9a09dc18196d903ce06ec28c97488193080409f8761015653ac1d487c512461f6c474981d02f20e4c2f180130e520324bc892a1068a1e9c5c74345836a0c0a064c25106c20ba423b85ed072221c446140ab962254d42f1813f0402004c3b086650e52032423492b5073a1bb43e08927279a2e844b6896f16b25f2c0558ba50de24f0a064c5e306c22c943b087a10dda08cc3e0892717422dfc95088ff171d004e0098345107e2284a9a80c9077a0e72064c5e9027e1d843e28927279a08041c995350bc60d843ad873b0e4e2c944b6896f16fe2d6493e97cb02f22e9437897d7261a0dc411880c9171d22861a28524907f004c1a284650a4b1d645d44465827e1d84100873b0dae55b41de83bb2a6a31921a2c013027e1d84100873b08ca0d1436b956d077a13eea9a839c868b0d1463f4465868a179c63f4345827e004c3b082010eb21cac39387252b3a249449188b1118a1f6c9f188d50d460d142f185e5179a2e2c703899513260e4c378927d271e4c340be824b085d0fb620d97a2868b04fc3b0959d124a231410093e30d46248c3ed88d50eb22f343928759027e1cec2d087610402567449288c512461f6c46a93e312521f7c31d863d2a6a03b445485630f160d1435686ab124e4cf4a1183bb225a0ba41f6839d29e2033437583bb2f462434147804f04665bba1f6c56307da1f9427d87fd08025a6c2a8852502510fb655f95a11505004e09f82010eb2004cace81b712461f6c1f688d516f10fb609f8013019706dc5b640c9ab3a24a440a8925118a0eec3b080cd121a1e9c0d986352a41004e09f82011142248c3ed8ca719765474474801316da34c43938b2b312a5f42009c8a112461f6c100813f197654746538925118a249c6ad80130d462e92009c13f040222844938925118a329c65d89230fb654744748d5b0d5a1b5ca11866516da0e347828239077a04fc3b0820105d21cec39286f126de1a640fb841b2142241cbd180cb01920b04421883f1046119400983ed2795356e10086d7284604fc3b0866505d21cec3c487872fbe19e40b185a704362db4782834b07da51fc42e4cbb994e1d646a74ca79142248c3ed820111aa31fe3ac8b64914304fc3b093bd0f821f1497686b50dc60ed409f8725186a348445089172cc130d63ac8d2a91432dd4a6392e2827f32ec10088a1186a1b5c3aa873b027e5f1c5b1413f9142181409f4c6f876a4caa61acd5b027e32ec10086d71142329cb308911250230d43aa8c7f0c0a4f64acb8c6e9a531814acb4c7f827e32ec10086d71142598448892810eaa34a463f4d5b986a1d545bb8cbb071a1bdc09f82010dae329cb308919111a508c2f383870eaa1c9c1638b1b2af2)))) (q (q (ReplayFast.packedGroup 6 0x1afc0618201062a1d642f58c128d7f04fc10080130d461afc5e7479d8eca529a35fc83b062a004c27585130a062eac10086d7002604fc61c83030bce598448d87df0b4b3d1c31d44bb8b3661fa245cd9101763562242c5ff29950c56009875917a90c2e2f584610402100423b86d7027e53bc5ee8919122e508c44688a92902122cc28848501d2080470e803b027e345c35686ab080211dc009875b0e761ca418a84bb24921e148f4830b241e096ca8c8b1e897718942ca86530aa245040ac92ca890b004c3ad872915460fcc20b841914ea1c94415978d1c2d0c56254924d15460fcc20c92590bbe022c2579471203d030e00982031b7604fc0618d7b017634e2101c7250df204fc1018315040636c437c84ba88bf41ac6d18daf078634c44ec8c8684072dfc10185ff0c06030c242813e8407080c09f820111aa245c37c8725298e04fc061845f29a9121624280bb1a66568469744859aea56846b9445f8c3a35d405d8d328407030c09f87591b7235e405d8d3681871d6406187250026373437c96b71b99030e00980c304061be40098203027e1c945bf85e7062b5a4461c4203b0da36ea061c013171a0f045bf813f04021c9442385f90df2584ca778917298e2e02009c13f0e52004c2fc80c30c0a30e4a10831508be080c1da83bb2a6a3472101c45f027e080c10086d7002617e439480c30c0a30e4a10873b090a169495085e326fa2e1a2d2c48508be04fc00985f90e52030c3028c39284218343058da511e636a2242c45f027e004c2fc87290186181461c94210c1a2df422f813f002617e439480c30c0a30e4a10860b2b422e0222fc13f0406080436b80c300261814306860b0ec21cec20085eb1aba246448b89112846223445488c52502345c70e94810d561ab401d845f0b4a1e749ac86bf09161214074941f130a56844b9479d827e030c00982010406357448c942329020c54306860b076a0eeca9a92e316e9169639d813f0ec2030c1018201080217ac6ae89171152231422f89192846387468b86ad0d562444940888d062a1b5c00986050c1a169435f9359076a54d45b545a58076122c24280e912ce507a22fc5a50f16056c2a843158406080436b80c3062a117c365879d080217ac6ae8919111a4da4242479d862a11bc09f80130bf21ca40618605187250843068b7c862b04fc10182010dae004c2fc87290186181461c94210c1a182c3b0873b0bb2178ca77891125020c543ce8c89190a5684647937d077631823cec13f0ec2080c10080130bf21ca42ec85e329de244494083151232508c061860d0c1652045948b2d2b422cca101c13f0186004c3028c390c1a1d641018b9b0a124e8a101c0130c1a1d645cd8203027e030c00986051872142494442038406004c09f860b0eb2363c0db8d56885f078496b4203802617e40618201186a100436c8729027e181461c860d0ec21d6c3ac872518861e741c995352592080c6f18f6515022a1464d86f11dd24b1c18a817d124a377c21798a9154659bc8f483cf1705310e3ac83bd077654d46384c35802617e4394813f0186181461c94210c1a182c3ac8dab1b8256846e488f3077634da3cec79d26f5304e23b8401182523ce00985f9027e080435187610e761ca439288f297bb166434ac4011aba52ec34a4aa98d46528253dd41d1ab929be94093808187004c30280c28863178ca7740c3827e030c00982010862351c64f93810c1618344938deb1ba24f34ad097cb1be910c609f8a6f0186004c3b082010e52182c3068431193a373c18a8a7b254110c6009860d171e04fc53782010dae030c00985f90ec21cec39492a1270610c42f194ef12224a0418a8c6519460eec9be4a6f8186004c2fc813f04021d645548aad1bee32946a781b7077236241c992c702fa182c3068df31ba634045378dde818754d40618b6c9507361c0db8d468187030c09f4a7b9246178ca3b48f391e64dec20d89250b122314a604a6f9bfe106c35188f291d70984073825c91871ab410d97de90771c9c39286f126de4c34149870a8f3b20eca4043458bca2e2a181c5a11871094e066900c84074e0c23795ea81571b6c972401391860d1418180132b3a30d2009c0ab04021d6446183450f3a35e420086d9027e004c61c82030f42199439d8725124e2494a1194812a3238746cf8c0d04a62f746c18d011b1d1e7609f8013015630e42f78a6e860704fc00980ab1872230c3ac83030f3a11dc5418a7a8f3b54d44618759166e02ac09f80131872230ca9a839306061e7410187610dda23ac3e0479d918604fc3b082010eb21e743e08927279a310c6488d372f963722621c13f0ec2230c3ac879d0f82249446289272846080c05587a104021994a4098c9197a310cc03823311fe3e5470a48eb924a04fc100875b0eb21cac39286f117ba62944758401249e532492648eb9b82568430797eb11d636aa541c13f002602ac5418c38982b16642908920950717bc60a4a6f91860d143ac813f002602ac61c876104021ca439292a12d56360c6c786eb25da16642908921124a2f746cf42038eb204fc00980ab1872230c1008203080211dc2f1875b16ca388438e860f29ce4d3a101c13f0156230c1a2801318721d641018d2b1af25aac7108d8e8407178c461813f002602ac61c8761040219943ac873b15061b6c6338d3714e2) (q (ReplayFast.packedGroup 6 0x496c25790208bab149c2ea4c4f8ef21722484c46f1211310e37a805700a2119c9d74c358dd650e260dc6f90ef61a8260cc6f5098a1c1a60bc45708ba137a33fc4570cfe15dc60ac02f0865304e1cb939e98131d8c7664bf180a6015c2c940158a4600525f0c731264d08063a9820097bb18b48994b83852a292a578c3b52b324a6499d47a7877a1e9a568c0572efd0f7699283dc95970ed461e4aa98bca314a542d3b72fde0a42540c2db1a6929ee0b495b094ef483482d854124290a3ea0185ae85130a3c36082888f1b1ba43c649d9871a08d41d987118dda1c4241ac835052125ce1d78fd68fbb07f411c87dc92cf0344a4b95389243061480249098dfe13a2482c467309d235e22a8436919f0f0c9f548c385b21d249b948ad8ed6182c3e447158e2a07ea449c1411fd51a463b7869090871da43e442e78a5a14bc173482b8ee2313a246c6650dae4dac4744487891a1ae4243471191ae1c4438a960a8e234d6438888d690470e34bdb478d875615540fe941305151d66009900b040a08a418d475585c6092c1c246bf814202f2355c0132cf51a6e85d818b1ff51a4637393508cf31da4b73456582725bf4aea45338de64e92242c6d72bc110c61d187ba885f0ed430687c8864f5e9c56897b103f50c56009804300820c7a173c4751831080e318922e84031dec37c94b90d3504fe9e28412802710bc18a80130e52080c3f6813f05ce30e410087590e761c941748327257a2e6a193c5ff064d080e09f82e7062a16641008203090a1a543488430890b080c09f82e7062a16643b2801304021d6439d8725257a1212218cda9086214cc61c44859bc636ac35196972901080e09f82e7062a16643b2801304021c9437c820318d630e42f28484885f080409f82e7062a166421782e90e76159461c8695064a004c39487ed04062e1a2b2c5fb064d10be299842e89df41642a2920a885f0c543aa85530b7e0c5409f82e70b32154c3ac842f22a258ec5b2442f895204fc17383150b32154c009872525e210bc066901b290a051cc4d43ff8dce2482193c5210eca16643cf86d711aa179c1ba8919122e246ca1188a9116223143ef83ff0ac632542b29293300e1ab4193962a88bf1994277431588be080418a82e7002604fc3928c6b0de630e446a85e7274217e45f843158eb204fc173831503b114967f890b30316449a22fd7ab002507660ec8d56885f0b9c009813f0eb21c949788c710176544464041d98176363a004c2190576210c41187e9001207621ffc3ff0d5619e2197c6f30e0d0b9e19782e7027e149435f86910a661e7c00982010eaa1c9c39286f325e234ec63293990c0608e437780cd0b7e3514217859b08be406ca76930c865f0b9c18a8d2085cf0c545b6873b0402004c29286910d7e04fc17385330dae1d541978c9304721bccbe99399070e0e342df8dcf182e166c0a082cf15950cbe1738b2b0eaa14cc00986910d7e04fc17386f3273216fc1978b9e8d7f14cc5d04691996e004a299d2a5002512fe9e288e8885f199436c889315710b9e1738012864b1d9420f86e715510c56a88801281871d949a440138026030c5d540ab8cca02aa185d7f30e1a362c25040c38616080418a842f04020c5436b84bf0616004c09f873b0186372c3b1843118720c944688903122229da218c7630bce2f82192c8cf027e004c25f80c31b961d8c10083150dae1e7c185873b0e5210c46e1986d29de246448b9423118a19e4a4687870b2a14cc415837508361a441928d3888634a4c48489051b5a1f6c21892a08b4b345ca11890b0b4217949f1871928c5093e0e4824e897f004c3ac8bd5027e22b41fe883b060630e410086bf0da60c2c009873b0dae1e342f3966112361f7c25f84eb0a061692456c30b027e080439d88ad18720c5436b95f72cc122b635f86d30d9a0c2c009813f04021d6439d85132d5617bc25188ad1c3612c4949826512163124a119838915b5aac1858013027e080439d8972897f127c25f84a084d344dc13483708d7f1afc39390010616004c09f82010eb21cec98686e30de21bdc4b38c390f1a38b44618cc08f1b0c0c61c86d72cc2179c48c8917284622a446297df27c61e340e98719067e22b42a549678616004c09f82010eb21cec39496ab284220ec2fc83fd12ce25ce36b86792846242c9498bb692cf37a47168c151c351afe3939001002604fc10087590e521afc6f4930d0dc61bc437b8e2d1982230c71196ab2842386c2fc8c149187004c3ac813f0ec60c2c10093e312164f34be58d708d7f1afc39d820106161b5c1c388e91232508c33c83fd1077144c3adc46918351afe10086d706161cec1c388e91232508c33c83ff2fbe00ec48d87df122e23143939001002604fc1748c390606179c9f1878d0ec61d9c461930d0de22bc46f286032c5512fe366809f017a5e92245c2652d1910be53d8d168617080409f86a300262f3c41d8967085e0c5435f80c30402004c09f830b17ba12fcad0848a897f361405d8d42885f0c5435f80c3085e1ca49c1801306162e72217c729062a1afc06185eb040210043ad872526de1b5c009813f0e7605f42179313072632a46ae8bdd122e22a446298a9097e16546048bb6885f1c9437886a10e4e4c741cc842f2e3920ee41d896780262eaa479c7070e12040c28e483b8eb61c9437886991546) (ReplayFast.packedGroup 6 0x195c3258e4b1c52164a034ce4901d21cb439980690b1e163430a8e231e4901a672480e701ba01ac6c2855109be01b421180691cf6193c32a8a05197a3a3a211cd850cde3a9472a8edb0c9e195469b8a051e5257cc2418dbe80db36141fe86cf094a195475740698c4a039c06e806b00d201b46c2866d0cde20847258e9d1d4234dc1f5855b1a66108c6df8e0f1102100445c85a8904336143278655140a32f479d44df8aa2392406e80e900d636141fe86c90d9e12847518e871e1e394478d855b1aca192478f84df1041359678d8d851e3a32f6241853d1b5d208606d819b28e23a622a8ce4901ba03a46c2866f0ce2351421d8e871ca23c6c79084d91e3e15640cd8e99197a39c42a08dec84231154b7241ff82da06fa0e1c16d2e8102f60b6864f037d01ae07280df00d65c3471780bd1c66070c0c18e34838757c40c78e44817b03940358e172e1a391c06f8e2f1a6e38e47148e3f0d16070c02885510179070e6c2866d0cde010c56b86771c6d02f6072806b1c2e037c717970d1c6a061c71d829b2f760624722406b9c2e03b406d8e271b9e02f4028809b1a6e3bcc765806b03863a6470d81871df9070e339866d2bc63ae44fd8e7104220944a4f406b81da389c3398e170cda578c75c8dcf1a6e3b2c0e18051007e026c9af8105017a01a403580db104220944008d651d0e07fc716832d1dfa0f3c7734d659de600fc6b28e7105f204a2716c06b01b60cd40ff4e2781be389c72f4e298996388a713ce2726321ccc36795f10bb1347e6c283fd1a3e1a2c6224e2781361b3c39997110bbd388e33786710555386e14d80d088430fac2104e1781d63b7a70ac0eb0371381eadc87d49c0b11049d44e01888a4ea2097c12f0ffa5d8a57ec0f515f937f63f293ff0fa937d66988de29be32e7c5d2841f171d37b639687271bda1e4c6f84d6580a635926f4c44d09f24fdc2d442bb8372211415d4de5809e110ca084de3809e01347644ddf9b263c4a6e8c15f1dd5373e07697229b9b3cc47498f1698033b146008ee29b972d6c0db8b6e9b8719b4339951303e1370623b84169b0b36ec6c28f0c9b771b243834db99e4212bc78b4dad969a36ae59d81b7167936a64ae898f036e25526d2ce6b129d368e6878aba9b431fd40584d9f82a23bba6cac44329f5364e794855b1d1d36461c687b08a9f14842a74be999ae33dc1c68be89b171b243e74a05940a362c2ab85591d09362e788855f1d1536260b395b09b0b1164b604d838c9636060808d7d82ea06fa6bdc0f9037d35e636787330bb135d639687331ae7014c02b858e9adf1174b8a4d6b893617da6b4c45d0b8d3596088935e9ab719b433797069ab3126cbcd4d57804e593a6a3c7270f6d32f60288cbc9a8b19bc33888d69a8703cc0df4d3b8b520c0c2d64d39aa265b5a69bc22705324aba69ac09701ce02c2691c257160d346e32585d895fb0a6ca4b4af38e6a1c9c64d831d2c0902f604d80bc90ff1b2410387088e331c64778887f15fa0ca43378673107a2bca600c3351d0121fe6548d2310fe33541c98d2d15fa34d41d88c7290ff34d46398ca9059e30041198d23070e0adc3378d6b0cda359438c872d0e4e39f4417887f1d76346a69ac2c71951346e3ca8d6e95fb32a457e8d1b1a471c9c3dc8d710cda1c6439a86731df20b3c1688c0103de0e3c18d8cd49a370f2c7834b0396063a7a57ec83d15f932f602086730ce2028c089803299470b6c624c23526e52bf657e8b3897f32d445ea838b16f50dbe5fc8da106de346a581d3171d352bf613e866f15fa07f45e74afd8cde19cc579c20d1da91c667a086c90e122bcc38c49bd8ee21ba41d597f08e3308bc57e817706be1cd466086d1079e0df415b87270f720cfc364866d0e0e0b3c169803508ba4f9c5738b03137a32f438c4af3845e330457e81770d921cd4336866f0e4e0d5cc57870705a611749f38af315cd2bf6339866d0d921c2416882cf03de1cd466086d1079e0df439387b90e0e1cb43c98ec31e822bf46518ef904b639246918c4906aa4aac64f4d339d423a6c3458eaa9a1f343c7a04d318cde19ccb5e4d2f97562f542f38bc09a4756fc7134d218ab65e1a68fcf090cee3ada68ecebd0a82399a68bce3d1c8615047184ca38cda19bc6518dfc9a1f3b543458f1886130c2496a4c9f9e823c3433b8ec2987f327c76d4a55963e2dec1c68bd4942b343cc77968a8e33285438c8a54802f005c9804afd8cda19bc57e8c3e9a0319b4339887699831b249f94c4997f2312468d4bf997f232f61c7838d19c132ee364870c996f5b2c73c4cb1844e4aba103c66f0ce60b44163820699531b243844ca78e5a1c9c3cb4c47873e0f9a160c21f01d60b02622ceb10cee3b1a57ecc470d463112579caf30d462bf2651ce010d463812624ce2903ae312217dc2d907160bea64fce690a823b5a64ecec31dbe095c7244c9b8cda19cc1358877845607ba38cc2d90e9a08d40eb8e7d28920bea2a8c1191d65148e17982f522e9101646288a90a96154438c8523080a1e2c43b83470fc9323e6478bbc992b1b343844c918c2e1f42647cc391bf1322e22e940d0b91322622e93ee990f4ef49b08dbc990b30e45de4c7fa2aa49ac31c926498ef1e442b64a8f98722a3a636c38f2c99319e31b863524c13196181878a98c3364c3d844b7a02a12dc9294c53a4ce))) (q (ReplayFast.packedGroup 6 0x291e3008c349263180437596e691e71994a0248f1833e065c84c48c99f9e066c7d148b9a1ce5724847456d81020104022808524e2628c2b685c4916b02040208045010a414c8f491fd0a8a15048fd91f90c8a172242cc41f268920865238405149d1ed636b86df135d1e6651d8a1106822bda354ca3d15622be405d8a528d4f1b7c62445a58cca4db44168e7c8a7310d42c9436985b21d3c2f586dd06d1108e200929086d30e2c9538368880b1d5c343424588a609121a4c44f057d0c3eaee8013061d0c966428ba086171ac45e841af864a2dc42118b7b0c0a0d245b7830b16d610145bc81af254510161858b6b0dea0c945b88013167a1cec20289230fb61692202c42316f610145bb87610f8a0eec5a9440586922dbc1858b6b08462dec1928b711c9a2dd4302879886930c945b883490b2e2db21b8cb6d11aa2dca1a4c42316f61dac1928b710bfa0c2c5b586f506922ddc3a887530f322de45b68b7316ea148446a88c9308d0d262118b7b0ed60c945b885fd0616004c59e895712b61cec1b88b75277a24944918929118a1f6c3ef87870f161a8c35486a706922dcc3ab8b7916da517c95d8f6f2ac50dc61928b710f060c2c5b586f50aa6101429c87b516f206bc5b685bf0f760e8c93583710bca2da229cc42316f61dac0098b3d0e7614e448b47b586162dac37a832516e2004c59e873b0b4b4a6ca2f8b0b16d20b3c4984405864a2dc42118b7b0ed617f4392875716f22db4a638917124a533cb30430b864a2dc42118b7b0c021cec39385a5080a2dd43da8b770ea21d4c5bc8b6d16e652d42f388d516d2246c23486f1308e1f7c36a92830c7613ac18547b58b4a0c945b8842316f618040098b3d0e761d8461a89250a73231429c878a880b0c945b8842316f618040098b3d12ae256c39d87690f322ddc61a8925124624a446287db0fbe1e2c3c383490d461a9c5b9875716f22db42f39563296a580431d80ed05e610123ccc42316f60c945b887510ea62de45b68b73277a1d7643388d48b4b0c945b8842316f6180437585a516ee1d443a98b7916da2dcc46a891125021f0435fc76d16a51696192830316d9108e1928b7100262cf439d872520d64e845a983a90bf20b5c30e8b6f0ee605042118b770ea21d4c5bc8b6d16e61e7c290923726e9108e0a0877305ae0d0419c8859116a57045b643258e4a0c946358b7a864b0c945bb872908462c2c167870f0e121694365864b2849108e1928b770846004c59e875116f22db43a98b7304a2075c1c783a70eba1afc387475d8a261694c1e864b0ca2486a35fc95d12b20b4416982c703ea299c592879b079e63f22d2c95d12b250a2211c32516ee25744ac87290e4a17e43058b6f0b661624aab84550a365b72192cb6d064a3d745b5432588462dcc3ab8b79064a2dbc3b0873b2d562da4c1e8551a8ba137e488928125d9108e1928b6f0f06004c33a875d035e2b4c21143258b32137c1928b7289bf137c0098b3d0e761ca43ab8b7928422da4c1e945d122e2314c03853986822d4a26fc60f16de38845a943258f06004c39d86750eba108c37a86f116d60c945ba44238e121d5c5b981af08622c2c36d8013167a075c3dd838716da1c9c15b86bf058e14e43da8b69046650bc70e41af835e1d445bb8b6d0be20c0c3ab8b7300261c9493786a316ea1bc49b7869906462a8c8c28677249106be2f8875116ee2db43ab8b730e761c945b885bf035e1a8c5ba95a10de24f942f988f2835f16942f98b6880db30ec2fb40699d2e1b3c399806d1b7601a432786550bb101a60348dbb08465e6c06d93010d9206ba211c06d01b635f42a88ee109be36ec03680690e5a1cd433686730e4e08446a2842301723ca47898d931042578c18d87991e6e36d445c9704904301b421184df01b61b4413987350e4e07fc18e8dc2884736ec2a884df00da01a413882111a8a1c9c39686cf2e2634e41e68797084515467708dbb1ad601a226fcdbb00da01a426f8ee10aa219546b5455180da36ec2a8864f1af1154606d8efe89bf36ec034979b0936351c0348dbb2f36126cba5806d09be0f6c05c8edd01c2396226fc0691b765e6c06d9301003e5d2c036803f0a1e23c472f80e11dbd108e2a88821188a300205ec4c91c4501a672480e700d2137c21182111a8a02f476c8e7f01ce3b6c2ad806b1d3a036c0ff80e71b0a0ff461f8b9e817b108c26f82111a8a01ac33780bd040e0f6c73d8ea51a663a842ad8bb0817b108c26f82111a8a01ac06d8207160602f439687270f3232f474f40bd840e1cb439387990422351405e96df0cda19bc6b18d671aaa347c6e64cbd8cde3a947558d330f0a359a05ecaf30e5a1c9c3cc82111a8a5b7c6aa80bd14092c0e1038b03197a3a5c1968ed4997b081c1e98c00988b36141fe866d065a3b247698c450ab61e1470842118e5a1ccc108858e917336143368d1d0a820c0c73b8e630cee3842410ceeb065a3b3a2a8cd850e4e1cb43cc866d0cde22e468e88212be6154479848b98e6a1c9c18f866d0cde35246a58cc91a3e3bb2410cd850a820c0c7318d548847108c72445518cee358226fc06901b635f4036c06b1d5d01a672480e701ba03a40358d8507fa1b3c337806900da108c32b8d450ca2192c73d8e4b1d3a3a847538ea91a6e157c2418d33094a36fa211c0e91e4901b6792872d0e66) (q (ReplayFast.packedGroup 6 0xe940208045209a1e642f3856c8f57268c4d989a9068222d23c6c6132b2501fe00c83a500fd169612a883d13da1a8cc1489de80ff1eac1d34019874a00d401f8043123e0e9441e80810032006c041807f141626cc57b838f040a0d7c51b8af915b2075c0a2944a80ff00fc021891f0102020c2d2835f13de26841d28a11010201fc041808518da020c41e801b040a020400c91db233a0cb40a290ba8b4b020c040878d06be00fc021891f0082011404285a50a6217143e189510682475482491d70a8225b23e1c3a513260e3c49e45a5810602041af85a5010602041af80850b92476c1a08a27060648623c6c03f0086247c12a89bb074a0954580838f010201fc0218083010a28f41af834122d6075c57c8ae6874b560c65e83a50102010c04182e90f1a1f0c3f1917705ea0d7c8ed47e38f1a0ba44db47c38f1a0ba41d280810082020c4d8905e8f1b0e94b5845a5934a169237cd1b31ee2096c8b443a587420e9229dca8f1599101611c878c874b0e1c1d183a50a761dd43a89589080a20f44a2897f1296256449e82d903ae2884969855512a10e961d183a5080a020402180850b9225fc4c5897912da252c49e85a103ae461234cc83d047208d44cf453b84aa26621d2c255185626621cdc6f30e11007600e80852d2a1be43bd94d50c2e10cc34c42ef8dea142430896ac84ab09544c982ef07361f8c12a8041007e560c1d2853b04ae3dd47a983970f86075c17a88211ee60ecc1e48f7c8f871f8c3768cc913e114ee1cd82ef074a560c3f182331296010c8bb8397080a1f8c376897f12b214ec1d982d90f8611ec3a8875f144114ee3f1895931ea262a1d2c03f008649fa177c2ef0a760e1c1d296b12b0626de0408083136326941af85a4934b010402182f105e640f22d2c041008645c417c90528a770bbc1c383a52d62560c20287e3073608cc3768a03141627e44f793810772249c99e93cd051a5f2c0668a07225a27dc3788aef13f90e9612a899285df095417783a515f22b7a23dc2d92c190e9612a82ef074a28443f1839b0086075c23d916907960ef48bf447b808645da177c3a5073602040208043008a0214202847b2d621ee477b917720be483c39d82ef03ae27e4200854113e648649ad85c885df1e845018ad9152a0bd417787610a8214ecafd447b8fc61bb41cd8233074a101412a839708f6280c41083b32d160b64435960d267a1d843b4828b15b230fc56b447b8f421f8c376839b04660e941cb803f0086011436d8ab1134a252c0eb85a51ed211ec8c049a58fc608cc37689f3147e39f41d987c310590e96ac187e3073608cc376825512c228ecb5a8a4e873700fc021839b123e24f21cdc255073626dc1d2803515ed0e9612a803f00860e94a298a4e874b1d841c387e304aa583416c839f14210e6e1d1839b070e1f8c37689a1072e26941d9823905b223d4b06886b0ec21da499e89b3288626c21cdc3870fc61bb41d2839b134a08e4b5a89a28e23100492446858ea24b0225ac38b091b0ecc38842fd8ed6273212ac2550dba0bf441e8045096a2f6c4e5848d284e27e455089d113520e3c3b086ed297e0ee4513448d85fa20f44e884b5127a2f6c17e848d13f24a6c4889281270228c2246c08100fe020c0428c6d04661bb412a87a1010201fc041808511d2123448c94230d0a11ec948964c8d0b23a4488928127022464418825504661b7413081d713dd12d61288685008a540425a4685807e010c3428387123d1a1617e89cb0fc61bb434282550dba52fc3b68a2693971d244fc47e3907a2512342c2fd0d09095617e87e317b629744d482550d0b20f401f804313a20ecca298a4284ab010c02282550dae1a1454a425593f200fc0218749190a272c49187db0f5207ec2f18387304a0952642c7a50ec23212699c6f1308d321601a8aa097b71f8c021804509ce12d641e896117b60e1c1cf8d390f6a267c25a871184721c425edc041007e010c48f831913460d5c69947e385fa2f6c009883d13a21a1c54a874512c21f8c5214bdb85fa2f6c41e89f925362444940938113a12f6e17e8a26939b17f43e042fd85fa25424e5c83d007e0114c50935913961bacc3989cc93833cac67544a78766564217ec83d0eda1e842538d4913c206dc4e3883d13c21d1c040803f008601140419453133e25841af89c125360e3c1a0891705fa54c24b0c0410086004c1c992be894f35244b0938112461f6c6ae89290fbe00fc02284a713e6282c234883b30e6128412a8c85060627dc27585e317b5129e6ae87470082010c0098d330dbe2044aad95ed2cc2178c1c38c85094e4afc51f4961a702248c94b83b90eda56444b08d498f4a00d24b0c9230fb64a6c01f804312c22934a2989b292c3248c3ed8d5d124a23143a3804506821e2c181883b12c134ce0098041007e010c69981b71a724afc48f89a49a730e7c1c989a49a6700fc02189b31a3f0e7c48f4d1d85ae23ca622c4010bd63112664cdd913dd32f6040807f01060214b264c6fa5a64a043028c6e9947004c98348118eda2042624c3af071a328a622d541283a4a4261fc1f722b930ee0258d9e98031ddc3c94b038e8a517a57cc043008a1a1217ec84b06820b5c82882fd0a823b92569c76d1b4d2ac62f9803f008a11a425248078096201a551ca4710ce547246fc8df255a30d253eca7d2521) (ReplayFast.packedGroup 6 0x27564ea8ac10ed2566252ec6750a26198c0de8a8b004a105441d42ff85ae0bfa4e7c35d06b6297428a866292671b5c62488d10bde4a044c189cf0a265aac54489330cb2184c47e8aae9267144c49985bd0b762be252bc983184a4bdc53986e50dae31244689281058e347c306943d14ad347e9738a1a9a0700ec01c838b320533f6acf8988999300ec01e874d0cf932f6b499290860322a4425982d0e420c02648d51d277e5492645c6092041322601b803d21213216167962703d21c3c48a8acd18db0d743cd4c49807600f43a2867c987f0bccb284c23a4a211fc7c14019803232225f0c01919152b4600c8ad097b70064bfd4b01803256f2340c0190d012be600c96e294f3006453c48958032225257bc0192bf92bbe00c93ce95d700649634ae780325f6a55ac0191569145600c851495bf00649b34ad980325f8a56bc0192fb92b5600c97d4959b0064a064ab180323c2a550c019201d2a5600c8ff4951f00649f64a8b80325b72541c0192da52a0600c96e094cf0064b624529803214a252ec019291d294e00c93c2949f006481342c980320b22526c01914cd245600c89149487006493d4a3f80324f7251ec01927cd28ee00c927c88db00642364a3780324d92519c01926bd28c600c92788067006401940938032024a515c013079a0f44b7f8a278d264ac2510c1fd142128767ba825722ed240e61189511205284634893611b8d282e2d98658940f19943a682d711ed280e399872f0e525afa4fed70f0f7127e600c845d27a527dea0c81a30322426a4f9c1570ab612bc6f449f1875a2a024f7c5ff1aa504ce0898132928b013c4a249ed876e55c24f3c83d2015010e072804293c31b7c624408585b202124efc04f1b29230e1c588c293b71cdc5f049d18db261424cccc3915050dd63a283748d331bd44cc40a981521a6217dc74905f5273636f8d909397059c0df49c782ce5d02217c6eb085d270e3a0954c868b179c1a2482b875620aa424c3891091252e2fe894a8037054400d49bb82123efa1d2c0f70749108621f8420936f03d470d49b38efa3242484c61f121126c60099508935f004ca7a431b80260c6a190c01306410c76009831c9353012c87049a5859e0e54be649a38e9648a24d0d0c926290dd63cf8374933f1daca59499988ce61824c9c0132fcd262e37a8e8c92ff154cb1d4829ad8220a24bcc521263d25b63cf8cfc91ff1e8447f4961877a340a424c74d109125663a497b492a31d0cb47494b8bce537a00dc1070251002e23f800b0fe602cc0028011003504ce0b681332a6a06024a2c0ed1c0924f649e913d22ae06a47e8493d927a48fc0c89020927b06540c99008923f0e3c5a849138fb64a5c16c966d0d760d9a45ac01931164ee2432d0df203e062c8aa484d830a3eba350c77f0d41208603c8077037d1fb60c881a321251f8e10982bc8b1f1c94394858e8f9f050420f90d08f8705840af878a8f6b0ed4c5e47998c664522354d68d11f51a6600c824b1fdd1a1e08c96cd292d169626e84d70da90c7e009831e8b4715d4a8b456d82d205140a585852cb50fde97984dd11dd0076699915d0cde4f1cb4f801d05260fdc1fc453b84b234d2273c01925d1132e7ea80d701a6029437b86d4897f00dc6fe440787d610fc20343a58996034a18ac4c307f10c3e07280ed1f11095602785a30b2e2192041c73d0e92244a040c171061d0116161957d03564cdc9844043a65e5c62020c27b04ee07240f8403f80324f5201ac01900a6506a00ec6f10a221c1a00dc03d08fe111ca54401984aa0e9400e80190ada294a00cc019003a0b5418a8013315e0f541e48083107a006c1028035008a0e9401f804327b6254416d89c7149a34e45ba86a303fa3ce48b18257231d007604080450e8a1b5c41e84e7003a14ec4e1823900820ec49b9404184aa14ec51e84e7008202041c3838d097e268a29dc2551332139c040853b071a169229dc5a500820e1c49e84bf8032004cc578731007e010c8ca83cf0f9e1b3413c401d89ce006401a83a50102004c12a801d070e62bc39b86a912da17ac2f38799143a1fb4515401d89ce010419f80450102095447489171222231496984bf0a76523434385a5003a28f22d2c4e7008a0204474891125a614ec48b88c500820cfc041883d003608143a285550ece16943c44687907a277c2aa8a328a7700d441e89e10aaa28da25fc035010220f429d85e7144e15544e84041874a256400c804300820c641cf83870102011434c8687097d1e6601a80bb13151a1e00c83150e6220f412a83a9076241ac4f644bf897e0d9a273c3a512b101161d28959003200fc0218d1f0f32020400c8043008a1a1c27389af071a28c42aa93d1123a1ed401a8ad88f6b5d1c04047ab8aaa4f149424799803220f402289db2a02267c34c8081071a20f44e1884d010220f4c6a89d08d0f020400c8043008a139c3da456d85b628f21d2c961003102163a4838b15a902061d2899280ff0eacbe14019803200d61d28034803309544cc8019070e32f403f8395010602041af883d003608141d286f32b260f04b758f9927b617e439287310e5a1e3429d87ab010a15b42f185f7261a1a1c1188709056e1f0c4f38a3b0f322b7c57581fd22b51f0eaa08919106239f44bf4085810a02042e28aa1144e5b54545456d810a02042e2808306be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x516c4da92b913aa273c4c88a0f14360f2450881d717f607f45ec4a1bad620e5c2a78b750ea220f44b889b5257227544e78a0f2b062644a2d92770be225ac9fd879b0ef2577496e89e507962804508d17908022da2500ca010cee4b82507cd2703fa31f2500d06705ea47824f5c677089657ba4f2c70f0e121bd439f49d58ea226d495c92770be2560c3428a1303ea0244044808d06b62a2c2e0877927f5273e3a88971136a4ae4a2d883d12d61e0cb58854f24ee178c03083970d0a26e4c0a83d507b20f2c97c919322be444c8d28f6b233e088c072815f0cee112c52495ee937326d43a8945b24ee17c441e896b0f065ac42a785e300c2560c38787090dea26e428e8089010e036c07b8101041604ec4e283c927f65df43cd49c5a2be444c8d2919f20823f8c10e86770896056402495ee9373023c048845d0276082c3cd83c92342467c2a09040936b1d44a2d92770be2560cb588685136a4d5cc3d84190f3611641ea870e936b26d41ea979f0f3600c482749b58e1e1c2422c86f508221474018808903d9265eb58839b079651424c8cc4d03fa330a4c1c2a31faa1b524b8d6b1072e2db24b5c96b076a5ac41cb8b53077625ae1d494512d620e5c5bd83a928a225961d68b6692bf1d241c589dc928745cc8e982f520a924ee1da928a92730b7c0f74937837624dc2dd865715f124de0de8a8b0a32534a489c51b0a322a2a1b4c17906d123f6ae890c690b7216c4f648df81b2035c01480890409234e0f783532b5d21463a08c6487eb0d043b3878a848b0e5c3dd9589048a2eaa129d353040909161229589072e4bac5e442458be6237cac48397171a1004b5d87250e561d44a438bd3073a0914aec838306fe2c7c3668b6707524a4416b83410ece234c4688bcf10a23822122c3972d761caca43839d2b121d4439285f3171a100436c85f1178219d446f82e90b9a5bf41fa824511fa2e74bf5860304a50fd65e9830317821d3c5db85bf0bfe14843b28f2f242e0fd483948fd872e5aec3959487073a56243a88bd30be62e34ad08bcf11a62d9a46fd5832b122d4246dc3972f5123661d58084917f0c6c16f82049157041c7df489f89321042447c0a12c6d21e60798878909f03a43ea48438c02237a417c38b12251e1e076878b0f0e1f0c9fa482d8cda1d4c39c434984420d223f7c1712ecd1ebe1d995ca8d830f7c35ac22b06351a36a0b89228cfb1ddc2e1c7530f2915a67bc825b22f5153e2a796b08ac72c6c5a6968b16ed153e3bb93c707aa4fea287c6e510850fd633282f905da605c33e4245848a0fd4c3d85888913049419f831c890f1684c324225844a60fa1d0c6f10da90bfe05080c080cb0f04a284061930601841d08387007600e403283950726121c5678a0f136a0bfc51c82d709122b74664874d286912264da8937006e00ec5808aff107a28e44f2823304c229bc41642ff926e0e1c35a86db0dc22b745368b0120da20f457f940b14722a9c53f89e50e9e0bfc30083b90fdd121e49d89492a821d2448b82ff12d501964ab8983074201941cf8991070e25243a49863090d01961d08387132224ec01e8d8500ca08c43608235046629144e292f714a21da42e1860122162902032c6df006e00ec03287ae890f1d2468143a1870e0e841cb96d112d6255c3428037007625243a782ff105e257c49d86e1046a0982238cf5b1f16156c7c24301813a060217fc03b00720c02032c83304c1018e305814108e2236a030ccfd1322262403080631306199c499879f006e00ec01e8ae3127232147ae883d00ca26e454389eb14e61b7c119846131ce20b4445825f2fc21222031c0631eba2592032c7532aca103c51e85bd18d9018e4c480611306018c3068487145e55544928a930ed21d1c032803b0072212c3cd833f06ae0bfc50044878836107c55980678b66158a032c03d007216542d98ab30a424d14ab0854c80c7260c4c48487083e181c9918063144a1d4c3b4892f12461f6c49288b111521d1c290982d268a3574a3685e30b2a286c20789ce80c7260c4c48487083e1b943b49323124e4f3434689251162181c030862500ce0194359889f117e050403180670ad615a429085ae89870ee4510448792e216cc3bc8f4880c333f428786d909862bd43a28c4911b222ac030854f153d018636c8cfd15ea312446c88ab111e1d143128037007a2a7c2f58487191201822b1c7793065130e287884f11fa1b6462488d9111e22ac3a28625006e00f42618487191225ac030c06100c6019c2b185ad117e221427e44c38bc617ac54485b30ef24d3c30796c90986196247ec7450db2312446c88ab0a9e28944c189330e8a1b6462488d91156153c4689281155e1b9446dc60b25cd153e01e80390bd6153a427ccfd1472213c3a58aa6909f1b6401d803d0cfa2364455884f11fa2a9a427c6d9007a00ec33e88db109e1e6c01d8039067e0d5c17f8a0e91fb00f401c85950b6615342908abc8a1f260c67e89890a1e29b461289e512662bfcb558abd11fa0ef44a1861114fe28440fe8a3892872494454803d0072508455387290a3e1cbc3a595a50a9924ce30997b28a1f260c01e80390dae1d1462488d111b24a044558a5712be24cc28785950b66153428f85212842184c2fc89d48a1f1b5c62485ef11a24a044c18a5d0a1e19642fc96ab0c2627544a188fd132d) (q (ReplayFast.packedGroup 6 0x3d6252bc15d02a24252528c15302c240a2524c04f1c012916152900a94831144b8d4a398b060532360c3530d8128868cc8213236128760e3933090e70bcc17c916c880f21cc203457d8afa280a185c30b16f1256e1138204901b20341a549578ed6018a478c2e513b5232684190e703163eda3ebc7d7033a061c0cc8fa28faf22e40c281831f511be636288f1030606247d846c58d8a23c446446c59f6a41f40d290ea888b13ac2228c2324851116240847d1efd0fbea7e80b086e33e2c23f9248866f3fb425791c08573314c25984ad2025002e223800a85171be4129d27f1439071605d8b8e81330b7404c958316f1026616e809916e22d4c3628b7b0eda257451281c512224a04466935926f617e43758b7516d62ac428494e10c162dba0e2c2dd01322dc45a986c516f61db43cf8a2505c21cdc16a81c516da1d1ca1096ab029a17e45b787c5028214844928e9511f1071616e8b6905ba043e6ae8b6c8133026416e8b530d8a2decbde89230fb60dc46868b0b0dbe59845b6409985ba28845b9872b05be1b145bd8a2516a65ef44938b2504a61bb44929407279a4cf43b6879f12ae256c39882d526de55143418b751616074c33381fd00ea36f436f8233038a4a1c19e833705160a4422283ef28f6055415c80992bde1f643eb873d021d288616e8b530d8a2decbde89230fb62884a7746c585ba29045b58a3916e22d4c16f86c516de2914a6a946916ea083459281fd0c0646ba522c2dd0d8a18745b746c585ba29045b58a3916e217ec5a98a250e620b549788b2509822dd4baa841b0d89290639892bc94731cc463544c183fa182420f84c0945f179c5ac4a25944a28bc1da8964945f28941d883a90e621c021d8c3b1075a2c8a512c2dd0e622d4c1db83bb164a4bc45bd4a218bce2db230cc6192ebd1c561c682350dbe1c541b346818ea61a0250dca071245245648985190a36245427382d107c9285611e866d0da9284600998b893b31b7c4ec48578da61b343098c268d8b13040fb98288983033437793b7150a215c36284c08033014400c412d82aa041c179812c800311f422380e909f2227444d887527fe0004bae4a098d9e1b242714a0180725c22243c741090d23c60c288f093ff148469f49f58be247924f2c5210ee6551a0e7c1cf0411273e09e89ab0306062c7dc49c5a24e47e431c91f29373483caba9212936b07d41ad879a92d72aa42008cbc8ad34194902917b0ad225aa47fc38911fd2646b2292668cf71d2c33d497186ae539418c80812a911d461da875092d70be4583467784b619dc58b486d87722c923a8cd5f075a3662352c6310c5e49821d5c6a51b32357c1d58cb48d4b1a9463d83b91a491a961d983af18d11a161db83b1077a34b22a7cc830776317a055c76d066d01862a780612da21a14b58838712d625c44c886a50ea2560cacf80ab11fe2c32055c86d070e2f9c6768cc519d233c4bdb9299015521b63ba945107921e5a055c9f50a1e18042fe8ce319ce21b496640618d4a5ac44da86a50f3651444dc806113221b64acf866512e225acb5883872b06153c19f83d50156271441e87090dea273c66a882b18b9273e11a89cf198e180461e49cf846a1e8c41597b718a261d443549c5870e333468989ff2f6e1b94436886b322e33ca055c2350f460e1c5048ccf1a3221b4bdb8cf5015621aa4dcc06112e25ac41c395830a9e1a145f98be313720cfc415883d17ad26e6352879a80c31a94b588061136b0f243cd40618d4a1e6c4c889c508025ac41c3896b12e21a9447f89910cea560c342835b03ea5ac41ea83d724ee1a944b587830a9e178c03089b9136a01349139131244646d48bc821d08a20584b7749c5ad620e1c4b5897113221a9447f8a1a90db21b41ea88e309cd23fe16c8a152d1621ac434879b2846212c19f8a7c81571b6c332846111fe60d40558d1925ee31624cbc60515551a9693b85f124ee5b4450889c5132219d4ac1868505a207d42a796b1079625ac35293fb0ef2265cc3d95dd22fe279431189ce93cb28045a0860d16a12716342854f2d62560c93b896b13225b4435293fb0ef21c3c32892dd13c91a9633a987b2bba1e0c2f1806106b60f5c1e483d503ea20f438795152f3619444f280db01ee27145108a2f14721a945128677236a348c7bb4a259ef646e412b8a24947344ec33b9130945f419c33b90608d4b075c0ea804d02b2289433b91b52dde1a9458c4a25a37242bc8034a21809a45f4886903b22ce45e47ec844b0442056414182be94235ac437a93f32d625b4434286f5318649dc4c8867530f6560caee896b0f06153c2f18061107a1c249fd92f905a20f641e5877903ea28445108a0122fa457c8b691791ece112c111804d01ca4aa419695172145288688f910d05ea40ca508c6f50e120b449c5850d10da28449fd87792d621bd438483cb0a9e20f497c8f5d2da221b4ac1899112d62884ac18b42944319d4200987b0b8247748cf816b217a0cb459d4a1b8d0a2c42508d6d1132219944b896b1070e560c3428be713ea08d404985b919ca339c4cb874b0a4233c45698cc493ab024404685c0939f489491e867722f526464c889d52c4d26464c88997179126463428b1712e225ac93b95830a9e2f0c5a4968b27a224ac28785f10c0a2ee24b8c83d0ea225c4b5883970a9e2dd44b595830d0a) (ReplayFast.packedGroup 6 0x56415e47dd8e121bd4371972b278e17dc3ee8d1519de2efa124c753284e535c124904e99df2de46778b9a9a2b20f459b4cef84720ecc3d08d410a1e248c94b88f519de117c68a4d419b92117c71247dd8bf24d0a209c3050ef2104c65187dc90ab2db459589d916211f769e383870f5f20f45a18b6d174a215459544a7a5321eba209c7791946104c9e389a7060a0e1c387883d0a2e129a321d6011222246c94087df0c8618ec0da860107ca0ea49bd93590eda3502253c5b90b6e129c19f835b09ce58944aa895d1056261a253c7790f2a1d4c0d787a1094e2ee45ae8bbb17262cbc1d586d70eda1f742aa44a78e8e58044ee891116762c8c96984a68cf325a44c0898712fa1bac30086d70cf1104e9e389a7060a1de403085b7070e385c1cf89950e1e20f428b84e70f2a2e6c0d78bbf169e2f3459b860105b21da41d987af2532104a70bc77900c2328c1d343058ef201842db8e1707260e545ea8e1b060a2eac2e1cb1f16a22e346228bc8860b1d4c182972d0b85386e5d5838700c2385c1ca8bd51a5e16e42db93c7134e267458f8bcf173a51f43738919267a11a49c98b390466033438785172862139c1f283a927562d9a70bc7791946385c1c38e1a9aff00a46bf4e1b80c234bc2db8bab16f62d447138e1b1719389e9e38bcf0cce1d1c3cf86dd0f622444384883d0dea2ce4c8f8b9c9c3726743bc870f107a145c59c84e70b862f2436b88d916cd385e0308bd4987b244494097bc8e2f1bac37082352d1630f49e8871727110c16b138753284e0c14a6c4e1187660212482c467052a2412707cfa505290a7e14f92f29c130cac8294e07830e48fa6c8c6290c6e455a54dcff91b2243740c5901c850b067c7e3428195360a041428fe89c0b38147038199033a3eca703cfbd03464222702d009218e065c87e4db1977a30e46d84e01973a2e645b581b716ad37f621a93409bdb173425b4d1f834a3fb225bc4b71a3d373e5ce8605172512de25b94f29b87149c95a4dbfa476437c0d1901e9b7b43fc0c39230801703a40054db79f4e3f1216fd51505bd36d60a896549a5b03e46964a7382a229ca6d7c16d1af529460ac8a50913f116444f43a18cde0e826d4c72f01011c8e29f8722956b00b455a47e3809a1f8a01fc45d007d2a161db8a84801300ec00443ed8efe0fb225fc0e5097d0d26077834898c31d246304da7a37643cc0d091ce9b3f407c8aa8185220d33b61b983e498ef4454855818b1fd10dde1bb837318ee33b26cacb6d16e2179c5bc4d93877a0ed42a74d91831e064c7d74d8396362c2c0db8b089af32ef44cc8c8e9acf03a47034d639ac6498c7c6847f249535966d4899c9ac7358c7c0847d1f0d358e240848324890b7e805820d05be0c6a6b0c22b1aa5357e050930083d307a4b134d53927207d26a4c029039a4c0a69fd2c529d20e0265acd3f196a06240c790849a7f43a484b819b22a534e667990ed2136066c8ab4d3581ee525a679ccf3030606248704d2dade6593a629c35707cd12de0c9818f1f650ae615c84b718a5349e07180ef1fd9348e32981be9a3f426c8ab81a51fa121f63e887d30e5e21f2689cccd28ca4bca681c983149533f607380e9238d33d63e887d30e6256a2549c21b042a459253eca7d15251be60ac815f20a51b1636286f919e742240c791088d371a6c8974a6f94de4562678c0df01ca3d3a676cd8307c9339e67383e099d30b8c0194ce7a5b60f92260c3b709812a9e553914a98d334f40668c6899cb449c84d832d2229338e0a8815b2165293e39387350e66293a53ec0eb14f9048e02896590136048a66ac15302be42ca667c335065a478a194d0c721560ca48594ccd85364bca664ccc921da426c0cc913c9993332487e818d211133260c394ae998b31641f24b8389ae2e0a65ec18520112b068e690470a8a46f2557c26f3029273e55789cf1581317603085f695833ef40c59088939f06140c18fb293572b04879484d98ba273c42689aa996b44140c190dc860b0c14a5e4c89a12e068c7e640c1813a0302235c46b0945073e97e81cf063d320e367849e98fb1b3c2524939863a24e418c475b88b61d6a091c7350e66048a639c6ff182e232262fc09118bd31b603e80790b89319604580870b89317e04685c498bb273c8424c5982ee0d7a616c091185931465a38bbf07162dc2624cbd116ee0e2c5a642798da209e2613c2650da9308e11a8db697e700a40528f1497cf013c02680491fc92bfe01c803d006e3d4256ed76f2c522b72519c18d03163ffa464c4372aa122e623384e28faf23243eb4123824628ca124c67104911fb67d687ed217d1f5e45c87d71f6a068c83e4af5830606340c790fa95c742c40c49080857703ac15d4add8ce61ce2569cfed21e6065c8564acfa23a3fb40c590ac958344740c190ac93ef18c431c91c8932327dc804913d0316431a352c6a5132129061118a40953f03b454f4abd832e3e4a464c7d7119206440c68fa095670eb4639434d865a0d32558c22b045e0c62549ca931f8603747af4aab95563f2a557d0ed1fa2065c84d4aab8fda44ca553d0150316435254fc0df202904be0ac812e9527039406f8f4a951318dc8e34a878336473a52bc15914ad114e02b8453012529fe1b0839094fb03840738f4494e7041c0a14a6fa1c6062c8114a6d8326062c8154a5d8316))) (q (ReplayFast.packedGroup 6 0x1c9c3de8c7d13f6134c62884ef1275119e6ff806283c31b4436494ff059e2904385406388f2174c23c88b90f6a28ec23392710f6a119c23c8a5d00c605fc0be97d908d200cc35581e103ca1334b11808f010e105498084a4899b0b7461b406394ba1ed4233847908d21764b7e89971a5e133428f8a03263a1b8c5d68b5d17421dac0a080630a7e40aa52ec4793165213612094fe902f3d8452e8f4c8f6b119c23c884d102e614c3da4817909a119c23c8a77102e486a53bc479109a119c6288817196a5ae4b678adf0639205e40b85dc89df13bc53b48b99782182c5d642bb843e0aea426c17908f232bc42688b9147f0d5c9e48c52917322e45de8c8f187237dc6c38d771841213623c8467195e2fbc42687b5132f486c90b96fd20ba14fc5d0484d88f2119c657846f0bb21ca4397884d0f2622e65de8c8f1872182c6f5484d97de486c9d998b28f6b265c70686091bb9119e23c84670ba70184192446788f2119c3da85d314761d445b88bad17822efc5d0897316b9174e3da884d18fe188c2e984dd147d21363da846718fe14bc0a6884c8f6b4cfc23c88b908ce1ed45e08bad16ba0eec0a090c302fa37223dac179177e2f045b88b150f6a2e8245cc4671172188c99f8479270a028c0c0811f02262eb45ae8cef02822ef485b92b118a122e699f846710c9203e45c8c89101d119e2338a3b08f262cc6bc92b5121f1cbc394879288cf119c3118479226e62ca3a8cbbf121e2c52271c7511b320eec692446788f2119c271979509a60b74bdc8c37a5620c92271c4e30482301e9bf862289c7119c23c84d38602047c08992b11af1119e23397f52946134c31144cd977e2d1c1c78b1488cf17e423c84670482188c69798b326362efc5d68ba1168e2eec5ae87470a420b5caac446788f262ccb2c862308ce188c2eb8a41099a595c61395de88cf119c37a8ffd09c65a7c9684bef97de30dc1c78c0697df344466e838d17dd30de61b83891b2d13be277853d0a7e415a49dcdf71b0e24ec6fc44178832105c048973a9c6f151483a4e338b2e2eca716ce2d174d309e0818c269c5f1684716c59b173d357e07e8d5e9c53289418e4e27836e2c8a613cc271abd3896875819921310bfe16782fe9c432de45a78389163930461dd83b516a515f61d8857c9567372c5d9457d964a0ef42be4a8b8ed61db45ad491f97aa247c58f44cd899a188a520c0fd2c35153e559854e8d33058c52040c181fa03022bec3b716cd11e63cc857d0c5211e451d95f10c462a2c3dd869918ce30441f08a7b10c9304637a8ad68d332f445d485a10d311aa612383bf25dd1a665da933f18222d9223cc4790f31134e37a869901421aa42694d41876a0ef4592447988f215f62818e2088f318a4311847908de614c2ef84cf0f7635042be884c9c43188c31444798c5211e431145f58ec21684ab743fb88b211541fd44798a1a586c54585f52afe18a43dd95f1267e1ac46148c671b063fdc23c838d16a62ddc7108b6e98cf0d1463345f58dea11bc70d85f4951714342838a8a9c370b3caef4e17871a360a708c38d071e2cf22fad0c90daa17d4c7946b196f21ac45e847898e7a568a38dc7610e361e226ffcf3b1e6a18d4757462b8cca1e8c16c98172521189e313862a9b93188c37a89a09a9717942d0884298ff177c2ed846f0c451e663cc8c7e8c5318a46a54715a52e1f6c38a462b8c563724317863124b918ae8a691530c5a451a313c6270c55144628b8511012537f60e4822b2e5127ae10e89ea9b93498c31c92689a974554935862f24e135061a28ba918cf17a45bf479998ce4544319914a8c5737243cc914e8c5335046a546278c4e18ac31491449b9318d431b925e85ff03f417f4d4f8e8a5b9a6a5d1570c6a49b26a0c6270c564542614cc2917a53456365870c8d631ac45ea4cef93322f02660cf9f05064112614cbab16f602ec5b34be79b0a120c23e8e40958f18141da968b253256d2265c0f709952a46379870c94c7434c871868b215522e645c818d0316400a45cd0c303223eba3eecfb3050642aa3d7c6f509d11e4622e870e8cf31d843a197bd0682569a321ca91158e1004531424984921c9c3bc8cc10f2910d6028805709c1104e92c966723590dde37a88b8849309242dc85b707b20f2c51e805300a22642182c3fd284d0af65d18b1103ae2d0a124c249057a01842fb98ce857b0924b7694450ef216dc30e934d29aa6084b208dfc8493018412482bd0bee1c3cb9585270bbe0ddc2ec42bd84921c3cb9584130e121b8c387883d060a09241ca82bd086a4f1c4d385b90ef2178c2939431289e0e1c321873b0f221eb41f2891107524a049bd93590eda352a321d573256e273a21ad3c7134e01846148dff1ba620f46528061324a353a15ec2490e1e5cac20987090dc61c3c28b84eb107a0af49e389a704920e5418285b7070e16542f18497284e1d1c33c839d09ce190c58a8bbb172664945ae44139b860ddc2ea42bd84924f1c4d38395060a01842349393163a2f341ce8b9b324a2d92124c77919460c141c38249278e1eba124c4130b6e1de4124987b00c20e9c9e382510bee0c1404083870e1e325441e87090dea1cfc56297590112036c07b8275064607c457f8031086a2f9c3ee82bd2f2255ec5a38b2f1c222dc215ec345239a493483b9273203e45548d682210896) (q (ReplayFast.packedGroup 6 0x59400c8d85007a19bc03482111a8a081c0248a051d82384cc2595f2856736ec32886471eba0acc71186a79b0a0ff43378cb71be23c6218fc31f074d19c6b80803e8c87333466444a58e6a0c8400c8e6b167a2d0c59d80bb16990ad604793e884eb0e34353401984ea006415a80212c9e1cd433684a52562284c6d244a5856a01e4010801907ae0d5cb7d894f026e327215acdbb00320ad4183c6571b010ad665380191b7604047e9845d09cd09e65468d8480331cb439387951fa6396400c403f84f219da00cc2750e4e3f4c6548d8507fa1cb436486cf0e6a19b433980190642578c15a84a5060e00fc38342b5995219b433982750e6a006419095e30cde5af43938fd3045e05dc6c283fd0e5a1b3c65d9569094200fc568866f1a1e261a00cc2751fa632a411781771b0a0ff43679605056a0064ab48c8308ba3274b2640199952581413a8019302a19da00cc2b51952581413a87271fa61ee411781770f063614396866d04f203ec5688df51b76117401f8019006a3abc03486d10c8622e433846d18c9612da15acca9045e3f4c0bb833f056e09d46c283fd0e5a1b2436786d10e6a19bc3938cbb2ad236ec22e8d31007e00641e7837d056a25744aa9625137a261a33bcd850cda3be47a08e490cee3b0a65dc2750e4e3f4c3dc8dbb0ca217da64ecef91cf20be4761427584ea1cb439393f093d72f9c5bf46719b0a00f475f8e7513d63cda183cd850cda393a13acfd31976117413a82490e5a1c9c692879484eb3f4c13a86cf0e66346c65d42498b66092213ac2750e5a1c9c3ca42758ce236ec1ea9319060e1b4413a8d8507fa19b464e46719a2e19bc3388fd3049254fc1838d8507fa19b46988d0f193e2f0a68bcfd30d9e1ccc32285e08093012469b8de297df0d5c5f743079b0a0ff439687330cda1c9c116830715b92ade79b86351e6102de0358d85007a0ff46fa8e190fca02dc3fe8d171c625d4c71a4a8d8a7a15147394a619b0a19b45308a8d08022ada727c98112de10044b14e199c3236126e8ce551ba23a92024c04f0092393a72fd7211cc939661ab95dc9ad735ac7708d589cab058c0b08e9e9ca3187c2194e4dadee2ef2725c0211c952aee3458aba8013095c0044c9d993e327458b426f84de3562725c0790269391e7be917f04ae46ea722d5d11c09135e26b86f5099e32843864e43a46618e491c4e4182aa057c84d4e3f805a04d271ec6cd147a1c1c22c92b89507009c0a64a2195062882269cff1050646620c8c4d30322061c7de4bfdaba60314c0a932507c92bbe816818b1f3d238ec70827b2a364d540f8480791c60342195c32b17fa201a121c029003e009c1218aee999f469c66790c69c770f4c7024633a43a486431992129c73023c048835e9c4b4acc3db4ac589362b1270cc43f08923c42706c2f50011381ebad8d7c839b073452b4e03805207b26fcc16906bd37de07f81fe9be703e477f4d8b8efa362cc604deb9cda09ec50a8a4a9bbb2854b5441c7838e08126e4cad10b19367610b8a4880834bac0204c418436088c8c54c0b807200f48374bfda3c60cd48cc4bdf99e229dc7b1432b82aa0caa146c6ed051910165fe8c0b17be10146204287850246ec8c882871fd9366666791a69b2f18b48e54a57a78e0832447c0fd111d2406293858b0b1a1dfc4804a5194a2295a49dc6cf12752fd639287290b190cae195880695b718b488c4a5794ae2b6c0ab902497d72f945f58bf501762f8a6c3c44d09f24fdc6bb4d798b7216dc0494d4980f601e41af487390e640ec178904a9a0f341c1c141c7838e35226bbc44d0b59355622487e381c21f8a692c1770b8134460eb86db04c121663b7885882735bf409c852f25690fd63a183f49a1328f41ef4cff8ea6103a677c76b19dd33ee3b98d1c87bb144c25142b18dfa0ac2166c2cd07b933be3b0876d1aa91bee45489c283b338640ec8df288531bec2149846996b4f7c9914691986a219cae145678ec26282199c521083e1dbc48c8917279a22c4c2c8691066651ac2b345578ab2155c8674caf8df644aa647c7310f2d3226b138a5f0f3531fe90c90bb0ab2487a628c77305b623e247ac6f7058a1c32253c3b3094e23d24f5c15913d5305e07d826d002d074612582e303a110d637a84350af6305c57c4a278026289a61bc06d0bb53086394872f0f2924ee36584693031133649d84cd22712b7e27790e7034e41f256dca5114ae40d2556c0392a0626ea541c215043e464253bccf101ba3f42538ca830bbd07ae0f585a11b3907ae0f58e0294bf08b40f64a5d94ba16842cb8d0894bb33ec2cd8cfe8d4b1a9452e4a15942a08f456d4841843e2102352c6a50a3d297635291508a77039c10f853a9483072443b49fb9c0e455a4cbcfd50e0a32823f8d14f030e48d229dc2590fe214ea49dc4cd1c4922e645c8aad117217945384921b1c21c2245cc5e70bd2297a3dec29b078d0e961d2802b2ef51ed680c818522011aae355818712411aae87d81911f75133626686aa8dc70b1c9fc46ab95ea421c0ca90828a3f455c316914a8253057409444ef8336068484744d3a1da3f440ce913c85ff1c1417f44cd830e060c8624479a47e063487044678dea0b1c169949715f507865368f9c80c7018c39387bd0d921b3c36893b9116a479c2fc846708f262cc0f087511de911e60bc8d8507fa) (ReplayFast.packedGroup 6 0x1d1c469836516b62dbc1dd955505b627844918f6d16260e1c48a43658dd61d1c3d0876b0a4215ac5a98b5f085e19944938925124625b447c87db06ca1eca2b5c5210ed655540a08925124622c43ed80490ad61ecc20d83871a6601a448ac8f51c35234e5c88b5716d625cc1c3838b147e2d02165cb5916da2e8c5c7876d075a0b6c217874508c209d449382cb162223d4595472d8f4207cc39688d3122a2e045aa8b7d170a2cfcaaa876b0a42286a48ac91512e225945d78b45188a2c4a4b8cb5f1676311458449658a421dac0a09555124a22c4024856b083634cc58c8bc3188a2d2a48acb951682311458748d396b22e3c5a18b112aaa219caa045c3976e19845c68bab0b9a170c5e9859922a2440c930818506e25d8480d45c38bc6509c5ea8bab0b8622e65bd8bd516ce0eb47eb8387147e2fe22e1cbab03e61cb42e148b5b24a0e72459c6df0dba2c3244ac2c70af921fe58d838f169921367088b0b07162c1a3e6cb6f07162d123a6c019135e5a7c3c04735a67e2642399c2d709811cb64d282cf072a090468383e683e70064c0e839312e2594c0f9472785ae61220f0c1e1206d1c66979801901ea383a065c0cb16b11b465bb83af16c51b3e3df8c112a6a15f2364c7bf1b25190e32189ce862713341898adf15ea420a355c60f0cc11a9e3a3873d174d19de3098660850b065456f41a9850a19dc0d0819503523ed233bc2850d5643ac0ce8fce850b19dc353828521cd1a9e0c481931f6d19de35591388ce718343058b908ce31d1c5a1466f92ca2dea336c72b191d06461d481908c57256c52b45938bfa50da277ca71272d12963a6862a869b24dc48a431fa75a264a0e6c29303990c4e0c484ee861302bc53b406b82aa01aa15dc5ff2a3d0ace1ca884c84f3098c520425588820952137cbf3291507ce46981f2842f1dbc459421181c627ca05bc15f057501ae10a834c809318244f2403f93322ef200cc03f00d6012400c8d4701710126024803f1b0a0ff42898c828093006436480490cae1c1a024c03f00d60064367873327721764b8999050c9e09e44f54019842201e403e80490032172405b4211807e36141fe82171906084422e804900325c5401f8d8507fa085c641821108ba012400c872d0e661cd433687272a5217240bb826f063a2b7445a84a484df085c01f8d8507fa31f436493b925b61c2210bc04900d60c2400c866d0cde393410b85e5056609ba184c06b0422012401f80190b7e5d6c75583091e424a8c39f43098032361423e86371b610ace336866f1bdd09be00c8ba6842f356c00c8b88842300fc02480190cde19b41088dff1c99084601f804900323aac55b83248093006439687330092084410b864b17e231b210bc05700a600fc6c2866d0e4e35d41378513042e29846e682b30bd610043db8ae08567008400f80190cda2b5455286a3153109be6ba805700aa014c01f866f1e6e3b447898ddf15750846024803f1b0a0ff4641806b042209bcb818be684df0064336866f14d629a43518a64842f015c02980191aea29846e680550cde29ac53482170b3257ca108c05100ae282401f8d8507fa320c7908e5b08fa36e452d4049807e351c10880490c961b3c399803f0bb10846024806b007e36141fe8c8300321b3c9dc934f18ca0844b0d8f4117ce356a10bc0190cda19bc6d940bd820e5cda035c03f1e75012601f806b009236141fe86c90e6a19cc9dc981f2c465bf4046831b112a5ca2035c03f0cba198c05e8e1900920c2475a96f127725bf4189806a842332345e84049807e197433180bd0d9e14249a786a6807f00fc03c804900ee348c1084049807e01e403e801900921724108c03f016f35d400c805700a619b43378975131e26044c386a31b99012601f805700aa014c39687330cde01245f880b70ca228146d140b7807e0124399872d17e201e403e80190b8a1982024c6471b7500fe654803f009237dc1088217007e02dc02480191b760c7c33896df05662ef210bc03f016e012400c872d0e6616fcb8a84571d6a164a01fc26f042e32a41ed8af307b200fa137c31f1b75085e02480b71952085c1088dbb0cee09bc579803e8cef006433b42119952012405b872d0d921f341e582c7042119de19282b39e7e3abc3178f34842f1b2410b8d590e0d085e1678ca884231c642be8f011e06181400c96f880d75b7c6e88d85007a0ff47578ef11e82327c0358c412bdd02de65482b32c0a012405b83db0422085c6fb8e6a856732a405b804907b6084439a8df70639085eb028d8507fa19b464f8b48816f32a46dd8019016e01246b78211042e0acc68080191ade0acc33686732bc6006433796df179655fc6588b351daa07f45b142179b7632a405b82112e020b3c6ac8676816f084439387b91b7632a41088735063e02dc18e8af31cda19da05bcca9042201246dd831f017a09bc72f85f70b9a11dc6988ed5007e34041288eaf016e085c7a0426f820609ba18fc0491ad508466548049003208441ea8dbb1ade326c159c0191b0a0ff433696df193e2f12108c5cd042109be22e8a8e842336ec05e8ca904de1cb41ea82d1058e21fc10889f902d65eec52742118032361433796df17962e9c73c85412be5081e1c2831e80d32dd458c838d179901263128dbb0caa19443238ca902060acc28c82cf135a28f46808dd12dbe)))) (q (q (ReplayFast.packedGroup 6 0x194432295170ece1c8c2a787bf27461b241e384cc8a9f1914328854f0cd23194a8b87b5185119a6614838718ca194432295170de64e84a6a87d30cd21cc4a9f884d05de035c362887fac7a0c741e78a908f6b1bcca6a87d32a7e0bbc06b8db707962a422a7d4671851133691f913d031e431a189c6c90d0a153a142c4cd050a0c4a3b3c0850b7a16ec3288af88e2f11b445080328d8f23d44c08fd526b91a361c487168c8f1d9c619450b814e1b52185c97116d102162f880848597199c37486c6810b019c042830b0c8e1424bd9853129aa519ca278505059610dc0e280cd191507165ab81c516d510de5958b2501762c8a185c30b010a191c21b80668a0b2ecc5ad8b9f01762dba165cb9917962d8c5bb82cb166910de1e08cf48617021432380670616519ca27853115190c2e042864700ce141428582a9a7625d7ca2294d528ce0f04a4b8723086e2422033c2a9010a191c2f185ef171614245cd846117aa2ea4275806717aa2f443b0860d06162d941dd8899018e033459b83bf1279019e230860d0dd62d94aaa8927124a223444b88b113a212e45e3841b00ce1a7c3468bb48f53525c25b4723b04221fa2a8c2cf188d0aa615480850a26142428c851b0c8e178c29389130e461ed43b0873d0aa222cc43f89010bc2104475a8fd5127652b43d4860d1c0122ce2f185130a12154448985190c8e4c6453287a93042104470084b70c1a28fa3d4c36105661aa4459857d164a62643d447b58e4602142898509122613ac5c48b990c1a11844b287b516c51c8e04282a91226149c32387230bc23f5461481a915d60f2cb954723810a14244898bd31756191c2f193190ba229946148513171a1b742848b9d08c21e7c1b082b30d5229ac5b3891f0cc22c7c5928b5112320334972834105ae318444687231ca529ae3558a768fe32ecc5c48ba7196a2e62154c0850c8e142453585130a32146c27585e314e221fc20882a919de19cc3f8873d1a72154451fceb529591fc63398cef17122e645b184610f6b0eec44c80cd107a2cd2154cbb717562e745e985990c1244048a787f10f6a513c1548a3e94e30214323850914e12a3e0139490951b4cfc25b4a7789ae0e4c3828a5307c129c699f8a65096d29ae489808494d334d425b4a6581ee51c2530c3cf07aa0df226bcced07cd006600c84d684870064121488f8032223a52dc019180d295e00c9882932f00644cb42ff80320bfa188c0190621293e00c8c26949700646af4a41803263ca482c019120928fe00c8d02943700645c14a1180325972504c0191421260e00c89828adb00642b643f780320fda18ac0190629281600c95b68b4b00642d249f380323cca4f8c0192bcd132e00c84ca93d700646d44081803202024f2c0193031273600c8ca093870064b3149af80324e4a4d6c0193129268600c8ab4933f0064864499980324c3a477c01911dd264e00c910a931700649864981803255e2483c019270922e600c909e916b006480048a78032262a3ebc019135d028600c80a0898f0064263429580320a52090c0190241136e00c84da87f300641fc474d8032596a39cc0192cb11cce00c8a4a8e5b00644d046d580321b5237dc0190e711aae1a98355159902162f780848d1b01245e646779756032e0658ba68cc32c7caa08b508ad7033411c89f0885f31d464c8c630176324a1b2c2132ddd07ce0fe8c76810b19dc35585e303e60d942b5842f07fa19842fc8611274635040428bb517a22ea45cd89c3114e371a042ccef010a1cf43c495b50aa21b7449286fb1701021667787a117122ddc5d98b99166a1b742308dc7047202140668927169a241c2329835002607dc5e28dd5179515ae1b286610b9a1844b6c93a30d1a0f1c1d383e307c24bccb6787d6885f5da42178bb700ce30a2217cbd517561d1c5c683fd085e1ccc5e9442f91722eaa1b2c6ab0e5a22d4330861106ca2ed45e88ba9173614842cc86eb085d0d9633086110b9617342f186610bf233bcb6c88b30e9a020c1b285510ad61ea21b2cb89174e0d945cc48b58e5a07cc1fe8bab171a22d43558bb6916b2f4c3a08bd50bc61ccec5d89c28e5b07ccbb485e300ce0bbc33085cd0e661cb45cd97691a662f34b6c93a3163a22d45b2472d8cc217e4b6c868d0e5a32243878755079e1e6a399cbb7173a5da46998bcf0d1a4e8c5a88b670e660e724b8cb55036e2e22436c3af10d925963b0876d16c52456366870691a705340a58027010e034a43fc02b006211cc51847b3828207f4854472188de600a346c3570f35170e1c989b083e719dc0f942178e42085a165c2db098107ce35586610b86178c2fc85cd0b9618441658b8b176a2e6c3758ba90a421dac0f98bd10b3210be4ab8b6483e71bac5d49427178e19943a581f316f252742178b4f124e28fcc8b839f163907ce5e3866517521e840f98b65169e1a34aaa42cb8f420b2c3b0873d0aa215ac6ae94ef2ab61ea45c08b7d170a2c3435b92ed0a421664a80892519d62cfa2b5c917122222c49408c35172214842cc9151133e440a2a8cb7f0aa22e3a165c2cb19de2e245d38b990e8e0d945bb842f12461f6c3d989cd070e245458d436596c62eccaaa8925124622c43ed80490f662f2c37897f30e9a21fa165d4270e5a1e841658b7f17022da45aa8b7d170a55543a3876b0a420b6ca4d42cb8596) (q (ReplayFast.packedGroup 6 0xf4c314868927621f4c25b4689a5e612da314c2a9080a01d41e583c307820f4c30e861f25e617e416789cf02f21a6c3d2838b071a18a45f4856b17d90aa637983c307a60f2c1e781f305524bcc419840500ea0ea49cc831f05b6080411c868911ce05e44e74689856e21ac434933d280e54bc5c889ed30522e5a154c6ff0c3e0aa2334d12f2fd243e499f869a8c530e2c1c68bd689d31d349a344058d125ecc34494d50cd207cc1e783cb07860f041e9840509d218a43be8c3116ba14e629383d3106e16c4b2087230a7118a697987a50c5220dc2a795170cbe146416793a1147a1cc40b8831d11ea36da314d2f31aa234f46348c8a880b1a240f983cf07960f4c20284e98dfe0aa69d8846f0fa61394274810308aa0aa2202c68907864bcc20297ab07a60f2c18f84b6880b0f0c97986890cd201d41e783cb07820f4c1d484050c5230c4b2084b68c5318942df4405a5e6535415b86290bc60b3cbd5876f05b21d241c58275319a10123b7ccd11996463462580cd198d1a261e183cb00ea19a430f92f3059e2c8c5848b57071a6212334c1cd16c9199e2848669107d01d61e08b5300ea1dd40f983cf05a60b44344866700261e52344ca4d0f35199e16781f300ea2c049fe83c107a60f0c1e583cf0d122dd497d82d105a6199c03a83cf0eea1e5c1e081ae8ccf01846bc95170cce313466e8cdb17ca33640fe86e904660aec3f0876e8ccf1ecc333838f1902366c6c781fd03ae050484e466785ae1dc43338bd9181a301460189ed0f3e1484a0b88528f67512c41c81d717b21ecc6024839941e36340a090a88d135ecc16882d30de644ac699879b2b02115c6bc80311ca101d61e783cb07820f4c03a8b750d1260a2347ceb5139d1a26a6a95810c3a00b4a6a814d0c3e35fc321407585a607cc1e183d300ea14c430987a92a2e20da03ac3c116ee5eac34492fb059e0f3c1e583c307820f4c42181fd0dd244548cc834110b608cc3b7883911c201d43c291ab2a2e31dc8558afd0d1d216e6028be502820c7c855484398f631e42ff859b0b7e0da241bc0850cb920ce11388be8d1f060c87841f387860f041e9805300a2015460d868f16ea27240f98a188d1f0f3c1e583c307a60ea4419895518360adc3478843106e278c05d89d290872ba405d8a9c906f08e416d877103fa1ba43b78839106e501c94b833d2676015402888428d1f0b6c60d805500a201843478aed13d21dc40fe86e904721dbc41c8837280e4a5c19e933b1087315c0cb8fc08d1f08041c587750f060b6c028823910861dc44de81fd0dd21dbc41c8837280e238494b833d0d1e4cec0aa822306a21e5442e80130ffa275cc1d81831579210e60d89869067014c1e983cb00a21a6a403ca591421097636f8971106609723b7c3e107ce0ea4a1f476380a62b9225ec4bd112e465a364c38908f5196e3bc89c28b6f1aa49d18fd5135d142e042865a87730ee43b698a6894b18141da838b18de20bc488892325291246a76850b01b10ec61c498f4865f304c19781af28e50cbe03081cd12260d8461485050196560c1d88b630da22d34197947517890cbe29087a306c207340308d1d065e24946c18dc7059e50f470043b1839a0d8403095830a0a30a406585210f46244c0db859916760b64a3a8b5f065e360c1d1843126b6178c4d1830a865f0b643d1836111e6129443484012d160c2c61286c8839b0ec437980610b6e0e743bd94d527b64bc41cd832f2f1a4dbc16983cb08aa07343dd84910da916de1d886f32b1206bc5ba87b927b60f2c38443b180c20ec46158324886f08e43b781fd11250ec6ac1958907622cf45a982d716da01845bb86f32732141441e89790092216c45b43b18cce560c379958900c20ec45b18b4d174e1d3c9cc89ef0a090ec63d186252b061d8c1d88b5916761d0418182d916b2199c379958900c24e6428285210bfe23dc45792d910b2106c5ab89092762187c23789cd0146519c40343b18ec6560c379958900c20b6c05d8b4306824e642828141075a0ce442992972d165264588439d97962d8405d8ba480930ec41c3820116720e745928049166e0e341c58b0516420b3c59181b7166a0d5cad6404987620e1c1008b3900922cbc59280612b065ea43dd8b3516422cac59385e307120c0c4218b052cca2ca21d8c20116722c944fd820116722c94b438061166e277459142498b6e09242dc8d0884035eac1008a3e86d3050493690db12fe187c99f814722a2440c0c2901a84032cb45918049165e2c94b438b2b13de19943338b3104022cca024cb250f465a1c1b48b2d0762184ca6a8b2316661dcc16d8667165610dc2908b3511ee4c44457804916510ec61b48b2d073a2c94b43894716720ed43058b23078e05040db8b35126e0d343b386630b2a545c5958e8313fd0da6592860f073a251c1d88b2306d22ce41e381b7166a24dc3b3834d14150da65358b212d562c9cb4c8b2518620da45954a6baace28fe21b8b3493f7389c59a48bfa01622fa2a8c3570aa127461ed899092e31b7c0fd491399de2edc3b28bd29203004c3bc930691eb2134710448f891e1b52459c5b10b6a28f2322c645010922864fd9108913308a497a47d387c22bf41f3466981ae034401580a718e5153e3b3808518be153c3348c650c8a1ed6a8b87a98f5234e2334c2c72a6a0efc662454f810a) (ReplayFast.packedGroup 6 0x10141088666800302d405e91c70c4a1ce456490c101463dc4254813319fa411c0a88107000247042208143239a19243904143890213e4c2f812a80031ce486084d5000246f405e803d09465da205ac001237a02f4b7f9047007a473429f91cb0c9a116c05a873915924304381959b2f0902d601e96ff208e473429f91cb0c9a347c8e7403d800246f405e86250c92194c8e791cb1a3e473cb7f9047238e1ce456490c11ee212a467e803d08ee5da4390403d889a156408381510072012c27c980b1b0e227440481430686069c8d883d1237500061fe96ff0002468c3298ac080035bfc823810702a202f48e38763027a18943d9803d0e723dc467e8001239a192432991cf0986472a01ec13d017a471cb7f904702a2041c3d98763088e00f402586251fda349c27c980b113a226c10787ff10ea36d4204840305d207540089169016a06947b891cf0b9a1dc23d9c4a921823fb425991cf0c9247343b78f710ee31014108476fac425e0a3b1c47708fe64147b840bd8c9e473c32b91cb0caa47343128763208e02f422891d08ec7193c8e780cf834a066c7f690f3159243040678132817b156429f80bc8e77023c88e46fd82b2023c88e96ff21e604f40cd8ad3239e18546ab98d28cd31324a5b44cb9b062c7a0acceb52159023e0da808f13562b3c856818f239e57c48e384cb01461cec0ac8763239a2a2437e81b91ee2207424086688ec7023c85681b51356063c2e691ce8dfb023c0da8739159d161639c8f70899711342208447239647048de818789b215c4a5b408f811e473c0c981891fda43cc08c9491014606d426b8180811f1bf48e584cb21e6023c31a85cd2399023e37e91cb030e154c2c191c11d6a411c01c85850886013c0298159036a023c3f597870a7e1d8c181458581da039406f91c71ee25b0c7f6408f811e16123b1c0852399023e047949089971bf40c385832382023ca4885850d1206147f691cb099618e43b144cba396056426587638546471a2c2d1b104464742265c0ed00723792151c4cf0995061e0a6808f8dfa472c0ac802f004e0414088811921e606140c38fed23761cec3b184dd099e13648e391c10c72013c2c296cf0296411c8e5808f010e034415282a314425d3c41491a28b0b472c22684a90222411c082802f0aa6161430a97370e9a30e48d18bbd1b0e1d4c6e04763823243cc0c28fed036a0444823811d02360414013802f0dfa472c02980d30116021c07b91c70c7211340a585530b0a5ce4b9b91cd2346021420a882d06491bf62d186fc8e77036c07680d3099e471a37ec16b239e06249f490f282b3054c0ac90ad0d133ad48234243ae2235641218ac4880b059c8568fed080a471c3278667834a473a202c08f011a18940b390ad02ea472c0b6904702e6053c07c8fed0cce47040d291cf15a61924c8291cd08ee1012333d1cb208e199c29f91a3239a1274b0b4667889a349c8d890ad0cce45a437e868908ee586c56946fd9b6a04b417491b3260a09c47014689889a2004334c88509fd199e083963505ea40fa108cfed2dfe411cc82847701f242b469391cd037e189432691cb0a7e113410891c10ad705440838c3b0256083c400880508a621ec46091d1237a102435694148a7317bc0df44c38ab237a225dc63923ed127e318862f23dd101629f821087bb06f40dd809283e716cc3bc91610e5235cc3cd81f30e1e146428d84e683e70f742d9879b045e1de48b087291ae60d740428acd03e50f762d9879b07b616cc387864f0ec624da154c053139d08063ba807520d503ee5b28bd5176a2e6c2618bcc805700ac49b95650a2615ec2f783dd093e01f401280fb2c4e105207dc07900f601f460b402baaca144c2bd85ef07ba127c33185bd0b7600ac03d80253022305cb13402baaca144c2f786630b7a16ec164857b07ba127c07d8a4d0456589c20a802b2d1907ce3cd83db0cc507ae29f85a883bb1c0c37e933283b33fa41968fb280eb076449981d92f660aa40f581d90eea4af4030840500ea0f0c1e082b7075218740f988070e761d4c25d82cf11ea077410044bb9ba6376c6eb8de10cca27ba0f9c61d0bf20aa40f581d90eea4af4030840500ea1e8c0f983c3056e0ea429c81790976199c473856b10d2374c6ed8dd711620aea333ccab194a32cc3b982bb0a422c044578a07197115ae11c96a511cd14e60ec8775257a0f4c32144bb99ee316c2b58d0a83d70f4c1e581d90cce0f041e781eb0cd109d650185de83d71dd43ca80130d1107660e683c3080a09d429c84bb0bf2187419283c10b7e07640f583688c8f050432344bb8976199e1e18afd27624bca25dc3c305a60f4c3d483cb27421c943dc83c32f5614e413a9517267e4ec45da820117a22efc25d8b9a8a7307cc1e783cb07860f041e986131856535441b85392a2e0b3c16982d10cce31ac97987310d8a36dc3b78171063a23d23b7cc6b0e62184c41b8c2b07822b3443f88f48a73184ca6a81f307821df4a2285388cd3624c334861d243d14e629c8c308c5302ec5a1427587960f041e982a90c521a2413a98cf1406052ca8b933f011e021c2ed85df256a184c7ee9031064909d603a8405055218a42f182750106160213ac3c10d121dbc2f1813d00ea101416d83a90e9209d47b688530c8e0b3c58d476f859e2faa344c2cf109918a61e783cb0786))) (q (ReplayFast.packedGroup 6 0x261c4aa807b009207f4a2893871f32184c4ba898f00f2015403e897d0b8e166c8d5407b8de6306c028807b058e0f0ca4544b3819a0032246c6df091a0122251c6dd1bf65982216d29f02fe05f4237861b0dea1b544f980a9049610b438b8d350f5d125608f8ce9030111f6c49921e883b3f240c9818f1f55102689e90fd031248fa203d08b15c6063c0c190f4880b51344de43778c622b6a1b5d60106490d960098aa10df50d8e1818e32869f1d3cc2b43478c2617742ed86cb0e5e5a4219bc6ed11590cd630686eb019a12f2184c4a901b22582180c0cd0dde54bc1b2829085ef2f8c1c68cd285db297493542bd85b61db4578428f8c921912140c86b124e4caa138d13f201a062c865426b893a34b2108caab14661fb20fdc8b30b6a16c457c972b0ca24d3a0f6d12721ee06248fe41e99c8644f20ecd13d197a43f20eac019139d056605285a48287295c520413faa0e57443be874c826f13a42bc9516826704fc0fd40cf8ef207a4b6c8f490b721442051d06d0c4501ae0b380239d6a0514170831c802f101c095400d80d63fc40068ffb07ae033c7e8400d80f201ec0358ff100ae404c02a8fe900a63ecc0108023070e003409b894f1f3e0be41768fdf142627f44ca838b12ba35244aa869f066a261c804868b2a8654aa006c07900fa01ec03b800d002e09440358ff100aa3fa40298fb300420ba44aa833520120f447258f9f0036200c4e7887114fe0c02006c0a31fa201ac7f880551fd2014c7d980790042008c03d800d026e3e7c4a780cf1ff60be47ef81ed14264bac4ca838b12ba382c4aa83cf066a4022067c06b1fe2014c7d983c9031a4022006c0a300d63fc4029800d07922642006c06b1fe20ba40298fb301463f440a98f4f061201547f48ffb12aa0cd480483cf0002084c12c894104f60c347cf800d181d028e0358ff100aa0f6c1e8800103560a044a3406b8146392c7cf80531f6601ac02a81d914e605547f482151019028e03c8021004601ec17480a31fbe07b406782711ff60bcc34b40cf80f60ba401180a31fbe07b4035805500a607647f482151f66055402b90131e9e00dc0678f9f14e60bcc4058ffb04d600040738a492045028e17480a280d701e4010806b05d21a5c03c85530266014c7d980572026156c80d855f2042192c6b4878300aa076451684eb125e01ac174855d0ac2055419f802300f63974730800705ea0bcc17b82eb1fbe3fec47c8a1303da232c33e826b04e2190451a800119e21074a07413380a63ecc02b90130ab6406c2a9805503b23fa410a815500f201f409988610b8a1e0c1a740cf85d2275a035c0531f66015c809855b2036154c02a8fe9019e04cc430806b0f0631b2099c05720264054220805500a607644978fb30abe40842ad901b1fd208540aa8007128a4ea47e8864d145a13d427b8a2306ee287a067c0531f66015c809855f2042156c80d855300f201f432585c0814701e40108934811f133cbdd83c306d50006047911d014642b400080cf15a643cc0cc91bb07a246c40cd91cf01e6012c1e681ff1afa1ce415191b3208e472c7b88cfd05e600e434c91d0819f023c88e80a3215a050c8e781a51fda033c8238107034e46ec1e891b115920a948c8832d14420f3409996508287023c88e96ff208e17348e680012a2602e4a52806118aa10c470381f5239645a429f82bc814700040b380a32862471a099c2f32365028e0b38001037e028c1e691bb0a8e43cc079819d1fd9028e2a390f30022411c0b381b5000246cc09988dd2362056c4dd87fb11020514ae8802d0aa6050c2c185752382472c02784432a2606fc9c680db01e6028c55684252ee228820a1c1670a8e43cc00091cf033e350c7f6413387be46ec8d9854721e6059c00081452ba2046c08e837f02661bec6c5856d0af2138c6cb91ce826746ec1b181ae8223004c1168a970ea60d7a05ecb470c0a2d42051cfed095212cc19b91cf2f12160c60a403d84f66384a8d8a1480230444b2740018e76028c8e58001215a0044b2090f2802300f400881792d5d028e00090ad0d12028c00891cd000242b431291d108a202f42a99739292643ca05ec0012d9e42b2051c011239a028caed90f30e7600042a390ac816b206c1a3828e814746c400891cd0a7e189440288c129864742008c0112396194c39d4011800242b40298595010a00442a9803d800257448564011800242b40298595010a059c9f48001215a014c2ca80850c92195400890f3238e1654312904702ba369c1e683d1236646c44dd88051182410c6bb401182b2000639d800121e600443248a86802302f48e380111a4e33f42c240118c4a02f400091cd0146472c32c803d208e02d400891bd238e113487986fd02862e040ea8f71012e04ca0eac4952e25050e23b84811a5a3dc2008d1c7089a055c09e853d141a16a400883eb15a622ec8e0930b27fe3dc467e975c816b471c22690f3016a3dc467e8097090204ce05987f9114613fa05ac55b238204f49858ad2807b473400090f3016a14fc01e91ca816b000487991cd02a2043405e91c70c4a04ac40087f50146472c32c844d2e6e154c2ad91c1016a46f423e884f1ee203e49858d27080a15aa05ad727032e3fb2051c00121e600f63268a8680030004b7f9046800300f48e680bd238e00047f680b5027a0544083876f1ee2) (q (ReplayFast.packedGroup 6 0x54ca4c8b14821b2e8400d810d0de2526458a8153317a178c2ea979082a71de4378856b177234cc1ac857111fe2d1a086c01b1776143c491929711da2c54bf28049057a2d7200ecb7116ba2e84290801b0e8e182c2a982db2ab22eec00e86f12f2252644f08b14802b2f045ae876d07762e8408685b700921bb425a9599124a501c00a8bad028214844ab833b0b2a0cfc3cd40158ba6123400a410d8ba6182c3068bad091a2e4a00acbc117261de429387d717422d745a382d700361d24aaa8925280e0eec3b683610f3e25dc4bd85b7009212d40a9890d067a1b0c11b823b021a23e400a817a82a755544948815124a501c493933d0c1a0eec3b680cd0f4e06cc0a984b5121a0a240558233058112d60fb81fd22ba2eea246d2a320da17da124c77900260d5c124879685830b044228e1485eb05fc01942178c1a18245db406f89820504304841f042d006e2e98bbe801f012c10d82f51402006c0378801001e36821b5cf5b1e9e062c7b140c382663414061425d84720122061c79f06c616fc0618b1b174e2d8c3a398d50a421dcc16d90e481871cf4061897106d62c42061c91125a6030c5ae95331629030e48d87df12224b4c48b88c50e7a1d94379859b01861e2c19f848d0092155458487090e7a0adc03a825d20d64f6c0e9872516c21a0c3518b5e891b0b1ca3388cf0e1e17e494641338a0a04cc1568bb70de61a845da8b6f28a201d424683870f9a0e346299553162635f408097f2891b2dbc1568bb725ee012411c86a1176a13fc5d786d70e8a51441d48133175a2d6c16d848d26e504ce3508bb5055a2edc5b784b5126604cc5d944b5855a2edc37986a1176a2dbc1c69499162504ce39e8b5b075a0b6ca82804902661eac36f8b810cd62c4a246c5e7173d0ab634f8b6f176a0ab424682cf156600acc8393c7175a2e445d886eb0c021da43e089230fb612d43558b44896b00ac5da95450aa22ebc05c94ee891b2c4c5b78bb5071a20f424642ad976a2dbc5c086fb175e1d141568b1310222d6a156cb81096a012437d86dd058a08f437b8baf0e8a4e8c9e38bb1111e1da4372827728660e1c1cf8323297e0ea415644b58df62ebc3a286dd16de0ecc4ec84b516262d141678dcb176615449e3856117624ed45d646fb8dba2dbc32089d9096a2c4caa28b448d57257c5ad46a1839a2edc34fcdcb00c22eca34ec65501091a5e0308b4c8d13018461446818e7a166c2fd94b48b271e0c2df85928cfb05fc25c4363864a0d8c71646678e9651842a4405580aa448c890862d2249191645888588a5b1bc428c870686b334cc3bb801318021e542b889d525ba0d64568449f8ac21c3c33182d305a21012173d38f0a5a0b9c24f84b884bb0e3411a825c8c2f20bc42945918c2e16420e2c1c51731190641e80488c631b3407b87328c4f05ac2ac45f58ca6167a2e3c3bf2a6a0b0c022873900790d9e16d8366885b16fc313400d801a10b224ac00d09290d960068364851f003414741fb801a07ea067c00d019d16e6006883687bb00341ee450b801a142a124c00d049116d600686aa8b4b00343914067801a019a2a7c00d0a9d021600680848b3f00343b3459d801a38f22c2c00d1af113be00684ee80c700340314511801a14422b5c00d0d010d36006834c8ac3003449b455d801a3212054c00d0151156600689f88a770034bb94529801a2f82173c00d05cd14560068bda89ff003458044f7801a29e227ac00d15ed13a60068aea89cf003457344d5801a1452261c00d15b112f60068ad68977003456644b9801a2a52259c00d1501127e0068a6688db00342944445801a294a164c00d059110160068a4c86ef003452142a9801a28f2101c00d147507e6006846c8127003451b407d801a28c2019c00d006501ee006809280f30034273407793ee470a02bc9f72389015624f84bb23e1014e02992350c7248c2029c62f0405014688d8377222d011e3c087d6804b1d1c2f385f4803f4b3c3e0400d801a26540e68061003e0e5c6b240219256566200fc00d132a4e7c03c8077037e014402984b7001a265400f807d0b9a4f0200fc00d132a07340308d64801b007c006807900ee014402981bf096d007e4aa805700a20034a23896900f626743068053003e34cc0f989870f9e25d200fc07b133a183400680511aca1aa40109020801b01ec496805700aa011c0288053003e00944c38d330de235944c786a112aa25d415486250c9e1934006814112fe1aa486990ab21aa16742cf804903f212bc071941e8553208400f4025803e01e403b802512ea183c0df4025803e01e403b81bf003e015c02880530c9e20fc4b4841f001a434c0d1870f07a648b2010c0cd0091007e0288053139e00944be8021003e01440c085d70b9a0aa44b489af09660122154c05100a6310c4b185e910c900962fc807b133a008400f805100fa060441f860f0b9a25a44ba876b0552261c01295990d52251a012c41f00f62674375807700ae007c0128927112e10144c7802b017e258c23084b909d611148278662880b2494458841f0f3a25ba154c05700aa1a7203ec051055101ee60d898700f201dc02a8021003e0144029895500f601240fe807d075201d41e08181080a06fc63b440592ba306c4c381fd0de601dc02a80530a6212c44ba89e5086e05047ab90a720fe14ec202407d9836) (ReplayFast.packedGroup 6 0x43e211bd6ff01d5067eb7f90f880e701cc31280eb2dfe058e87c80eb001642ec0cb81ff01e63fea039c0eb2dfe43e40b18f75006e002c85d921902ae154c025819703323fec904818900e6193c30a817b2426573c66687f301d20a9400080ef0fd101ce075818901e6070cb998037001642ec0ab804b1a760f4c1e888c1011e33f419d807283131134151921282f7025c32786492426487424080e90165058e075826b2dfe370c696412f81d603e430781fe821b19a490740eb801642ec8978105021a4864075912f025e173490e8635002904be0868085001603ac08686632be21a6a086d12f001642ecb1e8105830643e2078c10d010103ae00590bb225e063c90f401181da004490940b5a96e4b4494196b3195d02be072833d1ee90076345919c802303ac07280df003a46cc7ba8ffb0a020992005c011225e002c90f9893031243e4a4987d2803b03ac07280df23663dd47fd976101e2124c14a40118022002c90f854721f200747ba8739033e3fea00ec01d2ba2154c90c80af24261134005921f0c5a417c2a390f902125cdcc4880e9020a1f5423b9769242212b405a889d09f904163f980b5803a48640579213089a57442a9800b243e18b482f815d280616b42a390f9034248241e898cc815f02d4057800b0caa57440bc932c81df084c8ce40b582ce50c200ed51703f6059ca18800b243e545c2bb9211242612b42208547009e15bc2bc855302ce4d1c75a802f0236417c01c801d07a6000407780b5241e108444383d123b60cec0ad8072816b116cc08882d0b91007690f90f903424822005c5a3003a002c7ba80dd01d2039c7fd9213132e46ca005c01d0016059c05a812f0e72193c7fd80e32425007690c81051eea3ad400580b5243a417c29f817b21f2417c084801d23b6058c11b9211009e110c1d2423782f643e4084801d23b6058c9858237000e0b04b244105803a476c90c816302f643e40058167051648442c182372f125ae4017810520be587490982bf036611fc9078291074b0cecb2442bf806e476c90c816331220a44b93833b2ed23fec3f2847727c10a2e0bd90f9012e00dc00e91db2432058c005804f08860a2c4ef93a90fce1fcc40088892e2e02cc1288477057e3ad482f98912bb65d0cc1d921d22ee0ba432484172d520c0c9108675233a1a2c35742bf803a476c90c8163088600dc027828b275220040bd90f92c3e3ad482f428b803a0cea0bdc547001504be00a94310c6502d607c89c6803b00747fd800b07a248240ce80af8a8e43e200ec00b01e61ce44e389cb1d6a3dd490e864f0c9a417c90992190902057429f801d036618546c490f8803b002c54798d2801702bcb6780af267e44bc00585a3206243e40c28ffb132e0f9a005c0af2d9e04bc90880af225e0a2c8ed815f003a486411b817b09b25c9c1d296112d72483cc4892131eea02d402e800a82f704bc908801d243208dc89780af0516001cb5c80b4803b04bc908975121f2115c057912f030a5cfc00e8ffa825f168c05796b92432110c897804f015e0a2cb6780b5a432417c05a80d98a7e0fc490e40b5a25e00e40b0941123b644bc0b081b9016a04ba057d12f0516154c2ba8583243248440b084431d6a417c15f84371eea036490c8443009e44bc0b090310c6a48740578997087e3fec23b84972f02483cc4887f310ea05ea057d031054602ba21fd1db20be00e490c9221319a088c3f395b311126244aba86750d6510de15f8eb50aea48642c19211225e0a2c21b90310c6a5b0c90e8ffb2632061487c4437a0be4864221912f02c2154c06cc0d9243a1e6c04283248807173487c42bf8aea44bc15f9031292643e40c294911ff6009cbbb42bf8aa615d42c192112432110c75a82bf07e3021400a42bfa0be44bc90c921d0c6a14fcb9b810529210a2e07680e501be484c7ba96c31ff508de22682372c3a484a057cffb225e476c00081850d3611f487c80af233a0a0c08c973f243200dc003821f225e057c0758a392422110c15f40af82325cfc90c912f000202540578037043e03ac51c921113be1fcc058928f05150fae97585f686b3133c162c19b243d0996ae68265098e0b14078433d81da03ac06f921323663fecbb0974b09260994263829501e10cee8ed82c184464882148c04f000e5c9c908428985463fea124c4a9095e43047fd423b85c20c6a11bc443089248441f8920e8367359cb0f41a586a656bc18d417b87d610fc201404384ae010a0a9d631113d043662785c081b322f40f540a78ca635f2032d205216a06947f9403f82a200e402584431a410076017972e80374084a4280d9014e178200ac015007e012200ac01d16e200545e085d300364bdca2c83c30d8e1d44061403f802a2f045ae801d16e20b6c11c803f17761dec0328bad257a2e4c37780cd150a12d41924065802a5eac5e0403f803a2dc400a8bc116ba1bcc2e9803f27322eb201fc3ad0de610dca4c8750803b00545e0806506490056192801d16e21efc00a401d86c200fc1da83610f7e174c5d0801d175a04342fc860d2abe2e4cc588179003611a42ea85e3317a2c544c080cf00922ee411c86d711862d1c1248a2b0aa104365e08b71076a174c08681793156557c5c986eb02a62eec287892712464cf494b817b162a5f940248239019a3a44148417b8036208c5ae41538de2))))) (q (q (q (ReplayFast.packedGroup 6 0xb4428c806d081e1c1c7ae859d0d0615ecae9829f015a079403e40978e6e1cc46e489da80430f6c1ec806b058e06ec02480970bf205e4b118a27063a26c416a8099144a4cec309860f27a230a44898020812f0b1c1e983f71c09024619483b71b31023e19691a681031ac470b8a5480e7247c039808116122c1c58d83bb321d02061c7968107762cea039cb1d16ca0eecb40407187b20042036c939026a00b443b823a807f0a64979401d813611aa00bc1092ca10046008800b015e44ba005c01101b6002c7fd80e301ba03849098f7523661c144f28493149d002e39c80111eea039c8d980e92426002c85d82a3243e0f4c0474011802200fc90c8017242618b490f8633003a3fec00590bb032e100a00bc01d00161a6c00b921108aa020401f86250202147423b8091003a3fec00590bb00da417c08381510256065c40090f90fea5e047ba9797263210c405c921c802f007401f86250022486400590bb00da417c08381510096110c048964900e20404039920f0022486400590bb0ab6110c036905f020e05442d580170d5a4882048c4eb00224864036905f312214fc2a0921d092e0fac4dc4081803a3fec0089219001642ec036905f032e621c87c80810a7e03c2040c01d0016004490c90bb010248442ad84a900da417c04b869b0202041c0a8804b2c9201cc90780910841020600e800b0101025e00e80112432002c221921101031324c43401d8022486401f801d243e18b4909862f225e002c85d808106b203ac87c4091ac8e220a040c00b21764304132407388b203ba00ec0112432062401f8011010248441519213206218cc2e680f30022486400590bb0ab601b482f81510072012c87c81050952048c7ba8073012202d491080d10052025c3ec8881040a00742124097822e0cea039c073007e004490c806d20be002c85d80ef020e054401c804b012e592406c83e904a904160089219001642ec2ad80b52b9d03be107833b02e601ea06cc0392e6a5dd205ac27d001642ec036905f020e054401c804b24420d248d983db05360a6419d832b2411020601f8011001642ec040912f206257c4082408189b203cc985887931a65ccc7ba95cf21f20294151921300e6077436a40738022002c85d806d20be0544907989108fe06ca038c00b0d3500fe0089219001642ec036905f020e054401c8efb1dee01c403985430a6a02049088443007e1ffc40494032e6a04a4b1985ad05ae240c4a88343043a50b201fc01124320204908806d20be01c4039853f243a002c85d889d016a44bc0c190f90d3606349048afd000204bc01f8085060502d6008921900da417c03880730a7e487405a92130caa005205ac0d9016a43e206cc0812422004490c806d20be01c4039853f243a002c85d80d90c920c0c01f819906760f4490440d980160b1485d40b58022486404092110886092427e408180224864036905f00e201cc29f921d3122002c85d976908ee125c24e92131eea113404080150c92487c0cd90f9016a1fcc44e978109f23fec25490c0816b004490c800b217601b482f815100722024a01973514e602d42d6408180da0044039921901b2417a039c0112432002c85d806d20be041cb9b8451244101c60089219001642ec036905f020e0544025855318fe156c908808102562004038974f2e4a04349094071801642ec036905f020e0544040812b100a2304008921900e216bc077912f00e6633208bc22107b646ca05ac34323b601ce1ed80728103004490c800b2176156c908855300da62442cc8081016a2ef2077c1b50022486400590bb0ab6484463f869b0306063426c90f9241203bca424081802248640058c7f00da417c29f828f243901ce0008221244100460408117225e0044312800b217601b482f81510072012c34d8183031a43e49048afd000204bca088117225e002c85d818321f201cc909818f243e1a6c22084472422061c907412f842608648ce8a4522ed045e0408625001642ec036905f02a200e402586570c9a194c909921f243a621c0cd81a721f24824564873921822bf41528f75095200048ce80e90902084cc05844f2441020600590bb022e44bc0c7921f030643e40409213002a18dc0784117801642ec6be8e0701e601847fd98870172065c201921c81e3173490e4081810243e400590bb0336065c144921e81d7002c85d95f121822b24268921f1306023e0d3920881033604039d12f001642ec34d818f2be2487a036c0eb033e03ac03692130202002c85d81790336065c0cc921f1ff6482432781c32e66023a036c0eb001642ec11b90f900da03cc078406d810208dc03980eb02da01b408b864d037d045e11b89eb0bb501b6b2786530386045c2df806100d903c60cb8ffa8103020400590bb046e43e407581c3058902060409219089a3dd4074921d090213ac319823721f21f543fc88a309f212a407890f881df333415280ef000103c6075800b2176593c013819731a63fea040c23701d636bc696964f022e325a039c0eb2dfe002c85d90f9058a43e4039920f01024864224800b2176055c2a980eb02c61894324921d0a7a16a409788bb1eea4ffc0bd4081810203acb7f90f9001642ec2b982c480e703ac00590bb00e65bfc87c80f10c9a0b12078c0eb00e6116c0b680f080e7002c039921f01d642ecb7f82658336) (q (ReplayFast.packedGroup 6 0x2482036c0f51435007601389a0802f007416982d1015a00ec038800f059e005c0b887ef00da577200bc01d001600ec1f08017001e0b4c1688071015a545c16387a90c461bd460c84450405005e01d801d144e005a00ec0ad0076003c16882cf00c20f2c057801d0c4e5d340b582a90292116c48a802d0236509c0f78206803b007437a800b0796264416388ee803b00741e582d305a202b4005803b00e2003c16380610e7e4bcc311880f04223644c59401d81b20f2c16980ad001600ec163913700e605ac4c880d511721c1400e40d98796002c01d8ce7155e308495a407385a20aa4039845b30261c1a057c0ad05a200ec0b88073184215ecb1e85de815b00ec3cd4071880a1e6a01dc2d300f200ec48a857b079e0f54038966f06fa0e0439587310e6e047c3c98a7505e901c61ab83d5002f0b3c00b403b86ba0f5400782d100c2002c25d85590a2200862fb8062801f0b4416782d300c224043bc858500420f541e780790f261cac00784550b1e004447a949306fd003e3bc82d305a2161401087930e560b1c03c94b125f20f3c1ea8f49059e24044da81f30aa60184005891506fa00ec0f4903106de21b4007403b8f060eac5f792012252480c8b9919b240e0584076803b043a0134c2d402185a60b442c2879a802f018404b400f801e1e9406c838f07162fea007cbff1a560e24669400b80e20f64005800f039a005c5b280af16760e3c1678b08802f01c400b83d307b603fc0df816703fe0f64005800f039a00840488e2901c101c6007801707b203fc038806125d65ea4192938d1afa2d8c5af8b5916aa10642d0871080e302b405783d907a659bc038800b001e005c1ed80dd05864b144ad91870afa03868f180e105e641a206ec0ad01ba02bc1ec800b001e038c07340af87b602bc0b685c281cf003c59d40e3871e2c2206ec00f16c902b603883d90016003c00b83db07a6037405682e9001620cc18980e181fe478c86391a702aa08541a5885d0ffa22ac0ff906881bb0f64005800f0121036617b8cc2815f004c1ec83db07a659bca7594db05ba0c6c2ce8876815b0b0c04dcb5316ca0e34584409196a62cec1c58b64811f41dc17991fa801f005c07f81ff001d01b6a13806c80e715643cd4021844e0f6c1e993db039a4be40e782c311e9003e01083d907b60f4c039808f0b8659bc048800b23c6338c8638ccf0526256c14c806507020b0c804917f2f2e3df4b4080dd001d02462a380ac811f0b1c039801701fe023c6be80d9002601841ec92eb07b60f4c1678d610135023e03983db07a6478c1ec8011009201cc010801707b20f6c1e980af01220bcc66e8cdf05e6023c67093db25f2549c5ba408f85e606d43b697bd0c0a248c49487db102a03848d3808f065a07f4ae881b116ea4ddc0668cd681c30adc0fb900b12b642848bf802d03821aec11995072cc2597c8639619025902be01082f302b6012403980ff07a602bc07080e32016256c8bf802d0382086ca8390c711562004401882510c6597c1a88251036e0dba071c2f302b6469c047821503fa151cae8950721fa009c4dd80d1100640244318351036e34649bb80cd19f103869ed92f9011e3e64ae840af80e60f641ed83d3012320cc035808e80e70b1c1db804880430084038c01701fe272a032d00b05865aa2010c3d320d240b41ed8e08802f0f4c07f83d9058e005c0388967051e13dc2a38dbf058e01241e983db07b201c4b37895b09ee151c04883d307b206ec010801700e20a3c9e0864f00222d945ac8b3b071e17ac5848b5505920194234837880e301c400b828f00420f643dd82cf11e9005e2b0801680cb53dc962966b0929005e00b8021058e06ec1ec83d3059e0aa416884bb0f764e1c32c85b1086a57442bd891525e60194b3783812fb219f2032c8f50626019200bc3d30ca601cc00b93870376008409d82c707b20f6c1e983130137026c05a8b4c802f08ac1ee80730caa0b1c07f83d3002e26cc0579507004e03449bc804918520c2470040af84560f7416380730ca600840dd80ff0b162fd422984272ede4bcc6bf8e3a802f0b1c80580730376008409d83d907b60f4cae880af1592573c30c80490122005a057c073015e35fcae88e3a815f0084167979e80e7194c32a8021058e0f641e9966f12b6038407480e301d61cac17295070b1a579495c807304562b72039c3d907a61954b3780eb05ca039c0fc80ff058e259c27286cd070206ec03985392d0901ce1e983d901fe304ca87802107b602bc03940e79826038c1e983d901c2194c32a80eb05ca541c2c682c72cde543c07f81bb004204ecb3585ef017e0b3c073801081d70f641e9891506f903a607480e38e62038a074c3d9002217bc07f83d307b259ac05f8c130ca603842c482c72cde259c32a84e12a1e06ec010813b059e039ebcf857d123e19cc2b440e387a60f6407f950f2cde00841ed958d2f3e02bc609807380e60042070c7370b9e0dfa06cc3d90f71023e04790c6816b478c91c8785248102bebcb8d3e815b0dfc1729506813721cc4a1409791ea004200bc0490d0a002c8f191a721fa41a410a82f3002d008616381bb07b203fc1ed83d3036a01ac010809b02f2588c513831d063226c455887310e6e0b840e580970fa2139c32a84670092244c61487a71c01026e010801303760f641ed82cf0552) (ReplayFast.packedGroup 6 0x2494a68419b914a22a4940891729a105d60ad879a829f0944b5440b9acde238a053c3d71241027604488988127002c1e8966f040a0824123939505624304079842900f5023e291916f05f24762018ce0b0482024c018808f01f25cc4c82809d2cde53ac0578a9719fe01e204ec09300620f443cd408f87020e0c1e8866c806313a470580f904825cc4018808d03be35ec705990501f224ec0cd9420806305f470580f904825cc40539905015e5bfc2e183bf20161ce404982512f52027401881e3033a35ec9c683250172053c20a801102ea090c2ea808f05d906760dd84d50bde196204ece0b013a641407c82412e62029c057893b2dfe170c1df900b0e72024c12881f10066066c20697d928424c646bd8325029e05d60008c0b033a05d493391af204211343f1419da49246ac80d9261088e1f8a0bac62d2352491c6aa9014814f05cc1e8822d29d60d7a049ce0b01f2090404992c92605024e2748e0b320a05d46bd80f9014e5f6418380930eb601ea049c1df0125066e96484b90b9e5f62045d497290a34d404588c8833340dc5368f91031e07820cbc71d173d045696f9489022a0dfa0c4c1710016588c347418780ea4e1a0bdc00f07c9014e029913517ba44e20b3c30b1719058e437839082c326c40aec2f3003d05560aa98a282b71584091851b0a3201e20abc5e3025f15840a484b30cba04bc32f414986b605220aac53f19590546c368bd482930d7425d849e826b413c20884590cb104be28d864b001e5cac2fa85bb0bb201e4610412d801e1c3a091c0850cc5047e1b58259000102f636d8d4e816723ac059826081434ef45b0402583f6197200fc025023e006409680150dea007c05e89230fb6547459f9137134e0284a3c40bd82462d440968015004a007c9518b450bfa04ba00fc12316a204b400a8019003e2d142fe894d12920094254811f0ec2166c2f1873d118e18ec31e80bd025f567459d40bd8e7a249409a8922803f178c0968015023e006439e812316a21d8401284a912922534ad08b4b0dca04bc05e93bd003e231c49289230c7a04d646287db2a3a1e1a097c12d002a047c2d08b42825b3d740124019804a2d3c00c94550be23cb200cc11f025a17cc59f80151686048c5a88025003256845a58c091692515c6d54019802a047c0968b430b42178c0918b510f0600945a285bf0b26173400c9103203606740c294f8825b009423786f50daa047c00a92a3168a166c3c187bb168616fca52926b04d2209a08fcb4d023e01845a7411f804a04b49518b4502462d443058b4d023e0bbc41f802b0c221424bb497611ac62cfa08fc12316a22d3408f8024825b2d34012812316a201845a7811f01c315842cf4025804a2d3c34b812d01c22cfc5a0812316a200546a58b42825b038459f8025169e17c43db872516861d5c5a4812d08e604bc30783f308022d0409195c716a104be0918b5116822d1430385210b320ffc5a5852d08665e32096c0e1167e00945a785f10f6e1d5c5a486d90cca2d0c3dd83871682048c5a8934f1c4a13c45a285f90a4216641ff8b4b0de20e8452b823115962cf2070c025169e038434b4129935a0122070c025169e17cc9e081231b562d42012cb4102522d1409696ab002a048c5a880e1169a291c49187db124a2314493933d0e7a1d8430084690dd625244a6812f135e01241de8b432cc2179c9cd80250d761b7c3e184f3060104be0918b511b5a0386b5580e0825b04a45a2812f025a2d32097c12316a22d043b084df167e35745a1412d83e60382094cb4102462d4409680152646249c491888d0fb604a459f86810dba17a45818c2f169a0c145a441298ce2048c5a88b41025a005499189290fbe24944588927267a181c3b586eb0f4204a435d86b70dbe2c1c4d6804916864aec29092d926ea23e42578b3b06624e9a094c12316a22d04096801502524c8a096cb411686048c5a887a50e8e04b459f881f2f9104b60918b510c0e00ac5a68c350b3224944588859157e2d2a094c9230fb659845a141238de6048c59f898b025200542f7885682535eac5a28b3b002e2d3431285ff0b3604a42df812b8282436cb6788cf06d104a69c6964312fd048ebd58b45039a005c5a78b3b169a050409180150b361a045a0861f276217fc870974d24d9048e00b8b4d1676184cac986291679047e37a801516861d1c2f380e1168a165c3b585fd118e11bc95d84eb20da2cfc34a8b490daa045eb13870b039227c4bcf40e180c22d0c00b80e1091a2d02070c015169e045c59f80e107fa1004a138b48822f00545a88601169e1d1c2f3800f278e2d2c9de89230fb62354aad8b49019e2c1a086c00b0e1d04262e5807c820f5e6cc0a870e820b55d43874097874e025a07fc0d70dea1cca078c357001e03c41f380af1456158400b827d078e170c16e816d070650c4a1540f1801e0d5c13e83930e1e1e6c0078017078e0f941a68d8081df2d7c46a8b5881db144438740a3801e4f1a038c00f0726314a01dc00f0e11005e1cd800f84020b44163800f002e002c169803b00e2028c3da879a81d7041c61f40e98e561a4a00bc01705a60b4401d807118b9039e3d18c5081c71cdc17340e18bd6128a06ec15d03d503661e789d08083560c020406d89ba01b2049c0930cf90356328869c815f0f7c00583e0815b546c6f54073859e))) (q (ReplayFast.packedGroup 6 0x29c3ab80a90dea629400c809d002a1cac3b08061072e521c48393c10052012408385e3015e1814acc84bd12524a7c3ef85bf1c5e0dc431d40a98032029c009801f0eae027405481af0c8200543b086ed076211ec1d9838726b2249ca1180b31a9611945d140b388ee2e545c78b0f1c3a074c18b40a98032027400a80a70026007c3958397290e01246948927112e54945c78b57060619e2053d583013a0184a3983250032007c05383030cf202a2056c019060601841928477162e1bd4c5284011812492458c842b0b7d02a604e801925821ee45848397158e2d4a053c09d00c21ee41cb80ca813b073412286888117511437f846f276216940458afb11ae242200cc01911b60184ac18b4d2f52516c2f98469070e0e8c3948757256a05e40d78b1b178a08d416c836d10d6508c41892912d06344200cc061014e00646098b768033006421880a700c22ddc05685cd2bb100660538061177a1e940548b89174e2ddc04e86e10bca0e5c9758bc5080202b430d8bb306c6148433381d72b060062056c06117122e9c0538b77072e4bac5e28401177a07345e9809d0c0a0e5c27492eb08de16dc37a8049088a62941de92248153018458d40a7814e018458d84310be22ef4b32809c814f560c03081cd17a62e9c053825106c22d340548bc50846234496986d10ac502a60308b4d071207345e980a70dc208d43ab94a50be22ef41da860531f221ac9e888311256143c7918bca814f01845c4409d80c22e645d3809d16ee236ca2b8b890b6e2f140248aa92b8a549204ec061173207345e986eb174e26344c49583169a0b6404e8b892f52516c2f9838707461ca43ab92b516362f140bc82350cca075c36d836d1092308c435812708c6508c41880b30cf64a4473e88eb0fe6112c11087e8813b01845cc81cd17a61bac3d08ba72b0611dc04e8b1b07460c5c9758323178a0abc12e845e813b01845cc8361039a2f4c3009583169a1b4434640938b6616e203dd623063901c66de914880830104031c0210e1d0106031802100e23ad4020817102460c9404986a50b9a0754321404180f6018c75a82dd06360b4c03895350042004c0208383292e06240918ded01271e64192407b80c605bc1e796232a79018e16e8013063a0c8453083550083167413c4021aa6a004c0538041013a024c16e831f271e008418e832106aa0d4c2da807b00c602a4c0e83832ca61b4c0f78109008e16749e340a99a6a37b203dc00b07a23254994402185ba008404681a50152588c27b4021804205b425d94308043004c3dc80a7012600842da85b900ce12ec05783e7040604c4382872c804354d4010944f00820c7c0538623096d008600987b9014e0104049850d0a12141c054807b02da0082054c2dd2a260692053c2dd07825bac299953d015e1b04b34872f0da60d5403d83fb0151010605682dd00820e0c05389a529fe079c07e85112c3502b604e80a7008202b4080851b01fa03dc08185172dd20b741c193e9064a17dc0088865023e319c74440ad85ba01041c180ad06a60694b7f89b0815b029c16e804107064fa4a9a949701260ba428884bb00f6030421e94b108b2115416f858b0bae0fe4a188a7d2c46012457f8a5100220dac0008c77198229bc08f970a8083029c16e80130da60934120824b08da325408180410b3a01ec0f783fb06360c8401983cf022654f2053c355015e029c123863106f60d542e1816502da273a053c2dd2a6a029c80583550635029e16e80ad0706024c1aa85c302da135c85c83f9062a029a056c2dd0706524c0b289b0814f175c2c540218a061424010409d86ae1e6c049c2dd01264ac416e8093063a05dc190822d0a51024e0b880930a520b74a1d81a4812750ec0384041845e1ad2014d58b25d61e0c00f8029056e08bc3dc92d50e4a1ca49cf801100820b1c167804903ea37e437680150e8601143b08783067e39bc2fc87c10e36249c4928831118a21443c58b111746169c36d81d704661ab4888903d214a592c12f4041a5aa08bc00f87830b7e0d8c83a82f9230a0b3c0fa40298126004400080410052007c9758761067e1eec96a870f1ab2094c58b8b1110a2242ca1197a9020a2c342008e1d05f241ba049c09301aa1eea049c045024607ec1974041805209ec13987bb013e5c447ed4029a5d608b40fa8041152e00a43c193252f5202fa022c783012605cc02295832a15024e02295130f0601141eb801102e6002c00083d1002a1d843df833f06be0ba400981bf1be6181436780db01e61f1491f8f7d201224942b68259012a231486380b110a21fdc1f7887120d20e44186836104f60202022c7bf007b002c1eb81bd07a200f42be81b1014e0f441eb800b02e64d8c12381ab013a024c1af403d87ae00441e881bd001600f4b3780a7003e045483482f922fe297c11680450171029eb3797ed05ba01244b38759050d00f61eb8011001600041e881bd02e600f41ab80a7099609647be976b2f2e5d2c01394911c09029e0b9800b07ae06f41e8803d06a6029c022c739008a01240e38286807b04ec01e8739008a01241438229038d00f601e827b31c2012480580ad050d04ee00f8097027601849ad822d17fa30a47238d828277004404b92eb027607d483482f922fd06c6608866e83574d8c12392f4833f06ac1438048832306440ec419d922e) (q (ReplayFast.packedGroup 6 0x2ddc32d8099040e2444940811702ee4a8c86c8b6a822f06bc5b681c90d7e058c5bb865b01321d1c234810b161607d436f893116d61bd430d88b50a06045c51442078d7e2db40e48d5d2c022da408581f482c71afc0e48b6d0e8e18940f4816316d62a8c5238b691246042c3ed955b1615058e5b681c90d7e1d1c31281e90f7e568430d92a316ea05dc085850316161b7c103937d120a0c4a085c1c916da1d1c31281e902162ddc0b181330bfa14842cb819b0a9226b41fe8049284e1bb45b9875d05f9058e31281e9135a042c5bb81c9059e4f1c0678d4116ea12145b9410b8392042c5b986d7059e081a085c76103922db44d680490c4a07a412881af02162dac0b189251a8262820b1cbf70266186c45389a68217189418187610e7a291c30086912bd224940cd88c530ee613424387c302160bcc0b1420796da0724b3089112502269c5238b6a84030804a668b7a840304145b596ab026661c423481c900562ddc39e81af0c164c8c492892311621f6c100897111d22c2c5b98b6d0b3221645ba86f104cd0806b55813316da07240158b770e7a1dac1c385990a4220ec1fe810516d64c8c49288a9118a1534100815d0f1504162f786f50209080604c81c90e7a20ec1fe8b6d0b32601c29084890a990756a2281328177073405d81c682a305445d541ad828217fc0d641a5879e00020cfc013026d04fe0cf96ea827701d406dc0db0c26519206dc13f1366186414780db0ca604ec49e413f8c2621f206dc619034a4f6c4d9828f01aa02143e8955d01b604fcc10843b001635fc15c820d050e10ba0d2c1272b9e02120d1d1552b0e48ea0d0ca691a71067e1e0813e832b19641038519087105f60d081a5032a01bc0ea41438e6a064209fd3870c2602d206dce45032102d63ba83250eea02d409f817d03462d8c58481430ef61d7c392819f072607345b08b3b0f3e1cf494d8919122e508c4628ebb0f162d7c06d8b58833f0f043989487033d068e09f80b50eea166c2cb8d4c833f1df4a96873106fe48e486d818d03464544564901a82fb1cc410941438efa1dd42df413f87824e1c09f83c100661f2c39883c10ef61df499f861f02fa175c0a194872cde02bcbf5820d01b2067a09fc3c12b26173405a87310e4a0f1402481410c3e0edc10090c7027e064210cd29b2c022c4210bc33f068202bc1c9801e84270f04ac64201840252141c240b5816a1dd43c68324816b1cc4ac980b5078a1aa416395f1152102d63ba83c10ef61df45d9862500922ec45ad81fd076e469ca8a820b185a02d20e9c0f109f5039e5b38bab0a4206cc3a3884b0426039c3328bc92c4e1d4c0e98795067e0bec651801e842706cc3bb8bcf16ce0b6cc2c421189d60cd2070c157284e589c070933325fa104a037c1fd0dd201ba095c97f0255083e31294e2840f081c86b855721b9081e10392690abe4952103c55724ad07fe0ff81bd25b907fe0ff89eb0ca619340b696230bb5080612394ec8213042400a4197883a09c200cc019032d025e00c809682a300640a841f980322952040c0190101026e00c809a8123006404840fb803203ea0fbc0190d6107d600c88f480d3006403441f18032247a0f7c01917f107ae00c8c3683d300646ca41e7803231220f1c0191a5d078600c834483bf006427a41dd80322cda0ecc0192abd075e00c8bd083ab00646f341cf80322c720e6c01916c9072e00c8bb4839300645bc41c780322ea20e1c0191799070600c8b9a837f00645c541b380322f520d5c01918e1069e00c8d70834b006471541a1803235b20cac019197d060600c83a682ef00642fb417380322f1a019c3770eaa13bc1c2847308ea0b94019416f881222840ca81a121d905963398217173905560b68daf2b0a09da09dc147290a0a1204fd42b013e122a098c3930081049ea2795cf0cc50486af890c10cc504162378611020901de2fe80f280af4ce4146405180a2015c3178076822b4bf41574113973a2f3c20f8bb68213180c6e74107a47248fc317913c820b17742ec852f1481022e95e861f0ef6022a080c3c7015d03f64c89485199103ce1d797b72532233206dd8f705d60d3a065c155314638dc924407d805a009c090807c818310e428c870e8173002c01840ad83f6183c05c80a70b7202b400580d50e1d02e60fd860f0a4e4cb42f080d5010a1b2c005870c80cf07ec3078591182602e4996851509d20f3403340b983f6183c2dc80b902fa07eca8380ac8173304c2c881fb01aa043403340b3816611e48ab40b3834e065484d40ad8c1e5f6495185271b8a162c1558658815313a41e68514814f151cb2085b8813b07bc71f8d5280c309b4ba282ff07f212646fe405780ae446a014ca4106f6174436a4019805220f40248019013a1d84ac1801f11b65ea429b945b070e17e425381ae805320f402480a7003202743b09583003e00a458680610d922da2030d583003e029c04e8019278217c45bf8015060619e45aa4029813a00641d192c1059e00a439583e700c20acc9c7976c80c3027405380610615029e05480a70be24f040d780190026007c04e87610f760e1c05684a70c8102b604e80a7015217c49e080ad0bf227d42788475030219cc08c81fb17e902b605380a90e525152054c0a92cca029c05981af0032027400a8013003e2b1c05480a70eae02b458840b388ee) (ReplayFast.packedGroup 6 0x204a015c5610c4a01bc03981b300d209442a980290b3e0b3c045943d02ae1574096802b0aa22d9c08980c1228646fcabd85190a36007c46c8079016e47aa039c09100fe01a403782cf0116026ca1e8073047a264a04dc55301f61902048c76b00de00a404d809f003e024416c874903620c9a04fc07f00d2042c04f807e813701a403f802912be007c085809a813f01a41cf80f101160c5c08a8048813701fc014895f003e0ebc16d806901360124686957b013e02ec06480c326fa022c5d240c396fe17a406140c985b61dac29083750bce030e0ab80148177027c3b58ba3170a14842f586bc813f1d143a38ba2813701fc014895f003e01a4037827d06ae0e7c080407f813601a4014883d00920ecc3b586ed26b2248c03781f7105e007c1cf807f078e025a04dc2cf00d1025e057803d07c501fe0348029107a01241d9876b0dda4d64491807f105e007caa2883d00de00a402483b30ed61bb49ac892300fe00543ed89251162025c5b182bb0ced025e01481b716be235433b407f80de07da034c06900de025c03f81f680d304ec034407f80d201fc0378029013619dc1c6874731aa2774488928116c60ed430595b481372c4458d8b0d0e8217acbe48f5d161d025e034807f0ed600a4612802b0a2661c4082883b0092027c05d8a050766276442a86f131422c6c587859916322494303864480ff01bc58f81b3005201fcc6a8baa80ff01bc0fc8b1f12224b4c5b38029046a051c1b340778a42071a035d2d9038d01a603480f30c8101a603f8713029600540378553005201dc1c381f90102026c0fa85fd01c2003c1d788cd06ae000462987310eee0964958806900d607fca368daf083611c203bc06f005201dc061809680ef2d8c03b8bd280ff052c00a806f005220f402480f30252043c06486df17a601fc5b34129809203cc037802901020e3403940f3829601bc01481cf16122c6c09480f103e903262fe80f3039a032443389708297005403780290f0607dc26580810e7a25c44888c6f03c616045b3414780de19ba09dc561001e04b428c851b00f20f9c0c080c381e2190205dcc2500920ecc0e081d70c0e371c49288b130e220ec0e3809f140a166442c86f10385022e3bb80e080df00a403780170176075a037c06f00920f0c06d92f70aa600a404580c30d8e026a045c06f0092154c01483ad02820f0c06d92f70052030c0ad90c680df00a43d1827d0472051c00a813b02961bcc2588613011653540b1806f04fa022c0a581c480df01bc1ce416396aa2d5c5b086dd0c121bbc0668461083e4f5c165414784fa022c0a3415b870e0e2c18f801e828f051c014862504fa154c0a586f301862d5c1c3838b071a2c3c0a0801f059e0c7c11f8001092218ac3ee4147802e00a406684a90c4a09f42a981470b361bcc0618b63070e079c0a0831f09223eca0a3c0cd0952189413e85530b7e406c0a395cf290a62720a5c77501c104ae2f38b10825300542aa93d1123a24acb0093811755043e0d981cf039a1bb46ec40e181c2043c41e8073802e06cc0e6876d009203c400f8017001e005401483c70c0a129c1c381f507c602bc6f98072821f005c07080150052043c024831301e2007c4ac882f0bce248c5d5938116b1043e087813312021bdca4c8096821f005c087812917921b5c5b380e1002a00a403f80490dee04ac58188e9171a26640fc412b802e039c48b407f81e201fc00f4129802e2d9c00780290ea620f49e380490f2a328c5e7833f03de20aa087c01701c2005401485fd0192248c94b883d00920c4c6519591003d03263b580c8821703c409440e18052055c0f9802b026615842cf800f002e05241f3838701c206fc5bf8b8d12e62d52070c561001e167c0a483e7070e05ec1d4810b002e055c07086dd021e1d143d889171222039c9408dc70256580c5ab412b92e650f45c7410f802e2d7c5e4800f0ac2167c0ab814917460f9c1c389728217003c3a994271e921c3c22d87950a3601e2070c017001e07cc7ae883d278e03ec0244029803600a400a812b01c21e3c0ad40e182560384085813300361ddc5ba8b53021e2dac0e4833316d90386095801b005200540ab877716ea043c0e480e129de2dca095c029002a006c095859f0292006c0d78794822f154c0a088fc821f043c01480150036045c2fa92ff025700a400a85610035045e01480150036045c099810f26222dec09181bb16a6052c0a0860b0c22438208bc10f0052005400d9311035e16cc3bc86150a1600f43cb410f8052142400a410b805201f60568014803700a400a8f5d005200541008b7700362dec3b08b6b25da248c3ed81c9021e2da200dcb6b0052005429881330c12190441e80cd0c2631ac397801a8053042c5bd81170052042c5bd812b0aa617fc30f807c8257042c5bd81d50053042c5bd8029022f005c5bb402996d607240148b6919221902014cb6b0c0600a4099859b0f06042c5bd86250b7e04ac5a9407d8266166c3c1820e805311a40858b7b035e1df4b39861d269a01f437980292c25042e0e4862516da07a43a386bf022e04cc2fe85210b2e231c0cd92bb033a152427588b107fa4b6420d816316d211a408584a116165d2caad81db12225e2c5b5416396da045c09985fd0d7e07243a3862503d20674458937512961b740c6956c822f1afc31281af02c6)))) (q (q (ReplayFast.packedGroup 6 0x13c1638003024a0bcc03a83cb079e01cc1e34003806e001c0018eb520e9001e027803700aa287410a8eb52089000e0168193030a037c027815f079600dc00382c7079e010c8179079023201444d8933f1472154c8388443009606e4a089401103a00e40018341019a26fa025c6350b9a41da01cc81b10be387c83d402382d64d1c011804a805b00dc02783cb002201d41e7800b1fa20b3c01683bf1d6a3e7c179804d203600e45ef805d153d01360b58023003d00b60278055006e002c7e882cf0796004403a83cf009a3ad41e38f9f13620bccbcf8039005a4d1c80d404d97be018454f404b805a5e7a01cc039000e1a6481140439d6a00de16782c700f2013c021804b21560854026800b2136016c7ad80e5006e0b1c72080551f6612dc4e780570fca50449ff86252f0211dc02f805921c6117422a90db14c61e14add405f939e12dc84d8aa70c6e173486f40598206147438284c5133e0fe41bd824e80af0b1c03a83c70016273c021837b00b2015c02f8aa680af040c02b90e30e0a123c22590cc80b3436c22890e280af12dc02f90d511ca0fe2025c2c720160152021c2c700aa402c0278043042a002c63b804f00860854163800b01ea012a021c2c70016013c02a82d300860cb4805804b81fe31da021c05900960b1c02d800b009e39041e5801101d601e45ef805703160dac021803703125cf480d845114dd015e02c82c70796004403a83a9056e2c241c781ab034e062c0c795970466015a02cc2c700b6002c0278e4100aa0f3c02c806500f303d407f406580163d8c01b8bdf0096013c1e58011079e002c8ac822301d640e40c491512906114499a405f889e29ba02dc00b00b6017a02cca1d19c90156032804f0016016488883cb00aa004202cc04f0796004402c82f1003e019616783cb002201d41e7831b05ba003c032407185ba0c6a032c0810051017ea4f89ce80bb0f1c14e8a4a80b30b1c02f9165009e2a4c03a83c705a601947ef8059001604c402783cb00223ad402e4065809a2bf4979805b132e034487784a91ed2460c0138183006e4294aff93472309017e1e5829712b6017cb298afd1fbe00b4113820b0316064c8529189029a28e4561405f852e014202ec15d207901660c590a480ab0bc400f405180ea0f1a027c3cf00a23dcc005912700b2013c02d8ff1030a43dcba8805480b70a6cb8f4055879e47e4005912700aa013c02c8afd1fe2173406f91fb0c6a06e440d940302324cfc75a8a390aa6414c8f6844301b901461e7800b224e014402c804f0b4627148fc863523f6265c7f881850b9a43da027d12723fa07b40c9804e80a30f3c005805100b342cc893852503062bf487b4051879e0f2c008800b224e039402a81b910324ffc028825b22e2094440e803700ea3ad49ce89b100ca5e7c8cc802d2ca60164053801480b328e48f68d9d23fd015637c8eb519a90146b8b80b121ee0254027cafd1fe1010e5779038807f0764054806e803b04740f5400995fa382a002c0790182237c06082a5054e09f400e8079007e58444d4800500ba013c75a88d3001248ac8ef91b71ef241942bf8587127e0164902917b14123774017cfd51a2900264d480c1054a0a9c03c803f00120514046808701a609bc42380ba801326a475a80c1054a0a8413e801d0192165403c803f2c220014017802d004e046408d811d01a6634c1c2808901ee08242858071108e1dfc27180510c7201547b0800910820d940a7401d819216540608079007e58444d4805b292605a4a4896cf1d6a237c016802702360a8415296bd01a6634c1c288470efe03dc295850b00e2007427186390a3d007601691b71ef243ec89c8053003a010c088917a80b3016402d805f04ae3832064c9a900f2032433f926c8193013c92d40c1809a46ba05ac089010e0814016814480f3013402780b500f21884ad0899b190e261205dc99b0776254a03cc0791351002602c805b00be3d8488d8a170012443a05ac9a900f226a494f8687077e51ba03cd33f14064a7200dc01b016a01e41e5800b00da078c0c885cd0345006e1ea83cb001605ec06080bb003503061ea83cb070e0e4c1ca800f058e007c00a8049077a34a48f189230fb608640eb8217039902ee03c8387056e17e41e5800b076a44f405d80c1251605e4061c19100db01b438c40c1858e077205dc3b505024cf411c92c3030a0a3205ac3cb01760f2ca2c80b50e0102ee7cc80b785a6002c0a186e301a22a0c66440b5816a01ba059c9912ea2064203cc3cb001601e4baf8d131279027e005816f0dc624f203cc09f0796002c0b7933f00f1027e04f83cb001601e204fc5270796002c04f85e1253e11d49b881a8813f027c19283cb0016590444a8106813f0f541e5800b02f5026e056806e8123002c32b870e81174cfc86f407fa92a5a4203cc0b3099901ce4d8801e80df00ac099406980562404099402b80e601bc614806f00e62d9c01483ad028201e4015806900de05ecbf283c680f31dcc01482db00de01cc0d9833f06ae0ce430b801e8057050401483ad00e601bc2a995d100560d5c1eb83d103de42d2015c0790056544c9c6800b00de154c03f80f9127614ec48785e10bbe188c121991a80ff00a41d6807f079a045a03fc00b00d201bc057951b13020f1a03cc1b500520eb4015801500e601bc0bc81ad01ce) (q (ReplayFast.packedGroup 6 0x3e6ca8a822506e6023a01cc05703a61b7401c8c2f1116223444889192a4a018401b403987fa1004a138bc88067003c0378bb70066002c5e98b1f0e7a00e402780150bfe166caad891b0fbe18f431d81b509d650ac52d842c809f00e40198bd30e7a01bc5db879f0016003c5d58521009e04c400f8037122e4f1c3938b668073078c0218150806700cc0ab81e280672edc5b3806f028200e41c38033025e005201cc08b040500ce03781d3003e1d245b382d7176e2eac3b9879f0a420aec45787db2a9623da017c28f007900ae02c80690ced00861fa8b6680071814bde80a080030a3c00c866303f601bc01080011eba05fc9b880030165008615b870f0033144c01e80090042183c0154009807a183c7ae8009009e00641df828f024e035c0178c648033003c01e860f1eba0f941478033029201b409040098d52003c01e860f1eba013c004806307c90026027803d0c1e019409180d50a36003c01085f91eba5cac0ba8009018a016c1b9933f00226224432811f007200642cc8b1080b709d44e7402f809e055c01e860f1eba192c017402180ce00f4147860f1eba008402786630066146ca3887348043013c02a8067007a0a3c30785f91eba005c331806f0012008402d83bf024d016e0a88d9e804300841b981f1002101560338174805f16f402d802f20c60154666870e806700cc037406d98ca51c2033c03d00cb192c022406381fa29ec0c8405b90ca56c46cf404f807a193c086403d807a02b4022804d00dd0116007870e807b02b402281bd003a158402c800b2f2a61c47ae90c10d52005c01e8091001e3624387972b0caa1464bec85d908661cbcbc6816524ea2ecc0be8c8d0329011605680451eba0074a388a650a16197c2fa8c64808b12dc99f801c807f12dca428d38806b012c00840178de6005cb4887310f1a184c06d803503760f341e8801d00f6016201ac0170c26519c00789330a621bcc03f85b90f22545c63285c50e1a05c43288509289e06641a397d9026a2a6cb0d81970a8a2dfc2418f55102e063c0c98f42802f005c09f861d00dd005e00e93872f660c9400b86f3007e01140ef93a107861cc401a81a10d4900d61e683d12dfe00d2022d3a1001e1cbcb9585d8807f5eac99f40178de64e6400b85be805f01b40174035863a0162012c385079a0e0a00ec02501360072012c0a9003a16e401286c500b60072012c03f006a007406a8024807f00d400e81fb0a1500d601a8059007e01142748285003a142c1e4865f0a9e101c00f81cd068217d40eb4045807e0074a8b850a807f007406a8fd50bb900d601a806f0726080a01acd39003a067c042401d807e34e400e81d90299002e01a80090bf2012c0018e0b0e72002c1208027009e0114362404f809e002c0258027264a00d400485f9077e524c3d440358016012c00485f9009e4b1400d82cd292e24f2005c04b001217e405c40098016019400482b300c600d40338089008602fa033c06500c6002c001801b009600d4033933f00e6135c2f6803080e7000c024813f0096013c1209325007a4b7c62c9303024602148058153034a032c3ee8b9f02822d62032c04b000e00d2031c04b006a05fc003400b8036012c01a80630c22019ca96813f012e002c07e4063827e006c2be923e80c3006c0244035920e006c024804b009e007c12089a529fe402c39c803500bf003c02580110002009c0aa8cc105e6134a01ac04b048253fc39c801b134a402c0078049002a013c9928e39045a37cc62c8035000231dc4e782831fa2102c31a901a80130dcc39c8008809f09041cc93290006018a025c39f072a0162010c3730041001606686eb0c1a000c1d480010f8e408479e91fd22ae087c4939611289e521406b8005061e057c6798f8f24ce442402791af04fe25b43ea84bf27fe13ccbb14045ac7e5242016cb9d000600b400f82dd03a60e4c0108131173250ac02283832dfe0c72016c049173a2d5c0e080030e92012c0328b0f071e00b2025cb5705ae000c02483a907a2012c492940700be0182025cb57173a159c025939117322e44049810880cb0e54018802680c32e743b683a9067e0f4419c813d096d017ea27870e80bb00441ca821880b702b4a8b405980de5eac02b801f0052016403780ad002a1294614405980de0164b4e805703ed016602b806f0c3a07da02bc06f0ef2038202ad15521be063491d40538e7a0e4c0109535001e556c48b88a9118a50ac2a5878b29b6049419f8022808f0084007953511f6011c16f80e303ca0742028c0150256073a027c2a5016901361c9802080970ef419b4043801e5592015c02b055900e63f881d6806f19840d9402d8dbe0ee2013c03707cd006e1ca85c6801f003c1638003013e183c05b400f80060b1c16882d30016006c00783e100725eec0c8802d01b1003e0078325058e000c00580430096061c013404b8096000c00585cd0185012e021800f064a002c3cc4043801e16fc01c857500060b1c005861b01f900e6001809e806f000c057402d856a00d41f040278afa014a011c5c3078d001e101828f09d1000e01b80750796000c57e829b136e4bcc01380a50f7a05341c1815909b623c2001c055006e0f2c03a83cf058e000c1e38023026e590413195d68007002c1e58011009e00dc1638075079e000c75a83c702c240e2001c3cb0022) (ReplayFast.packedGroup 5 0xc0378131004e0f8c00f833f07520efc1c7804916122c4c69482d7281256aa002c0130c4a00241c3800300de1efc12089070b8e639452d8049005a00fcb6780048013000c009801b001200540088cef0dbe008c35380130c0a24c4be38b568047000c009801b001200540088cef0c0a1b7c03787bf0046007ca9a83930092011c3769793017a2f12011c0030026002400a8605003601bcbe28049048e264a008c0130c0a000c03781d3003e5f143204009807a17e400d800300de004c0048011184a0e4c02497c5003d006e001806f0036010c004402180aa002a00dc035000601bc00d8021002600540e9801f161230f402e402180162c6a00dc013002a000c03787830e7a002c02887ad12224a04bde8b08800701f400986050f7e0084001805900ae00a460889650f8a248c3ed8715099655140774003802618143df80031612002c00d857d03a6028c024958f003e2d844918b590e924ed43ed88d516aa033c5af40038026181436f8023003e4a6cbe289191222246c024889725021f7c37b82470006262cad08b5516ae17a431f4023802618140e986cf16c628bc3c4402180261814ace8923252e1f6c0108029005600bc00f8099003e1efc02683932a6a003c020942b004a5bfca6d83d1004500be00986052b3a248c3ed83bb0eda189400787492536517c0288b0d2ada11a435c800d135e2c3c02482110e1d00ae00986052b3a248c3ed8925280e0eec312800f0016090415989a50036074c051873913ce012400f805f0e920b5c19f835b06ba517c05581fd01da2e1a010c0130f7e0d840db882300ae2c6c0108167295600aa010c52700960d8402b8059002606dc00787bf135a012415e8179256a00ac38f88d51789004e00b800f0066178c017801300ae074c5b3817708d241b44d780a3173a01242be8bcf0dce07f4066870f09360acc58f8037046620d2009c033005e003c0bb8013134e2e72009c033005e2f4c5d583030e7a00542f1879f0952004c0378bb7122616fc00585210bf62c7c029955b0c46007c4e08916802700cc017817708d22f4c5d583030e7a178c614800b135e2c7c024955b04661bbc0668919122e4cf446280130042007a009c04900260b742768b670afa4eac5e74033806602b49518015173a2eac3a3803917a60c0c0278c1d1719013e01980ad175600e45e983030e8e078c9518b9d002a11a46e185d5324630a42fc879f001626bc58f80490dbe556c06689191236395c80b92e50fbe15c431d84ab202100e601980ad03c62eac9518b9d002a015c0e98b67003e00e45c684691b8617544d781390146648c024857d179e03340fe8fe72006))) (q (ReplayFast.packedGroup 4 0x360018009002200340e540118006005c0d98f5d002a181400781d72b6a249445881c705760732007c003002e06cc00781730022072c00487a103a6007c0e680130382371c492807719f5004e001801703661e8400781730022072c3b5800903a6007c0e682d720da3d7400a81bf038e165c29081e11345004600181f300220704951906d02ed004600181f30a4e1de40e381cd00121f5c00f8015002e06cc00281cf12d606fc05181c3324a11a44d78048801f002400296270ea6003c32d82dd05c6297c074400f801e1bd401d400f8006005c0d981cb0ed6015400a8605284e0704a5b8dc71a6624940e188b1083e01aa005c3bb03990016002800980ae000c00b81f6800b000c0058241002e241c0d981c100420054300804b0b8e53fc4d280a303a615f40248739044a07340e1801f019a4e4416b81fd124a3f842b294071f2e0bcc05540038006005400c8044800700241c3800300de004c3df8625001e0014008824114b600c2008c005036a004c30286250012000c037801103a6007c5458749071e014458988c72a1a2c42008c625000a544c00181b500120e1c03780130f7e004400d80470b8601c40b6809c8037000c0098cef0c0a189400f8083071e014460f94dc8023003c64a83d11dfe536c9924005801200140078013070e) (q (ReplayFast.packedGroup 3 0x6cc00580090006005c0d9800f03ae1d8400681c1002200f40028179000206d486087a70d520122002c011000600140e580170366003c0eb8761001a070430686eb0f922494a038009000e0e4c0e68647003d0046002800d002e188c008801c800b02b40078017002a000c0d981d70ec200340e08005039e004c02483ed038664940e64011802a0044009c003002e06cc00781d70ec200340e0860d0dd61f2449388970012091c3548311018e2ae40df4011802a0044001800d0382531402440118006005c0d9800f03ae1d8400681c10c1a1bac3e48927112e002400281cf077e01240e69525324a06fc0e186f10985) (ReplayFast.packedGroup 0 0x3002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40148 : (runProg 6 (evenMask 217) (s40148,get4 s40148 0) p40148).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6215 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h64 h78 h91 h96 h106 h109 h116 h118 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s40148 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3417,Z7004,(R u1 Z4 1)⟩,⟨Z940,Z4289,Z7735,Z940⟩,⟨Z1729,(R Z5101 u91 91),Z1729,Z1729⟩,⟨Z2409,(R Z5782 u106 106),Z2409,Z2409⟩⟩,⟨⟨(R u68 Z165 68),Z3642,Z7177,(R u68 Z165 68)⟩,⟨Z1134,Z4546,Z1134,Z1134⟩,⟨Z1939,Z5233,Z1939,Z1939⟩,⟨(R (R Z2607 u116 116) u118 118),Z6190,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u68 Z378 68),Z3854,Z7389,(R u68 Z378 68)⟩,⟨Z1313,Z4730,Z1313,Z1313⟩,⟨Z2058,(R Z5380 u106 106),Z2058,Z2058⟩,⟨(R u117 Z2847 117),Z6590,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4028 u14 14) u78 78),(R (R Z7545 u64 64) u128 128),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1497 u125 125),(R (R Z4840 u14 14) u78 78),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2232,Z5536,Z2232,Z2232⟩,⟨(R Z3050 u91 91),Z6860,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3488,(R (R Z7035 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u4 Z989 4),(R Z4326 u91 91),(R (R (R Z7768 u64 64) u116 116) u128 128),(R u4 Z989 4)⟩,⟨Z1787,(R Z5150 u106 106),Z1787,Z1787⟩,⟨Z2444,Z5845,Z2444,Z2444⟩⟩,⟨⟨(R u65 Z208 65),Z3694,Z7205,(R u65 Z208 65)⟩,⟨Z1167,(R Z4578 u106 106),Z1167,Z1167⟩,⟨(R Z1973 u118 118),(R Z5271 u106 106),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2665,Z6322,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z431 65),Z3881,Z7438,(R u65 Z431 65)⟩,⟨Z1339,(R (R Z4768 u14 14) u78 78),Z1339,Z1339⟩,⟨(R u57 Z2086 57),(R (R Z5421 u91 91) u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2928 57),(R Z6666 u116 116),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z721 15),Z4126,Z7600,(R u15 Z721 15)⟩,⟨(R u96 Z1539 96),(R (R (R Z4861 u14 14) u78 78) u106 106),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2254,Z5586,Z2254,Z2254⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6901,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3546,Z7098,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1058 117),Z4377,(R (R (R Z7796 u64 64) u116 116) u128 128),(R u117 Z1058 117)⟩,⟨(R u4 Z1825 4),Z5184,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2479 u64 64),Z6006,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨Z277,Z3732,Z7260,Z277⟩,⟨(R (R Z1208 u32 32) u56 56),Z4617,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2003,Z5312,Z2003,Z2003⟩,⟨(R u53 Z2729 53),(R Z6394 u116 116),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z3980 u14 14) u78 78),(R (R Z7467 u64 64) u128 128),(R u15 Z512 15)⟩,⟨Z1398,(R (R Z4788 u14 14) u78 78),Z1398,Z1398⟩,⟨Z2151,(R Z5459 u91 91),Z2151,Z2151⟩,⟨(R u57 Z2949 57),(R (R (R Z6710 u64 64) u116 116) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z811,Z4190,(R (R Z7672 u64 64) u128 128),Z811⟩,⟨(R u96 Z1583 96),(R (R Z4888 u14 14) u78 78),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2290 u106 106),Z5678,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3232 u64 64),Z6933,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3585,Z7137,(R u4 Z148 4)⟩,⟨Z1101,Z4480,(R (R Z7836 u64 64) u128 128),Z1101⟩,⟨(R u53 Z1874 53),(R Z5210 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2505 u128 128),(R (R Z6099 u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u4 Z340 4),Z3787,(R (R Z7291 u64 64) u128 128),(R u4 Z340 4)⟩,⟨(R u121 Z1271 121),Z4688,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2025,Z5339,Z2025,Z2025⟩,⟨(R u53 Z2763 53),Z6494,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4002 u14 14) u78 78),Z7494,(R u4 Z564 4)⟩,⟨Z1447,(R (R (R Z4808 u14 14) u78 78) u91 91),Z1447,Z1447⟩,⟨Z2209,(R Z5494 u91 91),Z2209,Z2209⟩,⟨(R u57 Z3000 57),Z6790,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z895,Z4242,(R Z7703 u116 116),Z895⟩,⟨(R (R u96 Z1655 96) u128 128),Z5071,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R (R u109 Z2347 109) u125 125),Z5741,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3339,Z6961,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3425,(R (R Z7008 u64 64) u128 128),(R u1 Z10 1)⟩,⟨(R Z967 u91 91),Z4296,(R (R Z7740 u64 64) u128 128),(R Z967 u91 91)⟩,⟨Z1738,Z5109,Z1738,Z1738⟩,⟨(R u15 Z2419 15),Z5797,(R u15 Z2419 15),(R u15 Z2419 15)⟩⟩,⟨⟨(R u68 Z169 68),Z3661,(R (R Z7187 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1150,(R Z4553 u106 106),Z1150,Z1150⟩,⟨Z1947,Z5249,Z1947,Z1947⟩,⟨Z2613,Z6213,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z392 1),Z3861,(R (R Z7396 u64 64) u128 128),(R u1 Z392 1)⟩,⟨Z1326,(R (R (R Z4753 u14 14) u78 78) u91 91),Z1326,Z1326⟩,⟨(R u120 Z2064 120),Z5387,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R u120 (R (R Z2907 u116 116) u118 118) 120) u128 128),Z6602,(R (R u120 (R (R Z2907 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2907 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z4037 u14 14) u78 78),(R (R Z7565 u64 64) u128 128),(R u15 Z709 15)⟩,⟨Z1505,(R (R Z4846 u14 14) u78 78),Z1505,Z1505⟩,⟨Z2236,(R Z5549 u106 106),Z2236,Z2236⟩,⟨(R Z3074 u64 64),(R (R Z6873 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3498,Z7048,(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),(R Z4334 u91 91),(R (R Z7775 u64 64) u128 128),(R u68 Z1004 68)⟩,⟨Z1797,(R Z5155 u106 106),Z1797,Z1797⟩,⟨Z2456,Z5862,Z2456,Z2456⟩⟩,⟨⟨(R u65 Z218 65),Z3710,Z7217,(R u65 Z218 65)⟩,⟨Z1175,(R Z4582 u106 106),Z1175,Z1175⟩,⟨Z1977,Z5279,Z1977,Z1977⟩,⟨Z2675,Z6338,Z2675,Z2675⟩⟩,⟨⟨(R Z461 u14 14),Z3885,Z7444,(R Z461 u14 14)⟩,⟨Z1346,(R (R Z4773 u14 14) u78 78),Z1346,Z1346⟩,⟨(R u121 Z2123 121),(R Z5428 u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2933 121),Z6674,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z725 15),(R Z4150 u106 106),(R (R Z7622 u64 64) u128 128),(R u15 Z725 15)⟩,⟨Z1553,(R (R (R Z4866 u14 14) u78 78) u106 106),Z1553,Z1553⟩,⟨Z2264,Z5658,Z2264,Z2264⟩,⟨(R Z3179 u64 64),Z6908,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3563,Z7118,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1065 117),Z4399,(R (R Z7811 u64 64) u128 128),(R u117 Z1065 117)⟩,⟨(R u4 Z1833 4),Z5192,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2484,(R (R Z6026 u64 64) u128 128),Z2484,Z2484⟩⟩,⟨⟨(R u15 Z289 15),Z3759,Z7267,(R u15 Z289 15)⟩,⟨(R u96 Z1219 96),Z4654,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2008,(R (R Z5317 u91 91) u106 106),Z2008,Z2008⟩,⟨(R u117 Z2742 117),Z6422,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z3985 u14 14) u78 78),Z7476,(R Z543 u91 91)⟩,⟨Z1410,(R (R Z4793 u14 14) u78 78),Z1410,Z1410⟩,⟨Z2157,(R (R Z5467 u91 91) u106 106),Z2157,Z2157⟩,⟨(R u57 Z2953 57),Z6718,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4200,Z7679,(R u65 Z843 65)⟩,⟨(R u96 Z1633 96),(R (R Z4893 u14 14) u78 78),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R Z2294 u106 106),Z5700,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3237,Z6938,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3593,(R (R Z7144 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z1110,Z4496,Z7843,Z1110⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5215 u91 91),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6122,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u4 Z347 4),Z3801,Z7303,(R u4 Z347 4)⟩,⟨Z1288,Z4700,Z1288,Z1288⟩,⟨Z2029,Z5356,Z2029,Z2029⟩,⟨(R u53 Z2819 53),Z6513,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4008 u14 14) u78 78),(R (R Z7511 u64 64) u128 128),(R u68 Z580 68)⟩,⟨Z1470,(R (R Z4814 u14 14) u78 78),Z1470,Z1470⟩,⟨Z2214,(R Z5501 u91 91),Z2214,Z2214⟩,⟨(R u57 Z3010 57),(R (R Z6805 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z903,Z4248,(R (R Z7711 u64 64) u128 128),Z903⟩,⟨Z1659,Z5077,Z1659,Z1659⟩,⟨Z2362,Z5752,Z2362,Z2362⟩,⟨Z3353,(R (R Z6970 u64 64) u128 128),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3462,Z7018,(R u1 Z14 1)⟩,⟨(R u4 Z973 4),Z4306,(R (R Z7753 u64 64) u128 128),(R u4 Z973 4)⟩,⟨(R Z1760 u106 106),Z5131,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u109 Z2429 109),Z5804,(R u109 Z2429 109),(R u109 Z2429 109)⟩⟩,⟨⟨(R u68 Z173 68),Z3680,Z7194,(R u68 Z173 68)⟩,⟨Z1155,(R Z4564 u106 106),Z1155,Z1155⟩,⟨Z1952,Z5256,Z1952,Z1952⟩,⟨Z2637,Z6222,Z2637,Z2637⟩⟩,⟨⟨(R u65 Z415 65),Z3873,(R (R Z7410 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1330,(R (R (R Z4758 u14 14) u78 78) u106 106),Z1330,Z1330⟩,⟨(R u120 Z2068 120),Z5401,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2914 57),Z6634,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4041 u14 14) u78 78),(R (R Z7577 u64 64) u128 128),(R u15 Z713 15)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z4850 u14 14) u78 78),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2240,Z5558,Z2240,Z2240⟩,⟨Z3094,Z6884,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3531,Z7069,(R u65 Z33 65)⟩,⟨Z1023,(R Z4346 u91 91),Z7784,Z1023⟩,⟨Z1808,Z5172,Z1808,Z1808⟩,⟨Z2463,Z5958,Z2463,Z2463⟩⟩,⟨⟨(R Z249 u14 14),Z3719,Z7245,(R Z249 u14 14)⟩,⟨Z1179,(R Z4586 u106 106),Z1179,Z1179⟩,⟨Z1985,Z5295,Z1985,Z1985⟩,⟨(R Z2691 u56 56),Z6350,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z469,(R Z3915 u91 91),Z7453,Z469⟩,⟨Z1353,(R (R Z4778 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2137,(R (R Z5444 u91 91) u106 106),Z2137,Z2137⟩,⟨(R u121 Z2938 121),(R Z6682 u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z730 15),Z4170,(R (R Z7642 u64 64) u128 128),(R u15 Z730 15)⟩,⟨(R u15 Z1567 15),(R (R Z4871 u14 14) u78 78),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2273,(R Z5665 u106 106),Z2273,Z2273⟩,⟨Z3183,Z6914,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3572,Z7124,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1076,Z4417,Z7819,Z1076⟩,⟨(R u4 Z1838 4),Z5197,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2491,Z6078,Z2491,Z2491⟩⟩,⟨⟨(R Z328 u79 79),Z3775,Z7275,(R Z328 u79 79)⟩,⟨(R u120 (R u96 Z1226 96) 120),Z4666,(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨Z2013,(R Z5324 u91 91),Z2013,Z2013⟩,⟨(R u117 Z2748 117),Z6434,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z3990 u14 14) u78 78) u91 91),(R (R Z7482 u64 64) u128 128),(R u4 Z548 4)⟩,⟨(R Z1420 u32 32),(R (R Z4798 u14 14) u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2162,(R Z5474 u91 91),Z2162,Z2162⟩,⟨(R u121 Z2973 121),Z6740,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z859,(R Z4214 u106 106),(R (R (R Z7687 u64 64) u116 116) u128 128),Z859⟩,⟨(R u96 Z1638 96),(R (R Z4901 u14 14) u78 78),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u109 Z2330 109),(R Z5710 u106 106),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z6945 u64 64) u128 128),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3603,(R (R Z7157 u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z1119,Z4508,(R (R Z7850 u64 64) u128 128),Z1119⟩,⟨(R u117 Z1913 117),(R Z5220 u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6146,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z361 68),Z3823,(R (R Z7331 u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1299,Z4707,Z1299,Z1299⟩,⟨Z2034,Z5362,Z2034,Z2034⟩,⟨(R u120 (R u117 Z2833 117) 120),(R (R Z6530 u64 64) u128 128),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4013 u14 14) u78 78),(R (R Z7521 u64 64) u128 128),(R u68 Z587 68)⟩,⟨Z1475,(R (R Z4819 u14 14) u78 78),Z1475,Z1475⟩,⟨Z2220,(R Z5508 u91 91),Z2220,Z2220⟩,⟨(R u57 Z3014 57),(R (R Z6828 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z914,Z4258,Z7720,Z914⟩,⟨(R u65 Z1689 65),Z5082,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u109 Z2377 109),(R Z5758 u106 106),(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3373,(R (R Z6991 u64 64) u128 128),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3470,Z7028,(R u65 Z21 65)⟩,⟨(R u4 Z982 4),(R Z4316 u91 91),(R (R Z7762 u64 64) u128 128),(R u4 Z982 4)⟩,⟨(R Z1764 u106 106),Z5141,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2435,Z5814,Z2435,Z2435⟩⟩,⟨⟨(R u1 Z188 1),Z3686,Z7199,(R u1 Z188 1)⟩,⟨Z1161,(R Z4568 u106 106),Z1161,Z1161⟩,⟨Z1963,Z5265,Z1963,Z1963⟩,⟨(R Z2660 u116 116),Z6270,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u65 Z424 65),Z3877,Z7429,(R u65 Z424 65)⟩,⟨Z1335,(R (R Z4763 u14 14) u78 78),Z1335,Z1335⟩,⟨(R u120 Z2073 120),Z5411,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z2921 57),(R (R Z6650 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4046 u14 14) u78 78),(R (R Z7587 u64 64) u128 128),(R u15 Z717 15)⟩,⟨Z1531,(R (R Z4856 u14 14) u78 78),Z1531,Z1531⟩,⟨Z2245,Z5571,Z2245,Z2245⟩,⟨(R Z3102 u116 116),Z6896,(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3539,(R (R Z7081 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4361 u91 91),(R (R Z7790 u64 64) u128 128),(R u53 Z1038 53)⟩,⟨Z1816,Z5177,Z1816,Z1816⟩,⟨Z2472,Z5978,Z2472,Z2472⟩⟩,⟨⟨Z264,Z3725,Z7254,Z264⟩,⟨Z1185,Z4602,Z1185,Z1185⟩,⟨Z1998,Z5301,Z1998,Z1998⟩,⟨(R u53 Z2724 53),Z6378,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3970,Z7458,(R (R Z491 u78 78) u106 106)⟩,⟨Z1364,(R (R Z4783 u14 14) u78 78),Z1364,Z1364⟩,⟨Z2143,(R Z5453 u91 91),Z2143,Z2143⟩,⟨(R (R u121 Z2945 121) u125 125),(R (R Z6697 u64 64) u128 128),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4185,(R Z7658 u116 116),(R (R Z784 u14 14) u32 32)⟩,⟨Z1571,(R (R Z4883 u14 14) u78 78),Z1571,Z1571⟩,⟨Z2278,(R Z5670 u106 106),Z2278,Z2278⟩,⟨(R (R (R Z3206 u118 118) u125 125) u128 128),Z6928,(R (R (R Z3206 u118 118) u125 125) u128 128),(R (R (R Z3206 u118 118) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3578,Z7132,(R u4 Z144 4)⟩,⟨Z1090,Z4470,(R (R Z7829 u64 64) u128 128),Z1090⟩,⟨(R u68 Z1857 68),Z5203,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2501 u128 128),Z6086,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R Z333 u79 79),Z3782,Z7284,(R Z333 u79 79)⟩,⟨(R u57 Z1242 57),Z4682,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2021,(R Z5330 u106 106),Z2021,Z2021⟩,⟨(R u53 Z2759 53),Z6466,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z3994 u14 14) u78 78),(R (R (R Z7488 u64 64) u116 116) u128 128),(R u4 Z557 4)⟩,⟨Z1436,(R (R (R (R Z4803 u14 14) u78 78) u91 91) u106 106),Z1436,Z1436⟩,⟨Z2196,(R Z5480 u91 91),Z2196,Z2196⟩,⟨(R u121 Z2979 121),Z6761,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z885,Z4228,Z7693,Z885⟩,⟨(R u96 Z1646 96),Z5059,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R u109 Z2342 109) u125 125),Z5732,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3323,Z6950,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3635,(R (R Z7171 u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R Z1127 u118 118),Z4530,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1928,Z5226,Z1928,Z1928⟩,⟨Z2581,(R (R Z6166 u64 64) u128 128),Z2581,Z2581⟩⟩,⟨⟨(R u68 Z371 68),Z3837,(R (R Z7361 u64 64) u128 128),(R u68 Z371 68)⟩,⟨Z1305,Z4726,Z1305,Z1305⟩,⟨Z2052,Z5372,Z2052,Z2052⟩,⟨(R u117 Z2843 117),(R (R Z6566 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z599,(R (R Z4022 u14 14) u78 78),Z7531,Z599⟩,⟨Z1481,(R (R Z4824 u14 14) u78 78),Z1481,Z1481⟩,⟨Z2225,Z5530,Z2225,Z2225⟩,⟨(R u121 Z3028 121),Z6853,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z922,(R Z4274 u106 106),(R (R Z7726 u64 64) u128 128),Z922⟩,⟨(R u65 Z1700 65),Z5087,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2401,(R Z5773 u106 106),Z2401,Z2401⟩,⟨Z3380,Z6998,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3418,Z7005,(R u1 Z7 1)⟩,⟨Z956,Z4290,Z7736,Z956⟩,⟨Z1734,(R Z5105 u106 106),Z1734,Z1734⟩,⟨(R u15 Z2410 15),(R Z5786 u106 106),(R u15 Z2410 15),(R u15 Z2410 15)⟩⟩,⟨⟨(R u68 Z166 68),Z3644,Z7179,(R u68 Z166 68)⟩,⟨Z1135,Z4547,Z1135,Z1135⟩,⟨Z1942,Z5234,Z1942,Z1942⟩,⟨(R (R Z2608 u116 116) u118 118),Z6197,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u68 Z379 68),Z3858,(R (R Z7391 u64 64) u128 128),(R u68 Z379 68)⟩,⟨Z1316,Z4732,Z1316,Z1316⟩,⟨(R u120 Z2059 120),Z5383,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u117 Z2848 117),(R Z6594 u116 116),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4029 u14 14) u78 78),(R (R Z7556 u64 64) u128 128),(R u15 Z706 15)⟩,⟨(R Z1498 u125 125),(R (R Z4842 u14 14) u78 78),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2233,Z5540,Z2233,Z2233⟩,⟨Z3052,Z6865,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3491,(R (R (R Z7036 u64 64) u116 116) u128 128),(R u65 Z26 65)⟩,⟨(R u4 Z990 4),(R Z4328 u91 91),Z7771,(R u4 Z990 4)⟩,⟨Z1789,(R Z5151 u106 106),Z1789,Z1789⟩,⟨(R Z2452 u79 79),Z5852,(R Z2452 u79 79),(R Z2452 u79 79)⟩⟩,⟨⟨(R u65 Z212 65),Z3696,Z7206,(R u65 Z212 65)⟩,⟨Z1169,(R Z4579 u106 106),Z1169,Z1169⟩,⟨(R Z1974 u118 118),(R Z5272 u106 106),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2668,Z6326,Z2668,Z2668⟩⟩,⟨⟨Z436,Z3882,Z7439,Z436⟩,⟨Z1340,(R (R (R Z4769 u14 14) u78 78) u91 91),Z1340,Z1340⟩,⟨(R u57 Z2091 57),(R Z5422 u91 91),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2929 57),(R (R Z6669 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4130 u91 91),Z7601,(R u15 Z722 15)⟩,⟨(R u96 Z1541 96),(R (R (R Z4862 u14 14) u78 78) u106 106),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2255,(R Z5653 u106 106),Z2255,Z2255⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6902,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3547,Z7099,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1059 117),(R Z4382 u106 106),Z7799,(R u117 Z1059 117)⟩,⟨(R u4 Z1827 4),Z5185,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2480 u64 64),Z6010,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R Z279 u78 78),Z3747,Z7261,(R Z279 u78 78)⟩,⟨(R u96 Z1210 96),Z4650,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2004,(R Z5313 u91 91),Z2004,Z2004⟩,⟨(R u53 Z2732 53),(R (R Z6398 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z517,(R (R Z3981 u14 14) u78 78),Z7470,Z517⟩,⟨Z1403,(R (R (R Z4789 u14 14) u78 78) u106 106),Z1403,Z1403⟩,⟨Z2152,(R Z5463 u91 91),Z2152,Z2152⟩,⟨(R u57 Z2950 57),Z6714,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4194 u91 91),Z7673,(R u1 Z814 1)⟩,⟨(R u96 Z1588 96),(R (R Z4889 u14 14) u78 78),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2291 u106 106),Z5679,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3233 u64 64),Z6934,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3586,Z7140,(R u4 Z149 4)⟩,⟨Z1103,Z4488,Z7837,Z1103⟩,⟨(R u53 Z1887 53),(R Z5211 u91 91),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R Z2506 u128 128),Z6102,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u4 Z341 4),Z3789,(R (R (R Z7292 u64 64) u116 116) u128 128),(R u4 Z341 4)⟩,⟨(R u121 Z1279 121),Z4689,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2026,Z5352,Z2026,Z2026⟩,⟨Z2806,Z6498,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4004 u14 14) u78 78),(R Z7499 u116 116),(R u4 Z566 4)⟩,⟨Z1450,(R (R (R Z4810 u14 14) u78 78) u91 91),Z1450,Z1450⟩,⟨Z2210,(R Z5496 u91 91),Z2210,Z2210⟩,⟨(R u57 Z3001 57),(R (R Z6792 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z897,Z4244,(R (R Z7704 u64 64) u128 128),Z897⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5073 u91 91),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2348,Z5745,Z2348,Z2348⟩,⟨Z3341,Z6962,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3427,Z7011,(R u1 Z11 1)⟩,⟨(R Z968 u91 91),Z4302,Z7743,(R Z968 u91 91)⟩,⟨Z1739,Z5112,Z1739,Z1739⟩,⟨(R u15 Z2420 15),Z5800,(R u15 Z2420 15),(R u15 Z2420 15)⟩⟩,⟨⟨(R u68 Z170 68),Z3671,Z7191,(R u68 Z170 68)⟩,⟨Z1151,(R Z4554 u106 106),Z1151,Z1151⟩,⟨Z1949,Z5251,Z1949,Z1949⟩,⟨Z2623,Z6214,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z396 1),Z3862,Z7398,(R u1 Z396 1)⟩,⟨Z1327,(R (R Z4754 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2065,Z5388,Z2065,Z2065⟩,⟨(R u120 (R (R Z2908 u116 116) u118 118) 120),Z6610,(R u120 (R (R Z2908 u116 116) u118 118) 120),(R u120 (R (R Z2908 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4038 u14 14) u78 78),(R (R (R Z7566 u64 64) u116 116) u128 128),(R u15 Z710 15)⟩,⟨Z1507,(R (R Z4847 u14 14) u78 78),Z1507,Z1507⟩,⟨Z2237,Z5552,Z2237,Z2237⟩,⟨(R Z3075 u64 64),(R (R Z6877 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3505,Z7050,(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),(R Z4342 u91 91),Z7779,(R u68 Z1008 68)⟩,⟨Z1799,Z5158,Z1799,Z1799⟩,⟨Z2458,Z5866,Z2458,Z2458⟩⟩,⟨⟨(R u65 Z219 65),Z3713,(R (R Z7226 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1176,(R Z4583 u106 106),Z1176,Z1176⟩,⟨Z1978,Z5283,Z1978,Z1978⟩,⟨Z2680,(R Z6342 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R Z462 u14 14),Z3886,Z7449,(R Z462 u14 14)⟩,⟨Z1347,(R (R (R Z4774 u14 14) u78 78) u106 106),Z1347,Z1347⟩,⟨(R u121 Z2125 121),(R Z5429 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2934 121),Z6677,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z727 15),Z4154,(R (R Z7626 u64 64) u128 128),(R u15 Z727 15)⟩,⟨Z1564,(R (R (R Z4867 u14 14) u78 78) u106 106),Z1564,Z1564⟩,⟨Z2266,Z5661,Z2266,Z2266⟩,⟨(R Z3180 u64 64),Z6909,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3566,Z7119,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1067 117),Z4402,Z7812,(R u117 Z1067 117)⟩,⟨(R u4 Z1834 4),(R Z5193 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2485,Z6042,Z2485,Z2485⟩⟩,⟨⟨(R u15 Z295 15),Z3760,Z7269,(R u15 Z295 15)⟩,⟨(R u120 Z1221 120),Z4656,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2010,(R Z5318 u91 91),Z2010,Z2010⟩,⟨(R u117 Z2744 117),Z6426,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z3986 u14 14) u78 78),(R (R Z7478 u64 64) u128 128),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1415 u32 32),(R (R Z4794 u14 14) u78 78),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2159,(R (R Z5468 u91 91) u106 106),Z2159,Z2159⟩,⟨(R u57 Z2954 57),Z6719,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4206,(R (R Z7681 u64 64) u128 128),(R u65 Z845 65)⟩,⟨(R u96 Z1634 96),(R (R Z4895 u14 14) u78 78),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u109 Z2322 109),Z5701,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3254,Z6940,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3594,Z7145,(R u4 Z153 4)⟩,⟨Z1113,Z4504,(R (R Z7845 u64 64) u128 128),Z1113⟩,⟨(R u117 Z1907 117),(R Z5216 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6126,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u4 Z351 4),Z3803,Z7304,(R u4 Z351 4)⟩,⟨Z1291,Z4702,Z1291,Z1291⟩,⟨Z2030,Z5357,Z2030,Z2030⟩,⟨(R u53 Z2820 53),Z6514,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4009 u14 14) u78 78) u106 106),Z7512,(R u68 Z581 68)⟩,⟨Z1471,(R (R Z4815 u14 14) u78 78),Z1471,Z1471⟩,⟨Z2215,(R Z5502 u91 91),Z2215,Z2215⟩,⟨(R u57 Z3011 57),Z6809,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z908,Z4249,Z7714,Z908⟩,⟨(R u1 Z1663 1),(R Z5078 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2365,(R Z5754 u106 106),Z2365,Z2365⟩,⟨Z3355,Z6977,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3463,(R (R Z7021 u64 64) u128 128),(R u1 Z17 1)⟩,⟨(R u4 Z976 4),Z4310,(R (R Z7758 u64 64) u128 128),(R u4 Z976 4)⟩,⟨Z1761,Z5132,Z1761,Z1761⟩,⟨(R u109 Z2430 109),Z5808,(R u109 Z2430 109),(R u109 Z2430 109)⟩⟩,⟨⟨(R u68 Z174 68),Z3682,Z7196,(R u68 Z174 68)⟩,⟨Z1156,(R Z4565 u106 106),Z1156,Z1156⟩,⟨Z1954,(R Z5258 u106 106),Z1954,Z1954⟩,⟨Z2639,(R Z6226 u116 116),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z418 65),Z3874,Z7414,(R u65 Z418 65)⟩,⟨Z1331,(R (R Z4759 u14 14) u78 78),Z1331,Z1331⟩,⟨(R u120 Z2070 120),Z5402,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z2917 57),Z6638,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z4042 u14 14) u78 78),Z7579,(R u15 Z714 15)⟩,⟨(R u96 Z1527 96),(R (R Z4852 u14 14) u78 78),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2241,Z5567,Z2241,Z2241⟩,⟨(R (R Z3099 u116 116) u128 128),Z6886,(R (R Z3099 u116 116) u128 128),(R (R Z3099 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3534,Z7073,(R u65 Z34 65)⟩,⟨(R u53 Z1027 53),(R Z4350 u91 91),(R (R Z7786 u64 64) u128 128),(R u53 Z1027 53)⟩,⟨Z1813,Z5173,Z1813,Z1813⟩,⟨Z2465,Z5962,Z2465,Z2465⟩⟩,⟨⟨(R Z250 u14 14),Z3721,(R (R Z7247 u64 64) u128 128),(R Z250 u14 14)⟩,⟨Z1180,Z4597,Z1180,Z1180⟩,⟨Z1986,Z5296,Z1986,Z1986⟩,⟨(R Z2692 u56 56),Z6358,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R Z487 u78 78),(R Z3934 u106 106),Z7455,(R Z487 u78 78)⟩,⟨Z1355,(R (R Z4779 u14 14) u78 78),Z1355,Z1355⟩,⟨Z2138,(R Z5445 u91 91),Z2138,Z2138⟩,⟨(R u121 Z2942 121),(R (R Z6685 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z731 15),Z4178,(R (R Z7651 u64 64) u128 128),(R u15 Z731 15)⟩,⟨Z1568,(R (R Z4873 u14 14) u78 78),Z1568,Z1568⟩,⟨Z2274,(R Z5666 u106 106),Z2274,Z2274⟩,⟨(R Z3184 u64 64),(R (R Z6916 u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3574,(R (R Z7127 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1082,Z4418,(R (R Z7822 u64 64) u128 128),Z1082⟩,⟨(R u68 Z1848 68),(R Z5198 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2493,Z6081,Z2493,Z2493⟩⟩,⟨⟨(R Z329 u79 79),Z3776,(R (R Z7277 u64 64) u128 128),(R Z329 u79 79)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z4667,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2014,(R Z5325 u91 91),Z2014,Z2014⟩,⟨(R u117 Z2751 117),(R Z6442 u116 116),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z3991 u14 14) u78 78) u91 91),Z7483,(R u4 Z551 4)⟩,⟨(R u96 Z1431 96),(R (R (R Z4799 u14 14) u78 78) u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2189,(R Z5475 u91 91),Z2189,Z2189⟩,⟨(R u121 Z2974 121),(R (R Z6747 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z864,(R Z4216 u106 106),Z7688,Z864⟩,⟨(R u96 Z1640 96),(R (R Z4902 u14 14) u78 78),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u109 Z2332 109),(R Z5715 u106 106),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6946,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3613,Z7164,(R u4 Z158 4)⟩,⟨(R Z1124 u118 118),Z4509,(R (R (R Z7851 u64 64) u116 116) u128 128),(R Z1124 u118 118)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5221 u91 91),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6150,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z365 68),Z3830,(R (R Z7342 u64 64) u128 128),(R u68 Z365 68)⟩,⟨Z1300,Z4708,Z1300,Z1300⟩,⟨Z2035,Z5366,Z2035,Z2035⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6546,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4015 u14 14) u78 78),Z7522,(R u68 Z589 68)⟩,⟨Z1476,(R (R Z4820 u14 14) u78 78),Z1476,Z1476⟩,⟨Z2221,Z5521,Z2221,Z2221⟩,⟨(R u57 Z3015 57),(R (R Z6838 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z915,Z4266,(R (R Z7722 u64 64) u128 128),Z915⟩,⟨(R u65 Z1692 65),Z5083,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u109 Z2382 109),(R Z5759 u106 106),(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3375,Z6992,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3471,(R (R Z7030 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u4 Z984 4),(R Z4321 u91 91),Z7763,(R u4 Z984 4)⟩,⟨Z1765,Z5142,Z1765,Z1765⟩,⟨(R u109 Z2438 109),Z5816,(R u109 Z2438 109),(R u109 Z2438 109)⟩⟩,⟨⟨(R u65 Z202 65),Z3690,(R (R Z7201 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1163,(R Z4570 u106 106),Z1163,Z1163⟩,⟨Z1965,Z5266,Z1965,Z1965⟩,⟨(R Z2661 u116 116),Z6298,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u65 Z427 65),Z3878,Z7431,(R u65 Z427 65)⟩,⟨Z1336,(R (R Z4765 u14 14) u78 78),Z1336,Z1336⟩,⟨(R u120 Z2076 120),Z5417,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z2922 57),Z6654,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z4047 u14 14) u78 78),Z7588,(R u15 Z718 15)⟩,⟨Z1533,(R (R Z4857 u14 14) u78 78),Z1533,Z1533⟩,⟨Z2248,Z5575,Z2248,Z2248⟩,⟨(R (R Z3103 u116 116) u128 128),Z6897,(R (R Z3103 u116 116) u128 128),(R (R Z3103 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3540,Z7086,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1039 53),(R Z4362 u91 91),(R (R Z7793 u64 64) u128 128),(R u53 Z1039 53)⟩,⟨Z1817,Z5178,Z1817,Z1817⟩,⟨(R Z2475 u64 64),Z5994,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨Z270,Z3726,(R (R Z7256 u64 64) u128 128),Z270⟩,⟨(R Z1203 u32 32),Z4604,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2000,Z5302,Z2000,Z2000⟩,⟨(R u53 Z2725 53),Z6381,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z3977 u14 14) u78 78),(R Z7459 u116 116),(R (R Z492 u78 78) u106 106)⟩,⟨Z1366,(R (R (R Z4784 u14 14) u78 78) u91 91),Z1366,Z1366⟩,⟨Z2145,(R (R Z5454 u91 91) u106 106),Z2145,Z2145⟩,⟨Z2946,(R (R Z6698 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u96 Z803 96),Z4186,(R (R Z7659 u64 64) u128 128),(R u96 Z803 96)⟩,⟨(R u15 Z1572 15),(R (R Z4884 u14 14) u78 78),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2285,(R Z5671 u106 106),Z2285,Z2285⟩,⟨(R (R (R Z3208 u118 118) u125 125) u128 128),Z6929,(R (R (R Z3208 u118 118) u125 125) u128 128),(R (R (R Z3208 u118 118) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3579,Z7133,(R u4 Z145 4)⟩,⟨Z1093,Z4472,(R (R Z7831 u64 64) u128 128),Z1093⟩,⟨(R u68 Z1859 68),Z5206,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2502,(R Z6094 u116 116),Z2502,Z2502⟩⟩,⟨⟨Z334,Z3783,(R (R Z7286 u64 64) u128 128),Z334⟩,⟨(R u57 Z1248 57),Z4683,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2022,Z5331,Z2022,Z2022⟩,⟨(R u53 Z2760 53),Z6474,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z3995 u14 14) u78 78),Z7490,(R u4 Z560 4)⟩,⟨(R u96 Z1438 96),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2198,(R Z5491 u91 91),Z2198,Z2198⟩,⟨(R u121 Z2981 121),(R (R Z6763 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z887,Z4230,(R (R Z7696 u64 64) u128 128),Z887⟩,⟨(R u96 Z1649 96),(R Z5063 u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R u109 Z2344 109) u125 125),Z5736,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3331,Z6951,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3637,(R (R (R Z7172 u64 64) u116 116) u128 128),(R u68 Z162 68)⟩,⟨(R Z1128 u118 118),Z4532,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1931,Z5228,Z1931,Z1931⟩,⟨Z2582,Z6174,Z2582,Z2582⟩⟩,⟨⟨(R u68 Z372 68),Z3839,Z7367,(R u68 Z372 68)⟩,⟨Z1310,Z4727,Z1310,Z1310⟩,⟨(R Z2053 u56 56),(R Z5373 u106 106),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u117 Z2844 117),(R (R Z6567 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z624 u14 14) u45 45),(R (R Z4023 u14 14) u78 78),Z7536,(R (R Z624 u14 14) u45 45)⟩,⟨Z1487,(R (R Z4825 u14 14) u78 78),Z1487,Z1487⟩,⟨Z2226,Z5531,Z2226,Z2226⟩,⟨(R u121 Z3036 121),(R Z6854 u116 116),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z924,(R Z4275 u106 106),(R (R Z7729 u64 64) u128 128),Z924⟩,⟨Z1706,(R Z5088 u91 91),Z1706,Z1706⟩,⟨Z2406,(R Z5777 u106 106),Z2406,Z2406⟩,⟨Z3412,(R (R Z7000 u64 64) u128 128),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3420,Z7006,(R u1 Z8 1)⟩,⟨(R Z964 u91 91),Z4291,Z7738,(R Z964 u91 91)⟩,⟨Z1735,Z5106,Z1735,Z1735⟩,⟨(R u15 Z2411 15),(R Z5787 u106 106),(R u15 Z2411 15),(R u15 Z2411 15)⟩⟩,⟨⟨(R u68 Z167 68),Z3647,Z7184,(R u68 Z167 68)⟩,⟨Z1137,Z4548,Z1137,Z1137⟩,⟨Z1945,Z5247,Z1945,Z1945⟩,⟨(R (R Z2609 u116 116) u118 118),Z6206,(R (R Z2609 u116 116) u118 118),(R (R Z2609 u116 116) u118 118)⟩⟩,⟨⟨Z387,Z3859,Z7392,Z387⟩,⟨Z1319,(R (R Z4751 u14 14) u78 78),Z1319,Z1319⟩,⟨Z2061,Z5384,Z2061,Z2061⟩,⟨(R u120 Z2895 120),(R (R Z6597 u64 64) u128 128),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4031 u14 14) u78 78),(R (R Z7560 u64 64) u128 128),(R u15 Z707 15)⟩,⟨(R Z1499 u125 125),(R (R Z4843 u14 14) u78 78),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2234,Z5541,Z2234,Z2234⟩,⟨Z3072,(R (R Z6868 u64 64) u128 128),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3493,Z7038,(R u65 Z27 65)⟩,⟨(R u68 Z999 68),(R (R Z4329 u91 91) u106 106),Z7773,(R u68 Z999 68)⟩,⟨Z1790,(R Z5152 u106 106),Z1790,Z1790⟩,⟨Z2454,Z5855,Z2454,Z2454⟩⟩,⟨⟨(R u65 Z213 65),Z3707,(R (R Z7214 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1172,(R Z4580 u106 106),Z1172,Z1172⟩,⟨(R Z1975 u118 118),(R Z5275 u106 106),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2669,Z6330,Z2669,Z2669⟩⟩,⟨⟨Z440,Z3883,Z7441,Z440⟩,⟨Z1343,(R (R Z4770 u14 14) u78 78),Z1343,Z1343⟩,⟨(R u57 Z2093 57),(R Z5424 u91 91),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2930 121),(R (R Z6670 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z723 15),Z4134,(R Z7603 u116 116),(R u15 Z723 15)⟩,⟨Z1544,(R (R (R Z4863 u14 14) u78 78) u106 106),Z1544,Z1544⟩,⟨Z2258,Z5654,Z2258,Z2258⟩,⟨Z3158,Z6903,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3548,(R (R Z7106 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1062 117),Z4393,Z7805,(R u117 Z1062 117)⟩,⟨(R u4 Z1828 4),Z5186,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2481,Z6018,Z2481,Z2481⟩⟩,⟨⟨(R Z280 u78 78),Z3756,Z7262,(R Z280 u78 78)⟩,⟨(R u120 Z1212 120),Z4651,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2005,(R Z5315 u91 91),Z2005,Z2005⟩,⟨(R u53 Z2735 53),Z6406,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z3982 u14 14) u78 78),Z7474,(R (R Z540 u79 79) u91 91)⟩,⟨Z1404,(R (R Z4790 u14 14) u78 78),Z1404,Z1404⟩,⟨Z2154,(R (R Z5464 u91 91) u106 106),Z2154,Z2154⟩,⟨(R u57 Z2951 57),Z6716,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z833,Z4197,Z7675,Z833⟩,⟨Z1594,(R (R Z4891 u14 14) u78 78),Z1594,Z1594⟩,⟨(R Z2292 u106 106),Z5687,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3234 u64 64),Z6936,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3589,Z7142,(R u4 Z150 4)⟩,⟨Z1105,Z4492,(R (R Z7839 u64 64) u128 128),Z1105⟩,⟨(R Z1893 u45 45),(R (R Z5212 u91 91) u106 106),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6110,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u4 Z345 4),Z3797,Z7296,(R u4 Z345 4)⟩,⟨(R u121 Z1280 121),Z4690,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2027,(R Z5353 u106 106),Z2027,Z2027⟩,⟨(R u53 Z2817 53),Z6501,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4005 u14 14) u78 78),(R (R Z7500 u64 64) u128 128),(R u68 Z574 68)⟩,⟨Z1452,(R (R (R Z4811 u14 14) u78 78) u91 91),Z1452,Z1452⟩,⟨Z2212,(R Z5498 u91 91),Z2212,Z2212⟩,⟨(R u57 Z3002 57),Z6793,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z899,Z4245,Z7707,Z899⟩,⟨(R (R u96 Z1657 96) u128 128),Z5074,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2359,Z5746,Z2359,Z2359⟩,⟨Z3351,Z6964,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3428,Z7013,(R u1 Z12 1)⟩,⟨(R Z969 u91 91),Z4303,Z7744,(R Z969 u91 91)⟩,⟨Z1744,Z5113,Z1744,Z1744⟩,⟨(R u15 Z2421 15),Z5801,(R u15 Z2421 15),(R u15 Z2421 15)⟩⟩,⟨⟨(R u68 Z171 68),Z3675,Z7192,(R u68 Z171 68)⟩,⟨Z1153,(R Z4556 u106 106),Z1153,Z1153⟩,⟨Z1950,Z5252,Z1950,Z1950⟩,⟨Z2634,Z6215,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z398 1),Z3866,Z7402,(R u1 Z398 1)⟩,⟨Z1328,(R (R Z4756 u14 14) u78 78),Z1328,Z1328⟩,⟨(R u120 Z2066 120),Z5397,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R (R u120 (R Z2909 u118 118) 120) u128 128),(R (R Z6626 u64 64) u128 128),(R (R u120 (R Z2909 u118 118) 120) u128 128),(R (R u120 (R Z2909 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4039 u14 14) u78 78),Z7569,(R u15 Z711 15)⟩,⟨Z1509,(R (R Z4848 u14 14) u78 78),Z1509,Z1509⟩,⟨Z2238,Z5553,Z2238,Z2238⟩,⟨(R Z3078 u64 64),Z6878,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3527,(R (R Z7052 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u68 Z1010 68),(R Z4344 u91 91),(R (R Z7781 u64 64) u128 128),(R u68 Z1010 68)⟩,⟨Z1802,Z5162,Z1802,Z1802⟩,⟨Z2459,Z5868,Z2459,Z2459⟩⟩,⟨⟨Z225,Z3716,(R (R Z7237 u64 64) u128 128),Z225⟩,⟨Z1177,(R Z4584 u106 106),Z1177,Z1177⟩,⟨Z1982,Z5292,Z1982,Z1982⟩,⟨Z2681,(R (R Z6345 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨Z464,(R (R Z3894 u14 14) u78 78),Z7450,Z464⟩,⟨Z1349,(R (R Z4775 u14 14) u78 78),Z1349,Z1349⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5430 u91 91),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2936 121),Z6678,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z728 15),Z4164,(R (R Z7629 u64 64) u128 128),(R u15 Z728 15)⟩,⟨(R u15 Z1565 15),(R (R Z4869 u14 14) u78 78),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2267,Z5662,Z2267,Z2267⟩,⟨(R Z3181 u64 64),Z6911,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3568,Z7120,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1069 117),Z4410,(R (R Z7814 u64 64) u128 128),(R u117 Z1069 117)⟩,⟨(R u4 Z1836 4),Z5194,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2487,Z6046,Z2487,Z2487⟩⟩,⟨⟨(R u15 Z301 15),Z3762,(R (R Z7271 u64 64) u128 128),(R u15 Z301 15)⟩,⟨(R u96 Z1222 96),Z4662,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2011,(R Z5320 u91 91),Z2011,Z2011⟩,⟨(R u117 Z2745 117),Z6429,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z3987 u14 14) u78 78),Z7479,(R (R Z545 u79 79) u91 91)⟩,⟨Z1418,(R (R Z4796 u14 14) u78 78),Z1418,Z1418⟩,⟨Z2160,(R (R Z5470 u91 91) u106 106),Z2160,Z2160⟩,⟨(R u57 Z2955 57),Z6728,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4210,(R (R Z7684 u64 64) u128 128),(R u65 Z849 65)⟩,⟨(R u96 Z1635 96),(R (R Z4896 u14 14) u78 78),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u109 Z2325 109),Z5707,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6942,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3596,(R Z7150 u116 116),(R u4 Z154 4)⟩,⟨Z1114,Z4505,(R (R Z7847 u64 64) u128 128),Z1114⟩,⟨(R u117 Z1909 117),(R Z5217 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6130,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u4 Z352 4),Z3806,(R (R Z7306 u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1294,Z4704,Z1294,Z1294⟩,⟨Z2031,Z5358,Z2031,Z2031⟩,⟨(R u53 Z2821 53),(R Z6526 u116 116),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4010 u14 14) u78 78) u106 106),Z7513,(R u68 Z583 68)⟩,⟨Z1472,(R (R (R Z4816 u14 14) u78 78) u106 106),Z1472,Z1472⟩,⟨Z2216,(R Z5506 u91 91),Z2216,Z2216⟩,⟨(R u57 Z3012 57),Z6810,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z911,Z4250,(R (R Z7717 u64 64) u128 128),Z911⟩,⟨(R u1 Z1666 1),Z5079,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2370 u14 14) u45 45),(R Z5755 u106 106),(R (R Z2370 u14 14) u45 45),(R (R Z2370 u14 14) u45 45)⟩,⟨Z3357,(R (R Z6981 u64 64) u128 128),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3465,(R (R Z7026 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u4 Z978 4),Z4312,Z7759,(R u4 Z978 4)⟩,⟨(R Z1762 u106 106),Z5136,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2432,Z5809,Z2432,Z2432⟩⟩,⟨⟨(R u1 Z176 1),Z3683,Z7197,(R u1 Z176 1)⟩,⟨Z1158,(R Z4566 u106 106),Z1158,Z1158⟩,⟨Z1957,Z5261,Z1957,Z1957⟩,⟨Z2658,(R (R Z6229 u64 64) u128 128),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z421 65),Z3875,(R (R Z7422 u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1332,(R (R Z4761 u14 14) u78 78),Z1332,Z1332⟩,⟨Z2071,Z5406,Z2071,Z2071⟩,⟨(R u57 Z2918 57),Z6642,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u15 Z715 15),(R (R Z4044 u14 14) u78 78),Z7580,(R u15 Z715 15)⟩,⟨(R u96 Z1528 96),(R (R Z4853 u14 14) u78 78),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2242,Z5569,Z2242,Z2242⟩,⟨(R (R Z3100 u116 116) u128 128),Z6887,(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3536,Z7077,Z35⟩,⟨(R u53 Z1032 53),(R Z4352 u91 91),Z7788,(R u53 Z1032 53)⟩,⟨Z1814,Z5175,Z1814,Z1814⟩,⟨Z2467,Z5966,Z2467,Z2467⟩⟩,⟨⟨Z251,Z3722,Z7248,Z251⟩,⟨Z1181,Z4599,Z1181,Z1181⟩,⟨Z1990,Z5297,Z1990,Z1990⟩,⟨(R u53 Z2721 53),Z6362,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z3935 u106 106),Z7456,(R (R Z488 u78 78) u106 106)⟩,⟨Z1358,(R (R Z4781 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2140,(R Z5448 u91 91),Z2140,Z2140⟩,⟨(R u121 Z2943 121),(R (R Z6686 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z758,Z4181,Z7652,Z758⟩,⟨(R u15 Z1569 15),(R (R Z4874 u14 14) u78 78),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2275,(R Z5667 u106 106),Z2275,Z2275⟩,⟨Z3203,Z6917,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3575,Z7128,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1087,Z4420,Z7823,Z1087⟩,⟨(R u68 Z1851 68),Z5199,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2495,Z6082,Z2495,Z2495⟩⟩,⟨⟨Z330,Z3778,(R (R Z7282 u64 64) u128 128),Z330⟩,⟨Z1235,Z4668,Z1235,Z1235⟩,⟨Z2016,(R Z5326 u91 91),Z2016,Z2016⟩,⟨(R (R (R u117 Z2752 117) u118 118) u125 125),(R (R Z6446 u64 64) u128 128),(R (R (R u117 Z2752 117) u118 118) u125 125),(R (R (R u117 Z2752 117) u118 118) u125 125)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z3992 u14 14) u78 78) u91 91),(R (R Z7485 u64 64) u128 128),(R u4 Z554 4)⟩,⟨(R u96 Z1432 96),(R (R (R Z4801 u14 14) u78 78) u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2193,(R Z5478 u91 91),Z2193,Z2193⟩,⟨(R u121 Z2976 121),Z6749,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z879,Z4217,Z7689,Z879⟩,⟨(R u96 Z1643 96),(R (R Z4903 u14 14) u78 78),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u109 Z2334 109),Z5718,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨(R Z3263 u125 125),Z6948,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3620,(R (R Z7166 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R Z1125 u118 118),Z4510,(R (R (R Z7852 u64 64) u116 116) u128 128),(R Z1125 u118 118)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5224,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2560,Z6154,Z2560,Z2560⟩⟩,⟨⟨(R u68 Z366 68),Z3833,Z7350,(R u68 Z366 68)⟩,⟨Z1302,Z4721,Z1302,Z1302⟩,⟨Z2039,Z5368,Z2039,Z2039⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6554,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4016 u14 14) u78 78),Z7527,(R u68 Z590 68)⟩,⟨Z1478,(R (R Z4821 u14 14) u78 78),Z1478,Z1478⟩,⟨Z2222,Z5523,Z2222,Z2222⟩,⟨(R u121 Z3026 121),(R (R Z6847 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z916,Z4268,Z7723,Z916⟩,⟨(R u65 Z1694 65),Z5085,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2388,(R Z5769 u106 106),Z2388,Z2388⟩,⟨Z3376,Z6996,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3472,Z7031,(R u65 Z23 65)⟩,⟨(R u4 Z986 4),(R Z4322 u91 91),(R (R Z7765 u64 64) u128 128),(R u4 Z986 4)⟩,⟨Z1773,Z5146,Z1773,Z1773⟩,⟨(R u109 Z2439 109),Z5838,(R u109 Z2439 109),(R u109 Z2439 109)⟩⟩,⟨⟨(R u65 Z206 65),Z3691,Z7202,(R u65 Z206 65)⟩,⟨Z1164,(R Z4572 u106 106),Z1164,Z1164⟩,⟨Z1968,(R Z5268 u106 106),Z1968,Z1968⟩,⟨(R Z2662 u116 116),Z6302,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u65 Z428 65),Z3879,(R (R Z7433 u64 64) u128 128),(R u65 Z428 65)⟩,⟨Z1337,(R (R Z4766 u14 14) u78 78),Z1337,Z1337⟩,⟨Z2078,(R Z5419 u91 91),Z2078,Z2078⟩,⟨(R u57 Z2926 57),Z6658,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4048 u14 14) u78 78),(R (R Z7596 u64 64) u128 128),(R u15 Z719 15)⟩,⟨Z1535,(R (R Z4858 u14 14) u78 78),Z1535,Z1535⟩,⟨Z2250,Z5576,Z2250,Z2250⟩,⟨(R (R Z3104 u116 116) u128 128),Z6898,(R (R Z3104 u116 116) u128 128),(R (R Z3104 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3543,(R (R Z7094 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1053 117),(R Z4366 u91 91),(R Z7794 u116 116),(R u117 Z1053 117)⟩,⟨Z1818,Z5181,Z1818,Z1818⟩,⟨(R Z2477 u64 64),Z5998,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R Z275 u78 78),Z3727,Z7257,(R Z275 u78 78)⟩,⟨(R Z1205 u56 56),Z4613,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2001,Z5305,Z2001,Z2001⟩,⟨(R u53 Z2726 53),Z6382,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z493,(R (R Z3978 u14 14) u78 78),(R (R Z7460 u64 64) u128 128),Z493⟩,⟨Z1367,(R (R Z4785 u14 14) u78 78),Z1367,Z1367⟩,⟨Z2147,(R Z5457 u91 91),Z2147,Z2147⟩,⟨(R u57 Z2947 57),(R (R Z6705 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u96 Z804 96),Z4188,(R (R Z7666 u64 64) u128 128),(R u96 Z804 96)⟩,⟨(R u15 Z1573 15),(R (R Z4886 u14 14) u78 78),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2287,Z5673,Z2287,Z2287⟩,⟨(R (R Z3209 u118 118) u125 125),(R (R Z6931 u64 64) u128 128),(R (R Z3209 u118 118) u125 125),(R (R Z3209 u118 118) u125 125)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3582,Z7134,(R u4 Z146 4)⟩,⟨Z1098,(R Z4474 u106 106),Z7833,Z1098⟩,⟨(R u68 Z1862 68),Z5207,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2503 u128 128),(R (R Z6097 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u4 Z335 4),Z3784,Z7287,(R u4 Z335 4)⟩,⟨(R u121 Z1268 121),Z4685,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2023,Z5333,Z2023,Z2023⟩,⟨(R u53 Z2761 53),Z6478,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z3996 u14 14) u78 78),Z7491,(R u4 Z561 4)⟩,⟨(R u96 Z1439 96),(R (R (R Z4806 u14 14) u78 78) u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2204,(R Z5492 u91 91),Z2204,Z2204⟩,⟨(R Z2998 u106 106),Z6779,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z888,Z4232,Z7697,Z888⟩,⟨(R u96 Z1653 96),Z5066,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R u109 Z2345 109) u125 125),Z5737,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3335,Z6952,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3639,Z7173,(R u68 Z163 68)⟩,⟨Z1129,Z4543,Z1129,Z1129⟩,⟨Z1935,Z5229,Z1935,Z1935⟩,⟨Z2585,Z6178,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z373 68),Z3840,(R (R Z7369 u64 64) u128 128),(R u68 Z373 68)⟩,⟨Z1311,Z4728,Z1311,Z1311⟩,⟨(R Z2055 u56 56),(R Z5375 u106 106),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u117 Z2845 117),Z6578,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4024 u14 14) u78 78),(R Z7537 u116 116),(R u109 Z644 109)⟩,⟨(R Z1495 u125 125),(R (R Z4838 u14 14) u78 78),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2228,(R Z5532 u106 106),Z2228,Z2228⟩,⟨(R u121 Z3037 121),(R (R Z6855 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z935,Z4278,(R (R Z7731 u64 64) u128 128),Z935⟩,⟨Z1712,(R Z5099 u91 91),Z1712,Z1712⟩,⟨Z2407,(R Z5778 u106 106),Z2407,Z2407⟩,⟨Z3413,Z7001,Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3422,(R Z7007 u116 116),(R u1 Z9 1)⟩,⟨Z966,Z4294,(R Z7739 u116 116),Z966⟩,⟨Z1736,Z5108,Z1736,Z1736⟩,⟨Z2418,Z5796,Z2418,Z2418⟩⟩,⟨⟨(R u68 Z168 68),Z3651,Z7185,(R u68 Z168 68)⟩,⟨Z1146,Z4549,Z1146,Z1146⟩,⟨Z1946,(R Z5248 u106 106),Z1946,Z1946⟩,⟨(R Z2611 u118 118),Z6210,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u1 Z389 1),Z3860,(R (R Z7394 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1325,(R (R Z4752 u14 14) u78 78),Z1325,Z1325⟩,⟨(R u120 Z2062 120),Z5385,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R u120 (R (R Z2906 u116 116) u118 118) 120) u128 128),(R (R Z6598 u64 64) u128 128),(R (R u120 (R (R Z2906 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2906 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4032 u14 14) u78 78),(R (R Z7563 u64 64) u128 128),(R u15 Z708 15)⟩,⟨Z1500,(R (R Z4844 u14 14) u78 78),Z1500,Z1500⟩,⟨Z2235,(R Z5544 u106 106),Z2235,Z2235⟩,⟨(R Z3073 u64 64),Z6871,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3495,Z7040,(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),(R (R Z4330 u91 91) u106 106),(R Z7774 u116 116),(R u68 Z1002 68)⟩,⟨Z1796,(R Z5154 u106 106),Z1796,Z1796⟩,⟨Z2455,Z5861,Z2455,Z2455⟩⟩,⟨⟨(R u65 Z214 65),Z3708,Z7215,(R u65 Z214 65)⟩,⟨Z1174,(R Z4581 u106 106),Z1174,Z1174⟩,⟨(R Z1976 u118 118),Z5278,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2674,Z6334,Z2674,Z2674⟩⟩,⟨⟨Z456,Z3884,(R (R Z7443 u64 64) u128 128),Z456⟩,⟨Z1344,(R (R Z4772 u14 14) u78 78),Z1344,Z1344⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5425 u91 91),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2932 121),Z6673,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z724 15),Z4146,(R (R Z7604 u64 64) u128 128),(R u15 Z724 15)⟩,⟨(R Z1551 u78 78),(R (R (R Z4865 u14 14) u78 78) u106 106),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2259,Z5657,Z2259,Z2259⟩,⟨Z3178,Z6907,Z3178,Z3178⟩⟩⟩,⟨⟨⟨Z88,Z3550,(R (R Z7117 u64 64) u128 128),Z88⟩,⟨(R u117 Z1064 117),Z4398,(R (R Z7807 u64 64) u128 128),(R u117 Z1064 117)⟩,⟨(R u4 Z1831 4),Z5191,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2482,(R Z6022 u116 116),Z2482,Z2482⟩⟩,⟨⟨Z281,Z3758,(R (R Z7264 u64 64) u128 128),Z281⟩,⟨(R u120 (R u96 Z1217 96) 120),Z4652,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2007,(R Z5316 u91 91),Z2007,Z2007⟩,⟨(R u53 Z2736 53),Z6418,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z3984 u14 14) u78 78),Z7475,(R Z541 u79 79)⟩,⟨Z1409,(R (R Z4792 u14 14) u78 78),Z1409,Z1409⟩,⟨Z2155,(R (R Z5466 u91 91) u106 106),Z2155,Z2155⟩,⟨(R u57 Z2952 57),Z6717,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4198,(R (R Z7677 u64 64) u128 128),(R u65 Z840 65)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z4892 u14 14) u78 78),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2293,Z5691,Z2293,Z2293⟩,⟨(R Z3235 u64 64),Z6937,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3591,(R Z7143 u116 116),(R u4 Z151 4)⟩,⟨Z1108,Z4494,(R (R Z7841 u64 64) u128 128),Z1108⟩,⟨(R u117 Z1900 117),(R Z5213 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6114,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u4 Z346 4),Z3799,Z7298,(R u4 Z346 4)⟩,⟨(R Z1282 u91 91),Z4692,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2028,Z5354,Z2028,Z2028⟩,⟨(R u53 Z2818 53),Z6510,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4007 u14 14) u78 78),Z7503,(R u68 Z577 68)⟩,⟨Z1469,(R (R (R Z4812 u14 14) u78 78) u91 91),Z1469,Z1469⟩,⟨Z2213,(R Z5500 u91 91),Z2213,Z2213⟩,⟨(R u57 Z3003 57),Z6797,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z901,Z4246,Z7708,Z901⟩,⟨(R (R u96 Z1658 96) u128 128),Z5076,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2360,Z5750,Z2360,Z2360⟩,⟨Z3352,Z6967,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3446,(R (R Z7015 u64 64) u128 128),(R u1 Z13 1)⟩,⟨Z970,Z4305,(R (R Z7747 u64 64) u128 128),Z970⟩,⟨Z1750,Z5114,Z1750,Z1750⟩,⟨(R u109 Z2428 109),Z5802,(R u109 Z2428 109),(R u109 Z2428 109)⟩⟩,⟨⟨(R u68 Z172 68),Z3677,Z7193,(R u68 Z172 68)⟩,⟨Z1154,(R Z4562 u106 106),Z1154,Z1154⟩,⟨Z1951,Z5253,Z1951,Z1951⟩,⟨Z2635,Z6218,Z2635,Z2635⟩⟩,⟨⟨(R u1 Z402 1),Z3868,Z7408,(R u1 Z402 1)⟩,⟨Z1329,(R (R Z4757 u14 14) u78 78),Z1329,Z1329⟩,⟨Z2067,Z5398,Z2067,Z2067⟩,⟨(R (R u120 (R (R Z2911 u116 116) u118 118) 120) u128 128),Z6630,(R (R u120 (R (R Z2911 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2911 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z4040 u14 14) u78 78),(R Z7576 u116 116),(R u15 Z712 15)⟩,⟨Z1518,(R (R (R Z4849 u14 14) u78 78) u106 106),Z1518,Z1518⟩,⟨Z2239,Z5557,Z2239,Z2239⟩,⟨Z3088,(R (R Z6882 u64 64) u128 128),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3530,(R (R Z7067 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),(R Z4345 u91 91),Z7782,(R u68 Z1013 68)⟩,⟨Z1805,Z5163,Z1805,Z1805⟩,⟨Z2461,Z5954,Z2461,Z2461⟩⟩,⟨⟨Z228,Z3718,Z7243,Z228⟩,⟨Z1178,(R Z4585 u106 106),Z1178,Z1178⟩,⟨Z1984,Z5293,Z1984,Z1984⟩,⟨Z2690,(R (R Z6346 u64 64) u128 128),Z2690,Z2690⟩⟩,⟨⟨(R Z466 u14 14),(R Z3914 u91 91),(R (R Z7452 u64 64) u128 128),(R Z466 u14 14)⟩,⟨Z1352,(R (R Z4777 u14 14) u78 78),Z1352,Z1352⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5443 u91 91),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z2937 121),Z6679,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z729 15),Z4166,(R (R Z7631 u64 64) u128 128),(R u15 Z729 15)⟩,⟨Z1566,(R (R Z4870 u14 14) u78 78),Z1566,Z1566⟩,⟨Z2268,(R Z5663 u106 106),Z2268,Z2268⟩,⟨(R Z3182 u64 64),Z6913,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3570,Z7123,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1070,Z4414,(R (R Z7816 u64 64) u128 128),Z1070⟩,⟨(R u4 Z1837 4),Z5196,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2489,Z6074,Z2489,Z2489⟩⟩,⟨⟨Z323,Z3763,Z7274,Z323⟩,⟨(R u120 (R u96 Z1223 96) 120),Z4665,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2012,(R Z5322 u91 91),Z2012,Z2012⟩,⟨(R u117 Z2747 117),Z6430,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z546,(R (R Z3988 u14 14) u78 78),Z7480,Z546⟩,⟨(R Z1419 u32 32),(R (R Z4797 u14 14) u78 78),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2161,(R (R Z5471 u91 91) u106 106),Z2161,Z2161⟩,⟨(R u57 Z2956 57),(R (R Z6730 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4213 u106 106),(R (R Z7686 u64 64) u128 128),(R u65 Z851 65)⟩,⟨(R u96 Z1637 96),(R (R Z4897 u14 14) u78 78),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u109 Z2328 109),(R Z5708 u106 106),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6943,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3601,(R (R Z7151 u64 64) u128 128),(R u4 Z156 4)⟩,⟨Z1116,Z4506,(R (R (R Z7848 u64 64) u116 116) u128 128),Z1116⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5219 u91 91),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6142,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z353 4),Z3808,(R (R Z7319 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1296,Z4706,Z1296,Z1296⟩,⟨Z2032,Z5361,Z2032,Z2032⟩,⟨(R u53 Z2822 53),(R (R Z6529 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4012 u14 14) u78 78) u106 106),Z7518,(R u68 Z586 68)⟩,⟨Z1473,(R (R Z4817 u14 14) u78 78),Z1473,Z1473⟩,⟨Z2219,(R Z5507 u91 91),Z2219,Z2219⟩,⟨(R u57 Z3013 57),(R Z6816 u116 116),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z913,(R Z4254 u91 91),Z7718,Z913⟩,⟨(R u1 Z1672 1),Z5081,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u109 Z2376 109),(R Z5756 u106 106),(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3359,Z6987,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3467,Z7027,(R u65 Z20 65)⟩,⟨(R u4 Z980 4),(R Z4314 u91 91),Z7760,(R u4 Z980 4)⟩,⟨(R Z1763 u106 106),(R Z5138 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2433,Z5810,Z2433,Z2433⟩⟩,⟨⟨(R u1 Z180 1),Z3684,Z7198,(R u1 Z180 1)⟩,⟨Z1160,(R Z4567 u106 106),Z1160,Z1160⟩,⟨Z1961,Z5262,Z1961,Z1961⟩,⟨Z2659,(R (R Z6230 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z422 65),Z3876,Z7428,(R u65 Z422 65)⟩,⟨Z1334,(R (R Z4762 u14 14) u78 78),Z1334,Z1334⟩,⟨(R u120 Z2072 120),Z5410,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2920 57),(R Z6646 u116 116),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4045 u14 14) u78 78),(R Z7586 u116 116),(R u15 Z716 15)⟩,⟨(R u96 Z1530 96),(R (R Z4854 u14 14) u78 78),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2243,Z5570,Z2243,Z2243⟩,⟨(R Z3101 u128 128),Z6888,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3538,Z7079,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1036 53),(R Z4358 u91 91),(R Z7789 u116 116),(R u53 Z1036 53)⟩,⟨Z1815,Z5176,Z1815,Z1815⟩,⟨Z2469,Z5974,Z2469,Z2469⟩⟩,⟨⟨(R Z254 u14 14),Z3724,Z7253,(R Z254 u14 14)⟩,⟨Z1182,Z4600,Z1182,Z1182⟩,⟨Z1995,Z5298,Z1995,Z1995⟩,⟨(R u53 Z2722 53),Z6374,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3966,Z7457,(R Z490 u106 106)⟩,⟨Z1363,(R (R Z4782 u14 14) u78 78),Z1363,Z1363⟩,⟨Z2141,(R Z5452 u91 91),Z2141,Z2141⟩,⟨(R u121 Z2944 121),(R Z6694 u116 116),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z767 15),Z4182,Z7657,(R u15 Z767 15)⟩,⟨(R u15 Z1570 15),(R (R Z4875 u14 14) u78 78),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2276,(R Z5669 u106 106),Z2276,Z2276⟩,⟨(R (R (R Z3205 u118 118) u125 125) u128 128),Z6923,(R (R (R Z3205 u118 118) u125 125) u128 128),(R (R (R Z3205 u118 118) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3577,Z7129,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1088,Z4469,Z7827,Z1088⟩,⟨(R u68 Z1853 68),Z5201,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2498,Z6085,Z2498,Z2498⟩⟩,⟨⟨(R Z332 u79 79),Z3780,Z7283,(R Z332 u79 79)⟩,⟨(R u57 Z1239 57),Z4674,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2018,Z5329,Z2018,Z2018⟩,⟨(R u53 Z2758 53),Z6462,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z3993 u14 14) u78 78),(R (R Z7487 u64 64) u128 128),(R u4 Z555 4)⟩,⟨(R u96 Z1433 96),(R (R (R Z4802 u14 14) u78 78) u91 91),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2194,(R Z5479 u91 91),Z2194,Z2194⟩,⟨(R u121 Z2977 121),Z6751,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z882,Z4226,Z7692,Z882⟩,⟨(R u96 Z1644 96),Z5057,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u109 Z2336 109),Z5723,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3317,Z6949,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3633,(R (R Z7169 u64 64) u128 128),(R u68 Z160 68)⟩,⟨(R Z1126 u118 118),Z4529,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1924,(R Z5225 u106 106),Z1924,Z1924⟩,⟨Z2576,(R Z6162 u116 116),Z2576,Z2576⟩⟩,⟨⟨(R u68 Z367 68),Z3835,(R (R Z7352 u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1304,Z4722,Z1304,Z1304⟩,⟨Z2045,Z5371,Z2045,Z2045⟩,⟨(R u120 (R u117 Z2836 117) 120),(R (R Z6565 u64 64) u128 128),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4021 u14 14) u78 78),(R (R Z7530 u64 64) u128 128),(R u68 Z592 68)⟩,⟨Z1479,(R (R Z4823 u14 14) u78 78),Z1479,Z1479⟩,⟨Z2224,Z5526,Z2224,Z2224⟩,⟨(R u121 Z3027 121),Z6848,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z917,Z4270,Z7724,Z917⟩,⟨(R u65 Z1698 65),Z5086,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z5772 u106 106),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3378,Z6997,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3481,(R (R Z7033 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z987 4),(R Z4324 u91 91),(R (R Z7767 u64 64) u128 128),(R u4 Z987 4)⟩,⟨Z1782,(R Z5148 u106 106),Z1782,Z1782⟩,⟨(R u109 Z2441 109),Z5841,(R u109 Z2441 109),(R u109 Z2441 109)⟩⟩,⟨⟨(R u65 Z207 65),Z3692,Z7203,(R u65 Z207 65)⟩,⟨Z1165,(R Z4577 u106 106),Z1165,Z1165⟩,⟨(R Z1971 u118 118),(R Z5270 u106 106),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z2663 u116 116),Z6306,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u65 Z430 65),Z3880,Z7435,(R u65 Z430 65)⟩,⟨Z1338,(R (R Z4767 u14 14) u78 78),Z1338,Z1338⟩,⟨Z2083,(R Z5420 u91 91),Z2083,Z2083⟩,⟨(R u57 Z2927 57),Z6662,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z720 15),Z4122,Z7597,(R u15 Z720 15)⟩,⟨(R u96 Z1537 96),(R (R (R Z4859 u14 14) u78 78) u106 106),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2252,Z5579,Z2252,Z2252⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6900 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3545,Z7096,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1056 117),Z4374,(R (R Z7795 u64 64) u128 128),(R u117 Z1056 117)⟩,⟨(R u4 Z1822 4),Z5182,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2478 u64 64),Z6002,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R Z276 u78 78),Z3729,Z7259,(R Z276 u78 78)⟩,⟨(R (R Z1207 u32 32) u56 56),Z4615,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2002,Z5310,Z2002,Z2002⟩,⟨(R u53 Z2728 53),Z6386,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u15 Z500 15),(R (R Z3979 u14 14) u78 78),Z7465,(R u15 Z500 15)⟩,⟨Z1394,(R (R Z4787 u14 14) u78 78),Z1394,Z1394⟩,⟨Z2149,(R Z5458 u91 91),Z2149,Z2149⟩,⟨(R u57 Z2948 57),(R (R Z6706 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4189,Z7669,(R (R Z806 u78 78) u79 79)⟩,⟨(R u96 Z1581 96),(R (R Z4887 u14 14) u78 78),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2289 u106 106),Z5675,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3211,Z6932,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3583,(R (R Z7136 u64 64) u128 128),(R u4 Z147 4)⟩,⟨Z1099,(R Z4476 u106 106),Z7834,Z1099⟩,⟨Z1871,(R Z5208 u91 91),Z1871,Z1871⟩,⟨(R Z2504 u128 128),(R (R Z6098 u64 64) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u4 Z339 4),Z3786,(R (R Z7289 u64 64) u128 128),(R u4 Z339 4)⟩,⟨(R u121 Z1270 121),Z4686,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2024,Z5338,Z2024,Z2024⟩,⟨(R u53 Z2762 53),(R (R Z6490 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4001 u14 14) u78 78),Z7492,(R u4 Z563 4)⟩,⟨(R Z1444 u91 91),(R (R (R Z4807 u14 14) u78 78) u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2207,(R Z5493 u91 91),Z2207,Z2207⟩,⟨Z2999,Z6781,Z2999,Z2999⟩⟩,⟨⟨Z891,Z4234,Z7702,Z891⟩,⟨(R (R u96 Z1654 96) u128 128),Z5070,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R (R u109 Z2346 109) u125 125),Z5738,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3337,(R (R Z6958 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3641,Z7175,(R u68 Z164 68)⟩,⟨Z1130,Z4545,Z1130,Z1130⟩,⟨Z1937,Z5232,Z1937,Z1937⟩,⟨Z2606,Z6186,Z2606,Z2606⟩⟩,⟨⟨(R u68 Z377 68),Z3841,Z7385,(R u68 Z377 68)⟩,⟨Z1312,Z4729,Z1312,Z1312⟩,⟨(R Z2056 u56 56),(R Z5379 u106 106),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u117 Z2846 117),Z6581,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u109 Z645 109),(R (R Z4026 u14 14) u78 78),(R (R Z7538 u64 64) u128 128),(R u109 Z645 109)⟩,⟨(R Z1496 u125 125),(R (R (R Z4839 u14 14) u78 78) u106 106),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2230,Z5535,Z2230,Z2230⟩,⟨(R u121 Z3039 121),Z6856,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z938,Z4288,(R (R (R Z7732 u64 64) u116 116) u128 128),Z938⟩,⟨Z1726,(R Z5100 u91 91),Z1726,Z1726⟩,⟨(R u15 Z2408 15),(R Z5781 u106 106),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3415,Z7003,Z3415,Z3415⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40148 ok40148)
