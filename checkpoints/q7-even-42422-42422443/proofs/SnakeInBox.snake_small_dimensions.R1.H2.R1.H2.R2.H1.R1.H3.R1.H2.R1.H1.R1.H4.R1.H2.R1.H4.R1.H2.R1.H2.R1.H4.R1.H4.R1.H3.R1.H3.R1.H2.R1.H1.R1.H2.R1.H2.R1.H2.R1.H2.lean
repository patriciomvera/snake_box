import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s36769 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227907) (lf 1153040264479834172) (lf 90117)) (node (lf 11476983971) (lf 1035944471588290644) (lf 11476983971) (lf 11476983971)) (node (lf 103916399665325) (lf 131955757547606) (lf 103916399665325) (lf 103916399665325)) (node (lf 811075) (lf 140752723771472) (lf 811075) (lf 811075))) (node (node (lf 13624254603) (lf 3473717) (lf 13624254603) (lf 13624254603)) (node (lf 15637881001) (lf 8043735266125826129950) (lf 15637881001) (lf 15637881001)) (node (lf 12027736542807803314182) (lf 9298140914424935563348) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 909387) (lf 8560009904213916385294) (lf 909387) (lf 909387))) (node (node (lf 14161240211) (lf 3457383) (lf 14161240211) (lf 14161240211)) (node (lf 7010555477762724118670) (lf 11677925422) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027382927) (lf 1022413881966198798) (lf 14027382927) (lf 14027382927)) (node (lf 13577312605488242360368) (lf 7674737329858134196246) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 120409073901723) (lf 918829990555516974) (lf 120409073901723) (lf 120409073901723)) (node (lf 93696104730989123407855638) (lf 8043699250522946633782) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415255) (lf 140752723410980) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523817079) (lf 1153035864554209312) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1597579) (lf 3293453) (lf 1153049061915164752) (lf 1597579)) (node (lf 99517413531813) (lf 126452897726560) (lf 99517413531813) (lf 99517413531813)) (node (lf 69823216705583) (lf 17046683744) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074085041039229092) (lf 1153003977374351372) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 11611021453) (lf 3277117) (lf 11611021453) (lf 11611021453)) (node (lf 1417261) (lf 9298239963929923944478) (lf 1417261) (lf 1417261)) (node (lf 7047028805) (lf 1026938370838528086) (lf 7047028805) (lf 7047028805)) (node (lf 2056395) (lf 7674728318260832927758) (lf 2056395) (lf 2056395))) (node (node (lf 84023517546404981246148614) (lf 3359091) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 132503030849709) (lf 6863008549512073887796) (lf 132503030849709) (lf 132503030849709)) (node (lf 16174948553) (lf 1022418280549646358) (lf 16174948553) (lf 16174948553)) (node (lf 9445818464107210014896) (lf 7010555466210603302938) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 34636831121435) (lf 98965106982964) (lf 34636831121435) (lf 34636831121435)) (node (lf 135802505322647) (lf 1026920778652483638) (lf 135802505322647) (lf 135802505322647)) (node (lf 103972048106303450790821912) (lf 1022435874480783408) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1144050110474928310) (lf 8560081975002093977638) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 1630343) (lf 3244315) (lf 1630343) (lf 1630343)) (node (lf 100616656707747) (lf 774706003769131038) (lf 100616656707747) (lf 100616656707747)) (node (lf 1144019321196298398) (lf 7896161338824648720460) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 62129454243941) (lf 1153011673955860492) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11745222795) (lf 3244363) (lf 11745222795) (lf 11745222795)) (node (lf 103915728511117) (lf 11543511084) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107521091) (lf 1080989262411497568) (lf 6107521091) (lf 6107521091)) (node (lf 16980517101) (lf 6493974572352735019030) (lf 16980517101) (lf 16980517101))) (node (node (lf 5972893719) (lf 3375485) (lf 5972893719) (lf 5972893719)) (node (lf 12282405043) (lf 7822338320538517733428) (lf 12282405043) (lf 12282405043)) (node (lf 14430134467) (lf 1022418280818081818) (lf 14430134467) (lf 14430134467)) (node (lf 2007267) (lf 6789140497428692369440) (lf 2007267) (lf 2007267))) (node (node (lf 10805829783) (lf 14227767303) (lf 10805829783) (lf 10805829783)) (node (lf 11511308765289750265880) (lf 8412634134196832010298) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 14698504347) (lf 855787289937690684) (lf 14698504347) (lf 14698504347)) (node (lf 2056379) (lf 1153024870511509552) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1384583) (lf 3309863) (lf 1384583) (lf 1384583)) (node (lf 7046766631) (lf 119857371365406) (lf 7046766631) (lf 7046766631)) (node (lf 97926090784102505085681668) (lf 1135019264605683788) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 132506789404873) (lf 5903633721598635327502) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11879456911) (lf 3342681) (lf 11879456911) (lf 11879456911)) (node (lf 34637770711055) (lf 9298140892434703007788) (lf 34637770711055) (lf 34637770711055)) (node (lf 5167947789) (lf 1022413881831981068) (lf 5167947789) (lf 5167947789)) (node (lf 16175194343) (lf 7231916392896497319958) (lf 16175194343) (lf 16175194343))) (node (node (lf 32437673615371) (lf 981871589245796382) (lf 32437673615371) (lf 32437673615371)) (node (lf 101716973740197) (lf 8855473082258443518004) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443449557) (lf 1022425977802244128) (lf 16443449557) (lf 16443449557)) (node (lf 8121131093) (lf 1153022670414479392) (lf 8121131093) (lf 8121131093))) (node (node (lf 53328528793625) (lf 16912449543) (lf 53328528793625) (lf 53328528793625)) (node (lf 105016045559963) (lf 13691191372) (lf 105016045559963) (lf 105016045559963)) (node (lf 14698602655) (lf 972881979761164350) (lf 14698602655) (lf 14698602655)) (node (lf 14093884496544902529086) (lf 7969849224932702535736) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 1153040264614051902) (lf 155659)) (node (lf 1351717) (lf 117656804655190) (lf 1351717) (lf 1351717)) (node (lf 139100906021037) (lf 14630518874) (lf 139100906021037) (lf 139100906021037)) (node (lf 1859779) (lf 140752723837016) (lf 1859779) (lf 1859779))) (node (node (lf 11476885643) (lf 3178809) (lf 11476885643) (lf 11476885643)) (node (lf 3959791659) (lf 963857188119035934) (lf 3959791659) (lf 3959791659)) (node (lf 14430036163) (lf 8486529211176512684116) (lf 14430036163) (lf 14430036163)) (node (lf 614443) (lf 1153012773601722382) (lf 614443) (lf 614443))) (node (node (lf 1745043) (lf 3309929) (lf 1745043) (lf 1745043)) (node (lf 8781505959783715618958) (lf 8043699246124900122670) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1663175) (lf 1022424877082640398) (lf 1663175) (lf 1663175)) (node (lf 132507192074417) (lf 1153035863883120662) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12684894363) (lf 95666572099630) (lf 12684894363) (lf 12684894363)) (node (lf 101717107957927) (lf 8486457137089800208438) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577650887) (lf 1022424878693253158) (lf 16577650887) (lf 16577650887)) (node (lf 8523800679) (lf 7231916400593078714404) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 873787397950750854) (lf 3244303) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 1026915284316102818) (lf 1035953267681312868) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 69823216672799) (lf 138553766936676) (lf 69823216672799) (lf 69823216672799)) (node (lf 57731273252903) (lf 6125039685380314759180) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1171471) (lf 3195205) (lf 1171471) (lf 1171471)) (node (lf 33538124849165) (lf 7527082324569524437036) (lf 33538124849165) (lf 33538124849165)) (node (lf 13490512069) (lf 1080981566367072342) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 1153040261392826382) (lf 1941613) (lf 1941613))) (node (node (lf 118209782161559) (lf 3506547) (lf 118209782161559) (lf 118209782161559)) (node (lf 797232803100295312) (lf 8412553066105004310580) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1080978823225868432) (lf 1022425977131155478) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 9445818463007429755056) (lf 7969822186842263846938) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 17044242358287) (lf 12214919222) (lf 17044242358287) (lf 17044242358287)) (node (lf 9076653869361651925142) (lf 112162668904506) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441764505) (lf 846777891659677752) (lf 119311441764505) (lf 119311441764505)) (node (lf 66527500640313) (lf 1153022670817132582) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 204805) (lf 3178785) (lf 204805) (lf 204805)) (node (lf 127005338427555) (lf 6862999530218191224862) (lf 127005338427555) (lf 127005338427555)) (node (lf 1597507) (lf 8486457149184428113996) (lf 1597507) (lf 1597507)) (node (lf 62129454243881) (lf 1153018271025725452) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1140973581) (lf 3260753) (lf 1140973581) (lf 1140973581)) (node (lf 130303739076749) (lf 11543707692) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980291) (lf 1035953266674679908) (lf 13758980291) (lf 13758980291)) (node (lf 15906676941) (lf 7674566193072293806102) (lf 15906676941) (lf 15906676941))) (node (node (lf 1253527) (lf 3473789) (lf 1253527) (lf 1253527)) (node (lf 12282388643) (lf 8486421107193269551156) (lf 12282388643) (lf 12282388643)) (node (lf 8043744303020015894674) (lf 1022425977399590938) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023635) (lf 7010510433512864399392) (lf 2023635) (lf 2023635))) (node (node (lf 87421577519247) (lf 14630469639) (lf 87421577519247) (lf 87421577519247)) (node (lf 101717040857240) (lf 9298113878533520130106) (lf 101717040857240) (lf 101717040857240)) (node (lf 8389402715) (lf 1022425979681292348) (lf 8389402715) (lf 8389402715)) (node (lf 14020088513050675347516) (lf 8560172052492199690288) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1646737) (lf 3440941) (lf 1646737) (lf 1646737)) (node (lf 3825606697) (lf 131951999451166) (lf 3825606697) (lf 3825606697)) (node (lf 117111747289283) (lf 1035940072535146572) (lf 117111747289283) (lf 117111747289283)) (node (lf 1080992019110461640) (lf 7305586271203111387150) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 14026940557) (lf 3490139) (lf 14026940557) (lf 14026940557)) (node (lf 105015240155307) (lf 9298194935630231552044) (lf 105015240155307) (lf 105015240155307)) (node (lf 130306155323533) (lf 1022421578413490188) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718439) (lf 7010591492808599076886) (lf 17114718439) (lf 17114718439))) (node (node (lf 10404368998033136959498) (lf 810742499986800684) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12685090997) (lf 7822257256844736544822) (lf 12685090997) (lf 12685090997)) (node (lf 48934106488855) (lf 140752723378208) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566517) (lf 7969849211738563002400) (lf 8389566517) (lf 8389566517))) (node (node (lf 1297089471455674392) (lf 17046757502) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 105015911211163) (lf 119860995244116) (lf 105015911211163) (lf 105015911211163)) (node (lf 2089175) (lf 140754334236734) (lf 2089175) (lf 2089175)) (node (lf 141304358887615) (lf 7969876246530466807864) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 548899) (lf 3227913) (lf 1153035866970128452) (lf 548899)) (node (lf 88255274378863047984037892) (lf 1135024762902249558) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16980091061) (lf 14630715482) (lf 16980091061) (lf 16980091061)) (node (lf 107598678076773038304280644) (lf 6493893502061884063756) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 9887652990688889487364) (lf 3309881) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550774955) (lf 9298140884738121613342) (lf 12550774955) (lf 12550774955)) (node (lf 8486466154191170060422) (lf 1035944470581657684) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056429) (lf 1153018271159943182) (lf 2056429) (lf 2056429))) (node (node (lf 14295670937) (lf 3457387) (lf 14295670937) (lf 14295670937)) (node (lf 62125695688745) (lf 954858784957300782) (lf 62125695688745) (lf 62125695688745)) (node (lf 1071971074081079438) (lf 1044959917650018318) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 132507057856689) (lf 6789122479731647971354) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1319053) (lf 1135002772669693998) (lf 1319053) (lf 1319053)) (node (lf 135802505339063) (lf 8486466144289054965814) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777753) (lf 1044959919260631078) (lf 1777753) (lf 1777753)) (node (lf 7986798647) (lf 7674674287159932289060) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1105927) (lf 3162391) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 131950456012912) (lf 1368103) (lf 1368103)) (node (lf 140200551866551) (lf 138553901154406) (lf 140200551866551) (lf 140200551866551)) (node (lf 135805324288167) (lf 7305631306099873546252) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 9961376916589078724614) (lf 3342661) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 97318390292645) (lf 100067101294636) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399365) (lf 1135026961187078234) (lf 14027399365) (lf 14027399365)) (node (lf 7584194605) (lf 6789095455934860443670) (lf 7584194605) (lf 7584194605))) (node (node (lf 6715326495144419672198) (lf 3408249) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1080961229026295952) (lf 119858847760436) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 6107619411) (lf 1044959918186889238) (lf 6107619411) (lf 6107619411)) (node (lf 974931) (lf 7969849208440028119066) (lf 974931) (lf 974931))) (node (node (lf 10551816850933027127318) (lf 918836587625283642) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 1515577) (lf 12483035194) (lf 1515577) (lf 1515577)) (node (lf 977398781112287384) (lf 1022425979412856888) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 113643491687329514818043960) (lf 1153025969352065062) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 335889) (lf 3326241) (lf 335889) (lf 335889)) (node (lf 8486285992611741450374) (lf 9297969747952281223198) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13356277955) (lf 981896875395989580) (lf 13356277955) (lf 13356277955)) (node (lf 62129454227529) (lf 7969840193544191967244) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 2214731789) (lf 3359063) (lf 2214731789) (lf 2214731789)) (node (lf 8707655931444491223180) (lf 918828888426643500) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1794251) (lf 1144052852273938552) (lf 1794251) (lf 1794251)) (node (lf 15906480301) (lf 6789140491931134230550) (lf 15906480301) (lf 15906480301))) (node (node (lf 1319065) (lf 3408255) (lf 1319065) (lf 1319065)) (node (lf 6863008549520194945170) (lf 954862085102796852) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5704933445) (lf 1022407286104293408) (lf 5704933445) (lf 5704933445)) (node (lf 2056371) (lf 7674638256163890004000) (lf 2056371) (lf 2056371))) (node (node (lf 10671579279) (lf 1106016) (lf 10671579279) (lf 10671579279)) (node (lf 1531963) (lf 9372080998813587701818) (lf 1531963) (lf 1531963)) (node (lf 6510256205) (lf 1044938474623098940) (lf 6510256205) (lf 6510256205)) (node (lf 1153060609606975676) (lf 8560226095687728234544) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 900812294652559494) (lf 3178801) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 11879653543) (lf 7822338308443889827870) (lf 11879653543) (lf 11879653543)) (node (lf 125908377247941) (lf 8486466160781729382484) (lf 125908377247941) (lf 125908377247941)) (node (lf 1080992019110232232) (lf 6789095451536813932558) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1204243) (lf 3318163) (lf 1204243) (lf 1204243)) (node (lf 131403519221927) (lf 102266258800686) (lf 131403519221927) (lf 131403519221927)) (node (lf 1062963875027697804) (lf 1022435872064864268) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17114718383) (lf 1153022669743390742) (lf 17114718383) (lf 17114718383))) (node (node (lf 14698143899) (lf 94567060471852) (lf 14698143899) (lf 14698143899)) (node (lf 9002857885867424759972) (lf 119858981978166) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104419007622332438) (lf 1022418281489170468) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980549861) (lf 7674728328156437577760) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805829785) (lf 112156629106695) (lf 10805829785) (lf 10805829785)) (node (lf 9224218816401005428890) (lf 131955623329876) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 139652608213150) (lf 1044959921273897028) (lf 139652608213150) (lf 139652608213150)) (node (lf 9445881521099734106302) (lf 8560262128882793775160) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 1335431) (lf 3178765) (lf 1153040265150922822) (lf 1335431)) (node (lf 125905424130211) (lf 1080983766396960858) (lf 125905424130211) (lf 125905424130211)) (node (lf 34638576148527) (lf 15435874400) (lf 34638576148527) (lf 34638576148527)) (node (lf 134705812644005) (lf 6493929530858903093260) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 9887797121270329483268) (lf 3440955) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11745452171) (lf 1026907584512950302) (lf 11745452171) (lf 11745452171)) (node (lf 5973286983) (lf 9372081013107238862932) (lf 5973286983) (lf 5973286983)) (node (lf 1958091) (lf 7010609502809062080526) (lf 1958091) (lf 1958091))) (node (node (lf 47830836387863) (lf 3441009) (lf 47830836387863) (lf 47830836387863)) (node (lf 11216124826914795094032) (lf 9298140893534214635566) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12396716473473078722576) (lf 1022405086409916438) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 141303419314353) (lf 1153009475872096282) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 103364831690892) (lf 12080701492) (lf 103364831690892) (lf 103364831690892)) (node (lf 105015642841255) (lf 9298140897932261146678) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769429) (lf 1022420481317765168) (lf 66526963769429) (lf 66526963769429)) (node (lf 17114783927) (lf 1153025969217847332) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 581639) (lf 3293463) (lf 581639) (lf 581639)) (node (lf 88859811084653856798556166) (lf 6862963501421172195358) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 105015642808479) (lf 139654083887216) (lf 105015642808479) (lf 105015642808479)) (node (lf 8781695141208057757862) (lf 6493992581253686394892) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 96216999387275) (lf 3260743) (lf 96216999387275) (lf 96216999387275)) (node (lf 103915460059277) (lf 112161729380396) (lf 103915460059277) (lf 103915460059277)) (node (lf 15638077641) (lf 1035947769116541018) (lf 15638077641) (lf 15638077641)) (node (lf 8389501005) (lf 8559982887014198624278) (lf 8389501005) (lf 8389501005))) (node (node (lf 7896026205551422750854) (lf 3506553) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959857203) (lf 131953475846196) (lf 3959857203) (lf 3959857203)) (node (lf 14698586323) (lf 1022405086678351898) (lf 14698586323) (lf 14698586323)) (node (lf 679987) (lf 8560226083593100328986) (lf 679987) (lf 679987))) (node (node (lf 105014166282395) (lf 1080966174210916410) (lf 105014166282395) (lf 105014166282395)) (node (lf 66524279119913) (lf 12483231802) (lf 66524279119913) (lf 66524279119913)) (node (lf 6107586587) (lf 1044959920468590648) (lf 6107586587) (lf 6107586587)) (node (lf 1007675) (lf 1153022671488221232) (lf 1007675) (lf 1007675)))) (node (node (node (lf 598057) (lf 3309861) (lf 598057) (lf 598057)) (node (lf 1384489) (lf 9297996769550045495326) (lf 1384489) (lf 1384489)) (node (lf 14161633475) (lf 9298140910026889052236) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642313) (lf 1153035863212032012) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5436088337) (lf 3178841) (lf 5436088337) (lf 5436088337)) (node (lf 1433647) (lf 8043735273822407524396) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 1022401787203895308) (lf 1679437) (lf 1679437)) (node (lf 7584210991) (lf 7674593214670058078230) (lf 7584210991) (lf 7584210991))) (node (node (lf 14563942553) (lf 3539327) (lf 14563942553) (lf 14563942553)) (node (lf 93091568025198314593337380) (lf 8486529193584326639668) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564368595) (lf 846764697520144416) (lf 14564368595) (lf 14564368595)) (node (lf 9224480056518695862450) (lf 7010591498306157215776) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12819095703) (lf 15436144742) (lf 12819095703) (lf 12819095703)) (node (lf 94905178124558541550600218) (lf 13690994764) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1567305452923551820) (lf 140754334220348) (lf 1567305452923551820) (lf 1567305452923551820)) (node (lf 1720444884832141422) (lf 7674692312553558081592) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1812062219) (lf 3309873) (lf 1812062219) (lf 1812062219)) (node (lf 12416524453) (lf 8486421095098641645598) (lf 12416524453) (lf 12416524453)) (node (lf 1026937276964839618) (lf 8412697198885266473044) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1007725) (lf 6789122473134578204686) (lf 1007725) (lf 1007725))) (node (node (lf 10403111059) (lf 3391845) (lf 10403111059) (lf 10403111059)) (node (lf 96218744414351) (lf 119858445107246) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712331) (lf 1022399588314824718) (lf 1712331) (lf 1712331)) (node (lf 62129454063665) (lf 7969849206241004863510) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14698111115) (lf 810743599498428462) (lf 14698111115) (lf 14698111115)) (node (lf 34638441930775) (lf 131953610063926) (lf 34638441930775) (lf 34638441930775)) (node (lf 16577667287) (lf 1022425978070679588) (lf 16577667287) (lf 16577667287)) (node (lf 16443547829) (lf 7674737335355692335136) (lf 16443547829) (lf 16443547829))) (node (node (lf 2617548835) (lf 1135019265344110668) (lf 2617548835) (lf 2617548835)) (node (lf 68723570860085) (lf 119861129461846) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332287299617) (lf 1044959921408114758) (lf 53332287299617) (lf 53332287299617)) (node (lf 17249059056) (lf 1153025970828460092) (lf 17249059056) (lf 17249059056)))))) (node (node (node (node (node (lf 155653) (lf 3260675) (lf 1153049060572987452) (lf 155653)) (node (lf 12013854883) (lf 1080980467862077524) (lf 12013854883) (lf 12013854883)) (node (lf 12685107381) (lf 14362280022) (lf 12685107381) (lf 12685107381)) (node (lf 811043) (lf 140754334384208) (lf 811043) (lf 811043))) (node (node (lf 10403045515) (lf 3522869) (lf 10403045515) (lf 10403045515)) (node (lf 8560118009301034123428) (lf 954849988864278558) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 98531217821732469624815622) (lf 1026937269984690260) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909355) (lf 1153009475066789902) (lf 909355) (lf 909355))) (node (node (lf 1253523) (lf 3178857) (lf 1253523) (lf 1253523)) (node (lf 8781505959783715651750) (lf 138550143057966) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1958097) (lf 1022418280012775438) (lf 1958097) (lf 1958097)) (node (lf 13577312604388730732592) (lf 1153030366324899862) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 8043618172539877081226) (lf 954858787574546478) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 93696104730989123407757334) (lf 8486421108292781178934) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430134471) (lf 1022413883576811558) (lf 14430134471) (lf 14430134471)) (node (lf 8121147495) (lf 8560262115688654241824) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1335443) (lf 3326221) (lf 1153049062452035672) (lf 1335443)) (node (lf 125905692598437) (lf 131950455947360) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823216705567) (lf 126459138850916) (lf 69823216705567) (lf 69823216705567)) (node (lf 9003056068993060733092) (lf 6493947545257412608012) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 13758505101) (lf 3350935) (lf 13758505101) (lf 13758505101)) (node (lf 33538393350181) (lf 95669054717996) (lf 33538393350181) (lf 33538393350181)) (node (lf 5973352521) (lf 8855473100950141190230) (lf 5973352521) (lf 5973352521)) (node (lf 2056363) (lf 1153029266276384782) (lf 2056363) (lf 2056363))) (node (node (lf 84023517546408279848181766) (lf 3391859) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 132503030849681) (lf 100067638165556) (lf 132503030849681) (lf 132503030849681)) (node (lf 16174948497) (lf 846759199962005526) (lf 16174948497) (lf 16174948497)) (node (lf 8892402629997261095088) (lf 7231916395095520575514) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 18144022421519) (lf 1035926879402246196) (lf 18144022421519) (lf 18144022421519)) (node (lf 135801968320663) (lf 1035927977907241014) (lf 135801968320663) (lf 135801968320663)) (node (lf 103972048137830297584074776) (lf 1044959919931719728) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 66528440295481) (lf 1153018272770555942) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 139271) (lf 3277083) (lf 139271) (lf 139271)) (node (lf 100617059377319) (lf 8855211861385427648542) (lf 100617059377319) (lf 100617059377319)) (node (lf 1144019321196232862) (lf 8043735291414593568844) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 66527500755045) (lf 7231916387398939181068) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11745353871) (lf 3178833) (lf 11745353871) (lf 11745353871)) (node (lf 130304812916909) (lf 125355869110316) (lf 130304812916909) (lf 130304812916909)) (node (lf 6107521035) (lf 1135032458745249888) (lf 6107521035) (lf 6107521035)) (node (lf 16175177933) (lf 6789122477532624715798) (lf 16175177933) (lf 16175177933))) (node (node (lf 3825475609) (lf 3391869) (lf 3825475609) (lf 3825475609)) (node (lf 12550840499) (lf 8043699249423435006004) (lf 12550840499) (lf 12550840499)) (node (lf 14430134419) (lf 846761398985261082) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 7674584212968361459744) (lf 2007251) (lf 2007251))) (node (node (lf 105014166282383) (lf 14228185172) (lf 105014166282383) (lf 105014166282383)) (node (lf 101717107974313) (lf 9298077849736501100602) (lf 101717107974313) (lf 101717107974313)) (node (lf 1126020317460381850) (lf 882808887701962812) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2072701) (lf 7969849220534656024624) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1646727) (lf 3326247) (lf 1646727) (lf 1646727)) (node (lf 3288670245) (lf 10603986974) (lf 3288670245) (lf 3288670245)) (node (lf 97926681079912863791333380) (lf 8486529206778466173004) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789404841) (lf 6493929531958414721038) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 14026940559) (lf 3359067) (lf 14026940559) (lf 14026940559)) (node (lf 91277957943850287122169894) (lf 1035922479141093420) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724082829) (lf 1022418279878557708) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114734831) (lf 7674638250666331865110) (lf 17114734831) (lf 17114734831))) (node (node (lf 50031738740763) (lf 1035914784774340638) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416622771) (lf 1035926878395613236) (lf 12416622771) (lf 12416622771)) (node (lf 16443416773) (lf 1022431475360464928) (lf 16443416773) (lf 16443416773)) (node (lf 8121131061) (lf 7010609512704666730528) (lf 8121131061) (lf 8121131061))) (node (node (lf 53328528793617) (lf 16912539772) (lf 53328528793617) (lf 53328528793617)) (node (lf 103916399648923) (lf 138552156323916) (lf 103916399648923) (lf 103916399648923)) (node (lf 2089179) (lf 1022435875420307518) (lf 2089179) (lf 2089179)) (node (lf 17249067255) (lf 8560145035292481929272) (lf 17249067255) (lf 17249067255))))) (node (node (node (node (lf 286731) (lf 3383707) (lf 1153049060707205182) (lf 286731)) (node (lf 55528894308389) (lf 1026938371845161046) (lf 55528894308389) (lf 55528894308389)) (node (lf 16980091067) (lf 125358956118106) (lf 16980091067) (lf 16980091067)) (node (lf 1859747) (lf 140753059471464) (lf 1859747) (lf 1859747))) (node (node (lf 13624369291) (lf 3211577) (lf 13624369291) (lf 13624369291)) (node (lf 3959808043) (lf 8412679154799943008286) (lf 3959808043) (lf 3959808043)) (node (lf 15503777987) (lf 8855464092651374805076) (lf 15503777987) (lf 15503777987)) (node (lf 109412288176133264657432618) (lf 6789194530728616263694) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14295670931) (lf 3342697) (lf 14295670931) (lf 14295670931)) (node (lf 8781505959233624260750) (lf 918829987938271278) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1663119) (lf 1022425976594284558) (lf 1663119) (lf 1663119)) (node (lf 141303419363537) (lf 1153040261929697302) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1269901) (lf 1026916381612605486) (lf 1269901) (lf 1269901)) (node (lf 101717107957911) (lf 9298113876334496874550) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430036119) (lf 1022425978204897318) (lf 14430036119) (lf 14430036119)) (node (lf 8523800663) (lf 7969786163542802956324) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 106501) (lf 3260687) (lf 106501) (lf 106501)) (node (lf 1026919682362613922) (lf 1080989263955099748) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 69823216607263) (lf 139653278580836) (lf 69823216607263) (lf 69823216607263)) (node (lf 108203214782563847118798918) (lf 6493974566855176880140) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 25840603766799) (lf 3227973) (lf 25840603766799) (lf 25840603766799)) (node (lf 90673421238059478307651620) (lf 7822230229749414133804) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027399367) (lf 1135024762164019286) (lf 14027399367) (lf 14027399367)) (node (lf 7584194661) (lf 1153049057485979662) (lf 7584194661) (lf 7584194661))) (node (node (lf 100615985488019) (lf 3539315) (lf 100615985488019) (lf 100615985488019)) (node (lf 1080961229026328744) (lf 112162266251316) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1728595) (lf 1022431474689376278) (lf 1728595) (lf 1728595)) (node (lf 974965) (lf 1153022670011826202) (lf 974965) (lf 974965))) (node (node (lf 34636696870935) (lf 1035927978913873974) (lf 34636696870935) (lf 34636696870935)) (node (lf 9076626847213796245654) (lf 116560715481146) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311374647496) (lf 855785090914435128) (lf 119311374647496) (lf 119311374647496)) (node (lf 13872496543863466164312) (lf 8560136018197622521894) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 335877) (lf 3211553) (lf 335877) (lf 335877)) (node (lf 127005875298467) (lf 98966650126366) (lf 127005875298467) (lf 127005875298467)) (node (lf 4765294659) (lf 954875279242330188) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755017) (lf 7231952416195958210572) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 2214731791) (lf 3342673) (lf 2214731791) (lf 2214731791)) (node (lf 130304812884109) (lf 138550008840236) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698520779) (lf 9298194966416557129828) (lf 14698520779) (lf 14698520779)) (node (lf 15906676909) (lf 7969714098252183502870) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805780631) (lf 3539325) (lf 10805780631) (lf 10805780631)) (node (lf 12282388627) (lf 918833288083767348) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 1022431474957811738) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 6789194540624220913696) (lf 2023603) (lf 2023603))) (node (node (lf 105014032031895) (lf 14630838362) (lf 105014032031895) (lf 105014032031895)) (node (lf 833265998702641304) (lf 9298140900131284402234) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6107603021) (lf 936852083230507068) (lf 6107603021) (lf 6107603021)) (node (lf 141304224653501) (lf 1153029268558086192) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1384601) (lf 3457325) (lf 1384601) (lf 1384601)) (node (lf 7046832169) (lf 10604183582) (lf 7046832169) (lf 7046832169)) (node (lf 125907840311491) (lf 9298194953222417596492) (lf 125907840311491) (lf 125907840311491)) (node (lf 1080992019110461608) (lf 1153003977508569102) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11879587985) (lf 3539291) (lf 11879587985) (lf 11879587985)) (node (lf 97318524510351) (lf 98967723868206) (lf 97318524510351) (lf 97318524510351)) (node (lf 1062963875027697860) (lf 1022424876948422668) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1958119) (lf 7674674279463350894614) (lf 1958119) (lf 1958119))) (node (node (lf 10671579283) (lf 11543085063) (lf 10671579283) (lf 10671579283)) (node (lf 12416622757) (lf 112162400469046) (lf 12416622757) (lf 12416622757)) (node (lf 12618104419557713788998) (lf 140754333990944) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7852564565) (lf 8560145022098342395936) (lf 7852564565) (lf 7852564565))) (node (node (lf 1297089471455674384) (lf 954875280248963148) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 9224227824150620029098) (lf 14227865684) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1761439) (lf 1022425980218163268) (lf 1761439) (lf 1761439)) (node (lf 17249067199) (lf 8560172056890246201400) (lf 17249067199) (lf 17249067199))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260681) (lf 1153049061109858372) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 119855827910746) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16980091053) (lf 138553095848026) (lf 16980091053) (lf 16980091053)) (node (lf 107598678076773038304280612) (lf 7674485122781442850828) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9887797105876965343236) (lf 3326265) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11611234443) (lf 1134993975838244894) (lf 11611234443) (lf 11611234443)) (node (lf 1646665) (lf 9298194957620464107604) (lf 1646665) (lf 1646665)) (node (lf 1941707) (lf 7010591488410552565774) (lf 1941707) (lf 1941707))) (node (node (lf 1745077) (lf 3285391) (lf 1745077) (lf 1745077)) (node (lf 62125695672361) (lf 9298113871936450363438) (lf 62125695672361) (lf 62125695672361)) (node (lf 1712209) (lf 140752723230734) (lf 1712209) (lf 1712209)) (node (lf 141303419347153) (lf 7010483408616565243930) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1548449) (lf 837768495797583924) (lf 1548449) (lf 1548449)) (node (lf 101717107859607) (lf 963870383869182006) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348821) (lf 140752723427366) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986667575) (lf 8560118002699601379364) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 122887) (lf 3211543) (lf 122887) (lf 122887)) (node (lf 30239724199971) (lf 1135039056553410672) (lf 30239724199971) (lf 30239724199971)) (node (lf 105015911243935) (lf 139653412798566) (lf 105015911243935) (lf 105015911243935)) (node (lf 128108608413863) (lf 7674566187574735667212) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9961448974183116652550) (lf 3162439) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 103915728511147) (lf 102266124582956) (lf 103915728511147) (lf 103915728511147)) (node (lf 14564270277) (lf 8486529214475047567450) (lf 14564270277) (lf 14564270277)) (node (lf 8389501029) (lf 7010456384819777716246) (lf 8389501029) (lf 8389501029))) (node (node (lf 7895918115861830975622) (lf 3424633) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1080961228892078224) (lf 12080382004) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6107586627) (lf 140747555495958) (lf 6107586627) (lf 6107586627)) (node (lf 974899) (lf 8560145018799807512602) (lf 974899) (lf 974899))) (node (node (lf 10551816850382935736334) (lf 954865384644313146) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 66524279136309) (lf 125356808634426) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311374549144) (lf 1022431476971077688) (lf 119311374549144) (lf 119311374549144)) (node (lf 1024123) (lf 1153040263003439142) (lf 1024123) (lf 1024123)))) (node (node (node (lf 598033) (lf 3178789) (lf 598033) (lf 598033)) (node (lf 8486322021408760414342) (lf 100066161770526) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13624713411) (lf 8412697194487219961932) (lf 13624713411) (lf 13624713411)) (node (lf 62129454227497) (lf 1153024868095590412) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 3288473613) (lf 3408215) (lf 3288473613) (lf 3288473613)) (node (lf 8707709976289488486540) (lf 8412634126500250615852) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1663115) (lf 138001326563388) (lf 1663115) (lf 1663115)) (node (lf 1957999) (lf 8560027923010472411158) (lf 1957999) (lf 1957999))) (node (node (lf 1515673) (lf 3441023) (lf 1515673) (lf 1515673)) (node (lf 1482805) (lf 963869284357554228) (lf 1482805) (lf 1482805)) (node (lf 5973385285) (lf 1022408385615937568) (lf 5973385285) (lf 5973385285)) (node (lf 1859795) (lf 7969786161343779700768) (lf 1859795) (lf 1859795))) (node (node (lf 12819095707) (lf 15301640199) (lf 12819095707) (lf 12819095707)) (node (lf 34638710399003) (lf 116561923440716) (lf 34638710399003) (lf 34638710399003)) (node (lf 8389402709) (lf 1044959920737026108) (lf 8389402709) (lf 8389402709)) (node (lf 1153060609606910140) (lf 1153035865627951152) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1138699) (lf 3211569) (lf 1138699) (lf 1138699)) (node (lf 12416524455) (lf 8043699237328807100446) (lf 12416524455) (lf 12416524455)) (node (lf 954875284611965122) (lf 963886876543598676) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1080992018976014504) (lf 7010456380421731205134) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1812127763) (lf 3490145) (lf 1812127763) (lf 1812127763)) (node (lf 105015240155279) (lf 112161863598126) (lf 105015240155279) (lf 105015240155279)) (node (lf 1062962225558880396) (lf 1044959917515800588) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1958063) (lf 1153024868766679062) (lf 1958063) (lf 1958063))) (node (node (lf 12550627475) (lf 1026915282100977708) (lf 12550627475) (lf 12550627475)) (node (lf 1499191) (lf 12214599734) (lf 1499191) (lf 1499191)) (node (lf 14564384979) (lf 846766896543399972) (lf 14564384979) (lf 14564384979)) (node (lf 16980549845) (lf 7969876233336327274528) (lf 16980549845) (lf 16980549845))) (node (node (lf 10805829777) (lf 112159246516300) (lf 10805829777) (lf 10805829777)) (node (lf 9224227823600260169882) (lf 14228062292) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510288977) (lf 140752723673156) (lf 6510288977) (lf 6510288977)) (node (lf 141304359002353) (lf 1153040264211398712) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 1597575) (lf 3195149) (lf 1153049061244076102) (lf 1597575)) (node (lf 99517413499043) (lf 119855828107354) (lf 99517413499043) (lf 99517413499043)) (node (lf 34638576148511) (lf 16107044960) (lf 34638576148511) (lf 34638576148511)) (node (lf 128108474179749) (lf 6789077436038792790028) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11610988683) (lf 3473723) (lf 11610988683) (lf 11610988683)) (node (lf 12550758563) (lf 9298185920734395400222) (lf 12550758563) (lf 12550758563)) (node (lf 7047028807) (lf 9298140915524447191126) (lf 7047028807) (lf 7047028807)) (node (lf 1958059) (lf 1153024868229808142) (lf 1958059) (lf 1958059))) (node (node (lf 47832447049751) (lf 3457393) (lf 47832447049751) (lf 47832447049751)) (node (lf 11216124826914660876304) (lf 1135002771931267118) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 101553901350691461164236816) (lf 1022407285433204758) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132506789224625) (lf 6789140494130157486106) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1302559) (lf 918833289090400308) (lf 1302559) (lf 1302559)) (node (lf 105015642841239) (lf 1035927976699232310) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769417) (lf 1022424879364341808) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577781975) (lf 8560172045895129923620) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1171591) (lf 3326231) (lf 1171591) (lf 1171591)) (node (lf 88859811120682653817520134) (lf 94568603549726) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200551833775) (lf 16912449656) (lf 140200551833775) (lf 140200551833775)) (node (lf 9076843046387410583718) (lf 7231862344203410636812) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11745239183) (lf 3293511) (lf 11745239183) (lf 11745239183)) (node (lf 103915728511141) (lf 116559775957036) (lf 103915728511141) (lf 103915728511141)) (node (lf 15638143177) (lf 9298194960918998990938) (lf 15638143177) (lf 15638143177)) (node (lf 8389500973) (lf 1153006177068728342) (lf 8389500973) (lf 8389500973))) (node (node (lf 1253401) (lf 3539321) (lf 1253401) (lf 1253401)) (node (lf 3959873587) (lf 12080578612) (lf 3959873587) (lf 3959873587)) (node (lf 14295916739) (lf 1022407285701640218) (lf 14295916739) (lf 14295916739)) (node (lf 111830139851395718072385586) (lf 1153035864151556122) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805829787) (lf 1135009369739460666) (lf 10805829787) (lf 10805829787)) (node (lf 66524279119897) (lf 138550948364346) (lf 66524279119897) (lf 66524279119897)) (node (lf 6107521051) (lf 140749837197368) (lf 6107521051) (lf 6107521051)) (node (lf 2072827) (lf 7231970450385677025328) (lf 2072827) (lf 2072827)))) (node (node (node (lf 79791760605869320014184452) (lf 3162407) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 2751782949) (lf 112160789856286) (lf 2751782949) (lf 2751782949)) (node (lf 8338874188302428700867) (lf 1026932871938179148) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642281) (lf 1153040261258608652) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5436219409) (lf 3211609) (lf 5436219409) (lf 5436219409)) (node (lf 34637904994343) (lf 954857685445673004) (lf 34637904994343) (lf 34637904994343)) (node (lf 5436448837) (lf 1022405085738827788) (lf 5436448837) (lf 5436448837)) (node (lf 8523735143) (lf 1153012774138593302) (lf 8523735143) (lf 8523735143))) (node (node (lf 14564139161) (lf 126452897726469) (lf 14564139161) (lf 14564139161)) (node (lf 11363716799950966136882) (lf 8855464075059188760628) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14295916741) (lf 1022420480244023328) (lf 14295916741) (lf 14295916741)) (node (lf 2007157) (lf 7231952427191074488352) (lf 2007157) (lf 2007157))) (node (node (lf 12819095695) (lf 16107233392) (lf 12819095695) (lf 12819095695)) (node (lf 94905178115550791936065562) (lf 125358016593996) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1567320846488993868) (lf 1022424880303865918) (lf 1567320846488993868) (lf 1567320846488993868)) (node (lf 14093884496544902529086) (lf 8560136028093227171896) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 9597722763) (lf 3375413) (lf 9597722763) (lf 9597722763)) (node (lf 15637749925) (lf 918821193455861790) (lf 15637749925) (lf 15637749925)) (node (lf 1026937276964864197) (lf 8486484175180238897236) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 893003) (lf 7010483402019495477262) (lf 893003) (lf 893003))) (node (node (lf 12013723795) (lf 3424613) (lf 12013723795) (lf 12013723795)) (node (lf 105015105904783) (lf 11677728814) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027415695) (lf 1022405085873045518) (lf 14027415695) (lf 14027415695)) (node (lf 13577312605488510992464) (lf 8560145016600784257046) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14698373275) (lf 819750798753185838) (lf 14698373275) (lf 14698373275)) (node (lf 31339772698647) (lf 12214796342) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384919) (lf 1022431475628900388) (lf 14564384919) (lf 14564384919)) (node (lf 16443416757) (lf 8560181050895361425440) (lf 16443416757) (lf 16443416757))) (node (node (lf 11208532131) (lf 981901276059746388) (lf 11208532131) (lf 11208532131)) (node (lf 68723570860077) (lf 14362083414) (lf 68723570860077) (lf 68723570860077)) (node (lf 1585320401054597152) (lf 140752723689542) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 17249042672) (lf 1153029269363392572) (lf 17249042672) (lf 17249042672)))))) (node (node (node (node (node (lf 90119) (lf 3293443) (lf 7969930293024530235454) (lf 90119)) (node (lf 12013887651) (lf 1135023663390621780) (lf 12013887651) (lf 12013887651)) (node (lf 139100906021045) (lf 138552827412566) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876195) (lf 1044959922616074328) (lf 1876195) (lf 1876195))) (node (node (lf 11476787339) (lf 3408183) (lf 11476787339) (lf 11476787339)) (node (lf 1400875) (lf 954849990474891294) (lf 1400875) (lf 1400875)) (node (lf 12027736550504451858438) (lf 1035944469373648980) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 811083) (lf 6789140487533087719438) (lf 811083) (lf 811083))) (node (node (lf 14295441555) (lf 3228009) (lf 14295441555) (lf 14295441555)) (node (lf 8781442908838841073806) (lf 139649654702126) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1712271) (lf 846754801915494414) (lf 1712271) (lf 1712271)) (node (lf 141303419363561) (lf 7969930271034297679894) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1319067) (lf 963865986829303854) (lf 1319067) (lf 1319067)) (node (lf 93696104730988573316399126) (lf 918834387595395126) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14430134423) (lf 1022418281623388198) (lf 14430134423) (lf 14430134423)) (node (lf 8121147479) (lf 1153040262600785952) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1597587) (lf 3162383) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 9060679776) (lf 125906229502117) (lf 125906229502117)) (node (lf 34638307647519) (lf 131956697071716) (lf 34638307647519) (lf 34638307647519)) (node (lf 9003074083391570215076) (lf 1153006176397639692) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 13758734477) (lf 3547567) (lf 13758734477) (lf 13758734477)) (node (lf 26941055082509) (lf 6715425585324827770924) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047094345) (lf 1035945570093285462) (lf 7047094345) (lf 7047094345)) (node (lf 1663147) (lf 7969930266636251168782) (lf 1663147) (lf 1663147))) (node (node (lf 84023517546408279781031942) (lf 3424627) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132503030833321) (lf 102266661453876) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178579145) (lf 1022420479572934678) (lf 132505178579145) (lf 132505178579145)) (node (lf 9445818464107209818288) (lf 1153018271965249562) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 34636831121431) (lf 1080962875676033076) (lf 34636831121431) (lf 34636831121431)) (node (lf 7010591510958326464662) (lf 9298194941127789690934) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103972048137830297449857048) (lf 140752723509296) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 66528306077753) (lf 7674674288259443916838) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 204807) (lf 3490079) (lf 204807) (lf 204807)) (node (lf 127005875314855) (lf 9297933719155262193694) (lf 127005875314855) (lf 127005875314855)) (node (lf 1144019320927797406) (lf 954875277631717452) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 66528037642343) (lf 7674638245168773726220) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 6420178585566483398790) (lf 3211601) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103915460010125) (lf 126455380754476) (lf 103915460010125) (lf 103915460010125)) (node (lf 12175256454401242972170) (lf 1080990361923141728) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 16175177901) (lf 7010483406417541988374) (lf 16175177901) (lf 16175177901))) (node (node (lf 5972959257) (lf 3416479) (lf 5972959257) (lf 5972959257)) (node (lf 12148170915) (lf 918833286473154612) (lf 12148170915) (lf 12148170915)) (node (lf 14698569923) (lf 1022420479841370138) (lf 14698569923) (lf 14698569923)) (node (lf 2007219) (lf 8560027928508030550048) (lf 2007219) (lf 2007219))) (node (node (lf 10805829775) (lf 14362402902) (lf 10805829775) (lf 10805829775)) (node (lf 833265998702641304) (lf 8043735281518988918842) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6510305365) (lf 1022424880169648188) (lf 6510305365) (lf 6510305365)) (node (lf 8389566525) (lf 1153025970023153712) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1253521) (lf 3375405) (lf 1253521) (lf 1253521)) (node (lf 3825541157) (lf 125354929586206) (lf 3825541157) (lf 3825541157)) (node (lf 97926681115941660810297348) (lf 8855464088253328293964) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789388489) (lf 6789077437138304417806) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10805715085) (lf 3391835) (lf 10805715085) (lf 10805715085)) (node (lf 91277957943849737030778894) (lf 1135001672419639340) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130306155323589) (lf 846753702403866636) (lf 130306155323589) (lf 130306155323589)) (node (lf 1974511) (lf 8560081966206000955414) (lf 1974511) (lf 1974511))) (node (node (lf 50031738707979) (lf 1134993976576671774) (lf 50031738707979) (lf 50031738707979)) (node (lf 12148170917) (lf 1080962874669400116) (lf 12148170917) (lf 12148170917)) (node (lf 1098997070630109380) (lf 1022435873407041568) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8389566565) (lf 1153024869437767712) (lf 8389566565) (lf 8389566565))) (node (node (lf 1297054836638023696) (lf 17046683653) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 105015911276715) (lf 139651667968076) (lf 105015911276715) (lf 105015911276715)) (node (lf 1794207) (lf 1044959920871243838) (lf 1794207) (lf 1794207)) (node (lf 141304358953151) (lf 1153025970560024632) (lf 141304358953151) (lf 141304358953151))))) (node (node (node (node (lf 548875) (lf 3178761) (lf 8560181070686570725444) (lf 548875)) (node (lf 55528894341157) (lf 1080981567373705302) (lf 55528894341157) (lf 55528894341157)) (node (lf 12685058221) (lf 126458467762266) (lf 12685058221) (lf 12685058221)) (node (lf 1876069) (lf 140754334580840) (lf 1876069) (lf 1876069))) (node (node (lf 7453250302387237781643) (lf 3227961) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745468587) (lf 963857189729648670) (lf 11745468587) (lf 11745468587)) (node (lf 127008023044291) (lf 1026937271326900308) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958125) (lf 7010555459613533536270) (lf 1958125) (lf 1958125))) (node (node (lf 1482905) (lf 3359083) (lf 1482905) (lf 1482905)) (node (lf 1450033) (lf 9298077843139431333934) (lf 1450033) (lf 1450033)) (node (lf 1630351) (lf 1022431474152505358) (lf 1630351) (lf 1630351)) (node (lf 132507191877809) (lf 1153049058022850582) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1548443) (lf 1035923580867362862) (lf 1548443) (lf 1548443)) (node (lf 105015777091751) (lf 963870382258569270) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577650839) (lf 1022431475763118118) (lf 16577650839) (lf 16577650839)) (node (lf 8523800631) (lf 8560081973902582349860) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 303109) (lf 3293455) (lf 303109) (lf 303109)) (node (lf 1026919682631049378) (lf 1135032459483644004) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 105015911309487) (lf 131956831289446) (lf 105015911309487) (lf 105015911309487)) (node (lf 108203214782563847118798886) (lf 6789122472035066576908) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 25840603750411) (lf 3260741) (lf 25840603750411) (lf 25840603750411)) (node (lf 90673421184014633310388236) (lf 8043591158634331406380) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14564270279) (lf 1026940568519573594) (lf 14564270279) (lf 14564270279)) (node (lf 8389533805) (lf 5903651740395191353366) (lf 8389533805) (lf 8389533805))) (node (node (lf 118209782145171) (lf 3252619) (lf 118209782145171) (lf 118209782145171)) (node (lf 8855234388183685070992) (lf 116560312827956) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5839167571) (lf 972859989528608790) (lf 5839167571) (lf 5839167571)) (node (lf 958515) (lf 1153024869035114522) (lf 958515) (lf 958515))) (node (node (lf 34636696870927) (lf 12482723847) (lf 34636696870927) (lf 34636696870927)) (node (lf 9076653869361651826838) (lf 117660227125306) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 977398781112287384) (lf 1022421581366280248) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 13872496543863466164280) (lf 1153024869840420902) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 598021) (lf 3244321) (lf 598021) (lf 598021)) (node (lf 127005875364007) (lf 810734800788160542) (lf 127005875364007) (lf 127005875364007)) (node (lf 5033730115) (lf 9298113888429124780108) (lf 5033730115) (lf 5033730115)) (node (lf 66527500754985) (lf 7674674273965792755724) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 3288473615) (lf 3375445) (lf 3288473615) (lf 3288473615)) (node (lf 6936768500368374268044) (lf 139649520484396) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13758980235) (lf 1135032458745413732) (lf 13758980235) (lf 13758980235)) (node (lf 16980484301) (lf 8560009908611962896406) (lf 16980484301) (lf 16980484301))) (node (node (lf 12416393367) (lf 3359103) (lf 12416393367) (lf 12416393367)) (node (lf 12550824099) (lf 9298077846437966217268) (lf 12550824099) (lf 12550824099)) (node (lf 5973385299) (lf 1022435873004388378) (lf 5973385299) (lf 5973385299)) (node (lf 2056419) (lf 7010555469509138186272) (lf 2056419) (lf 2056419))) (node (node (lf 10671579287) (lf 786437) (lf 10671579287) (lf 10671579287)) (node (lf 101717040758936) (lf 1135009369001033786) (lf 101717040758936) (lf 101717040758936)) (node (lf 8389353557) (lf 1022431477239513148) (lf 8389353557) (lf 8389353557)) (node (lf 1153060609606975724) (lf 1153030368069730352) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1646745) (lf 3522861) (lf 1646745) (lf 1646745)) (node (lf 7046897705) (lf 138549069316126) (lf 7046897705) (lf 7046897705)) (node (lf 125908377182403) (lf 1135019264605880396) (lf 125908377182403) (lf 125908377182403)) (node (lf 8855486620552901755048) (lf 5903651735997144842254) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14027071633) (lf 3244381) (lf 14027071633) (lf 14027071633)) (node (lf 105015240155303) (lf 100067235512366) (lf 105015240155303) (lf 105015240155303)) (node (lf 936861435992506508) (lf 1022425976460066828) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16040911023) (lf 7969822184643240591382) (lf 16040911023) (lf 16040911023))) (node (node (lf 10671579275) (lf 11543830572) (lf 10671579275) (lf 10671579275)) (node (lf 16443187381) (lf 116560447045686) (lf 16443187381) (lf 16443187381)) (node (lf 12618104419557713788950) (lf 1022408385884373028) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7852564533) (lf 1153025968949411872) (lf 7852564533) (lf 7852564533))) (node (node (lf 10625756950164884619280) (lf 963882479503720524) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 9224227824150620029082) (lf 125358553464916) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17114521759) (lf 1022431477776384068) (lf 17114521759) (lf 17114521759)) (node (lf 17114783935) (lf 7969930289725995352120) (lf 17114783935) (lf 17114783935))))) (node (node (node (node (lf 1138823) (lf 3293449) (lf 8560226107782356140102) (lf 1138823)) (node (lf 95119098552483) (lf 1026940570868416602) (lf 95119098552483) (lf 95119098552483)) (node (lf 1135011022429913260) (lf 139652607492186) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 107598678076771388835266596) (lf 1152999579327774732) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 81000834017446539126980612) (lf 3359035) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452195) (lf 8486529181489698734110) (lf 11745452195) (lf 11745452195)) (node (lf 4899528773) (lf 1080980466855444564) (lf 4899528773) (lf 4899528773)) (node (lf 1941675) (lf 7969822180245194080270) (lf 1941675) (lf 1941675))) (node (node (lf 116560313385106) (lf 3375473) (lf 116560313385106) (lf 116560313385106)) (node (lf 62125695672337) (lf 9298122879135705120814) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192781) (lf 140754333843470) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057660081) (lf 7674566195271317061658) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12684894349) (lf 12080021509) (lf 12684894349) (lf 12684894349)) (node (lf 135802102669479) (lf 9298122883533751631926) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882133) (lf 1022418282294476848) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114783975) (lf 7969840206738331500580) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 188423) (lf 3227927) (lf 188423) (lf 188423)) (node (lf 56628540203047) (lf 138547525812344) (lf 56628540203047) (lf 56628540203047)) (node (lf 140200551866543) (lf 16107110512) (lf 140200551866543) (lf 140200551866543)) (node (lf 9076870068535266394310) (lf 8560009903114404757516) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9961448981879765196806) (lf 3211591) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 103915460059301) (lf 7822257251347178405932) (lf 103915460059301) (lf 103915460059301)) (node (lf 15638012101) (lf 1026940569861783642) (lf 15638012101) (lf 15638012101)) (node (lf 7315693645) (lf 7674539171474529533974) (lf 7315693645) (lf 7315693645))) (node (node (lf 7896026202252887867526) (lf 3449251) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1466419) (lf 125356405981236) (lf 1466419) (lf 1466419)) (node (lf 6107586579) (lf 140752723296278) (lf 6107586579) (lf 6107586579)) (node (lf 811091) (lf 1153025968546758682) (lf 811091) (lf 811091))) (node (node (lf 88521357615255) (lf 102263641866298) (lf 88521357615255) (lf 88521357615255)) (node (lf 66524279136297) (lf 126456320278586) (lf 66524279136297) (lf 66524279136297)) (node (lf 119311240331416) (lf 972878681226281016) (lf 119311240331416) (lf 119311240331416)) (node (lf 1040507) (lf 7010591507102250238000) (lf 1040507) (lf 1040507)))) (node (node (node (lf 335897) (lf 3195173) (lf 335897) (lf 335897)) (node (lf 8486322024707362447494) (lf 102265185058846) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14161584323) (lf 8486484170782192386124) (lf 14161584323) (lf 14161584323)) (node (lf 66527500738633) (lf 8560145011103226118156) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5435957261) (lf 3424599) (lf 5435957261) (lf 5435957261)) (node (lf 8707709974640019669132) (lf 918828890037256236) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698504387) (lf 1022395190134030348) (lf 14698504387) (lf 14698504387)) (node (lf 7584211047) (lf 7010510428015306260502) (lf 7584211047) (lf 7584211047))) (node (node (lf 1777817) (lf 3473791) (lf 1777817) (lf 1777817)) (node (lf 31339638579237) (lf 981883681256456244) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544308436063486623812) (lf 1022413883174158368) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1859763) (lf 8560081971703559094304) (lf 1859763) (lf 1859763))) (node (node (lf 105014031999119) (lf 15301927012) (lf 105014031999119) (lf 105014031999119)) (node (lf 94905178124558541550665770) (lf 117661435084876) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8389402701) (lf 140750105632828) (lf 8389402701) (lf 8389402701)) (node (lf 1139548161054703804) (lf 1153040263674527792) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1006739467) (lf 3244337) (lf 1006739467) (lf 1006739467)) (node (lf 15637749927) (lf 918821191845249054) (lf 15637749927) (lf 15637749927)) (node (lf 1026932878649893058) (lf 9298122900026426048596) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 909421) (lf 1153006176531857422) (lf 909421) (lf 909421))) (node (node (lf 1237139) (lf 3514795) (lf 1237139) (lf 1237139)) (node (lf 131404458762415) (lf 116559910174766) (lf 131404458762415) (lf 131404458762415)) (node (lf 1062963875027648652) (lf 140752723214348) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1974385) (lf 7231979443291280621590) (lf 1974385) (lf 1974385))) (node (node (lf 14698111123) (lf 1080958477629521964) (lf 14698111123) (lf 14698111123)) (node (lf 31339772796951) (lf 125356540198966) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441748119) (lf 1022420480512458788) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549813) (lf 8560172043696106668064) (lf 16980549813) (lf 16980549813))) (node (node (lf 88521290481808) (lf 1035940073541779532) (lf 88521290481808) (lf 88521290481808)) (node (lf 1548349) (lf 138552693194836) (lf 1548349) (lf 1548349)) (node (lf 6510288929) (lf 1022431477910601798) (lf 6510288929) (lf 6510288929)) (node (lf 17249059068) (lf 7674701321951836094524) (lf 17249059068) (lf 17249059068))))) (node (node (node (node (lf 1204363) (lf 3244301) (lf 8560262142076933308496) (lf 1204363)) (node (lf 125905692565667) (lf 1135026961925505114) (lf 125905692565667) (lf 125905692565667)) (node (lf 69823216705591) (lf 983136) (lf 69823216705591) (lf 69823216705591)) (node (lf 130307497435301) (lf 7010438364923710062604) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 13758472331) (lf 3506491) (lf 13758472331) (lf 13758472331)) (node (lf 12550758539) (lf 8855473070163815612446) (lf 12550758539) (lf 12550758539)) (node (lf 5436416069) (lf 1026938369496318038) (lf 5436416069) (lf 5436416069)) (node (lf 1859787) (lf 7969849201842958352398) (lf 1859787) (lf 1859787))) (node (node (lf 84022336846697872777953286) (lf 3482023) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 97318524526761) (lf 9298194936729743179822) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027432137) (lf 1022408384944848918) (lf 14027432137) (lf 14027432137)) (node (lf 141303419117745) (lf 8560027925209495666714) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 18144022454295) (lf 954862086109429812) (lf 18144022454295) (lf 18144022454295)) (node (lf 100617327796375) (lf 1144014369366736950) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769369) (lf 1022425978875985968) (lf 66526963769369) (lf 66526963769369)) (node (lf 16577781943) (lf 8560226089090658467876) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1237127) (lf 3162395) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952419553286) (lf 7527046288075924013086) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 140200551833759) (lf 17046683768) (lf 140200551833759) (lf 140200551833759)) (node (lf 9076870067985174806694) (lf 7969732107153134878732) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 96217938911371) (lf 3342663) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318390243469) (lf 117659287601196) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 1135026961187274842) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 6051252714582900473878) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214797335) (lf 3187075) (lf 2214797335) (lf 2214797335)) (node (lf 3959840803) (lf 138550545711156) (lf 3959840803) (lf 3959840803)) (node (lf 14295916691) (lf 1022408385213284378) (lf 14295916691) (lf 14295916691)) (node (lf 2023669) (lf 1153040262198132762) (lf 2023669) (lf 2023669))) (node (node (lf 88521357582479) (lf 13691314252) (lf 88521357582479) (lf 88521357582479)) (node (lf 11511025036863824265240) (lf 139650460008506) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12765696388194831515674) (lf 140752723574840) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2089211) (lf 7969840213335401267248) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1187975) (lf 3211559) (lf 1187975) (lf 1187975)) (node (lf 3288670247) (lf 116558836432926) (lf 3288670247) (lf 3288670247)) (node (lf 1613893) (lf 1035940071327137868) (lf 1613893) (lf 1613893)) (node (lf 108807751456828358694338600) (lf 1153049057351761932) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9731956877) (lf 3227993) (lf 9731956877) (lf 9731956877)) (node (lf 26941189316623) (lf 9298113870836938735660) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388872717) (lf 1022407284762116108) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927727) (lf 6789194535126662774806) (lf 7449927727) (lf 7449927727))) (node (node (lf 1269787) (lf 774706006386376734) (lf 1269787) (lf 1269787)) (node (lf 11363716797751741530148) (lf 1026919679140855860) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 134704738771141) (lf 1022421579755667488) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389599349) (lf 7674674284960909033504) (lf 8389599349) (lf 8389599349))) (node (node (lf 7010483411371519295630) (lf 1106040) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 94905178124557991190806554) (lf 126457528238156) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1794263) (lf 1022425979815510078) (lf 1794263) (lf 1794263)) (node (lf 1720444884832141374) (lf 1153024871048380472) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 10403029131) (lf 3391797) (lf 10403029131) (lf 10403029131)) (node (lf 12416589993) (lf 9298077834343338311710) (lf 12416589993) (lf 12416589993)) (node (lf 1630279) (lf 8855419056655101018196) (lf 1630279) (lf 1630279)) (node (lf 892971) (lf 7231844330904412749838) (lf 892971) (lf 892971))) (node (node (lf 14161207443) (lf 3457381) (lf 14161207443) (lf 14161207443)) (node (lf 105015105872015) (lf 125356003328046) (lf 105015105872015) (lf 105015105872015)) (node (lf 1712327) (lf 1022407284896333838) (lf 1712327) (lf 1712327)) (node (lf 13577312605488510992432) (lf 1153025968278323222) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 102815008776339) (lf 837765197262700590) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638307581975) (lf 138550679928886) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415303) (lf 1022435873675477028) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135041811574325428) (lf 1153030366995988512) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 11476967587) (lf 116557293027412) (lf 11476967587) (lf 11476967587)) (node (lf 68723570810925) (lf 125358687682646) (lf 68723570810925) (lf 68723570810925)) (node (lf 827491) (lf 1022435876628267088) (lf 827491) (lf 827491)) (node (lf 3162371) (lf 1153030368875036732) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 548871) (lf 3416479) (lf 1153035866567475262) (lf 548871)) (node (lf 8338730055520019054755) (lf 981902375571374166) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12685107373) (lf 139652339056726) (lf 12685107373) (lf 12685107373)) (node (lf 1892579) (lf 140751984681048) (lf 1892579) (lf 1892579))) (node (node (lf 13624270987) (lf 3424567) (lf 13624270987) (lf 13624270987)) (node (lf 3154485291) (lf 9298113863140357341214) (lf 3154485291) (lf 3154485291)) (node (lf 127008023060679) (lf 1135023662652194900) (lf 127008023060679) (lf 127008023060679)) (node (lf 811051) (lf 8560027918612425900046) (lf 811051) (lf 811051))) (node (node (lf 1482899) (lf 3260777) (lf 1482899) (lf 1482899)) (node (lf 8781505959783715651726) (lf 7822338317239982850094) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040730767) (lf 1022420479036063758) (lf 16040730767) (lf 16040730767)) (node (lf 132507192074449) (lf 8560226081394077073430) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10805797005) (lf 981880385338818606) (lf 10805797005) (lf 10805797005)) (node (lf 105015777091763) (lf 9298077847537477845046) (lf 105015777091763) (lf 105015777091763)) (node (lf 118211661586583) (lf 846767996055027750) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 1153049058693939232) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1597603) (lf 3211535) (lf 1597603) (lf 1597603)) (node (lf 810742502202319010) (lf 138547525812320) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 69823216672815) (lf 15301804132) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892455) (lf 6051252709085342334988) (lf 1892455) (lf 1892455))) (node (node (lf 918828891648401546) (lf 3178821) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 33538393350157) (lf 98967589650476) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047159881) (lf 9298194958719975735382) (lf 7047159881) (lf 7047159881)) (node (lf 9224444023323630321834) (lf 1153035863346249742) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 100615985504407) (lf 3473779) (lf 100615985504407) (lf 100615985504407)) (node (lf 132503030833297) (lf 837768493180338228) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178579089) (lf 1022424877619511318) (lf 132505178579089) (lf 132505178579089)) (node (lf 9445818464106941382832) (lf 7010591495007622332442) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 34636831121423) (lf 1144013270459334708) (lf 34636831121423) (lf 34636831121423)) (node (lf 9076653869361651925158) (lf 9372080996614564446262) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441764553) (lf 140754334122032) (lf 119311441764553) (lf 119311441764553)) (node (lf 66528305946681) (lf 8560118003799113007142) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 139269) (lf 3522847) (lf 139269) (lf 139269)) (node (lf 100617059360931) (lf 95668115193886) (lf 100617059360931) (lf 100617059360931)) (node (lf 9371806279240076607646) (lf 8412670172889455689804) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 62129454243913) (lf 7969786150348663422988) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1187857) (lf 3244369) (lf 1187857) (lf 1187857)) (node (lf 130304812884133) (lf 131952938975276) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679563) (lf 1135033558256894048) (lf 1679563) (lf 1679563)) (node (lf 16980484325) (lf 7231844335302459260950) (lf 16980484325) (lf 16980484325))) (node (node (lf 5973155865) (lf 3441021) (lf 5973155865) (lf 5973155865)) (node (lf 12550856883) (lf 8412634130898297126964) (lf 12550856883) (lf 12550856883)) (node (lf 14698569875) (lf 1022424877887946778) (lf 14698569875) (lf 14698569875)) (node (lf 2023651) (lf 6789149504627947126816) (lf 2023651) (lf 2023651))) (node (node (lf 12819112095) (lf 14630469637) (lf 12819112095) (lf 12819112095)) (node (lf 101717040857256) (lf 8855392020763685584954) (lf 101717040857256) (lf 101717040857256)) (node (lf 6510305357) (lf 891816086956720188) (lf 6510305357) (lf 6510305357)) (node (lf 8389500989) (lf 7674728336952530599984) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 1384593) (lf 3391789) (lf 1384593) (lf 1384593)) (node (lf 7046766629) (lf 126454441230366) (lf 7046766629) (lf 7046766629)) (node (lf 97926681115943860034904068) (lf 8855473095452583051340) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 132506789388457) (lf 7010438366023221690382) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11879456909) (lf 3440987) (lf 11879456909) (lf 11879456909)) (node (lf 97318524510375) (lf 8855473077860397006892) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724033677) (lf 1022420478901846028) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194287) (lf 1153018271696814102) (lf 16175194287) (lf 16175194287))) (node (node (lf 10404224882845061103626) (lf 783720902222528556) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 103916265447589) (lf 102266795671606) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 1044959918857977888) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 7674701306558673305632) (lf 8389566549) (lf 8389566549))) (node (node (lf 10625756950164884619280) (lf 17046683655) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 105015911276699) (lf 117661971955796) (lf 105015911276699) (lf 105015911276699)) (node (lf 17114554527) (lf 140750239850558) (lf 17114554527) (lf 17114554527)) (node (lf 17249067247) (lf 7674728341350577111096) (lf 17249067247) (lf 17249067247))))) (node (node (node (node (lf 286739) (lf 3211529) (lf 8560226106682844512324) (lf 286739)) (node (lf 88253503491431971867082756) (lf 117655797940229) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139100905971885) (lf 131956025983066) (lf 139100905971885) (lf 139100905971885)) (node (lf 57731139018789) (lf 5903597691702104670220) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1155085) (lf 3277113) (lf 1155085) (lf 1155085)) (node (lf 11611234467) (lf 981871586628550686) (lf 11611234467) (lf 11611234467)) (node (lf 15503909063) (lf 8855473099850629562452) (lf 15503909063) (lf 15503909063)) (node (lf 1941731) (lf 7674638246268285353998) (lf 1941731) (lf 1941731))) (node (node (lf 1745049) (lf 3391851) (lf 1745049) (lf 1745049)) (node (lf 62125695688749) (lf 8043735274921919152174) (lf 62125695688749) (lf 62125695688749)) (node (lf 1958031) (lf 1022435872199081998) (lf 1958031) (lf 1958031)) (node (lf 132507057856721) (lf 6051252716781923729434) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12684845197) (lf 1080959577141149742) (lf 12684845197) (lf 12684845197)) (node (lf 105015777091735) (lf 8412679167994082541622) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076770979996205891734) (lf 1022435873809694758) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798679) (lf 1153018272636338212) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 565253) (lf 3326223) (lf 565253) (lf 565253)) (node (lf 1026919682631073957) (lf 1135033558995271782) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 105015911309471) (lf 15436021862) (lf 105015911309471) (lf 105015911309471)) (node (lf 131407277777063) (lf 7231844329804901122060) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81604190059559036492267526) (lf 3293509) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 90673421238057828838834188) (lf 810742497369554988) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638012103) (lf 1035947767908532314) (lf 15638012103) (lf 15638012103)) (node (lf 7584194637) (lf 6493947550754970746902) (lf 7584194637) (lf 7584194637))) (node (node (lf 118209782210711) (lf 3375481) (lf 118209782210711) (lf 118209782210711)) (node (lf 1080961229026328720) (lf 117659824472116) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6107603027) (lf 1022435872735952918) (lf 6107603027) (lf 6107603027)) (node (lf 974947) (lf 7674701303260138422298) (lf 974947) (lf 974947))) (node (node (lf 34636696838159) (lf 12483354682) (lf 34636696838159) (lf 34636696838159)) (node (lf 9076653868811560468630) (lf 119859250413626) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311374647448) (lf 1022424879901212728) (lf 119311374647448) (lf 119311374647448)) (node (lf 13872496543863466033208) (lf 7674701309857208188966) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 204817) (lf 3277089) (lf 204817) (lf 204817)) (node (lf 6715398561535624495238) (lf 8855247890182446678046) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5033746499) (lf 9298122895628379537484) (lf 5033746499) (lf 5033746499)) (node (lf 66528037642341) (lf 1153022669072302092) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5435957263) (lf 3424597) (lf 5435957263) (lf 5435957263)) (node (lf 8707709976289488486564) (lf 8043699245025388494892) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663171) (lf 1135033558257041510) (lf 1663171) (lf 1663171)) (node (lf 16980484269) (lf 1153009475603660822) (lf 16980484269) (lf 16980484269))) (node (node (lf 14563877015) (lf 3383707) (lf 14563877015) (lf 14563877015)) (node (lf 12550824083) (lf 7896161325630509187124) (lf 12550824083) (lf 12550824083)) (node (lf 48933972369477) (lf 1044959918455324698) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056403) (lf 7231916398394055458848) (lf 2056403) (lf 2056403))) (node (node (lf 105014032031887) (lf 786439) (lf 105014032031887) (lf 105014032031887)) (node (lf 101716906541208) (lf 9298185936127558189114) (lf 101716906541208) (lf 101716906541208)) (node (lf 8389353549) (lf 972880880249536572) (lf 8389353549) (lf 8389353549)) (node (lf 9445872513900345131196) (lf 7969930285327948841008) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1646761) (lf 3457327) (lf 1646761) (lf 1646761)) (node (lf 11342766245) (lf 139648580960286) (lf 11342766245) (lf 11342766245)) (node (lf 117111747322053) (lf 8412679184486756958292) (lf 117111747322053) (lf 117111747322053)) (node (lf 1049465172316979368) (lf 6493947546356924235790) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14027202705) (lf 3277149) (lf 14027202705) (lf 14027202705)) (node (lf 97318524477583) (lf 9297978763947629002798) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707800064226900869260) (lf 1022431474018287628) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2089199) (lf 8560117995003019984918) (lf 2089199) (lf 2089199))) (node (node (lf 12550660251) (lf 954857688062918700) (lf 12550660251) (lf 12550660251)) (node (lf 12685058213) (lf 117659958689846) (lf 12685058213) (lf 12685058213)) (node (lf 12618104419557713690646) (lf 1022413883442593828) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 7852433461) (lf 7305793446681575456800) (lf 7852433461) (lf 7852433461))) (node (node (lf 1297089471455625232) (lf 981896878013235276) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 9224227824150619963546) (lf 126458065109076) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2089119) (lf 1022435875822960708) (lf 2089119) (lf 2089119)) (node (lf 17114718399) (lf 8560226100085774745656) (lf 17114718399) (lf 17114718399))))) (node (node (node (node (lf 1204359) (lf 3326217) (lf 1153035867104346182) (lf 1204359)) (node (lf 99517145063587) (lf 1035947770123173978) (lf 99517145063587) (lf 99517145063587)) (node (lf 1564735) (lf 15301640288) (lf 1564735) (lf 1564735)) (node (lf 130307766132933) (lf 5903633720499123699724) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 9887797121270128132100) (lf 3391803) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12550791339) (lf 8855464062964560855070) (lf 12550791339) (lf 12550791339)) (node (lf 5436416071) (lf 1135023662652391508) (lf 5436416071) (lf 5436416071)) (node (lf 1958115) (lf 1153022669206519822) (lf 1958115) (lf 1958115))) (node (node (lf 1237015) (lf 3408241) (lf 1237015) (lf 1237015)) (node (lf 11215841098488869093392) (lf 981880382721572910) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396644407632368042000) (lf 1022401787874983958) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 141303419314385) (lf 7969714100451206758426) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1548429) (lf 12080021511) (lf 1548429) (lf 1548429)) (node (lf 135802102669463) (lf 8486484158687564480566) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769431) (lf 846773493613166640) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114783959) (lf 1153024869706203172) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 319495) (lf 3277079) (lf 319495) (lf 319495)) (node (lf 88858040197222780681601030) (lf 6641602572536254922782) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 140200551866527) (lf 138554572243056) (lf 140200551866527) (lf 140200551866527)) (node (lf 9076870068535266394278) (lf 1153009474932572172) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9961448981879698046982) (lf 3227975) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 95119232770189) (lf 837764095133827116) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564335817) (lf 9298185953719744233562) (lf 14564335817) (lf 14564335817)) (node (lf 7315693613) (lf 7969687076654419230742) (lf 7315693613) (lf 7315693613))) (node (node (lf 7896026205551489900678) (lf 3473785) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3691421747) (lf 126455917625396) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 140754333909014) (lf 14430150867) (lf 14430150867)) (node (lf 811059) (lf 8560172040397571784730) (lf 811059) (lf 811059))) (node (node (lf 88521357615247) (lf 1026922978682372154) (lf 88521357615247) (lf 88521357615247)) (node (lf 66524279136281) (lf 131953878499386) (lf 66524279136281) (lf 66524279136281)) (node (lf 1794139) (lf 1022435875017654328) (lf 1794139) (lf 1794139)) (node (lf 1007707) (lf 8560118009296671146032) (lf 1007707) (lf 1007707)))) (node (node (node (lf 598041) (lf 3227941) (lf 598041) (lf 598041)) (node (lf 8486322024707295297670) (lf 837756398552432670) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14161600707) (lf 981896877006602316) (lf 14161600707) (lf 14161600707)) (node (lf 66527500738601) (lf 1153029266142167052) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 3288604689) (lf 3490135) (lf 3288604689) (lf 3288604689)) (node (lf 8707709976289488437388) (lf 9298077842039919706156) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698504331) (lf 1022399588180606988) (lf 14698504331) (lf 14698504331)) (node (lf 8523751535) (lf 7305658333195195957270) (lf 8523751535) (lf 8523751535))) (node (node (lf 12416458905) (lf 3506559) (lf 12416458905) (lf 12416458905)) (node (lf 33538930286629) (lf 1135006070466150452) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311307530437) (lf 1022418281220735008) (lf 119311307530437) (lf 119311307530437)) (node (lf 1728691) (lf 1153018272367902752) (lf 1728691) (lf 1728691))) (node (node (lf 10671546511) (lf 15435874309) (lf 10671546511) (lf 10671546511)) (node (lf 94905178124558541550665754) (lf 119860458373196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389304397) (lf 140752723607612) (lf 8389304397) (lf 8389304397)) (node (lf 2089087) (lf 1153049059767681072) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1812045835) (lf 3260721) (lf 1812045835) (lf 1812045835)) (node (lf 11879653541) (lf 8412634118803669221406) (lf 11879653541) (lf 11879653541)) (node (lf 1026937276696404162) (lf 981901273442500692) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 893027) (lf 6493974567954688507918) (lf 893027) (lf 893027))) (node (node (lf 1269907) (lf 3375461) (lf 1269907) (lf 1269907)) (node (lf 131403519221903) (lf 117659421818926) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027415751) (lf 140754333827084) (lf 14027415751) (lf 14027415751)) (node (lf 62129856913457) (lf 7674701301061115166742) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12550627467) (lf 1135001673158066220) (lf 12550627467) (lf 12550627467)) (node (lf 34638441930791) (lf 126456051843126) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384967) (lf 1022424878559035428) (lf 14564384967) (lf 14564384967)) (node (lf 16443547861) (lf 1153029267484344352) (lf 16443547861) (lf 16443547861))) (node (node (lf 1335331) (lf 1080976069815566412) (lf 1335331) (lf 1335331)) (node (lf 33539064504365) (lf 139652204838996) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510223393) (lf 1022435875957178438) (lf 6510223393) (lf 6510223393)) (node (lf 141304291885296) (lf 7969849227131725791292) (lf 141304291885296) (lf 141304291885296))))) (node (node (node (node (lf 1335435) (lf 3260685) (lf 1153040265822011472) (lf 1335435)) (node (lf 125906229436579) (lf 125353386082400) (lf 125906229436579) (lf 125906229436579)) (node (lf 34638576082975) (lf 16912449632) (lf 34638576082975) (lf 34638576082975)) (node (lf 9003074085041039229124) (lf 8559964867118130970636) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 112711552835723) (lf 3522875) (lf 112711552835723) (lf 112711552835723)) (node (lf 6862972516324592599178) (lf 1035914783767707678) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5973286981) (lf 8486529212276024311894) (lf 5973286981) (lf 5973286981)) (node (lf 1859755) (lf 1153025967741452302) (lf 1859755) (lf 1859755))) (node (node (lf 84023517438318590189256710) (lf 3539313) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 97318524526737) (lf 9298239972726016966702) (lf 97318524526737) (lf 97318524526737)) (node (lf 16174948557) (lf 1022413882503069718) (lf 16174948557) (lf 16174948557)) (node (lf 9445818464107210014928) (lf 6789194537325686030362) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 18144022454287) (lf 981883683873701940) (lf 18144022454287) (lf 18144022454287)) (node (lf 105015642742935) (lf 8486529194683838267446) (lf 105015642742935) (lf 105015642742935)) (node (lf 103971162662587912732344344) (lf 1022431476434206768) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16577650871) (lf 6789194543922755797030) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1368199) (lf 3195163) (lf 1368199) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 8043555122140730982430) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1144019321196298414) (lf 139654889193596) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1908841) (lf 8560027917512914272268) (lf 1908841) (lf 1908841))) (node (node (lf 10671480971) (lf 3162443) (lf 10671480971) (lf 10671480971)) (node (lf 130304007577765) (lf 119858310889516) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107537483) (lf 1035953265466703968) (lf 6107537483) (lf 6107537483)) (node (lf 16175177957) (lf 6125039690877872898070) (lf 16175177957) (lf 16175177957))) (node (node (lf 3825410071) (lf 3219847) (lf 3825410071) (lf 3825410071)) (node (lf 3959840787) (lf 139650057355316) (lf 3959840787) (lf 3959840787)) (node (lf 14698602707) (lf 1022413882771505178) (lf 14698602707) (lf 14698602707)) (node (lf 2056437) (lf 1153049058291286042) (lf 2056437) (lf 2056437))) (node (node (lf 105014166282391) (lf 14227767301) (lf 105014166282391) (lf 105014166282391)) (node (lf 94300641405253634983526424) (lf 7822338323837052616762) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14698569883) (lf 140754334187576) (lf 14698569883) (lf 14698569883)) (node (lf 2056411) (lf 8560136023695180660784) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1253511) (lf 3227943) (lf 1253511) (lf 1253511)) (node (lf 3825541159) (lf 117658348077086) (lf 3825541159) (lf 3825541159)) (node (lf 55531042086981) (lf 1080976068271931468) (lf 55531042086981) (lf 55531042086981)) (node (lf 132506789404901) (lf 5682272792713718054926) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10805715087) (lf 3277145) (lf 10805715087) (lf 10805715087)) (node (lf 34637904994319) (lf 981879283209945132) (lf 34637904994319) (lf 34637904994319)) (node (lf 5436448781) (lf 1022408384273760268) (lf 5436448781) (lf 5436448781)) (node (lf 8523735087) (lf 7010555464011580047382) (lf 8523735087) (lf 8523735087))) (node (node (lf 32437673615379) (lf 10604306462) (lf 32437673615379) (lf 32437673615379)) (node (lf 11363716799950764785700) (lf 9298185932829023305780) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 14564368581) (lf 1022424878290599968) (lf 14564368581) (lf 14564368581)) (node (lf 8121131109) (lf 8560118000500578123808) (lf 8121131109) (lf 8121131109))) (node (node (lf 1318945) (lf 16912449541) (lf 1318945) (lf 1318945)) (node (lf 105016045559987) (lf 131955086458956) (lf 105016045559987) (lf 105016045559987)) (node (lf 17114554583) (lf 1022431477373730878) (lf 17114554583) (lf 17114554583)) (node (lf 1720444884832075838) (lf 7674701319752812838968) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 11476770955) (lf 3424565) (lf 11476770955) (lf 11476770955)) (node (lf 15637815465) (lf 7896161313535881281566) (lf 15637815465) (lf 15637815465)) (node (lf 12027664485213765386246) (lf 981901275053113428) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 909411) (lf 7674566188674247294990) (lf 909411) (lf 909411))) (node (node (lf 12013756563) (lf 3424615) (lf 12013756563) (lf 12013756563)) (node (lf 131403384938639) (lf 126455514972206) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040730823) (lf 1022408384407977998) (lf 16040730823) (lf 16040730823)) (node (lf 13577312605488510795824) (lf 8560172038198548529174) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 102815008776331) (lf 11678048302) (lf 102815008776331) (lf 102815008776331)) (node (lf 93696104730989123407855654) (lf 139650191573046) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441649815) (lf 1044959919126413348) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 8560226086891635212320) (lf 2023543) (lf 2023543))) (node (node (lf 12013838499) (lf 1026937272333533268) (lf 12013838499) (lf 12013838499)) (node (lf 1423171021246464044) (lf 126458199326806) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 843875) (lf 1044959922079203408) (lf 843875) (lf 843875)) (node (lf 3195139) (lf 1153035866433257532) (lf 3195139) (lf 3195139)))))))
set_option maxRecDepth 524288 in
private def p36769 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c28c9c7bd0f820bcc221519194aa463e2148b66a31b1b6c315518b9192244c4274811925a204402d48519196079c4518850a2af455c02d5189948e108452a5187904a24f44249094a30b0534038518385da09428c0c8d9106324f4418515d82ae4572491c94512461cea8bfd17f15660fe4553517f87f60ff4592517d83ce459e8b38834a2f7127c2d24cb1a2c2203a46ec8dd125a320642681ee98c317246304c778b9e17244f94c5198ee175c6284c618b9e17346224c59981217345f54c4d98b2313463085cb190d31362e285c7189931666588c590ba2320284bc14f0261206e84b881aa2f330fc2108b02a2cb459461f4887926a221a8bbc5230e4945d63b69173926a2496492873aa2e30d6443ec94510f945be424916d927a20928b5c1e722d323748b3c92d109945965dd841d16f9458e4629161927e206a8afc15922bb03ac038515b81da01c250aca1500e1456650f80709027016c40988dea2af204449688c6a2ab00ec1854857925a215a8a9c0e300e145460ad8070a29f1b9c183514d827e051c2b6502b8f7640aa89fc3d9227e16f28a5c3af074e03e40a68132a293098c1075147a24a170c35385470a8a4516149828f0051450e0b79035880e40d28a0c34f069a432a86cc7bd0de2436289fc89f114a23aa89ec7bd0f2a1ba43f8513b8f72107447950ab8f7e42aa89cc7bb215544de07581f4a207440c3f848d5926a235289ac6d70f164342899c0ef00e144c6452889e9203247448050ad8f721074856512f8f720cec20d83d4929b253444a87db8f6a1f6c39983d4a25b416c4a0512b81de14a4894c06f0665449e3c486db0fb1449634e87530b85448e335912184fa0f3a88fc51f0a21447626384eaa23712d40385119899614e42e151178f82409c1f89029069a0d3c866511588161f043b9902b0fa2444e36087f8a0ab1f043e887d30e8a415241ec93d10794446427910f9026016a813c7c10d4a0a6c14e9026a21b2134446c92d1119442e13d8670912323c444851098a6215b2883c6330cdd4416361871ea2071d2c1f549118dae1f62345c9110d15440636284d121c943fe373830292871d9c5a84807900e250a405c80b12821f2287ec2970d4d43ee86586a6a1f311c427550f782de16ba871c56b0fb2438c46a50f38da243ca87ac291080e43ce05282d291c7253c47147df8f6a1f7a878c48f204943be3b987d0a0a71f0482948f38f1a1f72404c80911e543b607c8138a1d7164c2b645af8f820d1c21783ec8b5716ac03685aea1d314ec29e8028865f09fc194432b865e019c1954ed58236109411a8ed4a1cf1b7c3da878d084e1f6a872c6e50d4d438e49a8952a1c3134c2678028a1bf1ed43c486db0fb5437630386eb091e1e6c31e50bf898e42fa86dc7f30fe1436621a87f0a1af10ec3f850d584ea09bc31050d38c0e182c12850d187921f62486c80b121a1a2a474c80911d1433e4a288e4a19b135c26a8028a19713342648028a0b3416447250c98eb2022c22c8101005123fe47f8952a18f18243058028a18b1b343e950c39286251448b50c1a05a245285fc6d1210142f636b90bb8f6a1f6a85cc6050ee21b1c31050b781860a5c2198306a16b18143659080a16742944a648ff926a23fa858c287061e0b8a851c7e121460b8a857c0a505a942b619d83d48fb31ed43ec50ab8ee61f32854c15b079d429e47190a5929e2502437c91d10dd0b963da828b08420b943f090a390de24744aa50a1849e1bb4129509f81ea045284ec3c100b6223c409c9131025426e1a5875901fa0ea2178c03f0c5e0bc4128509984de07ec1155097927e212a84ac0d103c9424e1a183eaa12304c43cf8132a04b1e7481245738ae615e43ac508fa11e3d2c1368f54a11f09a41358f5ea11b054c03850778c6612bc83b508b83f608a2844c3fb112d4216138826f059d3de68428f75093a3dfa7b7cf6f092e12547b84f6f9ef212747b7508784020a7a842c4a509423dc2841c5092106124427e845109d5420e25484ab09d542063e082910d4d41de01f9076a0ff00fc1398070a0fb09a41de507b851a1b4483cc4cb0d4d41de1298027092141d62c485830eb141ce02084af00e141c67c386f91f0141be25c87170ce1215649f8854a0d709bc835506d82ae07d2835c03f03f6094a459c93d116541a63dd86c70ee21f3a833c7b50f1a10a43f05065897201c2831c6770cfa1cec1ea9061924a24d444c505f80ca16b282ec52d0b2615aa82dc94f112941664038950a0af1ed421086df05161f7c82183d8a07717f43b686b72075415634a83ea8c3f181430f505387da0fbc3a286950fa9414641a892d1051413e3cf8758a09b1efc26585c2a0971eec36684cb0faa1d0c2e1504982c60f720d8c11b0361411e2358028a08b18142388624a07f1da435d83fd0f9140e63da9044912f1ed481f880b128240e444b880712a241163ee87df0e5619d43e4503987ae1cb481c504392a241064a28896a07f1ed444a894d07ae1ccc3ee503d86720f5281dc20d0c2940e61ec867d0f9140de25a8670a06b0a441f7503387661eba487c34708890f263458951128a243a1e3c3c900d60f1a818c75d0d721f22817c33b07b540b64a7894ca0571dcc3ea50298b861d5c1f850278b8615142a38028a04b181c376824d0c7919ae032806b066519a6334806f0cd5) (ReplayFast.packedGroup 6 0x18d413a8672a45314dc2b25227833a3bf205cc29901720c1a912c8b51152118a911c275049d48860a983c4a43f1184451805aa43b16542b5521b8d8e1dc43e652198ebe184290bd0490a2148567c28f7d0ad23b3a909c7b508460ce485d921192462542907c297061548361d88370a3cf1b1c8f3520b81060312904c8071261481e0a68130a40b056c2da52038ebe190c3d6520185220fc28ffc40307e147f613e83c4a3f70c1c184829504a547e68ee8952a3ef0a5c1f551f58846227c47251df8d92477a8f9cf871f0a1ea47b051f1901e0c6643c8318a2bb1ad48ae51ef844a0dc28f6c8a908c147ae29c84710ac947a63ff8826a3cf1dc430f51e5898e43e636490f8a3c7058c79e51e18d921ddc8efc4710c3d477619c9172a39715dc2d951c58d9a1f328cfce83034a39aa8cec27f0cd9463607c8130a3071d842cc87aaa2bb117c308514b8d9e0caa8a4c5970f55451e14583dca27f09fc338513591aa15aa7d9cfb30c524062881c4510921436e32187aaa1af16543d550b180564672857c7bf228d428e3dc913ea1071ed489a50638f6a428a824c03b23b940f618f91caa05f18148e25029a376452a33cc67920c5253e3de910285cb1b7c172494d8082420a4a2c7c1205124fe3dc9048927b1ed48ef47e18f6a1f8249ac7bd129924ce3de90d6925b1f048cf492b8f7240f2494c5ff2319249e01f9182924309f48ae491d805a452248dc6d92161244e36890ae920f1ef486d48f38f6a23ca1ecc7b907b118462fe86108c5717fc3154211805a0842109c02d0425083e016820e88c700bc2314461805e1182232c02f08c902560158094812f00ac04b409180560242049c02b012502660158098824300d4090411f806a047a092c0350249048e01a8122823b00d408e40af806602ba059c033016502c601980b0816f00cc05b40b5806602d211cc037047108ee01b823a846f00dc11b423f806e08fa233c02f08cd08f601b823c920b1ee4817448180721202241c039090511fe01c847e890b00e424247dd8f6a1f72316c5ff0c59219e4a2886691f3251447c4817929e205a468c94f11a1004e4898012915b244c456481f9226207a47ac913120d21de48988769057244c41548c99226232245cc913117120064968800916f24b448248ab925a22aa42fc92d10bd20d64968834914b24b445b4883914a220a436c8a510d9211e452884691af23d446b484591ea2112345c91d0d15242e48e891a91f724d4499487f926a21fa467c935119d22c649a88fa9147228c45849099146242a470c8a311c1232e45188ca917b228c45e48f191e2242243cc8f110f12186478886090b323c442c47ff927e1ffa454c93f115120fe49f883e898b24f426247fd927a1ff242dc93d10b51cee495873a918324a439d48bf924e1cea40bc9210e75131645f84c4902b2304262405b902e016a407c81500b52036407805a9007203402d40139006004a402c8050025200640080128fff1ffc009489f913e22944ac90ba91cb108c0b183d70e721ed41ec86890e661a0c85d8951128a23942de43d58f720f521eec7b907b90f5e3dc83d687b71ee41ed50318f6640c22dec7b70b79184e2fe86128c2b17f430a5097807a425a8cdc7bd233546663039198a3731b0c8dc50f58da243d281ac7c12069450e3e09142a12300f484842f184e20bc2850c03f214143be3dd90eea1ab181486a50b78de642da876c03d21d943163dd90c4a1271f04849508b84de422a83bc27520ed41be140906e849f00fc1274251807e0942129c03f04a5095e01f82568923010424847f18f7a1fc212ac03f04a90fce3e083f28b871efc2e147d18f761f42103c60b040d116e304845a8c7b181c31e4133807a04ca09ac03d026904e601e8138826f00f409b40c580760312098c03d0261188630286208c471814311463b8c0e18ea31cc6070c7118de30386368c6b181c31a43eb8f820faa1f6c7c107d90fbe3e083ee87e31f041f8503f8f6640fa312c6050c491f563dd87d48fa71eec3e947cf8f761f3a3e6c7bb0f9944663df9118a24b1efc89250d3807e434a720c2a7054639028efc42b0fc11ff63fe8012a3bb03140428087810e1a9a8edceab033e3cfa8ecc5971e15475e7eb8fd50f523ee28eacc3716060c3c56544578922182422b8758a3a71a7c14e829b0eb2150e2a08543005147467b28fff0bf240028e7c69f0d3a023486351cd874e07641d551cb851a038c074830520d60b428e4c2e905ce0e9a8e3c6b7041a0aaa3f0c6dd0f121f828e2c60b0d3e08ac1684ca78f121e2c65351c39d3e0b747d851c189a602fc04651bf82b60f128dec061003208aa8ddc03d007e0eba8dcc6e50a3e1c928bbc6e522ed46a644f88a52351202e3d9880a8f2317fc36e8791046a18b244ac7b3112946de43d835ea36b1d9435987c98f661f228d9c88110d7247443551b185220b5281ec28b207946be15986a685c708c418682e2a14b1b84390494d8862466a44ac7c9214a2532405c80b112946b61a88758a3571ee4145841907a946a64ac90dea34f0d6447ec8fd123a22028d2c8fb126a21a28d1c69b0e49249649a852b124932c62518cb0a0c3418439d51a184b63642658ccb100b5467e17582f307e5467602d8cb10131466e37187f0a3331b8431b5197868e0e9a8cac91d11f92096019893d104a)) (q (ReplayFast.packedGroup 6 0x1c5638a870d0d4d4fce93f8952a7e31e3485d539da73a24ba9f7c279045d4fb64158842a58714dc9614729a46a1f62393c7290d1a1c9a9f5c3b31fe54fa60a58132a7cf1d5c2df902707e54f9619b8793102d4f8e4a4890b0df54f863c587d8a7bf16fc88b4c81902232029eec64f0f554f6e1ab8612a58b1f0496250458eee41129ecc7f30f9d4f5e9d3861290e7034c18b809122c221ca9ead3a70f554f4e85d868307a94f4643f835aa79f1e6c31a53cd868e0faa9e5c20d117e465430953c98d1622fa9e3d2f721754f1623d8fcaa78709ec11753c1896a11ea9dfc337102d4ef63de879927770d043ac53b98dae1abc28a86faa76f0a241ea53b58c7e0c3437e53b38c7e47829d8c1fb049d2b6e36b87810c9e2b6c85d41b1885206c2906c95512a6465447d86130f5a0824906539fa73e25529d7c2250d960b3a47cc8f9122d4c7698e8952a75b193c30993aba74e1eb29d4c64f0c214e9e47c8930a583465496053a582b24e8e07681f4a7431904308539f92161bf29ced02d0fb14e6e3b483f90f914e660c09118a52b05ec88c52858a7e4132570c6cb25092b7e3e0929495b7430437d4ad995b62b7c56c85c915b92b7e2e285d315c12b6e56d8adf0b9a2b929cbc1a926714e561708236a727032c0cf81e4a72304d407dc0fd01f61d629c7c4c70de64db29c6c47f105f22f4417538b852a09249c4c6ed06054e1e9bd880289eb053c2bf813289df1a3434c84ee89db13d434984ec90a303644288516a70b0d3414d83f0a70718a411c5381843a4dfe3658620a6fb0014049537b9062216c08e823703360b6406246178c2e139423a470f8d2a1a942784707897214a438787070d4d237602c805500a223742cf537986d604529bbc4bb0cde189433886bf0cdd4dd645e883aa6e701ac2d9537181de14a2811c0650b653ece7d99022a5af01ac96b536f823a003c11b536d8da24a7a9b5c1590b654da63208ca4a6cf01e44125365893620429b1c06f06614d863ce86ed049a18da9afc6930d4a0b3a9aec6cf09d31dd43ea43ad89c613a435343a5875a1d2c1d2455d8aae15743ac535b898e13c2991c0dd26454d6630d8476a6af03fc3ac535583fe08aa9a9c61904554d462b385aca69f0e5c1c58758a69b0e743ac534b90b220829a4c00901254d1e109934584764d0e42d8852a6830dec0fc823aa67301d499c533fa2c2209a99ecc2117ca175461f533b983a2f842ea8c3aa67302c499b8826908303cc0b4811f106a210299bd16101254cd60b4883d10311f6e3aa874707551cde3dc872f0d16226c4aa87da8e5f1cbc39b9333a1764cc682183d4a65f09dc115532d84f208a2995c1a3027a4c2c0798829106a047a994c61b08f54c9e3e087bb264b45fc59e8acb07ee2eea991c07b014d4c86263923ea63f30c4657ccaf190a172463d4caf8ba61734657531d91f61eb298dcac907f62ee298cc7850b2e15aa98bd06112554c5640b892ea6271ccc1ea531181e60472987c0cd01963d42986c15306d20f3a985c07901614c2606c80cf1ced4c1e41a811ca60b1b7c1458894a607128c6ff53019bee363c3148e04a5ff0384179919320914bf61c7814d07994bee35d87670f9123fe3c490df11fe24a297cc4eb220712a488152f791f6254a97ac1f9041d4bce15e8228a5e30bcc0708328a5df1f041a3904ea5db1d141f852d5868e4b52975c14b026d4ba636f90ba9cf706a473d52e78eea10141a187cf25cb1a541f852e3868e0ea2970c29725314b7e133910ea5bb10d414b90d90e960fca96dc52d25154b661a3843107d94b5e0328330a5ab10b4969c29707e5168688785a0a5a31e043ee47e9886a1fa22d0c8df0b414b3e12683aea59b03e409952cb8522101c1f552c98f3210c43f852c788462eda962c3470eb14b0e3bd8758a0c71b7c83152c18412184a95fc6eb0f36123c31a52bd897619ca95dc20d0eda184a95cc42911e54ade19b9172a56b1a241ee52b388561f72956c42b25594ac62fe9172a55f0fe449552ad8dbe1f7a955c3b1075124ce3cc86f112654aa63c19172a54f0d2412852a5883e0a2c49f52a3851a0b4a950c7790eb14a7e14686a6a53b058c1ed529b841a0d62925c4030686492c94b52998806424a94bc40325054a561a191d321254a4e87086a6a3df1de48f75291a3a60fc2947c7790c3d4a3603d8028a517046c944c5950ad94a1e0a48130a50b0894310528386860fb2940c29d07dd49fe47d87aea4fb06740d08ef8a4f704e487680fb07d9444688881e4a4f301bc03585b4a1d714b487552778d4a0b4a93ac11b0f264422939c33b07ad49c60a78136a4df09cc12a50c98c7e18823f4c6f1052e253a3f2c7e90fca4324840526d80d207d2935c67f0fb149a60ab83cca4cf11a42b25265891600a2931c0650a5148062039200858f0b1c3535261829604c290ec52d2439497e11286cb0c49497603285b4a4b705ec88b5259899648fa92bc17b20994956367925388261f52928c6f30d4d493e14883eaa49b0d0c3ac524b87e20a5c22252498816414a923c2912125491614d829d21d1490e10d82cea4831154239523f8da20294278523d85fa18f291dc63f08fa18d291cc63f246f16443d55235a1661f22919c1ff044d477e8f591df097648c60aa85b2a45f235c460522d8dd21e5425684bb0c6948ae37487950c7a) (q (ReplayFast.packedGroup 6 0x1f52423c9590fbd06c60d8884712b2419aaaec21d040d556e1a391f6aab318243028476aaaf1aac9d055558d5a4e6aaa9c75d0e5155463708634aa9f4244a4a8758aa9b162c099554b829a0e3c098554991be168aaa3d1612a014d5e35f8620820304049ab554589be550e03a9542a08b1b24822423d85c208f2aa1c0c90125550608485b4aa7f0adc353553d83f208daa9dc5670b6554e60f39537a6ce2122a27d44f012554d62568070aa6700ac06c94c7827a531aa98c4df272d54be0d680b0aa5b22f402d552b89b2024a11ec6290479549625b9524aa53152c2da42d7897616d2166c2cd0d2a0b5aa93c14f0afe16caa92c15901da5342090c12126ea120aa91c79d0cdd11fe41b88b908fd4146828811caa43186c33748ad915a167a630c48318c21192a8fc253214218d2a8ec63304a5546e0ad94d8aa33112c23f5517896a11daa8ac4af0921544e25d85b2aa23056ca87c4bb0b615136a2681e4aa1b005c258915aa5430d04950550b88a212a42395509838a07d2a83c4b30b59541641e8168aa07035426e8092aa0301dc04954ff892e11faa7ec13d033a45f408f54fb850201c2a7cc5390b8553de0ac94f581be07d2a79c15903e94ce606484e1267153c60649338a9df01d4a76c0c9016153ae35f8720a9c7536ca7154e981f604caa73c84b03c953960aa94d687430e6c1d08758a9c7212c0f754e189b611821c8c0f503aa04ca1c3c391070e1d62a6fc27b20e520964128848a9bb127426d8850a9b7458445494d2a9b30a041e754d7896e16caa6ad34f0269534e2708461001a024a9b2c03926c9534600b8070a99f005403854cd892e145aa55c1cd2955532e2708092a993019403485b30a6e16d2a63c035033a4442a62c45308e9530e01c844b243d0d861b0822a99870a043374cad98b632b42e78cc286db04541b1836d0eb153063758636810301fc04086a6a95715eca5554bf896e053c2bd85aca97b186c23a5359896a4d62a5dc2e1015d500e1379402a97321340f254b783520b7405754b580ce01bc053802108e552ce0d4930aa963112c3148480a95f073c90554ad85860caaa55c14f259952a625b8528a6bb1254225847f08c2318645488b498a31d743e4440f881e4d72626cc61189a31442e985d5188531866308c4c85ef0bac17b86a6a94f0734966534b8ad2047a271c0e909c602040534097812e4d2c97a4095854a0252a52c027091609428b4c1e722d2167aa51c619213152860a7857b0265527e40788910779527601b849b0c52203ca4dc86104755266035806f0ac611dc0128114a5bf00b40a08035094e4b7aa4bc13d01e606748be811ca92b161407e8132a12f03e484b505f80d2417a9b5c15924db49b49b5549384b607e41095491850209e4310548f86da0f3a832c0ef20c95236017849f221d522e03c80aea9131dd43b8822aa90f15a46985485982e190460c532b81964caaa3dc69f28f5520e01e803f0fb546468c88bbd16fe106c5375191a32210742118a52a90300f407c90c702da04c2a3fc423149551f60658d0ca8f70b549b482d2a8f31be46b152538d9e1d049294c898c8a3222a3bc7470eaa070c0de83aea8d319146114b5d896e16d25adc6050c0e2d645ae864516b55196a328df1093a37fa8d0d469234235faa3ac7190cd151ce1c98252a8e3037403d80c4a8df1a7ca0e82d2a8db01dc04853698c0a182c9974ca98c0a181c654936919412d960e2830a96c72d945b1546b82a60f32a34c26704c235b2a33c02f005a35daa32c4a5094237b2639c0d101b233ba637cc6f18e5518e070946185e60cc2a2fc36b19895146a288da304ba3642a28c26b04c2360aa1dc4ad28753296068807728a1328e0338065079d3246036806f079d32363028607193e32943278ca295b71aac56d4c49991a19046484c47989631243218c46a8bb047c8c0859ea8b7190461754598c862fba5b2c64116c92d863218b60a8af03248875455965a2cd422f8b2aa8a7034403b819d28a30244a27c81b03cd51364248831023950863028607050219bc03683ce998b181430594209983330465f864f1989330632186451981512e82d887aa893183c6af4c71807200d46944c6f8c0a181c638864318dd511e3a3875309fa163a6dece0b1c121ea46de5445897619baa21c7470eaa181c305825304a210ec1d454418fd61fe2a18d43f28623592a1fc5f70bea37f2a1ec6050c1609ec115543b8c0e18242bb8490a87345840485437896211d2a1ac32505021c82a19c37b1a3150c62f98d62a85f1d1c3aa86070c160ea41d5843904a150b602d88a308cd50ae25880e909ce14a2a14c421235224aaa13c1bd075150966b8860f1b5d50164089404a8470304863542184f208aaa0fc2810789507607b807d218d506e20994198ee21f52a0bc17902ea00a2a0ac6d70f0242ea570c77915c1441e25791069027204c2cf54138d1a1a5418354119172237aa07d09928065036365861ea817053c2bf8134a20f09d4883540988a211da456c8ad11bd501e07a81490269501642681eca69b09cc129509fa1224d3409849d38292427a4b5c99712d608344e9540383f6089aa00c773238918ee138827f0c754c662989318a7ff0d3414d83eaa7fb18f49118634a7f7189413d861ea7f31b242358624a7ef1b4416a53a98ebe4ea29fac0df2415) (ReplayFast.packedGroup 6 0x9c235960cacf70d2c01450d78ec2435ab16c7612c5959963b09664acf31bcc26886a6acef09341d356758f3a09341d55605a6c2581481256738d9a13a286bc78521ad59c606c94fcacdf0364a4b566d80da01ac33947338d62083432793ad0c261ccc8d3566ba75223e647c86faacd31a148b956678f1e45cab32c5ff0f065842b31c859100957b61a295ecacc31ba43ca8636acbf1ee447388eb22e644c434383dcacbb1d849e855ed851e57b2b2dc0f7030559663748636acab1154b2a52898f0a4a22b2bd25f15c2595625a8472aca700940c156518202060ab27c2492c9941e63619078a56f1e1c95b564d8f364662b25c06b00ca0ca2b24c18b05a9591e13e8328ac8b03e4aa5564384e60f3a923c401248d59060ce8ee8ac7f019c03283ccac7b191437e563b886a0a5c1f750478ef2411ab1cc64f199d4b4e21a92d2a75b1aac9d65637902e23dab1ac10d026158ce346869909d5114e2298478ac6309f41e65067a0ce0fc2b17c6d90df9411e364861f208e1882aadc42d2ab5232e4658516ac5b1e142ca87aeac5718fcb14c2090c41589e0aa8114ac4b01042468028ac4709cc128562180de16c290bc69b0d3e1a9490b561f829e04ca9c4c24d27114b3e3ce92ceac3b03bc199445988b21522b0dc6710c415866a019036ac2f583403784b52c2d435686a8250ac2f089c310561582de0fbab09cdb5126258463db852f124540de31090370c49583e0708332a08f087c823560d8c4a4fec113560b82de4b52b04c347085e0fcab03c29708660fca960c64f0ebe1aac9cf9415061a255496082ceac0b0a04257867285c71b8439182e32331490e1479242ac074654485861305461bf2b00c14d026557fe14b9092abfb03d409952738676058c298906124e557ee37383210d8a1c84167863f041257daafcc295048e081aafbc6b30eca184aafac24b040d57ce26580a52be31b4427955efa8d60dc2af6c21b040d57ae222843f2bd305bcaf3c34324015796355864f232a242c9d484db0df5578e9af82cd0316170aaf0c6c505220b3aaefc64f263a50529cfc6d70d565054327939eabbb0a1c8e347918c861e42aedc6e7051a0c84362830321320b3aad6d2352147250434195ac8e630a3436286a68d03058c3ef87dd0d061a0439890a2abb31f2485992b8abaf40fc85992acabab1db432795cca65f1b449fb932f05a5574e35b876d0c9e57349d392ba92970ff4143830f207e471c436894aa46b48d485d55d18d5a1da43c094150c9e25544a98951232a23ec40386130f5a0d5c3e455cfa73644b495753b786720fdc9db4c898c9e3222ae6c3b30f0e1eb2acec3472b394a463e09290ab771ed4add55b78d5a56da456c49f1159530e24a94c2812f096c04b549d84c252721b6c15306d951be347946eab9712ac2d6528b8f264a2a8e9c7c123a5115e0208456913f1e3444f53f9881a4fe2acbc1472b2d56262539588a04706a481154fd81e653f211ec261047954be067952eaaa71e04aa95531819e54c2a6dc0d129b552de03c94b6a72f03249cb539382864e4a9bbc28126ed1cbe33f872ea5b71e4c96d51df8eee477a817c68f205d56fe19d95bea7e31b5c9f855b38d8256ca2d2c4a70b4955f6258957ca2b700f48ad556188265582ae4c0cf261502560698094a9631284a5852a18c0a4a829a5c1412695523e0a9948ea8a704f4a2954358d8a50d29c1c2612705480e3c19202a8371b24a0d4581829e1602a90c27b2a41562e13d958a8c2f12e430b44e9882213a29a9c27b26a5571e0ac94d686c309e41b0439182920e428dfc281237d52f625a94bcaa3b09d4a8e52f584b64bd29d4c6ab27515716363941aa8f71a3ca3d537982a64de2979c27725e54c3e067930ea613036c98451eb8eee47aa494c7891251249e1388926920f1b8c48349358f3224d29d8c26f276150262549408a4bf1de492f55c38d9a40aaae0c6f301860c2a44fc41d113e42b2adfc289083a0f52adec65f0ff156ee2ff83c921bd4f3621893ccab73432c8a0817307e156de91a93f0ab6b057490052a386424a8aad9c4130fe61f4aad8c4130fa556be0f981f100e156b682d83d4a7f31de4112891327f20a4c1478107005156aea858634ab5319d433e9332ab4f1e7431e515184fa4542ad2c4750042029aad1c277044d16062c08134ab43248c442837eaadb17ccab6559f896e16c2acec42d24020ca2acdc6cd0fa9548625a9520ab33156c2b18758a82350442cf55978f520f02acac03502822042947c227251e08a2ac9c2610c1e56460fc8210ab1f1b9419842ff85320bfc043558d8de61442994c4b52651562e30d822aab1309b4ac3c147102116960a387a90b49001e01788ab1022001c2305585903607baac1d22b0cd156060cf948aaaff1a3434d82ceaafb03a42738071003611d2abdc877109d41960ac85b4811709fc832408981160224353557981da14a2abbc27f0ce555d642581e6aae7009c1145571904a079aab7c6e5098e1b0c353515b8296456aab6c49d0aa6136c456c8ad08c1466e3cb919aa49b1f04926556ba4024204ab4c17702e6431aab3c2f72acb038482450c3a1861bfa828c6c12271408ea5980f320a100268b688310162002408e430980d2408a180c3090d360c02ab1c5ff0daa2432a0cc6c72831558696586cf2abf1d143ea50678d2a)))) (q (q (ReplayFast.packedGroup 6 0x5c4b9c56ef87aa44c44ac87dca7971ac43578ad08a9f193c2fe87810f6a1d844aa8953232a23ec2a79172a3eb1a9418349cd87ea1cba45fcc090a5e4aac3c087d70f6a4a843b089cd0dea5cdc3fc973f16660ce445f84131582273c8eed21b182d273e3c087b50bfa193c9e548bf8ec241a460b85fd0c9e248c45f8931232a1eac2a993a8939b30249508c1b0a5e273c4e692ab0f021ed43b091dd14c647d41fa841308222b0459983392e92305c397842115f65abcb778c18ae930ce414487810f6a17f435b820d117e1cec8ca886b110644c495d91c7055e0d641ea86570caa034c1dd842123e15d1e2f58a62a3eb14bc3c087d70f6a4a843b0911328321cf43ba8c17166617f419c892311a624c44a885eb17f6165486b93e10ad6449c31f86d308fa18d460c51dd8f6a108c8fc83f5082223948fa8b33113219fc8ee51f98fae1ed488994190eea305c59985fd23f21f72ba2d05b11ed4aae61085ef25555cde35886af0d562b045ec941b182d4aae9508a632556105c21d973715f617a45fd97450f0a14b43b0974725495d0eb9f8b32a54b058c3dc92a52cbe2264b3485bcae831dd420887cea557298c3cc92a1120e306cba08afb0db25d0c5d883472596102c560830f0d6217a45fd92ab12321bf43279419182d5d0e57d8a630ec2152c2f485ab17f616543c297450a5a107c0b197432e8f172c19c8bd92ce62ccaba0c7990de217a45fd97412e8b178c60457418a5a4a84b648bb10f721eec0b1974116660ce4ba2889911ce16f434484bd253a4a7c1fb8ac0ae8b14b43b0923b27923062ba1c7b91bc2597c8b985bd11324ad2ba0d2a12e7f59ccb9ec5cb17b15cee32f8720ae731b9c3df86c32dad5cde2188bb0ae531e64b8f52a1a542307ab90d167024544d689a8952ab5b190c86b52a1ae425c64b94841725420d1c2168c2115f61e0436f90bb12a2201c9828b33207e5c54560530593a25a3a950d7292e424a843b08c210f0256b420b8bb114c62ccc21c83f906722becad49304ab5b1e043b08bb12b5a2ccab91c69b05a54a86b9497192e4230843c092a1082e2ec4531817108722bec36f90bb12a2201c2eb92fb17b22b0420692c1814a071c0cc52a1ae425ca4610878106a6105c1b992a10fba254c46788d511f658b486b85d72e6d4a860cd97212e325ca461087812e46254440385d71842105c3df8bb117f6110c5ec92fb0a7e1e7c56092a1081a5b6414686d1182e4b0460d5723882e42ec86f86df2e462feab9bc26d0f0a165429687610ad6453424d83bd1112222c2aa88b31152112c240864308c55cd636f95528c3f1afc30f57338d8a0b42b98c247074d5ca6b9497192e5f1794531572d8a9616ac3fa972d17f55ca6b9497192e5e0d1c0bd9715252e4b545608b332bae2beab97d72b2e525c842a585ab17621fd45fd84232e5b1654804572b8bba5c62b94d72118414aae29688d511f64a24955962cae4f190c95d55ad88460fe419c95a92b5a4e6ab92c42125d15c8e57d90f118314aae08b92aaa4771e142ca852d11aa23ec2b5923b21ad5c862f1971aa5f70fec97d571f8dde1fc2b0dc2272c2e586ab8ec41f2b9d0cb6138832cae37307cb8cc5cd18115c5e2f78a62ae2b05ec900567b869259eab89d2530d9e1efc1469678ae230a34afd570fa002400c3d48fdcae1b4f0423d84b10e455c2e3b88620ae131e5c3ac57078d821fcc3e6570584120d62b81d7030e8a444ab80c17b20a61fac3e887430e8a5c02b81d7010e86444ab80c17b07e25bfe35285c2adfb597444c55fd829257f2b7dc6db2b753d367a68edf03463a32ad5c6e12b55444e3e891130fa956ae32f95ab0c3d5be606183008e5f1ed439756f7881643dab43d1252d0e170ab7ad02d28295bce3ce9198ade305ec96a56efa552254c89353d391324f4a397c72f0e7645cc89893d392a64f4ab32d0df2cca2542397c6870e5d5bb6293907eadd7100caad56e98dce43f2398c6e70e615b9e0528198adcb09c419456e3881605ec825536380d24d8ab6fc6cd2dbd5b863ba91c4adbf102c3e956dd82f6409ab6dc7990fe15b6620696d0adaf132c82691252d0f15142a396870d4d5b56361851f26b55b4e051809d018a1442b68c321051a43ca990c51f26415b3e2068343052255ac489821b2b715b36258847aad9708243b890c89f9f17dc7e756bd880a5af2b64c40b2ab547de21a91f6a77f1e1c9df56c78dd218d2b62c785262a435a94fc6cf24a64a7ab61c4b308f55a0eb41811ead831dc4b5fc6c70c495af621a95fead7710dcb5456b98c7e4afa902cc9124095ade2a3904cad6b14b494456b382f60a5c8ff56b184624662b57c65f26c14aa62ff92a8ad5b1b9c22251d38f3e474ab55c16f08895aa60b79296ad4f1bac31a56a58a5a4f22b51c60f08c547fe1a191fead4318fc22e861e87df10cc1f7569f90be08ea2a7c7ab0a9e4ea2b4ec63f26c15a6e01f80410c795a6635282d0ac7b1b54b1e56978c8a435ab4ac17b2bcd458e8b18516ad27101c92d569183f60eaa316c6d50c8a1e0c316568f8806496ab2ec3372cb95a368b781e6a89f01dc068944ead17231c4558462accf19143c187aca79317fcb33478f8f1e4f22b44c861100957e61a495f8a35b009401391acad0f0a6414a8028ad0b10e49675683802620dab40d3152c5959fe29f8758acfb) (ReplayFast.packedGroup 6 0x477621289cd8fd61fd2229c45307ea27349608bb10676109420b8761082610445608b3307664edc44c887f06b208348ee4453939a4b048628bd908a6172c6044453939a4b048348c17218a2f6422987870bbe1f4c5fd86c10b2a5d3460d52c1983e114c2f197189fd30eccb2e867d2dfa44ba4e6c4250fd6114e5d884250cf63084220843f2582114c1fa95a108222cca229d2c11842114cb7787d30d82306a229d2c10ff2273460494190dce1b0460b87bb13a219ec2a581712dae13a42f0968717b22ccc1e385ab17f6114c22f83b30b2a3fa2960cc2106761e1c21284170ec2307c7e18ac1051a4b0460b86050d96173460496798f7e59e2baad5a924694b0619d84171f862b0435992c107ea46d491a90ad92821a0c82d90aca583173460481710bae4b045ec57538de64a7a9e7c6ed279d5cee00b973aaea31b1439051f98dc247e2ba7c11500d608aaba6c76108be1532ba4c9531c0e45cab2ec3b307f24e6cb2e8946acd7193cb3555b78dae56dab5bc13921da5ada593c87f06b12ade55b903f164d5d0e370923aae7b0eccb2e573b80be0452b95c1cd24f55c6e13e908c8913122422d5701807a00ec0ee56818b6a163ab2cc79b2d6158561d996139b6a5a02ad0c3b3083a0cec3c0965d27a5153e20e833b0b8605742a787dcaabf1cf448352fb8c861adc47e489f8512227a0f5c2351132221c1bf41e983d2013c0f5528981f604e28fcc6bf2e75415626887308aa315442a64fc385120fec97d912d07a9153632793d527511096b8d854d084a22fe2db83d1117e102cb804425884a1534b8d840b20a91096604852f0f6e19ec5b987870ec2152c2128c2123f23f0c2d58bfb0b2a3784479895311aa23ec8b9928906ea58b28fccc09084a30842a6971b0cf62dcc214842714c62bec830c297081658527e1cc092e3619ec5b98fc3084a1fe4610852f0f6e1534b8d867b16e61e1c4e887612cca30643cd974916660f1c1d98dab2b4258441188931233218fcae64fc3866e5d0a212c54d2e3619ec2a587f323f216ac5fd859520c22dcc20584251f8541865fd85950a9616ac33d8b730f0e1d8419a834316660f1c1d996132c5910968fb83ed15f605bc2128a629f872dcc7e1834320c13f0e60d91f725962bec560832b061e3f0a8fccc1b23f217b4531854d0cf62dccb8d955f0d9a5cf2aafc40b084a2becaaf91f6a3f319ec5b9971b13a21e5c2a6974916660cdc1d983c70a5e1edc3c387611b565844ad0893104625734b33863f2cb23062830cb33078e0ecc7f049cd8a5e19ec5b98c210f0e1d8420e833b1399153e82183dc8a9b47e43b0867b16e61e1c5d890611842107419d87b92e3644ec6f3895322e623ecb958c1b0a9e305c363854cae572ec48308c210cf62dcc89d895311f61ee43c38761067647e420e8de722e65c6c360854ca3f32ec48308c210cf62dcc89d895311f65c6c3fc86c1083a0cec3c387610a9a27364e691f88a9b5c6c33d8b730f0e1d842748b33076615343d75061976217bc33d8b730f0e1d845319061181217a43dc854b0b565d345fd506188360cec3dc852f02c6597c2de86898d121a14830893eae37307c2e68c092e5e307c33d8b732e3630842e68c092e561fd4214930516660f1cb96c3b31fc95cae60f971b184219ec5b98bb1083a5cacb96571bae365d3c5d885e917f6179c531852d0cf62dcc94588d1125e19ec5b993052c5a0ecc599574f8cf62dcc60f87b30a9617a42d58bfb245e5c5aba6c67b16e648bc2f38a62a45f0cec2ca852d0f0e1d8420d928b1bc248bab2fc41b0676058cb2f462b8c8a18aaba5c7811221416682c93e0ae931dd42028adeae7f1b5c9f05737882e5052b62c7610a5a5b12b81c6070cd2382ab5cd1a5238d5a9e3ce96a6ad4304cc1d248fd841a4aec47e835eab6b5024275544b86720a2410683db2667512c1af52ab88464eda467c6e10f3a48ea3c7c5950a5a1d8446788fb0f1e155249ac7f312694a8619c87812097108436f828b26651e3eb5090d68cf74a84955878f0cf61bd482543558c9e1aac3c0876112aa254c2a7919511f6184c1aa87aca0971f5c3fc8bb1117e273eb6f973c8cf7273c297878f25561e049508c1b1762102c1a3955b2dee2bec53192b312a2433ca0c8c17209619ec35b85bd2b6a2b02825d2ab0f6a1e043b0852f25421e3c5d896f714c6102caad8afb2566254c2e58bd92832305c2fe91730d821f5439e84e9166623ec4aa919520963064370923b17f64c8456096b92575412e321920306aa184a4e7c78f25561f5c95088bf98122ec420597028f1f22fc955878f0dae1bd495087810fae1d84b9b87f92436305cb77841108262ccc5608339139e153c296904b21755bbe37a87d70ff2486c60b86d70f02444c3ba8b330672153c3ec478f8f1e306a825c42317f61784531478fa5421b042748b3306721d8495587810f1e305c2fe87b520962f6422f85dd17f614b42ca8817119a1552825c6c109d22ccc19c904b07ea104cb7782891581412e36084e916660ce4825815d02e2298c21187dd12a241041ee93b705162b04b898afa8f1f1b044e887b50f765714a0c8ac107ea10441448b3306725bbc5ec86bd2e7e10842118afb14c61b9cb5781710bc23064b438bfb0bfe1b6c25e852d0f1d5cfe397852d0bba2feab77c9d12dde10842118afb14c6)) (q (ReplayFast.packedGroup 6 0x5732699c11b25b6234c4918e0724e234caaeacc150b9a172cae6cc3f2ce62f929e9c20104ad4ed617696e49b6b24c449185ab1b694ebe208974ca62b166422953058ba62f8a960d3a723054976034925ca56b1a4c3ea4ae18bba2b822a8c7610aa2153a958c0792c512b862f48ae0900b23c4402525f95e60c3c55c5239967247be575830f154d46ae19d91aaa19f08cc61f4dab8b8a3052570c233182a171421249258ff2486a2a7c5fd262a4f7221fc28b07a90e163b99112846744ec1c2875b087e08ca1c2c38504661dd421fd3050fae444a1c2c41d12a241041c2833b0f0e4c144a98955232a08cc2a7843f11f61f5c21285c50b321ebc1d98aa716620a241ee911302ba1d0c3e3c4d10b85153e3b987b920561b1c360854f124a2b1c9db8b388a9f2b0c9db8b34887f2aec9db8b2c870b08cc20782330d9e4c141c2875b0fa90e162a785b706e60f1c1c2895311f6221c4a8841d0fae1e1c19d87b907a22b843e392b12cca58441d995cd0bfa36ac1bf962d0c7e2ff4611843f04620afa3e3c8fb110e10743c3833b0f722cb45f687c7076657342fe920306fe18fc8b98bef046214c4b268be695c308cc98294188a9f0e144a988fb0f0e153c5f48b3107661ebc2cc8c088a9f0e1411986cf12a64c1420e87d70f0e0ceca0c87d3276a1f5439e854e8f8f2cb45f695d517e1153e47d87870ff2153c96085990ba21ebc1d98b2a8a9f23ec4438787165a2fb41d995cd24060dfc31f96b117dd0e1611986cf260a40aa119c3d104665bbcbac838522fe044c1da8aba870b0e1411990cf0a9e18562e685c917d5153e2a78be90ba630222a7cae12dde1d744aa890b232a4c143c387bf23de132caf9925908ba144c25887c72ab211dc2a2854f050a1a0c48990f304120c3438a86150dfe30928f7d1ef076a2f4a8f7c5d523d7175c5f54ae18eba254c47d878715c218fc3d683b123d647bc2e785cd13864fe45e951eba60a1e1c8f551ef97d2272c2eb93f917ad47ae112810d23de1d5c570925f096a1b2caf1827f23d6595c26593af122547ae00d84d500e2153c050828505a9433e1c282332dde0fe459683b58ba6114a1c2c233070a044c1da50338a622ff21dad6ef07f217245994385822608cc819854b2dde0fe419d8787083a254c443838512aa465498287d7166a2cc42fe86b30a725d6c57590cf16722b6c1da50cf851a1fd4afd5033adde0fe43ae895311f61e1c3658113133240cc2e78b2b208a11c40529237043a13cc26690e8a0671e1cb7783f902261d744a988fb219e48e459891eb2065433e57091e120672cac2ea8b328a670a3c12742338a6608cc9e94f2b88a211d2643d041219e4ad2299c1130a6514d63bb940c8a6708cc4a988fb167a1d8c8198c1e846708cc64382332cc617145fa423382261f5c3fa96630ace10741b983c72e5a2cf41b987d707a211040cd89512082254c47d888710fe10743c3833b0f720ecc3b193b71b7645cc0e985330a6a3cac0b28232990f10946435663acc65d846094c758b2e31d2819c787180a40cc59e5761aec24f4e3eb87f5180a4f4c5fa5761883a1f5c1e885e52ec12d960e38b64aec31fd41b9844102265cb61b983c72e5a2cf2b31c5dd182558a60d48840abcb1b9428852b78dae1bea41ccad70ba22b721aec7772c52577a119c787070a0eccae6838106fe1ebc0a0811f04c220e41ae802d04664adaaefc87f06b92b3e2e485d5159d517623895f2a46f1ddc8f084710c7e48dc2b254158dca4a4a9dac0a509964964af984b108ee009c22a932f275f0a142a74adba82a254c47d8adb0be64f729cfc14128b923be016966329250e1601b803507090ede57093b5275d0ed63ae941512a623ec4aa91950dae1e1c9cf95df15b64ea49ee95e501b60edc1da948d11de1762bafc20f0c294ad695a85bc8d6b17f435a9752aebb1d8c1ac575b85165d4c25e854eaeb30fecb77492591f62492ba9c7b90dbe0a2c345574d8eea1f42593c75f06760ecc10693b707ee2c9c44c49258bfa1d7c4929718ad071d8cae642338f0e0dfc1c087af04660504b4157498f720a24358868aa067165c8195719a7524f7422e85910ac94f763af93dcadaf1eecba953d388a616643b0878706761ee42b3852d0b565d2489d530587ea4c14b7796d727a65c6459e53d387ea107419d878727a621fcba657579072047aba6c3b30ec60d6a95bc1f9256d239625388108d0323948218680ae7b0a34373832106055c662068acaadfb1a9418256ef8f0e1d74856530588225b5c98287632ddd4c161fa841d06761e1c9e9887f260a5b5c20896ef88262a9ab6bc3f52b7f56fc898895922754c161d9835aa56f218442c823924060842958cb31166a14bc95850ad86761074ad487c9215a5d528eec28d06090afe3cd86ed0c6d0ac615882bf0d4d121e330879b0dc2121c31a49cf813a05b40cc48bf813a1334278467b8d92432c014846b09d5114e33d8b73084b22fc6048453084a47744e748bf884a22fc2294425983e5c6421285e31841109660f9719084a105c47992b707ea114c4a993052e7a2ccab2ec291065156862f48bfaa56f307c22989d10b9a496c60451dd88a64adc20591dca56f4adc3f58424a56f47749608c09184214bc3db8787084a105c3b087dd0b96254c5ec96732b362ccc3b892b70bfa305a960c453117e) (q (ReplayFast.packedGroup 6 0x577e36695c32b9b065c27955bd88d257caad8c5030d4d565e0449650ab1f03ac19955558106060aa97c26d190153ee25c94faa96f05c488c545d8c7e21a29e8c7770c41249635f84c708e224929d4c511018617c29c3c7230e4e1b043fa42e784e20804173824ea6df435c97b93e0a5b720d442f936ea51701d4057525181c2563cab2520382de581a8d5c6c306b9441626389258a3e13aa441c883187e07ac5de878708165064615875f220a2fdc81589251a661b045668c39275a08340898b3ea20b07ac5de8883187e27a47f48c15207b17146104fe9adba1f92593c0131086059a1f7c29702de0fba570c6c32c0e1d548a091a692571b44148840712260294238821d2b7213ca492c11315c1220e0f58bbd0f86308499e85c90ba6305494a8bf68cf34b2cb5592008cab147c37291048aa30a5c928441986de41121add39f0006204a0f5c23306b607ac582928b08320f2c1198bf70eba0cec3c3929f167e46acae788990d6619e435c88fb185614ac91b8be486bb1fd439041eb86b608cc19d83cb0f0e2fdc61f8b050ee634cc20c8925219e444c5708b3f07ea24ac2a881eb113230cc43f865f21720824bae435b84660f441b9835b0f864a2c1e38ae1253e0d7420a87f51fb90d76119928b167e0d6c94f8ae107962fdc3ae8fe906761ee43c386c50caa301c5938777207a220c2988c1528ba2f94818894711f60d7431f9682a07b17fc33b8c330f92197c4a392db0c412c9e1198655180e4a2c1ad929f15c21d743c38c2b236a251c47d87af0b2e308232acfe906421b14119835b13d20f2c5fb87c30dce0dcc32a8c2b0fea1c9439091f90cce199481e810f00e11956119928b167e0d6c94f8ae1236a251c47d9683240618fc95f8c3286b73fa437386f505b208cc19d83cb0f0e0dcc5fb8c3f0ee634cc36090cf1842444c56687cd15c22cfc1fa82890ec619541ad8c2b180e165c3d78b271262226443e93b7225e0d6420b8a6f041242e4333865f0e3247ee06191fa8d1712fc34550cf88221b048154fe984660cec492875d25162b8494f8b3f187255549e88946924b08cc9458fe9219e30fc4928c2aa56b42e4a01863691071d8c39d8923110624c495a52db90fe5c12867c23315c21e1c3af90cf275a2b341068b3ea5771044a0c4fe99fd208cc6998c3ea56b0d64b1587aca53f0fe459f528b82263fa2340c4230d01483635b9726a3e31814b8151a78f825ba28b8c4a12d4541ee3df907aa2bb1b24b3e50798f7e41e2727c26d2b2d279e03c952e93cb0334a5b493b8f764a7a3b5c76b22b923ae1a495f490d31adc95d436183fe0d823f2c40b02f60fc43a292b51289193601b93868c971f043f2459d8ebe48321adc23311d630fc119837306b63fa489c90ef24361b042088ae1078e16748b88c2a8b3b13840cb8e4e86b73fa43b982d904661e1c19d87f90d82444c27483f515c2469c96d859d0f5a24c459f887d06b5167635e828904661b042748ae10ee6444c1fa86f51a661e1c19d863f2516279c4f28b3f18565c2c10494032bbe0d64b268869110630cc15582af1276192c32680d323e216743d752db851208cc57086f505b21e1c19d928b0cab279c4f28655167d4a2e1198c20a34f08cc6998acca2e308cc5708787219e193c9d593a8a19f08cc61c4db580ce19ca482c6b7257608348d348eb920a23ac86794011fd124166da8233120a2f92699c41311031b3c81546558d6e08341ac888111064654435893b2576471c15787af0cae1954069859d23e124161198c3f079608cc3c3833b0f7259cc6998ae10ff24a2c7f49171159a2cfc6158551051217f4106841b2bbe0d64537889910f6178448288170b7230528b8d5bd23c13fa61e5823317ed36d647583cb046636d461f87f9079608cc3c3833b2ce62b84945917125b62fdc59f85371fd14b6e1198ae1167e30ac6dd8acca517104cb685171846630ca7f4d045246e08248b889309b771adc32192bb274e480a6dacc3f1a670fd4ae18bf6964f21fc47d83592d961ec20f5c33b03d646aa570c3b3167d23ae1198be491cf1b3cad846878f2a5b1a2a8c23318562c9c566442591ce23ac8b991310d0e0f6a1e5c3730f720cec3c38ae10aa236d46dd83cb076634cc21285d116550f2e2ca852d0ec2152c1e54dbb9a662b8421285d117a934ce6da855115c21d842a5878706761ee469984250b5616642e28e071fd214b440b88c1125e235cb16928b07662cc42f38a4a879758b449889231b76381c0ad962107953fa6699855115c24b6c2e68b2f07f23fa45fc85e714bd4b6e6998db50aa22b843b08b2f07663014862921b238a0fd42098bfd0e7a2af43998b27180248be20b89069b6b34cc2a88ae10ec2152c3c3833b0f720dcc1e384250b5616642e28db50bce4b6c296922f2c2a292a917c7b90fd648ba96dcd3315c2152c2d584250b3217146da85e70aa20dcc1e38b2f14be0ecc20d87eb1fc136d62a88373078e2b843b0878706761ee45988bf9076614b4b094d338aa22b843b0854b04661e1c19d87b906e6301c1e38b3f0a5a16541d98db52c59154621285d30ba2166496d878706761ee46998be30eea1044a0c970717b615445ef4d33884a174c2e28ae10a9616ac96d87b92ce6301460985e714da48bc3f585950a5a2b843b0878706761ee41b98d32a5b708cc21285d10ba6) (ReplayFast.packedGroup 6 0x110abbac7470eaa181c3058251074e5a8c221577381c20cc4bb8c7470eaa0bcc17783a6aedf181430582bb2edb09dc11454799ace51e46aa576babaa2fdabb4c20d1b015d9e34b869d0eaa1a3cab551b386721db4144820d238e46cc1ac5765897619b2badc6052eb55d8e25c95a8aec31a5434d872095bf02ac56f575f88a62faabaec29d02fe5822badc5370eee4bba8a9c4b722a55d662298c1caea72be41878abeae9b14dc3b992eeae5b17dc2fa901eae4f4c543d7571186d20f12827d67b209d447e37280410076131c88f50db8f06436ab85c6e90f2a5a6ab82d1e901615c0e3cf83490eb10bde17b9048adff108c9599043228d55c603a9570a9ab055407a89d30af615642b094d4addf137ca7856e986f608ea943c0f5250d54d60209534adcb131c27384510a215b7607380ef0e1d5b4e36787d4a12f072c84b56cb92a621fc19c83f70eda5b1e106835ead670fec14484212d631b7c44a55bb8db60a2435e95baa0c310cc83056ab82de4bb6367840905224bb43ea56a3874e072c1d5567f818a482c94056758cbe5c2ab27c4ab092142ee3c590baac9b1cb43e455f78a5a1e2c39755b5813a13ca405c80b07b556a630386050cdd51662089112a66346544344895912a51643969330a8b342ec3958894a5471ab43e452658eee18143cc87bd0d2a0a3414c90e9277a1d64b06846d2cf5487613d8228a3930d3414d83f2a3573bcc0d18e9aa317436419550c98f96432437e517d8f161ca28a4c7bf2cfd428e37a87f896ff56a4baa90a30f91220e0b791fe8eeb220c5bf40ab8eea593405585c508a5326e23e93188eeb326cb2680ab08a61dd42e98c12a21b193c3218c2c9d2f3a5c77881a31ec144165dd83cb16f92bbe37a87fa8ef717a45fc40ab8ef62fac57785c901561dec831c5e317d1326e2f180aa98fb14c40b185bc989f17a45f34c438f0a452258fc2a5062d02ae3bd80ab163e2fda5e8c6c525452f1e1d4967508852c7eb2684530ba62c7a5e2c6c322092efe2eb8be4974f3f2c3078f8e972b1e1490e4b8797a20f2c5d34b6981c20bbcb724b1f81561dd461f4b158bae2e0a438c421084e2d9a2cdc42307f648d2056c42916e102ae438859b01561dec05685c90bca2fa2583c6c3098e030c28f95b52b1921d615780d3055521c6b2683b50b371dd43bd8bf50b36304c2e28c1e8ef3441c1d54637827a45f4091459b8bca02aa28cd18b0a3113160bd96ff23fd0b9688683bc815759340558453015602b63bd8bea815759343c087d70ef21decb5180ab015a0b942e485d5098a2b6c3ba87f50ef6166c16c863718fa113462146378e86495c5e9459b8ef61d0c5f496b324ae2c1a262c41708564b8457a444d8caa5b548dc932101ce0cba172c0ad15dd08c63c0974b25ee4f72056c0ab0eea17142e885d308061d0c609925713f2496a055d64d0eea02ac11996b10ef659340558233175502aeb5187790ef65b1c4aa8951232a201c31b8b15236a02ac5d583f52c9a1e043eb87790eea1dec21183fb15b61fd45f88abb2e222bd2055d6a32d8e1de4b268b150b92175431b895311f625543c0877b08562b6c2cd94592c9a1de4b5196c712aa254c47d8637162a254440385d5236a17243c0842b15b6166c32b863f0d6646542fe877b163e0fecba98bf1051610acb2687810ef20d4c3ad873d233208c483182e5015a02ac18d887510e2215c2628011089a5d7a58fc7430e7a26cc5b48bbf178a2f1c82686e1233205e40ba8635163b092c932459b8ef21acc8ca964d0f0217f43bd83530eb61d0c3d687ab2bee18440a3859b04ca117458e8bbf178a2f1c36184cb209a062c2794b1daea60ef422691ed11152c5631b8aef8ef61dd45fa4637ad465b1c4a988fb2c9a1e043bc87750b32174c8c193dd0c86313c57785c50c6d2bbe5778b1d0dce30b2577c6e10dda2c7a31bd64d0ef223ec3c091830c8618fc3ad85990f5e4f743ba87430e7a326cb4d923b0c6e18d42e88b1516f22e545cc8b8715de1234b9c964f282d2c569b0824b162a2c3458c848d2d55326e1d887d70eea1d143a0873d163a30b45d28cbb0ba231ac83c91c92355313e3bc964d2d465b1c4a988fb0f02460c321859927ba313c37586e51859313e16c964d0ef25a8cb63895311f61e048c186430b324f742e98775189e30b42e285d1193632ec63584cb0d86147cb6a894d2da5326e2e285dd1975313e39e87752c9a5a8cb6389530ba61e0447d91830c7e0b643a1969b247618dc31a8c4f257e2e52627c24b048a4afca5285c50ba2326cb558c4ead8f59343c087750ef61f742118bab2d63174c5dd56aba82e4132b51c7750ef659f653685d314b942ce2f28c108fbf42cc3ef53138512108c1ec46838fbe1f743419312acef178c608566580da07d254fc641153d32ae2c98caaacc7174c60e52ada55a29aab2bc6d70fbd593660e964d0ef659462e98bf2ac9b1dd461d531d89164ff23bcc779263a309a856c78d21594c763bd931d0ef22fb2b14c6e720f158863a2873d2ced585638886a6a63b4c7422956138d86469ab08ca6508462eca98ec5d3263957eeb259136a63b1de43ba8c28992b50242884c8f8f024c74ba54c8b9822193c6054c89991632543218c8e9893322462455f597e22fb43278bf2a14f429c2de4ccd8c8a1904666435586aa5d2aaf1c4ad0921))))) (q (q (q (ReplayFast.packedGroup 6 0xaa41538d77198a366abf8c59f262a168abf7c27105de434a5b0c64f16c15fb615297eb80ee034c04857e992621eaabf3c5051a115f9617994aea65b181430582a1054a4cb46bb57d38d3a1a3c16097d2afc70534b1857e18fd637cabefc1bd03e95f7606c81e6afb741b46af57d9838204da96dc0b525b620a2444c88907795f5e3148df0afab070c89b57d389d64c8aa76cd0900ea066cbe9884922da53b2be9c1430336425258fc6070c16094c12b906b22aa096416c8d77163e366abe8c16d218d5f3e303860b05b20b8412b8d88af9b36e46bf83571ba55f2e06580d71a0155ae34f868f2ad55f26321864118695f0ebe1819d033e33e2be3c6970d3e00ec01f830a90e70a9443957c586fa34828aac6070c1609c4129417f82fe00fc8aa4c999932355a8aac6970d3e10cc8aa817f8eaa05fabe1cd19035233eabe0c60b0c12020c07b8028af7f181c305827504a55ef606597bb815e5ee68b694339092079268ecd1d1a6218a46944d3d9a7a345c1bd8d40993350cc6a94b87970e3262bbfd77f18715ec6bd88df4af6f5ebc6b05303a606129c2528dfca6074c0c70257b58936126470257b3854a42c2bd8cdff0c523632bd7cd530c52359abd6c1532e215eaebbe89d2a69b181c305934caf5337ac3078d7883ab0754bbc579f8faa1fd20bfc17f2c0d5e7627090b0ac3b09f4b0e579b9c1637cc3078d80af1b51246b3417f82fa05fc86357798eea30f2bbbc69f0eaa5e6abb4c1d307e15d8e0e1906cae8b21a4ba293b6a8eb12eca10c27f2b513316302860b2ed92efe67584df1bd907560ea92530c0a182c61e860718565e745df9421243a2b34a3a8c212ec6331459f820d1af617cc6be4cc583aa331461057679aaa0a8c6ad576383aa5de45df92530c0a30f43038c2b2f3a508461987830ebe2b342c884bb0f5656a449b806b232a0b5c43490cf167d51d60ea92530c0a182c61e860718565e745df9421243a2b34bbc871728ea5da459f547583aa1a3cba054218c0e30cc3c1860518561d7c0ea9253159a1adc6d194750b221eac49b919510d25084309547583aa494cbbc86050c16381498a8bf728ea35fc867822ca8eb494c566860518560834a10c2a32f1a2cfa5dfc6070c0a30acbce8c3d177e16443038c330f061814615875f03aa494c56687ab184224dc8ca8869167e3316b39811317ca17445fb4bbf977e181c3028c2b2f3a5de47028cc50e3a30842f98dfe998b2efc61e81d50d1e1d043e797771b792efe30281d50c0e1a3c3a094750f99075661f86050c0e075466282810d3a1d4c34787410cde5d8cbb884bb0aca13ac5df4cc5a8420754bd4979f06d233146bf860518562cfc1068acd13d25d9aa10c1d52f520da40cb9420af535e7c34f87551ba65ea4bd5818b07e24a7e61f929f17795eaebcf81d5198a35fc6e9869f0d1e5eaabd4d79f1ba6075434f868f06d630fc6bf97a92f5733cc16a82a915995ea64f4869f0eaa182c304941d07e22ef41fd8acd020e026c01457718c0a181c1409770af2b339c6e284dd1b995dc625a866ea8430754bcf869f0d1e3314a10977105aa0b44bbbc27d26195dc620a8c3f22fe374abb5ccf31a62514c6a755d599b635541528d5083ab520c0ea811317ee5e0caea51cd84ea094269fcd3b1a7e0a9466c435d8d3e1a3c0cb82d083ab30fc1ae81d529061a7c34791cd05a202945f297830b9e30528e6cb3f187e1814615979f159a21a44588947207d07561ae94830d3e1d54302868f0e825e640ea8371185630fc59f80f5218e47346ba820d159a55ae04d82d4a39b2cfc34b869d0eaa1a3c94f83fd177a55ac56641d583aa101c8e65569897656a28e6c7550e8e5de40ea835d05825e541d38321239a110a0ead79929061d1c3aa9569082a06340838197239e5dc45b481d5074d582613890d2aad35dacbcc94832f3e5de434f8755080655a41f996092eee0ca497880e72f1303d48e757778ea61814304874100de09fc4e9819701ea57f42a58cf30ace5b5423a8df10aca138427a935d1bf155a6a419568aed7063496a552180ce01ac0fa546f80d2019cad44bbf977e2fda6ccc14b2f1136566ba8d99054a339a1c8cd951ae20a94671436f84ca09a46b7435daef20dbc9b4943d06b90dbea4197790e8e1a5c34e87550c0a1a3c305836f2f3209dc114832121a60e9c1c8812f2eed0dbe1b794832ef21814303860b06ba548490e827b28de56a425d869d0ea61d042b285c32ed50d7634b868f06b95e9e13480d706355e966c286291b615e8e2738474ad47181c304857f09210e46303860b124e5e64a4187470eaa181497980f52bfa0e44b5191ceaf4335b43078d88af03157cbc0579f8c0a30ac303979d9866190c61e579baad20fc2bccc7470eaa181c30583a9124e1f6a0eac1d508855126a248d50af2f06440c291ceaeeb1d1c34f87550d1e0b44bca8321064a0eac2219775025607548e757958d3e1a3c1688321064a434abc9cd7f054a33caadac69d0d1e56d2bc1c60b0c125e0abc8c1d729415e3e34787410f995e362088dd2af1718143038668af1306fc0fa578784ea434abc2c6050c0e01a4033866caef330e43fc9778af07505c892578189665562bbfcb05061e2b32a13c7470eaa07d40e19426aefb06340848197239d5dee37c8da4aef318143038c2b186619048f85777aad6) (ReplayFast.packedGroup 6 0x1824278847908ea018c544c1092f2d29e606780a90c0e440c28b858b11865f0c9b3497b9c165dec70049638c0a182425897a292bb4cfc048435d895a5a8a172c96301ea0524172835d12ba1d4c3a085652f0629e24b1c2e506ba257434e87530d1e1d0469397830aca258c3ea8c4d288e13aa4b1c35d1bde0b944ae97830e821d4c2b28aa51abe17d42b3818d032e351c67580d129f925763a3875312b700f4020858e86bb0b942b38607287615ec6f58c711a4e0d7401d803f1a1236244ae8d5f027a5ffc0658a891be2126c314826112b6258c401897b1062351c079811e95130d7451fc06100c656a24aec35d007e36240308063287637ac34e87530d1e181c3a081850326170c3ea8b9b0c5256a46f8435d8d1e1d04bc1835d0226042486395b512ba357c0c881932f2e33aca3d8dc50faa1414bf98bbf147b2b5c5678ad092bb0d7408490c700e6044c172857b1a4e5e0c2b3813d2ffe25746a380f31082047c4199161147a33ac06880930b8e53f251ec2e50af6349c2b397ff2f060d740898109218e25746a3807b171925763478741031a062c0b68dc50faa33aca3d97f3148a28fc2e48a4086bb0b942bd8d272f0605542b38a7901e22a946af97ff06ba04f4bab435daf06055434e868f10f228f4172857b1a4e5e0c5528d5f12ba0d7434787410faa2a240cb8daf19d60dec0688b1f1b112a9634e868f0e82508a53cc68f218e0454ada84e918992576172857b1a4e5e0c0aa869d0d1e1d044ae87d5147a0b942bd8d2712ba37141ae9783287637ac3028607022604242d390c72b6a2e0c53c8daf155a37c43148d89213245546bb956b154a366a556cdc50d3e1a3ca10943d1b360b3c6bb8aa585460d5c5524a79a69a46fcbeb8d8886bb0b942bd8d270d1e1d041b9895d0faa29e41ae85ed0fea37ca53cc68f05ca15ec693874106e625743ea978302aa1a7451ecc4d16ba13aa4aec2e50ace064c0c681971abe351c675813d2ffe03440798077023a525c42088330b8e4cda1aec95d05ca15ec6939783287637ac3a387550c0a044c08490c72b6a2ab41d5979914f242646cd8193032e5df41ae8d771abe33ac28297ff054a2efc51e4aad82aa181c3a0945f26ee37c431496431b1129e66e287470d3e1d54302868f1b5e0eacbcc90991b360b3c6bb82a306ae2aa455685c7155d2576172857b1a4e5e0c3a387550c0a181c4ae83a907565e646cd8b97263e044c0849099218e35dcada8a791b8a55ac1518ae3159e2ba253cc109218e56d43038193032e5df46af85052ffe2efc53c4b9785ca159c34787410f9a1f5420587eb032606342218d5f1a8e0bf45c6d32b1a112576bc1860712ba32bc5448cc71926171465d4a898d1e13a4902495da87637ac3a0945f0c0e4ddc6f8849b1aee099c172857b1a4e1a3c4ae902b032606340cb977d1abe351c67585052a6637b24aecdf305ca17a43fa47dbaffa3072172c7470eaa0b94afe91bb151205544ae83af0fb65e0cbf085f08fb72a24a1d8deb237636243a082e52bfa05544ae87db28be181c9bb8df10c52349c01d805d12c634240d197da95130b94afe8d271bde4cb4bc19125008206146f58d5f0ad25ffc2fa8a8892bb0b94afe8d27171a5e0c8928063031a062c0c285ad1b8a33ac6af81132fea5ffca3d895c971b16ac5cb8b8c9737285c51085c9145d2e5e03185b2971b0b942f8943b1bd646ec6c495fd1a4e181c0898109218e56d45c691bf1be218a45c18df306fa1fac6ed4b83972e2e6c2e38b82971b36bc17295fd1a4e46ec6c4837b027e04248638113287637ac34b869d0c0a182c5c6822b1aee519c0fc94e50b6637b428884bb00f637c467580d5293946ee172803f2f064cb40aa91baa65b1a743a9868f0e8215949968d5f284706440c984f30faa3132996c7410ea60b94afe8d270aca37bc34786072ffe17d45418a8f1512172c2b48a75129a37aa8ddd43b007e57f434b869d0be246ec13990d329ca16ac2888109284546eea218b8d80de16ca172c69d0ea61a7c302868f0c0e182c3a08b8d007a052407a81c1294e04d40ec81d7218e357c6a383732eba376c684808d013a065c04d85c31b8a1f541e98c4d176a044c2b2822d287635dc6f591bb072636bc0a1939304ca0d5c17251bb8e8e1d5430387411b120e9c31493771be12e36303860b0c12349c4bd8d47265a01b4035815302a205542488daf285e357c6f78deb04a615a46c4837b0bea2e324bdc7470eaa03dcbe0816d03a6431c6848ddb007e46ecbe38d892f9e0df44bd532db0061a7434f87550d1e1d040ae932d0322064c0e281c709e637141f887d51bb631341e98109135e473a996d80303361a74347860b0c121d046af813d265a065c3ea945329da37b427585f7189a079c084884922da5724684928d80764a32a76c4fd1bd653b4a7e8569300953b62fa9804a86720c4a19545381b2032cbf38deca65b066c6af813d01e60574675819900ee0344a29932d023a525c4199161107e024c2e38168a65b0dcc99694ed1b5d4cb69968d9b04fa5c42a76c37929da076c6ed545399d6514c2fb85f51bda6016a728deea9cf4584a73580382e24492c00c71d26e15ffe0ce81a31a8e5f0468457fd8c0a181c66057fb81ea431abfcc3d317615e4607a9790afef1c5c33457c180765f02b27c6070c12593abfac2a12fe7)) (q (ReplayFast.packedGroup 6 0x1d541d587530b1e18141b48b1f195232343218b8e86d31d1c3a9858f06d21d1c3aa83ab16c6076c3f580c10889111e3a38755075601bca1f88c718c62c7c5b192f105e6076c3f59201088d318e70294871bf12d8e3038bc116c22d8c1d98b3697833614be28dac96c7181c6178b61a60234742b483791bb92c7e3a3875507562dec56bcae715a61ea46d885691a412b4e6fe966f1a5d231e3a387530b1e2fea1b4c8c7195232341d997a485075f04059803b0c12182c1728109005201ec039810500de1814089822b08de152c034850d2f06075c94395fd0ace0da43f5828325e25dccace9774850750fc14148738c0a2b5cbe48bda86d30dcc305860504561d1c98180b3287e1a5c34f87550d1e181c1f983a72fde0944391902f05b20da44398b1f15ae5f245698c53178229dc0b18d3e90e733bc6cf8d7b04d621ca58fc0d909be33b46788ce319ba00e40a3826d0f5200b484e4ad78c0a181c6338c690c9e318a1b4ce051b4633cc6bf88dd10e50a0e34b868f0e463074bfe8dff19e6137c5ec41058c0a1a3c304955908ea22fc08490c681670b94675810506d202cc141815103221a3c34e86050c122c7c2788ad708f201bc08983ce963f00ec0c897c102a2037c34f860b0c1212c4aac81f502122c7a141cb630c1600ec06f8151032606445b0860516b608b430386091a1255640388109050600a40fa9427017a095a684cb6303261d0434787d50d2e12c439187fa96c7064c3a0868f0faa33a45b18ad699d31c743fd4b63832600ec06f815103222d84347869d0c0a182c304806f09620ca42788479021203040144b618d3a1a7c302868f0c120b4c16a947b04ee044c0388479096213c25adc7550c0a182c3a0811306e255640378228963f47040144ae79a9a353c3d48d40955b38146f28d4f155a34c2463c60716b62d845b140b386d2041405988c705c92ab607981ab273d231e3478741155a064c0c29125032212c43ea955915122c7c674464d81e64e7a1b4c2e5020a0da425a8ad686d333ac085c6050c0e5fda082cceb01660b9467d86050c120da425a84752a2e00ec34e868f0c165e046b288c71ac613c425180dd00f600a407880f5020a042c68c911b287a050412c828104ea09fc6a88d571aa63554016837b03f2036c32648c78c1218141b497811aca12d423a84d90c0e258c38b850120de2b8c66d866d1ac2355c6aa8d0904b200e424c81471a8d0da62828d671abe3544133802d00761a5c34f868f0c0e182c6b184a52f0235941b48d5528f21c8c6a480db118e565468c80f5218e01ecaea82d115ce362413994729b13181434786092f6e12a445f8474918f036cbc08d650076231c2f98d890a36431c26f807b19b53626bc08d650c0a18242f9851b09b2042423c4369af0235946b18d670076181c30586092fde354c1b480d519b601ec01480f51a3236246ab97990f520dec5d1850d2f6d362601d86090c16358c1b480d519b601ec01480f51a325e046b297ef01c21d1c3a9860704fa42342548d612f6e163c2b48bfe86d3357c6a897ef1aa607e407097811aca5f046b38d63094a099c016803b0c1618241b48cdb00f600a407880f51a320504326837306f6355c0a9963086d3354c01b8d392f0235946b38d63094a3544133802d0c0a182403b8369101a443c8b088df1b12355ca9584790a9617cc2d24d899ace12946a882671aa600dc0168369101e218404781f90d3e09f484684a91ac25edca4e93831b120dcc16c97ad27ee0ca21b4cd3900ee354cbc08d65028e05046ab8d1904fa423425497b71b12136423789d306a60da404b82a91ab5362630384df17b935de2a584789a93355c6b387a91a91357ea2f8d571ace1414302860b2f025f046b287a91a924bccbb781989a931a5c34794790e4630d26a3c0d3216133ae0598ceb1ad134a640f88de9a4f0a048464d098c0a182c150921d2ba933ae1728ceb1a12344a5b1c60716c62d6a684c1c501be599456bc69d0c0a1a3c3048ad699d714146894ce98c0e00ec01f8d0b1a2233fc3148b9a95af11d40c884f094f31aacb3540b385ca02cc56b8d6109fa181430484a908ea13640208d63287635942518cc7283a17cc53c8d38998f1a7434784f095af0b94302860915ae12c44b1847509b2331c67694f1033603b46748d29029607d2674d397030a3522663c4b12ab2258c0548185163f010408491ce82d705acbe84ad785ca02a455640b385ca2b5c58f80b2955b06445564b1f963e1a7423e869701521442657c1bf2a95324e0cd81f4963f2c7c3028609096211d426c94f103362efe0768b9782a207d258fc963177e33840c280cd12c633645cb8cd7035252cc4148835163d2e5e0548b96905b21844164bbf830a258c5df82d92c12337c1708ce9038e054489b4bbf92c602a466c8b8d00f202dc4148835163e335c5cbc03d2f112e3607681ad035233a46cc8cd697070b6416e978719bd2c7e079934b2f0233c2574c6970d3a1442571c6050c0e2b8a11ec4992b0d02ce30286070c12358c258896308ea336c26c802b00ea032404994f1103a20640cd916d01660b6411e97871aa60b746aa8ae38e36467211ecd67047a5e046b2423d8936217c01995891aae517c6a882672b2a346407a92872a960dcc1c98d5d047a354a56bc69d08fa1a5c05485130a212ab634e86050d1e) (q (ReplayFast.packedGroup 6 0xdc88184791b390dbe17284b50d1e181430484750d3a13c457180b316b6545c08484d90c16520c01480732b0a024a18dc105016602e417284b50d1e181430484750d3a13c45718b5b2a2e044ca1e810909b2043c305836f0b3e00f401480730126208443c943d2f160c6c38b82a51b010c6ebc586f50635169637a86688b3f0b9405c84b50c0a182423a9517021e044ca1e868f0d3a13c41b7810501662b8c5ad8b1f09b2152c303944715a6440c2cf8d2f1afa0a9404c882122c221e442585a51b6e5e9c84a83170dea068c0ce81a505b25e146878d4d295e378a2d2c60720de38221b7cae30c0a181c12c836f04c609743368d712dda35b22cfcc710b3e0a9468d8d790bea11e22cfc09922c2212c2fa81ee820b02cc05c82e5096a1a3c302860908ea1a742788ae316b6545c089943d163e152c3038cf119c233740a285f504c60414a238cd7220600d4676847989320a0a082c2e5096a2b8c670943d19ba098c059814516b62c7c01e810519aa5eac5c18ce7054607bcabd8316820b02cc0a282e5096a2b8c5ad850119da00e424c8c80817302cc172810512c602e423c80d10a0a335223cc2e5020a258c2589559021e042423c80bf06e602e4304860b007a00a4039860508ea1364059859f00aa05145b18d0f19e2517c1c98501012635f46c79301103a07e4b4f459f85ca04144b184b12ab2042423c80b90c12182c01e802900e6181423a84d90a9602cc2d297c102d634446878cd52bfa129c2fa80930ace34a42cf45a585ca00f44b185a4817f1824305803d0052520409880bf239d169628291ce81730b9408284b12ab20424304860b08f200f401480730c0a11d426c810f0226152c4b180b303be02a4bd591cf28f6273ca40822d2bfa159c05c85a509fa2b9a2d2cb1f019600cc2d29543103a2064408916d028a2d8cb2283931bc6363c0d394ba817300f434b825923422b5c038839f01de02e22d2cb1f19e633c466e81450bea320a23cc2e5020a12c4aac8109021e044c302860908ea258c34f860b08f202a42d2822d237a5df499745a58166032c30382e50962511c8818ae715a631c4aac854b12c62c7c2d28cf319e2335c6768cdd0bea15a4641c267102516961728963163e02cc06586050c1212c423a84d90d2e181c30580752a86207440c881122da09648d08ad7007e094c16c802900e202bc07780b903460dbc1c68d2088f3181c17281050962511c88195590212043c089854b12c602cc302860b0b4a5f040c6847918df51ec11645a581660b944b184b12ab2152c303944722062b9c63786050b4a11e48de91ce8b4b02cc068802b0c0e0b942589447220631c4302860908ea13644b1860b0076038c014807100e609642d24c6f99aa33c466b8ced2f8217d42b48cd916c306743264b5b81ae034467045a595a616944069161012617d46784ae7af6a37dc2538df895a7051409e8d2e8b4b443c406884f22c2079c0498cd7033a336223ccb1f18e234446878cfd19aa33e468584a7028a17d413380d1050715a4409410581660b94a1f9303171e11e42d28447050604146878cfd15a62d6a082c0b305ca169434b869d15ce051409e8d2f007a0412573c0b305ca2e3c23c85a5088e4c0ca1f86970d3a2b9c5b091a1007e04125b0c2e5171e11e45b08033016650fc6404b61805a2c7c0c58d3a850702cc2d2844705060b945c78479260650fc6888e051afe00cc0a2802d15ce353c5b081e7109221348b6881115ae0b6405a4b618336068c0d38d312c8a37925adc145005a2d6a082cb6102091696059943f0b4a3072634d17f183d319e083917e8b4b02cc14182e500760414a1f85a52ebd2e46bac8bea8b4b044c648428385ca2e3c23c80b3287e16941418dbd18392e3e0378061020911e634e86050c161824114822b247e044c23c45a58166111c5b19303287e0b942d28d111a0633f4136802d19022b4e01c80311a1612a408245a58166111c5b19303287e0b9434e86050d1e18240198ae715a62e3c5c88d4d1a9e34ec136802d06ae443c6a288df032e16942788d7697234c0c0598b63088e50fc5738b8f15a600cc0c6818b2f9a2c7ca974b8f806636cc6dc8d411ae2099c0c5802d101a338c8b0954496c705140a18db695a702cc2239303287e0b9434b869d0c0a1a3c3048ae715a6062c278847516c312a42884b5b84ce320258fc02d00563372573c0b3033e54e256bc25921a64682569c0331a9e35045738d3b04da00b4887888f109e0efc0f383730336068c9438d16955b067cb469580888f0364a3e4369990a190c641428385ca00ec082806f0a1a5e0c059869d0c0a1a3c30497c1050611e4278923f032e2d6cbbb89d306d2111c4e987470eaa0eac0ed87eb0881231e0ed80c4888f50fc55688c7088d2ab66a78dff1a62318cb3848c78e8e1d541d5868f0e821f54a1f8607118e2dec69e8bc1155a32e42e68cce955b3474bd88b612ce1231e3a3875507561d4c2c7860715ce231c56b8ad317221ea4bd248c78c0e0f2c5e08bb50f524c02223c7470ea6163c981844718de2fcc5b18ad6888f318c55643698e8e1d54303860b088d0a0ebe082e500760414037850d01661d1c3aa86070c161824089810900520a0c1b4844784a2094c17e83a886d301ec305806f0c0a08aca1f844706d25dacbc98da286d31a5c34787230e8e) (ReplayFast.packedGroup 6 0x170c34787410faa31340528c668247182c30292f3016611740c88ae32f1a1d540c5869f032e0fc46ad868f0e821f5430397ef020a1404bdb8107176a2d641fc8cca8243003c0c5810303221d5434f819707e21d4c34e85c30d1e1d043ea87470c0a181c3058d55019a036c67d8d63020a140408481071ac20484091945f213208b4a1e83ab193243ccbd78b151749048e34787410faa1a7c1678d512ece2b62090cd5b0d3e1a3c09082cf1aa25d9c5558add07f22ad2090c7470eaa1814303945f213250f41d58c992f6e2e22082c60b0c124a32007c0b308ba1d4c3a0810501a60dbc23f94472c9e003c6ce8d1f1b4215a42b280b308ba1a7434784f303c5003e23f836f288e593c08280c90206031c059845d0c0a181c57189ab001e0dcc8aa89631a3235946b397b71ac215a464f945f2891003e4d5847f06de511cb2781050192040c0278053018e02cc22e869d0ea61a7c3478741001e00fcb0497ef19f633e46878d0b0ad241b42b2819b024620ec47097f128be064cbcb817f19fa0b5468384f30faa319c1548838801f26ac23f8ae306de511cb2781050192040c027805300a2031c059844712c635946a997b71ac2112c2b48483024222ec007949a92c7055c83689632c6251dc6894963a0da09f434b869f0e3a258a223c9ab020a032408180c71a32111c67c49ab88fe2b8c1b794472c9e041406481030c0e5e648aa89ab15ae282c6978d311a4234745454ad795ae355a505d79922aa2b8c3a094472c9e1a3c5058ae71b7a33a458fc1930fa92b9e302860717422e8c5c98ae718c52b5e3038d651ace5edc545c7a91745282e66292532f32455457194472c9e181c6748dbd17462e4c98085690a0a342a4d5d79922aa2b8ca23964f1932054458f89ab198a494c6748d3506f6364a4d5c6050c0e26ac6978d311a3a2b5c50549ab951626aa58fd79922aa340cbea8bc0951702cc22e860506f6362c6c897a10ad21ea465049ab9b6e0dec6c7447f820a032406a8103018e358c68681512a11111e0ab950886df041406480d506de34340818d6302b2034c6cf81c5226d0dbe1b7810501a603242828d0086df041406480c706de50ec25b847f151609f4223803f2119111e571844713552a2e23f8ae32f32455454589ab9a22342c3148cfe88ff2b8c25b8b1f08fe2a2c4d54ad78166117430797a1284a0dec68d4a8b82b254224d5d799016618143038cf91a2233fc681837b13562e7c307915f04ee33f223fc15903ea09f4545871d08fd2a2e34b869f12c72d94198447f9a26111e0ac81f504fa51dc934436f820a0324081850519f507a634e868f09e5078e2708553188104160828ced0206336c059845d0d3a1d4c3a081850b862a94a1d8564820b335c08285670ad233c40f18cd5019e53946774105820a33bc0678cd503c7040c66d8151018e5422082c10319b602cc2258cd7009e014c0828cd5019a33845718cf3030a33640798b8d023e20cc41b883b115222e447084830c52337c01f915504e2473cbcc9525076233c41b797f10c1e45c42e88464820b040c66d80b30896335c06397c119b203cc23f81511925040e08180d1019633542828c728207078c223803b00f6507408280d903c634ac56b80b30c1618149798d7b1516183c6ff827f088e00ec03d90c7018e352c0ce8963106221240f4810300e212eca1f48c780f6231a4b1c0d903c62b5c223803b00f6431c07897ef1b1a013c063811d06fa258a545c0d90c162b5c30292f303c635ec22397ef1b1a07e401d807b218e03c4059845d2fa6373434f87551516377c1f58b5b10a62d8c0828d2a96c7013c02880c706fa4dea5adc1f900a2031c30287412926084415083fd07ee029cacd8bce95172b5c0f1844700f6031c4634a0b8f52332242cc1f900a60144430885911e208eca4983b30cb9078e05980cb0a0a13f4685844b15ae2b8c688860b0c0a4bcc67e860f00a6031c0f1803d141612dca5f814f0a9601c42328271114e33fc45994b0941714143058ad70c0a4bcc0658cfd09fa078c01e8d0b15c6344402980c714162a2c67f8271029201c2545c0b30896183ca5888b510aa22a4a49846506a6152c4e94a0b8a42032c2828d0f15ae2b8c68885f50fb5078e0658d0b01662b5c5718d110c1e077c3a387530c0a181c3058cf91416018c25b8d0f0b1e15a464f8c9d0c52078c67f8a8b124e05ac0ee4a0b819633e40598ad715c6344430780c70c0a181c5ad8d0f288e15a464f8a0b0c5233fc8aa8271211a5e625adc0cb19f202cc3078ad700a2031c3028607163e33fca588629117628a443091512682340a58fc03f22aa4544bcc447f809e014c23f4ae781661174bd486292f412b8e25c8ae288ff11fc08f4ad781ae5f2c06c85051b3d2b4e06b81ee85cb068ca7840b385ca5e0405949cf8936443a4b1cddf118f0bcc46348fd8c0a182ca2892f3234121e607097e48b3f551c406447984d6098c1348d7f28be36e21b7ccdd28be338a18dc26d04ce36cca2f8d7a820b00f4bfd40bf8eda23f205cc19f2b9102ce17280b9096a02cc4b18b8f2b5102ce05c860905ca1814a8b8113287a042408784b508ea02cc34e868f09e22c7c5718b5b020a0c6c6d08d6f028a17d41b797bf017e096c6c1436f85ca5dc41b740bf896a2b8c6d086090c0a545c2a586072f7e02fc6c194471a3e)))) (q (q (ReplayFast.packedGroup 6 0x2544403872b12a62354485886f0f12006c0318477112a28444c88a0512ee10ac82e86b1061e261c48d48958ee2258a239c03b008234744f489610be21344288869b0da6257c15685bf224e25548ca8951100e1cac48587890bfe006c031889508e6251428a86af0df6174431f8641140a479c4ff494593da27e44f587e509d214b44d892131335225601d80411a3a27a44b085f109a25634288869b0da6257c15685bf224e25548ca8951100e1cac82094f902ba05ec4d7842313c640ac27483f507ae415c19c89788e57174c35685d50f920fd44de86ad0f1213ac22e93a10e5649644b781e313661d960bd89448e57345c88c925902f625cc0f189b68b7f010401d89610be2134428886eb13b10ab64f48961008200ec2f884d10a221bac34d958d1a3a1d6c395872d055a28844c685bf145e1f541fa904b0fca2ed22dfc5d30eca17545008a291a2e27d2156c9e912c2010401d85f109a2144434d958d1a3a0ab44c485bf144e1d7451245bf8e5a1cac3ad87d507ea412c262c7e513690ab6020803b13d225842f8895f09a2144434d958d1a3a0ab4395872d0b7e174c3b485d51302266c4f5853929f213140ae96ff136116fe395891112a241043ad85bf13221f94274925512fa25e495589668b7f1cac396875b0b7e1f543f283f5209626ba2dfc72d0e5627e42e88a0529f205740bd96ff13750ab63958041007627a44888955121621ac3ad89610be2257c26885110da61a6cac68d1d09e2023c4b192590b7e26444bb86b1050e0c3c15686fd041218fc3208621145916fe92c85d30d5a1da43b285bf29f2260c4ce896f085647fc14389b30f8a22522dfc72d0e5605742df817b131643e468c96ff1305262e396872b13165bfc4db4963808200ec4b085f109a2347427889e90a221b4cac6959b24b20fd4b71818f0886170c4b189af12da227c4d4496192be25842ee89ca92c327444b08a1b0b8e17144f54a1b93a225844f4803b0082347450d85c70b9227e4205902a943700ec0208d1d0b8e17244fc89b120560fd43404a198f365a6a50ac40b2831261e31486fc92c32744020803b098e1444375958d223e17744f48d1f12c22e6c3c489fb21f2261a4fdc9fb0b92171450249fb93f6174c50e498780be01740308063146a172450c8987142a348450d4a35932228b45198a351a4310ac56d4d1f8076010468e8063007a017c68f911f0ff1347e3e6873d0e861dccb404d1d8d1a1a4c2884d1b8e7a1d0c2c74d19899643e4826817b1365345e26590f892cb017c02e81f492c325842e489649a2707ac5354d0f8caa46e413f851f0d861b9426396d509d6039c22e80b3217e469c1944d0d87361d62685c50f0a161a9a546cca303e92a168b597f094ff29fc98a8c1d0b262a3253fca8314fe165c5424d09828a17d40f34d03829a52549a78131026e163407d4d01a13643ea04ac6632149002e1528095001608422cfc02b0b3d33fe0ce811e955b032c5564cfd88961254232436384e6054c1b183c499f700ac06a880e99f3127401780d902862032678c1c12a9d33b62af81552a0d33ae2af8ce982aa12cc2da4ce780d2019c3384ce3874a4a9c1d44ce181161c6c3354cdf81861bcc219920e92871d743b4894299bb12dcc004cd981a2540266bc49d094a403266ac7850b2e4f72667c3f7067208343b6894710fe0d7a662c751228243f265cc33707662e82654c0ab08020dc2650c13d0286399264fc1cb2c8932760a0811e99330a64060808c991f1b3c16682d303fa08aa646c193031a0772493c3a9124e0eaa642c03d230902d606780b4990715fca058025092131ce01784dd093a487a633c30f2bb9318e356971c9883069c0d78ec0979f1e642189196978314b45734ba59f8239241548f8e97470d1c1d74ba18eda4a6a390c6c10dc61c82486c6b712192e7e26f8fc697270ce48254b8f87f22e36210828b2d612e261fd88949707416c81684230d052d964aa890b256d2d8e36b86fc96b71b5c356872886b30ecc19b835896b321a49d3968296830a5c96a834721e209343ce95c120512c5626384f295cf17f48ba4add8b2e1e143d74ad789ba550a55ac5e90b652aae7898e7b1d892a6e3c186452305257603a80c912ba4a2a486c5fd121a21948e34a8b90d20fdcb5c4a0b8f3e02ac1a091489357108c19c83f92ea9258e01f803d0eae1d241d748ef807e00ec352869906150cb6070832c918f12a4795483982fa0d3cb03471d85de0cc2107c357041d166e015803328ad11fe0d6948a888f2c141b7c42315e1078e35d859a8247067409e944c8243274c2ac85610eb1041e31f93308087193c36b86b30f0224444aa9553191e46549ed400f8206003c02181911a31010e0078103018e02cc22e869d0ea61a7c3aa868f0e8206440c581971a721f542e18d5b07e204840218d6309d6033c26d8cfb020a0424083812317860f4c4638d5c8247356c09183f91751048e5a185cd1681010e081800f0322182c302812125e635440c58d3901e61d5434f819707e2356c34787410faa010c059845d0c0e2b8cbc6812319f601e427e8d6108960dbc0f18d69088e354cbdb81f9176a0fe447744478e3a182c304803f22aa00a4bcc809b2c390dbe69c97c30c0a181c3058a9b1996077449397b683c7003c0c88103032e356c084818b0eaa1a7c1f887530d3a) (q (ReplayFast.packedGroup 6 0x364a759c46d005139ce7598f13034639ca733ce67035a06840d58e609ccf2aac0cf819d1ccd34ae16e8d2a9a1b15d468650ad83261f4272bd0ad09be136c72b50ada022138472c4e4184ca09a47c74ba5893a1daa50dcba51c82286a855c4690051429622d8028a13b0fec14486bb2c9a0f520abc15701da53ea845c28d20df181436586a6998b1d546624b8985122e22833c5c72a8540be35d96b2a01b00ec8a94f2b89624dc2326c1fd044d168e07984a30c9a4c542d14e7b8e8a1d5c2b24e51889653824f3c9e7105e120271dc61b2ae652f2704c035001202c400088029bfb05148b443618c360d843ac85371a9937de24e968b0a2d208e45e88229be707ec178803f096a186c84582b1219653126f8c0fb27d137be0ac85ac9bdb131cae64deba76209d46a24de58de64ea26f1c6f323f536de00f8db69bbf080c1294ddda156376e34994f89b8b03840384dbd807a00fc1d24db7803a0d426d8c64118b936be82196569b5b00fc13a807083ff07fc116493f86760a2449f4da18552183c5614d9f9e4a3cec37c8f3e9b3b0a947284d9b805e00b40158e3a9b271e341bf4d8f80de01ac2d64d8b8d7a1a2a6c4c2fb09f61a9a6c2c0ab068610148334d838ed20fe48564d81a5d63bf26bfc269190135f63ac856508ba02ca6bcc64110d105f61a7817d07d935de3b097269ae31d7c45888fb0c261eb410483b106e135be1d987870f5d35b63e887d30e8a4b926b2c06d24c5357e19c8ae6825709340954d5d851e55726a6c4b508aa11da6a5c1d9250d059e03b81668a670a342994d4984fa09e41664d478d821b8c3f9871e9a8b34bc1b88345049d3506064946c9a7f00ac069910e83db0de40f6916713d522b62fa81451159168e0a085a32302327269ec7810fb134ee1f893850eaa0d3ca0a4911835a2572239c3f908e5010e57d875f1a762c0c69e8b050f0208c402189110b32165c575895512a62bd457b80ab232a23ec29b97189a7b178c2e48af89a772bec37a8d4115f234f43fc8d3f0b2e34ea6a0c5dd0bc62bdc5828597046134fe37a8afb1a7e1fec32786ab0ebe18342f48af70f0a171c621854d15e624dc497845d0d9a131c48588d109d64c64289851d08fa1bec91586d515fd34fe69e85c9160534f669e8af328022bd42e28afa9a7b171c57d4d3b8bd22bda576c87115da10745784d398bd217bc0994d3581e606a40b44d2f86820dc2695c25d25b534a62bd8d21838257f268fc1c7226d04ae37595a70916030c21c830b05320a54b3d802902565a1268cc27706e1345e0a3949e99535d645414c998102029a122c2450cc65bca641c4b90a51089620095e705221b2c112964898e71d7c9eb87b0985b18c48354237931620b411b4b9f81461c3a5cdc30f2c5d1a2e3db868a968309e41e24adb869e4382546d6fd2b192a2e5d483f9165528d607981ab02cd28c616f898a850705041414a2b945613845cf4a2b9c8a136c7214a25827e1f8250dce53054a3e5a506c6e32d5928163de970894071d441a7834d05225052500c309295127fe2fe876d066e248a3a7c7530e921d3c3a192888fbf1f7c95149f7896e44ca4f6d19f035e069c76749eb827e04724ddc06f09ce52d4111847a9373055c546400b84c6002a091c0f3024508f601c823c936f1b5c9b740bf8d6e02fa4b0c6a312c115463e0855086df10ac1b749b585122a2a4d9c3f7236526c606f9762934b182cb81493d87ee24f24d0c4952a3126761a18ca889a7134c64c4991895a320a196c2ef0659263e2168b40931b096ca9e47218fe61c824c5c0cb2b0112262a08488931303249454987815649324c1c0ab2931260605593bc86e302ac1b8477d81561df24bec1b727e925de055935292eb1cfc3a087430e7a15841b649738f7249ca2cec0ab0b3925c620f92a492df1aacb0149678f022b6a4b1c76325f5258634a92168e671d8c399494581a2534a482c76d120915363af854c927b1db4a25491b8d7e56aa44ac763277d1f963af93ac8fc300bca6147c5897609fc8af476b89ba001c40e8093000a003463947658cfa1cae31984568da7525484f467d8156528a2dfc393240d14f626e8cd8898b29b452a83fb147511ce403904106724e6c33e83d4813f11c429e90e92196027c27943b7875e0e9c07e9600855b40ec61241e38076010468e89e912c217c426885112b1a1a6c36986e50dd6257c1568a23131e2834616842b0fc2254c4a888fb2082201c0f18a33076e1f942748413137226949db897483c7078c8da85d31456280c68b85d513ed0ede8159419140628c4ad68a2a83c71e2c2ea85d30f8a27dc5019259252a25d40f189b8855b27a44b08041007617c44af84d10a221bac369869b2b1a347402f805d00c2018c156847314122624510878b127a25544a891951216201c2628a270d5a1f241fa83b722b219043098b632c060824186957f12e10ede3568765136a078cb8e8971076e2682262ca09127a25548ca878b0b7e287c95d941913420fd45c984c48b7f1904aab845d09d627cc3b589fd29f206348154473808200ec4b085f109a2347423984eb08ba13c44f485110d361b4c4af82ad0b7e449c4aa919512a2201c3959259112a345c88c818f2b8625dc51686b127412256020803b12c217c42688d1d08e613ac4f4958d0a221a6c369895f055a16fc8938955232a) (ReplayFast.packedGroup 6 0x140cc8e0f02aa196408487eb0a961bd47b78cd71c3e194c3438e170bc617a42d980630066020c8ce850b27fe429270fc0050dea46ea66bcf711c663d747648cd71eba09947a14e0f8f7a178c0078e0f0eb2040401d80830a1a46741a6850b214925ae01c8e688ed717a450046738ce606840ce8ede8ce73c840d28eae8cb700e401a8f00800b1bd43fd87730f96157c3128653000a17a4a724653897619ccac1806b0cb1001675687eb0fc61bd43fd87cb0abe13b471f87730c4a366c69981130cb633242f4855902aa063432c85b30d0e124c71c800512961daa002ce2b1992366c3de81130a960014329494b929651a4613476b9e72531c78346538ca63b4c3b5896b1caa467c70f4e3f8dea1fec69985e9153f19ac54f45df8bda177c0c14e398dea19a475e86491c8a3eda715ce431dc90016089854b0df228ac0028e2b1c7e1dac71c4e459d7a3a1a721c13d02863b7437c8eee99af04fc233c4e1000d00ce01984669993035c7224a999c8a036c0698e328cb7152c7bc8a990cb61be47b88e331d92034c72140218042594a54fc309225216ca32dd08f1c8a196c7a5439984060e641a84a999ef23d547ba8e351d9a465c7214a95953e2a643228a948cb312b48e54651892e335a323c6510cb2191c6644eeb834a3baa76cced91fbe3bdc1bd8fae9db33cc477583771db13cc61bc837d1f493c8e1bc837d1e8d048e1bc81229e3b29d478e8a8e9cbf17bca384aab9cbe2aaa54fc64f153d3c762e78a929dff171c2ea8a909c2f1bd43348e170c923d7a772c13d02863baa771c2651f3902c603c80b09dc318248d64ab59922056c55a4ead8dea1fec699855f1d5a4c8c366850522393ab637a87fb032e570c8aa86f50ff640ac34987e71d5a12b42884ead8bd248c24a5c64f28b523165328a3b149629b44a58a46856f231428b421585920adc10a92928a6b500c29a90989d1f080c0144e818ce219a413d96be9cdb00bc06c8e809c5f00d47174e6781ae3a3a555caab1cce39b40d78eac9d7f0ddc75f4ec19d823a3a763c13d2e420792760c0db2365001e0038eff00193af6135826304d23b1c7c94e7380ea068c84a97bb10960c3ca1c4e43a11e1bd4721813f1cfa3d74a5480e31cf24ce40d787eb1eb1390e2a58035001b00bc408881d09c2532c006921e9c5702cc7218ee10eb200d471590b1031a0a847dd81ff05523e2270cd1fb183d00167398035000a38647718ee51fa23b82739cebd1ce538ae721859f1e45196e7158f4f1d823de432d8f509dff20749be4e879d8e3a1a76bc1ff045a182c3ac4ed39da6531c78e46539f363bfc3298f369d8f0964a078f9e9d7b12742528fc89d0f09941368f8c9d0312746404e7d9e961be47af4e4d9dd63f647f78fe71f22393401a813d0552128413380d12f3936de6db81829c9710ec1d24e3f805a183c250942c9c5f00e401b8ed69b63144c2768feb1c96137c2fb8db118b5194e01694c6841717dc26d8b4518b6194c1058f929c5b016402a80d904ca09b47698f9b1c7e3a1c2fb94db034655d2713c4db18b5385e132826d1e89119e7138e1708cd00ce01a80329c4f144c7bc8e2d1ebe4a3c7a08f5b09be20743078f309c2f144c276813f1c2e3b3475e8ec709be183c5ed44679b36144c7078f7900b62044451881d1d0238bc233876b1c4d119e2338e2f9c5e551473e44678c1e136c233529b807e09c4038528f9c5a551473c4e819d02551471a4e939d260694732528d82262cca944d2891e4206bc757528b9d223c940d48ee6a51306b40d48ede9c4753bc9858e22a5033d5c74881a31dcd49ce7ab819d1dcd461e8c394eea4d327b474f8f6d03463bf27e8c4dd2a061dac40e86531e6322ac2334e618d2a0a54146928e806700cc7304eb79d6e0694798495d85c2257270ec1a3034e3874774465b827e1daa324c65b0ca619246644dc58076371229ecf251c9214f47e54fc7807e01c2739cfd109423f1a72fce671ce6069c0d28e5e9cff3a44a788e489c8b39fc06880d91c8939fe71580d51ea138467088e77019238aa707d2691cfe03540678e0e9cff38cc0648e7ea4d3034406c80cb1c25498e78c8e8303523b3a06ec03b01ba01c2747d30f26123a3a926c1a329dd3f3e2fa8fce8e071c0c7c74e1181a2032c708497394d6193c53247938f2625ca381d4931f451c0638186750e0148762fb8fd2a42f2bb4bbc520fa3f6481e2ea85c917ad47ee5ec85cf18112c5658a8528a3a70c3c58051cf92fe0c3c4b651c78dda5a6a8decf3b1f02067478451bba8321fea043c299010e0c128d9c0cd1cfd468627394bca33f0694888501d8bee17d480e5185829a46128cec1d12aa9465e06b80db1efd46161c98134a3030a9404c5175833e53ba734c0331cd145c606680d31c1d45ae16f895c850700d414151699e1a068c75540b1af7202c24e7c039139d459e560830f15f5456607c8134a2ab12dc8a9c0e90a51072e0e590eca293052c06f97dea28312b4a935133829e16ca87ec02f243d3e9eae4882f1341343609080ab1a193e8605583650eb13e7e7d08f9f04d609747d34f9f9f423e7c1308fb69f43097c13682691f4143ee7d4825d1f713bd60df93e89c3b00cc70e8ef51df63bdc03a826d2a06458467c50f9875a029a3a7c5850e9d434e94080289e270d1c8e94d938f36163a11ac3b3046a))) (q (ReplayFast.packedGroup 6 0x38c9054ec19c6e13847bb4ea1a436252a708c13d1ce5362625d913e95d3033c06d8e9094033624824494f81a603547e947e98d5a430c95143999d823842184c39903160c240aa8ef10b62567c78c4659896e13b2184c5ab0dea28041cc80f702aa3a842b085590bde178c1848659129e020c8ce87e90189253e2f185ef0dde03dc3de8ae91a3a144477286a5030606344a787ed1e891fa60c687e89e8b1ef43f78f449e9746ac7b24acf959e2b2a7a2c75907ce565a7a1c36504f64d5279dc64d0d4d3ce646394c50a213c6625984ec9e1345a47c3461d8c9a18743534f078196034470a4effa2c2532a770c5d50b8e2c62585cb1b162e173c5854e7f9f9639fc2708e489b3745fc6cd8b3c9ccf116ca0b4cd981fe044c6db4ccb99962f8a2ebca831526175c53a44f189da1b3490d84f1099211da1ccc3990b5529465fa85c917d12926424884b22da45849858cd91c2928de5288a3707f6292254fc4c72b19231637a8ee08ca7399c7eb4399a9ca3a841cc94010bde044c77f80a329e657f437a80a5153e47943298e2f118a105478348c5873217bc8f28eff014a3a84a00811325ba2312783c4c514c63ffc2fb8f649dff0e64778d4e51dbf157c2764ec181ae45c2169c6d105a53a9e09e81431de139ae7868ee70df23c22733cfa30c523f3272ace671d8138e61be837b1fc9335e77e8edb06ee3bc21ccc3990b5531b612f8faa943b2b041fe8b3287330e6466b85ef2bfa0554a8986f514023a848778a1d0bc63a041848ea10dea31aca308e3914e531ae7178a72943b37747a2476b943a1dac636864518d5287660e864518b91dae3b585c91dbd27e64f989f90b8e28724f9c9f3144e173c5094e399e0e3a9c79d81a91e1125c629889709c5f3c046cf819d237a3cc437c8f0c87330e642d54ddd9d763c6476781ab1ed90e6675086f5073205542d985ef032648b4a8995fd0ac2157c54f940d1a66178c7a18a731e72498a339ce691ed63b340d58f188b3f396472b8cd887333a8437a8a0102aa544c6cf85ab1cd615843e686cf0cb237742f78d1d26463964afe921b0b6648b42498e811dfe15641848ced0f7a53cc9868f01006638ac0898109081638e433987ed0eb20e647178e570b3d19ce3398e549e8f395c2fb944e9cb3392472e86f91cb13d062fb94049cd73a8437a8a0102aa544c2d58d9f0b6648b47408eff0ab2158467687bd0bde57f4735850b0bc61bbc539811303263c04339819d0fda1d6415a86231e8139ae2f795fd1d421bd450081552a26367c0c98f011cd63d162f18a729d773d1479a81a51d753d160d092269e871bbc74083090f7a2a7ca3082c32e3e1d1c17b4f4192963c3217bc50b05ed19ce3398f009e73252c8ed46739b3e19cc73481a10df2401a15ac2b524653cde13491109ceb498c7358e7503463aea78ed4f11d212e9e5d38fd69dff1bd430386052eca25ea712ce751c4a39cc75d4e6b833e06747354a739e3a3bfc53e85c914e53cc69398f249e2b296c28a8a629e0f483c3244f01a0e23d5a77dc50d05de18f2548c5d30b8a2a42772c08315d20222771c5d30b8a304a734ce691e66067477d4ec99ece3b240d58f149dc3459c8ea85c92ea534ae5928b2d16460f2c59d44cd827e34aa03ec07d014d0236266808c9dbf191462a4ed78d1e1a742754ed3a19642ac4a2417da7fe05f48694ebd873a0c2a75cd10517e93ace7598bd9260a2f4a759ceb323d6307a759c5d10baa2fd2695c37b1a553abe17683309d5b053c8ac4ea1800a16aa743c2c3235d3a06037937294f709fc6e24a7794f6193c53b4e698342069475c4e5594b6298c2e38a6095d350ec5744e4d898e57c26efc2711bbd0b56347869f05a9094e1cf82529c8b1a4c93b4e438d1a5c8a312c76312465fa2299c6cb0eee1894168855d08da0a4cb3d8532858f1da459d42b5856a0b1a71fc6d109e1387670e8ac89c6709fcb074e2d8d561d7c9eb93dc9c3f108c8c74e1d956207ac5594e1ba3a62b2210cd1e704323aca70bd4d1299e060a709c77726fd383e1fe8ab89b6343842884d9ba2fe0fdc56540058bd2001466bc1590bde49b2665c5c718252d365a68b430b922d12664c43125c532865b5851516e52ad659183fd15610b26164953e95331a4cb4c45578aae3b8423a4a458d5a1aac6144a399f1a3efc1ab8fb692d728e41fc8a44928b00a4874845a8ed717242ea8c56800b00140a781091a71196e35693e3041519466669639199519265f18515183d082e3b492a2800b00143de81130dea1f8c3f3855f0ac215640aa86590ff634cca018ed70c7a082a15dc2bb0655191e25d910a8417479c25d8e80840734cc363960c800b044c55a80048067332454c40058dea0014019876b2b861fea019c0050fce1f8c3f58ead0f7a1bd42b085590abe055408481990cb200cc70f86530c921fec815868f0d261a543ac845b041600ec0e8808300520d3410185df06060c24905420b8fd6044c34386470fc60664707854b041519262f486488c8f191c3289015092a403a324c6f5061216cc0378cd6841713b46cd865b0c92082c7718e4c841738b41058db08cb725ac32d8ee500b6444440888a31c3a207475089451c2525ae4b5813d028632846d88e1b1c3a4ce24b5ce3312d6385a719c0351c2f17dc6404cd78ff634cc19940339d5a1f8c2b085590abe) (q (ReplayFast.packedGroup 6 0x1bd40ea92530a0e34d489c41d581821a7434781d50166117427585e90c0a181c37a87f71c021f6c8f841d58bd20fd40f080c12ede428c37a84b726e2177457185130166117430286070e820c342f491c503aa1b5c705979b290a19443f4875d0b9232d2060c0c10f760b940f086f50ace102c208841306560aec2a585a70ee634d4891921b280255dc16082f316d2389415f85dd018625ec2bd85790aee15cc1d28cd90aae395c78c87a30ce63c52160c0c1057634d43b987cd05ca292215dc0c103c21bd420985068183078437a83e10bd21fdc2bc85770586169c2d48113058200ec070850f0a16371431d929b04ee0aec17580c1063a10543e0862102e60f8c103855d1289188601d892d23920d3c2af894485830b0c2d485a70bba15dc2bd83e10bd21bd43fb81e10bd60b940c6897b24d2044c160958d0d4a23bc18e841523922b6c1f942c18dea0cac1608a2514e50b0e0f0873f0bd60f8437a85e90fee15e4287850b0aee038431d82bb05de15ec16184071d0e1d446f483af23210b0e0f086f50a0d0aee37a92d705764d8c1958a7b05861884743473f8bba15dc172873f153e31321f0c1e10bd625ec17286f50af615dc2f485dd0fee279c1798a9f189a169c2d4811314ee078c1f04a779cea29ca512c4c71c7d1f6ea4285151e310f861f087da93cf0cac203844292f7056489b473f83c21bd496b93630b69141e335925d225216d2172c6f503c212dc9b884c705ca141c2f4873f0ff2471238ec2e905ea1a9a283c66b2dae4b5a172c5eb274a1bd40f084b705ca17a43fb857b26e203bc2ee850524d22a042d4929b21ba141a31dc79b21ba18ec38e45079b1247844bd42e58af61bd40f084b726e21364577850700d619ac0ac92d728c60b049c78d371ad633dc1728d148a0f1bd40f084b726e203bc74690dd0af617ac9d28b5d1b1247842838f0912f5141e17991930a0e52b4ab2497b832e157c778473f8ee616d2310c73f1c1a18844a547db882a0c7422147a5a3860b6c16f8e888f4740449ae90168ed7125c4f346f7a5122a42357cc1d08a63112350c44b092a120a2cfca55149629bc5339429148d14ce4598482888f2124425883122c24d2408f42b581e633fa0f0c6f51ce60ad4303860503c219a44bd43dfaf1e3aba0f0c2b50166117473985eb0dea12dc0f0819503d255e20f0d78f0166181430386f51b4a35a48f8826b02061f6c54a865103c2174c2ea87e10aee37ea15ac57b03260f7c15a84470a66065c089951b1ce617ac0c680330a96157c72b8a5b237a15dc51285f717b114ce2998447832e0ad41ef84471ce639ac2f585671cb2063463585b71e0204f46cf8e2f00ee2102223c3df056a39cc37a921b1e9a39cc2f58447032e486c0c68f011cd604f472c8d9f1c5e157c7a38e5714ee4082223c411240a065c90d96c3031a167a1efc193056a111c1ef853382aa0b5a1efc2b507be111e0cb8ede87bf17ac73983df088e063c71792851501111e67484ec87bf3c0490d940107be063c7178ca90bee25cc81043dfa8023dd427642b59ce617ac37a84b7274a111c6b29153295217742da806700ba031ca6480e3022642a46df86a11e9a339c90d87770f361bac86e8a730eb213e493482b507be14cc20a46a18bd217741fa92bf1c223a84539876b250227b474b86af0dee4cec99e87a30c8a1e9491a8c30888f065c25b81550b6a157c3508561022614dc0c68f5d1ce6393420a92ef078e111c2b983df1d81111e28284469c233c347c38fd71cba38447554f0992963c227aec4b71ce650047adc1550b693d3633492bd04ea4372775d67b07513b062828aaa9d5f5e0c6264a038eaa280a5d2c0d517491f7e36b87de876f1d5c1db4ea7852a49920e5c1cb2e553a8e3b98f5a9d1b09c47574e7f81a6460249fc41b127d2e6e3588b9a99ff04f467f4e7784b64d02737c0851eb933263cc8cc89cc71b04b3a4e3b84f638ea267c25b2b21122626784889a0336f4680464b87ce192a715c77121910d6e0a0835a8a9f1d7c2a749ab8ed226aa6d7c7bf2d0d310636896ce962f1a94adc4b139dd63f7a548ce8d1cc606ac7374a8f9e9a310473181a51ced2a0e2118b1295032a045498a8f0b9a2a0a4aec95d1f892a065488a810b922a1a524c5771a39167e717859e888f0e6473f8a491d810dbe223836f083e2ef2589cdaf07ad2c467be935d1eed2c3e58b8b11162617245874e25a802104c991459f80663c046cf859f22c2212c71581e49b7f0e6469b8dbf1b4e04fc71246a18d221a842794e738dea17a43fc49fd93f627f451385cd1425389667b8d6b1a6e39cc68a4c5998b2307a6d5cfc51dce0de47dc4d358dea00143fc4a998da22a642794b1b9b562fda58cc0791a692c5e58b85c50ba62c6258bcb170b9a2c6a524cea714923a8c0588e249493389452481e49d833b047c44a259ec23d5c7678f7d1eee09a45124f899d0653c471b4f798bee5f727bad21b096613c4b614f718be23dbe26894f89ed71bcc8fa958c91f323e43094f5d85f2421a73ed0bd21822d8a709c68d0d2a0c0a111c2231c250c7e73e8f5c863b0c7c18e80709eb7570cb6993229eab05bc0bd85f097870ff41fb8bc29e9f28ec5328a55127a292a7a2d0cd29f13c665ed864117b93a3e02094c109163a3a751cea309c23852778ca951cba404c99c8eaa9dcb) (ReplayFast.packedGroup 6 0x14441f8847d066a41744d585c717d11c2e99187bb0d821c2c37287db1a761a94288847d0ad641742988be8971b40ac34a86c10d261a34ae1941902de0fc40cc8e7b1d46231ca158510944b060488b475b8eb617c228ccd650a3206640b981148a3328948a9801d0a311d6e92d80a385ca028c2f2875a96371ee46af475b8eb62ebc58d85c517552c6eae18b078b8e2ea23add419070a2e3436687d505d21d6c0558b1b160e2fe42e28be6960f2c1c3c58ccb0a6233342fe85c50f722cb457a8339196933362e28bec99971e2c3dc8c0b16622fa457c85fd067214b465ad2112e4932ce60a8be50b962fda5e0cbf917aa172c5f34b8d971a2e7e2e385d117d12e365eb85c517a527b63ed8be70b32300a4d5cbd317822f6a051c0a30be1202e59885c18b8e2caa174c7f90fa5028e17480a305ca444c3fc87430156431454387c71aca05d408a451980da0452174c0a305ca1fe487740a38be20b9488986c101561d6c815941901462ef46038b3f17ee5de461e8c2b0f720ce429687850bfa248cb6288d30c7e190c82e8c3308fa5a9a051c2e522261d0c3e3815d0d8202ac3a2873d205650643dd85190f161f6c05185c10dca1a9c174851f178a2e7ca04851112c20bec17c8f692052387c5ab42e993560ba421183dd94ba174452d42e9850a1f747b4895108860ba4820970d07ba3dcc19c94548a332eb452f8c03165e108c3c08339152a5bfc55e971315ed028e17291130e861f1c17291130e8a1cf4360902b28321eec28c84cb0dca147cb6a8bc52ade028ca04851112c20bec17c902919fd1f6e2cb859317e514660ae82e5222602ac3a186c1205650643dd85f50bee26ac28c8f4f0846202a28cc5190fb6105c21095db148d26ae5d585d11751202e17287bb28321b0481591130e8617d42fb878b0fba254c46a880b08861b9c2e096790e3a0bec14a970d282e116c23e84fd0ade068c752480b8bee17d480285052bfa332a3edc519082e576c1b7451999ee17048028c4b0a4213f4147847b1ccd0b963ed925b0fb61794172851917f62ec46108c1f1836298c3c586d7135613166358b3285cb1f6c92d85190fb60b942f287f7150e14146599325098a044c40585d315760fec5d5480b987e301461b8bf50f165cfc2c989531f0a3aa446a81a321d50b963ed85e50fb614643fb84d105ca1efc2e985d519662a1c27e85050a06202c368938f2dce1a9c221817902ea0a3c67495fd1da627b452e480b9516044c75942e58a321fdc3ed8c370bca301461f973f12aa242c2688c3f05ca1efc5438ce909fa140c221844120f60a348128be320de30c466693b88a331f6c92d85188e7f0a54b144527a082201c84e45198fb6149c40585192e5e30845fd878b1762108c60f8ac10d762ec45c690890e7e2bec0ae81132e723aca28cc7db0a4e202c6108bb10dea32d45318cf719b2108c7b18ff71fea051406c84a30a3207ba66cc7db0a4e202c60f8c211762298c67b84230a0a3d8c74c819f112d202e60f8bb118aa0fec560811326423aca293c7db24b6202a292c5270a4a01c2405c7f519662a1c66c93250226147c759470b8e16202a67fc4410bea17dc8c8900499b31f6c92d8cd899ef1efc82a844299b31f6c3df9321196a134439884430fea33a41b78cd899d340242fa8f6c99b3296c2ea8a6c999717d474e81a31df132d62f287da950f5cb47c285f31f0129f653e85d1150d32a63df91008163032c058480b8e2603a464c47db8fb6202c65a8ca91c321fdc6658cd907de17c266cc32b1f82231460d4ca9901632a470c4cb590161f6c65a8cd91996386266ccc09158217341fe928d17d5332e0528f55033132d64058c1e96d32cc41fe8abe90171f6c4968cb50fee202c2f88f5507de066405288c516d132d64968ca98fb61fd46874b6986563d5c2fa8fd48fb72da43ed8b69195232d43fa8cb2996b301449684d90fd21fd461d85971f0a17c42fb819b203e1414754811329e2366c0528e5a99532da465487da996740042fa8f6499531fd42e48c110fd22fe42cb900107f231fe0898b3098af31546048c1f0b9a315a5b4cb6918d730742298c5782262faa5b4c7f518aa37542f88c55183a2fec6048bb11842307c5e68b69166614c419c875d02560aec60c4c55983e2ec41fc8b3294931c2c5244c4b8d8a4392622c6930d321c92275c6e50a3e13ac8dc4bcd96e607ac5d84b6995f62ccc61092a117612d5e5298d1314a92c36bbc8baf16e208cc6084b098166138426d8cee95df2bbc63f85c718952bbe2e285d118ad2b96059845d014a07a2571c42315292b6e097843907492ade4a98aaf90fe5b1a54ad3b71523410c9684a778ff6462a528c5051ce9292638986a6944b03a487c49e79e063c343148eda925b481c66548479dc22c242e48b0c9017303c2e48c368fd33b8c52847db97761e8e2e48bae8ea33ac473881a31e21196635d86588e7f1f744a89041100e1cfc3a88473213a2aba3a8cb57276e2b9239fcab7179919ce25d84b70e451966144880a8c7712ec25b87268c4312cc32c45798166128424a8df88abb1e043b192b907664fca2abcbb703d62de2283c243074913aeab3851087c744c442343e1897e56ea18ed3b7157d0b9653682c388462eea160d12717b90aee3da87892422449a0f0cc5508be32ca0eac45d17890306060868f03c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x276278bc4a72b293c560ec95fc9e2329ac52f859714c5311662295e49e1b142c37285052ace1c92775d0070bf2402266bcbcd18391c26384961486f3335c1bc8eea97931634a034b8b97162f2204ac695040202526cdcd9b21f53c2635f960c9e0f292c53583b314a53ac675881ab034a3c42758cec303423ac2732c6e50d4e13e439247518ea2399473c81a91d8539960cf819d1cc9383670683a89e0b557cb834a4989f22922149cf5906f63d2200fc01f002a007414994149c733ec471c8efc9e0740042f98ffe9e0303041844ef98f3e0eaa247c48f1b250bee17d8d0a9def1e049e387ae939f09844e74ef19d6a5de2775c37d1f513b8e7228b2a9dc31e7c7754edfaed20faa76dc42715e93b4e273950a9d9730ec59e83b316f93b2615a8f2c9afb3c1c6be8e369d7f3afc7e947a58f4a3f147d182e11d211f3e36087ce9d7f3f347488fcb1f4e3c9204ac095049d3ae634a91a2812b025412b4c6d84da31b22b2c58f118e159275bc63323993a8660e8ea116653ad63c0878d16f5338e3cf8ce28597054ca0f42b985720b2c3534e1b9c3630d21adc03506b513be37c851a88d711ac2774eaf9d7e3b0a721d2531c853aae13d82269d4b09cc85045a38bf2168a750c3b316e53a765dc83b316cd39165f083b316d5390e14886cf1c8639143534e99a78609ec3648f3a9d1b083435b82ae8ea706043a94e5d80c2017c1e78dbc8813102472e4e898eda2ada1f1c42107c610fa6b7c7631add3a1eba98c0e858b11c482282c51c9923e635588f88b7b14c42de4e8397be5d2c5f04e738a6214bc5f34e71965a2fcc1d98b6c9cb7396c5794e6b861e2bd2733c3af0752324483f4e5dadae4ffc8704e5b97ca109c5b546dd8bfe1b743454491804e124272ccb3116e20ecc6084b1d8f3a5a9c58e94c09c8f1ae455c4e3f96e22fa41e58c109c7b0c3c57b4e118bfa3842716c64f1c590aee2ff82ba8e6f0a2c2108736860b0a541824e35a5ae022a718cbd307962daa64bc75d0f5504ae3ce812a91171ffc445412ba38e04aa04fd045246e087404f4b8b992e08cc5c54e299d7230ea708c7b906721dbc98b4ae18f024ba2312c3390c49027e368809e91df1b24708417f82fe10ccb0988ef15c1389629d92668ea705fc41c8433234e47243a94e1188e21ddcb064e0dac460eba704c64f10d11d4e26b84d511de00a2212c3390ec61ee421247478e8e1d4a494c77708da116c30f847d0c7e24a2700c63f04124d5a6fdc2972cb937a6a098dd7a2ce306a659d725208632ca266c0cd099937565d88c2108422bea6e2c6930d321c7a6dfd0e112891f3e3b987ce9983330460e4db59b7a3baa6d2c0c92045367e0cf94f09b3b4bfc360914a9b37097c1348fa29afb3c1c0648e829957043c08983c48eab4f9c2e145998eaa16646554cff9aca4e8a612c94b184a443461a4c7584f20e923aacc75192d1d4e3a087550ea635f25a9c26904d63f6a5a8c279044d2d3e67f8ec88b272d3c2cc859316a52d3e5a7859716a136266028bad07f22cba674cce91e2e3da40d58eca859b3524166836b079d3616333866500e128de258924092d725ac51b4d6d80f651c41238028811b0a6404647d38d821f4a6b4c51f0dca53aca1b4d5f896a36b253ec50f2acd202e4058a7c9a77108c5d44d378e3a110a69ac2e90fed0eb600a8019014a0a7c1d64d1581de1c6c6414d138d2a1a6c3914629805618a44eb4cff99fe06840ce8ef699ff3cbc0d28eb48163067c0584cf781922c6658c93ed296527ae1bc89ea99d349f475b4a59949629b41fc8a5492d725ac1fb83fd14b116764a988fb12aa4654327859d0eae5c6266cc64f0b3913963ae95d880131394ad8400380123824401882900064c1a668d419081e323a153c2a71f2a36747de4ccd805e4442665d4030c9a5702314ce290c5238d265ac7490ac932ce2109146992b1b4472290f309e60a4c14790aa97833f3c5e08f5098af1bcc8454bc18be63d4a5b2cb652cad2e360348db4970f06947824b4b849a0e92440c8810be617d47b349ff81564eea154d01d1efe17cc7c142a7854e391c1548f8a854f0a9c1518e3c8c5318a471849ab8dce36ba2aac5990ec21552440d0050bee3da2405c5d30baa29c2182c24906091f6e5c38cd08eb71a5418245198f024e743d642e59696190c5a440a381461d0434787d50a320b943ad87f71bae5ddc62b475b8a32028c3a087530eaa1d343a38d7d016611743028bc508bf305c5f5845f17b1146605187410d1e1f5417287410ea61d543a687471afa1fa2172d7830147028c5c882e5014614643ad94192056570c44086a90d822fec6048c21182e2b045ec8c1b0f161edc29885fd097e1b5c84193e1050e254457d955b02262dcc4ff8b328eb72e44a0c902b2b86220435486c10eb516f636b90590b791d6e5fd8c091762308460b8ac117b2306c25f85fd0512420a28cd25b01460b9428c8b908e1717f43dc83392c6e40ea28cd4192056220434985390b8605740898bb1182e2ccc49e8ac08a23141479583048147028c172875b0a221b341748b8d0d9a1f543a2941902de49249c283f1162e1a6c0ed851f192a2f12288c2e501461d6c5128b8d17820b94051875b171a28940b78cb325da06649918d6d2492105c6c294190f761ed43c587dd12a62354405870b05d21a3434986950a32) (ReplayFast.packedGroup 6 0xdb6001836c8e2b000c38a473780064b0a07dc00301f51c9e001909e8e37000c962470b80064db2383c00313011a9e00187068d3f000c977464b8006192a34ec00320911a5e001909a8d1f000c83a4573800615ca315c0032101182e00186a68c13000c3ac46078d5a4ada302c44b0905175e34a869b0e3d15e657c842716e114ce47a954889e710a49f844f1834e3ba2277d5fd155511e661d8b7d03d62eea22fc7830daa18aa1f1c5ff0c8a18921efd36117690f3671e8abc876f108c5d54391894a13ba1c4cdbd1dc10da636f873686c71b7c1f1435d807635b218dcd690e4d0b9e3b6870a8433018410c422d866e08b20f6c13d03d902561738094860b1c6c71a42d58d8a280a168c749076d0ade376830485070e241b14235828a2a1210cc219217108b6213823483db06940f64203895e1d920f4c4990505078620d879282d7202c2eb410b908e2c2a082c74b1d1d040ea0084f081ff1bac77d40b38ee2080a018c0ff1b6d003e35d8b88800f154c45640038e821a3c34e80b308ba000c0038193030a06443ea912509e627ba003c0030d1e1d0458f8003000e056434f860b0c12003c25b85b5021206140c8802923824e8a007c0312f06003c00380030166117434b868f1dae1c8c626897b038a2a22018c0030d1e1d040818b1f0061040e00180070166117434780ed096e064458a4031af06003c00180b308ba18143058ed7189a044c0c9819128f65ddc5848a3d045a2d345e189f8801f000c0598191001e1384584810b19e9003e059845d0d3a1a3c003800302b20b5c0c884f303265ddc3a087d5022651ecbc1956904f651d45a68a3d17863652003d7830e9a1d1c00180b308ba2a92001c0b308ba1814303860b000e018401f8041147e000cbdb8d67144228a4a24822924a628bc2ea8ae513e9000e00386050c0e27540038a3f007a34c401d8d11034604f401f8d91008215e4007805f00620184059933919e623f4001837306f60f346dc40978a66200a003c0b308ba07a40038ed7096e56d4863807382aa5502003c6050c1601cc31f80970226040c082800718de0b52003c0b30206041466d84e103d201cc04b800729ca159c2a5977d0a024d746b04105820a001cbc18073012e1a3c3a0816b03c20adc3ea416b820a040c0038073012e044c084978303d21a3c3a082b70faa5ddc0cc947b159e2d340b597c1178652845398d0703463492082c103000e01cc04b81132f0618fc15b977728f6041215bc5052ef9040e0f48073012e001ca7285670c161824084802902265e0c2a5863f0d1e1d040cb809b0faa5ddc0828acf0206078630286070baa171c65e8aef1975040e3a0868f0faa02cc9ae8b4d178650ec6e4400780e6025c08981e902aa152c31f80b308ba1a5c302868f03c22c2443983690e4644849b4800728922f6a003cb090166128408185f7063633bc6d98143000d0786305860900e6025c084802902265e0c31f80b30d1e1d040cb809b0faa5ddc0828acf03c2358c6ad84db17862d320f0c7410d1e1f542fb93251b9904163058605045a1d0434787d518d235d465640978c0a181c0f0407383d202cc305860908be152c04b94e5056e359c0818109022600a4039810519e61384049881d11560b447058cdd287615ec6d1857918e211e400642d18166015c09e84611a62112c1ae8df8820b182c30480290d1e1d04a0e8197020a026c6a787d51ba65ddc688819f0bd625aa15bc1e9012e5394085978f0bba386204bc1e908be05542a580b30d3e181434786070c16182415b8d671ac651d4a3784bb2ad236b424e84db1aaa330c12c827b1aa6355c6a880372f06042401480730722336caea82d1001a025c1dd8ad487231a3c3a0819701361f54bb38a3c856f152c059845d0c161824081839128ca37fc26d85f70212044c01483df19e6536c15b43df8d1e1d040cb809b0faa0f7c6e94391820605542a580b30c0a181ca3a946f097655a46d68cc304b209ec0898c4716120e442fb8d8d1b6633bca1d8037028627ca1c8c69f0d1e0b440598605183a27c462d8ad1168a0e441dd820d1cda35ea623d7830d1e1d040cb87d51c3127ce6fa800c88bf07a493c95691ace117c6ff84b71eb5117e05984db0bee1aba1efd77718d10da660e86050c0e316c3218c5c83d302cc22e874d0c0a1a3c30387410e8e0f7c1b4845f03d227cc2e985c5283a449462381970fa9311e3028607197a4c7c577c643196d27ce059845d08be1d343a383df178a27ca22fc6070e9a1d1c30283df03c30da40f085d10b8e117cbc18c790c8631ea0f0c0b30c0a181c62385c508be5e0c0f0445faf062bba1efc3df0e9a1d1c6b38e0517210f7e059845d0c0a181c3348bc50e9a1d1c22f810b07bd07860f0864318a5311e3028607188d319607784b722a10a9e4f682a698930a0498649f38c0a181c62489f293f3331c059845d0c0a181cbca8d751ba63c6463249f38c0a181c64449ef93e627e463b85d513dd35d60598d750c1e374a70cc92d1c3137d60598495093a37d222fd4310e9a1d1c22f42d585aa02cc3028f489c0b17d4702445f8166117476b860508bd04de2c581369aab040c6b180db1aa93d364d7899907f2278a7a4cd511ab6336c6d08d66951b1bcc5464f4780c601742944369983a114c1b44f3b8b56028a795c6c127b127564ea89dd0c86)) (q (ReplayFast.packedGroup 6 0xac0df814b1b324e8c06380df1fa63a446589544930f2c5c6d380f5029604540558986962f044c7e281851e4a03d401e819103263f041f690ef07a631549928bbb192a2c262ea8a8a9417369c07a814b038257f494390910b0a41b44ff8ca28af315e460a492d8aea0db2495c4b91b59244e12981e691bb03440658e4926463a4238ecfd309463c940c88e49129e01dc26f916301251c360ca8fc08d4f253c03b84df266a024a315c18b0c5518be0e68ee68c5739243158fd5028a094c2fa80d103ce21248b6850529de3a42315cfd5028a094c2fa80d103ce212c8b08fd32a8a074474842538336077c12992810a0a3f4c23d83570592487431581ef1c92213c26f88c90a2d18ae12981df03163cc223dc497066314347e64253833611ec7ea862b0ace16142c6858b1f9a094c1988f24874303640658fd30a0a3a42198c0390592369c943818b13fe39244e9802b01a217d42a588dd0661094e23d8fd50c56162c7e68499007216342c2856701ea066c1648da7033e06847488fc52a96094c94389ff0742274c2a585631f9617d401783571025094e7dc82591b3609b472081fb04a60bf41cf8fd70c5e4ff234cc4fd1f9918ae0cd95fc88f7066c07a94a086af03642828fd28593369c0a28143027a3f547dc8ee705734a1c07a95fd072e0e2c4ba85750c11007e27c8da701d2139c258869905720b247c7862b08f6043c27384b108ea009400d847b1f82369c07486992ea255f4a7d8fb906ae06440898f57003e2cca315cda701d2139c2588699154a0a3c1648f8f05721cc4ba882a10c1a47e48348667239a3e8c267885322da18ac88d80dd007a3a44773819103163d5c79280cb296518ae6d380e909ce12c434c805f1b4e0ae47e086c50c56062c08690af125a315234cca0b0d7e5692271d47109f61cc4991446b95d24c2a107c28120e501fe13f827b1f1e0a047dc814302ba032c26c82751f4607e412c807f02120a8400f8ca503ce3924425819710aa083c7e0401f84fe369c03380610bea320c7ea86c5003e157c58484fd051e36fa03fc4d904fe3c940cf80cb00fe39242708fcb0abe3f54684884922da388a03fc27f1b4e019c27180a700fe1a9a198c49903d250144098ee70336159cafe42f5908e1a64203846b27fe48fc87a82f5080e0a44489827701de1c34198446b8cf224ac2354679869e05cc900446b814a101c148932f162e42d487a86d10f8211ac81a92010e3a0d1c68886e30cf111ae052840705224cbc58b90b521ea1f043c9817302ee3444014870d08d519e62038b17014a0a4499790b521ea19e41a78d110e1a48fa688d2d7022924ae1488407014a24ac9974d0d9396270c2e589bc9a1705ec7a24c598fd2316251ac3d31469341e079837d02391e9e0d382df2f790e061c087a70ad932de1388cb69a07046c8ec413981f604e24f8c5370ee627c2487d201121e40d2680cd3511cd33d61fb8b9299e710ec9c44cef8cbe4664a0193568a5f058c2978c868b3b2f54679854b0b3a2e445f0859519ea33bc5ef4cf58d821d8429684e9165633d452d8d01175234ec19c92d10576254c4678bdc9a0326f47f485c517ad33d62e28cf099e716745ea878b0fae2f845e987731a662ae488983f50822102c5958ba90ec62b8c19c8b9314b62bcc679812b17b933ce15d853119e317945eb4cef8fae1bd411887f924362f6a2cecbe117aa1e2c5b589bd0fae07ac5d48fe917ae16745e986af8b8a1aba2cec7d717c207ac5d4840b0ee634cc815941915721aa43608bdb17be3a0c2ce95d316552c76b53804116393376968974312a5332e665940304ee5be266dc42307f22e0c239894112a240e2663c5370c11330e3c092d1197b4bdc8c14cbb8dc2197c95a47838dbe3bda1f1c78307c52d161a28b44996f4ec46a24cad905a2622654c6bb0f9132663c593e10a6244d2644c79d298131ee1068e2c98f308247154c71a23205d4ade914498df0e8475e4c69950241340b54c5d975e0fec55f4c5b8d76391a1d3c745074d314e54483aa97970fe45984b99973232f41e58bca989b02acaf74c4b8d8a18aa623d64b2eda58c41b8471f8cde1c7a5e1cedb16d90b5616a8678971338fc5d74b4584360dc258fc42115f12c562158af292372ea47188be0922b1dc43ce891a85f75bd448a400380060bea585c0031e19007e001801e9493000c524470980061c22584c0031cc92bbe0018e988573000c15c4ae5800636721d6c00307590e8600183a095ab000c69b4a7d800629f2568c0031f41002600180088e7f000c39f44eb800613aa567c00319512a960018c4a93ff000c4ff471d80061c72544c00329d128060018a0085ef000c17b461d80061872542c00327210b2600182c8842b000c10a4a3f80063432043c003010d28f60018df09453000c6f9436180060d82505c00319311b4e00186d2940b000c6814a038006342a2a8c0030aa127e60018d0093eb000cb0942b180060ac24f9c003269d27c60018a04930f000c6784121800604824c0c003141525ee00194d492d7000c82748fd80065d3247ac00324a122b6001959690e7000ca0a4847800642fa405c003234d022600180888f27000c9c74765800659e23acc00320f11cc6001873085ff000c17f474d800656623a3c0032add1d0600189868103000c0404101800604021c3c003070d) (q (ReplayFast.packedGroup 6 0x3b9c0dd8f2501e6071474881c7006a01f40cd8493036e3f540a085691f9a12ac25784a91fa63f5c7e58ae9005e522c41488352b12565408e8fb904ce0dcc7528f8f1cc20c1a0dbc1c7038a05f425b84ad1ed505f601f81c71f8a071474881bb1e4a01f40be8fd50372094431381b7096e12cc25681ce837305f47ea803f0246159c1e98ee703763c9407981c51d22071c01a807d0336009c0fb91c903f63e3c01681b90496578c7e695af00f212dc2598fd31f96572422591e88373071c7e2807d037209520e7cfcd1fa63f2c225876a82fb06ec79283d31dce03cc0e38fc500fa066c0a0817d106e27ac08e8fb906e6093c93791c9037344f490b417d82460f4c77385691f9a06ec79281c5033620ac74884fd26162ba47e94167895e3adc3198490824706ec792819b07a63b9c07981671faa32740918fd3038a3a4441b882b08d5048e0e38fc5038a3a442f5817d007e048a0bec17d036f01f4ad7417d83360f4c77381bb1e4a03cc0b38fd5193a20dc45c84b109563f2c4d08fcc82cf06ec0e38fc5038a3a4403e819b02b2059c0be80ed00e23f1c7d1830105c217ac4c2417d833606ec0e2816700fa05f402095ae82fb07140dd819b19d63afa0b3c4b7096612b475f41239f460c04170898480fb05f40918f2500fa01fe3158f5680fb048c792807d0316392203ec07f00fa3a042bf8ee702fa04fc0b3417d8246261a0b3c07f1d0215fc2b381231e4a066c7ab80d10372073c8c38e90824701f40918f57028601fc0cd8f5709fa14347e98e911caa54dc7bc412382460714748412380fa0f4c773813f0762064472481c71b56369203fc07d036e3c9403f8f5707a63b9c0798123106620fc0b38e49038a071c7488fc500f2065451a8fc082cf01f403f8f57036e3c941e98ee701e6048c41b882b038a3a4406494b282470f4c773819b13d605f203fc3571c92034401581b700fa050c79281671f9a0964035806700c201bc0cd81231d22188c7e985291b3e4c2c99c88291f964d947eb807f1b0a4f02091c3571c9203440db8f2500fa075c773812303b63f121abc1670bca121474883572645121603e8143036e3c947e6819b0196188c7e9801f1f96125424246239ef245bcae4448580fa050c01c8259033633321abc8e71c3106de0e681bb036d06e603e8ee70762066c6d58ec682cf3f340b381b9039a3c920dcc3d31eae01f40a184d904b206e41ab85f5243a3f542bd94bf0a961f846768fca86af0f4c7ab819b289e079c724884f1192070c7e5801f299a3f4a0e1c039005e1254a0241b987a60e847ab41679f9a059c03e84d91dce04fc7ab81b71e4a06e474881db1f8a0d5c09141b99dce032c9958ee704b2159c2b48fd51b1e152c3f0855f1f9506de7ab8ee700fa0ec4035806f033618ac0e881d31d2236ac065953b1d8d059e0b381bb1e49059e0e28e911dce136403e819b01e601e40e38fc513d620cc8b0883f2a8628d43868e4880fb0964035806700de066c7dc907f04f20a040b38f57036e06e403e81c3090a194c7e980d91f1e00b47d18037243a501409e81451dce3f5407a8ceb12ea2e9cb1986230c7232fa242cfd301b20a040dc82791f1e00b4033806f00d641fc7d1803704b24874a02813d028a3b9c7ea80f519d625d47e58ba70c46389a0e1cfb902ce3d5c03e8fd301b20a040db81b904f23e3c016806700de01ac83f8fa3006e09640cd8f41027a05140e1407d9f7209e414081b7003e2e9c7e581b902ce3d5c7eb806700de01ac83f8fa3033601f429484d909fa3f34225922529610c6e0c58f2480fb09e41408fcb03723e3c016806700de01ac83f8fa3006e3f5c12c91b90dca50d403e88dd26463c94748930b1052229440894b1027a05147e681c39dce45047ea401fa8561b9400f41b99fae1294250849b1fa63f2c7e6942b08a20c6a0dbcfb902ce3d5c13c8f8f005a019c037806b20fe3e8c01b82811fae39240db81b903a6076c7928e910386129424d86991fa5070e0688259100645b48ba41b99eae015c09e81451dce3f5464f838f01ea33ac792940728163f2c2b38fcd0ca606e44118484836f059c7ab8e4904f23e3c016806700de01ac83f8fa303f20a0412c819b1f8a06dc74881c303ae3b9a0e1c19b04b2019c037806b20fe0a0413c8f8f1f4607e401681671eae39247e281b71d2203447eb813d03863f5496f88371a0e074479241c3827a3f1472480d105023f5c033806f00d641fc7d1827904b23e3c016803719d63f2c250910f101a20dc42a8d072b263c940c68a1a8373392403b80d1299506de0688fa3006e3f5c03a82e1297620a442f939504720dcc1be86270ca63b9c4c88fd5028a23920b3c06700de01ac83f8fa304f2066c0b381b7030e06e40c48e911c92286c4ae41678326059a0bec1c71f89059e7e08f25141609e47c7802d00ce01bc035907f1f4607e401b82811fae01840cd81911c92352450d8077162e214c99283d102ce2c9c4218449103e05f46a081c31d21214e1a9811325ea2b6442985b72a092c5e7e0921b21de43146d093c494170f4c77380f3130f061479243d3830a3c944c391491d22064c7e08a0b1f8a0f4c51f839d068e3e8c18082e115e128fe07a81c124c1282e0df839b250d261e5058fb91b4e03d40a58987037e3bd49439091032228fc1cf8e491faa3e8c6cd8147006e) (ReplayFast.packedGroup 6 0x167c34082c88663307454384b126e2144418dce1b0021093e2f48773049d0b4e0428a0285932acc59280bf176509565558ce90a0a17cc5a740c18bd21dcc060824f8ff21f32060c5e9056e15dc2d385a905921eec3b985730182104461a83350af60fd42b386cd0d8e1b3c3e58255049e2944534424f8a963474991855f049e395c8de8c5f0bee2c42164c77329ee1fe4a0087cd2af2347215bc5e90709095686e92bf171a36b2129c2370736352a127ca9d149e290c4b18a96849744543b9840b20a61fac3e842378a6e1592115c3e5040a110c269802883db0bcc57241cf98122ec43408c20813b1eec3608872811b027404641c78eee00a42368f08831312fc2de417181f249820b5c61b06ca2b443a68d4c826b03d409a85811259047e39e8cb48207475400840b78bea204a03ac1c712c900762518147101d004605b8011003a3d5c1e980752516037c5cb40b7803a06147ab4075803a3d5c0088151020600747ab818500ea3f5428985f30e3901d600e8f5702b200449d180b7003a3d5c00880751fa600747ab80b7002241b426f801d1eae037c78e40b7803a3d5c5058fb902d605c41e98ee7027e02dc0ac8011032206147248f2500ee06242e381cf0ace047c419916120ce024c7488505129d073e2db85ad0be243bc184822a8313004400e8f57032239240c28f2500ee282c1e98ee7027e056442081690ace210c676881f1f96540c081416b803a3d5c1e98ee7027e02dc25b84b30976282c7e98fcb1fae09b40c881851c923c940b58ba482e300740c98f5682d7171435340b7803a3d5c0ac8011016e040e9d18fd2816f00747ab80b703223f04289801d1eae004472484df14ea1c3c86282d3152629041fe83fb149a295c0c291fe816f144c00e8f570022282c0c481951e4a392435384df0b6e29d431084ed0206157c54040759c920394836401d82d61414748801d1c9201d406880110592094c05b94e7012502de00e8e49016e3f5427081ce82d70044129921d14c5007618d83a102e2152c05b8fd500220b241298da7003a39240dd8ee701e605ac0e7cceb1f9505ae03b94cb09c22064a27883d0b8a05a200ec1710a9602dc7ea816b11ce4ebc0e79627003a497405341cf832e43120b5c1cf1d220e840b8854b02ba02dc7ea801104a62a040b58c690b6e4a142a3961f16323b9a0e7c1710a9600441648253039e13642828fd3243a11ec42841cfa646239c0b54171874202dc7ea80110592094c0aa81711d2201e40e7855f1f9608dc0f681e7032e212c77f8e4883db02dc7ea921d03da539211bc0b71faa05540e7801104a643bc53180b71faa05740aa81cf02e23a44129801103da57f47b88ee706122c64115c5b70b9229cc8dc8aa083db02dc7ea8155039e157c7e581711d2201e400882c904a6159c2bd85771dce3f34079811f1082112c24a88330b8e47b20e7c0b71faa2fac5ae921c83770554afe928701ea274c848857513fd05c62828fd3016e3f5400882c904a648745f5855f29ba3f2a05bc253002201fe2fa8a6280fb03d4aa5401fa71a4c2a008c0b71eae01f4008862b1e4900460088e9100fe3f4c05b8f57003e3924068807d1faa05c4773813d033603cc2808fcd28664d2a03fc07d1faa05c477380111d2202dc7ab819b00fe3c940dd85a2803f073c0f6883b11c201f47ea80b71eae05c4773813d033601fc79285a31fa6007c7e5849f0bea5fc203fc07d00fd07b60b88ee7016e3d5c15a831a839f05c4773807d1faa004474881bb8ad20cc203ec1bb016e3d5c90e80111d2201f40e741bb80223a4403e81bb1fa6073e0aa900c837702dc7ab80d902e23b9c09e80111d2207440ed8f251f8a03cc0f68fb919d6244ca4b884b06fa45847d1853d0506065c1f697f91f8106e69ba82b482e300440eb8e908023004479281d300223c9431780b71eae066c09e80cb03ca212c8b081b900223c940b88567031633b47248fcb00ea532a0b8c0b71eae066c065811700223c940b8807d1d8e0dcc6d5922119564ebc62c41b980223c9403fc0b700fd05f62ac8608802302dc7ab80111dce04f405840a9827a032c1b99022802307640cd80b71eae032c03c815d015207740088fc505c23e8c41280b702fa3d5a008c19b016e3d5c4c580111dce04f48b6884901960792008c011016e3d5c4c5916d1092032c0bec19b02fa03d405b8f57033646142bd8d091fa900460548011060210e403e81b928d63ee20dcc0b71eae262c8b68849272506de1bd8122802302dc7ab898b22da21240dc80b71eae032c4c580111f4606dc414837322da212442b819b0376073c1a980ab02261c0c3e88d09161e3f542f08ceb2a222e9a0e7c15300fa0f120ddc07d2f5906de05b8f57131645b442480cb036e0dac0dcd3931f7106de1b981b71dce0dec7dc8153168106de1b980b71eae066c0a48b4102fb3ee40a181e480233e8c05b8f57131645b442480cb033607940cd80b71eae262c414883502463b9c42f898d1f1e22ac03e805500ae05140a182371faa3ee40fb801119d60dac4e9822b1f96152c3068464824704f498840b787a63b9c0dd81c5038e3c947488fc500f202dc413883f146a064c7e040b7833607140dd8f25038e3f140918fa31d220b8403c80b68247071c0e2807d02fa048c15b82471bc5048e01f807d2b5e05f416c812307a6)))) (q (q (ReplayFast.packedGroup 6 0x1ef4053805d00c2018c15486ef0bd2178c1a885290bde00fc5138a2f1466284418489fb07a60f84516403fae16017c02e803f007600f40308063275e486cb6f9401238a07d470b85b5079e1cf43a28e75075629fc783846c86a3178c053805f002e147c1a889ee855317a41548a092e1628843e187bd00c2018c37785e3142631dc4fe911f14460f4c1848a1f07c319b432083e0855317a415485e30b92281a154c567014e017ca6b80a700be00f41548f0b0bea11d476742a98b921f0c154853d0ad25c2c3de8041007e018403186ef0bc627bc50b911f1f660f4c336453d814e017c020803d203217d490a84758bde4e8a154c5e313f5029e05382a908ea276a285c113133111d64e8850b13c611d42e489cb24b217544de450b93a211d42098d33218a270c2e889bc88eb0174020803f007601841998011151a473a1f0c041007e00f480d8fb30ad2279a1a8d0510d825d0408a42a9814e00ec020911f2bca13444f7803b00825794268911f20a234320f1d4932686263208fc9d10b9217542e989cb137a52dc4e140a7814e047c3e187f4823f178c05387c30ff6447c059cc771395029e4ee89e3014e1b0427480b281f702ac1c38d2e8167029cb9d911f0fe6078c1c2840b07ea018408980191a66089c36087bb007600f408f80b327a2398c31f8705191a018402f83cf082e33ac15485670bc203ec4d189a71336264c4b483e1133d03ee07d892f205a4b444f442a9882e005c00c84750e9a0cd41a88439055214f223ac417002a00643d08439053e182c25e8565055327a44d78a9512d9047e1c2840b07ea078c3b981130f76017c020803f003600ec01e806308ea064c64682a90dc218f450c85b3023d0aa60f1850b055115964d189a71336264cadd89688553018c030866f13a22754154450b80be005c00c80630b6615cc4d7833506a210e44f4836312fd029e02e803f002a006c01d806100c6276c2b287f92e161fac2c78d330a160ccc05384750602473c51589bc8b1f178c6864581ae961e0465e45658ff21b343dd805d007e005400c803b00c25c2c3f587e70aca160469995c30666092c180829f098e182a2c0c01b00c611dc88e40fb808200fc00a801b007a5a0c4e289a91a363be43ab80fa8acb13a400c80610ee25714b0d453d934e264c1b189788a23102c4d7450b8d8e1dc400c80611a66044cb0d44d386565dfc00844918cbe5982247c7f320a112165b585d116d911ee0b7924888db19a46128ff087a7131c089824f07a511ae3b1875f02262d7a1f2c0a51c990f4e8f08aef20890e865978b6f0766300a1bec76f2d490cc658d8952850b0cc41be93250f7e0e8461b8b3d13c60a142ee87930bca00246c48b0314b22fd420f86d90ede14b42f18a59253e1fdc221878b1bce484a142c5dd06620e842f182851aca278c1fa85e529ae33fc2ee80a287430cc41be93250f7e2cf419c85e514b20e840ae84d10e622c0c20f9147226225641be841f0bc6177494f8d89078b1b7c85d43a1a64a1b1437283c4850b178c992833106fa49643df929f09a20e843248285186d0f1619889e309a242bc99243a186624a7c1be93250f7e13441d082858d8a0a14372873106722c0c4f185dd1b121e2c659815d215d0e86198929f0bca296416184d1264a1efc3fb900708860a343b286a9186e1fdc94f932514b20b0c8038b650882110c31f8c5726c219421becbbb06630a141fc8f4d264a0cc4545800918aa0d5e2e98baa8663175462a42f98d8a0c848ee81fb059d0ade33e8608850b0a145968b3d0ba63152142cb3d04a62cc44cc932518aa2c24004c4d10f7e57cc92c8c710011094e62a85c91679093e05284711c99092e20587fa8457050c06b8d7e840b0fd41c241c784d209b437e40fb8f3e256c4b540c19dd63db2039c24b0ee61eec2f482b707ea030407d85730aee104403981c68103020426941c7866a1dcc36085370f762d5c4af8a6b149629bc52a8d33134a0d2c3c08763172628ec4398a47053240940e38a6714ca2adc893407381820adc3dd877301f615cc20885a90b4e15dc2bd85dd07ea17a412585370456093c0c984110d821eec5558a030a1629f416982051a2653640398d33053d01ce1028aab05f20e940398350849f4e94760422b8d821f3437287bb0882110c00189a50696409411584f90a3e2924b6b8285049d08ae0f18db081f71dcc06086c1056e0fd42ee85e9049614dc3dd822b007a163494380fb02521c9c69984e9032e269486e96d5013a0a14129824f839e093c60a82c98b8e2f92127c2c90d02093c5d442c99662304412acbaf15c62afa127c7b50d0212fc5da8ab30bfe1b6c127912684a729bc5338a5b147629843da85ff0db6449c25f824f8d7a0f22115c24f056e03042f4824b16ae1dcc0cb96d502121b042748d330a6e123c91487bb0f3e2694304895b046e02740e3846d09a608ac86a83a529224c32127c2b70ee603040c992290bd2092c29b87bb032e0424b6a824f0f3e2694304895b046e163c04e846d0a1a08ac555424f8882095466b40c1856e093c3e586cf0d8e1b3434a868d0ee603042f4824b0bba1eec208819307ea043c08482530f3e16342208ddd16ad094e91485370c1208dc19a8253140a1c9c86e8669066247cc164912b150e298c660900b03423cfa164c66923ae0c0cbbf8e87184a) (ReplayFast.packedGroup 6 0x2840368d330f76161410ac70d13a504561b7918914dd01b6050806d0d3619ec36781150e4608540a59136842b351c69984130b790456050869b0cf634cc2098521022a56cc2de4115aa42456a050c67b08261f4c03680030d3619ec20986cf0f761fcc0508325270e045432f82430886085472142438486477210ac3250cf20854af0411588260f0c0358067022a49520adc26f18e9045639e87451ccd028633d869b000601b4050815b24aa1cf43a282cf022a523c1d442cf8fe634cc20996c9121e312c0c385bd0a12346a08ac1150fe6104c36787bb08860a3419082cf270e138c17c871e85af13dc305415b8cf61a6c00187f308262f4420986cf081e5b4cae2873d0e8a523c1d483ab088642648d841158fe6104cb3980a52b365b4417a873d0e8a110c1d48d49291d028669980a1081e4812050c6cf1a6605542da8673064249e42d584870f3e1fcc2098ce3088619e41a383ab124e07ec697811480db000c34d867b1a66104c36786a70fe61c6403685ab24f20b5c0a7879f02b60e240508cd087130a3c1a49691059d028604d80a51a6616ac3cf9279023e02841c4874524a90e2669984130d9e1eec30483ab0ee225dc883970d26be116a050c11f0f3e1eec23684eb071200a41d587710cf2441ca229025088501b6207867b0d4e1c643f980030d3610243aa806d0eae34cc20995c50b7a54840c38c8e80db34cc20987270eae16f4a908cd12a42104c05081f52b8a5b4c036873d0e8a2f1c33747578f3e104cb6995c50e8a1de468d47559922328c01f4727ad92243a38ecca30e1f0a0464244099a66274a001c70f0fae1a6c33d84130d9e1eec38e86e7051a24ec39386790812018c00182f88e4f104c19086e712764d7c14686cf088243fc84281fb0e3f522492a471d8cf64c8434d870f0fae1114ab0870f0fae34cc48d85d10d511a9e353867a8e1f19ecad9977887870f0c1108d2e8e1b1e7c4ff469b8cf61a6c69985e526421c0e5cf8bd68d3719ec2e2869a8d6b1b7c2108d3d17711a6e35a96f72b6634cc5d58bf70e062bd4386869b26422f4a386cd3328361c162e38bd28e070a3419084390186453a34dc2d908421a6a35ad6ab2b661ad42f28b0c8d6b34ccad986a90b964c8448d46a996da2eac0f58bf28d4f104c3e9469b897e172c5f68bab15ea2fcc35a895525a11a662ce8be48cf71a3c2f1867b181d1a3e20986cf1a01122e245829a8cf717146998bf08cdb052c9d1465f81c62802329c7f31265194609796848c971b9c3628c4b0642490c03146498a420102320cc4325ee449a31cc32b002118be34d869501c61a7200ac14f0a79002600a8008813f005404f42f5802a0bd204ec015013918ae00a8d0a85ab005416a4623802a31920abc01502ad178600a8db08b7b005479d4409802a1022182c015060916ce00a8d848b5300543aa45a3802a28922cfc0151355163e00a971a814700540514565802a251210ac0150429150e00a8cc48a7b00544fb4525802a1f12288c01519c1142e00a94fa8a07005475344eb802a25aa264c0151fd1124600a887288eb005433d446d802a59ea22bc0152199106600a8dae87d3005478943e1802a5a4a1e7c0152d1d0eb600a904686a300549fc4329802a454214fc01524b50a6e00a9416811700540454293802a4f7a0c1c0152235047e00a85428167005432540a7802a457a04ac015124101d600a902680e3005488b4063802a4382030c0152195017e00a90e880bb00548464029802a00a2020c01500e1006e00a86c30f7a02ac00d87eb0fc61d049f38041252e4a6408092450a3e152422a911c808300542018ade807700ec791829280773abc762401b880600541a191f72372006c8cd86e30f2e02ac94887bd1882592c34792c9007658c431e8deb0d0d00fe00a8d26807700543de86e30d860fa430584c901120d0c8fb92c918820054361964b2c620dc407b827700520ca4292821f00d21c7a00dc6e325925aec36187bd098e13ac4fa84030f7a1d1c14d80950caa12bc371884723721b0c00d87951299006e1a180ab0f7a115c2488c46802f131c37787bd23c24114162841915dd005600a803b007e005c36085112055005e01d803f014e017403185290a22570a00ac0150166006a00ac03b0082006c3eb805f002e005400c8061022900660398f70802b00ec030803b2dee010403a97010872047c01d96f700825c0421c803b0d821eec053805f002e005400c84f90a06182c14f8d330229047e3dd80a700ba005400c80630a521b3426385030c160eb414f8413033101d603a8e5c807700ec4f1403d8f022dfa01dc0a70082006c3eb87f5023e017c01d803d03364e8c73a40a981523c2a08fc11f12bd02ce4d4823313b9018605393af2ce613a43898f468083006c4e8803f0082278c2e4811f1396257c0bd89af19b6142a020c03f003605743eb81131a6626644b68041222a26ba020c04106720fdc144905707b625fc8988959224e44ec4ec9025135100fe4e8805f002e270c2e985d113c626f4b398114803727a400d803f00be017400b8015007600f42f187eb0bde060c0fa8060803700fc05980170036178c3f185e90e82044c2a440b386a21fcc4f183cf0bc602ca1e7d11f06a3017405380630a52017c00b824b0ff6570c08a42a99f5a0dec7ee40619556257a01fc9e92e16)) (q (ReplayFast.packedGroup 6 0xe4c6d480451b9e0dcc00986010bfe159c2c38dc70932120c45d889100aa41f207ec0fd025a04bc094808b1b96080c2c385411b8e06d406780d51a0a0d74672420381fa334c10a40fd8746334c07e812793fe274a07ec3a3073a334c3a180fd024e06d40ddcdc7095e1caa093c3a319a6049c6e580d9019e356468281bd1479049e06382750972456c4958d59024e03440658ce51a0a0bbca3841b580a20e4c6d48cd3026a370c51481719a5e274a09ac0451b9e126401c8373002618042ff85fd005e523402d888f117a228c24184650b2a0efc02ac35313a5014613a83931b520e8c1ce80451b9e334c028805504ca09a407e8d731b2e07ec51482f11b8606d410181710452052404581350cca0cb42f041b5808a373c00986010ace04a4045956d1b9505c6158845708b104d630085fd011601046e580eb01ce356467285f909ba37da092c271014d04862bf8dc70072004c024849b2a5902460cd81a1259a350a02bc0d901ae372c6cb82710a790156669825f04da09946c38dd11ae60e741d182b6809318042ff85670afe371c24d8482808b01140248d291ab101160228da9029e334c12c825f04da09946c38dd11ae60e8c02a84bb15a201042ac857520bd012607a83730026334c30186010bfe17f402489d30a96157c6e180551b0e08ec42e885b115221242328cfd00a6371c0f2819b09e901561ce83a3024101260228da9029e0dcc0098cd30c0617fc1a9804910b608ec6c383a313fe044c2ba83bd037622340cd884d03ca036428485ac809301141a98da906e6004c444404599a60ae41c58397025e048408985aa8027334c30185ff00aa004c6ac8145028604f46e78da91a4601141b9838b07260e5c0908d87268a0492022c0131ab204f469180f5028636a40a28dcf00ae04ec66986010bfe17f4a0381352816159c2a5855f1b8e31846e14013830a004a00fc1b502e1004e009804f00ae18046a180451b52051c09f8dcf1a464a1ca03819b037a159c2bf8d05003e371a022cd430026013c02480450276180c300819119ca01dc04884f71a4605040798dcf0ffa2064a658ceb1b8513de0c88ce5250e03d4657819b037a370468291fd1682365c6b982a522d502460c88ce500ee004c027805502760dac0928d7310ae207404882a52c62365a092c6030bfa13da009c04f00aa180c2ff83730026373c0a081471a4636a40c280f507160e4c1cb8d431b0e08ec42e9161024913de1a9836b0a310496669819119ca01dc04994cb09b2137c6e18dcb0e9a28dc1b6401386e6012402280550c0618042ff84f71a46004c6c3823b10ba06142d7401389ee348c09f8da906e6013c02480450c0618041c68dc1030a06446a18ce5035603cc03b87fd0026206441b94cb024a370c2b38cec8b5f350c07987ff0aa301dc2a1c19119c9148603c851d830a350a28cc2131ae513de1b9804f00aa180c2ff84f7033606d40df81bd1a86370468280790a32361c11d882d2975146627b81bd1a0a04bc0cd8cd3073a0e8c0908191022633946f796ef0a1312dc6e544f781ea0dcc02b80550276334c30186010bfe4fa427a90910ace15d46e389ff090622ec430823b1b0e0e7409044e394c629842e48a6c89873084215842308522bec5d892d516e513068fb86c30a8512360898bd2890f1d044ff844088f71bb412690250ca20c2c24680bd08d9110e40d8f7888271b24204440f9c4238540d18e3687931b6c1e49126880b0294b9e909906420a34b9943c39c1222c448c8b9a87574d843ce9605169643c4095966d2c421a5c099437fa07a2fda171c7f709a50ab626084c30ff9090e22e82ac845b08b420585af08f610dcbbc422d8816010c3eb8384808708b402180ab080a1b043ea404380862fc2116c04317e208b414b8be90f761d1c1218bd2845b2bd41d58bf7045a5bdc20580030d822fa436f8b2d17e62aec52e8d3d050e10ac3ea89550e7a1dc48ca886f17da17f435b920d10d21a2c5f7863f17a6147c171422d875639c45f58bf7165a2fcc7788af516da2f0c3b186df25d20cdc77b851912a627b431f8887045a0dfcb2c8bee8757010c5f4840b17d62fc43f990c50e09010e0018043142a2fb2021c04317d5067e37a832b002239ac55d4043833e183437a8abb17ee0eac8ca890b17e657d41e18b9b2d7a010a1d5c9370c1a1bd45f995f50ebe310c627419f8756067a204c4c70aa10f0e55d886916590eae36b87d70dea2fcc3fc8d3d0c9e255448593b92dbe2f4a0cfc6ab17e61e043af864f033e2d8c48c88b10c260eac596820d15750eae20283431ae1067e5f987810d5626fc4e08abb06260c3c18a8043033e2cb420283432bfe3364b9b419f8c9e1d7c3c086d7041a21a43f28e2d11f223dc0a384a3205a5cfc409403180e600c44f840c1833605740ef819f1d76068474f92710a0a03021c4c0ab28b10c9629882ba84831774603421d843a35744758241206d0be6535842317710b3e375931c80430e3469740038006008447387eb2ac101b6b2d819880430084001c06d0005008669982cf20c60be42f1802117ad0be669985d117210b3e1678d330b8a2e42167c5b71a660b3c0108bd2859f34cc121c5c7172102862e28704804334cc20986cf014a506c2f7935b07ca147423b8021177e0662036c6f50d1d000e0018d331721000e33d86e50006) (q (ReplayFast.packedGroup 6 0x9a41318da91ae60dac85440458002348c01a8013114600bc02d82590092373c0aa88a7116618042ff853d1b96011468280e12a6a0142022c0491b9e0554455881d114e22cc01780eb1b8e01140738ad719c903ae30085ff0901036e0008d23006a004c0ce81a3034a350c6828dc110f2365c06b805b04d2097413582631b52361c6e88d7303f60e3417e9222816b15a435040af81a201ee0c58ce4809300bc453801d1ab201246a1801d1ab222ac47688a911b6004c34286770e6a154c0c58ce50bea13842ed85d922f6429c62840499062000469180350c06180415a80f30ad21ff46e380790a1a3412022c8a3115e00046918035002617fc2fe84ad2a6a096402d80cf01b634146cb8a7b25360ca413b8dd11b0e36a442c8d72803f000469185ff093e127425084951b9e372c6e88dc702b203b4495815729be361c6d48e771ae50076453802f002b000469180350c0618040c8818519ca350c03b80f30ff90006000801d147d0006024819b1ab200046e1801d19a618042ff85fd01ea501c2b3857b03ae07640e68bc90b0a162c6e78d051b82350c6e3849f019601e430288b5114a22a44148465291628c4a5d854b05b2365c6c389d306da32da000c01d250e073400f8dcf033600546cb80011b96036c0098d430382075c0ec8d591a0a37042fc968d1461007e022801f1a8501160cd80011b9600546cb801d0c0203e484b8ead0392502c6e085671a0a371c16f94ff105e02d200fc01f00f201ea00fc01f1ab201ec00a8d9700261e9c0ec8dc0803f00046e5801d0c0217fc00f81bf037a350c6e08d050ed6371c07a940a800300046e784b1226600042bd8dce800312c400e80af008a000494340978c0217fc24c8096808b00ac672814901d20102000c0011ba2129c00a8d9704d601146ac812f019900060228d59002a365c00e8cd301d600046c381211b8e04b4097826904c636a46b9814d03f625dc6168361150904b666985ff005a275c0968d730c62009c0b5958a825f00e406b801d002618042ff88031166120c2b39406825b00b40158d7323423392090c45109fe185c090400184ba0002090d51d04020b5a057c0151b2e01146ac806700d6096402480af1ba224ac6c3800101d71264066c4fd1b8d02be0cd825901ae004c25380011b0e09cc6d48055116e52e2000c19b01ae004c000807b83ae3412000c0370c0617fc16e823910b6217c4018829000202ba024c01d250d0116258801d22b603b4943801d003e350c12c814b002a365c30185ff037e06f46e08d05019a0b7c23f882910be22dc11c8d8704e6357c6d480551ba1005600e86030bfe01ec25880ef008a36a40248d590296456c045929b04b237446c380151b9e0154481885b04760ddc6e081bf250d005600a95c6809300740249406818b1404682404980f601146d484b1002a373c2fa80c4802b03bc0a7801501164a6c12c82771ba2361c0248d72808b09f402240c580f612c42b380ef002605242c7808b00824a6c6d48dd104b209dc6c38d730092373c053c7a9094e14cc02a407b80f6029c06285671ab2372c6e785f90946036400e9287033608d2062c01d280d029e00e857b280d01ee0968da9003a01ec6e784b30a4a029c0928dd118da09dc6c38d73280e012601685ff0bfa01240908859117501ee075814b025a36a46e580130c0617fc251812f253601046c3825904fe09dc01b8dd11ae601540168903121223c402d885b19f6033c11c8ce51a0a0b6403d81bd018904be251814b003a18042ff84b5095237446e38055120622cc24185672fb104b600e97e281fb066c4e9854b1bf901462408dc6808b12c40778c84801721548b085fd1da6542c67284d9001500760228dc3003a0e5c1c580511b0e0dcc66986030bfe17f407a874d13a64de41a98d7304b64d1a022c01d071e37040a680511b0e01146e783730c0618042ff85fd093e03d407e825b04c209746b98dd11b2e4de42a58465115e229c43088b3047e0b846828a7b095e371c241856703ae04ca00ec0451b9e36a41b986030bfe01446c3825f0476218c48480551ba2216c424885d22c2052407e8dc3096a04b46ac81850322350c672802b003a09fc13d8d972fda35ca00ec3730c0617fc0288d8704be08ec4308037008a373c020915b018e00746e5412d802617d456981ef1b2e031c094c27f0305049e25a8d2f02d609ec30d952281fb0dcc30185ff00a2361c11d885d115201146e786010bfa024624f855308c901460228dcf19a618042fe8393073a0e8c6d480510a9605243a68dc3093e119445788a911e2212c02a8dd1012219f430485371512066c69081d71ab234140658d08812301146e783931b5201442a585fd0c020e741d18cd30e9a370c24f8465115e23c402a8dd11152212c451802f02920e7c6e080131ae6099407e8d59024e031c02d81e5007202442c58dc6824f09d4839892b1b8e372c01c8cf881fb004c0c88ce508ce2e94063892b1b9501562ff85fd0f5209b4253865c80a30e4c6d480451b9e0dcc00985ff0bfa01446e887a904da129c32e890911260f02028c3a319a6049c1d1839d19a61d0c02a81bb01fa365c0288275072636a40948dcb01b604d46e1845526b205c2094c0451b9e126401c80130972456c6ac80d7026a370cb2a845526b213642738d732f66339202ac0fd1b2e) (ReplayFast.packedGroup 6 0x15ec800858b1ffa126401c8f65028a159c0cd82351e6e47447e0808b222209b4801401f9bb2007a012c13b027e01047ee8279004901162828ffe806f03540648036807f036406580379ffe141474d40259f2e09cc7d681f9006e0a04801806f012a0044016825900d606140c88f2d1ca6286c03b80d32fd6207440c8857123a564c26783531ff618344c180251de603cc3fe844908ee157c78b9000804b376407a89d3195e156c7fc89f305b604c448881bd1d35007e18285110f26345200ec39518590056225849508c1004e364877708e24fec8f08925223a12e4338400b896e37ba000c01d1b8600042af815516ba0122000cdcf0002002c6724001809a012c024801d1b8600046918ed30322062c6e38d591a8612640dc801e80170134024801d1b86023c0058d73002609e401f4013809a023c0058d73008a00746e180011a46334c30185ff1b5200940098dd126b2186c013845508a23d0cba789771b8e18240938499003e30b445d8d8710c25ba2009c04b008e004c05380550bea240c00a8d58804b0134023801d1b86000469180350c06180401280f101ee4d646a18dd100ee201402a4045809200746e18cd304b200fc6d4826d04d2097c6e88d971b0e4d640128a28807f054c9bc80f72a1a0662005c01d1b860124258800b04c609946cb8da901de163a005c00b0bea01446ac400b8096004c0058dd1094e029c6d4803f11be5fc201fc047003a370c02484b10002348c01a8013221e34fc063858f1b2d002e0238049003a370c0008d23006a180c30085ff001636a401f8d5901da05440c28d5f1a86361c07980772d1239da01fc04b008e012400e8dc30002348c01a801319a6011406880970c6e371c1b9837b0242361a005c04d0096011c00e8dc3009212c40008d23006a004c0a98157007e022c6ac80c71b2e011404b81e71b8e002c425404d8096012400e8dc30002348c0098cd30c0617fc2fe854b00a6339402d8d59008a17d4068804d1bfa18dc0f38dc700b2129c1b988491096111c2288dd10242216c42a84d9297a361c6b98e77042636a41a982ca80b7014c67280518a3a012c02380490002348c01a86030c0203cc03b87ff106632740d4805080a7152c02580011a46062c6a1805303223562029c5f529fa014c5b0404d8932504400f404b809200040578d22808f012400e8dc30002348c016802b009601340238d7319ca06446ac804500b6373c03d854b0bea0d6c057c569019901ee00e8dc3009200b46b9802b19ca016c6e780e909ce17fc4eb84b10002348c76989bb146e4ca46e3805d1b2637442b48da90f52283a02dc0e9096205542af89bb0081012600e8dc30002348c6e5805b1b9e12cc0248d5901b201ec0158ce502aa157c0c58d430bee4d44a7e40918f3616c203dc07b015e33946e580491ab2036400e8dc300b6373c25980011a46004c26f8f79088e159c0aa855f0b6101ee048807b009235640008d23034a370443c8d9700b6373c00e8dc3015e33946e580130bee137c2af80f72c4e2b4c055805b1b9e00746e1855f02aa372c0248d5901b2334c425884f22c2232473f83911ae637441b285732a1d02be0c5807a812301ec68280491ab2000469181a31b96004c0c58ce50886551203dc0491ab2372c0008d231a8603cc0ce80911a0a01e403d4091809235640008d231a8606740488dcb009235640098f79109222cc30085ff092e1202024c01d1b86016c6e784b31b9605640c28d43032233940158077015e341406f8049008102be0008d2301e606a403d40498c02180c0008d23030a350c079819119ca00ac01a80770ffe21746e580d5003a370c02d8dcf0966004c0338259101a01242528dd080b7372c02d8d59015e02d425180130be6005446c97f0815f031402d8d590002348c0578d0503521472062c05b1ab2000469180c501e61472062c05b1ab2031468280af019e06142a88d42819f000469180350c06180464e8833016a1ffa062cdcb00b63564290807b016b00ac2a1407b819e000469180350c061804b82405b9b960004691805b033a350c0c5807b19c902be0008d230ad202462868dc680f717e406c84a30056137c46580da80b7372c2fc80d909460004691807b0a9637f42b48dc70a1a341402d916d1092342202dc0011a4652cca77805a80f717e406c84a3003a370c0008d230026079c42488b3003e371ca8584d910a1016e03d8d42803f18042ff85690905007600f8dcf0bfa180400e809080af4d2c9ba80b4808b000402b8d22803f007430085fd02aa007c6e884a108c611942a58b5d0089007e0aa801d0c0217f425d801f2a521192022c4db1b95007e0aa86030bfa016424e84951b96371c0458d97008a356400f80ed10ba537c42a8d7304220a942a140458002348c0228057834601462828d04808b03140aa808b1b2e12ec0008d23008a00fc6d68da9099a361a022c6030bfe03a467280451b0e0b746568238808b18cc2918ce6803b000469188af114e21848b6801d1ab201142498059093e12742508dcf1b96374402480e301d234149268ce48093000469186030bfe055401f8dad1b525ba46c34045803a35644538831114600bc0008d230092373c06d8155008a035c06c8057015e365c6e58d871a86188c0db8da8808b00bc45180491b9e000469180350026016c12c80451b2e))))) (q (q (q (ReplayFast.packedGroup 6 0x132006c00d000e3bcc0288f2d01e6144c00a801d038a06446768e531ff613b472b807701aa1274a818bd51032458441e803914c605a42db85c514e643bc5384039803a0644729802b02a2001c7798035023206ac4068ff904b2347c4d88041002212ec5a9400d807240042518e5301aa137c2898f0300a200347964015803a06140038ef31e5a03cc00a80471ff6159c00e81510322394c03b8055033600fa02ad001000e3bcc64e883322c2014e01b94ca802b011c7fd801d00a6152c2bb8ffd030a06447968e5300ee138401b80152995014e0238053096e01a400e81851e5a05440038ef303222e4472986211cae2f4c2e28cf72a123a6a029d0650039011e67580391ca640042b3801d008e5d1c781804b000e3bcc0a080f3193a20cc8b085051d36419c9584051830a0072023c01d008e012e0c28f2c808f066c00e8151000e3bcc01fc1a929ea3a6a01cc191003b3d94023854b007e00e4029856700a23ffc00e8ffb0abe40048e884a31bf900760288fff00a600e47b2803f008e152c0038ef3027a007480085771ffa17dc26d844b0095014602985671eca00fc0288047000e3bcc09e803501d201647fd802f003a015480081550b4e010412c88031062062c764405980a600e40238f650abe40042f5807e80ab127c24a90010aee3ff2029c0471eca014c800855f1ff601542fb8fff00b21254024405980a640040aa80511eca011c02a85f71ffe03a425b804104b2157c7fd802f007e001c779813d006a20444148f6500aa17dc7ff803f00a2001c779850503163a6ca598f2c80ab011c02990010abe3fec0aa80391eca00fc028854b000e3bcc09e81e70316212c4278f2d1152232402a825900b2016c7fe8e511ffe03a425b804080b7016412c80071de604f4256953501ba039c0748e9b00223ffc55684db0622146a02acf650072001c779813d007e079c424883100a2062c7968123008e014c800855f1ff600bc01a81c3280a008e0118ffc80a700e47b28591014617d4b8b403980a23d940038ef3033a00e200ecf65007e014402380071de604f422e801d1f82039c02980551fba054c02d820f0a163ff47ff8569089655b202dd00304ce09847cb8fad06d614d202ac051008e099412f8f971f5a0af40899402803b3d9406b805304d200747ee4053808e152c7b285f5000e3bcc7b2813d006a5234427802f03d2079c7fe850d1e95007602880471bb209ac131825d20063e5c7d6867d06d600740fd82832806182404d805e80a33d9472980d100a640042fa819900aa298c0e8805080ab011c7b285f5021e044c068802b0a96001c779813d006a37640d28f4b1ff2141443c8fff0022137c251822b1fba01547fd85630ab60e1ca0f900304d6455c1c8405581a2538a029c0471eca001c2af8ffb00a617dc7ff80550a0a3d2a02acf650bee3ffc72984e11eca03440038ef3027a141474d94e72a85014e72980470abe3fec27085590ac23d94068854b000e3bcc09e81130332014c0f38a63109607448b095431d35014e01580071de63d9409e80351bb206947a58ff90a0a21e47ff8011093a2e94115826b1fba400c1c391be80a3001c7798f65027a3a6c7a595708097127423088a92ae9012627e8ffc808f011c8008f650bea2e42023cb9102aa3d942fb8b5d1ffd00e60c58f2c805b12b404895e280470dcc0aa80071de6008c2af81131ff612848019077237e0aa2011c02320061294ae58ffe80470dcc0038ef32a2241dc154401f8a023ff2006d1632a01001e0038d29000e0704006801f1ca603543368ffe803f0644003400d800e0134003800d1ffa162c690400d800e052c0e094951bb200342a595fd042a4a1a006c023003e011c796800702960704afe85670019007e0118fdd000e0704024400da002126401c808f00563f740a3823d102600342d0881d1e063fecb87946d01da007c0c1827b1435008e003814b038237640118fad009600b47fc404b8382548497e4023940a02ac39e839304e616fc09b941f0046547a016c007038200b41b99286805b00b474d80471e5a001c0e08dd9140a012c026c1911ca5012e17081ad015624444c482a11052217c4c68f9727de2d4430c81f7200609849ca4047830a001a016d149000f3d9401680070bea4002016c02d000f52ac79680071bb203d478a94072f223fe41b98e9b008e46144bd8ced1f5a0d4c089836b1ff60b84a888f972006183c0f140479eca3f740a180b0805b001c7b2803f200205140a495fd1e2a501ca53819b03ae3fe41b98f2d03ce3a6c424884d155a45b444682df05c202e47e08fad1ffe0e4c0458fdd1c9e400a00ac81d11560052003c57b2002162c7fe84990b1a16142b38f65007e376407a802d008e0db40268e53009628142b18ffb08961384003404b81ea16142c68dd91eca00fc2b3857b2002162c7fe8499005a011c1b6854b0095013607a85850b1a37647b2803f0ace15ec800858b1ffa1264016804706da152c026804b8336012a026c07d03163fe479681a1009717d46fe402d829203d46ec802f005a00ac7fd8f971ca62b444e9854b0e9a062c79685f51bfa03f40d0813107363fe2023cfdd029203d42bd90010b163ff424c80391eca05142c285671bb2011c098870d13a6152c05b8049829203d46ec825f04da09947d690031f2e19f436940479fba) (ReplayFast.packedGroup 6 0x156407d40af86861f0405585731bf6044c82f40978686029c1f88dfb01ce0662044c02b150e31aa03dca87172100ae0158089012d00ae015807b053e17c2025c7c109f6038c405804a81131c4c058807b80f61f8c03d87990e920d0c00d80af01ee02d43f684fd21264ffc352829d018a5d84014811308b65b3471d8088816b1fb492340af80f60d0c3f683ec80f71f0405583430c12006c14980ab1e563862015c5e90a4602d405c802b09f201ea015c34300560fc408687c10e1a00843248217015d00863e0870d06860fc48498021040e02be0bb811e80f71f0401587150686424c50684450c16141403d80af016e313205cc883005702e405583e9052e111494181852506043405c80ab07d2463414b802b0d2a013c3ea87f524d103161a180ef014e37ea05cc09701561a54bcf40b7aab60d0c1f8909301561f0417681fb20d647e43cd82290202192a05ac713016302acbcf40af84e609bc1b840a784fa346204bc16f25ce044c14f8c58812b230c28b403980721944812829505320d2cb12409197e62eac04885c917e902463c086c100062aec14484e9165a0fdc67a8af50122449c0958bee81230ce43b187b712a6254482083db0b724aa45738bef2d5e2fb2044c667189901260278c1d1722012404485e518122ec43609051219e40ac3f98b3307ea30845e6876306721e048258afb0bd62fec192812b1831022604484c91811022660e84530b6e01c60b7822c8093013c5c88c1d0bde1fd4024816f009e2e4460e85ef0fea012460f807115f602240bf8e18811306046ed875280e330843c0875d0dbe02245b990e712a2201c0488c0903024e645ec903107ea01c2048c5cf1a1e2f62044c42f068e4b2c87b8ac107ea1aec39440498092179460440498b6e38644928bcd183e30845d8808915f610e45d88c1f00922b041fd800702261052044d02f26422b02027c0970fae0254534809114c2022453184e30b8e1dcc36091130006433c52d83f5009d026e9d59218812f29bc047c09514d20224047848f14d9023e04b8a62809f102c51d8a4b14aa0a2404a8a690112147c49296d5223a2994047845d009e40ea04bc091012d025604a809a814714dc34f928681370244271409594c6024453080950b8e296a04ac6f5000628ec044811314961eeca0095c304960fd452a8339012a29944b980be812b004c04440918bc6021e535808714da0224531809114d229bc2ee8f110462175453291df14b5021e04887f914d629a453785dd24363c440434091811214e40488a6d0d8240ac049c4d1031a170a048c0890f86024452d9119178a1fd4234844d0e7e0a6a048c5d514c5022e29682ba8113298c1ee808901161324b3e8a628117024452e408994c6297452a808b0112024c04a8a6d0bc6025e2e48a60812b297c2968a690dc61fcc53587850796294c32996db148e105c86296e124360fd45258e1114c9024e2f4808994ba02242ee80918126298a044ca5d14c6297c2f8808914de1e2c0458a690d86295452e84cb16ae02444a99725224e291c533859f0e7e122c812409194d623ec46790d714ce190c53287710f1d022e52a8a6314ba1bd40458a6f0dae024452f878b0ba65cfc53689530d9a235482e847d05d20fd43c5852d0f72000c2748a3b1496227c67a876f0672294c52393c9204a299a048ca6314ba0244049c5c514c1024652e8a630112295452e808b0122292c19c8a6f0dea1b34174928507ea05740018a3b05120f6c89889592e9629aa048c09114c226045ab40918b8a298a045ca5d14c617142f18a608113174c536408784622992040d19325e2518c17986c511e901fe14c808705fe0c1a03ec3492e6101ee346875a80f305bc0cc4077ac4e15840be406f97161f6a01dc03b0bee3b6202fc3870889016e7c18f7b03d23b3202cc28910ea0aac02c83191041016643a8093055d015e37184c08027131c8f09045058a2bbc375801280ab0cac0814053a80648cc30c8c5280a310549928006809f4694746404d94c22dc408d8bf880971b9434e4049adb21012023c3cd18010116211852e803b143c00e402d8afa00b201fc76306b100e621c847a806f1d7c86d403581120202017c027059d00ae351862e804b1ee431240238a7624a200fc1530599007607082f6802b1874117400d86f238e2005c73d074d001e00e804b003a00347ff80ed02a2324c0038ef301e600bc00a800b1ff500560068fff002a001c7798ced00724002005c01d0322394c03b802b005e001c77980f3001a3ffc076801502a200d4270801f103a00fc80084b70016010401b80250a9609643f0811d0046204201fc00d1ffe001c7798039a696012200fc4e1001a3ffc0038ef32996550c02780d31d3604747e0803920024d2c00f4039801a3ffc00e80071de612dc3118125055100be00a801d10664584017900119da3fec0c88e5300ee014a017c02f1d360034022402f803a00bc064804c805f01e40038ef3028220dc415883301e600740068fff01da054401a948b05b200e47e0808b20064b7c7cb8277008212c42558ffb1ffa00bc2258057139e1ffc3138fad03ee094201cc0071de60504415801d001a3ffc076815113ca3eb44959003094e09ac2cd804c801b007400680e51ca6037c74d80511e5a001ca988ef2801b00740068e9b00a23cb40038ef32a62)) (q (ReplayFast.packedGroup 6 0x1ee419c83e3181a1ba491d92b51132246431f83d51736105c0718af8827b1d8c3db85c51ce62f9c55d8bab0f0a037209dc00306a61dcc3b880710b8a2aec0218bab016a2fb2099c12500060454047812f0b2e1e140998bd7157204d4a0c8c7b17b504d629887b700062ae43c2876307ea102c5d480dd86720a240b180dc8267049404e8115011e0d4c2e380712436506418481932bfa06343f58ce8825f2f542e38bf8812714e404940cf8672033a08ac09d022a123c09740b981723b0c73c81af1eb104be08a808f013a1d8c0018ac7024a303c3db812f18021e142988133176e0ce40b1828907ee03761ed842501ba2262097cc0f025e2edc099c40b2b86171c5ef412f93e20cd429b8c0f00062b1c3b983530f760f440b1828907ee0f6c44d91950b8e2f7c01889a50696018447782432bbd049e23495de822b027408a81270bc6303a093c09d06a61fcc371812517d201c43b89069238a0fd42058baf17121ee419c86532db6245457c8417181a10fc44c837d0ef504962f1809c822b023c3db85b7013a1d8c00185c500862aec5d5833905120fdc94e8899113a23a406e8c4e811f023c04e40f18bc6396204ec09d222a1324078837f18290276001812f01e22fdc2e28c1501e22fdc04e80f1159a2ef41fb8339051205741ed8899022a2ef4566877506a61e7408e893d185504763b8921b19de1fe208ac3390f7230cc1be8240813b03c45de811d0f8e045420b8bf7262a2ef43dc87750a56151c29f854505a209341238c3300520f8c14c809d187104765fb93150f8e1d0c29587490a7e301c2d5878506721d8c56693b711321ee49548c3306a62c6c8b98c2b1bc2381c677944081e31d8c3c0804f02660ecc08e8003024e0fd4078833915c6108c3408abf25a21cbc4a8852b20820f5c0ae87c681e3013c099811d000603c41d98125024d04b65d68c430b8e18fc8f08698824b063400c40f1809e04cc08e8003156604b41d98b670f0204942e2918304aa04d4363877101e2254c3c781378bba2eb209ac63f16ce17745d98bad0c860d545da8bb726c21e7409b41278f020e1409285c504aa444ca0c873d0bba04d45b38bad15662ecc093864306aa18fc5da8bb726c204de1b78cdc826b1e045718423157a2b0c968852d066104ce0278003023a04cc497902d25a2108c0968ab282670474001804f0f0235dc092812f803206341c2412d8f0224dc4979195205a4ae495992d1224e2d9c5788bb501e24d84a2e9610824b2eac5718aba81e34b4489380f1084604545da96af258d04761a9811d0992102ca0c8070823b16dc2e280efa22a010a038c1251816304408e8baf181203bc60a878100e204b45fc85970462303c098863f0c8603e40978c0d15f21ce43ce95510dbe11f487141318ec64f54434412f9812165c1188c0f0f021ed432180f9181a2be4370879d0dbe1f644a9923b15ce010c29587730e3504b63c08c0911fa010c093863f0c864afc6064127a58221a2038cc1101de305460585fd023a2ebc72c8b711b76303403881270c7e2d62093d2bf17f101c619b878118121ed43b185970aba35bc0278931124614b403840ef981608341508c11023a2ebc0938e5916e20cdc3c387e5181e04b432180ef0f2a3032096c7f3041a1adc4828c7307ea4c543e78be8824f0a846058c11126a1e640938c0f01de0f0c57c411d824a0a846088c0b023a04b472c8799024e03bc4da9745245e3a1a077cc0b182218fc6458643181e303439089071a8e466407793b4825b302c1fb833913662414186863f19161c8460741279812194c07c8c0f10d2465449b8cd50ef5047660883f706720f445868c15023a02fc07cc63f0c8603e2092c003157d03363db80cc824712d4ac141218dae0bec37d411d8f020fdc19c904b15f104661958e870021040e15f93cf0492589205ec16d011b02f4046406580ca328cb5041018bd62af207ec5eb175903ee2058bb881f34d8460640f790d60a841fa8b011c36319c61386b107ea21ac4858c79055503d688c80f3831a570a078d6572e960be2076c98f17dd03ae47d887f2d0658ac01f40e997722dec073c98f185d03962ee91de80ff457403f80e308da2814a4892cf2c320eba071c07d0d2e27e414c802881c306ac1ed40dd8f0a14c4b348c7c81b71e143b1833912e10366143828b1565035e0018ac9050e0a2458090611771035614783490439034e25c80ed0081011e023801081a30d14af6821b06e209cc62640cf91c614c463e8685102d033619d841b0a621a2463e85312cbd031e18f80c716261be4064cfe3034a3bba063cedd034a3ed2062ceb11e4e59047ac40b99d26068c27840b7897e0a242fe87810f6a434205ac64f06720fdc05f40b188ba0b9a057cf331e5e1be479040a7abd20bd2005c7950f7a10ec812824d26c25814725800b2cda1a5caa64097960a02269688b008103410423993b71606000c551402d86e20a0462640278112044c013863b068602ac3e081550ae616c2013c34301121f040558573012e03dc0588027005a15641498548805b02241a187c1015600ac2b980970162009c05380af1dbe424c04081550c1202d4089802d2bc902d60aa8dc50226543a058c0f700c60d0c01580a7015e3b7c84980810f8202ac2b98ced02aa1c2430f80b12a6a5792058c0a706460c9c82f8c470452) (q (ReplayFast.packedGroup 6 0x171402c8067a76e020455d82051725016602185c512a623ec005805d00061e043b187bb15662eac3b9838500b614dc1fa83351d122ecc91b8b06801701745e680590b2e014c005405980ba2f34021801d161a1714354838507ea000c70e8781000a1d8c1a98067082e21c4576806907720ecc74e8339051201b44aa895312a223ec82087ab07b618fc0b2807310d64654144800306a6001466590b916ea17f41068e090d6e1a2c02c40738f6a19fc8b985310bd60e82036c05d00d23a741d98043179a000c70e801d161a019c57684170f0200141a9974b224e155c5bb8ccb0bd6398c5b78b750b8e14c42ce81d505cd01a6021805d179a000c70e801d161a019c57684170b8a1aa41c283f50f021ed4002876306a61ebc498892f10fa40b4ba58d3d224e155c33f8ccb00d20ce40f58ba116ea398c5bb4069800a2d9c5da8895197217ac731903280cf1e043b192d1152a254c74e927e80bb010c00e80050ec60d4c0b7911508165bdc1168b9107de4c542e28af90af239643c1405b8f3e331a021c043180e014e2f580048087007460a8c210592007460a85310f0a0014bbc96f7177a000c5668c2106a61eec26380430ff2147c3a38bc508ba014c17385ff185630cc3ce8cba80a714c43c2859706721edc3b188c10e76205c46b9131125e442498c93b7022e11f420b87af2bca0ec473783a4808750041bf401d8bca0012005cbad03d62dba002c00b1722298c002801d07ea010c00c84c902ba30845d8833908462a441eb4043800a002c5c89115003a0fd4002800b039e298a00ec00500160e145c8400580162e442478c1b00162e440018a6308a60d4c3dd8005010a010c2058109031a065c03995fd00a637740478aab0fce1f2c282801d05a6280c28680331cde569c1d280651922312402e825904325214734862900b5014e5c8848f0006298c3f587ed0fde486c73a81ed0a0a14340088e2f1bae48f4334404380162e44531835300a6021487787eb2056123c001810f0212019c02195fd00da448c0348ea1017101a60058b91091e50640018a6306a600140298085205643bc3f58067021e042402195fd00da1a54346832b061609c419980692256448c3f183a91e7239ea036cde9151d010e5c890ef0fc640ac34a868d2832001424780030ee60d4c3dd89f10a6e010c11b81ff118e048c50292870da618f4637948522ce0cac51c406780162e440848a63000a014c04290ef0fd6024c3f194190ee6020c03382370146177a033c00b1722298c1a9808521de1fac3f19419091e000cafe806722460cac1968e3301fe0e94a428ea101923d7a033d5fd00162e445318353010a43bc3f58093010614140c58109021e40ac34980671c26027428685e300da5b249ff83c71d4215946af80c6813b002c5c88a63010a43bc3f580930176019e5c89419091e000c1a9916724161434034806719462e34915822f290a28e2049c07303323a8c2774085891e000c3b98a632a42563c0878185032642b40fa807320561fac06f95fd1bd21bda029c00b06a62e44ae180052802014c3f187e70fd6064c3dd86cd098e182c5c8877301ea570c20588ad1c4a000c531808f2bfa2aac0428e6f08da0eba047ca63078e3a8494380c4801702742f4800a80a703cc03940059e02001487740439cf627c2005c09d0016010c5f385e30b8a2fe2021c08f00161e144f680dd0ec61ebc49789312082049446887850ec60d4c0218be900e2000c8758abf00a628545d7405386720fdc14480e1276d010e06785c500862eaa005c0930f0a037408a87630b2e1ebc497800b2b860fd404e80e30f32023c1a9800301ea102c0298071019e2acc3998bb2819f1edc06740538006570c36687730f76014a049c00b2b860fd4366809d01c61e643b980dd022a0d4c3dd8003157a1ccc5fe8053a3c23124029400b81c6037408a809d0dea1d8c0788bd50006145455e809317fa193c1068dbb11f22ffc36c800b15ed024ea0c8093025d03c63b980dd022a027418486f5011e1d8c1a987bb0b2e1e143d789371272465440480f10bf604cc0ef8c91194614a480f87eb140a2e1c44041339fe61fac7f08fed0a0a069c74a40f18a2a000c55c85e31c122f5c5ed81352831038e3b980dd022a0274184808f0ec60d4c3dd83c701c603c42cb87850f5e3fcc49c87e30fd6202409c8fe11dda069408d8ca10bf503c62f1812e81c70d4c1e3877301ba045404e8309011e1b34ae1928707ea038c5b7800301ea102c55e8bf9175a1ccc49f8bfd01d62262071d5c328021b343b987bb0b2e3bb43f187e70fd63f840d580f5081622b479440dd813a023c3b183530766000c07183a115621e1409980f101ea570c72c83f508161edc29880dd16cd03c61a98e450b8e03c2099c0e307662db4242835301c60e84296808f0f0a165c00183b31562045404e83090b8a396426496b716ce1ee419c83e307ee0a242a78b7716ea1ba43ca923b256a226431f83d507b65b140d58d2c81c7000c08a809d06a6049409986cd01c644e490d893300e217140cf413b95660c3c57840e38266049404e800307620454047813b2b360fd420580e3021e0c24712959b0d9a1e643dd8a890fd61eec6da8193031a0b4c5554053a3c211c482293fb021e014a071c6cd0f320d4c3dd89ed027a01c45fc8abf17d22ebc8ae82890a5a) (ReplayFast.packedGroup 6 0x30740058b32804b02ac92380b32bcd00560828634800b000c0028ac9004a005401c83f7051200c461387712e0e30d4358804304120164155886520b644bc029405986a6000c0219403000a00940188c270ee25c1c61a921b0fce1f8c3f586c7007200541868e1b06020c0c0fe8eab0bc630442f783d10f76013c456850502c6106c0574043800a00940188c27183a59dc02c90450b8e2f82018c005183a010c608803100b1014e2f7804e806300942f78005008630443b685fd00062b2401c83f707a200541b9802506a6013c01881e11805010e3b68003000a2b2401c828907ee005419b80250bce013c8978aaf113100e60028bb901f613246088c1d0b8e17145f095c317e500560128005183a2dec00a8bb901f613249e68c110d2a40ac02c4015800a2dec012879900062b241a987bb0f720fdc14480390ee2486ca0c97070fd61f9c021863f256a479c85c8c2f280600541868e1b06060a543268b5100d6016c0ad4015800a00943b89707186a1b5410494191e02000c56486b124361f9c60e83530f760aac432886d2ac6247c2f784bd0dfe005428982772a422f02021c005186a1f9c3f5800315920a241fb805300862c0436c80f7113617bc9db841f009d010e3b886c70f32000c1a987bb0086448c335869700fa585cb0695a3217244fc0949025049a04ac5a5858b00c9010e0018005159230d435887710d8e1e641a987bb008630bc36a86fd122e219c1558209206e01aca48850700b71a5c69c40538bde00143dd835300061b1c3b8830d1c361e6460e807f17c2171cb3b40438f324094679938b0256140cb06807f2a1500e60028b7b004a000c56487bb184e00e431f9745136a105c78286690756386a01cc003000a2b2461383f7067202fc00180051592309c14483f706721ee40128b7b00724edc1ed84171e0a30d461293611602386c36c841f121a013c2dd85e7182100e6106876d07ee0ce49994025800600141a98025185e00e40218b7b0f3a0474613800516f6013c6178c3d00062b24029833907ee108c1b197452d3a2c02029c005185e30f40018ac9177203a42648b010be24ab495f810712a9010e01c804f000a30f40018ac9183a10a4479895120824aac02d8bb8807300140128c2f00ba2ee419c800315920fdc61e800315920d8c0218b00804b001461e800315920d4c3dd85ff0db6014c06b805d177200945f98385224e2554b658c270bca30440098038804b001402980252165017600284c902de3044012822c80a7001461e800315923074029805b8992445460880598b8a2fca029c04f17720be48d492aa808704acadf8b7a8073362c5f04025800a171460e401d8bfe1b6c3454005801617bc002400b8006010c3c0801d000a1d8c1a9805d0016016402d802515662ebc2e28bab00a600e45d9812b176a449c4a988fb0f561ebc096863f076242e4a018ada807300e409840538b2e03f201cc63f0c860f7a012c04300b6016400580030f02007400287630672014c55f8039158617f42f58abd0b2e14c419280252d3a2b1201cc00300a6016c00e8abf0b8a2aec1c283f50672001430680390a620402029c04300b6002c02e800500c2014c2e280910ff22fc405a921b17d9014e030833900860164005801d000a1d8c5f4812b181a014c0458bf880c3016c002800b00b210e40018043003a1d8c1a9806100e204ac60680670bd62fe2033c6410c7e332c85c406187ee0ce402180050016016421c800306a6019c01c852b0e6a14c4040806d19960424afc96c117b60184aef406d80e601b2040c2890f6a12fc35e85eb02560f245ff40738ee61eec238846917fa02f4275406d8bd6167201cc05b008601640058781000a1d8c15d85c700da21ec040807317ba00e42ce407388e201ca040c005001601643b1835f04125b04039c12b184501b63da902d24d6205a033c3f706721e043da87630bfa08340338817236d019e1fb828906721d8c55788990b720f6a02dc05d0006010c00e800503362e445608c09176201243fc8c1b2802486c36b93cb17b202dc60b405980ba000c021878100b22b045d88cf515f5016602c805d00861e04033805b0d6a2bc2033d2e90111016e19c80590086002c001801d06a600143b18b1f08422a8c89383f715fe1e7408e8afd00b6234c49880670c7e310c034c5eb15ed019e95f96a719362bda02dc20d0ec621f41af405980ba000c4a8904100b22b045d88dd5276d016602e8043003a016402d8b1f175d016e02c804312a623ec00187810ec6171402d833908422a8c57a828907ee019c57b85c70a62310c2ce8b1b0c7e478457e406780062a8c4a988fb12aa002c02187810ec60d4c3cf85371d122bf408e923715fe2bcc2ff86db1b15016e021895311f62554005805d00061e043b183530f762acc5788bab0dbe03643b9838507ea019c3cf805b0a6e0cd47448bb3023a48dc5da8ba90d7a1b72033c05d17560e141fa8003156626b4021895311f6255443591950f021d8c5d6812d0b2e32642e38c4317661ebc24d806c80b3010c4a8904112a623ec4aa886b232a01740018781003a1d8c03485c500b2019c4d68ab315e22eb45d5812d0dbe03642cb8c990b8e310c1c28bb30f5e126c1fa806d841a1adc32b903b077621d422590fc80cf4104001806680d30c745d740598086254482080030f02)))) (q (q (ReplayFast.packedGroup 6 0x4e621583c4819f0034067412380ca0522083c6c9043e041a060c7b3207e4f944a040099836053c004408782f63dc203ec3730236048c77e8f6d21da030479a4009981e17940a685e31872021c29c807d02a22f7c88c815d24ae00245db92c70272225a0a8cc1b0baa01f20a6c14d17e1053e2e4807c829b01f42e98c1a829705ec2d44149801a43620a3d31b00b5050ea38819882830fbc0b79607086647243a586e7052e20e43e08491216e337c3888ddf002a065c8e0413f8ba62fda09ec0710ba20182070c0e1010104e61fd8ac6826b01940084033806614141cc40d981b22e42099c3fb0cb104c63c087b50a5a5ad4b168375124504be03280390b2e001208fc11300a1008614887c10e1a008410d811e816f02dc2e785d516a904b608982f481e703cc59841278ebe190c32041238ace046c6c04037a36a482401b411d88e625441fc8683225a40e208ac6f5024503a60748be881d72874030406b88625ca201fceb9065e175a006c00d2e2e1fb43ca800d18321e645b98c1d00d61d743a5873d25962b0401f83f5080632a47508b33128e36ec47d8c172cce03ac35f8c1a807f1e540068c190f322dcc0cd803f0f2e1d2c8fb83eb24f6047457d406b80c200360068799022a01ac01f81270f322ac42f787990f2e1d2c096812f07ea47dc3f187ed20120fb493d8f0b034a06bc7c2897d1d5104be3cc87950f2e1dfc39e812f08062dec0448b77164640fc4a48947232a23ec9068c9716ea18fc3228b7926ae187c83591030fc63eca097c7e3000d04b63cc8a52824f165c5bd406b801a1e6404481270fda05ec03541278fc617bc006879706121e645bc92710f7a4dac3f68a5324d22c2c36185d50b922e02092c5c90ba62fa2091c0650009009e2018026801b1e643cb94070f32048c20183c70fc61fb43ca800d024a095c0c691c8824b1d2c0c692d282471f8c3f687990f2a1e5c3a591f7249e4ffc1f681cb04ae00341e3963f0226591c0b7829f2cfe1e94062411da7a63b52085c5e300b900fe3cc87950f2e1dfc3a5873d02162dbc5ff8c030eba045455e811d15ee47dc1fa8ca9128e21fc47d840307422cbc6dd96670f5a00fc5fe8e01180104760858797022a2af4601875d0f2a2ffc3cc8b6f0e7a0b6401c811d07ea32a44a4894712021e445fe86bf01d6100c597411d8f2e045408582d900722af43a587e3000e04741fe8695165e0fc40c28026823b1b8c55e800707fa2cbc01580272d7657ec39241158e96101c3f6924e82171e5c01a403980ca00e2084c7c9236a1da45944107917e11d2082c0a1000d040655a808881ff0a7c07a40af815e18e2037c6f500c9000e001806e81fb000c17140fb800611aa07bc003253d03d6001828481e7000c12940f180063b2a077c00318b103a60018b9881c7000c16140e1800645e206ec0031c510366001859881af000c99240cf800629da064c0030fd1031e0018e18818b000c58740bf8006042a05ec003118902ee0018a44816f000c5a640b580062732059c003267902be00191d48147000c65340a180061fd204ec0031851024e00189de8123000c565408f80062f8a045c00313c102260018b7c810b000c5814083800630c2040c003177501fe0018c3e80fb000c61b407380062cf2038c00317e901b6001877c80d701d48e485a907e6135426b8067869e00a2032c0030ff501860018c1e80bb000c609405b800630ea02cc3cf15f10156001916480a3000c0284047800611e201ac003180900c60018eb28033000c3fb80548027301c5b7841d1759002ea0381dc800b0cac18d4003801600d4001800517ce17a45fb4005800a002c0018113165e17a4018400b806a000c3eb800b000a004c00c8773070a10445978b250bd6011a00cc00500322cb45f496730e09004e3eb801280171f5c0054047808e013c002868107ea171cacd8b2a806b5d642e280352ce6011a01ac0352eb200642e88bd6808f00640028b3080730cac02340358b96152c3574013803203ba001c00318d600e2001c019000a004c59880030b8a2cb2009c003002659cc0504013ace600643814003800a006463f8773000a000c0898031091e2ce400986cd2b362cec01a8017166900d62cb87850a9a11746f64013800a1702001c78b0ee600142b380030f7600d42e3859d2b3659cc00983f508162a9c59a8b250fba1adc14495bf0d022544591804f20820f642dd83692df62bac0958b36806b001401a811315d610842158427164a013cb7b8b22806b1f5c2b380350b8e1a6201ac6f30f761b3426380350c160a540938109005100e60028b328063001459f40198bc600142f284c907122cfc592947f00722cb40188018807300141c48b3f0bca1324592947f0bba2cbc599800309a2152c29680390b861d0c02c83f52225010e26886f3083100e62f284c9008600e202ccb3b0b26021c6958aa7132a2cb459f8b25165e265c5c183730ec2330c3c092d12bee233449787af12a6254419f833d04da23548208b95229a4c4c2aa83bd02c2112c4454043800a021c59f8423164900e6018800507122cec2ee800b0b2605d40bc815d0bca132400180871a562a9c5968b3f164a330c968863f12a6254458e88fb20822cdc989803707ea506459a4031800a0e141fa815d0bca0e2426480031676021c5538b3f164a2a44989400b8712) (q (ReplayFast.packedGroup 6 0xa5c3cc8961095e059c5e7870f174501ee2f487990dde1ef426380f1024605ac0a48199034606042379471036a25340d0807b019e059c5e7871d174501eeb6e8dfa80c73c6c4dc8f0e80bf058c29887850676033408d841b190e2214469838080975c745984041804a044c5f940339e3e3b740d48e8a8053056c0ac8040804b0fe4079400b8bda397c005402182a6012a00fc08b2bce101c148801f00724f340a6818501a20094013401f8116579c0c58291080e022c84986792bd20084aa5835305420f4402f806f000e0ffc450881f00f600a402795e7003e21e40c280628043022c1a982a107a2101c02f806f000e0ffc450881f10ee01ec01495e9009e579c14890930cf226740c2818b0442008416c955b2c6a018c0d282fd1b360044019831680c735f404c840e8043022caf3840702ee01ec0c28291212657ac01085bc80bf022c14884070cf21f040a6805f168a060a02fc40701160a4403d95e702ee5a54af49093015619e43e080632bd6017c01084590355018e203808b0cf21f04aad816d01a2018a03dc113011500a604595e702ee08941488407212619e404a95eb030a034401480a3032e01bc26c85bd09125b34b61807a8147022c0c595e6812b022caf381770042101c2de808b030a579a049c14100b1022e203829f05ea031a022c45d07c900ae1278b3505ea00ac03780f3000d00ae3558b3b0c9e093c07d80a507ea011490c861308ba08242768a990a260c343808917100e00aa022c3f50d5622c44a3802b8f9201ca00ec403005500660578933012201fc36b801900e6014496a815d131e05ec041805d0f121f644aa91951af2027400e80352eb603ba00ec1890826023a00cc0af0032013cb0580a2803302bc499807f0dae0064041898f023e04ea00cc0af126601fc00c801d25c2038a00ec0af126601fc3c4862706a60244358809301160b641b990df12aa254c480890b11f6016c322963d024218b422f900b06260c5424b85a50c1a078c7cc81a72012345c3d68fe50ec20d9c03895ff023d0066057893300fe105c86f89551202006422f805a80330244057893300fe022c0498417085a020408f8071003a017486f8951208217fc36b89552e920a24227801926260f540b0815f067a200409e8814803302bc4c08035085a24cc03f841721be254c47d811f00e2006486b805a803b17fc36b90df12aa5d24485828912a21e24358801d0d0201142e28019067e0cf447f8e7d256e0ab424b8315012904ee49986ed0f3a01fc040842300e203bc4c080352176254c91d805a8147013c08f8071015e24cc03f86d70bd604ac01a80a301061f644a988fb2d2e016a00cc645028d003e00780190386067c037813a833f01bc097801102260f3c0cf85cd2ea504ee097813b0021070e00c800f00a6013c21990a3023e06f61ab8bb08033003c02781bd08660202007c3d100a6428c027800f003210e408f83d101b906f603780ae801f014c0078acd009e014c0078113082e01bc0de843917ee3f0c2e9833b1739003e36b8417001e044c0e0cac10ba62aea03ac17b0f7e01d40b541bf82464472078c039003502f60a48408812f0614013407d80d2178c05e4069aef203c40628ea100d2025c03e80ff0b92396203eceb516b501a6bbc81bf1e0e3a84050806901e20e842e48e590a721f1c043815d01ea387c220889700fa3a7459040978142177472c8009012e03c20dfc5e5017b02f472c406980d239c4b3180f081ff0fd407f40699ce20ed4078400980d2002201fc03f001100e637a803880331bd400c41418282002209ac6f50269001637a8004804f009c00440af8dea02ba08cc6f5023100ae015800880930124004404b8096002202bc0570011035637a80d481fb1bd407e41bd8dea134a00dc01b001106ee622800883730b540044023804600220dbc5b3001106d6af28008835f167c00441ad959e00220d5caa50011069e37a8646834b1bd4a3141a3978a00220d0c245001106766878008833327d4004419797a200220c9c44d0011064632a8008831b24940044183892200220c0d6d5001105feb68800882fb4c8400441718eb200220b6c731001105ae3a3800882d345dc0044165a37200220adc66300110566330800882af0c8c00441558e2e00220a9c713001105463728008829f1b8c004414d8d8a00220a4c6c3001104be37a832a825b0c8400441238a3e0022067c723001103163ae82c6817b03c42e48ea0812f173c77140699a1e4c840284067a5722daa02cc059033601240b78067010900feaf48883004e07cc01f40678b92174c2ea8af915ea4464579405980b25aa401c8b0500120214575816f00b240d4551903f128240b4b9f806880b300e40048417010a025c4a8880700b22bac105903f07ea2a8c17a85a3017d0166042811315ea173402c4065869a019a01cc5e3024600e405f8039001201940a485e3018a04b419580bd026900be0b993ff02ee00a4006802e8073019401c406b8112174c5b640398072178c0a64039807200242f4830905b204540678011061e375c91c806b025e0f1c9f58ab0807300240a7800d0e8217a418482d90bde5c7c218874f022a00e4067804f00220c3c6eb8d031561053eb4a814d8dde211c06340158e96005206ac6cb01a903ce07a80f28043100401040fb8eba03ea0a0d60b0281) (ReplayFast.packedGroup 6 0x8a034c01900ce047c0e0801900ae019c08f86d700221ab41fd8b912aa6594202bc057184200bc0318019187a01a492c95f30a2611740358b050db229e461580e5027d01ae017806300d21efc3c9406980ae30840338019023e04fa033c0572145018e02b8005182a1b5c00880190d5a304403183f92aa5018e0028c7f01dd015e00285e30f7a004401780190d5a009463f939b098e17bc37783d3009e302cb8e8ccf15f2028c55f404580de0462012c5e301dd004600881bd003100460028baf026e00643568005175e00bc072811301fe04244a0902d2e7e178c5de4005804a015c5d8804500320314037802f05ea019c36b80630d5a01ac2f5804f00d25d6c00895530e5200143c480e6802301bc01782f500320fd4aad812f022a0294008842b23de0c3cae88ac280d7011400c80c5005e0bd403386d700ae1ab475a80eb0e5101a60228019005e0bd403386d70d5a17344a18b2d15760ff4aeb87292bb22bd43c480ed16d90116089804480cf00e402b8c2080c700e42db85f10072015c0178019014e2b046108bfb0dae17349f08beb12a2044c403903f1665015e2e48018805700bc0158aa6804b015c2f783d10b6e428c012811f01dd009602b85ef005e131c1e885b700321ab42e480ef247e3084089802b049e144c36b80251b062e3c32d8b7315f604aca4240578b6e015c02cc11301dd015e00c83d1004a1724599802f098e006402785c906721da40b183d1005e1a0404c81331842028c560402f801a00642e7802f181200ec00c40458c2a006201fc5cf001900be01885dd003200bc5fd803b8baa0032017c02f0bc602ca017c78b1ede05ec00c86d7022603fc3568f6f0bca057402787290e5a1da45418b24803300ec2f1803b0fae00e4017806f007e037400c8045013a0d440398933010a020402d805d0bde17a402780db0069011601d803f0c1a01b42f1803b0fae00e4017806f007e037400c86d10f3201c404087bd00b601742f786ef0bd24c542d5804f115a478a01fc03b0fae00e4017806f00b6044c08f8073049e1d8c04e80bb0c9e00fc044807d0f0e011404d403f80b600ec01c806f022601cc0408933010a17a401a803f009e036c085403f8bde00ee037805b00fe016408980730ec60184ba58955232a242c031801900764ee4006824f013a02ec01f403b8076159c02d863f0c8a015a031c05b00fe00ecba5895311f6159c02c811300e61d8c044807d2d06599c31f805780ae020a01dc061006a016c02c811300e61d8c03f878100de165cb9f823112a6027447d877715ba00ec6218069001a18fc322801901aa00840418f6f04460a6c6449361294a5a9a02cc07f00b601c40308063006a016431f858080c701c402d806100fe1e04ba5895311f6460c54d863f257e020a02cc07f00c6016409e800c80c701c44db805a80b301fc5c8805b0c8a020c327809d00e2165429685670ec21e043da806f2e7e16ac4a989511c0e235447d91730262171419a806b00ba00649b083512e2a021403980f51726020202bd2bf006900fe08980730c2221a422e83e5012100ee08980730ec608c43d58033a7660272017c07f0bc6003403080218b8e0172006c00d17ca00762f180c6801b023c00e804f006600345ec8ab915e6575c59585d309190036010829700660034b75898f0076250481682c0801b1f5c0508033005e0084047803f001a015c4a0902d003a019c027405798b6025201fc09723fd00ce00f8020803b00bc3eb8021028200cc21781b900ae2544403802f004205043eb80a10076007401f403b811e031401d4057804200cc2178417005e050402c8ae121ce2e1201dc08f001a32a455c4033811e00840b79035252e0034017814100b21b7c5958c5b0bd61da48be8bd4805f023c010802f082e00cc0278429162a4b845958b6b0ed2556c4c783f517ba1e245ad4033804200bc20b808f0dae450cb54800d00662f4c3b392a3128240b42f593e117a900ce01784170042450c0b791c9007600cc41c862b018d00eeb05925f025e04d2019c02f0fae396a017d65712a2201c0178bd30226023c3568021003e003404a402f811e1d9c01085cd0fbe0fd414f8bd680432ea40108bd90846013c04785c919e10086017811300422f540478ba9023a023c2ee80b6805f00bc0474021811e0084017cbd30047174c5c840218042023c5d4811d0f161f744a8852717b2254c47d89551202044c5548b3b018a310c2e4863f168613447b7817502f22c741728b49168e1914011877727020a6a010cb6b175208cc5f0400d9656383c047400b8016061406b93852c764b6400585ef2a42089cafd807d078e077c075802101224a1c017947129ee00342f482a6805f013c01782a3006500be02780631d0a06a4768402181d6178c2e48b68801b037c08781f48017035c00690f7086e0fbc0b7800b00f1003606b800d25b258ec1e3807d250e013c0a18750801b035c01c85e3001a015c063400d81ae01dc9ff800d0072053c3f8804f01d617a404583c700fa00bc87682570172008401d8100811717a40bb817327fe003401c814f0fe20d1c9e695fd19923834651808b16390296575808507fa2a8a03bc0d7086201f41e3843507ce05cc075800d264e02d4027928700ee2a1c7728e9681471ef4378870a81332ec46318afa812b03143e4408b82aa))) (q (ReplayFast.packedGroup 6 0x1d743e4894711f618fc8c18941205a4b442ea800d029205940df8409025a055c094805102220eda003c0050006001c0074009825617942e48c0c800f064401d4003800a000c0118009018d000e00280230052009c0088017000600cc01f80c30256031c00281490246001a001c017002200a4001801d0b5603648048f8503a6076c0ec8f3d01523aa200ec0030046003c00b8011003a008400640038226001400780230052009c00140178bd600460028029004e004402780e30046003c00b802f005a00340a481650246131c00f802506821e7c07785f71c061cda00fcd6b003e3db2017c02300b900b62e3800e8053001401481910046031a014c0050022003c01681f303e206dc014809d0106016c09385eb006900b60119521005e00b408680d2805f013c011805d001e00bc00880e308564b84042402f805e4a5c0238f34805f00140c385c7008900b6086800503ea44dc06f81690376005c34885890b0600ba011c00500920544268802d00620524011841903250126002835300920a84028817b1ede01d40184049812200140a6835300220f8407a808106720d8c042828d0ec9011e0b18080808b0604006401d800a179426381230346064c0c884690256545400e4023800a17740c0818f030e008a020c00500e9001e26392f9153d000e09280e90b8a000a000c001000d00fe00080e0807b000409f40398002041201bc0011829004e00080128067000402a40038002000a017c001090d00ae00080f6804b00040234023800216f200fc00115a900760008de48037000405940198002028200bc0010be10046000807e801f000400280110092066c2f88001172200446048c21000a018400b8c1d25a2173c0068951100e254c47d87810eba003c29b9237182e46d41fa817f022603aa00bc0011842001400b8bb10846012200bc011181201840078005017a00fa008c0011842007402780110846130c0bd8bb0802301846358b330ed2003c07f80112de22ec419c80011842018401e8c1c8023000463580ff003a013c6108061000a2dcc00883e100ea316c2728c1c8023000466b400f898a000457d8c21003a013c0088bfb02722544820842b00c2003c00292af176201d4043803080231774007c001014200140308c090b9e064c006400b832a0602000c00f183a008c015801b0f0a159c0078025000a178c0008b7300c22ccc60480110a62173c006807b02fa06340d18bb1158202c460b4001801e178c604802b009e006c007805f176200643ae801b0a62008c007801f1582002c2e7800d16660304012800f0bfa000400b8c168057003c00ec0050336012200dc00f2b410066030800f8032003c2f185e90b922fe200cc019001f003c2f18c110b92016a007c02f001e0074006801b0049007626c801c803700142f1818d1815003e2f180c7005e178c02e86b30ebe165c3c2802b0c7e325c49888070f92006c007402b805e178c2cb8033181a00ac343401b800a006c2f18038806700142f1805d008200da015c02f004a178c02e86b30ebe165c3c2802b192e00cc498402b805e00142f1805d0d661d7c2cb878500561ebc49888070f920106007801b007305f462e402b804a00bc2f1805d0d661d7c01588d30067201c3e48113001f01740078bcb003e2eba015c3b108fa165c3c2856b0ade14ac0298117005e178c02e86b30ace066c02680f90e0e332457c804b005500be2e485ef005e013c2cb8785004a0014044927500be171c46988d10102003443e892f003e006c048800b00e601f465c876300661ec2017c025000a178c3de8799004200340a48123223a22fc234846d0e9900b60898072803317a401a400b87ea002a008c43d009e10ec21885e3082e00640088023005600b402e8b3115f22fe43ae95cf0f0a11cc07780c70d661aec4988c0b013e2afa016c5c9006a01cc06d808480571e8c04040238bc6016200cc05b002b30442e48c1c8023013c5d88b9118122bec5fd80db2519003e5b4805c800f30542e4807e800b0064017800700720044011800f000a132c94a829f0296250c1fa841708661f7c07e4005800e0044011800f02de00e4002802f00321ab460a8abf0dae00ac5b8878d16d22cc43b4903f246a25242bc9195011a480c41c874500ca45746058d7910d2303431f86ed0029003e0cd800f2d5100ae00380050022008cb058044804701bc0118007007200bc00c802b09964a5414f814b12860fd420b87df17ee174c610402b8046013c0088007007200140178019182a2afc5988119207e25244a09195205a13cc5b8898f181a35e42098c0a8047013c008800700720014017801902260f3c1a1840317d2305455f87670dae008c5b880ad249613ccadb817302ee2554485802b00de0104303896f0a26302c1d6810700590106003802f079e004400281190c7e0eb4081894a8057013c0038039000a0f3c60a801900462dc42798957108a254c46a888712aa242c08980ad17d20324925815d0f1a1b5c0088abf138e27243568bf9009a14b40d885710ada06cc0a28499019607bc640884f038e0c4c1c189cf1cf9008e0028007079e100c008955b0089004600f800780c6179400c802f0022015c01180690542019c027842300d600ac089840d06a22fac0038bed12ce0102035c0190022336c02b402b80562cb2011c0190a96) (q (ReplayFast.packedGroup 3 0x400a80028003002400380010082006a000c0070002003a004c0050006003c0048165007500260028007001200ac001800f00a200e415981ad0b9200da004c0070006003c089803c800f000c007803b000a001c0078149024644746758a86800f001c001800f000a17242ea800d0292131c0c0819302fa06740c381af18b9001e00280390f02000c00780070cea1ae43ec800d12a6064409188fb0c7e325c2c8800b150d001e0028003001e1d743e4894711f65cd4003863f1886002457b81930bba02fa004c0050eba1f244a388fb0c7e310c4a0902d25a2554c36d97350022013c04980090bd6004a008c0050f02) (ReplayFast.packedGroup 1 0x640078003000200140a885d5001a05240b88165034606040c982eb052a5b9414d80428003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36769 : (runProg 6 (evenMask 217) (s36769,get4 s36769 0) p36769).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h74 h78 h96 h103 h110 h111 h112 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s36769 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3321,(R Z7762 u64 64),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),Z4572,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1531,(R (R Z5621 u32 32) u96 96),Z1531,Z1531⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6670 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z208 65),Z3568,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u68 Z1016 68),Z5013,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1788 u39 39),Z5766,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u53 Z2728 53),Z6944,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3789,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1176,(R (R (R Z5244 u32 32) u96 96) u124 124),Z1176,Z1176⟩,⟨(R u103 Z2010 103),Z6054,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2884 u64 64),Z7272,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z641,Z4208,Z641,Z641⟩,⟨Z1364,Z5446,Z1364,Z1364⟩,⟨Z2225,(R Z6398 u64 64),Z2225,Z2225⟩,⟨(R u57 Z3000 57),(R Z7478 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3378,(R Z7842 u64 64),(R u65 Z30 65)⟩,⟨Z901,(R Z4656 u112 112),Z901,Z901⟩,⟨Z1568,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1568,Z1568⟩,⟨Z2608,(R Z6763 u64 64),Z2608,Z2608⟩⟩,⟨⟨(R u78 Z268 78),Z3602,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1076,Z5052,Z1076,Z1076⟩,⟨(R u4 Z1834 4),(R Z5804 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2749 117),Z7010,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z517,Z3833,Z517,Z517⟩,⟨Z1212,Z5313,Z1212,Z1212⟩,⟨(R u103 Z2062 103),Z6190,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2907,Z7334,Z2907,Z2907⟩⟩,⟨⟨Z708,(R Z4288 u112 112),Z708,Z708⟩,⟨Z1386,(R Z5496 u124 124),Z1386,Z1386⟩,⟨Z2266,Z6474,Z2266,Z2266⟩,⟨(R Z3050 u124 124),Z7576,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3445,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z945,(R Z4914 u112 112),Z945,Z945⟩,⟨(R Z1602 u96 96),Z5663,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2667,(R Z6805 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u103 Z323 103),Z3665,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1116,(R (R (R Z5120 u32 32) u96 96) u112 112),Z1116,Z1116⟩,⟨(R u53 Z1888 53),(R Z5839 u112 112),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2781 117),Z7190,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3873,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u121 Z1265 121),Z5353,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2123 121),Z6250,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2932 121),Z7400,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u111 Z738 111),(R (R Z4431 u32 32) u96 96),(R u111 Z738 111),(R u111 Z738 111)⟩,⟨(R Z1419 u32 32),Z5526,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u111 Z2336 111),Z6533,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7651 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3505,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u4 Z980 4),(R (R Z4983 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1734,(R Z5691 u112 112),Z1734,Z1734⟩,⟨Z2698,Z6902,Z2698,Z2698⟩⟩,⟨⟨(R u68 Z366 68),Z3732,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1146,Z5170,Z1146,Z1146⟩,⟨(R u46 Z1942 46),Z5982,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2833 117),Z7230,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z613,Z4092,Z613,Z613⟩,⟨Z1316,Z5408,Z1316,Z1316⟩,⟨(R u74 Z2178 74),Z6322,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R u57 Z2949 57),(R Z7443 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z765,(R (R Z4463 u32 32) u96 96),Z765,Z765⟩,⟨Z1476,(R (R (R Z5595 u32 32) u96 96) u124 124),Z1476,Z1476⟩,⟨(R u111 Z2440 111),Z6581,(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨(R Z3237 u47 47),Z7700,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3337,(R Z7790 u64 64),(R u1 Z12 1)⟩,⟨Z864,(R Z4596 u112 112),Z864,Z864⟩,⟨Z1535,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1535,Z1535⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6686 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z218 65),Z3581,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u53 Z1032 53),(R Z5022 u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z1802 103),Z5774,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u53 Z2735 53),(R Z6970 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 (R u74 Z473 74) 78),Z3799,(R u78 (R u74 Z473 74) 78),(R u78 (R u74 Z473 74) 78)⟩,⟨Z1180,Z5250,Z1180,Z1180⟩,⟨(R u111 (R u103 Z2014 103) 111),Z6070,(R u111 (R u103 Z2014 103) 111),(R u111 (R u103 Z2014 103) 111)⟩,⟨Z2892,(R Z7282 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u78 Z681 78),(R Z4228 u112 112),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1369,Z5468,Z1369,Z1369⟩,⟨(R u111 Z2232 111),Z6418,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u57 Z3010 57),Z7504,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3385,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R Z913 u66 66),Z4676,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1572,(R (R Z5641 u32 32) u96 96),Z1572,Z1572⟩,⟨Z2623,Z6780,Z2623,Z2623⟩⟩,⟨⟨Z281,Z3633,Z281,Z281⟩,⟨Z1093,Z5076,Z1093,Z1093⟩,⟨(R u68 Z1848 68),(R Z5811 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2753,(R Z7030 u64 64),Z2753,Z2753⟩⟩,⟨⟨Z529,Z3840,Z529,Z529⟩,⟨(R Z1229 u96 96),Z5334,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2082 u112 112),Z6206,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z2911,Z7348,Z2911,Z2911⟩⟩,⟨⟨Z716,(R (R Z4320 u32 32) u96 96),Z716,Z716⟩,⟨Z1390,(R (R Z5509 u32 32) u96 96),Z1390,Z1390⟩,⟨Z2272,Z6493,Z2272,Z2272⟩,⟨Z3072,(R Z7587 u64 64),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3469,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z956,Z4938,Z956,Z956⟩,⟨Z1659,Z5667,Z1659,Z1659⟩,⟨Z2673,(R Z6828 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R u4 Z335 4),Z3692,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1121,(R (R (R Z5124 u32 32) u96 96) u124 124),Z1121,Z1121⟩,⟨(R u117 Z1903 117),(R Z5854 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2785 117),Z7196,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u74 (R u68 Z574 68) 74),Z3877,(R u74 (R u68 Z574 68) 74),(R u74 (R u68 Z574 68) 74)⟩,⟨(R u121 Z1276 121),Z5358,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2131,Z6266,Z2131,Z2131⟩,⟨(R u121 Z2937 121),Z7414,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z742,(R (R Z4439 u32 32) u96 96),Z742,Z742⟩,⟨(R (R Z1443 u96 96) u124 124),Z5549,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u46 Z2351 46),Z6542,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R Z3180 u64 64),Z7665,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3530,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u4 Z987 4),(R (R Z4987 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1743,(R Z5699 u124 124),Z1743,Z1743⟩,⟨(R Z2713 u124 124),Z6910,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u68 Z373 68),Z3739,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1157,Z5185,Z1157,Z1157⟩,⟨Z1966,Z5994,Z1966,Z1966⟩,⟨(R u117 Z2843 117),Z7239,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z621 u14 14),Z4128,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u74 Z1326 74),Z5421,(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2198,(R Z6346 u64 64),Z2198,Z2198⟩,⟨(R u57 Z2953 57),Z7456,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z781 u14 14) u32 32),(R (R Z4468 u32 32) u96 96),(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨Z1487,(R (R Z5609 u32 32) u96 96),Z1487,Z1487⟩,⟨(R u111 (R u103 Z2444 103) 111),(R Z6600 u64 64),(R u111 (R u103 Z2444 103) 111),(R u111 (R u103 Z2444 103) 111)⟩,⟨Z3246,Z7707,Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3353,(R Z7807 u64 64),(R u1 Z17 1)⟩,⟨Z887,Z4616,Z887,Z887⟩,⟨(R u78 Z1545 78),(R (R (R Z5629 u32 32) u96 96) u124 124),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2581,Z6719,Z2581,Z2581⟩⟩,⟨⟨(R Z249 u14 14),Z3586,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u117 Z1058 117),Z5034,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1815,(R Z5780 u124 124),Z1815,Z1815⟩,⟨(R u117 Z2739 117),(R Z6981 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u74 Z482 74),Z3806,(R u74 Z482 74),(R u74 Z482 74)⟩,⟨Z1189,(R Z5270 u112 112),Z1189,Z1189⟩,⟨(R u103 Z2026 103),Z6094,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2898,Z7296,Z2898,Z2898⟩⟩,⟨⟨(R u78 (R u74 Z689 74) 78),Z4248,(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨Z1374,Z5476,Z1374,Z1374⟩,⟨Z2242,Z6442,Z2242,Z2242⟩,⟨(R u57 Z3014 57),Z7516,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨Z88,Z3422,Z88,Z88⟩,⟨Z917,(R Z4712 u124 124),Z917,Z917⟩,⟨Z1592,(R (R Z5645 u32 32) u96 96),Z1592,Z1592⟩,⟨Z2648,Z6786,Z2648,Z2648⟩⟩,⟨⟨(R Z303 u39 39),Z3641,(R Z303 u39 39),(R Z303 u39 39)⟩,⟨Z1103,(R (R Z5089 u32 32) u96 96),Z1103,Z1103⟩,⟨(R u68 Z1857 68),(R Z5821 u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2757 53),Z7177,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z540,Z3859,Z540,Z540⟩,⟨(R Z1233 u96 96),(R (R Z5344 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u57 Z2095 57),Z6226,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2921 57),Z7365,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z728 u47 47),Z4376,(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1394,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1394,Z1394⟩,⟨(R Z2292 u124 124),Z6506,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3076,(R Z7604 u64 64),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3475,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z966,Z4950,Z966,Z966⟩,⟨(R u65 Z1689 65),(R Z5680 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2678,Z6843,Z2678,Z2678⟩⟩,⟨⟨(R u4 Z345 4),Z3716,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1125,(R Z5131 u112 112),Z1125,Z1125⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5872 u124 124),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2789 117),Z7204,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u74 (R u68 Z583 68) 74),Z3882,(R u74 (R u68 Z583 68) 74),(R u74 (R u68 Z583 68) 74)⟩,⟨Z1282,(R Z5379 u124 124),Z1282,Z1282⟩,⟨(R u46 Z2141 46),Z6294,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u121 Z2941 121),Z7428,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u111 Z746 111),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨Z1447,Z5586,Z1447,Z1447⟩,⟨(R u46 Z2359 46),Z6561,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R Z3207 u110 110),Z7676,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),Z3545,(R u68 (R Z174 u66 66) 68),(R u68 (R Z174 u66 66) 68)⟩,⟨(R u68 Z1002 68),Z4992,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1755,Z5756,Z1755,Z1755⟩,⟨(R Z2717 u124 124),Z6921,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨Z387,Z3756,Z387,Z387⟩,⟨Z1162,(R (R Z5222 u32 32) u96 96),Z1162,Z1162⟩,⟨(R Z1974 u110 110),Z6010,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2847 117),(R Z7247 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4164 u112 112),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1336,(R (R Z5435 u32 32) u96 96),Z1336,Z1336⟩,⟨(R Z2215 u47 47),Z6358,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2977 121),Z7462,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z785 78),(R Z4487 u112 112),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1498,(R (R Z5613 u32 32) u96 96),Z1498,Z1498⟩,⟨(R (R u111 Z2450 111) u112 112),Z6622,(R (R u111 Z2450 111) u112 112),(R (R u111 Z2450 111) u112 112)⟩,⟨Z3259,Z7725,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3372,(R Z7826 u64 64),(R u65 Z26 65)⟩,⟨Z894,Z4636,Z894,Z894⟩,⟨Z1564,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1564,Z1564⟩,⟨Z2601,Z6752,Z2601,Z2601⟩⟩,⟨⟨(R Z254 u14 14),Z3593,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u117 Z1065 117),(R Z5044 u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1827 4),Z5788,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2744 117),Z6992,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z500,Z3828,Z500,Z500⟩,⟨(R Z1207 u32 32),Z5290,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2055 u39 39),Z6174,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2903,(R Z7306 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z4264 u32 32) u96 96),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1378,Z5486,Z1378,Z1378⟩,⟨Z2254,Z6454,Z2254,Z2254⟩,⟨(R u121 Z3038 121),(R Z7538 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3428,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z940,Z4907,Z940,Z940⟩,⟨Z1596,(R (R Z5649 u32 32) u96 96),Z1596,Z1596⟩,⟨Z2662,Z6794,Z2662,Z2662⟩⟩,⟨⟨Z310,Z3647,Z310,Z310⟩,⟨Z1110,(R (R Z5115 u32 32) u96 96),Z1110,Z1110⟩,⟨(R u68 Z1863 68),(R Z5829 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2761 53),Z7186,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z545,Z3863,Z545,Z545⟩,⟨(R u57 Z1242 57),(R (R Z5348 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2115 121),Z6234,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2928 57),Z7386,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z734,Z4408,Z734,Z734⟩,⟨Z1409,(R (R (R Z5518 u32 32) u96 96) u124 124),Z1409,Z1409⟩,⟨(R u46 Z2302 46),Z6526,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7642 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3495,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z970,Z4977,Z970,Z970⟩,⟨(R u65 Z1703 65),Z5685,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2683,(R Z6873 u64 64),Z2683,Z2683⟩⟩,⟨⟨(R u4 Z352 4),Z3725,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1129,Z5149,Z1129,Z1129⟩,⟨Z1924,Z5966,Z1924,Z1924⟩,⟨(R u53 Z2810 53),Z7221,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3886,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1310,Z5403,Z1310,Z1310⟩,⟨(R u74 Z2166 74),Z6309,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u121 Z2945 121),Z7435,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u111 Z750 111),(R (R Z4452 u32 32) u96 96),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨Z1471,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1471,Z1471⟩,⟨(R u46 (R Z2370 u14 14) 46),(R Z6568 u64 64),(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7691,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3550,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u68 Z1010 68),Z4997,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1763 u66 66),Z5762,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u53 Z2723 53),Z6935,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3776,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1167,(R (R Z5239 u32 32) u96 96),Z1167,Z1167⟩,⟨(R u111 (R u103 Z2005 103) 111),Z6034,(R u111 (R u103 Z2005 103) 111),(R u111 (R u103 Z2005 103) 111)⟩,⟨Z2878,Z7260,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z634 78),Z4192,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1347,(R (R Z5439 u32 32) u96 96),Z1347,Z1347⟩,⟨(R u111 Z2221 111),Z6374,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 Z2981 121),Z7468,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4508,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1507,(R (R Z5617 u32 32) u96 96),Z1507,Z1507⟩,⟨Z2472,Z6646,Z2472,Z2472⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7740 u64 64),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3323,(R Z7768 u64 64),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),Z4576,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u78 Z1532 78),(R (R (R Z5622 u32 32) u96 96) u124 124),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6672 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z212 65),Z3570,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1018,(R Z5014 u112 112),Z1018,Z1018⟩,⟨Z1789,(R Z5768 u112 112),Z1789,Z1789⟩,⟨(R u53 Z2729 53),(R Z6945 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 (R u74 Z467 74) 78),Z3793,(R u78 (R u74 Z467 74) 78),(R u78 (R u74 Z467 74) 78)⟩,⟨Z1177,(R (R Z5245 u32 32) u96 96),Z1177,Z1177⟩,⟨(R u111 (R u103 Z2011 103) 111),Z6058,(R u111 (R u103 Z2011 103) 111),(R u111 (R u103 Z2011 103) 111)⟩,⟨(R Z2885 u64 64),(R Z7277 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z651,Z4216,Z651,Z651⟩,⟨Z1366,Z5449,Z1366,Z1366⟩,⟨(R u111 Z2226 111),Z6402,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u57 Z3001 57),Z7481,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3380,(R Z7848 u64 64),(R u65 Z31 65)⟩,⟨Z903,(R Z4660 u112 112),Z903,Z903⟩,⟨Z1569,(R (R Z5638 u32 32) u96 96),Z1569,Z1569⟩,⟨Z2610,Z6767,Z2610,Z2610⟩⟩,⟨⟨(R u78 Z269 78),Z3613,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1087,(R (R Z5060 u32 32) u96 96),Z1087,Z1087⟩,⟨(R u4 Z1836 4),Z5807,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2750 117),(R Z7015 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z518,Z3835,Z518,Z518⟩,⟨Z1218,(R (R Z5314 u32 32) u96 96),Z1218,Z1218⟩,⟨(R u103 Z2066 103),Z6193,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2908,Z7335,Z2908,Z2908⟩⟩,⟨⟨Z710,Z4296,Z710,Z710⟩,⟨Z1387,(R Z5500 u124 124),Z1387,Z1387⟩,⟨Z2267,Z6486,Z2267,Z2267⟩,⟨Z3061,(R Z7577 u64 64),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3446,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z948,Z4917,Z948,Z948⟩,⟨(R Z1603 u96 96),Z5664,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2668,Z6821,Z2668,Z2668⟩⟩,⟨⟨(R u103 Z327 103),Z3689,(R u103 Z327 103),(R u103 Z327 103)⟩,⟨Z1117,(R (R Z5121 u32 32) u96 96),Z1117,Z1117⟩,⟨(R u53 Z1891 53),(R Z5841 u112 112),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2782 117),Z7191,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3874,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u121 Z1268 121),Z5355,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2125 121),Z6253,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2933 121),Z7405,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z739,(R (R Z4432 u32 32) u96 96),Z739,Z739⟩,⟨Z1422,Z5530,Z1422,Z1422⟩,⟨(R Z2346 u110 110),Z6537,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3158,Z7655,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3506,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u4 Z982 4),(R (R (R Z4984 u32 32) u96 96) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1735,Z5693,Z1735,Z1735⟩,⟨Z2699,Z6905,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z367 68),Z3733,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1151,(R Z5173 u112 112),Z1151,Z1151⟩,⟨Z1954,Z5986,Z1954,Z1954⟩,⟨(R u117 Z2834 117),Z7232,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z615,Z4104,Z615,Z615⟩,⟨(R u74 Z1317 74),(R Z5409 u124 124),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R u74 Z2182 74),Z6326,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R u57 Z2950 57),Z7444,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z767,(R (R Z4464 u32 32) u96 96),Z767,Z767⟩,⟨Z1479,(R (R Z5596 u32 32) u96 96),Z1479,Z1479⟩,⟨(R u111 (R u103 Z2441 103) 111),Z6582,(R u111 (R u103 Z2441 103) 111),(R u111 (R u103 Z2441 103) 111)⟩,⟨(R u111 Z3243 111),Z7703,(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3341,(R Z7796 u64 64),(R u1 Z13 1)⟩,⟨Z879,Z4600,Z879,Z879⟩,⟨(R u78 Z1536 78),(R (R Z5626 u32 32) u96 96),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6710 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z219 65),Z3582,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u53 Z1038 53),Z5023,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z1803 103),Z5775,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2736 53),Z6971,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u74 Z476 74),Z3800,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨Z1181,(R Z5251 u112 112),Z1181,Z1181⟩,⟨(R u111 (R u103 Z2018 103) 111),Z6074,(R u111 (R u103 Z2018 103) 111),(R u111 (R u103 Z2018 103) 111)⟩,⟨Z2893,(R Z7286 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u78 (R u74 Z683 74) 78),Z4232,(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨Z1370,Z5471,Z1370,Z1370⟩,⟨(R u111 Z2233 111),Z6422,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 Z3011 57),Z7507,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3386,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z914 u66 66),Z4680,(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1573,(R (R Z5642 u32 32) u96 96),Z1573,Z1573⟩,⟨Z2634,Z6781,Z2634,Z2634⟩⟩,⟨⟨Z289,Z3635,Z289,Z289⟩,⟨Z1098,Z5078,Z1098,Z1098⟩,⟨(R u68 Z1851 68),(R Z5814 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2754 53),(R Z7036 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z531,Z3841,Z531,Z531⟩,⟨(R Z1230 u96 96),(R (R Z5340 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2083,Z6210,Z2083,Z2083⟩,⟨(R u57 Z2914 57),(R Z7352 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z717,Z4352,Z717,Z717⟩,⟨Z1391,(R (R Z5511 u32 32) u96 96),Z1391,Z1391⟩,⟨(R (R Z2289 u112 112) u124 124),Z6497,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨(R Z3073 u64 64),Z7595,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3470,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z958,(R (R Z4939 u32 32) u96 96),Z958,Z958⟩,⟨(R u1 Z1663 1),(R Z5669 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2674,Z6831,Z2674,Z2674⟩⟩,⟨⟨(R u4 Z339 4),Z3696,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1122,(R (R Z5125 u32 32) u96 96),Z1122,Z1122⟩,⟨(R u117 Z1905 117),Z5855,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2786 117),Z7197,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3879,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u121 Z1277 121),(R Z5360 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2136,Z6270,Z2136,Z2136⟩,⟨(R u121 Z2938 121),Z7423,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z743,(R (R Z4440 u32 32) u96 96),Z743,Z743⟩,⟨(R Z1444 u124 124),Z5564,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u46 Z2353 46),Z6545,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨Z3199,(R Z7666 u64 64),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3531,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u4 Z989 4),(R (R (R Z4988 u32 32) u96 96) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1744,Z5700,Z1744,Z1744⟩,⟨(R Z2714 u124 124),(R Z6916 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u68 Z377 68),Z3741,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1158,(R (R Z5195 u32 32) u96 96),Z1158,Z1158⟩,⟨(R Z1971 u110 110),Z5998,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7242,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4139 u32 32) u96 96),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u74 Z1328 74),(R (R Z5431 u32 32) u96 96),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R Z2210 u47 47),(R Z6348 u64 64),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2954 57),Z7459,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),Z4476,(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨Z1495,(R (R (R Z5610 u32 32) u96 96) u112 112),Z1495,Z1495⟩,⟨(R u111 (R u103 Z2445 103) 111),Z6602,(R u111 (R u103 Z2445 103) 111),(R u111 (R u103 Z2445 103) 111)⟩,⟨(R u111 Z3247 111),Z7710,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3355,(R Z7817 u64 64),(R u1 Z18 1)⟩,⟨Z888,(R Z4624 u112 112),Z888,Z888⟩,⟨(R u78 Z1546 78),(R (R Z5630 u32 32) u96 96),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2582,Z6725,Z2582,Z2582⟩⟩,⟨⟨(R Z250 u14 14),Z3587,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u117 Z1059 117),(R Z5040 u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1818,Z5781,Z1818,Z1818⟩,⟨(R u117 Z2740 117),Z6983,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 (R u74 Z485 74) 78),Z3823,(R u78 (R u74 Z485 74) 78),(R u78 (R u74 Z485 74) 78)⟩,⟨Z1195,Z5275,Z1195,Z1195⟩,⟨Z2030,(R Z6098 u64 64),Z2030,Z2030⟩,⟨Z2899,Z7298,Z2899,Z2899⟩⟩,⟨⟨(R u78 (R u74 Z690 74) 78),Z4260,(R u78 (R u74 Z690 74) 78),(R u78 (R u74 Z690 74) 78)⟩,⟨Z1375,(R Z5478 u124 124),Z1375,Z1375⟩,⟨Z2243,(R Z6446 u64 64),Z2243,Z2243⟩,⟨(R u57 Z3015 57),Z7520,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3424,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z928,Z4716,Z928,Z928⟩,⟨Z1593,(R (R Z5646 u32 32) u96 96),Z1593,Z1593⟩,⟨Z2649,Z6787,Z2649,Z2649⟩⟩,⟨⟨(R Z304 u39 39),Z3642,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1104,(R (R Z5102 u32 32) u96 96),Z1104,Z1104⟩,⟨(R u68 Z1859 68),Z5823,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2758 53),Z7179,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z541,Z3860,Z541,Z541⟩,⟨(R Z1234 u96 96),(R (R (R Z5345 u32 32) u96 96) u112 112),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u57 Z2100 57),(R Z6229 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2922 57),Z7368,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z731 u47 47),Z4384,(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1398,(R (R Z5515 u32 32) u96 96),Z1398,Z1398⟩,⟨(R (R Z2293 u112 112) u124 124),Z6510,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7626 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3488,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z967,(R (R Z4953 u32 32) u96 96),Z967,Z967⟩,⟨(R u65 Z1692 65),Z5681,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2679,(R Z6847 u64 64),Z2679,Z2679⟩⟩,⟨⟨(R u4 Z346 4),Z3718,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1126,Z5132,Z1126,Z1126⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5914,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2806,Z7213,Z2806,Z2806⟩⟩,⟨⟨(R u74 (R u68 Z586 68) 74),Z3883,(R u74 (R u68 Z586 68) 74),(R u74 (R u68 Z586 68) 74)⟩,⟨Z1288,(R Z5387 u124 124),Z1288,Z1288⟩,⟨(R u46 Z2147 46),Z6298,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2942 121),Z7429,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u111 Z747 111),(R (R Z4447 u32 32) u96 96),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨Z1450,(R (R Z5588 u32 32) u96 96),Z1450,Z1450⟩,⟨(R u46 Z2360 46),Z6562,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R Z3208 u110 110),(R Z7677 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨Z175,Z3546,Z175,Z175⟩,⟨(R u68 Z1004 68),Z4994,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1760 u66 66),(R Z5758 u124 124),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R Z2718 u124 124),Z6923,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u1 Z398 1),Z3762,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1163,(R (R Z5235 u32 32) u96 96),Z1163,Z1163⟩,⟨(R Z1975 u110 110),Z6022,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7256 u64 64),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u78 Z631 78),Z4168,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1341,(R (R (R Z5436 u32 32) u96 96) u112 112),Z1341,Z1341⟩,⟨(R u111 Z2216 111),Z6361,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u121 Z2978 121),Z7463,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u78 Z786 78),(R Z4488 u112 112),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1499,(R (R (R Z5614 u32 32) u96 96) u124 124),Z1499,Z1499⟩,⟨(R u46 Z2465 46),(R Z6626 u64 64),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3292,(R Z7726 u64 64),Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3373,(R Z7832 u64 64),(R u65 Z27 65)⟩,⟨Z895,(R Z4640 u124 124),Z895,Z895⟩,⟨Z1565,(R (R (R Z5634 u32 32) u96 96) u112 112),Z1565,Z1565⟩,⟨Z2602,Z6753,Z2602,Z2602⟩⟩,⟨⟨(R u78 Z262 78),Z3594,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u117 Z1067 117),Z5045,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1828 4),Z5794,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2745 117),(R Z7000 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z512,Z3829,Z512,Z512⟩,⟨(R Z1208 u32 32),(R Z5296 u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2056,Z6178,Z2056,Z2056⟩,⟨Z2904,Z7309,Z2904,Z2904⟩⟩,⟨⟨Z705,Z4268,Z705,Z705⟩,⟨Z1379,(R Z5489 u112 112),Z1379,Z1379⟩,⟨Z2259,Z6462,Z2259,Z2259⟩,⟨(R u121 Z3039 121),Z7544,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3430,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z941,(R (R Z4908 u32 32) u96 96),Z941,Z941⟩,⟨Z1597,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1597,Z1597⟩,⟨Z2663,Z6798,Z2663,Z2663⟩⟩,⟨⟨(R u103 Z317 103),Z3649,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1113,(R (R Z5117 u32 32) u96 96),Z1113,Z1113⟩,⟨(R u68 Z1864 68),Z5830,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2762 53),(R Z7187 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z546,Z3864,Z546,Z546⟩,⟨(R u57 Z1248 57),(R (R (R Z5349 u32 32) u96 96) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2117 121),Z6238,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2929 57),(R Z7387 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u111 Z735 111),Z4416,(R u111 Z735 111),(R u111 Z735 111)⟩,⟨Z1410,(R (R Z5519 u32 32) u96 96),Z1410,Z1410⟩,⟨(R u46 Z2304 46),(R Z6529 u64 64),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7644,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3498,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z973 4),(R (R Z4979 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1706,(R Z5687 u112 112),Z1706,Z1706⟩,⟨Z2684,(R Z6877 u64 64),Z2684,Z2684⟩⟩,⟨⟨(R u4 Z353 4),Z3726,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1134,(R Z5150 u112 112),Z1134,Z1134⟩,⟨(R u46 Z1935 46),Z5970,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2817 53),(R Z7226 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3954,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1311 u10 10),Z5404,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R u74 Z2171 74),Z6310,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2946,Z7436,Z2946,Z2946⟩⟩,⟨⟨(R u111 Z751 111),(R (R Z4456 u32 32) u96 96),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨Z1472,(R (R Z5592 u32 32) u96 96),Z1472,Z1472⟩,⟨(R u46 (R Z2374 u14 14) 46),Z6570,(R u46 (R Z2374 u14 14) 46),(R u46 (R Z2374 u14 14) 46)⟩,⟨(R Z3233 u64 64),Z7695,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3563,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u68 Z1012 68),(R Z4999 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1764 u66 66),Z5763,(R Z1764 u66 66),(R Z1764 u66 66)⟩,⟨(R u53 Z2724 53),Z6937,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3778,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1169,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1169,Z1169⟩,⟨(R u103 Z2007 103),Z6042,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2880 u64 64),Z7263,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z635 78),Z4196,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1349,(R (R (R Z5440 u32 32) u96 96) u124 124),Z1349,Z1349⟩,⟨(R u111 Z2222 111),Z6378,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 Z2982 121),Z7472,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4560,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1509,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1509,Z1509⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6650 u64 64),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7747 u64 64),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3325,Z7782,(R u1 Z8 1)⟩,⟨(R u65 Z854 65),Z4584,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1533,(R (R Z5623 u32 32) u96 96),Z1533,Z1533⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6682,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z213 65),Z3574,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1023,(R Z5018 u124 124),Z1023,Z1023⟩,⟨(R Z1790 u39 39),(R Z5769 u112 112),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u53 Z2731 53),Z6948,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u74 Z470 74),Z3795,(R u74 Z470 74),(R u74 Z470 74)⟩,⟨Z1178,(R (R Z5246 u32 32) u96 96),Z1178,Z1178⟩,⟨(R u111 (R u103 Z2012 103) 111),Z6061,(R u111 (R u103 Z2012 103) 111),(R u111 (R u103 Z2012 103) 111)⟩,⟨Z2890,Z7278,Z2890,Z2890⟩⟩,⟨⟨(R u78 (R u74 Z679 74) 78),Z4220,(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨Z1367,(R Z5451 u124 124),Z1367,Z1367⟩,⟨(R u111 Z2228 111),Z6406,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u57 Z3002 57),(R Z7482 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3382,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z908,(R (R Z4664 u112 112) u124 124),Z908,Z908⟩,⟨Z1570,(R (R Z5639 u32 32) u96 96),Z1570,Z1570⟩,⟨Z2611,(R Z6778 u64 64),Z2611,Z2611⟩⟩,⟨⟨(R u78 Z274 78),Z3620,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1088,Z5073,Z1088,Z1088⟩,⟨(R u4 Z1837 4),(R Z5808 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2751 117),Z7022,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z519,Z3837,Z519,Z519⟩,⟨Z1221,(R (R Z5327 u32 32) u96 96),Z1221,Z1221⟩,⟨Z2068,Z6194,Z2068,Z2068⟩,⟨Z2909,(R Z7342 u64 64),Z2909,Z2909⟩⟩,⟨⟨Z711,Z4300,Z711,Z711⟩,⟨Z1388,Z5501,Z1388,Z1388⟩,⟨Z2268,(R Z6490 u64 64),Z2268,Z2268⟩,⟨Z3067,Z7582,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3465,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z952,Z4919,Z952,Z952⟩,⟨(R Z1604 u96 96),(R Z5665 u112 112),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2671,Z6823,Z2671,Z2671⟩⟩,⟨⟨Z328,Z3690,Z328,Z328⟩,⟨Z1119,(R (R Z5122 u32 32) u96 96),Z1119,Z1119⟩,⟨(R Z1893 u39 39),(R Z5843 u112 112),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u117 Z2783 117),Z7193,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3875,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u121 Z1270 121),(R Z5356 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2126 121),Z6254,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2934 121),Z7409,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u111 Z740 111),(R (R Z4436 u32 32) u96 96),(R u111 Z740 111),(R u111 Z740 111)⟩,⟨(R Z1441 u96 96),Z5543,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u46 Z2349 46),Z6538,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u46 Z3177 46),(R Z7659 u64 64),(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3527,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u4 Z984 4),(R (R Z4985 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1736,Z5694,Z1736,Z1736⟩,⟨Z2704,Z6906,Z2704,Z2704⟩⟩,⟨⟨(R u68 Z371 68),Z3735,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1155,(R Z5176 u112 112),Z1155,Z1155⟩,⟨Z1962,Z5989,Z1962,Z1962⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7236,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨Z619,Z4116,Z619,Z619⟩,⟨(R u74 Z1322 74),(R Z5412 u124 124),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R Z2183 u110 110),Z6330,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z2951 57),(R Z7452 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z4465 u32 32) u96 96),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1484,(R (R Z5597 u32 32) u96 96),Z1484,Z1484⟩,⟨(R u111 (R u103 Z2442 103) 111),Z6594,(R u111 (R u103 Z2442 103) 111),(R u111 (R u103 Z2442 103) 111)⟩,⟨Z3244,(R Z7704 u64 64),Z3244,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3351,Z7801,(R u1 Z14 1)⟩,⟨Z882,Z4608,Z882,Z882⟩,⟨(R u78 Z1543 78),(R (R Z5627 u32 32) u96 96),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2560,(R Z6712 u64 64),Z2560,Z2560⟩⟩,⟨⟨Z225,Z3583,Z225,Z225⟩,⟨(R u117 Z1053 117),(R Z5026 u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1805,(R Z5776 u124 124),Z1805,Z1805⟩,⟨(R u117 Z2737 117),Z6973,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 (R u74 Z478 74) 78),Z3801,(R u78 (R u74 Z478 74) 78),(R u78 (R u74 Z478 74) 78)⟩,⟨Z1182,Z5256,Z1182,Z1182⟩,⟨(R u111 (R u103 Z2021 103) 111),Z6078,(R u111 (R u103 Z2021 103) 111),(R u111 (R u103 Z2021 103) 111)⟩,⟨Z2895,(R Z7292 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u78 (R u74 Z684 74) 78),Z4236,(R u78 (R u74 Z684 74) 78),(R u78 (R u74 Z684 74) 78)⟩,⟨Z1372,(R Z5474 u112 112),Z1372,Z1372⟩,⟨(R u111 Z2234 111),Z6426,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u57 Z3012 57),Z7510,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3388,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z915 u66 66),Z4688,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1590,(R (R Z5643 u32 32) u96 96),Z1590,Z1590⟩,⟨Z2635,Z6782,Z2635,Z2635⟩⟩,⟨⟨Z295,Z3637,Z295,Z295⟩,⟨Z1099,Z5080,Z1099,Z1099⟩,⟨(R u68 Z1853 68),(R Z5817 u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2755 53),Z7173,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z535,Z3854,Z535,Z535⟩,⟨Z1231,(R (R Z5342 u32 32) u96 96),Z1231,Z1231⟩,⟨(R u57 Z2086 57),Z6213,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2918 57),(R Z7361 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z719,(R (R Z4371 u32 32) u96 96),Z719,Z719⟩,⟨Z1392,(R (R Z5512 u32 32) u96 96),Z1392,Z1392⟩,⟨(R Z2290 u112 112),Z6498,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨(R Z3074 u64 64),(R Z7596 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3471,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z961,(R Z4945 u112 112),Z961,Z961⟩,⟨(R u1 Z1666 1),Z5670,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2675,Z6833,Z2675,Z2675⟩⟩,⟨⟨(R u4 Z340 4),Z3707,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1123,(R (R Z5126 u32 32) u96 96),Z1123,Z1123⟩,⟨(R u117 Z1907 117),(R Z5860 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2787 117),Z7200,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3880,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u121 Z1279 121),Z5361,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2137 46),Z6274,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u121 Z2939 121),Z7425,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u111 Z744 111),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5570 u112 112),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u46 Z2354 46),Z6546,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R Z3205 u110 110),(R Z7672 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3534,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u4 Z990 4),(R (R Z4989 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1746,(R Z5705 u124 124),Z1746,Z1746⟩,⟨Z2715,Z6917,Z2715,Z2715⟩⟩,⟨⟨(R u68 Z378 68),Z3745,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1160,(R (R Z5209 u32 32) u96 96),Z1160,Z1160⟩,⟨(R Z1972 u110 110),Z6002,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2845 117),Z7243,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 Z627 78),(R (R Z4140 u32 32) u96 96),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u74 Z1330 74),(R (R Z5433 u32 32) u96 96),(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨(R Z2212 u47 47),Z6350,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2955 57),(R Z7460 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z783 u32 32),Z4480,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1496,(R (R Z5611 u32 32) u96 96),Z1496,Z1496⟩,⟨(R u111 Z2446 111),Z6606,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨(R u111 Z3256 111),Z7718,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3357,Z7821,(R u65 Z24 65)⟩,⟨Z891,Z4628,Z891,Z891⟩,⟨(R Z1548 u96 96),(R (R Z5631 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2585,(R Z6730 u64 64),Z2585,Z2585⟩⟩,⟨⟨Z251,Z3589,Z251,Z251⟩,⟨(R u117 Z1062 117),Z5042,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1822 4),(R Z5783 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2741 117),Z6987,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u74 (R Z490 u66 66) 74),Z3826,(R u74 (R Z490 u66 66) 74),(R u74 (R Z490 u66 66) 74)⟩,⟨Z1198,Z5283,Z1198,Z1198⟩,⟨Z2044,(R Z6100 u64 64),Z2044,Z2044⟩,⟨Z2901,Z7301,Z2901,Z2901⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4261 u32 32) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1376,Z5479,Z1376,Z1376⟩,⟨Z2245,Z6450,Z2245,Z2245⟩,⟨(R u121 Z3036 121),Z7526,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3425,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z935,(R Z4724 u124 124),Z935,Z935⟩,⟨Z1594,(R (R (R Z5647 u32 32) u96 96) u124 124),Z1594,Z1594⟩,⟨Z2660,Z6791,Z2660,Z2660⟩⟩,⟨⟨(R Z306 u39 39),Z3644,(R Z306 u39 39),(R Z306 u39 39)⟩,⟨Z1107,Z5105,Z1107,Z1107⟩,⟨(R u68 Z1860 68),(R Z5825 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2759 53),Z7182,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z543,Z3861,Z543,Z543⟩,⟨Z1235,(R (R Z5346 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u57 Z2102 57),(R Z6230 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2926 57),(R Z7369 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z732,(R Z4396 u112 112),Z732,Z732⟩,⟨Z1403,(R (R Z5516 u32 32) u96 96),Z1403,Z1403⟩,⟨(R (R Z2294 u112 112) u124 124),Z6513,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7634,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3489,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z968,(R (R Z4966 u32 32) u96 96),Z968,Z968⟩,⟨(R u65 Z1694 65),Z5682,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2680,Z6854,Z2680,Z2680⟩⟩,⟨⟨(R u4 Z347 4),Z3719,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1127,(R Z5135 u124 124),Z1127,Z1127⟩,⟨(R u117 Z1914 117),Z5954,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2807 53),Z7218,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u74 (R u68 Z587 68) 74),Z3884,(R u74 (R u68 Z587 68) 74),(R u74 (R u68 Z587 68) 74)⟩,⟨Z1290,(R Z5390 u112 112),Z1290,Z1290⟩,⟨(R Z2160 u10 10),Z6302,(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R u121 Z2943 121),Z7432,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z748,(R (R Z4448 u32 32) u96 96),Z748,Z748⟩,⟨Z1469,(R (R Z5589 u32 32) u96 96),Z1469,Z1469⟩,⟨(R u46 Z2362 46),(R Z6565 u64 64),(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R Z3209 u110 110),(R Z7681 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3547,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u68 Z1006 68),(R Z4995 u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1761 u66 66),Z5759,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u53 Z2721 53),(R Z6931 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z3763,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1164,(R (R Z5237 u32 32) u96 96),Z1164,Z1164⟩,⟨(R Z1976 u110 110),(R Z6026 u64 64),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2859,Z7257,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z632 78),Z4176,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1344,(R (R Z5437 u32 32) u96 96),Z1344,Z1344⟩,⟨Z2219,Z6362,Z2219,Z2219⟩,⟨(R u121 Z2979 121),Z7466,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z4496,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1500,(R (R Z5615 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u46 Z2467 46),Z6630,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),Z7735,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3375,Z7835,(R u65 Z28 65)⟩,⟨Z897,Z4644,Z897,Z897⟩,⟨Z1566,(R (R (R (R Z5635 u32 32) u96 96) u112 112) u124 124),Z1566,Z1566⟩,⟨Z2605,Z6755,Z2605,Z2605⟩⟩,⟨⟨(R u78 Z263 78),Z3595,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u117 Z1069 117),Z5047,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1831 4),(R Z5796 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2747 117),Z7004,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z514,Z3830,Z514,Z514⟩,⟨Z1209,Z5305,Z1209,Z1209⟩,⟨(R u103 Z2057 103),Z6182,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2905,Z7318,Z2905,Z2905⟩⟩,⟨⟨Z706,Z4276,Z706,Z706⟩,⟨Z1381,(R Z5493 u112 112),Z1381,Z1381⟩,⟨Z2261,Z6466,Z2261,Z2261⟩,⟨(R u121 Z3040 121),Z7555,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3441,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z942,Z4909,Z942,Z942⟩,⟨Z1598,(R (R (R Z5651 u32 32) u96 96) u124 124),Z1598,Z1598⟩,⟨Z2665,Z6801,Z2665,Z2665⟩⟩,⟨⟨Z321,Z3651,Z321,Z321⟩,⟨Z1114,(R (R Z5118 u32 32) u96 96),Z1114,Z1114⟩,⟨Z1871,(R Z5835 u124 124),Z1871,Z1871⟩,⟨(R u53 Z2763 53),Z7188,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3866,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u57 Z1253 57),(R (R Z5350 u32 32) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2119 121),Z6242,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2930 121),(R Z7391 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z736,(R (R Z4424 u32 32) u96 96),Z736,Z736⟩,⟨(R Z1415 u32 32),(R (R Z5520 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2321 u47 47),(R Z6530 u64 64),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7647,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3500,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u4 Z976 4),(R (R Z4981 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1712,(R Z5688 u112 112),Z1712,Z1712⟩,⟨Z2690,(R Z6883 u64 64),Z2690,Z2690⟩⟩,⟨⟨(R u68 Z361 68),Z3727,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1135,Z5155,Z1135,Z1135⟩,⟨Z1937,Z5974,Z1937,Z1937⟩,⟨(R u53 Z2819 53),Z7227,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z599,Z4052,Z599,Z599⟩,⟨(R Z1312 u10 10),(R Z5405 u124 124),(R Z1312 u10 10),(R Z1312 u10 10)⟩,⟨Z2176,Z6314,Z2176,Z2176⟩,⟨(R u57 Z2947 57),Z7438,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z752,(R (R (R Z4460 u32 32) u96 96) u124 124),Z752,Z752⟩,⟨Z1473,(R (R Z5593 u32 32) u96 96),Z1473,Z1473⟩,⟨(R u111 (R u103 Z2438 103) 111),Z6574,(R u111 (R u103 Z2438 103) 111),(R u111 (R u103 Z2438 103) 111)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7696 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3564,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u68 Z1013 68),Z5000,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1765,Z5764,Z1765,Z1765⟩,⟨(R u53 Z2725 53),Z6938,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3780,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1172,(R (R Z5241 u32 32) u96 96),Z1172,Z1172⟩,⟨(R u111 (R u103 Z2008 103) 111),Z6046,(R u111 (R u103 Z2008 103) 111),(R u111 (R u103 Z2008 103) 111)⟩,⟨(R Z2881 u64 64),(R Z7264 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z637,Z4200,Z637,Z637⟩,⟨Z1358,(R (R Z5441 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2223,Z6382,Z2223,Z2223⟩,⟨(R Z2998 u124 124),(R Z7473 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4564 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1518,(R (R Z5619 u32 32) u96 96),Z1518,Z1518⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6654,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3317,(R Z7753 u64 64),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3331,(R Z7786 u64 64),(R u1 Z11 1)⟩,⟨Z859,Z4592,Z859,Z859⟩,⟨(R u78 Z1534 78),(R (R Z5624 u32 32) u96 96),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6685 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z214 65),Z3575,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u53 Z1027 53),Z5019,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1799,(R Z5772 u112 112),Z1799,Z1799⟩,⟨(R u53 Z2732 53),Z6957,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 (R u74 Z472 74) 78),Z3797,(R u78 (R u74 Z472 74) 78),(R u78 (R u74 Z472 74) 78)⟩,⟨Z1179,Z5248,Z1179,Z1179⟩,⟨(R u103 Z2013 103),Z6062,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2891,Z7281,Z2891,Z2891⟩⟩,⟨⟨(R u78 Z680 78),Z4224,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1368,Z5452,Z1368,Z1368⟩,⟨Z2230,Z6409,Z2230,Z2230⟩,⟨(R u57 Z3003 57),(R Z7488 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3384,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z911 u66 66),(R Z4668 u112 112),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1571,(R (R (R Z5640 u32 32) u96 96) u124 124),Z1571,Z1571⟩,⟨Z2613,Z6779,Z2613,Z2613⟩⟩,⟨⟨(R Z277 u66 66),Z3632,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1090,(R (R Z5075 u32 32) u96 96),Z1090,Z1090⟩,⟨(R u4 Z1838 4),Z5809,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2752 117),(R Z7026 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z525,Z3839,Z525,Z525⟩,⟨Z1224,(R Z5333 u112 112),Z1224,Z1224⟩,⟨Z2072,Z6202,Z2072,Z2072⟩,⟨Z2910,Z7344,Z2910,Z2910⟩⟩,⟨⟨Z713,Z4312,Z713,Z713⟩,⟨Z1389,Z5508,Z1389,Z1389⟩,⟨Z2270,(R Z6492 u64 64),Z2270,Z2270⟩,⟨Z3068,Z7586,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3467,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z954,(R (R Z4924 u32 32) u96 96),Z954,Z954⟩,⟨Z1605,Z5666,Z1605,Z1605⟩,⟨Z2672,Z6824,Z2672,Z2672⟩⟩,⟨⟨Z334,Z3691,Z334,Z334⟩,⟨Z1120,(R (R Z5123 u32 32) u96 96),Z1120,Z1120⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5845 u112 112),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2784 117),Z7194,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3876,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u121 Z1274 121),Z5357,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2128 121),Z6262,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2936 121),Z7412,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u111 Z741 111),(R (R Z4437 u32 32) u96 96),(R u111 Z741 111),(R u111 Z741 111)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5547,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u46 Z2350 46),Z6541,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u46 Z3178 46),Z7661,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3528,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u4 Z986 4),(R (R Z4986 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1738,Z5698,Z1738,Z1738⟩,⟨Z2705,Z6908,Z2705,Z2705⟩⟩,⟨⟨(R u68 Z372 68),Z3737,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1156,Z5183,Z1156,Z1156⟩,⟨Z1963,Z5990,Z1963,Z1963⟩,⟨(R u117 Z2836 117),(R Z7237 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z620 u14 14),Z4124,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1325,(R (R Z5418 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2189,Z6342,Z2189,Z2189⟩,⟨(R u57 Z2952 57),Z7455,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4467 u32 32) u96 96),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1485,(R (R Z5608 u32 32) u96 96),Z1485,Z1485⟩,⟨(R u111 Z2443 111),(R Z6597 u64 64),(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨(R u111 Z3245 111),Z7706,(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3352,Z7806,(R u1 Z15 1)⟩,⟨Z885,(R Z4609 u124 124),Z885,Z885⟩,⟨Z1544,(R (R Z5628 u32 32) u96 96),Z1544,Z1544⟩,⟨Z2576,Z6716,Z2576,Z2576⟩⟩,⟨⟨Z228,Z3585,Z228,Z228⟩,⟨(R u117 Z1056 117),(R Z5029 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u103 Z1808 103),Z5779,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u117 Z2738 117),Z6976,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 (R u74 Z479 74) 78),Z3803,(R u78 (R u74 Z479 74) 78),(R u78 (R u74 Z479 74) 78)⟩,⟨Z1186,Z5269,Z1186,Z1186⟩,⟨(R u111 (R u103 Z2023 103) 111),Z6082,(R u111 (R u103 Z2023 103) 111),(R u111 (R u103 Z2023 103) 111)⟩,⟨Z2897,Z7293,Z2897,Z2897⟩⟩,⟨⟨(R u78 Z686 78),Z4240,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1373,Z5475,Z1373,Z1373⟩,⟨Z2239,Z6430,Z2239,Z2239⟩,⟨(R u57 Z3013 57),(R Z7511 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3390,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z916 u66 66),Z4704,(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1591,(R (R (R Z5644 u32 32) u96 96) u124 124),Z1591,Z1591⟩,⟨Z2646,Z6785,Z2646,Z2646⟩⟩,⟨⟨Z302,Z3639,Z302,Z302⟩,⟨Z1101,(R Z5081 u112 112),Z1101,Z1101⟩,⟨(R u68 Z1854 68),(R Z5818 u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2756 53),Z7176,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z538,Z3858,Z538,Z538⟩,⟨(R Z1232 u96 96),(R (R Z5343 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u57 Z2089 57),Z6214,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2920 57),Z7364,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z722,(R (R Z4372 u32 32) u96 96),Z722,Z722⟩,⟨Z1393,(R (R Z5513 u32 32) u96 96),Z1393,Z1393⟩,⟨(R (R Z2291 u112 112) u124 124),Z6502,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨(R Z3075 u64 64),Z7599,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3472,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z964,Z4948,Z964,Z964⟩,⟨(R u1 Z1672 1),Z5678,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2677,(R Z6838 u64 64),Z2677,Z2677⟩⟩,⟨⟨(R u4 Z341 4),Z3710,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1124,Z5130,Z1124,Z1124⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5866 u124 124),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2788 117),(R Z7201 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3881,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u121 Z1280 121),Z5373,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2138,Z6286,Z2138,Z2138⟩,⟨(R u121 Z2940 121),Z7426,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z745,(R (R (R Z4443 u32 32) u96 96) u112 112),Z745,Z745⟩,⟨(R (R Z1446 u96 96) u124 124),Z5575,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u46 Z2356 46),Z6549,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3206,Z7673,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3540,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z999 68),(R (R Z4990 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1749,Z5755,Z1749,Z1749⟩,⟨(R Z2716 u124 124),Z6920,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u68 Z379 68),Z3746,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1161,Z5220,Z1161,Z1161⟩,⟨Z1973,Z6006,Z1973,Z1973⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7246,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u78 Z628 78),Z4152,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u74 Z1331 74),(R (R Z5434 u32 32) u96 96),(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R Z2214 u47 47),Z6354,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z2956 57),Z7461,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4484,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1497,(R (R Z5612 u32 32) u96 96),Z1497,Z1497⟩,⟨(R u111 (R u103 Z2447 103) 111),Z6610,(R u111 (R u103 Z2447 103) 111),(R u111 (R u103 Z2447 103) 111)⟩,⟨(R u111 Z3257 111),Z7721,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3359,(R Z7822 u64 64),(R u65 Z25 65)⟩,⟨Z892,Z4632,Z892,Z892⟩,⟨Z1553,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1553,Z1553⟩,⟨Z2598,Z6749,Z2598,Z2598⟩⟩,⟨⟨(R Z253 u14 14),Z3591,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u117 Z1064 117),Z5043,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1825 4),(R Z5786 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2742 117),(R Z6991 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z493,Z3827,Z493,Z493⟩,⟨(R Z1203 u32 32),(R Z5285 u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2052 u39 39),Z6170,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2902,Z7302,Z2902,Z2902⟩⟩,⟨⟨(R u78 (R u74 Z695 74) 78),(R (R Z4263 u32 32) u96 96),(R u78 (R u74 Z695 74) 78),(R u78 (R u74 Z695 74) 78)⟩,⟨Z1377,Z5483,Z1377,Z1377⟩,⟨Z2248,Z6453,Z2248,Z2248⟩,⟨(R u121 Z3037 121),(R Z7530 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3427,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z938,Z4905,Z938,Z938⟩,⟨Z1595,(R (R Z5648 u32 32) u96 96),Z1595,Z1595⟩,⟨Z2661,(R Z6792 u64 64),Z2661,Z2661⟩⟩,⟨⟨(R Z307 u39 39),Z3645,(R Z307 u39 39),(R Z307 u39 39)⟩,⟨Z1108,(R Z5108 u112 112),Z1108,Z1108⟩,⟨(R u68 Z1862 68),Z5826,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2760 53),Z7183,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z544,Z3862,Z544,Z544⟩,⟨(R u57 Z1239 57),(R (R Z5347 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2112 121),(R Z6232 u64 64),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2927 57),Z7375,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z733,Z4400,Z733,Z733⟩,⟨Z1404,(R (R Z5517 u32 32) u96 96),Z1404,Z1404⟩,⟨Z2295,Z6514,Z2295,Z2295⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7641,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3491,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z969,(R Z4972 u112 112),Z969,Z969⟩,⟨(R u65 Z1700 65),(R Z5684 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2681,(R Z6862 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u4 Z351 4),Z3722,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1128,Z5136,Z1128,Z1128⟩,⟨(R u117 Z1917 117),Z5962,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2808 53),Z7220,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3885,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1299,(R Z5401 u112 112),Z1299,Z1299⟩,⟨Z2164,Z6306,Z2164,Z2164⟩,⟨(R u121 Z2944 121),(R Z7433 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u111 Z749 111),(R (R Z4449 u32 32) u96 96),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨Z1470,(R (R Z5590 u32 32) u96 96),Z1470,Z1470⟩,⟨(R u46 Z2365 46),(R Z6566 u64 64),(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3211,(R Z7687 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3548,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u68 Z1008 68),Z4996,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1762 u66 66),(R Z5761 u112 112),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u53 Z2722 53),Z6934,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z3775,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1165,(R (R Z5238 u32 32) u96 96),Z1165,Z1165⟩,⟨(R u103 Z2004 103),(R Z6028 u64 64),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2866,Z7259,Z2866,Z2866⟩⟩,⟨⟨(R u78 Z633 78),Z4184,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1346,(R (R Z5438 u32 32) u96 96),Z1346,Z1346⟩,⟨(R u111 Z2220 111),Z6370,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 Z2980 121),(R Z7467 u64 64),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z811,Z4500,Z811,Z811⟩,⟨Z1505,(R (R Z5616 u32 32) u96 96),Z1505,Z1505⟩,⟨(R u46 Z2469 46),Z6634,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨(R (R Z3314 u96 96) u112 112),Z7736,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3376,(R Z7836 u64 64),(R u65 Z29 65)⟩,⟨Z899,(R Z4652 u112 112),Z899,Z899⟩,⟨Z1567,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1567,Z1567⟩,⟨Z2607,Z6762,Z2607,Z2607⟩⟩,⟨⟨Z264,Z3596,Z264,Z264⟩,⟨Z1070,(R Z5048 u124 124),Z1070,Z1070⟩,⟨(R u4 Z1833 4),Z5802,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2748 117),(R Z7008 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z515,Z3832,Z515,Z515⟩,⟨Z1211,Z5308,Z1211,Z1211⟩,⟨(R u103 Z2059 103),Z6186,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2906,Z7332,Z2906,Z2906⟩⟩,⟨⟨Z707,Z4284,Z707,Z707⟩,⟨Z1384,Z5494,Z1384,Z1384⟩,⟨Z2264,Z6470,Z2264,Z2264⟩,⟨(R u121 Z3041 121),Z7567,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3443,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z943,Z4913,Z943,Z943⟩,⟨(R Z1601 u96 96),(R (R Z5652 u32 32) u96 96),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2666,Z6804,Z2666,Z2666⟩⟩,⟨⟨(R u103 Z322 103),Z3661,(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1115,(R (R Z5119 u32 32) u96 96),Z1115,Z1115⟩,⟨(R u53 Z1879 53),(R Z5838 u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2780 117),Z7189,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3868,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u57 Z1254 57),(R (R Z5351 u32 32) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2121 121),Z6246,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2931 121),(R Z7397 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z737,(R (R Z4429 u32 32) u96 96),Z737,Z737⟩,⟨Z1418,Z5522,Z1418,Z1418⟩,⟨(R u111 Z2334 111),(R Z6532 u64 64),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7650,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3501,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u4 Z978 4),(R (R Z4982 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1729,(R Z5689 u112 112),Z1729,Z1729⟩,⟨Z2693,Z6901,Z2693,Z2693⟩⟩,⟨⟨(R u68 Z365 68),Z3729,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1137,(R Z5165 u112 112),Z1137,Z1137⟩,⟨(R u46 Z1939 46),Z5978,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2821 53),Z7229,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z611,(R (R Z4072 u32 32) u96 96),Z611,Z611⟩,⟨(R Z1313 u10 10),Z5406,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R u74 Z2177 74),Z6318,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u57 Z2948 57),Z7442,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z758,(R (R Z4461 u32 32) u96 96),Z758,Z758⟩,⟨Z1474,(R (R Z5594 u32 32) u96 96),Z1474,Z1474⟩,⟨(R u111 Z2439 111),Z6578,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7699,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3566,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u68 Z1015 68),Z5012,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1787 u39 39),(R Z5765 u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u53 Z2726 53),Z6940,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3787,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1174,(R (R Z5242 u32 32) u96 96),Z1174,Z1174⟩,⟨(R u103 Z2009 103),Z6050,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2883 u64 64),Z7270,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z639,(R (R Z4204 u32 32) u96 96),Z639,Z639⟩,⟨Z1363,(R (R Z5442 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2224,Z6394,Z2224,Z2224⟩,⟨Z2999,Z7477,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z845 65),Z4568,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5620 u32 32) u96 96),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6666,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3319,(R Z7758 u64 64),Z3319,Z3319⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36769 ok36769)
