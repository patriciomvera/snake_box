import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s21235 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8265123224305089069100) (lf 90117) (lf 90117)) (node (lf 8781442908838841073806) (lf 1022424878290599968) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9224371956933029609626) (lf 122058542137406) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1148555360443678910)) (node (node (lf 9887797105876965343236) (lf 1080990361923141684) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12819243169) (lf 1022439175163199568) (lf 12819243169) (lf 12819243169)) (lf 1013431976714764448) (lf 3244369)) (node (node (lf 120409073868939) (lf 138553498501216) (lf 120409073868939) (lf 120409073868939)) (node (lf 14698520779) (lf 107761669537806) (lf 14698520779) (lf 14698520779)) (lf 2056363) (lf 981879285692973100)) (node (node (lf 10847144904496058220550) (lf 1022425976460066828) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 16175079633) (lf 10737909792) (lf 16175079633) (lf 16175079633)) (lf 111830139851395718072385586) (lf 17046683655))) (node (node (node (lf 1597579) (lf 117659421818926) (lf 1597579) (lf 1597579)) (node (lf 1080961229026328720) (lf 1022431475628900388) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16980386013) (lf 122060555403356) (lf 16980386013) (lf 16980386013)) (lf 3195149)) (node (node (lf 2214731789) (lf 9371909862027747311674) (lf 2214731789) (lf 2214731789)) (node (lf 125907840311491) (lf 14899175518) (lf 125907840311491) (lf 125907840311491)) (lf 107598678076771388835266596) (lf 3473761)) (node (node (lf 120956615032972) (lf 139654889193596) (lf 120956615032972) (lf 120956615032972)) (node (lf 114912724082829) (lf 7969687076654419230742) (lf 114912724082829) (lf 114912724082829)) (lf 16175177933) (lf 1135002772669693998)) (node (node (lf 3959808043) (lf 1022438071222370318) (lf 3959808043) (lf 3959808043)) (node (lf 981902380672499858) (lf 122056528871456) (lf 981902380672499858) (lf 981902380672499858)) (lf 8389599349) (lf 1035951068658057312))) (node (node (node (lf 581639) (lf 1135002771931463726) (lf 581639) (lf 581639)) (node (lf 34638710399003) (lf 1022431476434206768) (lf 34638710399003) (lf 34638710399003)) (lf 15101321431) (lf 3260709)) (node (node (lf 1204243) (lf 126457528238156) (lf 1204243) (lf 1204243)) (node (lf 15503777987) (lf 120955675049996) (lf 15503777987) (lf 15503777987)) (lf 1908841) (lf 3441009)) (node (node (lf 6375563279) (lf 9298185953719744233562) (lf 6375563279) (lf 6375563279)) (node (lf 8707854107422429315212) (lf 8191210135125922136086) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17114734831) (lf 1135009369605242938)) (node (node (lf 33538393350157) (lf 1022401787874983958) (lf 33538393350157) (lf 33538393350157)) (node (lf 8191327264458147414166) (lf 107763951239216) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2089207) (lf 6862972516317008347180))) (node (node (node (lf 1006739467) (lf 15301640244) (lf 1006739467) (lf 1006739467)) (node (lf 1564735) (lf 1022439173955239998) (lf 1564735) (lf 1564735)) (lf 53332555735073) (lf 3350935)) (node (node (lf 1677910037) (lf 126458199326806) (lf 1677910037) (lf 1677910037)) (node (lf 14027399367) (lf 7010483402019495477262) (lf 14027399367) (lf 14027399367)) (lf 909387) (lf 3441021)) (node (node (lf 8338730055520019054755) (lf 1144039658134372452) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1071978771065159822) (lf 999883785980313626) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 132507191877809) (lf 15033475168)) (node (node (lf 1433647) (lf 1022408385213284378) (lf 1433647) (lf 1433647)) (node (lf 123159866687688) (lf 972891874627551292) (lf 123159866687688) (lf 123159866687688)) (lf 14020088513050675347548) (lf 9371783753541599313964)))) (node (node (node (node (lf 548875) (lf 9371927868729675431980) (lf 548875) (lf 548875)) (node (lf 1450033) (lf 1022438072430329888) (lf 1450033) (lf 1450033)) (node (lf 53332555817037) (lf 127556503011396) (lf 53332555817037) (lf 53332555817037)) (lf 3227907)) (node (node (lf 11611021453) (lf 1144052852273938484) (lf 11611021453) (lf 11611021453)) (node (lf 5570617411) (lf 1022438076188426328) (lf 5570617411) (lf 5570617411)) (lf 827491) (lf 3490135)) (node (node (lf 14832378011) (lf 15301804132) (lf 14832378011) (lf 14832378011)) (node (lf 1663115) (lf 118756785979406) (lf 1663115) (lf 1663115)) (lf 7584194661) (lf 1080958477495304236)) (node (node (lf 15503515811) (lf 15234859020) (lf 15503515811) (lf 15503515811)) (node (lf 132506252353737) (lf 8191210140623480274976) (lf 132506252353737) (lf 132506252353737)) (lf 2007219) (lf 1035945571099918422))) (node (node (node (lf 7158066364012550996100) (lf 131953073193006) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466515) (lf 1022413883576811558) (lf 1466515) (lf 1466515)) (lf 53332690034775) (lf 3162383)) (node (node (lf 5436088337) (lf 9298140900131284402234) (lf 5436088337) (lf 5436088337)) (node (lf 1026930679425286276) (lf 7674485122781442850828) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 9003074085041039229124) (lf 3391845)) (node (node (lf 4228128795) (lf 9371927891819419615318) (lf 4228128795) (lf 4228128795)) (node (lf 130306155323589) (lf 720658407778156566) (lf 130306155323589) (lf 130306155323589)) (lf 15906676909) (lf 1105972)) (node (node (lf 12550774955) (lf 1022399588717477908) (lf 12550774955) (lf 12550774955)) (node (lf 52232775720983) (lf 855774093315112996) (lf 52232775720983) (lf 52232775720983)) (lf 8389566517) (lf 1035953267681312868))) (node (node (node (lf 1630343) (lf 963872580610506804) (lf 1630343) (lf 1630343)) (node (lf 94905178115550791936065562) (lf 1044959919931719728) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 17114587355) (lf 3522861)) (node (node (lf 5570256915) (lf 139651667968076) (lf 5570256915) (lf 5570256915)) (node (lf 1646665) (lf 5903633721598635327502) (lf 1646665) (lf 1646665)) (lf 66528037642341) (lf 3391859)) (node (node (lf 6375858199) (lf 9371981937213971415130) (lf 6375858199) (lf 6375858199)) (node (lf 14966988999) (lf 118757322850326) (lf 14966988999) (lf 14966988999)) (lf 16040911023) (lf 13691314252)) (node (node (lf 90673421238057828838834188) (lf 1022413882503069718) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 9076798001593970114710) (lf 118759067680816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 13872496543863466164312) (lf 11543150636))) (node (node (node (lf 9597722763) (lf 17046683700) (lf 9597722763) (lf 9597722763)) (node (lf 8523341871) (lf 1022425980218163268) (lf 8523341871) (lf 8523341871)) (lf 12986944728738600452128) (lf 3227973)) (node (node (lf 5972893717) (lf 139652339056726) (lf 5972893717) (lf 5972893717)) (node (lf 14564270277) (lf 8191075022739054264334) (lf 14564270277) (lf 14564270277)) (lf 1958125) (lf 3359103)) (node (node (lf 55528894308389) (lf 1144040757646000230) (lf 55528894308389) (lf 55528894308389)) (node (lf 53331750395977) (lf 104463939911706) (lf 53331750395977) (lf 53331750395977)) (lf 1085498367919587504) (lf 15301927012)) (node (node (lf 34637904994319) (lf 1022425977399590938) (lf 34637904994319) (lf 34637904994319)) (node (lf 52233044189211) (lf 990910671452045372) (lf 52233044189211) (lf 52233044189211)) (lf 114852565098911132447113276) (lf 8855355984270085161004)))) (node (node (node (node (lf 1138821) (lf 1144008871808794668) (lf 1138821) (lf 1138821)) (node (lf 11216124826914660876304) (lf 15235022880) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709890977997) (lf 8191327260602071187536) (lf 123709890977997) (lf 123709890977997)) (lf 3383707)) (node (node (lf 1171471) (lf 119859250413626) (lf 1171471) (lf 1171471)) (node (lf 14161584323) (lf 1022439175968505948) (lf 14161584323) (lf 14161584323)) (lf 1892579) (lf 3359067)) (node (node (lf 10805747853) (lf 15436021862) (lf 10805747853) (lf 10805747853)) (node (lf 42336231399437) (lf 127552879132686) (lf 42336231399437) (lf 42336231399437)) (lf 8389501029) (lf 1144008872278605868)) (node (node (lf 3288670247) (lf 1022405085873045518) (lf 3288670247) (lf 3288670247)) (node (lf 6107586627) (lf 8117504229121800667168) (lf 6107586627) (lf 6107586627)) (lf 2023603) (lf 1026940570868416602))) (node (node (node (lf 565253) (lf 8855419035764380090414) (lf 565253) (lf 565253)) (node (lf 11363716799950764785700) (lf 1022425978204897318) (lf 11363716799950764785700) (lf 11363716799950764785700)) (lf 6510338135) (lf 3277077)) (node (node (lf 11879456911) (lf 9372026955618059157562) (lf 11879456911) (lf 11879456911)) (node (lf 12027664485213765386246) (lf 87970325725196) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 9003074083391570215076) (lf 3408231)) (node (node (lf 6375612439) (lf 9298194958719975735382) (lf 6375612439) (lf 6375612439)) (node (lf 130306155323533) (lf 8191075027137100775446) (lf 130306155323533) (lf 130306155323533)) (lf 1957999) (lf 8926462004)) (node (node (lf 11745452171) (lf 1022413882368851988) (lf 11745452171) (lf 11745452171)) (node (lf 103367511432038939215151126) (lf 8191327236412815376420) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2023543) (lf 125353386246244))) (node (node (node (lf 598057) (lf 1080966172666970164) (lf 598057) (lf 598057)) (node (lf 1126004372998078618) (lf 124807857881148) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 53332690051161) (lf 3309873)) (node (node (lf 14161207443) (lf 8486529206778466173004) (lf 14161207443) (lf 14161207443)) (node (lf 7047028807) (lf 8191029986742780477454) (lf 7047028807) (lf 7047028807)) (lf 131957033582820) (lf 3408249)) (node (node (lf 1319057) (lf 1135026961187274842) (lf 1319057) (lf 1319057)) (node (lf 16040730767) (lf 720660606801412122) (lf 16040730767) (lf 16040730767)) (lf 1974385) (lf 1080976069815566412)) (node (node (lf 130304007577741) (lf 1022435872735952918) (lf 130304007577741) (lf 130304007577741)) (node (lf 53332287348761) (lf 882809985133166652) (lf 53332287348761) (lf 53332287348761)) (lf 1040507) (lf 1135001672419278892))) (node (node (node (lf 10403045515) (lf 1080983764853276724) (lf 10403045515) (lf 10403045515)) (node (lf 1564847) (lf 1022431477910601798) (lf 1564847) (lf 1564847)) (lf 123710025212065) (lf 3211591)) (node (node (lf 6107389979) (lf 131956025983066) (lf 6107389979) (lf 6107389979)) (node (lf 15638143177) (lf 96766553096206) (lf 15638143177) (lf 15638143177)) (lf 1941675) (lf 3473791)) (node (node (lf 1026915284114751620) (lf 1022399588180606988) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12396644407632368042000) (lf 120956614574106) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1085497268139327664) (lf 16107233392)) (node (node (lf 97318524510351) (lf 1130525562596212762) (lf 97318524510351) (lf 97318524510351)) (node (lf 104576584825608357357895706) (lf 14898937916) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 139105000063196) (lf 123156845821996)))) (node (node (node (node (lf 1335431) (lf 8043618181331607306286) (lf 1335431) (lf 1335431)) (node (lf 11879686289) (lf 124805576097828) (lf 11879686289) (lf 11879686289)) (node (lf 14832853197) (lf 122059750096976) (lf 14832853197) (lf 14832853197)) (lf 3260681)) (node (node (lf 1140973581) (lf 131953878499386) (lf 1140973581) (lf 1140973581)) (node (lf 11953832472922519257092) (lf 16846127196) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 59930430971941) (lf 3539291)) (node (node (lf 87971266199692) (lf 138554572243056) (lf 87971266199692) (lf 87971266199692)) (node (lf 51132458639373) (lf 120956211920916) (lf 51132458639373) (lf 51132458639373)) (lf 8389500973) (lf 11678048302)) (node (node (lf 7046832169) (lf 124804099702798) (lf 7046832169) (lf 7046832169)) (node (lf 14430134467) (lf 8191327234213792120864) (lf 14430134467) (lf 14430134467)) (lf 1859763) (lf 1135026961791287386))) (node (node (node (lf 1613957) (lf 9298185929530488422446) (lf 1613957) (lf 1613957)) (node (lf 1368215) (lf 1044959919260631078) (lf 1368215) (lf 1368215)) (lf 8523604059) (lf 3211553)) (node (node (lf 14026940557) (lf 117661435084876) (lf 14026940557) (lf 14026940557)) (node (lf 118210990497987) (lf 9395732492) (lf 118210990497987) (lf 118210990497987)) (lf 108203214782563847118798886) (lf 3457387)) (node (node (lf 1812127759) (lf 9298167939321234718810) (lf 1812127759) (lf 1812127759)) (node (lf 8707854109071898132676) (lf 999881586957058070) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8523735143) (lf 918836587625283642)) (node (node (lf 1417261) (lf 1022435872601735188) (lf 1417261) (lf 1417261)) (node (lf 119311441649815) (lf 104464745218086) (lf 119311441649815) (lf 119311441649815)) (lf 8523800679) (lf 1135033558995271782))) (node (node (node (lf 1187973) (lf 1026932871938015284) (lf 1187973) (lf 1187973)) (node (lf 33539064504365) (lf 127558583386172) (lf 33539064504365) (lf 33539064504365)) (lf 53332690018337) (lf 3391803)) (node (node (lf 10000416900) (lf 9372081008709192351820) (lf 10000416900) (lf 10000416900)) (node (lf 5973352521) (lf 7969687072256372719630) (lf 5973352521) (lf 5973352521)) (lf 131957033566408) (lf 3219847)) (node (node (lf 11208532131) (lf 8855464099248444571744) (lf 11208532131) (lf 11208532131)) (node (lf 16040845455) (lf 8191075029336124031002) (lf 16040845455) (lf 16040845455)) (lf 13577312605488510992432) (lf 14362386518)) (node (node (lf 8707655931444491223180) (lf 15234940950) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709622509769) (lf 12751192124) (lf 123709622509769) (lf 123709622509769)) (lf 2089211) (lf 8043618180232095678508))) (node (node (node (lf 13624369291) (lf 1035953265466703924) (lf 13624369291) (lf 13624369291)) (node (lf 17114325179) (lf 1044959921408114758) (lf 17114325179) (lf 17114325179)) (lf 123709890961617) (lf 3342663)) (node (node (lf 14698111123) (lf 125359358771296) (lf 14698111123) (lf 14698111123)) (node (lf 6107521091) (lf 7969849201842958352398) (lf 6107521091) (lf 6107521091)) (lf 1958059) (lf 918828890909671468)) (node (node (lf 1368103) (lf 1022408384273760268) (lf 1368103) (lf 1368103)) (node (lf 15101206733) (lf 936836688792485920) (lf 15101206733) (lf 15101206733)) (lf 974931) (lf 16912523388)) (node (node (lf 105015105904783) (lf 1022408385615937568) (lf 105015105904783) (lf 105015105904783)) (node (lf 122610245066907) (lf 114361960628286) (lf 122610245066907) (lf 122610245066907)) (lf 14093884496544902398014) (lf 11543707692))))) (node (node (node (node (node (lf 90119) (lf 8855419034664868462636) (lf 90119) (lf 90119)) (node (lf 8781505959783715651726) (lf 1022425977802244128) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9224362949183415074970) (lf 114362363281476) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 1148555360443547838)) (node (node (lf 9887797121270329483268) (lf 126451891093556) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1450145) (lf 1044959922079203408) (lf 1450145) (lf 1450145)) (lf 1013431976714698912) (lf 3260753)) (node (node (lf 981886983751221386) (lf 139653010145376) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13758980235) (lf 108861181181966) (lf 13758980235) (lf 13758980235)) (lf 1663147) (lf 981879285827190828)) (node (node (lf 10847144907794660253702) (lf 1022431474018287628) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 16174948497) (lf 7674701306558673305632) (lf 16174948497) (lf 16174948497)) (lf 2023669) (lf 17046757502))) (node (node (node (lf 1335443) (lf 119858445107246) (lf 1335443) (lf 1335443)) (node (lf 3959857203) (lf 1022435873675477028) (lf 3959857203) (lf 3959857203)) (node (lf 16980353229) (lf 127558113624156) (lf 16980353229) (lf 16980353229)) (lf 3244301)) (node (node (lf 3288473613) (lf 8412697184591615311930) (lf 3288473613) (lf 3288473613)) (node (lf 125907840344261) (lf 16846143582) (lf 125907840344261) (lf 125907840344261)) (lf 134705812644005) (lf 3490145)) (node (node (lf 120957017686156) (lf 8265123247394833252438) (lf 120957017686156) (lf 120957017686156)) (node (lf 112713566560397) (lf 8117261029244364079126) (lf 112713566560397) (lf 112713566560397)) (lf 16175177901) (lf 102263507337268)) (node (node (lf 3959775243) (lf 1022439170734014478) (lf 3959775243) (lf 3959775243)) (node (lf 1761367) (lf 127554087092256) (lf 1761367) (lf 1761367)) (lf 8121131109) (lf 1135030260326170720))) (node (node (node (lf 1171591) (lf 9372080992216517935150) (lf 1171591) (lf 1171591)) (node (lf 94905178124558541550665770) (lf 1022435874480783408) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 17114603743) (lf 3162407)) (node (node (lf 1543675923) (lf 131955086458956) (lf 1543675923) (lf 1543675923)) (node (lf 127008023044291) (lf 122055186694156) (lf 127008023044291) (lf 127008023044291)) (lf 62129454243941) (lf 3457393)) (node (node (lf 6375858203) (lf 9371972930014716657754) (lf 6375858203) (lf 6375858203)) (node (lf 8707854109071898083468) (lf 104463671476246) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1974511) (lf 13690830853)) (node (node (lf 33538124849165) (lf 1022405086409916438) (lf 33538124849165) (lf 33538124849165)) (node (lf 9076798002144061571222) (lf 8117459201921619902512) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16577781975) (lf 95669054717996))) (node (node (node (lf 1812045835) (lf 16107044916) (lf 1812045835) (lf 1812045835)) (node (lf 4228341807) (lf 1130525565012131902) (lf 4228341807) (lf 4228341807)) (lf 53332287299617) (lf 3547567)) (node (node (lf 2214797335) (lf 131955757547606) (lf 2214797335) (lf 2214797335)) (node (lf 14564270279) (lf 7674566188674247294990) (lf 14564270279) (lf 14564270279)) (lf 909355) (lf 3473789)) (node (node (lf 1351717) (lf 9372081021903331885156) (lf 1351717) (lf 1351717)) (node (lf 1071978771065127054) (lf 10335256602) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 132507057660081) (lf 15033171975)) (node (node (lf 26941189349391) (lf 1022413882771505178) (lf 26941189349391) (lf 26941189349391)) (node (lf 15034163400) (lf 990906273405468732) (lf 15034163400) (lf 15034163400)) (lf 14020088513050675347516) (lf 112161729380396)))) (node (node (node (node (lf 286739) (lf 9298167914032467279916) (lf 286739) (lf 286739)) (node (lf 62125695688749) (lf 1022439171941974048) (lf 62125695688749) (lf 62125695688749)) (node (lf 68725987057755) (lf 120959567364166) (lf 68725987057755) (lf 68725987057755)) (lf 3326211)) (node (node (lf 13758505101) (lf 112162668904506) (lf 13758505101) (lf 13758505101)) (node (lf 97322144410151951708749891) (lf 1022439175700070488) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 843875) (lf 3178841)) (node (node (lf 10403094669) (lf 138553766936676) (lf 10403094669) (lf 10403094669)) (node (lf 14698504387) (lf 8191345238716696985614) (lf 14698504387) (lf 14698504387)) (lf 8389533805) (lf 1080958477629521964)) (node (node (lf 15503581351) (lf 1022398488803180558) (lf 15503581351) (lf 15503581351)) (node (lf 132506252353681) (lf 104464342564896) (lf 132506252353681) (lf 132506252353681)) (lf 2056439) (lf 1080981567373705302))) (node (node (node (lf 106501) (lf 11677925422) (lf 106501) (lf 106501)) (node (lf 12550824099) (lf 124805710315558) (lf 12550824099) (lf 12550824099)) (lf 69825498701915) (lf 3178773)) (node (node (lf 5436219409) (lf 9371927876426256826426) (lf 5436219409) (lf 5436219409)) (node (lf 1026932878448541828) (lf 78074720927756) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 9003074085041039229092) (lf 3424613)) (node (node (lf 6375612443) (lf 9298167937122211463254) (lf 6375612443) (lf 6375612443)) (node (lf 114912724033677) (lf 7010483406417541988374) (lf 114912724033677) (lf 114912724033677)) (lf 16980484301) (lf 119855693643828)) (node (node (lf 11611234443) (lf 1022405086275698708) (lf 11611234443) (lf 11611234443)) (node (lf 48934106488855) (lf 990882084149493796) (lf 48934106488855) (lf 48934106488855)) (lf 7852564533) (lf 1080989263820882020))) (node (node (node (lf 204817) (lf 981886979388424244) (lf 204817) (lf 204817)) (node (lf 94905178124557991190806554) (lf 15235153968) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 17114587351) (lf 3457327)) (node (node (lf 10134659219) (lf 8486466156383682871372) (lf 10134659219) (lf 10134659219)) (node (lf 4899528773) (lf 675618013457858574) (lf 4899528773) (lf 4899528773)) (lf 132506789404901) (lf 3424627)) (node (node (lf 6375858191) (lf 1080983765390327898) (lf 6375858191) (lf 6375858191)) (node (lf 14027382927) (lf 8191345243114743496726) (lf 14027382927) (lf 14027382927)) (lf 2089199) (lf 981896878013235276)) (node (node (lf 97318390292621) (lf 124804636573718) (lf 97318390292621) (lf 97318390292621)) (node (lf 1777753) (lf 120958090969136) (lf 1777753) (lf 1777753)) (lf 1693419988264583272) (lf 963864884029063212))) (node (node (node (lf 10403029131) (lf 1144031961552699444) (lf 10403029131) (lf 10403029131)) (node (lf 1564859) (lf 1022431477776384068) (lf 1564859) (lf 1564859)) (lf 12986944728738332016672) (lf 3260741)) (node (node (lf 5972959257) (lf 123159932829786) (lf 5972959257) (lf 5972959257)) (node (lf 15638012101) (lf 87970459942926) (lf 15638012101) (lf 15638012101)) (lf 1941731) (lf 3383707)) (node (node (lf 55528894341157) (lf 1135039055815180400) (lf 55528894341157) (lf 55528894341157)) (node (lf 62128917192781) (lf 114359544709146) (lf 62128917192781) (lf 62128917192781)) (lf 8892402629997261095088) (lf 15436128358)) (node (node (lf 34637770711055) (lf 1022431474957811738) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232909905947) (lf 999917870841004092) (lf 52232909905947) (lf 52232909905947)) (lf 1139548161054703836) (lf 9298077842039919706156)))) (node (node (node (node (lf 1204357) (lf 9372080991117006307372) (lf 1204357) (lf 1204357)) (node (lf 11879702701) (lf 16845635616) (lf 11879702701) (lf 11879702701)) (node (lf 139103322218715) (lf 118761215164496) (lf 139103322218715) (lf 139103322218715)) (lf 3178761)) (node (node (lf 9961448974183116652550) (lf 123157785346106) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8338874188302428700867) (lf 1044959922884509788) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1859779) (lf 3391835)) (node (node (lf 14832378005) (lf 138553901154406) (lf 14832378005) (lf 14832378005)) (node (lf 51132727140421) (lf 96766955749396) (lf 51132727140421) (lf 51132727140421)) (lf 7315693645) (lf 1144008871808172039)) (node (node (lf 7046766631) (lf 1022407284896333838) (lf 7046766631) (lf 7046766631)) (node (lf 6107586579) (lf 8191291205416773091360) (lf 6107586579) (lf 6107586579)) (lf 2056403) (lf 1035947770123173978))) (node (node (node (lf 1155205) (lf 981880384332185646) (lf 1155205) (lf 1155205)) (node (lf 1466519) (lf 1022431475763118118) (lf 1466519) (lf 1466519)) (lf 8523620447) (lf 3326229)) (node (node (lf 14026940559) (lf 1135009369001230394) (lf 14026940559) (lf 14026940559)) (node (lf 12027736542807803314182) (lf 7010501415318493364236) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 65427989127239) (lf 3424615)) (node (node (lf 4228128783) (lf 9371981935014948159574) (lf 4228128783) (lf 4228128783)) (node (lf 121509793800333) (lf 87970996813846) (lf 121509793800333) (lf 121509793800333)) (lf 7584211047) (lf 138547391594548)) (node (node (lf 12550758563) (lf 1022421578950361108) (lf 12550758563) (lf 12550758563)) (node (lf 119311441748119) (lf 122056797306916) (lf 119311441748119) (lf 119311441748119)) (lf 8523817079) (lf 1135032459349426276))) (node (node (node (lf 79791760605869320014184452) (lf 1135009369000722484) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1126004372998013082) (lf 124808529051708) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 53332690051153) (lf 3424565)) (node (node (lf 7748434236364146507923) (lf 8855464088253328293964) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5436416069) (lf 82472901722126) (lf 5436416069) (lf 5436416069)) (lf 1080992019110461640) (lf 3424633)) (node (node (lf 1843361) (lf 1144034160576233562) (lf 1843361) (lf 1843361)) (node (lf 14966939847) (lf 7010483408616565243930) (lf 14966939847) (lf 14966939847)) (lf 62129856913457) (lf 112159112495180)) (node (node (lf 130303739076749) (lf 1022438071759241238) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526963769369) (lf 972881979022753852) (lf 66526963769369) (lf 66526963769369)) (lf 1007707) (lf 1144008871808237612))) (node (node (node (lf 11476787339) (lf 119854821228596) (lf 11476787339) (lf 11476787339)) (node (lf 2089151) (lf 1022435875957178438) (lf 2089151) (lf 2089151)) (lf 123710025179345) (lf 3227975)) (node (node (lf 50031738707987) (lf 14630715482) (lf 50031738707987) (lf 50031738707987)) (node (lf 8560262142083443769540) (lf 855761998687207438) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1958115) (lf 3506559)) (node (node (lf 125355399856260) (lf 1022401787203895308) (lf 125355399856260) (lf 125355399856260)) (node (lf 12396716473473078722576) (lf 122056126218266) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 974965) (lf 1089656)) (node (node (lf 97318524477583) (lf 1044959918455324698) (lf 97318524477583) (lf 97318524477583)) (node (lf 104576584816600607743361050) (lf 15570108476) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 2089087) (lf 125355869110316)))) (node (node (node (node (lf 1597575) (lf 8855274920576303972398) (lf 1597575) (lf 1597575)) (node (lf 16174686381) (lf 1022421580024102948) (lf 16174686381) (lf 16174686381)) (node (lf 16980353243) (lf 8191345279398627213400) (lf 16980353243) (lf 16980353243)) (lf 3293449)) (node (node (lf 2214731791) (lf 12483231802) (lf 2214731791) (lf 2214731791)) (node (lf 97926681079912863791333380) (lf 1044959923018727518) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 57731139018789) (lf 3318163)) (node (node (lf 990879889287708812) (lf 139654083887216) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 100344827939109294114947140) (lf 122055723565076) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7315497005) (lf 981880385338818606)) (node (node (lf 1400875) (lf 1022425976594284558) (lf 1400875) (lf 1400875)) (node (lf 14430134419) (lf 118757993938976) (lf 14430134419) (lf 14430134419)) (lf 1728691) (lf 1135026961925505114))) (node (node (node (lf 122887) (lf 9298194936729743179822) (lf 122887) (lf 122887)) (node (lf 2023575) (lf 15235072038) (lf 2023575) (lf 2023575)) (lf 8523604055) (lf 3244321)) (node (node (lf 14027071633) (lf 119860458373196) (lf 14027071633) (lf 14027071633)) (node (lf 14430052551) (lf 104463000387596) (lf 14430052551) (lf 14430052551)) (lf 9076870068535266394310) (lf 3285391)) (node (node (lf 4228079639) (lf 9371954915616207143002) (lf 4228079639) (lf 4228079639)) (node (lf 8117504253868195217548) (lf 10066821142) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7449927727) (lf 12483338298)) (node (node (lf 26941055131661) (lf 1022439171136667668) (lf 26941055131661) (lf 26941055131661)) (node (lf 122609976631447) (lf 120957419880486) (lf 122609976631447) (lf 122609976631447)) (lf 8523800663) (lf 1135039056553410672))) (node (node (node (lf 1646725) (lf 14362001460) (lf 1646725) (lf 1646725)) (node (lf 68723570860085) (lf 1859644) (lf 68723570860085) (lf 68723570860085)) (lf 53332689952801) (lf 3473723)) (node (node (lf 10256777027746147745798) (lf 119861129461846) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 7047094345) (lf 8191048001141289992206) (lf 7047094345) (lf 7047094345)) (lf 909421) (lf 3375485)) (node (node (lf 11476967587) (lf 8855473106447699329120) (lf 11476967587) (lf 11476967587)) (node (lf 1071978771065159878) (lf 87971265249306) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 13577312605488510795824) (lf 14362402902)) (node (node (lf 1062946280693907596) (lf 1022405086678351898) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123159866687688) (lf 13153894460) (lf 123159866687688) (lf 123159866687688)) (lf 2056411) (lf 8855274919476792344620))) (node (node (node (lf 1155085) (lf 1080989262411497524) (lf 1155085) (lf 1155085)) (node (lf 17114325167) (lf 15235334214) (lf 17114325167) (lf 17114325167)) (lf 123709890961569) (lf 3375437)) (node (node (lf 12550627467) (lf 126458870415456) (lf 12550627467) (lf 12550627467)) (node (lf 6107521035) (lf 8117423154432903200782) (lf 6107521035) (lf 6107521035)) (lf 1859787) (lf 11543814188)) (node (node (lf 56628003266595) (lf 1022413881831981068) (lf 56628003266595) (lf 56628003266595)) (node (lf 16174948557) (lf 972865486348320800) (lf 16174948557) (lf 16174948557)) (lf 974899) (lf 16912539772)) (node (node (lf 105015105872015) (lf 1022413883174158368) (lf 105015105872015) (lf 105015105872015)) (node (lf 122610245001371) (lf 8117540274411494113342) (lf 122610245001371) (lf 122610245001371)) (lf 14093884496544365527102) (lf 138550008840236))))) (node (node (node (node (node (lf 548871) (lf 981879284820557868) (lf 548871) (lf 548871)) (node (lf 8781505959783715618958) (lf 1022431475360464928) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9224371956382669815962) (lf 120959433146436) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1148555359906676926)) (node (node (lf 11610988683) (lf 1144040757645852724) (lf 11610988683) (lf 11610988683)) (node (lf 12752126112) (lf 15235416144) (lf 12752126112) (lf 12752126112)) (lf 1013431976446263456) (lf 3342673)) (node (node (lf 10805797013) (lf 126459138850916) (lf 10805797013) (lf 10805797013)) (node (lf 1663171) (lf 8117504219226196017166) (lf 1663171) (lf 1663171)) (lf 9224444023323630321834) (lf 1008900883457245228)) (node (node (lf 11745419427) (lf 1022439170599796748) (lf 11745419427) (lf 11745419427)) (node (lf 132505178579145) (lf 7969849211738563002400) (lf 132505178579145) (lf 132505178579145)) (lf 2007267) (lf 981902375571374166))) (node (node (node (lf 1597587) (lf 123156980039726) (lf 1597587) (lf 1597587)) (node (lf 1532083) (lf 1044959919126413348) (lf 1532083) (lf 1532083)) (node (lf 1135030266232520908) (lf 127558247841886) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3260685)) (node (node (lf 5435957261) (lf 8855419042361449857082) (lf 5435957261) (lf 5435957261)) (node (lf 918844288368394372) (lf 15571116136) (lf 918844288368394372) (lf 918844288368394372)) (lf 128108474179749) (lf 3514795)) (node (node (lf 2214813719) (lf 981902374564741206) (lf 2214813719) (lf 2214813719)) (node (lf 121509793849485) (lf 8191048005539336503318) (lf 121509793849485) (lf 121509793849485)) (lf 16980484325) (lf 112159112134708)) (node (node (lf 11745468587) (lf 1044959917650018318) (lf 11745468587) (lf 11745468587)) (node (lf 48934106587207) (lf 7010555471708161441828) (lf 48934106587207) (lf 48934106587207)) (lf 8121131061) (lf 1135030260460388448))) (node (node (node (lf 1237127) (lf 918836583665713204) (lf 1237127) (lf 1237127)) (node (lf 94905178124558541550665754) (lf 1022438073504071728) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14967070935) (lf 3309863)) (node (node (lf 1812111379) (lf 13691191372) (lf 1812111379) (lf 1812111379)) (node (lf 15503909063) (lf 81373390077966) (lf 15503909063) (lf 15503909063)) (lf 66527500755045) (lf 3482023)) (node (node (lf 4228046863) (lf 1035947769116541018) (lf 4228046863) (lf 4228046863)) (node (lf 14966989003) (lf 8117504223624242528278) (lf 14966989003) (lf 14966989003)) (lf 16175194287) (lf 13691297868)) (node (node (lf 90673421238059478307651620) (lf 1022407285433204758) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 9076770979996205891734) (lf 108863462883376) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2023655) (lf 9297942734051098345516))) (node (node (node (lf 2885787659) (lf 983092) (lf 2885787659) (lf 2885787659)) (node (lf 69823216705583) (lf 1044959920871243838) (lf 69823216705583) (lf 69823216705583)) (lf 12986944728738600517712) (lf 3359043)) (node (node (lf 5972893719) (lf 14362280022) (lf 5972893719) (lf 5972893719)) (node (lf 15638012103) (lf 7969714093854136991758) (lf 15638012103) (lf 15638012103)) (lf 614443) (lf 3506557)) (node (node (lf 55528894275619) (lf 9298240003512342544486) (lf 55528894275619) (lf 55528894275619)) (node (lf 1071978770662473870) (lf 7969849208440028119066) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 132506789224625) (lf 15033491552)) (node (node (lf 34637904994343) (lf 1022421579353014298) (lf 34637904994343) (lf 34637904994343)) (node (lf 1794139) (lf 999913472794427452) (lf 1794139) (lf 1794139)) (lf 14020088513050675216444) (lf 8043699245025388494892)))) (node (node (node (node (lf 548883) (lf 9298194935630231552044) (lf 548883) (lf 548883)) (node (lf 11215841098488869093392) (lf 1130525562998865952) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 68725718605901) (lf 122059079008326) (lf 68725718605901) (lf 68725718605901)) (lf 3416479)) (node (node (lf 13758734477) (lf 8412634134196832010298) (lf 13758734477) (lf 13758734477)) (node (lf 13356277955) (lf 1044959922616074328) (lf 13356277955) (lf 13356277955)) (lf 811075) (lf 3211609)) (node (node (lf 14832328853) (lf 139653278580836) (lf 14832328853) (lf 14832328853)) (node (lf 14698504331) (lf 120955809267726) (lf 14698504331) (lf 14698504331)) (lf 7584194637) (lf 1135001673023848492)) (node (node (lf 1035923583015338118) (lf 1022399588314824718) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8855446076609772716176) (lf 107762877497376) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 2023651) (lf 1008926172224684122))) (node (node (node (lf 172037) (lf 138550143057966) (lf 172037) (lf 172037)) (node (lf 12550824083) (lf 1022421580158320678) (lf 12550824083) (lf 12550824083)) (lf 6510338139) (lf 3195157)) (node (node (lf 9731956877) (lf 9298185936127558189114) (lf 9731956877) (lf 9731956877)) (node (lf 1026932878649892996) (lf 666609714691473420) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 8707908163813707907236) (lf 3457381)) (node (node (lf 2214780943) (lf 9371954913417183887446) (lf 2214780943) (lf 2214780943)) (node (lf 130306960662733) (lf 7969714098252183502870) (lf 130306960662733) (lf 130306960662733)) (lf 16980484269) (lf 123154228576308)) (node (node (lf 11745452195) (lf 1022407285298987028) (lf 11745452195) (lf 11745452195)) (node (lf 65427317907527) (lf 11006345252) (lf 65427317907527) (lf 65427317907527)) (lf 16980549861) (lf 1080989262411497479))) (node (node (node (lf 335889) (lf 1008908577555300404) (lf 335889) (lf 335889)) (node (lf 105015911211163) (lf 16845766704) (lf 105015911211163) (lf 105015911211163)) (lf 1144037465621479638) (lf 3211569)) (node (node (lf 10403094675) (lf 9371927886321861476428) (lf 10403094675) (lf 10403094675)) (node (lf 5436416071) (lf 7010438366023221690382) (lf 5436416071) (lf 5436416071)) (lf 132506789404873) (lf 3252619)) (node (node (lf 1318945) (lf 9298239996915272777818) (lf 1318945) (lf 1318945)) (node (lf 16040845521) (lf 120956346138646) (lf 16040845521) (lf 16040845521)) (lf 17114718383) (lf 1008918475777507404)) (node (node (lf 95119232770189) (lf 1022425977131155478) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332287348809) (lf 122057602613296) (lf 53332287348809) (lf 53332287348809)) (lf 1693419988264583256) (lf 981879282806980652))) (node (node (node (lf 11476770955) (lf 1026940568519524404) (lf 11476770955) (lf 11476770955)) (node (lf 12819325103) (lf 1044959921273897028) (lf 12819325103) (lf 12819325103)) (lf 123710025212121) (lf 3342661)) (node (node (lf 1269787) (lf 125358956118106) (lf 1269787) (lf 1269787)) (node (lf 14564335817) (lf 90169483231246) (lf 14564335817) (lf 14564335817)) (lf 2056429) (lf 3408255)) (node (node (lf 88253503491431971867082756) (lf 9372081028500401651824) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 62127843418129) (lf 118757591285786) (lf 62127843418129) (lf 62127843418129)) (lf 1085498367919390896) (lf 15436144742)) (node (node (lf 91277957943850287122169894) (lf 1022438072027676698) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 104576584825608357357961290) (lf 14496235580) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 139105000128748) (lf 117659287601196)))) (node (node (node (node (lf 1138823) (lf 837765192095268910) (lf 1138823) (lf 1138823)) (node (lf 132503030849709) (lf 1022408385884373028) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101305051) (lf 8191345275000580702288) (lf 15101305051) (lf 15101305051)) (lf 3211529)) (node (node (lf 783705509597364358) (lf 125356808634426) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1613893) (lf 14764761180) (lf 1613893) (lf 1613893)) (lf 1859747) (lf 3473755)) (node (node (lf 14832377997) (lf 139653412798566) (lf 14832377997) (lf 14832377997)) (node (lf 44535388872717) (lf 999880487445430292) (lf 44535388872717) (lf 44535388872717)) (lf 7315693613) (lf 918829990421299246)) (node (node (lf 3288670245) (lf 1022408384407977998) (lf 3288670245) (lf 3288670245)) (node (lf 12470404365078690807826) (lf 114359947362336) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 2056371) (lf 1080983766396960858))) (node (node (node (lf 1220741) (lf 9298140893534214635566) (lf 1220741) (lf 1220741)) (node (lf 1564839) (lf 1022435873809694758) (lf 1564839) (lf 1564839)) (lf 69825364451415) (lf 3162391)) (node (node (lf 10805715085) (lf 1144016568390189114) (lf 10805715085) (lf 10805715085)) (node (lf 98531217821732469624815622) (lf 90169349013516) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 57731273252903) (lf 3359083)) (node (node (lf 6375612431) (lf 1135024762164019286) (lf 6375612431) (lf 6375612431)) (node (lf 130305886822541) (lf 96767089967126) (lf 130305886822541) (lf 130305886822541)) (lf 8523751535) (lf 139646903238708)) (node (node (lf 12550758539) (lf 1022425976996937748) (lf 12550758539) (lf 12550758539)) (node (lf 122610110881991) (lf 96768163708966) (lf 122610110881991) (lf 122610110881991)) (lf 8121147495) (lf 1135032459483644004))) (node (node (node (lf 1187975) (lf 1144016568389681204) (lf 1187975) (lf 1187975)) (node (lf 1126002723126591642) (lf 124809065988156) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 53332690051105) (lf 3473717)) (node (node (lf 1243006692703223812) (lf 1026932873280389196) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 5973286981) (lf 5903651735997144842254) (lf 5973286981) (lf 5973286981)) (lf 128108541542600) (lf 3449251)) (node (node (lf 15100813457) (lf 9372081016405773746266) (lf 15100813457) (lf 15100813457)) (node (lf 14966939791) (lf 7969714100451206758426) (lf 14966939791) (lf 14966939791)) (lf 62129454063665) (lf 1135019265209892940)) (node (node (lf 792728653582860428) (lf 1022439171270885398) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12691792317210438467608) (lf 999903577189630012) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 1007675) (lf 102266124582956))) (node (node (node (lf 13624270987) (lf 1135026961187029044) (lf 13624270987) (lf 13624270987)) (node (lf 17114325167) (lf 1022438074980466758) (lf 17114325167) (lf 17114325167)) (lf 123710025179297) (lf 3260743)) (node (node (lf 50031738707979) (lf 138553095848026) (lf 50031738707979) (lf 50031738707979)) (node (lf 1663051) (lf 999877188910546958) (lf 1663051) (lf 1663051)) (lf 2056431) (lf 3539327)) (node (node (lf 1026915284114751620) (lf 1022405085738827788) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 101553901350691461164236816) (lf 96767761055776) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 958547) (lf 983047)) (node (node (lf 105015240155279) (lf 15234973722) (lf 105015240155279) (lf 105015240155279)) (node (lf 104576584825607806998102042) (lf 7969930293024530235454) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 14093884496544902529118) (lf 126455380754476)))) (node (node (node (node (lf 1204363) (lf 9297996778346138517550) (lf 1204363) (lf 1204363)) (node (lf 132503030833297) (lf 1022424878559035428) (lf 132503030833297) (lf 132503030833297)) (node (lf 139103322218701) (lf 120960775323736) (lf 139103322218701) (lf 139103322218701)) (lf 3326217)) (node (node (lf 3288473615) (lf 138550948364346) (lf 3288473615) (lf 3288473615)) (node (lf 11953940559313576148996) (lf 14898978910) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 107598678076773038304280644) (lf 3375457)) (node (node (lf 120957017735316) (lf 16912449656) (lf 120957017735316) (lf 120957017735316)) (node (lf 100344827939109294114947084) (lf 5903651740395191353366) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16175177957) (lf 1035923580867362862)) (node (node (lf 3154485291) (lf 1022431474152505358) (lf 3154485291) (lf 3154485291)) (node (lf 14698569923) (lf 8191345248612301635616) (lf 14698569923) (lf 14698569923)) (lf 9224480056518695862450) (lf 1026943869269082208))) (node (node (node (lf 188423) (lf 9298239972726016966702) (lf 188423) (lf 188423)) (node (lf 1107989973884518550) (lf 124806381404208) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 123710025195735) (lf 3277089)) (node (node (lf 14027202705) (lf 123158993305676) (lf 14027202705) (lf 14027202705)) (node (lf 15503794375) (lf 107761535320076) (lf 15503794375) (lf 15503794375)) (lf 9076870068535266394278) (lf 3375473)) (node (node (lf 6375563287) (lf 8855464095949909688410) (lf 6375563287) (lf 6375563287)) (node (lf 8707800064226900869260) (lf 7969849206241004863510) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8523735087) (lf 12483354682)) (node (node (lf 33538393350181) (lf 1044959918052671508) (lf 33538393350181) (lf 33538393350181)) (node (lf 122609976533143) (lf 11811651632) (lf 122609976533143) (lf 122609976533143)) (lf 17114783975) (lf 138547391594616))) (node (node (node (lf 1646737) (lf 14630469684) (lf 1646737) (lf 1646737)) (node (lf 68723570860077) (lf 2056252) (lf 68723570860077) (lf 68723570860077)) (lf 53332555800657) (lf 3506491)) (node (node (lf 14429642899) (lf 123159664394326) (lf 14429642899) (lf 14429642899)) (node (lf 7047159881) (lf 84671925010446) (lf 7047159881) (lf 7047159881)) (lf 893003) (lf 3391869)) (node (node (lf 12013838499) (lf 9372081019704308629600) (lf 12013838499) (lf 12013838499)) (node (lf 999913480043151502) (lf 96767358402586) (lf 999913480043151502) (lf 999913480043151502)) (lf 13577312605488242360368) (lf 14630821978)) (node (node (lf 1062944631225090188) (lf 1130491477735243802) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15034163414) (lf 999907975236206652) (lf 15034163414) (lf 15034163414)) (lf 2056379) (lf 837764096744439852))) (node (node (node (lf 42334217707533) (lf 125352379449396) (lf 42334217707533) (lf 42334217707533)) (node (lf 1564849) (lf 1022435876628267088) (lf 1564849) (lf 1564849)) (lf 123709890896033) (lf 3457357)) (node (node (lf 14698111115) (lf 131956428636256) (lf 14698111115) (lf 14698111115)) (node (lf 1679563) (lf 8191210130727875624974) (lf 1679563) (lf 1679563)) (lf 1859755) (lf 11543830572)) (node (node (lf 10846892702916925472774) (lf 124803965485068) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14027432081) (lf 990879885126238240) (lf 14027432081) (lf 14027432081)) (lf 811091) (lf 17046683653)) (node (node (lf 7010555477762724118670) (lf 124805307662368) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9224371956933029675210) (lf 118760007204926) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 115457101795695841518534718) (lf 139649520484396))))) (node (node (node (node (node (lf 155659) (lf 9298140892434703007788) (lf 155659) (lf 155659)) (node (lf 8781505959233624260750) (lf 1022435873407041568) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1810525) (lf 122058944790596) (lf 1810525) (lf 1810525)) (lf 9408965512754617893054)) (node (node (lf 13758472331) (lf 131949449314356) (lf 13758472331) (lf 13758472331)) (node (lf 4765294659) (lf 16846028880) (lf 4765294659) (lf 4765294659)) (lf 1013430876934635680) (lf 3342675)) (node (node (lf 10805797005) (lf 131956697071716) (lf 10805797005) (lf 10805797005)) (node (lf 1794251) (lf 114358739402766) (lf 1794251) (lf 1794251)) (lf 1941613) (lf 1026915281966759980)) (node (node (lf 127005338427555) (lf 1044959917515800588) (lf 127005338427555) (lf 127005338427555)) (node (lf 132506252353741) (lf 8117423164328507850784) (lf 132506252353741) (lf 132506252353741)) (lf 2007251) (lf 1035945570965700694))) (node (node (node (lf 1597603) (lf 125356003328046) (lf 1597603) (lf 1597603)) (node (lf 1466531) (lf 15235055652) (lf 1466531) (lf 1466531)) (lf 1826911) (lf 3326221)) (node (node (lf 3288604689) (lf 981886981401952314) (lf 3288604689) (lf 3288604689)) (node (lf 8412634141899923931268) (lf 5903597691702104670220) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 134705543946405) (lf 3375461)) (node (node (lf 2214813711) (lf 9298140915524447191126) (lf 2214813711) (lf 2214813711)) (node (lf 121510062301381) (lf 84672461881366) (lf 121510062301381) (lf 121510062301381)) (lf 15906676941) (lf 1089588)) (node (node (lf 11611234467) (lf 15234875406) (lf 11611234467) (lf 11611234467)) (node (lf 52232775721031) (lf 96768029491236) (lf 52232775721031) (lf 52232775721031)) (lf 8389566565) (lf 1035953267547095140))) (node (node (node (lf 1368199) (lf 12482723892) (lf 1368199) (lf 1368199)) (node (lf 94905178124558541550600218) (lf 1022439173015715888) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 140202699612375) (lf 3457325)) (node (node (lf 1812127763) (lf 138552156323916) (lf 1812127763) (lf 1812127763)) (node (lf 8486466154191170060422) (lf 5682272792713718054926) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 66528037642343) (lf 3359091)) (node (node (lf 6375530511) (lf 9298194960918998990938) (lf 6375530511) (lf 6375530511)) (node (lf 14027415695) (lf 114359276273686) (lf 14027415695) (lf 14027415695)) (lf 1958119) (lf 13690830855)) (node (node (lf 90673421184014633310388236) (lf 1022408384944848918) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 9076798002144061472918) (lf 114361021104176) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2023639) (lf 837764092583641132))) (node (node (node (lf 5033271307) (lf 16912449588) (lf 5033271307) (lf 5033271307)) (node (lf 8523341883) (lf 16845881406) (lf 8523341883) (lf 8523341883)) (lf 12986944728738600517664) (lf 3195205)) (node (node (lf 2214797333) (lf 138552827412566) (lf 2214797333) (lf 2214797333)) (node (lf 14027399365) (lf 8117288046444081840142) (lf 14027399365) (lf 14027399365)) (lf 109412288176133264657432618) (lf 3539325)) (node (node (lf 55528357437477) (lf 1135033558257041510) (lf 55528357437477) (lf 55528357437477)) (node (lf 1712209) (lf 8191210137324945391642) (lf 1712209) (lf 1712209)) (lf 1085498367919587536) (lf 15301910628)) (node (node (lf 26941189316623) (lf 1130507970409906202) (lf 26941189316623) (lf 26941189316623)) (node (lf 52233044189267) (lf 13959299132) (lf 52233044189267) (lf 52233044189267)) (lf 14020088513050138345532) (lf 8265060173910305767468)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135001672419835948) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11216124826914795094032) (lf 1044959918857977888) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 68725987057741) (lf 8117540284307098763344) (lf 68725987057741) (lf 68725987057741)) (lf 3514795)) (node (node (lf 7527046280383705464964) (lf 117660227125306) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 13624713411) (lf 15235481688) (lf 13624713411) (lf 13624713411)) (lf 1876195) (lf 3277145)) (node (node (lf 14832328845) (lf 131956831289446) (lf 14832328845) (lf 14832328845)) (node (lf 1679437) (lf 122055320911886) (lf 1679437) (lf 1679437)) (lf 7584194605) (lf 1135001673158066220)) (node (node (lf 2751782949) (lf 1022401787338113038) (lf 2751782949) (lf 2751782949)) (node (lf 6107619411) (lf 7969930276531855818784) (lf 6107619411) (lf 6107619411)) (lf 2023635) (lf 1008926172358901850))) (node (node (node (lf 303109) (lf 139649654702126) (lf 303109) (lf 303109)) (node (lf 33538661720085) (lf 1022424878693253158) (lf 33538661720085) (lf 33538661720085)) (lf 69825498701911) (lf 3227925)) (node (node (lf 10805715087) (lf 9298239979323086733370) (lf 10805715087) (lf 10805715087)) (node (lf 1630279) (lf 7674566187574735667212) (lf 1630279) (lf 1630279)) (lf 9003056068993060733092) (lf 3506533)) (node (node (lf 4228128791) (lf 8486529212276024311894) (lf 4228128791) (lf 4228128791)) (node (lf 121510062301325) (lf 8117288050842128351254) (lf 121510062301325) (lf 121510062301325)) (lf 15906480301) (lf 131950321729588)) (node (node (lf 12550791339) (lf 1022408384810631188) (lf 12550791339) (lf 12550791339)) (node (lf 52232641372183) (lf 104464611000356) (lf 52232641372183) (lf 52232641372183)) (lf 16913440996) (lf 1080989263955099748))) (node (node (node (lf 598033) (lf 1026922976333217844) (lf 598033) (lf 598033)) (node (lf 1126004372998078634) (lf 124807723647036) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1843297) (lf 3260721)) (node (node (lf 10403111059) (lf 9371954907919625748556) (lf 10403111059) (lf 10403111059)) (node (lf 5973286983) (lf 8117243010447808053262) (lf 5973286983) (lf 5973286983)) (lf 132506789388489) (lf 3375481)) (node (node (lf 1297089471455625232) (lf 9372026973210245202010) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14966988943) (lf 122055857782806) (lf 14966988943) (lf 14966988943)) (lf 1958063) (lf 1035940073541779532)) (node (node (lf 97318390243469) (lf 1022431474689376278) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769431) (lf 127555160834096) (lf 66526963769431) (lf 66526963769431)) (lf 1024123) (lf 1035922479140732972))) (node (node (node (lf 13624254603) (lf 1035947767908483124) (lf 13624254603) (lf 13624254603)) (node (lf 17114325179) (lf 15235317828) (lf 17114325179) (lf 17114325179)) (lf 123710025212113) (lf 3162439)) (node (node (lf 3959644171) (lf 126458467762266) (lf 3959644171) (lf 3959644171)) (node (lf 15638077641) (lf 91268994875406) (lf 15638077641) (lf 15638077641)) (lf 1941707) (lf 3441023)) (node (node (lf 94569074278532) (lf 1022395190134030348) (lf 94569074278532) (lf 94569074278532)) (node (lf 62128917192777) (lf 8191345245313766752282) (lf 62128917192777) (lf 62128917192777)) (lf 1085498367650955440) (lf 16107217008)) (node (node (lf 91277957943850287122169870) (lf 1022439171539320858) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 104576584825608357357961242) (lf 14764703804) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 139105000128732) (lf 119858310889516)))) (node (node (node (node (lf 1204359) (lf 102266258800686) (lf 1204359) (lf 1204359)) (node (lf 16174686383) (lf 1022413883442593828) (lf 16174686383) (lf 16174686383)) (node (lf 139103053766861) (lf 120960238452816) (lf 139103053766861) (lf 139103053766861)) (lf 3227913)) (node (node (lf 1187857) (lf 126456320278586) (lf 1187857) (lf 1187857)) (node (lf 55530505183301) (lf 15235514460) (lf 55530505183301) (lf 55530505183301)) (lf 1876069) (lf 3490139)) (node (node (lf 14832279693) (lf 16107110512) (lf 14832279693) (lf 14832279693)) (node (lf 51132727140365) (lf 9932603412) (lf 51132727140365) (lf 51132727140365)) (lf 8389501005) (lf 11678031918)) (node (node (lf 7046766629) (lf 1022413881966198798) (lf 7046766629) (lf 7046766629)) (node (lf 14698602707) (lf 8117540257918819696672) (lf 14698602707) (lf 14698602707)) (lf 1859795) (lf 119855828107354))) (node (node (node (lf 1351813) (lf 9371927869829187059758) (lf 1351813) (lf 1351813)) (node (lf 1564823) (lf 1022438072832983078) (lf 1564823) (lf 1564823)) (lf 6376087639) (lf 3326231)) (node (node (lf 11879456909) (lf 9372080998813587701818) (lf 11879456909) (lf 11879456909)) (node (lf 12027736550504451858438) (lf 96766418878476) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 108203214782563847118798918) (lf 3391851)) (node (node (lf 6375858209) (lf 9372081014206750490710) (lf 6375858209) (lf 6375858209)) (node (lf 130306960629901) (lf 855766396733718550) (lf 130306960629901) (lf 130306960629901)) (lf 7584210991) (lf 918836587491065914)) (node (node (lf 6862972516324592599178) (lf 1022431474555158548) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 122610110881943) (lf 11140562982) (lf 122610110881943) (lf 122610110881943)) (lf 8121147479) (lf 1080990363466727526))) (node (node (node (lf 1646727) (lf 13690830900) (lf 1646727) (lf 1646727)) (node (lf 9224227823600260169882) (lf 124809468690492) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 53332690018385) (lf 3359035)) (node (node (lf 10182836929063844724740) (lf 1035940072535146572) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 7047028805) (lf 7010456380421731205134) (lf 7047028805) (lf 7047028805)) (lf 131957033582792) (lf 3187075)) (node (node (lf 2617548835) (lf 8486529217773582450784) (lf 2617548835) (lf 2617548835)) (node (lf 14966907023) (lf 8117288053041151606810) (lf 14966907023) (lf 14966907023)) (lf 13577312605488510992464) (lf 1135019265344110668)) (node (node (lf 1062946280693907620) (lf 1044959918186889238) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12691900403601495359512) (lf 1044939574134423612) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 2072827) (lf 7896044227642150830124))) (node (node (node (lf 11476885643) (lf 1144034160575987764) (lf 11476885643) (lf 11476885643)) (node (lf 12819325103) (lf 1022439174492110918) (lf 12819325103) (lf 12819325103)) (lf 123710025113761) (lf 3293511)) (node (node (lf 12550627475) (lf 139652607492186) (lf 12550627475) (lf 12550627475)) (node (lf 6107537483) (lf 9529950222) (lf 6107537483) (lf 6107537483)) (lf 1958091) (lf 837764097616855084)) (node (node (lf 125355869642884) (lf 1022407284762116108) (lf 125355869642884) (lf 125355869642884)) (node (lf 14027432137) (lf 855771894291857440) (lf 14027432137) (lf 14027432137)) (lf 958515) (lf 1106040)) (node (node (lf 131403519221903) (lf 1022407286104293408) (lf 131403519221903) (lf 131403519221903)) (node (lf 122610379350171) (lf 8117504245614475083838) (lf 122610379350171) (lf 122610379350171)) (lf 14093884496544902529086) (lf 131952938975276)))) (node (node (node (node (lf 1335435) (lf 112161863598126) (lf 1335435) (lf 1335435)) (node (lf 16174686353) (lf 1022425978070679588) (lf 16174686353) (lf 16174686353)) (node (lf 15101305037) (lf 122060286967896) (lf 15101305037) (lf 15101305037)) (lf 3178765)) (node (node (lf 5435957263) (lf 139650460008506) (lf 5435957263) (lf 5435957263)) (node (lf 11953940561512800755716) (lf 15235530846) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 107598678076773038304280612) (lf 3408225)) (node (node (lf 120957017735308) (lf 17046683768) (lf 120957017735308) (lf 120957017735308)) (node (lf 100344827939107644646129676) (lf 7010456384819777716246) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16980517101) (lf 1080959577141149742)) (node (node (lf 3959791659) (lf 1022435872199081998) (lf 3959791659) (lf 3959791659)) (node (lf 14698569875) (lf 120957017227296) (lf 14698569875) (lf 14698569875)) (lf 2007157) (lf 1026943869403299936))) (node (node (node (lf 319495) (lf 9372026949020989390894) (lf 319495) (lf 319495)) (node (lf 1531963) (lf 1022425978875985968) (lf 1531963) (lf 1531963)) (lf 15101321435) (lf 3178789)) (node (node (lf 7674638256168252850316) (lf 125358016593996) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 14430036163) (lf 114358605185036) (lf 14430036163) (lf 14430036163)) (lf 9076870067985174806694) (lf 3408241)) (node (node (lf 4228079631) (lf 1026940569861783642) (lf 4228079631) (lf 4228079631)) (node (lf 8707854109071898132620) (lf 8117423158830949711894) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16175194343) (lf 1080966174210916410)) (node (node (lf 26941055082509) (lf 15234924564) (lf 26941055082509) (lf 26941055082509)) (node (lf 9076798002144061571270) (lf 104465416306736) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17114783959) (lf 783720896652492844))) (node (node (node (lf 109960827551876) (lf 15033172020) (lf 109960827551876) (lf 109960827551876)) (node (lf 68723570810925) (lf 1022431477373730878) (lf 68723570810925) (lf 68723570810925)) (lf 53332555800609) (lf 3522875)) (node (node (lf 117657878806662) (lf 125358687682646) (lf 117657878806662) (lf 117657878806662)) (node (lf 13490512069) (lf 720654009731645454) (lf 13490512069) (lf 13490512069)) (lf 892971) (lf 3416479)) (node (node (lf 11476983971) (lf 9371981942711529554020) (lf 11476983971) (lf 11476983971)) (node (lf 1071971074081079438) (lf 855768595756974106) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 13577312604388730732592) (lf 14630838362)) (node (node (lf 1062946280693858444) (lf 1022407285701640218) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14564376776) (lf 13288128572) (lf 14564376776) (lf 14564376776)) (lf 2072701) (lf 9297996777246626889772))) (node (node (node (lf 9887652990688889487364) (lf 1144039658134208564) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1564833) (lf 1022438075651555408) (lf 1564833) (lf 1564833)) (lf 123709622460577) (lf 3490125)) (node (node (lf 14698373275) (lf 15033368672) (lf 14698373275) (lf 14698373275)) (node (lf 13758980291) (lf 104463134605326) (lf 13758980291) (lf 13758980291)) (lf 2056395) (lf 963864887183458348)) (node (node (lf 88859811084653856798556166) (lf 1022421578413490188) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16174948553) (lf 999887084515196960) (lf 16174948553) (lf 16174948553)) (lf 679987) (lf 17046741118)) (node (node (lf 8781505959783715651750) (lf 1130507970812559392) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9224371956933029675162) (lf 120959030493246) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1148555360443678942) (lf 9298122878036193493036))))))
set_option maxRecDepth 524288 in
private def p21235 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5ba0bbc03702ed05ce01b817282eb00dc0ba42a780720a9a152c03905490aae01c82aa855300e415442ad80720ab2128c5dd04a1094e2ee825284ab177412a4c418b9e3102256c48f095912c624784b08be3175c2f845ed8bae17b22f5c5d70bd534862e78d24999f00dc6904ca78bb6333a55ac047194d01d60e081bd156901ce04a807300ea1412698c4fd036a06cc2ce8d2f87320e6c0144d2d97022f9c2318bec9a57048c08e806b011d12e629c84b88403010c02382009a5314540b581c49a4f10cc21c89389a4b174c2e88954843b08743cf49318b7216ec4984bb995fe079c5dc4d238a860bf41b04d21803205ca68fc045008e08f268ec54306f615b23cfc5430f3d18462e786109a3730c43534d178b4e06841328d1699a705ac5d746dd99a61b7268cc4c10ad1345e29e85f78b9e17da68ac5a70a22178e2e785e28c8f1b1432345e58b9e179261fc1a1187d31ee2a183810ad92f5e1c7843507dd17de2f18c7b0bed2f465eb849b17a1344e21a85f48caf0fdc08146118c22195a356c21b03bd195611886ad0d8a1952688c4f90ad9343e22084849a1b063c51c4cf799ee014a685c05319ee020a684c5410c01341e2a183810acd34162a282170ad1340e36286ac8d0314e425b46178d9a185c029437386e61a040294d018d561b5437046358dae18d2364c6df0d92160230cc61900a533fe346862d8db218b2467c40d119d33f63e98cfb84b61f8267cc05300fe33de31086148c7718ec0a74cf3881633ca67ac40d08161d32679c40d117933c647a89010812231a1c5c38b00bd1b2e36a86cb0b0118a636b86288c431b643104cef8176017a3cfc3830ad91e763ce879f00bd186630c80d50d7618c263ac05318ea1a3a340c6170d9a1a02676c0b300bd33ae10f805e99d3067c12e824699cf0854101c5450405339612386b507e9324611e80cf01bd0e7666784030a0a0e7c1ce81ab034e00a235ac65f0cc61a62127c24f0c01139e273855719221ad2671c0bd00bd3386331865e8dd3084c10145f78dd2195c2e885f70af6090a66fc5bb087617d266ecc5b0db5336e2ac820903fd336617b8cd499af0e3c21483ec99ab1754078842d07e1334e36f869e99a316e429c85f4999f13ec2cb840298ab0c1c28243c7878e315264fc5dd035e089464f4ccd8a3e17b2665c37b06bd328617e8338985b0bac02f422d8bba30b412a8c2f045608b46504c518bba17bc2f8858918a1332663a8052985b177428181b3036a30b21d8c38f0761331e2908566998b14d4348424f8b22093a661c5350be933062a2856c8d731ae42734cbf882617bc2c383fc861717742cd822b045a0c2c202460d8c1a1b72647c5d305ee145c64746118c221b6c2f14cbd8bba06bc1368252997706bc28246918ba60f1c3488c54996f14bc65b4cb9835232de04681da8d231a442fa86110ae61b6c2f04c9b8dd61a4262ac5d307e20fbc2708c9a82031774080830d18aa32da2fdc5d10bf532de2ee81b50202095265ac2c5185118162a08604996709ac351c5dd044a09421e3c5cf0dd21bb4308860d0db61a4c1e3460f8c1e1a8a1e3c3f107de13742ba85e087830f1c2c783c09963150c2824caf86120c140144cad8ba217846448cab8ba216e429c85f6995312442a382c50b8612fa653c491092a063235bc6b70be931fe18e8c7f0cf615f430886b509cd329627386db0dd61ad234bc60f0d2d328e36f869299430c34185c30b00510bfe18182ff0051327e136824e98af315c3494c9d8d661bba64dc5790be9326624984950051325e371867d8d8a19f220ec41d0a5617c264ac6dd0dbe1afa649cc310d79324637586bc98db14bc6364c8f8dda183434986e90c221b6c20685e10aea0fb2646c535191717442fb4c8998f61ba2641c22519051ace36a86b2990f067410581ec990b13e427a824e98f317f463c81ec990713e427a826b049d320610d81d68beb17442fa4c7f87da0c7434886eb0cf531f63488c7b8dd61b6a325c6c50c9531e632586c50de131de06580d898eb1aec30c4c73806e05640b943ff872e0ffa614c5c5185131c601a805e82e305640b8435386a631bc1638349051a0ce2637c2df05c20ce2636c5dd03521412635c54705fa1412634c04905ca017a633c27d16e9319613f8283177d000600480030002014c15886130cdf1b5c3374c638b9e195c32e86110c1e1b6c34b83ef07e215d426e85e898c3153413a860098bf175c29285ad0bd931762a7836498b71bac32b4c599896119262bc60d0dd931562cd8404985730ac2024c538a5a076a250c4890b5614542504c5189e2093a254c48f0951313e2e3859c989b03c41254c4b98621a72624c5db072e111418383fc988f176c1cb8445060e1012620c5a90a32097c2f14c3d8ba2311a32cc5d11882184436d8c3d0cb218343768c478bf217ec2b984db0bc530f61228577187931163768c438dbe1962620c5d10cae1ba4122857b0bf130fe1118242894305ac2504c3d848e137c2f14c3b8bba093a61cc5d10d221a4c308860d0db61bb42f084db0be930de07881a107de15fc1254c358ba217e4376860d0d260bdc28d8c350afa0fb261ac5d10a7a06742fb86b789ce1bb436f86b69867168428b85e298631bac3744c2f8806166c12a4c2d880630ae1ce839f005130a62488549031612fa613c5c10c0d) (ReplayFast.packedGroup 6 0x62425f43c7878e09e44a78831084234d2418c407129a089464f826b1abe20c440182690a3221c44a585a9190936be2a385049b5b04e45704d65844a35926d5c6250c6136a62d985f89b4f238c1e789169b4b34c461d4da38b7617e26d0c18b0479367e06780de9b0f15e427083ec9adf08942ce4c858b66361a1e3cd6d190a0f1a4b5c6990d2e3384379896a990b10846424cd98a5a17b2642cd6f080e321421188991186336447e4c859ade1a6434b8ce10de6246c64288989b3b088c0cf8d8c9adf10846b746cd8a7a1b326cdc22504d630ea6ccc19b04a9365e0b1849e9aff151c2e182c5097535be1f28d35889a08941358c830b8e357c1288c3b1a6a347c28181b3036a042407b82850442016405880bd00520afc1af45e582d616ac24f43c79ada101c2f28d6f1232246c6bf83c69b2b1bb462186ac9adf2464112826b080e094407683c7123535a613485f88bcb35b42f24c8581e225ae13385fb0bf2138c2bd824a92cb09a44b545e592ca246434b86e5080e22646b785e512db096c43146ab84b61aaa4b5c53d0bf5259634b86e512ca2464112826b1abe101c6b7841f1ad125961f286970de61134642896d12d616cc66885f912ca09a41628c291079321613582251abe101c6424d699afa173a127c26f1ad2093c2f64d938b823182365c5b50d95364613181a10d590ec609283b09b1f06940ed4d6d8b8209cc6b64d8d81e209226c5c5c11ad932166b786970dca173c28c87f684f309e411285c1190935f628b8d7c9b13315c1f8454b8a96309a6c3c5cf191217e26c2c5c30b39355e2a38d569af716a428c8d7a9b0701a40144d8184260a126bfc0f1113134e628b8d389afb14643f44d7b84be17a26bcc4e507e135de0da82529aeb130425e4d7381e2092c2728cd49ae3023429781a50426076a59ec12502522cf26b7c5a1122d35b62a586009ad716846744c638a06076a122cc630489093e27484f1049d35a62c18589190b32143004d6798fa0fc26b2c26f04a10406080830b04a1358e1808c389ac314b42f54d5f835230ea6aec3010832100a6adc6970de617e226ec5b30b4213726acc5110b4e173a61bc301186d355e162835a85230a441524d5584da34d261cc52f011a0cfa26ecc3907da13742708d538b9e32242fa4d519912178a6a7c549097535360ae816e9a9703fc1164d498bc633741224d4782a612126a2c2990cca014a6a1c07306bd1b262e88267044617f436486ec9a6714946994d4180e20252368c60d0da134fe0d482548c2b191430a4d3d9a720fc22f0c2670bc2091a69dc6150c8a083a69ccc7d0bd134de20f84869a6b06bc61d4d338b5a12a2349c40905ee1a4a692c409187d342e111824a99d3103c672c5170b9d335e2df8c60997f1684648c517081a313463e85ce990f0f3c60f4c7f884614ac2f84c79876a0f82633c52b084617aa626c38f081a30fe17b83ec986f10441fe4c2f95d604bc5694c2b8b7e112c2ff42198432017a5ebc2f707e1084630a864504211bae21e839707f91b7e1e785c88db30684125435d89ee0d722ffc54b0bfd1b5e2e98c7e8dab00ac685439d8bb60e72369c5d519c91b362e88c788d8f098c61b4073808601ca362cd1f19211b0e2ed8c2a8d77176c65f424f8bb2093a1a9c04906a51ae62ee8c2e8d5b175462644b9891612e2355c5d5187d1a0624586808d53148c35646a58ba22f5a34dc5d519d11a4e2e98cd68d1314dc643468784fe319a24ec489093912de24584b682db00bc0b6429b80620a6a14cc03105310a76018829c80ff00ac03f408180560202041c02b0105036e01e80da81af00b406b40938076024a0bfc03f02fd060601f818082fb00fc0be429f80620a7a0c1c03f0305035601680d48567010415942b580820ad2158c04105610ade02082b68bf317442fc46838dbe1aa22c0c6eb0b010a2e375828a8cd71aec33546418d761902312c6bb0c49193e35d864e8ceb1aec34146738d7619d2304c6cd0c1119a636686688c5f1b3431746638d9a19ca324c6630c911a1635286888cff1a9433f46798d8a1ae2336c6c50d85199e36a86d28ca71b5432946618daa1aaa1cac66107291996330866c8cbf198434246518cc219e2322c69b0ca1190e34d86448c3b1b64333461b8dae190a2c0c6c70b010e5634383948517199414540538c3a014a30ac61b00a5184e30a80528c17184c029400f8c16003a304c609001d178632f86630dea17f2123c43904ce03c4122857f0ba2091c272857b09c617f437686df0d260fd2121c5d50485092e2ea824a848b175412242498baa09222e7c5cf0bc117a62e785e88bcf173c2f34c338b9e30ca2fec5d10bf90fc62e983f087eb174c1fa43ed8ba60fb21f7c5d307dd0fce2e983f2893f122424f421d8a460872684c5d91a11348e1bd8d229a3b148468e4cb98a5e32e2673c1a519cd18162ec8604999b175c6664c77806a31da20ec5d708390ffe2ed83fe98c31764630418d808e0632163c049058d180e2ec86028c03176430045ff8bb217fa303c5d90c0d309e2ec8c268803176c20042578bba095a202c5db08090ff62ed83fc8807176c20145ef8bae17ba0b0c49502c10a4e2498292897f124425f40df808a037a04ac0430129023e019808e81b300d406c44ab891e12aa257c48f095d12f624884bc8977124425d416f806e)) (q (ReplayFast.packedGroup 6 0x136c26f8dc49d8b171425f4ec385e20f8a153c2a70042023a74dc2a51d360aa2760c2ed07bd19ce67584d68ccb153c6a0429b8ce60f52028c051009a020c332829a9b83153c1af466985d6370214cc0c501d20352002c0310cd2185c00282989d7f02c46a04ebd89f2140c1b24ebb89d213e40eb4ea381723a8a03cc07900ee141275cc0bb07192b2e59c813515953ade2a182fd0a4214122dfc5bf1a113ad607d80f719313ace0fb8205816201ca0fec20509f207f2758c5251c55357e112826b1abd3abe75580df073e0ff2756ccc3189611aa755c3bb1b3e100a101c2170405374e0708dd29d530ef406f428f854a3a34147835a9d2f029474b4ea78c423a22752c49b11bd3a8e195808e9d4339d41634e9f862e3a76030809901013a6e29384aa839b07342824e87850e3a1a0bec15702f93a66171805e9d2f018c0408dc98c4e197c1b841df80c63a2a0eac1d509e2077a158c66f05610d8e06d836305690f5e1eb8dc90d193a5614382b09d270bac1544e9185ca0b1a747c2f107bd004e00b801305ce33ba746c28d05be0a92745c0a5062a0202744c0630101112e2df844b0c053a1e16682b09d0b0c546f34e8380720ba402f4e8186260a6273fc287075e0ac2065c0cb01bd39f6009801700bd39ee008801500bd001e0068007063237740404e798632020273bc041050e351273ac547097901be0738dca80db01b403785049cb30edc6cf4619805a1862338c02d01d20b6430c42b3850e12d415940b5806602d402f4351868e0d44282461d85960a1c15882990c3a19c2679c54f1cb133c66798cf09ce714746834cf199e223ac20788ba99e733cc67841f783e207dc2824027804e0b040c64e71876e037a0c0c643030139be0628cff81d2035467f83d487770eec736c0d101bd39ae18384029cd3063400f80949ccf26bc25a89b48d630eac4eb46838d061ac2732c0711931398e04d899c9cc326ac0748a069cbf14b4727c5850bd938fe43e8e3f120e2416263890494db0bb41f1487d892221f471f48d78986235a43ec4c9098a243a43dc48f092221e643c887d098e21ea535ca6b14da0b4c5414d0d9c9e3434512416d845e05b272ec0eb01ce26e272dc0ad1cb301a404a4e57806e00cc0ee4e558142394e031807e910f02ac04e899c9107221c4414e51845e2182727c19703262852726c031005e2872535c2db05ae29aa725c0a10152260a724c3330555391e27984fb06b528e601f803b132928a65148a49032228e2514c199032628a21dac2e3076939167228a071416115c5024e459c8a29f422c8a809c8b118c22d8a8a9c870b8c1f14e41936a0eac4d44e3f891e124448b895b9212130c48848878986221a4acc48f092a05ca4abc95912ae13244ad4959898a131c4ac4a018936280271ec041007a2732470c48f0922238426288de9c7716342cb83c506920f0a71cce3908c611845444e3994fe117c53e4e3788520e3c1f74e35891e124c15443b58922124c1da82c69c672a3c5428463142138c619382e7054d38b601a8e2c9c5f0b9c05c832b071931ce30a820c94ef31cc0ff49d594ee2a2c1d589d49c5b03340358c989c5716b42f54e2981fa03e40144e1d8a6a16cc6454c75807a3874569468f98ea0f52339c6730d1d389e29484a89c4b0a341544e238772388617183de9c3f0c1c1b04e1d807e08e4577415982b205ba115c22b036630ea70dc52f03b937ee2d18dfa845b03fc20c822c9c3302bc6a0430b8b360c2a361c503036606d43614e17843615a26fbcdf70d9d385618083fc9a7331342068d389c2735442fa457199d615be2b884e90add384629083870acd31f663e83f29c1f173c36885c8861b1b8c336855686171014186830a9a2716ec689463b8c2e18ea706c4c90b9135be2ee8d6e986f10f461b464d8146083403f86210c99382e2e586670d811abe265853f0acd127624e831b0cff19fc3574e0985d60ab2703c5350a1a0dac2ab4e05833e090a701c4c104121562700c295068137e66fc86f09bff1a0c35f4dfd9b721bba6fdc4c90939365e6818d969bf319b42ac4df7986217d26fac5a904b6178a6f9cc930be937c63f887ef08161fea6f7c38d01660d92635cc6b058d37b62a481fe9bd7030c06b434389d213dc19e433b868613bc19d4325866e0c942824de9845606cc12a4de785960a1c06a8633053105fe25a817e8007000c0404de58c3605f40f080949bc70284015803d018618626f0c4f10a060cfa31bc4d70a3a13521b1c6510c6d0d761ae83629bbf118c60f4ddd8532199633286269ac710646b146338cca18ca6edc555184937662e28549031612f26ebc0e901860eac06d4dd585fa0cfa6dfc0ad1b7d374e06180d49ba311e41ed44a3894605ca6e7c23b046616726e6cdab01a9372e06280d49b9318b406a4dc780c2024a6e2cc8b1b8731141214c2d807230b21b9c2d908c602a41b94dc1894a0ab26dfc069011d36f617e841f187136ee47d840b11dd36e633385ca89bb10d426e4db78b56168c432457b8af6090a6dac2d9150528d65398a35096a2a326d9c38f11ed36c648f85a510d11a062dc8cab193a1a020f7c1a103dd34d633386ee82db055c0b64cd9839e05d2627c9bd045e28924a7cc4b08d10f1e1e383f71965252e0d4894b19b125362ee8225189d252e2c482548bcf32242f348318a8e) (q (ReplayFast.packedGroup 6 0x3ed617e837b0671324621b8c90998f0dec2a18cc69e133c242ab4f2f8d2e3cba680cee51a023562322c64504193eae2908faa9f67030c30c4fb185ee19e2123c267048d3d0e28a8f429ebb123c7ae4cbb8bba32ea6c2c5db1b0937b61388dec9e4b148479245e58a2a17927d7c2f109ad05760ae81728d77084c35d467f863a19fc7c346558a2a17940b586549f5b039c30c4fab870e15b27d4c25910250db6053836c9e3b149478e4fa7899612b27d2c05d07c53e8e34f84649f4314cc2ab4f9f852a13046994f838b863e0a7cec4210be13e6e47583cf11b50fd66218ca307e93e662a1835e9f2f0dac286855a9f2b14d42ab4f93869a14123f2c40b081e1f9262ac30708090e562ed8c54801f0e540074f919ae23e3e6c888269f1b0bdc2048cd49f173d4c4304f8988423d5277cc3cf11bd38362d18e0c87eb0fd427286ac9c2314841c382f105d23be4708448d8702121463d856f09de355c2464f7f87023dfa7c3c5a30a26127a35dc1a503ad104e20986ba8da70f3c2324247848e311436949278876249a32ecce10dea197434b838f086a17f427083f49eff10547bf4f85885634927c1c2c507913e0628f8d049eff10fc2414f7d86aa14127bdc153050912062408ec109053de610d852318f50c0e0438303067d378607f8de0882f14ac20b85f09eef3b1c6a84f7383423dca6c2c4911b093dd600b80d89ee7090c66e85e89ea314fc7a84f7188363dbe29685f09edb17bc2c185fe9aeb13246ba4ef39de612fa374c41b1a9515362a686e89ed7142c2e74cb9843632e27b4c2bf05253d9e01c803306813d961f183c49dbb086c76e4f539ea638726c2c3971b093d8e18084171e56161c1fe4f6188363d520c3c1ad030d3d7e12f8d509ea314747a84d138b66330a62bc6a518ae344a7aec49109a22a9278ac5c51e293d6e1348c8a9e5714ac7954cc1842e33026e2c2650a7a06846e24f598cea0dc27abc2671c393d5628f85f08d4f316c3534f538dda310c7024f51899615a27a7c21703f93d366248109188d3d2e20c8c489e9313e40ed4e15883238527a3c4c509713d1629181da9e8713142f24f41993e08ac0c64f3f81fe32ca79ec3c31c860f22771c4191dc537b60d282131bd93cee28486789ddf05bc7768eee9e73098c73b4f378b8209cc6844dff844e37fa79ac0b31a813cce07f8c469e6303b46234f2f8dca3392796c0f1087225ac1f749238876248a795c4170bd53ca62a1837b0ad53bf629e8c8a9adf123c2d68d6e9977151465d4edb8a8a3b6a6eac2e907c52c265cd8b09025a2d222ffc4490bfd348e20c8dd508923bf46914dd58a420dec6ea4f2795f62cfc0968b869e4b0dec791c2fd06793c8617382ac9e3f3c041a04f1d807200dc2584f1b86020cfa1cdc0dd0736034a78cc4cb1bb11b2e24586ca9a63171c6984f1789f616726f0c4151bc13c562a384ba9c070c1c2004187830e380a789c52706793c462a783609e1f13046ec4f0d808e012425f46c38a661b0a785c51705ee0c721b6c36d0142156c784c4e106393c1e06280d69c03131c2da85ca9bc30c1c21f8400996f02346f08cb69bff08a40144c558a9e315217ac2f51c0135d66fd8dff0aad07b6325866d03da15640bc8d749e0b033406c4f0385d20a92780c4ef0a06077219ac2fd06690e861d081029dff00dc01981d4984f040c066812284f7153413d8c269dfb022c0438094804b00940814b29816e023a56fcadf1652051c5bf4af595ce2cbc0a38b9c95972b2c098812d15e91b0e2638558866b0de41b0430b8d860c2c12a432386460cd42824efb89d23be627b83389def14dc2ac4ef5824602dc6954ef380920b0c0144ef18a9e07fa6a1c4f909fa140c6a14ded831637b26d0c5c51b41257e263895e9ddf135c25544a989ae12a2776ceeb05d605bc25543a180420e82775c16f09613ba62d985bb11c9365e26485a30a1237e470e82090de2365c0eb4ee784362ebe291856c95772ebc0e18aba9c0715240ff8e0309793b9628885a7093d3b8e180808d1dc314bc1a04d6785ee10346b38d589dbf12443b68c989dbb148c0d481d69bfb37f470e4df98a6a142470e84c91bf1336e2a48dd90316130466d4ecf8db6138c7674edb834a148c28246d3887203c42fd85f909c613842bc86d29b7b0de46de4ed9988232244b24c37872e30da69ec2f7081a34f276bc5130a2a1f8a35dc5f109de1aea705ce0b0ab134a612f819d0416310469486498c921b9a6a8cd5119150e2e1c4838a9dab16cc70e84c91bf939de6fa8cdd0d55381611182591c09241626489049b4b17746d246d785ee1b5a1ebc0e907ad378e1658e7686e703ac1b94d318bba34c2363c5d50d8d33be0718de28bc310e42f04637808a33ba159c2d7056505b60c7816c82ff064c0bf448d85e218da1e3c427078d0a2e246828a9c570ba41ef4e258a4e38aa6fdc5091bf51abe28e86ae906317144184dc78132371a6bec50b1af912e62dc84b899e702b46794c75807631d216fc2df1c493b4e1748e3482e300dc0b84e2b884638aa768c2151b1d3b3e62d82429d93106c75845078a0e23e476487f10a32143c48088fd1d9b16b46664ec99d92240428588fd0436145c68e88bc9d93141c76488f88a0f141c2898511117a240421185f09d97315c2fe4ec98a0e16b42f58ccd11fa143421188bc9d8f) (ReplayFast.packedGroup 6 0x38e68068a7492af273471c814d09e613ac24388ff0ace255c5525015956a3432731c0a91cc527d647d84c511f1220e4f9812513ad1ac654686b114f122060348071024121ee248887b110633ec264888081af27dc73389f902ae030403480ad135637944fe862b01ad273680a8a1114de3b4c53782eb14de40644d389cd02a627d2441c491110621ea4fac48f09260d5c80d8109022604544fa8a4b861e0aaa4facc4f14f62a145478aa5131227d44df80410056029474480e90c46185c0cc82831495406e27584f30ace2a3c5428aa5152e117478b49cd82a613ac2798567154a273478b50198aca29ba6bac5091ae919360c881c103ce193268bc51504ba345a80aca6f0aca29bc04884f309f627541af4fb381c23eca269c48f0922134a2b2c2e71c69134e2b284d2a01b2a241d589d294e72a948068a8493ab123c16f49cd950a2a7c22b8a8e874f275453983a707522732539ca73075e274275ac045019e3ad2163c2e3058d37266e48e9c8fd716342cb804500920f123f3c7eb0fca1f9a6ddcdbb12253ea627585850bd53c5e4ab88fe9b07010c6c143e185da0f824abc48f0922255a763c49109263c5a75ac495092600cc7634e6783e62ad2726c063014601fa24ec513093938c60fa8d4081af08bc06b40db8186038406d4db585ca0d6a535c2c90bee29aa682c09b014e265a67ecab509d634148048cc099f713142618916911322240928127131932562ac8c95166d22264e1813913210916078842d08160912409c813116e3ea44444c819cce26f252cca591405313e62782dd05b629f2627cdb5151929a624784931c6129664fc84b5141d28ae5158aa4945f29a424d8a1e945728ec25a8a7a943b2a94537849b144d28665008a0e919f13f42cc8eb486e7233c1b9858519991a9e2f286a71c09257e17885f690ab123c24a81748fa728844bb831514390dce3e988cf0aa213cc27e848f09d6124426a900905d6256417282f11c9a21546cd895f102628645298a5514a20104660856d156a0a0c51589fd031e0dca4afc88912b2233c27e848f10aa366c51747d3a02a1f4c4af8c4f14b1257e80a84fd12be29646cd881292bf233c27e84eb043625640eb47d3a02a233c27e8599091e29644ac8a250fa6042c12a88551026257c4444813902633f242ac4fd09d63202409c25f04ba21523e9d01512b2289452c84fd09d6261c0ee81c310261f4c6cd8cfa989f2564627888885d7123c24882ea949f25f4527831514a50bae17584d4a017123c2498e350556107c8054e4f919a25724e0c9c1131e04b44ed4a2f9c9e22da163c49109260ee41634a15942a126c5175017881e232280ac48f121a1244809c915098a247a75aceb504a9280650089f6a02310244aa4e4f92be204c12c8a1892c713ac727495f92c605ac40948cf92be246a466c8cd0816233a466c93b081e23326e1c4fb09d6370a4afc95f1eb9258624a849312c1403e2758585022a17aa4b4ca27149606fc4c4495f8922257a4b0ce29194d257e4af84c9098625a24afc48f0922257c4b0500d8aaa292a805c4fb091e13ac24982e7067e0aaa732c0cf1cc9402617785f699db0bb46764db99b721b82803cb9f182e116c6105005973e30742318c16a007118422f8c1289bb0e3c26e430d8a2e1684263830d19c940062c185871f9d3ffe5868b4d025a2e7a707c5a11c1d3e8e20585751f45349666888968aeb328c3068d250aea1972665c5430092010c17e8cca9ffb015c1f14ffb80ae0f7a7fcc54309de0d142b34ff785c60bb41ad4fcf808a01241e44f6788220de419d407383ee01ca36cc2671ad2311436c4e9980923a627afc50309e23d9a788c2fd06560a341af454b885a10cc4a944438886152a6bbc53d0aed32ae28c8f5e8cbb103467244e3812a35046bb43f5824e2bf2125c435071e19741fa824b0dda138c2fe4c9d85fa3c4225cccab193a12e278bc2e1058d10162ed8f1708093cee2dc85fc9d9f122479d4dc3810e0d02652c4890a22329468a46118c2209222fbc491091e13522bbc5f71d9e15dc6e14ecf991615cc2fb4b378a16178a579caf316ee04b459b44e1967604b457b42a185420d021f7cc9b18620fc41f784e10af217f2763c06b0051356e6ad83f0897f3b1c7bb8ecf0bc505c60b884bf1f9e12f27fac08d1e3f14bc78f4d599ab2058c3718d031dc91b7e2db86de9da3148c7684ff382b606da70bc5231c2d3fc66bf88e89fdf2f0424d8ba68dd710543754d5184ce09746a84fed887223aa7f5c4390876236a7f4c2bf06b53f9e1e58367090d3f9629a853d10513f8e2d98d131a6a38327f0cd7f112d3f7e133857a9fbb10cc4b24fdb821e0ce2418cf83058a355c41880dd195d24964928d7f128915ee2fd85f909c615ea7ecc40d118909be1378d089a6f0e1c69b4bd197a22ea27ebc5350bf5313621b8c4c9fab03b46594fd39856237a7e8c6e10cce16d42cf85ca9eb714f47ad4fcf85ca13627e6c523042a15a42b682ef09a9383e2da850b098e383a765c0af01291a9621a8ecb0d49256e482895a9897312c2fc4c599a260dac62c4fcb82662c327e4c4431f81337e29a8cde8bff17042ff4fc784363d127e2c6dd08d13f0e067807102053f06139854a9f7f0bbc02f4fbd961e04b45a745f1883617c27ddc42f1f7316ec6614fb786ce328265fc435197d)))) (q (q (ReplayFast.packedGroup 6 0x95c12a813913d909560008295092236ec678830f1b8632640248c81009200040618de70e5229441178a1e830304e44f140878b3213f412a859709f604542018001201e0a6c025848f092a262c4d0898f0186021c66c8997110e11fc678830f1bce04f41754087853604544d08999201e00cc24a8493010d01f6005803309f6165c27e8599091e1254249807d19b2035c14f80d305660454807840304aa06044c589a11332021e4c9822f0e52211c42e8867005209742068085010e1f8a0c0c00b00fa035c14f82b30b2e13ec08a8403092a123c66c900f0002027c1b184d303022a344dc8a2314aa0dc624d8e5086c704e44f54181892a002c2478cd9000201ec71d8ec709a606044d68e411d4a26f20c0c001052a123c0c08a7914a2287c5178e508303030c1d581808567055c157c88913b50a7e24a848f19b2000414a8157020e26ac4fb899113fa05fe117809f10c228142698a1881af1254005848f19b2055c025804d0b2e166414d80d3020e035a03ec5970b0a002c03d81570b3213ac03e89fb140e26ac04e80ab01862644502834b053638ec50180d301f20eac08785eb030101f600584fb0b2e166408a8107201e100c069829b00fa0a7c4cf83ab02fd0a7e1d1809f013a29045218ec7075628fa03ec04f053e05fc04f809d148238ec03e417f932e266c0bf8886853f165c005807b009e163415783c500fa02744c580c3133e02ac0c0429b806612542498d828303012c0278001091e379c46f8cff07ae239c46d84090a26168c2e78c971e1501f652189b1148a030c67f88e70816236a005c1570096000427e84eb1312028c14d829f1c763b1c0058a3f13f6272452183ab0302044c4d881db0186379c03e87ec8303000414a84fb09d60d041598a448017262404c81570016399c141899080170a7c269829b1c763b1c0ab804b009e013400083710506281c4fc8a5914060a1c1d582b506c619dc005818086e3055c14189c2853f0dc44c4429b93120294542829f1312028c04c899706960bb414d83ae853f0a0c14f43af8b1a165c1a783c907b50a7e4c480a30132055c4c889fb069e0d2c0ab84d31cce2964501804313860bb404b858d0b2e124450583c9075e1e1c02f429b9312028c04c80a502ae000414a84fb09d6124414d829f06e211fc763847908e6270c4c889fb1406282450584d31cce0ebc18c8a590682232a1b8c0a515090a7e542858d0b2e11fc239899106960f2214dc58d0b2e0a6c22083c285372624051809902ae000414f8371076a159414d89c308ee11f41d382b313a515960008491140e267c521847708fa134c73383a7151228d418c88ca876b000414a84fb09d60d0423e8a108537113c051809902ae012c0278001076a26444fd8a0309a6399c14383ab14b20a6c15a43b5800211dc23e83a705662a5a1b8c29f131202940ab8001052a13cc27d84eb067a28144e78a7114fa0eac1b8847106b50dc60008a7f05670c6445c429f93120264052849109263b1c74889cf133a29f4541835715020ea4470417f9c763b1a0abc0a10136055c725896f02fe25c41a78131130905fe0508157076a392c2698987013625bc73389790696260425a817f0086399414f417f8002123c248803702fe1e9a14fc1570142026c4b78e4b12e60d3c095898482ff126c4bb4157876a02a404b817f1cc6010c0348e6714a628cc0ab829f13d6260c0948a5e853f12542478cd91442000414a84fb09d638b44db816d03723f6c0474157815205fc24a83b5091e33645108e631cce28cc0ab8069009a025c6f2863e84af011c02f417f8136269c1a584eb076a05fc2c2810f0bd600040218e2d0b2e13ec1a783fd1d6a00cc0348c990182399c2698495091e336404d858d09220f2412b82b3053e26a44dd89ad135e26d424d84b5075e24ba159c9d302622a4214fc04b009e000424780d50c5618c4337866b056623b4485840d053d0ace0008295145e0acc50a425793ae04c41b8417f80d20ed4269834f0aca05fc09589f282ff12541da848f19b201a41a7834b0aca025c0958e670002163427984fd0b3212444f089df13d20acc0ab8983096a19dc303825713ca225c321837304ca05fa4c1c1f5012915961da80970aca27ba269c2ef09a51596094809503ea29821dac0a7201a34140548a41076a04c41a78a46876b272475a834f13c604ac5234371934a0d3c54d42eb93360ed44d142ab9b563a220cbc2cd199100065378ed314de0bac5378565091e124c72480010556064c4e68371139a0004155819714de1594534814d047238cc2488495031a08d44e68a6f1306286c09789c49307123c24a81751da2402c78b437186e228a44e3812513c204b40978995066628b21b8c23912b23432155c00112b20aaa199c0b11c610aae4e68d0d046a08e4532812f13ad00065478a6f0aca29a44e6814d1c660002040cea70c250006537848f0926292c2b28a6f14d2313c4ea8e3d139a03ac5378a690072123c2498e350556015c1998e4b1d26184c02986210cbe0dc453889831d1227ac0408e9d000226741d58e65139d3a4e017802b1d2538f651882391c7927564ea8a6ea03306640ca895914493a4e4ac897691c323844724957891e124426484c70f511596537848f09263a4c537856512ad403605380a112f5274607580e313a128c6020803f1461) (q (ReplayFast.packedGroup 6 0x44458c44358c3a0f446f144298b6616e44a244118b4223ca1edc5a10b52219214fc0a11d11095e2db83cf1c1909561b586930852326c34e86d2841b0964486816b037207260bb8bac830304240678d9f1c3201c464f8c490205025e296805b83aa076c0ad817280b30044022805e807313342b340378b52096c7b940358b523daa008cd6d0efe00443b94033974e083455b40118392095c008852d0e19004612b81c90e0e14f42d98181002200cc12a87668067016401a8097044207240c08707006e1eac397870904d605ac14f40118392095c01a805b030213643838033006e00e41048eff00221eac397870904d605ac1348bd103822aca008c2091dfe1c1c008820b086a09a41a1c5a31da9095e2d9870700220d0c12b820904163bfc21a86f70b4613241328dfc868700d43b74257839206043b385b30e0e14f412ac5a30a121324705420d83862ef20e4c0110ef100d60e4820d006a096439d81c904aa083201ac20d039200d439182558e0e00cc01b826b04d22aea01ac0351eaa101c39885b30a3e1c1c2f982651dfa1bb47b08f9d1946310c39582570d8d00d600887330022083438381c9006600e412c874104d200d40a987a31fba10cc3768ca31e4a1d5412a8f3f0f3109562048f850af230d201ac7070022072410682590e8209a429e8035006600e40918119080e03b407f8799087217ec3768ca307e20bdc7928754841b1c1c00880370072083439982550f661ef428e84ad0b66169426085cb0d9e30c47ad43358446371212ac011041a1ccc0e4816b04a90a7e1348ba484ab00dc5d6420d839200dc0c08bad0ece05ac39341c9806600dc35486fa8023025c38b8411053e00e401981c90a1614d4106820b07b61be412a84071ed61b8c336855b06ce0d0c23e809700b200444b28fdd012a109c21c83350f19104610681c90c8634a4285853504160a7c1ed86f904aa101c7b586e30cda156c1b3847d00b200cc01c805b0602104419e85271fba1e72321c1c90a6a0834105829f07b61be412a847d0c861cac2088fdd0e59190e0e48535053e0f6c106820b0c8611f6285803300721bc4376866d0c1a156c7b58367080e0cea106c1c9053e1be41ed820d0dda18347b5840704ab3d7c6cd420d83920a7c37c847d0be6190c38086ab0dfe3ee410682548d570a7c37c847d0c861c0461b8fdd0e09190e21c89648bdf096c2f743db8b3e169c1ed876688fb00cc01b81a91c350a7e3838269053e072435586430ec21dcc70e86ed0c1a197423e875c8c8707243a98e1d0dda310c30686428df31be4383c0970e2d1be60e4850b0e76099473b87268bdf0994383429f839214d42f7850b006e00e437886ed0cda18343a2836b19d2035c2ab859f053d17be04b8fdd0e2d12c61a484ba83931dbc01b80390e2a072428e84ad0bde1c9c3b986fb096213043b58fd11881072604b87170e2a1bec38a87350ece072412f87268393067429e86f90ba2345465286e31a06072418884a10e4d072668a86e30c8e1be40ce853d0ba2329417b8517039205ac79f872a8e6b025c38b86fb0ece345c39d47258b66173238ac033006e1aa2388c5bb085e384a37cc6f90edd1c360d48e568e0f06846bb457784ba15da37cc03300723c943a246ab8b521c9a321c0970e2a1c943038c410e6e357c37c463f8b663d6a303c2650d5517be01b80391f4d159666184a999123daa23fc4391a4911f601a803302a61054091447798b630c42198fde886b1c340c0870687b700dc01c852709610abe29a855883cf00f47d940d78b4e33a204bc1e7055e016402d809701ae1b8c36d8d031862334421a876a83cf0abc02c805b012e035c36d8c3119a2035c36d8c3108ee1d9c78c876a81af035c0f385190ee6168464f83da88ef016402d8097055e1dcc689876e83cf079c37d40d781ae1de221acdd91bda130437d85e50e4d035e39380d70df6327c39d825903021d9c0b582af006e09c41338ba887b731042f1825d0e450f2621a8d38878705ac68043b5997a089465a818b0b8a1b121d7c57919850dc628b8d3c86c7050409c8b3085d72ba409e8ac885672d4c6d68b2a855f364c3bf429f898212bc3b3429b884217ba12bc7350e5a10ac39542558e2210bc382420d806600e47b341e784263bfa04bc09700be109c13d877f012e017c0f384330ec1079e213827b012e017c0f383070efe10ec37587588403142c65641e7812e017c3ae8427087209ec3bf41818b5a3c720bfc2670446096c7bb40d7834a14b472b4097884e09ec3c180491852011c0218045084e153c62e830705fa3af410084ef040e082413080970b8e0f24148842720020124021835d087210cc3c7838109521e543cb8df90f21025e21d84390f09021e0f3820c80fb155416d8d3a809714646a8400b82ae00042cb8599091e1254005804b1386044408389a901a6272c14d898d013a01f44e489d719b20dc44e2407d8096027c04e89cf09a62722025c00b02ae012c0888a108097002c0ab804b009e000403e81071356030c06a862b0cde021c4fd809d01562644502834b069e280c73f8a0a810f055c4fe89ab0016000414a848f092a336406b89f702fe264203ec00b02ae165c2cc80d305360abc2cb859901a601f400580330096025c27d848f092a04548078403010e027c04e836308fe0bb40c08cd909a6) (ReplayFast.packedGroup 6 0x6fc5608313157906fe18a8317180901d66018abf0632305a019c03300ea06fa3e6c2e707191f0605b82208e0f10b420482f70e0d1ef6286866d0cfa0c6c7cf855689b302ec26c4529834a14a2147c4c7051d14a624785290a0915de0cf85768f6b056c0b747b3850e3a02328c01d0129189e328862686c7049c1b1479988c62daa3c8c7910f3224b421b893a8f5730ac44747a7804e08323d1c0b105091e7627784e9008601241b247998872248a3cbcddf18311e560e1849b0fe5083643487fd041a227a3c8c433086210b4494478d88b611646094787964a04b456d477f84d21f023a0c26910291b2e2a18e1e8d670dac4a7465988663f5a25bc2670cb10e960848b74851f16dc35986670d9612dc1d285c8804f009c1278868804f09ac11580271d62108c39c824f0b5a33342928f3f06e6366c6af8c830a063bac7768e8d052225342268def051d14562788d9a804f357c01344bd83523d5410d894b021e314a013c027049e3cfc47b40278e821454203824f004e0e3c4868421120623a465980ed085a12f434a83f105ee108c46444bd9a0617942608d7f2025009e127890d0a2a108c12788c9196603b46cd81b50366327c64187410a2a101c12782f707e61a5468185e5098203dc3c190130052171425e80270975145628a8741849e1ff228ac5150e811de61358c508e83093c4864515849e247c28a8f55049e246a28ac515049e13242f286610d82327c3a0882e8ee72ac45c6831517291dbe286836b1f411db63e6825d109512a62548fba8ed736dc48447678b6610ac2fa424384b6090a3b0c41b1ac100461cb844500211d7e74583151bb9040607f81008bf710ac3ac85f90bf61a5c6c3407d833201f23acc75f08561bcc6d4875911ca24442fd853d196a20aa3afc42b0de6368a3aec935196a21023acc5391e751d56614818b042e09c4660834b03f91d4e17b865d081a31f23a2c06d011d1cc6177838c858b17142a38f0d19520b146bf818900221c5c1848d5706ca0bbc059805e802332a40c482c50b8a151c7868731077e3e0c06e86fd00220d923a0c20b1ded1cf62e98fb08e7702347808c388bcf142c2f38fba8e7316b414d464199ee39320b6c16d045e190431886888023004467647378022233a39ac01112c11cce0088e98820300440804731802220c22b8c0110ae11cbe0088ef28617004418546e980221ba2396c0111bfd1cae0088d308e53004477a472780223b7a1c5c011071518de00886368ce7004433947238022352a116c01104591c860088e288e3300446d24717802234ba38ac0111a5508660088218873b00441ce470d802233aa37ec011195d0bfe00882fe8df7004464c46f7802231a2014c0110051017e008805e8cab14f432a41bf957206fc5d646b980220bb467146a5985e05140998b32891b1104246436d8a1a0db20cbc041032d00de1118036849716ec12546558b761a92280c5010ca9095620482548d1303846f543b585963a5213bc277076905f60c7817c8a630e647b4427584ea14c21cdc229073519562788d428c1716ac32a45598b6637f22a6c0311bc514c60d2854c832f02a40cb429f862a0a7a255c4ab17162e840a58aea895712ac6008133161d12ae09b813515fd090e3068c43044637d426f8242855339b411e40c1808601241ae80c1089a0c1c1af85430ee21d94024804306ba030422683070df61ae419c878306be13e429884ab0ab2109c66886ed0c1a1a2400d805705521dec2d6860a8d73010c024878306ba0304226830706be13e429884ab0ab2109c66886f10dda1834344866d0036015c152874906d614342ab84c109861dec69987688d1333a43a485b91ac61bf4025873d01fe1ae22acc04900860d74060844d060e0d7c2a3876c89570304024804306ba1134183835f0a8e1db43b2804900860d7421387830df612ac2b98cc30de6183c2ac874906d6103c37b45598b3e17ac3bd44ab8ae60124021835d084e1e0c66186f10cda191c2cf80c1089a0c1c1af85311b821bec19f807b0c16358c34487210e1e143c0ce820b038e15640b184c1098612ac3da46898b521ca2305c04900860d740608f2b0899030606084d798921d7a060c7650d120304204874881831a243b28783008601241ae84270182182c17b87070e79030602180490eca015c1f1801b0d120a9402380c106be140c6cd40c18a86151c26b8c23182e302c5868bbb183a30140c9809f00620302384cb4d02722c32383c0f112d63352305c73901e23cb44b58d790c151c066898d1b1bf51a26380804900860bf41af85470a621bec6e08ccb0f060d7421387710d121bc466885fb04d21c72344c76d067e1c64134808d0e3219b432580550092088437e850f04161a245e184b50ab11c063b28c490e021c163af840b0ef51c0602180490df6015c02287008dff012402280570dfd1c062f586ff8b06161c7b246fb89d213bc1af4615818603846f340878322185404346f98b06161c1e246f7808601145a28b05025a11a2369c133025e2b42367c45d17251aae1ac8f7c8d270eec6e74643800225fc18a8a5e8c17099c2bc857f1b2a17e2293c1c11c9913660088fbe853b0a1c165829c88fb00ac04c860a886b362c22640c188c62e7c1668041086a0c54560847d00a6194474383a307562d3406580df16320304338447d81d2))) (q (ReplayFast.packedGroup 6 0xe865308bf508c22e1205fc0bf0742150c1838523073902fe51a80bf07430dfc1c18c710e2902fe07c85db0a46086c35486cf07420fec5118edb0a86069c2b587210cd20d5c172805f011202fa354c37f0706017a334c21b0a46150c2b5835f0526396c33486a88e832074133874104be1dfa530cbfb17ee118c5c3481d84ce207252fc5a119092076134881c949716cc6fb85ca948728546784a41952e2a3c22f8a108d9f1b3c5204a2f945e290a524c05d148f036438a4a3f91d20f3c48f4a35946a4012516ca2d147d290e5f48b7d08c62f8a520ca411486116422d8c0e94832e5c5ce845717211b3e52086ce945f28bc22f846117c129160d38028948730542318c1a947f2e7c60e8459184128d68018b9b08ba2e52367ca3f0d9e2e62516ca2d14692906228845508a62e3a51fc45f08c2304251ec0b90e8928d65d0845f183d28be5bd845d16f128b62288455173528a657481451661288e2918cb0943f13bc27b856c94373c5c7ae46cd8b661b3240dc2671035286647984091189285e27984eb0bee159a50ac001052a02344264a138866099c7028c451b5128361a7888680f3009401080cf00f124e607889389407280c097812d15f5280e59f8133159d27fe17882ed0add0cee174833a85af000416b82cb14f127ce2d2886693e3010c024835c8313062401449ef8b52217a4f6cc8f19a127ae2908f2893d3119c307875893cf098c01b45118a221fca40dc269103522c61328036915f099c457483f9162098c41f48839106283a4f1c2fd03ee32724efd00713be2e5422a8c1893bf114c2308ba093bb142c66249cf82822b820f4cbb903ca07a457747878292052c56942eb85d61e1c09d813f15a51e1e56e8145164d0bae57f8b4302722da2159c12917f106fe17581bf0f0e04c415949c7938e28344ee814313fd26ae7d489cf152d269e4d389ab1f7927565ff8b4d028a2c324e9c01d01b1273e39a8cf08553166c154472f859a1cba298cacb15bd0bae07682ea860b0c1429841ed8a6e07b2043c03f010d27362a28fcc93971434784472f814a372203ec0ab00f905fe2d4817e861b14cc18645c38b861cba4e4cbbf16ba050c5e649c5961a2e7c0938b70936b2bd44e289b4938f271c095813713cd271e531812913e127160988135159d1c163828764938318545e049939812264c5e0415f98d6057c75049bd9636374c5a749bb811a33c24dcc2fd1df60d6a155c0a5055524ce60c8ddb179923562d885b30b6a16dc6a7893291a3234446a42af991a324c15749b789d213c40ff49b596162e740968b4a936303fc22649af9be6156a4d6c5090a1e1fca4bdc9ad12f604ac0988b22935b2d5c597813d1739268e46b8b5b166604f45d048d7934604940958b4e91ab235c46a49ab826a04c456949a9813e02ac57849a796662e840a38aea93472c9c0988b7286770bb419d49a184420a12270c4e11701267e20f83dc933b2cd40978bbe932f026c0508aaa87430fe41d0499592e2048a2afc55f1729264e2aa8c029317262c5e74889911227024c6c52f03b5262e5da84b51789232e7b788cb01b11e6e4c2875708121e6a4c3c409100d26163a687a5081a1e3a384c70916e101ce1aa80729307049c57f497f982e2f2c2aa8c22910f25fc443498185da0e324bfc97f15ba04b4593497f824e049456947978f2e2d724bdcb6f024a2d2a4bbcb2f028a2b9a4b9c30705fa1092047c06b011d25c61fb842492df13ac27d8338909b13ac27d834081a716642cb80d2908b21141b5884c92c301741ef494f85fa3b820eec4eb09fa0772003c0070632379a4a6c4ef18c5252e2748f4891a3132426388d0927714bc19f493582b605d2407ce7d1cf6040a37ec6fd06bd074e0788370839b074c0e64363901e096c3ee4025803e0d8a001c319000500860108024922300040ea897b147a29243ca8a168fdb0b8c63c40098fda002230bc1b706c7008c08140d381a61bea159c135158d0026159836315aa051458e4005824a04bc0988b6680070014001800888fb00ec23e40098062185c31183191cf200246a2447d80c200ac30b847d0c46082c03f40038c46000a03cc079005111f6488847c925f0d5c5e2492d96ea2bc40968b348f2f2dd40928b348d4b1a9457f8b8b025a2d0a3c6c78d0f2d06b60d681a502dd24a6590812f16c91d7e169875e924739ec04749118c52371a3f6c3630fda04cc0978ac69217242c48880a5013e2a9a488caaf01322b8a485c0a10152026c554488796b62bac09c8b328abf2c1c0968b468abb0b9c44344db8abe136c2ae48e188c22f1a46fc50b0b423252443c0b9110d1c3e285850f0e1d233e5b58b95024a2d1a041c1c10105232e00e808e910f39ec751459381661f322c5c0b9071913fe2908fb486c30d8444344f587561e221b0c3611546176c22785d90f210d8627f84f506c202bc1ad82bb0b26162c7e7805e910f2a1c509845b154520c616982870ebd0cf627584fb067918ce319829c85233ac421182908e57089439542919abe09ac29285ad04563bac77682911061212e2e183c4906308ac2d68ccd0a4a35bc2e28eee902b10ac6c487668c17088c12c860a8fdb2c7c5a9812d15ad0d8e1b1813f025204ec56443638566049c0928acc85d706fc1b1812502562b420dfc1bf06c60baa0dfcad5163a051c5ac407580ea) (q (ReplayFast.packedGroup 6 0x2154397805304fa1804321874106e523462b384fd8df63d720ecc4fd09d6076c0ec879b89e6123c27584910ada134237dc48f092238fa32fc41f022e043c227865f0df6113c6df848f092a33644448a0705a608e451c8675800200c450889d10ce91bee247849519b202dc16984f30922021477382130df6134480a8ab5140e194451c8a11000200c433ac1570c75197e142865f1b7e08dc444465f810a08dc069437591a2234a029c05313ee053c31e867506ea2882029c0010062014c31d865f06ea28123a5c9850f3633d4207874a92531fac02480450eb61d944948e38874f0e9c3ad479592b2045c0eec1dd0f29266602c827d0d491e56000848f14b62a944c48795144d081e27984fd1b7e081c3e0497d94b626fc1178a268927125424984250e4204620ecc85503b125a6000803102ae039c31d41d989fa13ac0ec8001052a123c4b4403b8076399c518445f9526117c546497582ae281405589fa8e5f000414a8a4f14a625f44cc872f14a1077e00080310c2618ec3108a0513b6077c4ba49f793ee063c4fc49d1944e063c51d49c393fa03ac52a499b93a2270a01dc0410076266a169c00105a60b5453e4a079cba39824e1ca0701ca270a510ca33031e2882544c05700aa0e324fac9f511fd1e261ee806c896b12d43c44969943a25a43f94a87888a032a540c4f309d62a042b44a8380ae17da540d0090ad929fe2908a7786aa150c1a78eb30ad929c65fc846317f919a6334813302522b723ccc79916d929be5f78bed08ba2f9a0aec5891c4e0572534c4910bb60c1c6d7409798be025a0f4c1e9177e2ed40f58af094cb13c468843c58b360f12043c09d010d016e297805a94c70b8475c476f898e1dba35bc5d10a7a067435b45658b6616842b241898982171478a8e7505820622530cc931a250af626682bc94af16cc77e4a49861a225a51ec5a906e1288e0c6823c941713242f243a997da2cec1d48bf08497088c1254a039a2a178c28c87f293e3131c46f42bd857a3c5210ac545042a2eba4ddc54313e213dc7fb857089ef13bc27b8566896f3fe47cc43f987f212dc5c449b190a22d4c0a48b1c8c9b0184326499182b6128a19ec001052a0cf24c3c02d00562ab230bc617081e206e47383cf1239185e40d88b880ef01dc30b497b91360f3c44748af93b604fc4c8485b90b60f3c432440188022d545c2813b16591e363c6897a8f331e645ad45298a52069453b478d8f1a22ba4bdc78d1735158e267805e836f06dc5c281b716aa04fc5724561868e158c2b08eb28a4f2dcc5f88ac3179a2c6c6068c250a4e00ac05180e900820b3c0cc8cf692ef01a472d818500510fe625b83f8925324a43bd466586b619941ae4929881e1d220f2c1e5032231ca1fac92902520fd2494cb6702662b6a25bc4b7125124e610b8ebe925300145928137163d22be5d084571729214609e81431655206e1e788c48cd32d6c575813f17150e862b083a0896f04a40928b4088032cf449441b7836e2d940938af8836f04a40998ad881b330040978b4e80db03640368737036e161427585eb0f22113452b8a911486224c6f8825d120106de03680d90f2211345488a0b08be2a2a06cc73500db01b4334806d01b223fc0db80271eaa3ac447e885111f106de036881b01b3100406c87230f2103662008cb3036e308420084b701ee0362298cafd168204b45c444b7836e01b425b8beb16fe2c544578be511ba367c59c853107560d2c5ee48af81d602a40a786390c5a374c6cf8b38896f100439184b700da37c4480825f10bd12de09184010e4626ea200c1b7080212dc7018790896f06dc25b8b7f08022d8408e80cb024a2ce225bc401023a06dc45781b70802047c25b806d1c0604746f8889304ba25740658939037e099c72d827116cd12de20081b7096e0474457c0cb12f512de0db84011c0612da200c0ed00da1004334c903087623720dbc669036d20fe1338f52836f01b441f81b690a3168c3f2483f884e206e40d8f551126240c13388ff1126240c47e87f11ea6217a40dc8ff1eaa3ac46b0859f120623f447c87e58a6a132452547df940625dc79347db84261dfe13882848d5309a452f46698e46113225bc9bb023d06de25b81b70899162e177858a836f06dc735461186523e4a2d3c901112609743f845118b52088c30844b780da109c4d880ed080324044498903096e2404449825b10bd0fe65ac813b16610e862b1821b14790e7e1bf838318e10ce63f289870fcd03f609180cd01f901b6036844d145901b60368a348607099c3ef4301915e099c3ed825f10a10b7e40d883e80cf0e84530845d08be2e0a032c06700ca19e20dbc11d073e0362036c06d01f30df41bb805e80db0c1c0368401069e0474065888680db03e40368a2d069e037c35240fd81b2048a036c06d01fa06da136d0171241080e05c808e836f03e452480d90b16048a0b0c5a70b52218207ec06d01f20364091858b145a03f418385db07f20d3405f81cd0e421cb40d3823502c101b6391806c835f06bc136820282bf096c19a40bf85ce0b84149406d817e14446b185211e36022c367830306020ce42ed806d042e30b44f5406d9d6e150c29083391cb601b40db85011e220d4c63782df0996057c2c18e9a8a230dec05f446184ba097c42340bf817e28d21fdc5190a2101b6282806d1fe5) (ReplayFast.packedGroup 6 0x156c104826b050913ee1b9841511ed101613384391e5a03c417b85791ab50dce20f8421080e13ec20284ff118e13fc17b889d01e210e41b944ff89fe230c44580f105a513fe28b8439007622641338a5f122d1016210892109f6105420f84071192227c48d80f1080a247c67287530db615fc6d98c5b11d20cf46c88915196a20ba27dc4150842107c2038c9f1b36357c1358cb3050a03b411080bd1a8e109c27f8fe509f6231c4ee88c289f7315c17b84fb07e21cac34b859f0dca1bcc67285f50b66247227fc4271b6213f649088c910d21ff412f837089f73fac473803b11c513d626084c71fc113ce6a089a689d73cd44d34001800229fa269c0010ac113460008610874300041d04079800201e225bc00113c501ce0008072839b00040e644b580021d1224ac0010d250c8e000832289270004355449180023aca247c001197508160008204872b00041ca447b80023b6a239c0011d6d07de00081f686a300041a8432580020c9222fc00118d911660008504886f00042ce43c78342342a16bc427080e0f1c7b586db1862344c4b28cd105ae20ca15ac287056910162d0891e87eb15cc7b543758002150c278850306e90e9e27884f90acd0dd653b835e86e725ac1f842c7858e24dc21b895486a71a0c7a1433d8b423dac37086671c010ce621c803a85af09dc4a242d388722772163c439124d0aa66ec8896816f0f6c7b5400587f202dc4d88005163d0a7e2d985ca840f16cc6dc41df826e26c20eec1dd03be050c09b814b15a9077e0ee83f516b204fc57441dd83ba077c4e78b5283bf04ac09a8ad683bb0fd45c441d984c219a20b3c25b0a21055e2178c86822f12dc1ae40f9808625da069c44f067102de095885080df163c15440538b4227ca01dc40d191e330c2b982f70af23cbc1f640318842232a005c5190aed000601d805700a60f8c00584eb0b0a17ac01d80d30016014c0188001052a24a4382884d020e329a01dc00b1f5201bc01d800b0e6a014c000829509fe33c2037c06f00163ea401d800b0e6a014c000829519e240244b7405382a600c60058001052a123c248849500a600c40238049150602dc5048a59141e1e843d48a0102ea397c3dc840f142a1d3a05bc031022e00c4541804513ae010c09689a48063002c05b8001052a00c44b782ed00a60f8a018c00b00a612442478031148227d2018c0f90016014c0008031091e13ac2488a93141e2a340ab845f05aa03ac47c87630e6a23ac4b1890119e2290c2068df102ce1a3c2a68437074629e41a98a9a82cf123c24a816702ea289207cc00b00020a54247849109a213fc05bc00b1356014e07c80b700a613cc02484fb008611cc1b24117802e005424787270eee13143b440d38fd62a0c0248047008a002c2488a93146e29d471c84b4816f034c07c80b709fa13ac27986b90ad103e630080d392be02de00580b7090d01be37d8aa480772a5c005c00b0076015c1f1800b00a71fac5418049008e01142488a8f13b228ac27a8a7a8077002c02480450b1a165c01d8fcf1ff60e9a01dc00b150601240228057091e11b42378a170fd600ec3ad86b112ae21f43d8403b8fd62a0c0248045091e12443c587af0f6e33ec358400b89d616142f6803b00a6044c005806f14da0e7c07c8a1a80df014c08b85990b0a165c01d858d00a60434202800b067a1092029c1df0506034c01d806f00a613cc27d84d31b6a17da07cca9f1422116454740d38b3216142cb803b0b1a043c202800b01a60cbc4b1842481a7002c01d806f01f2123c24a8cd901a613cc275856681f3123c24a8cd901a6123c24a8cd903b9034e4af84d31c8a25f442f406f8076002c27984eb00de40240ec406f89e613ac2b68a1b153e2a1422d8a108077077c14181df01a6134c3ca81df04fa034c4b186b909a60d2416b803b001601bc07c849280df13cc269848f092a3364087832f03ba385c67e8dbf1a1a01bc50840d383be0a0c27585850bda034a00ec01d1651034e39b81df0016034c3ca84f309d6159c4ac81dd954a000414a848f092228744be887881a7000414a8a6b09e6123c248895f09a217dc719855105ca00ec7738cfd10aa034c08b85a713fa055c321406f940e000401881570c26077431689b300de27920efc4f309d60764248848f150213420eec8af025204cc4c741d98ad213f2005c00b016f02dc26984eb1a0e13f2069ca070ce902de2758c7b09f9002e05b833d09e6002c000848f09d612444af8567154a2a144c4887d062a0dd205bc117001613cc27580d3091e125466c895f0ace296c05b8001052a29ac23d844f04fa1ccc01d841f021e07646c08dbf111208e410341d9944e13cc2758567202a26fc117896910f6283a069c00b08da11ec142841f021e034c6df8237037d034e04280d3058e391a005c1530cbe076408683730016014e4ac81dc801717dc172803b0922123c27984d11dce215467e855105a6113c63b800b1336077c4fb815700020a540ef8053029e1f4c31c818f0c4225e44f0829f1465190e1698001052a293c4e1805286e70764086865f0f36123c4ac8911203213ac279856b12ea113c1428a73046e0b4c247899b1106077c43e87ac83b3197c2108737023207641b9860189e613ac4684373940e0b4c227858d09e6123c24884d10bee154449c8ee7042e33f4172890b1472))))) (q (q (q (ReplayFast.packedGroup 6 0x3a7a073c107156d02b65ba808f829a0fbc4968b3502622f341a78bc708b60cd407380ad17962384047814f156e18f418b8f58815b05341f78797015a043c55b40ad87de05343cb810d162605341f7892d166a04c45e6834f178e0cd407380c31ba618b431c814f089e118c5e487ed1baa2f147428bc0811f0fbc59a8131179a0534496899d0f2e29340568cf31cb6042c1aa835703f607e45898bc5176a11740c78ba7039a023c1878323138111761f78b35029a1e5c496810b1626030c0988bcd069e2f1c22d8335007a3eb222dc2cd125d0fbe0a6823705090cd6054834f178d039e07180e7166a31dc58942a7896a147415342d388ba307a0f6c19d041607b2147c6f10dde19b433385571fce1722116c51702c217a20e2cbe717e2116c5c041a984b609743df418983121db412f825b0fb10626454880704b221d204bc51908de19240e240378352240c01b8893049e00dc44983350312240404b885e831306a4481828f104a00dc449853b0a6e23ec47e85bd04dd025e01b8893045a03ec07b825f18821b8c3368097031223f204bc1a9012d062647f828f104a141c3b2820b0d86237c0c488fa845b00dc44981a91aca240a0d4c28f104a09a429e803711261d9411686e911fe3fb42d985fd0de206a43f882d3052223e2169c28f104a067468188ff006e224c3b286e911d6141c244873d117a108c7aa885f141623f20d4c22d11fe00dc449828f104a09a40d4852d052223e46cb84bd11f908b601b8893066a0a3c4128765006e224c11684070e4623ac21c89011db2217a116c22d11fa240401b889319663cfc07682d311d508b6480803711260fbc203822d1e7e1092116c03711260a3c41282690a0e1d9411688eb0872297c47f43ef806e224c7ea885f0eca00dc449872311d610e4480828f104a0fbc6788cb91db21fc21f7c439051e2094134803711260fbc36d8d7b066b357c3f8428f806e327c44940979e6e240a01bc85f1ada240c11185d504ce00dc46e85bb012e23f429a847b191a23ec37788ff0b4a0a3a04bcd6d120600dc46e85bb04ce088c04b84bf1201025e6b68903006e237421d85bb09ee23ec04b83350fe113de27d8f6111d5025e7b78407043635b428f89030a0e14fc3aa8baf104a025c7b08c7f06ce14f40d0807b11d61b5c45e40379ada240c283803711f611ec47e853f09ee13f4480851f0eaa209429e81a1066a1fc410d8f6f175e025c63f840708360d9c03d88bd11d63fb436b43359ada147c3aa88251206096419a44fd89ee35b44818267044612fe4f7825b097d13de6b684f7120511ee6b6890308f613de2d988fe88f735b4481853504ce088c646817f0dda24046218e050fe237b429688250be2364447540379ada240c13385b9006e23f464686ef0cce23fc2d28e00806f13ec475847b104a35b448182670a0e31247b08407006e240223dc4fb11d635b4481826708f61fc47028ce10dce31242038d7b09ed11ee2ed830708f513ee6b689030b7214e411180f10bc210e412d82590db224043f888250bae09c410a44f79ec224020abc8c502ae13dc1d884c9117a10847ce8f6f09e2215c3f18d9b0c16222a1d8c8bd1f12230a0abc8b90762231422785f311860f747b08156876323141e7842f0b76330c7f186f3117e3b2475888bb080e0ec227bc8bd08423ac445f4157889a055a23bc43304ce096c23b82430db61bb461e44f387161c342b644e78912132427343b18d2e183c3428e370762119a277c2231b2112362648e0688f30a0c352446f8a32178a1fdc9a9014a396c55b43f9907220f44208fe310850f660d58a4483e70e040df81f31a1e0dd61ec870c83e712340df41d385e213dc7fb41bf837e3cdc7e0846d040106fe0e9820112c206fc1358d5f193e26820dfc1d3040211e42368415083e101c0df8d9f12c20fe40108f03004a367c1ed896104e236041428d7d02de3a3c71085cf0dc21b6c3338c3109fa245c4d3807103e61cb433286c509de16c42568375198608320dfc1d3040211e4236841f12c211bc27983fb037d13ce72d809513a60462237c2711b0207740028dbf019604621fdc9611c46037c328835c86eb3fac10641d3870213cc242837509e6121423784ff0a7e3b9c35783fb084e105420381d309f513fe10b8cc104e2062c4db41d389e6074c24244f388f211b427944fd87963a3c2e68e2111a913ce1ef82f113750fe627989a283bf30045c58131168500161fc81df000913760d48d3f021e3d12237c46f084e080420a841f080e13fc1ba81d3883e10842038f7907b6109c16b81d309fa13742208371117113f644f80f109f9074e46281d3113513fe20888f711de22ec21485390a2e354a1bac5dd1b3613c41ba8a651a0e087c37b44fb89f613fc282826714bd141643b89e7106d13fe40c86a9115513ee453895310e622c441944cb8a3a158c2b343719a720dc4078888e88c30e042208d4686e7147473984cb18f6133c33942d788c21f5412d87c8842b085423d834719cd08067e48421082a0dcc47a8373082a23c427d8373082a101c16b84111ed61b6c61886e30cda142c29a8cdf09fe109c24283670aae13041008261028604dc0a484ab16b63f0c59942019ed61b6c6188e1d0402249227fcd131fae099c45342d789f60dcc20a8411080e3dac371866d0a1614d416b848506ce) (ReplayFast.packedGroup 6 0x1342dd805500360d9c073803b041202b2073c01500ae14343878d710ead02b600a80470086012613881fc807714d44d74017993e005606080550032006c1bc80ad002a005c01d8748802f005c00a80ad0032006c1bc8381009a030438f875104d2103432a401781da00640a980e6802b02b4096850b00360d9c060853500aa01342dd8cc30de219b42ad8019002a378438d820b1abe1c0a00ac01902a6005c00a8043008a01240818886809300640a98049035f105421f8480825b006400d83810ee102b63bd80578032054c0fc4055818210e4060843b084e00640a98049008601143c284150f3a26d47ce81e6809b01243ad401980921d6c060804d009216ec2138037035e006c1f083670086011400c8b49025a0514625846a809b012401b81af00360f840608433183d0126022804d008601240a989a680930124022804d1ffa0f02026c0c10be6006c1b38047084e09340a68153045e013402a8057079611140c98ccb0e9602b4234869d186233443c98fa30e9d015e2228047018217cc12681530092011437c81cf00ae0154026822f029a109c00d836719961d2c05684690d3a30c466889650e3a171c1388d1e815b1e3c3a689ed0f4101561268153045e1e94026814d084e006c1b380550de6183c234844519961d2a02bcd85032501560608cd103621ee2026c04d049a054c0218057003601541c68f4b101e02b2026ccb30036015402b824d02a60e347a5822f0e0a010c00c8109020e011c0228ac117de2eec4ea864d05020132126c05708820f8c13d8441045e006c02a834d068a09d407380151e96005c081845f0bba010c02281cf1aaa0884142824d08b20cb43828ffe84f7006c1bd82758882039c222822f0e9625c402180451ffd039e02180e6845f006c63f86ff199a2a220f3c40700360de43bd81e709ae1d6a0f3c40d0e9103066b68782803735b40218045045e030400d81e7134d006e6b6822f0182010c02281090035079e352888704d6079a117c0450086054c4d3843f008601140a986a500ae221c02a826b101d07e602a8017084231fc7b78a4683d7011c0218f4e83cf005c00a8656839f01240228591078906c602480470a8e3b120d7c777079e1d6a0c9cca90899063e18383fd0212315207ec0fd023d062e046894e830f06941ca416d9982123c1a381ae82b710ac34a86f1075e0fb2086c5d904ea0694249827a81c729c45c540c79716260c5b440518b8e336c0c58c290a92061c0d882c30b861cb406e8da080332bdc0288aeb0032041c056c045003709fc17540199eea2aac0288aeb008e2bbc0228ad300322b1407080c715da02b40b78ccf0372006c05180e2815b02b455540e38506001a056c04515a6011c57780c715da02b466740c7838605b2056cb01008a2b4c07080c300922c0c24b808f8c660352028c0491606011c577804515a600640a680e3011e2bb40b78ccf0372125c0638aab132e3dd4562801b16020a1c086819300a22c4418a80ad160d04360248b0316020b2c0228cef15a5006e0248b03008e2bbc63a84a51622064c16886d5061e006a063c08f15da00640b7804715de02340e780070322029c063804515a60124581801b16020b2c0f3401b8036015c152408f808a2b4c07180491606011c577802f031e0434580815b1eea2b140b6808f037218c42ae8197160d056e0238aef008a2b4c55581c302da031a086c04715de063c017804515a6038c0248b0318ea0b2c0ad8aab132e070c36a861302da0c643108ac5161a39540868adc82b7031c0238aef008a2b4c0248b0300aa015c0b681b912460c3c30a40e7808a221a063cf75158902b60c8800705de02f44cc408f845e1a22030c5431c5d001e0478b75000e013459a8b5d02760182026c08f16ea001c59a804d179a0524030c27f177d01360738bc9011e2dd40a88107156e001c59a8105162603840638bcb009a01845e280d50c62189433580ad178e0b3474f87b315e22f040218e82815b02b40738a6d1791039e0478b75000e2cd40828b1301c201340308bc501aa18ac31a8dd6809b023c0268b7480c3023c5ba80c7009a0182063c08f074901860478b7501ce2f2c0478b7506ae2bc40828b13011e2dd40038b3501c2042c1a48bc6809b001c59a80c7018607e45ae4007809a2f1c05d8c7716260184083818102122adc5788bcb0132016416482ed05ce0b845e48bc1178a03a40034061809a2f1c63b8b1300c203a45e482ed02b5018663b8b1316ba03140268bc7008a13645e7815b05da01820adc04d0c6e2f1a030cbc905ba2c4c17382e117822f1406a862b0c6219bc335829d092e3fbc03083a301270f5c26282b480c3037c0118172809b01340a68686809b31dc0308b13177a32cc11c8b5d177e0544049839b008a017c1648bb5007e0d9c0168a4d139204fc7388ea9092a2bc45e480e902b62e9c117818f1e0e18ac318861b009a33220adc1eb003e056c04a89b7092507ae2518173094e0bca049cb5d177e09041b380ad01be01bc4e4813f086a2bc46ae86511b2626dc66083950be2069440987b506022e9c117884480c306045788107156e04245e58e9f0c3e18a403080a5047231945da81eb0125060e0ea894b129a14a2026cbb5149a01341fd89a903c226dc1ab817d0306124c5d38991131502b60a980ac83f30414589410b9b9a)) (q (ReplayFast.packedGroup 6 0x22401b842b0446099c078865912d61bb47c68c43009636446b8882a821b14b47ce404d811214b42d9810d0ec2106c2d6815f1f3a03240ab86f10cda0134025816d1e963be2026ce07098201344ad416d883617cc0448f631ac63d2c213836704320534756415f81121324086852d0192055c3788d030cda37ec70382951dc6012a0abc4331a25043629681c9021a03242d180890992142429a876708561bc43808d030cda0a5424f8e0702c6012c2118ff4821b072404485350a5a03243b386f10dda043433681571886381c44a88610096088c7c8410d83921bc40ab810d1129055e04485350a5a3894758804b080e0ad4064410d8dda310c044886112b6088c6f68f8e811314b404480c88183161c2c182b9077d0226060808909f203bc10e804481133f1c04480450a8603be70b82ef1dcd03060778f71039101365348547060e3c540d3804d05820302077c0ef1abe2262077cf6f0846012c29687071f1a246c34c810d19c220a4277886280a306fc243404b809635b4464404b8096207c0288c9f1115014642b88c50b66012c40f800f0a6a08fc0bf8267118e3d4c3f181a50a5a365c7ce88bf05ea00da005c2670015012e462800f0096231c285853510ae09a402885ef03cd012e025800f118a132445f852505220bd4064cf9d006d012e462800f10ae09a42d28558801f230c0af88c30096147c007826904ce207c0b6888a801f2314461885702ae230410a888b019222fc262800f0d4e207c4e687e28193012c76688c2801f215c10a888b0446055c4608539118a16d42d2848b0e861d1c262827508660bfc25c86810d921b640bd80c9051203bc078800e84eb0ec402542158096215c148826b1abe366c45f87e3126a334a025c04b103e231446382151192055c46085b504d214ec42b817f00a2079e191888a8097012c6c988c88097231c46285a102ae23042da88c30a7209c464f888b04ce012c53381e6842b3cdc46141e7842a1f8a0abc8c302ae079c152803683cf079c4648857057a09d440f42bd8eaa147c463847704ee222a13ac1e7119210cc29e81e71192055c46288570b4a35fc2608a4a83cf30ac0abc15702bf3cdc4644157918a055c46388b90b6e215c0f3803704ea1f8c6af8ded1116057c40f42758b4a146412f8c410e221b8429e8667103e3c3c36f41e790ae14fc1c08ee70d5e1f8c45f8c410dc6340c2f284c1057a079a01cc0390a7e09d201cc53f071200e2191cd5f0fc50b46796857f05a10bd64458857118a088c2d68ec903923334758842b1186101c68986ed1946310c168c2671ae50b2e20482b585ee0dac3de41c9839223d413288f71e6e23c415a827306162244479841105961fbc12e846f0dc2199c2258f9b07ba0b445e9826310450b2e0e488f505ea0ad61328fc911ed09960e4830b04ca22420e4c2b50616224475888ed10ba3dbc0e487ee856b0c2c4488323006e23cc6b688f70866099c6d48d6d11ee0ad419a88f1199a23cc16587ef0b3e16cc37786670a86385c26085ca866b0ad46b688f711e60c8c01b84070616224421982670cb21bc433684231176381c62c84c1098e3e6c6bf88ee85970ad46b688f711e60c8c01b833511e214d41a286f10cda108c45d8e071f2e0b2c1058822868b0c2c7ab8890839306e40e4433583720ad41858891199a16b442e88ed039309640b581c8856b0c8c18582b486470c2c44884211ada099447b430b86460c2c196c4210ef10c2e191829111da23cc0138c9f10460c2c19688f104d237e2196c32311e6009c01b830b0b660a44476824f10ba327c4118007043605dc3f7843304d23d6c0ce816b0d9a1bc45d981791a06064c7a188ee86170c8c14888ed004e23cc2d9885d193e208c104830b11e233347aa851f0b12108c26e88bb0fde3d6c0b586f11a063e1c2a18d188617327c411820b06150c8e6af88f5193e208c3f7819d11e6104419188f10a6e082c42e825f1a52237c04b89f111da13040b188ef1b3632cc64185c509e206d40d980f7097612b41468028864723d43f788f308220c8c12f885c864711bc36d8c31193e208c79b863f11ed0c2e6af87ee85ff10bc36f8d3519a10bd62ef8d5f056b224415a8d6d11ed0bce6ba82f509cd0b4601b88db0dbe0b2e26084c71bb223ba132c26504e223d442e825b04ce2f62132c8f51046099442e860719c21bd452b88f2856b23d401b847710b90a9622082c480a316942d98caa802b005402841f3802a07ca14ec01507b10a1e00a84ca850300541b9427b802a0dd2100c015040109d600a84f2837f00540df424d802a1362117c0150df9086600a878883f3005463841ed802a0e7a036c01500d901e600a80788203005408041eb802a1ae20f3c0150ae1073e00a86e883630054185412d802a0e2a05ac0150169039e00a87228183005439040ad802a30b202fc0150e31015e00a871680ab005410c404d802a0e72024c0150e19011e00a82fe805300540144045802a017a021cb491666118c5a3401b8a1e07b200cc13115c1005e2a08458802b006c00c80570092005c00a83810f75005602480150032054c06080470086011402a81eb03fa002439f821301da099c385869b19c21bd4026405584e20052026c0c1009a16ec02a85f880930054021804700360d9c0608055009a16ec056850b0076082402440ad8182) (q (ReplayFast.packedGroup 6 0x34b41a78af70266082e11b8bd883cb0d245f341d19b7e29740e5c1cb03a20d420ebc34f17e1011e0238f12838f0d5c5ef41c38152026c5f3834f15ed068e09e8b62830f2fbc0848b6282d32ae40b48be70346061c16e824d17e5068e051819d85062ef20c3c0e9005a05920b4cab901d200b416c80a502cb00fc141827f000e00cc0f28bd882c70aac6e5406186560b9c05c8061054e38ba07ac2ed1ba103ce1f481c8812f1b8c37883f5198501fe1c3856e80f7125c1f2817500fe227c4348497041a01ec04b8d71105d025e12d822304c609146de890280ff21a46af807b07ca006c49087fd00fe246c04b84c3122a09dc694882e812f24843fe825f02d616ac24b809680ff0f9400d89210ffa097c0b585ab092e01fc26080979dca19843708a0280ff0f9400d892104be05ac2ee85ab13d611cc104819b012d01ee03d8163098201fc48d85431c2d01fe03f889f10d2058c0258513098216ac261891501e61b6c64d83e5003624846268ff081e70f9400d8921081a173a03fc8c900fe1b6c4348497030e067203fc16302d2126c4348165093200bc03d81b9092e326c46482f70f02068c0ce840d04b6061c51e8c3f0dc603cc07a839100fd068e3c0886902c601ec0b488c918b6126c0b28499005e088c0dc85ab092e12242e981c7038616041c8839307d60f9c0ce82f70446096c0c382490dc6068c03fc67d0c120c6c18f8623014a01fa0e1c78105ee326c1f2857902ea10340c383f30dc603cc07a867d06360c7c16d80a50386394a0e3c78110d2058c03d816911920bdc64d849b02ca12640178223037216ac24b84890ba60f941c781750b0210340c383ad07e61b8c14580f301ea19f4304831b063e188c0528e528387188c3318609051612cc15b419d87ca05d20c3c40d04b608b20b4c8c9092e0f940b4817582e224820b4c869044616ac24b840d04b608b43708653046101ee24b820d10d2125c1f288c9004e05a40d584250ffa05ac490825f175605d46f480ed00f628f20b4c7fd004e21a4490825f10d205ac464815302c6125c2068169123e13240f9891a82d305dc5d541639192058c434849707ca05c4490840d02d2245419e891e82d30f9424b8171124205a447485ab192105a61f2849702e224843be8781030e05a4152890282d310341e182f70b560dac24e8f6b1a023e8c6b38575052e1b8c0b4869f0d7e19f423484db13960db40758640830f0a9403d416390d2246c0258187124210341e187fd02c6096c44f8d591db9058e20683c30ffa086c29185130b5617a437186db1a06316c77281631dba075c44f819b044636320c3c49707ca05c600d816d04190436227853505ee06ac165815a81f7319c025401b865a05b401380fb006e006c2848489061614d42e8810d009606ac1b582f702b619e433e866d063a3e5c70381bb09921fe2086c027006e10ac28485350a56319c21185891aaa04343b384c90e021bc414a866d1f6e155a086c0370a1214d42e887f910ca20ac0b58fdd033a082c3788ecf1a06191c33682f905f612840e3875f0ab5006e18580fb021a009c01b853502da05c40258c670522160c2c489091aaa1d9c41386f102da0a443f9820b004e24242d989ad04d2320c00d8905055d05c601380370a6a06ac1b582f702b61ef433689090fe63e5c40a820b01da32f4413410d804e0c2c07d8535089e1ce40868909135a1fcc2d98215087217d437880c90536054c21084e90b061624628828f1aaa09844ad801b104d03ee07d8515019103ee013830b02da113c2158171009606ac11f8ccd18be16246aa80fb121220ac3fc84891dae14f40ce873d0d2a1bc461f85791ad103ee66685891aaa317c013830b00960bdc22781ab02da16cc07d87c30fe614f47ad84891dae205437880ed1b321cf207dc027199a16246aa8c5f1eaa012c185842b089e05b4127825304c208ac1288c3b02ea03dc07d810f0052061c5618bf103862eca0c3c1870899094e01385b305ee113c0d5842b1faa356a11fc9170fee16cc64f851b05ee10ac7f288290bea1adc376857d19463e120b8c027061610ac227816d049e108c63382911eaa160c2c48907122e1fdc4318d550b6605ac7f285f50de2340c2f28f430982243c2a38d7f02e20f746d3844d176108562d285a310c1079e0da80fb04a506ae2048036834309cc3024187860a0afc1568f2100ba14020bdc1ab061211620b6cd5f009902261f882f7009501ee2168036809b01340b6807b011214b40e4889f08360324764891f121a05ec0c3882e82f7132428485d50a6e06840bd804b06d6155c3608c490cce095c474417b8a1202346b1836705e501ee0b6804d10d2227c03d804b08463dba03dc91f011214b406482230ba60bdc1b5840902f6243403d882f0a6e0b2c0f3407b88120dac17b850d0426363c03d831d0cf6326c7c6417b8a1a13240bd882f04261aec6c7816300f619fa0d3cc27023d05b67b7810d006e022429684230836072402585d305ee05b40d38865044617b462f858312123184415853703423b3c0f3c65b1b21069e044810d006e106c0e48423009605b429680370846012c20d81c904aa317c7e985ed0b06318401b84230096106c0e4825506d6143417b85d3185620840bdc5370342139a0b6c89b04aa1eaa0afc2670cb10136026889b009a21947b8810d0392) (ReplayFast.packedGroup 6 0x4f438387d5102e00f461a413d8a3e09c47c08cc1042e0934142410b804e042c7b08264821707240268117004e00dc085813d0282284c3fb41419d92013401b8027022e055c378866d013e132470384170095027e04f87f2827b3b240268027006e10cc44c813b822e009c2d98cc30de2340c44a811714161f52085cec9108e045c013826710c60d0c430409f912a027c7c540a7804e045c17b81ab021a056c44a866d0919009e0b68d6d004e029c10640c9887e104a053c16d1ada1ff4013810b1ada14940648ec91d62101c44f88690392067c111825905ee029a09cc7f300f62022099c7f304b22182098c89910c609643fb410b804e04c463f816d18be2164085888c8263125c0988d6d02e104c620d8f6d02da125c3d341219862057a08bc865022e03cc0b687f8822f010444d410b8fe603ce12c8002818f076406340e183fa33cc0ff40db834a076c276818281a303fc0d8407180e23cd47f480288197393c466901111b1030e02482f103d6087c3998116802f176400b40b58402121a057cebf023d02a60df8482814f335435a8d8c814b17ec3768c430eb21a5c16840a18196367c08c409f84ce225204ece091e4215ba04dc27d08f1026617e84d080c70d640314087842a1daa03eca0d134501ce04e847c80c702c4039405593be169a027c995023101060e7801a807b099c1348816805b14dc299883a801b02340ea873b1e3e0b9c02a400380062cec01e800d1702070c031400d805a2fb40018b3b001a0ea41d58bdf026600b45f68003167600341d58bdf0752010401e400d807a000c59d800d15ee026409c809b1571003601e804f005a2fb40018b3b00fa2c5c061800d020e042455c8bef014a2f9c67f834f08a22fc2006c03d009e00b45f6807d162e000c59d8b63027a2fc40068115069e29bc737400d807a2ae4052800c807f0b9c022403d807a000c59d807d162e030c07080d50c5618d406d403d805a2fb40018b3b00fa2c5c061803d07520eac5ef803f0ce2079201fc003167600b45f683ab17be0ea401f8b81010e2fcc0cc819c810f000c59d807d162e030c070824d05ca2f9c1ab80b515ee2ae409c810b030d00fe0a6802d17da000c59d83ab17be021c1d4402d813e02845c0803f089e000c59d807d162e0384016803d09c204940978b6317b20ccc00380a90c7602845c08003167603cc5f3813117e2138416681c68143054c04fc09f17e2000c59d81a3013e2fc40018b3b014e027c5f8812117ce04245f78453006d027e0908be700062cec03e8b170186038404f80a1015e38640838af71572042c06840af8142027c0908be700062cec03e8b17018603840168b8109c204bc75f8bd9000e0d5c06a8bdf0c62065c054c191046a2eda050c00316762d8c0508125170102860508b62813f000c59d80a9015e027c5b140af8152041c55c810917de000c59d807d162e030c07080d50c6219ac0908be702162bdc057835717be0b343d98bdb05d20112054c12117ce000c2708003167601f458b8b810152078406180e1007a0354318862d025e193c31c8bd9029e07d40fd8007176e06447d6836f041d048607980bb85da02ec02240f39702000c59d84e10262075a053c131170102860018b3b013f04ec13f8bd880fb01f40828b6300062cec09d8bd904fe01f204dc10716c5021e1ab84e080fb2e047828b630006049459d406382622fc201fc0a900c62f9a001c03f1702000c5f881370415018e05380a101362ef455c8af706f2074201fc07d020a2d8c0318bed007e2f9c16c800317e2115c089811117de2ae418b8e9680fb018c5f68b1701d200fc5f382d900062fc422b807d07460f543468621010e2d8c083818102122ae457b8e9f17dd021e5f68b1707462f9c16c8bf108ae39ba01fc08716c6027c0898b17018a018c5f680e9022a2ae405d824d050608e40228bf3000e2edc16480a3033200fc30c409f810e01f40018b6317e22fbc07683ff01e501f60a9807c80c7054c03e83b900062fc4031810716c6027c1ae8e5b04e2050c5ec406380c62f9c04fc2ed0c6d018e04f8b631572018c03e83b917be0e8c6ea8bdb076a189c745409f813e03460848bee813f31dc2038121010f000c5f8818115ee052c105407d81be367c5b1800317e2034403e80af0ca2364c0c7879080fb050457b4041813e0792006c34f17cd000e006827f17b2010457b8003027e2d8a001c04115ee003452e84951b3e39640828109020e0ef411c8bed162e2fbc5ef8bb701d20b3c55c8099130e0a0c0b28007010e06440dc800302ee129c5ed4041801a02bc1aa8a5d03022d8c02080df0196008c3288b17047207842a78bb700fa11c423a812117da0a64315861b02fa2eb40e6816e80fb003411c8bb701be02bc328854f01962c5c11b818106aa0eec141843503fe100c0d287b5022a0f740b48bec808300340c08b63015e297424a8589076e0ef45f68bdf050609fc020800717b209441168113022a2c5c4c38ab901d2018c1a7844b17ce08c40568bf30ade01f42aa81e105bd08b600683b717da0ef45ef82cf074606045b1822d1cde31dc58b423190622f6a116c34f14dd03ae21a82730899003600680eb170104ce1ab8af681d7367c5b181290415003663b8b17076e2fb41de8bdf059e2e0407583a302660f5467f868b001a0ac2099c3b71702)))) (q (q (ReplayFast.packedGroup 6 0x1b2c0a0401d84fa0a0c0028039003600dc00e81410141007601c801b006e013c10d821704fa0a0c00e80e3088a0f7201cc37f009100760ec80028037013c13e812d01a2014429e85f30436085c10f8283041202bc20381f301aa3ba400e801b007207742fe86f10dda192c6518c4300f607bc363809103122bca01ccd9b09e200e41d340d1882a02ba028c0e1088204b410d8217050605c406e881701a20142070c12d0506121404a89ba81bb06a400140db837e006a069c1410431013e06d80dd006e09f42df821b0506038407c804f03d6311c07f81cd03860712027c04f006e038407c827d0b7e086c141878d1a5a0fdc35181c2809f03841cb85db043e0a0c1d081ed009e011417080d281f3176c13e85bf03ae086c14187290142134c63b87de81c300dc10f8283028207e41bf80a18506086c51a80c31b7e028206ec27d01b616fc141827b025a121c0f9817c81b709f4141800301b60e047bf80dd015f085c1418487015e030a06ec443037e0a040ba40db85060f7406d82190282086c13e80dd0202070a06ec27d05060f7406d8219028200dc51f8217039a03740278e5b036d037601b8a3f07ba2a1c20040db806e087c14181a10892050451a837f03f1035613d846081a70f0411d83be814324e408f4095843e07fa02cc21704fa0a0c04a821f00b2026a00ec0df003a0282068c21f03fe07ac1d38d9a8127024c12488648127072c432408f81d20354315866f011e0b5404940bb853a263204ac0051d7e0a12042c6a51cb2031a041c54306fe074c3c6405d8146020a023c43303a100d609987d704b61f2a019c42701a21e42012cc01161e05145a7401f82a602ec1ee801f02a2011200fc5c7010a0a0c0fa827f0796053402e82e905c600dc7a685011b36009463b83b3076e0374119836106ba10dc72d80951102015400f8047028100962b7844b000635fc01b85c7004a08f42c485950b36089c11480d3041e3cf421380db1cb6075401980350385036e225822f03d23aec40b81a903ed00960c68e69004a0baa069c15d1a9902160fa82830ade09fc1e5814d19ae327c0018151008a0ba401b80850386036c069815900663d3401ac4330356062423381df0d3e099c0f281db0c1a00d43e340d385d20a0c2b789b7026200cc7a68f2301a605044bf820a81b70a0c0888107022a0e6c06d81fd136e32846df40db84720bac18280f8810b0ba414180db034a0444083808501c20e6c0c280a6826306b477840d381a6073c09841f582a207fa0efc42b13d106ce2e284ba80df07d401b40399b3632cc1358503036a06cc07b8029015a1bdc01c82931e820e64037406980d2077a0e7c1cf01a61034400424f8cba072207fc0ff0281093621985648497090c376825b0af6337461e40af9cb602ba124c25f04b20642122c44100e108fe1338d4884630974001422d8b8209ba054c427015108565cf8fcb17fd084e27589a2841f10dc7138d4d095d08360ab887704b6097c4558d5f1011082e0ea807500661fa200cc1470031080e7ec81c883f307e410d871484030b0c42541ff85e2011200dc01b058d00b600d802c809f006c02741fb803625ca0c4c01b031107de00d83f883eb006c40d41f18036185a069c01b01a5079600d830083bb006c40e41db80360c0a0ecc01b0e81075e00d826c83a3006c2d340538036014a0e7c01b0fcd032e00d80ca839b006c4b841cb80360d8a0e3c01b0eb9070e00d88128363006c67841ab803637c20d1c01b1a4d067e00d8930833b006c6904197803620d20c8c01b1165063e00d8852830f006c4a84183803622a20c0c01b128d05f600d892082e3006c416416f803625720b6c01b12cd05a600d884082cb006c421415b803622da0abc01b12a9053e00d88748287006c3e841418036109209ec01b0f8904ee00d88068267006c3ff41318036202a095c01b101904a600d8940823b006c45641198036247208bc01b123103ce00d89128193006c47340b18036219a04fc01b0ff501ee00d889c80ab006c2d7404d814633e2002c01b00f6271c0ee800519660a1405880871cb633cc02680c9013e120c02a40c9834a084c11c80e0813f36041428dbf03e20c9203dc07b013e04dc0a18b50813f2ddc0958b5e80f701ec5ea408798ee046203dcb6102522dfa020c01b0082257421889368083006c219843b125500c661082d31831009e03d887e80370104210816d0e72021c013803101920f9408b801b02a63e240018483084e04c43f2809e819305b401880c90e72045c0a98421090e120c1e584270036009c7c480f30fe6228c436883f127903ce7f188a510e203cc4014031884205b420e815301fa080c05c80310239043621c81c881f7130426380fa821713042638dd90f9d03ee154881680e3327c6cd8cb3190608ac28181b501ee01c401482bf06c9036613380f10495029e1828028807f14bc046811f0506054465b894d007e0d02034c06901b22e82034c149026e2cca026c069009a029c0e58b28814f0cc4190808d03ee0882026c37b0741010602080fb108e03ec09e8899014e319c2d680fb009a00dc013810b085604ea053c0fb009604f401b810b014e226207dc027006e042c09e8247009a009c2158117026204cc08685ad01f504ce04387e5026504f67aa8407006e009c085842b022e16cc0268c7f0096) (q (ReplayFast.packedGroup 6 0x25341518340801b016c011840702e6003202dc08d080e016c14180fc80b714bc0468407129a02ec150805a83ab07540f8836b1dd23ab2038cd6d00e1055e6b68156806735b401941d99ada0832013cd6d004d01066b68040827335b409c41939ada064a0ebcd6d147d01b66b6806c83ab35b40eb40cb9ada032a0e1cd6d0385074e6b6854a833b35b40ce41d19ada1f820e5cd6d114106d66b6886a836735b445a41a39ada22aa0d0cd6d10ed067e6b6883682fb35b44a441659ada05920adcd6d02b5058e6b6888482ab35b440840ff9ada202207bcd6d0e2503d66b6894281b735b448f40c19ada21a205fcd6d113d02f66b688e8815f35b448a40a79ada20ba04dcd6d043102262078fc51ad502160e88189081606ac03d8259016100d6064803504be097442440718ffa091c3ea406780ce3a3c760816280cf007c6b6807101ea0f744cf8e2b082a11b40258085021e036c033408580e20f7400f846d0037006c0024075831e229a038cd6d00ea05f47108ec100e20f7c17489b900ea38847478ec100e20f7c1748efb0366067c29a8009067602341e584270bea000c37780930cce014c392407587be0024038833b011a0ba47108ec107960f6c03a89b9084e000c04987251a6a344a03ac07107be002419d808d1ada070c001407187be0ba4760804b00ea007c1ee8e8f00e209f411b827112fe264c72d83130abd01c60258075003e120c0428dbf1b02396a033cc0715860c5460c406386ce307c3c68115022604245618b1b026a2dca030cd6d02f9017e0d8808880af01fc02c40498b660f3c7dd86ef0cce1732014c0af067d00960d083e2803300040334017885a0722004ccb30bba00246cd8c8309e2140c00b84910135005e1358f7b1b3613c4004826b0bba005c034828500c61a9200bc00904d608946aa80f703ce3cfc13c8ecb002e11340124009819e00246cf801784d6079c0a88d9b045600a402b8503044a355400b80bf0089005e15f85008013005c0048d9e802f033c13580170456366c6cf8503036a015c01480bf003202e4022401984d608ac0678d9b036a00a400b8d9f01fe0c1200bcc9f04d6367c038826b1b3e366c28184f1190617741de80bd06bd003e6cd81b519660984115822500be003c64f82790182018400c8f3f01ee113401480170091018605382610456366c0da8cb3019e00a41468060814f09846598d9f0456033c6cd81b5014d01866cd80c11d7a09841158d9b036a32cc06780290182140c6418d5f00be003c13c85dd1e7e113415f835f060a018407fcc7702460c9c07f40c19b3613c4641826100be327c2ee80bd840a0a1202fc00f193e098413c805f045632cc6cd8503036a3cfc0a880f7089a011401482bb00ae02fc280405f993e098400f822b03ce05447658025044a32cc11d804501ee367c02f80c10051003e0078c9f04c202f427181550f4502f60a984aa8093171c0248a22801f09840078d5f02a6327c1308cb31ef63afc04280bd0395055e0d18156816b0d4c7a34085810a02d20d7c97f00b1051e7ff8d9f13890096012878715fe051c5a1418f82a60c1c37581ae81ab035402241638002016200cc019031d04de1ed85ce826b03a40b14019826e006456681351655063e0c78530839f080c08c418f8da628a20b7c27f04e2084a0a5c5a10b4a063a09bc019026e052c564415782de10b40ab413f980204fc587412f973e2d340978bfe80a300040688148801f014400740838106003a000c001001d072e2a88220816b154405a409d813a003a077c0ef001d00e601c800e838b0a1c00741bf89fe003a0dbc5510b1506b62a88a62835315442c941a5943e003a0d0c9ff001d06362a88eb8830b15444c041758aa21f320aec5510f8105662a8873082933eac00741459a6e003a099cf51001d04c6773800e825b154471741178aa23eba080c21d001d03e663d800e81c71e7c00740e19a3a003a06ec4cf001d0356266800e81a7151400740d18a86003a061c53f001d02be290800e814b147400740a1870e003a04ac383001d02461bf800e80ff0e0400740778ada003a033c56b001d01662b7800e80a300047bd404f84ce029200cc149003101261cc82008073000403f400f8006045c4b6800f04f22262007c91b001e00e444c400f801e10e408b8d5f193e218c3fb8ed9105100e60078439022e099c01c400f8092072408b839710c63cfc44c80511c2a003c28b804f04e609c448d85ef1051014608b843d088e00dc23b891a809f3cfc44c8863072e38540078f31022e145c12d82230b52013c2e38602809f08fc48d40498392045c2ff8f3f11c6246c44c8267087600e61258862803b099c125401b846e268a00bc0850955002613582448003006c1418001006e002400b837b1469005e000801b042e087c1bd81fb198e1bdc0568f991cb63c92004c01b012a331a000c0d50036087c1418001070e107c2438e1100890006000801b050600dc1ee8219083211343c6838500b1000600d821b042e09f414181a11a46148417e80170bb234242c18495000208b403b8008803700e400d80370142007413e80490036050422281008093007400d804f0be60a0c79f80d2803b00e400d8037009e086c10b827d0506007475f8049039a030c03381d9145d012610b801d1d7e00e400d80370506012406186ce8093) (ReplayFast.packedGroup 6 0x4413380171a261bbc3338012802f10e402d4013802209a4004826701f6052c14f40118372002400b40058022101c0028427006e002400e80130a1604dc1ed86db1862006c29a8691049a057c25488a7088a239200dc4070a1604dc372860f0db6326c213801b00960dac5eb84650066072200dc407083207241f884e5017e059c0604013803a00440048003080e001421380370026053400f84df0a1a012c20c801b00c2057c133804f0dda008c0a74013880e0184009804b0d6600aa009c407002601ea00fc0110012000c01b801f06d6012c00d806106d6012c2038013809e004a00fc009000a109c01b801f0412018429a803b0ab616cc35e81210321007e01b877f050a098411a801f0cb2018200fc01d002200242038005084e00dc37886ed0de619b46518c430c1e119402080eb032600b42ab8021003e07243638164804313d40c8401f809e065c1e3814e803b00440048407000a109c01b80ed003a007c010804b0a1a00fc09b802b00621bca020c44500dd00fe00f80ed080e109c01b86e50063183c234814d006100ce22281d6805701840af8d13032100860768407006e00c40a68469004200aa018c285046e01f4467402b8832101c34f869d0c1a30c405b8659039203c40ad40218006090400d401f81da09f414180c7069e0acc5ca401d8012004401b836b00961064001801b01e2072200dc40700f600dc05b86db18620b5c05f8d71007a1962009c419039100460048005003611140088013003a0214001401d800a004400d84450746007c00e83b71d8629b44bf827d025d007600e8036803f006c1d18011061e0544141801f035e02b437b8c050c3a302a00fc15100220ddc022401385fa0234297893b001a00fc0c5834d1532008404c817b053a004c0d3401d95320c3c51a8349069e0d3460589c51ffe187403c83291809006e002842700ce03ac073801b183a00dc037897b03ae007442d401b800a03ac0738011001a000c01b8093006a070c0298048802f0464030807b01623d4c04f4011800a005c0088067003e006c036401f81d60c1c01b804b06d6305c1a78eab028e041c3844011802e00dc025836b000a0e8c2228011182e02e409681b706920d3c0c28c051846302c60e801f1ffe2714067806b0012040a00fc10702222dc458c80c5011d005e01b804b06d614340028427002e05340a88283000e007c1d18f4d0022067460b8a95158211a41a4834f02b205d405186a118162c346118c050332154c18883b50cf219dc0f181bb0c89007e00b8283000e054401b804b06d6001403380eb060e3abc00d8c17158230745a6834f031a05640728b0d0592308c0cc8072803700140a680370096109c0ea4017800a00dc00b801100ce03ac51a8307069e3aac0f88b088023109c2228010802f00dc025836b182e00141a78215046e3ffa008c04b006e103c20480cb1432344c378866d1c0e1dbc2608d7f0301001601b801b002e2b0c0028c210022012c1b583191832301c0ba81a902a212ac11b89a68023004400b80051842006c561830f003e0a0c0828003000e01740e086230c5e00ac6cf89bc805700347a681aa803f00dc51689df067600c2008c005002e006c7018011003e268c63b811a803f30840068283000e308456181ab0382000a008cc21158600dc025836b06323064603811f02a205d2002c01b002e2b0c0158037080e00440338c1f000a0c3c01981d700de2dcc29a850b049a025c472866d00c60f341e88f950ab61dd40cc8080800b004400b801b006e012c1b58c19000a04246cf801e800b00dc025836b1832019c60f800502a20a0c08981ad02b2149a002cb73174200144d1812701be2c3c13880b30ca100460fd80110282005c00d8037009a3e940208e4314da1992020c0370036005c0088141009a01040328087134501961418ec3126501361878ac3183e00cc5b9804118321e3409a8113163501065b9830f07460c9c603861d181a0d2c09f8b0f024e09fc5d0403382121e341bb803186fa011200fc16f00d100462038017006e1064025836b003e3ccc008803100c2036c18680ae806300dc018811901e629843b74031806e093444d801d10c9007e286801b002e2b0c0158aa1153a00dc0338c1f03ae01bc29a8097049a19b403288e51c0e3e5c2f383cd07a206643ba81c10099005e00f8037086210cc00b8f4d0179005e00b8036803f00dc219842d003e28b41e58067058a31240be81d302ae131c707811708aa2e8a00fc037002e1064025836b080e10cc001801f1e660044030803304b600c2019ca49036500c6432830d02c5007e01b84310866010401981cb04b606d200dc037003e10b421980310006026c087801a8137026c62481d8806300dc00f842d022a041c70181c8803f007c0188115020e308470181b0806300dc00f804b06d6306405c8185174228b40878005046e235a00fc037003e00c43c6832f145900c6046808b154600dc0ff803113be24cc19b84b702b900c61bb83e2803f0c3c0838b7302222c6c0628115006e09fc00f813f183e00c41a580e9025a30346f38c068103028c04040fd801205c46de804b019b0f6c12786db1862033419c80a6819b20cc0cf803d1c3902ee0a987da80b7063c0c140239886342a006c08d080e016c00680230246033408f40238a5e02340a88283008a))) (q (ReplayFast.packedGroup 5 0xdc04981c3008e0222007c0050002001c004815100b20714260800304be06f4680884e801b0014005800101c2012c28b8037081e03441428261001a003c048808301de34b421380090126297c0e1400f800a006c002800d0002038402580d1006e28d403b878d026213b405281cd00aa02743cc84950086221c0928dbf0ee5003600280010049002e004806100160044007815700c200dc3ac81190d2e01ec05880f11426013c02f800d013d00460e4800f8162001401b80610866000400c8f3f003a004437886ed1a06310c7028191003e225c7a1811d014a003c0718044803f001470281b9018617140998177023a05ac2f28bb3098212c402c401d800a3cfc000806104c2099c01e819101a6007403b81bf014a26dc44b811d02f202d200ec0050122006e04a80448033027c00ac00501a204040778044802716841038c328023018466885f912ca36a40b685bb038d003e00280a501a2024406e80188017099c03d4005800a0044009800f0012002c6b8804b0672005403a801500260044133801d0dda090c432401580260044007800b1ae2012c19c801b0a6a00142d9801504ce05fc00e86ef0cce37b4700818f10dd00566b8801f00461b82005c013002a16cc00d800f0a6a004400280210dde199c013800b02fe042c14f402780360014009800f002a008437780238cce00240f080fb053d00860108d12802b006c0078009002614d4008850b000a1fe40058093166e1b8c36d866d1862337c00e88e504c2063c00a847f114d006e1ed8010801f00441ed80110026003c134801d0dda18347b58005031e006c006824f0095007e00f804a80370044007801304d20074376860d166e002416b400f80260044007801d0dda18347b580090035003e0078267102d006e00985350022205c00587c3001a006c0254021831e043200fc18f049d00760098535000a3f5c6458e1d19be10e4472818f054a10a2009c0110012004c28580c1014e3ce405f401b802200140c780cc802700140a987db0025005e01381a08027004400283db031e072400481c3166e1b6c62d8071017e3674060401180c2001400480110322099c00b8fd700261bb40b48c43003603c41e38864802f10e400d4013802e35c40258011003a004c0e7401d801200440c88005080a006e0c78186802f002400881910026061c04982468027063c0024011800a063c0e480050026099c008818f1c3a1bb462180b101e2099c00283c7017603f2008c013002200140a185a50446005c0c7813a802f099c70e86ed18861bbc33386f10cda14d46c886ad027a066c26f827119b638040954013801201ea008c009000a) (q (ReplayFast.packedGroup 4 0x5140d2800903fd003e0018001000e00140c780f9014a005a006c0070161002e0a98002800300140004007800a000c003800100ad0026002808b0051001e00180050016000c0028007031e01fc06884c1000204c407c80a50012003400781290276182c0c1400f8006001400384c100fe063c0688131000203e4052800d00c2002406c807a801b00240068093031232fc0e1400d8012003400780f5002624fa007c0030b52054c1d180a91a7100362d4800d0c16003c1e48138801f03fc0098804801b16a40e483c9081a0f0c0e8400b80a2012a003c005000200240028003002a01fc068814901f206940018005014a012c0c78007006a02f408680c902c20dc40e4400780060014052807f01a21104152835b05ca1352001c0050002002c01b80d101c2012c2078517001a05340a88009000e003c001801100320d9c055836900b2071426080d50fe6340406b802f032a1b6c3728c310c1e119c00d815501ee0f4c108401b99a21fd200cc40f011211a43ee81550d3e1a74133860d186233a42b985f8802300140a6813106ce11a436e813680070024216843108660044001825b03923d340da4011885a10c421981a31e9a072a007c005001600dc00080e10096103c0068231037203440078003000a0d9c0068009029a0004070804b0016) (ReplayFast.packedGroup 1 0xa000c0008057000e000c007800d0012012c26083db10ca063c14f86d1049d002600580030002001401c841f0142))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21235 : (runProg 6 (evenMask 217) (s21235,get4 s21235 0) p21235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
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
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6707 := (m.poolC false [46, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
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
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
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
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h64 h78 h91 h92 h94 h96 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u90 := (R u96 (R u92 (R u91 Z1421 91) 92) 96)
  have u84 := (R u96 (R u92 (R u91 Z1425 91) 92) 96)
  have u76 := (R u96 (R u92 (R u91 Z1426 91) 92) 96)
  have u124 := (R u96 (R u92 (R u91 Z1427 91) 92) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s21235 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5165,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1178,Z6318,Z1178,Z1178⟩,⟨Z2345,(R (R Z7795 u64 64) u128 128),Z2345,Z2345⟩,(R Z3259 u128 128)⟩,⟨⟨(R Z250 u14 14),(R Z5408 u90 90),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u96 Z1640 96),Z6662,(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R Z2503 u128 128),Z3691⟩,⟨⟨Z645,(R (R Z5772 u42 42) u106 106),Z645,Z645⟩,⟨(R u117 Z1905 117),(R (R Z7015 u64 64) u128 128),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2750 117),Z4158⟩,⟨⟨(R Z941 u27 27),Z6002,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u103 Z2064 103),(R (R (R Z7452 u64 64) u94 94) u128 128),(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u57 Z2929 57),(R (R Z4587 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5268 u42 42) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1231 u84 84),Z6378,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u78 Z2390 78),(R (R Z7850 u64 64) u128 128),(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3373⟩,⟨⟨(R u4 Z345 4),Z5558,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1744,(R (R Z6707 u64 64) u128 128),Z1744,Z1744⟩,Z2585,Z3761⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z5788 u42 42) u106 106),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1954,Z7183,Z1954,Z1954⟩,(R u117 Z2782 117),Z4248⟩,⟨⟨(R u53 Z1038 53),Z6086,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2131 u106 106),(R (R Z7487 u64 64) u128 128),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u57 Z2947 57),Z4656⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5310 u124 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1450,Z6470,Z1450,Z1450⟩,(R u103 Z2432 103),Z3493⟩,⟨⟨Z387,(R (R Z5667 u42 42) u106 106),Z387,Z387⟩,⟨(R u103 Z1803 103),(R (R Z6880 u64 64) u128 128),(R u103 Z1803 103),(R u103 Z1803 103)⟩,Z2666,Z3828⟩,⟨⟨(R u15 Z720 15),Z5826,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1975,Z7262,Z1975,Z1975⟩,(R u117 Z2834 117),Z4414⟩,⟨⟨Z1090,Z6170,Z1090,Z1090⟩,⟨Z2237,(R (R Z7666 u64 64) u128 128),Z2237,Z2237⟩,(R u121 (R u91 Z3038 91) 121),Z5059⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z5376 u42 42) u90 90) u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1553,Z6590,Z1553,Z1553⟩,Z2469,Z3613⟩,⟨⟨(R u4 Z548 4),(R (R Z5756 u42 42) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u68 Z1851 68),Z6937,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2728 53),Z3876⟩,⟨⟨Z859,(R Z5861 u124 124),Z859,Z859⟩,⟨(R u103 Z2027 103),(R Z7359 u94 94),(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z2895,(R (R Z4562 u42 42) u106 106)⟩,⟨⟨Z1129,Z6242,Z1129,Z1129⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z7754 u94 94),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R Z3179 u64 64),Z5114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5171,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1182,Z6334,Z1182,Z1182⟩,⟨Z2350,(R (R Z7817 u64 64) u128 128),Z2350,Z2350⟩,Z3321⟩,⟨⟨(R u78 Z268 78),(R Z5417 u90 90),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u1 Z1674 1),Z6674,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u57 (R u53 Z2512 53) 57),Z3722⟩,⟨⟨(R u78 Z682 78),(R (R (R Z5776 u42 42) u106 106) u124 124),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R (R Z7030 u64 64) u128 128),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u53 Z2754 53),Z4174⟩,⟨⟨(R u91 Z958 91),(R (R Z6026 u64 64) u128 128),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2073,Z7458,Z2073,Z2073⟩,(R u121 Z2934 121),Z4604⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5273 u42 42) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6402,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2402,Z3382⟩,⟨⟨(R u4 Z352 4),Z5564,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1762 u106 106),Z6725,(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2607,Z3776⟩,⟨⟨(R u15 Z708 15),Z5795,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1962,(R Z7192 u94 94),Z1962,Z1962⟩,(R u117 Z2786 117),(R (R (R Z4276 u42 42) u90 90) u106 106)⟩,⟨⟨(R u117 Z1058 117),Z6102,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2196,(R Z7522 u94 94),Z2196,Z2196⟩,(R u57 Z2953 57),Z4676⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5331 u90 90),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1472,Z6486,Z1472,Z1472⟩,(R u103 Z2441 103),Z3534⟩,⟨⟨(R u1 Z405 1),(R (R Z5671 u42 42) u106 106),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1818,Z6902,Z1818,Z1818⟩,Z2677,Z3835⟩,⟨⟨(R u15 Z724 15),Z5831,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u103 Z2008 103),(R (R Z7286 u64 64) u128 128),(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u117 Z2845 117),(R (R Z4476 u42 42) u106 106)⟩,⟨⟨Z1101,Z6186,Z1101,Z1101⟩,⟨Z2241,(R (R Z7681 u64 64) u128 128),Z2241,Z2241⟩,(R Z3073 u64 64),(R (R (R Z5078 u42 42) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z5381 u42 42) u90 90) u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u15 Z1573 15),Z6602,(R u15 Z1573 15),(R u15 Z1573 15)⟩,(R Z2478 u64 64),Z3635⟩,⟨⟨(R u4 Z561 4),(R (R Z5760 u42 42) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u68 Z1859 68),Z6943,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2737 117),Z3880⟩,⟨⟨Z879,(R Z5867 u124 124),Z879,Z879⟩,⟨Z2041,(R (R Z7369 u64 64) u128 128),Z2041,Z2041⟩,(R Z2907 u128 128),(R (R Z4568 u42 42) u106 106)⟩,⟨⟨Z1137,Z6266,Z1137,Z1137⟩,⟨Z2299,(R Z7759 u94 94),Z2299,Z2299⟩,Z3183,Z5134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5191 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1208 u32 32),(R (R Z6346 u64 64) u128 128),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2376,Z7834,Z2376,Z2376⟩,Z3341⟩,⟨⟨Z281,(R (R Z5543 u42 42) u106 106),Z281,Z281⟩,⟨(R u65 Z1694 65),Z6690,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 (R u117 Z2544 117) 121),Z3733⟩,⟨⟨(R u78 Z689 78),(R (R (R Z5780 u42 42) u106 106) u124 124),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1931,(R (R Z7036 u64 64) u128 128),Z1931,Z1931⟩,(R u53 Z2758 53),Z4186⟩,⟨⟨(R u4 Z976 4),Z6042,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u57 Z2100 57),Z7475,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z2938 121),Z4628⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5288,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1310 u28 28),Z6422,(R Z1310 u28 28),(R Z1310 u28 28)⟩,(R u15 Z2408 15),Z3417⟩,⟨⟨(R u68 Z366 68),Z5583,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1787 u39 39),(R (R Z6792 u64 64) u128 128),(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2611,Z3786⟩,⟨⟨(R u15 Z712 15),Z5809,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1966,Z7199,Z1966,Z1966⟩,Z2806,(R (R Z4302 u90 90) u124 124)⟩,⟨⟨(R u117 Z1065 117),Z6122,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2212,Z7558,Z2212,Z2212⟩,Z2999,(R Z4684 u124 124)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5336 u90 90),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1496 u94 94),(R Z6542 u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2455,Z3550⟩,⟨⟨(R u65 Z428 65),Z5693,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u4 Z1828 4),Z6914,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R (R Z2714 u84 84) u124 124),Z3859⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z5835 u124 124),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u103 Z2013 103),(R Z7297 u94 94),(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2859,Z4500⟩,⟨⟨Z1118,Z6214,Z1118,Z1118⟩,⟨Z2249,(R Z7733 u94 94),Z2249,Z2249⟩,(R u57 (R u53 Z3116 53) 57),(R Z5086 u90 90)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5393 u90 90),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z6630,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,Z2484,Z3644⟩,⟨⟨(R u15 Z615 15),(R (R Z5764 u42 42) u106 106),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u68 Z1864 68),(R (R Z6981 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2741 117),Z3884⟩,⟨⟨(R Z913 u84 84),Z5962,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z2052 u39 39),(R (R Z7394 u64 64) u128 128),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R Z2911 u128 128),(R (R Z4576 u42 42) u106 106)⟩,⟨⟨Z1158,Z6284,Z1158,Z1158⟩,⟨Z2319,(R (R (R Z7767 u64 64) u94 94) u128 128),Z2319,Z2319⟩,(R (R Z3208 u94 94) u128 128),(R (R Z5150 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5227,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u96 Z1222 96),(R Z6362 u94 94),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u78 Z2383 78),(R (R Z7841 u64 64) u128 128),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3355⟩,⟨⟨(R u4 Z335 4),(R (R Z5547 u42 42) u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1734 u42 42),(R (R Z6700 u64 64) u128 128),(R Z1734 u42 42),(R Z1734 u42 42)⟩,Z2573,Z3741⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z5784 u42 42) u106 106),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1942,(R (R Z7169 u64 64) u128 128),Z1942,Z1942⟩,(R u53 Z2762 53),(R (R Z4216 u42 42) u106 106)⟩,⟨⟨(R u4 Z989 4),(R Z6062 u94 94),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u121 Z2123 121),Z7480,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2943 121),Z4642⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5301,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u92 (R u91 Z1375 91) 92),Z6442,(R u92 (R u91 Z1375 91) 92),(R u92 (R u91 Z1375 91) 92)⟩,(R u15 Z2417 15),Z3470⟩,⟨⟨(R u68 Z373 68),(R (R Z5663 u42 42) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1793,(R (R (R Z6847 u64 64) u94 94) u128 128),Z1793,Z1793⟩,Z2635,Z3806⟩,⟨⟨(R u15 Z716 15),Z5821,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1971,(R Z7254 u94 94),Z1971,Z1971⟩,(R u53 Z2817 53),Z4376⟩,⟨⟨Z1076,Z6150,Z1076,Z1076⟩,⟨Z2224,(R (R Z7604 u64 64) u128 128),Z2224,Z2224⟩,(R u57 Z3010 57),Z4704⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5357 u90 90),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1505,(R Z6562 u94 94),Z1505,Z1505⟩,Z2461,Z3591⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z5707,(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u4 Z1836 4),Z6927,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R (R Z2718 u84 84) u124 124),Z3868⟩,⟨⟨(R u65 Z840 65),Z5839,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 Z2023 103),Z7304,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R Z2881 u64 64),(R (R Z4554 u42 42) u106 106)⟩,⟨⟨Z1125,(R (R Z6230 u64 64) u128 128),Z1125,Z1125⟩,⟨Z2273,(R (R (R Z7740 u64 64) u94 94) u128 128),Z2273,Z2273⟩,(R u121 (R u117 Z3142 117) 121),Z5107⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z5403 u90 90),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u91 Z1592 91),Z6646,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2491,Z3651⟩,⟨⟨(R u78 Z632 78),(R (R Z5768 u42 42) u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u53 Z1888 53),Z7004,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u117 Z2745 117),Z4142⟩,⟨⟨Z917,Z5978,Z917,Z917⟩,⟨(R u103 Z2058 103),(R Z7447 u94 94),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u57 Z2921 57),(R (R Z4582 u42 42) u106 106)⟩,⟨⟨Z1169,Z6298,Z1169,Z1169⟩,⟨Z2334,(R (R Z7786 u64 64) u128 128),Z2334,Z2334⟩,(R Z3234 u64 64),(R (R (R Z5154 u42 42) u106 106) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5168,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1179,Z6322,Z1179,Z1179⟩,⟨Z2346,(R (R Z7807 u64 64) u128 128),Z2346,Z2346⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z254 u14 14),(R (R Z5409 u90 90) u124 124),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u96 (R u92 Z1649 92) 96),Z6666,(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩,(R Z2504 u128 128),Z3692⟩,⟨⟨(R Z651 u79 79),(R (R Z5773 u42 42) u106 106),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u117 Z1907 117),(R (R Z7021 u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2751 117),Z4160⟩,⟨⟨(R Z942 u27 27),Z6006,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u103 Z2066 103),Z7455,(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R u121 Z2930 121),(R (R Z4588 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5269 u42 42) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1242 57),Z6382,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u78 Z2394 78),(R (R Z7851 u64 64) u128 128),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3375⟩,⟨⟨(R u4 Z346 4),Z5560,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1750,(R (R Z6708 u64 64) u128 128),Z1750,Z1750⟩,Z2601,Z3762⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z5789,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1957,Z7184,Z1957,Z1957⟩,(R u117 Z2783 117),(R Z4258 u90 90)⟩,⟨⟨(R u53 Z1043 53),Z6090,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2189,(R (R Z7488 u64 64) u128 128),Z2189,Z2189⟩,(R u57 Z2948 57),Z4666⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5312,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1469,Z6474,Z1469,Z1469⟩,(R u103 Z2435 103),Z3498⟩,⟨⟨(R u1 Z389 1),(R (R Z5668 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1805,(R (R Z6882 u64 64) u128 128),Z1805,Z1805⟩,Z2667,Z3829⟩,⟨⟨(R u15 Z721 15),Z5827,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1976,(R (R Z7264 u64 64) u128 128),Z1976,Z1976⟩,(R u117 (R u103 Z2835 103) 117),(R (R Z4473 u42 42) u106 106)⟩,⟨⟨Z1093,Z6174,Z1093,Z1093⟩,⟨Z2238,Z7669,Z2238,Z2238⟩,(R u121 Z3039 121),(R (R Z5063 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z5378 u42 42) u90 90) u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u15 Z1567 15),Z6592,(R u15 Z1567 15),(R u15 Z1567 15)⟩,Z2472,Z3620⟩,⟨⟨(R u4 Z551 4),(R (R Z5757 u42 42) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u68 Z1853 68),Z6940,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2729 53),Z3877⟩,⟨⟨Z864,Z5862,Z864,Z864⟩,⟨(R u103 Z2028 103),(R (R (R Z7361 u64 64) u94 94) u128 128),(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z2901,(R (R Z4563 u42 42) u106 106)⟩,⟨⟨Z1132,Z6246,Z1132,Z1132⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z7755 u94 94),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,(R Z3180 u64 64),(R (R Z5128 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5176,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1186,Z6338,Z1186,Z1186⟩,⟨Z2351,(R (R Z7829 u64 64) u128 128),Z2351,Z2351⟩,Z3327⟩,⟨⟨(R u78 Z269 78),(R (R Z5522 u42 42) u106 106),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1680,Z6678,Z1680,Z1680⟩,(R u57 (R u53 Z2518 53) 57),Z3725⟩,⟨⟨(R u78 Z683 78),(R (R Z5777 u42 42) u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u117 Z1914 117),Z7031,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2755 53),Z4176⟩,⟨⟨(R u91 Z961 91),Z6030,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2076,(R (R Z7460 u64 64) u128 128),Z2076,Z2076⟩,(R u121 Z2935 121),Z4608⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z5274 u42 42) u106 106) u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u121 Z1279 121),(R Z6410 u94 94),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2404,Z3412⟩,⟨⟨(R u4 Z353 4),Z5565,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1763 u106 106),(R (R Z6730 u64 64) u128 128),(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2608,Z3778⟩,⟨⟨(R u15 Z709 15),Z5800,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1963,Z7193,Z1963,Z1963⟩,(R u117 Z2787 117),(R Z4282 u90 90)⟩,⟨⟨(R u117 Z1059 117),Z6110,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2198,(R Z7527 u94 94),Z2198,Z2198⟩,(R u57 Z2955 57),Z4678⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5332 u90 90),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1473,(R (R Z6490 u64 64) u128 128),Z1473,Z1473⟩,(R u103 Z2444 103),Z3540⟩,⟨⟨(R u65 Z415 65),Z5675,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u4 Z1822 4),(R Z6907 u94 94),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2693,Z3837⟩,⟨⟨(R u15 Z725 15),(R Z5832 u124 124),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u103 Z2010 103),Z7287,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u117 (R u103 Z2846 103) 117),Z4484⟩,⟨⟨Z1105,(R Z6194 u94 94),Z1105,Z1105⟩,⟨Z2242,(R (R Z7684 u64 64) u128 128),Z2242,Z2242⟩,(R (R Z3074 u28 28) u64 64),(R Z5079 u90 90)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5389 u90 90),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z6606,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,(R Z2479 u64 64),Z3637⟩,⟨⟨(R u4 Z564 4),(R (R Z5761 u42 42) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u68 Z1860 68),(R (R Z6945 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2738 117),Z3881⟩,⟨⟨Z882,(R Z5869 u124 124),Z882,Z882⟩,⟨Z2044,(R (R Z7387 u64 64) u128 128),Z2044,Z2044⟩,Z2908,(R (R Z4570 u42 42) u106 106)⟩,⟨⟨Z1146,Z6270,Z1146,Z1146⟩,⟨Z2308,(R Z7760 u94 94),Z2308,Z2308⟩,(R Z3205 u128 128),Z5136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5192,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1210 96),(R (R Z6348 u64 64) u128 128),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2377,(R (R Z7836 u64 64) u128 128),Z2377,Z2377⟩,Z3351⟩,⟨⟨(R Z304 u39 39),(R (R Z5544 u42 42) u106 106),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1706,Z6694,Z1706,Z1706⟩,(R u121 (R u117 Z2550 117) 121),Z3735⟩,⟨⟨(R u78 Z691 78),(R (R Z5781 u42 42) u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1935,(R (R Z7117 u64 64) u128 128),Z1935,Z1935⟩,(R u53 Z2759 53),Z4187⟩,⟨⟨(R u4 Z980 4),Z6046,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u57 Z2102 57),Z7476,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z2940 121),Z4632⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5289 u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u92 (R u91 Z1370 91) 92),Z6426,(R u92 (R u91 Z1370 91) 92),(R u92 (R u91 Z1370 91) 92)⟩,(R u15 Z2411 15),Z3420⟩,⟨⟨(R u68 Z367 68),(R Z5584 u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1788 u39 39),Z6797,(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2621,Z3787⟩,⟨⟨(R u15 Z713 15),Z5810,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1968,(R (R Z7201 u64 64) u128 128),Z1968,Z1968⟩,(R u53 Z2807 53),(R Z4306 u90 90)⟩,⟨⟨(R u117 Z1067 117),Z6134,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2219,(R (R Z7565 u64 64) u128 128),Z2219,Z2219⟩,(R u57 Z3000 57),Z4686⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5338 u90 90),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1497 u94 94),(R Z6546 u94 94),(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2456,Z3566⟩,⟨⟨Z436,Z5694,Z436,Z436⟩,⟨(R u4 Z1831 4),(R (R Z6916 u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R Z2715 u84 84),Z3860⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z5836 u124 124),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u103 Z2014 103),Z7298,(R u103 Z2014 103),(R u103 Z2014 103)⟩,Z2866,(R Z4502 u124 124)⟩,⟨⟨Z1121,Z6218,Z1121,Z1121⟩,⟨Z2261,(R Z7736 u94 94),Z2261,Z2261⟩,(R u57 (R u53 Z3122 53) 57),(R Z5087 u90 90)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5394 u90 90) u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z6634,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,Z2485,Z3645⟩,⟨⟨Z618,(R (R (R Z5765 u42 42) u106 106) u124 124),Z618,Z618⟩,⟨Z1865,(R Z6992 u94 94),Z1865,Z1865⟩,(R u117 Z2742 117),Z3885⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5966,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z2055 u39 39),(R (R Z7396 u64 64) u128 128),(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u57 Z2914 57),(R (R (R Z4578 u42 42) u106 106) u124 124)⟩,⟨⟨Z1161,Z6286,Z1161,Z1161⟩,⟨Z2320,(R (R (R Z7768 u64 64) u94 94) u128 128),Z2320,Z2320⟩,Z3211,(R (R Z5151 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5231,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 Z1223 96),Z6366,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u78 Z2384 78),Z7843,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3357⟩,⟨⟨(R u4 Z339 4),(R (R (R Z5548 u42 42) u106 106) u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1735,Z6702,Z1735,Z1735⟩,Z2576,Z3756⟩,⟨⟨(R u78 Z700 78),(R (R Z5785 u42 42) u106 106),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1945,(R (R Z7171 u64 64) u128 128),Z1945,Z1945⟩,(R u53 Z2763 53),Z4224⟩,⟨⟨Z1023,Z6074,Z1023,Z1023⟩,⟨(R u121 Z2125 121),(R (R Z7482 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2944 121),Z4644⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5305,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u92 (R u91 Z1377 91) 92),(R (R Z6446 u64 64) u128 128),(R u92 (R u91 Z1377 91) 92),(R u92 (R u91 Z1377 91) 92)⟩,(R u15 Z2420 15),Z3471⟩,⟨⟨(R u68 Z378 68),(R (R Z5664 u42 42) u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u103 Z1796 103),(R (R Z6855 u64 64) u128 128),(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2660,Z3823⟩,⟨⟨(R u15 Z717 15),Z5822,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1972,(R (R (R Z7256 u64 64) u94 94) u128 128),Z1972,Z1972⟩,(R u53 Z2819 53),(R (R Z4382 u42 42) u106 106)⟩,⟨⟨Z1079,Z6158,Z1079,Z1079⟩,⟨Z2228,(R (R Z7629 u64 64) u128 128),Z2228,Z2228⟩,(R u57 Z3011 57),Z4716⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z5373 u42 42) u90 90) u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1507,(R (R (R Z6566 u64 64) u94 94) u128 128),Z1507,Z1507⟩,Z2463,Z3594⟩,⟨⟨(R Z517 u27 27),(R (R Z5753 u42 42) u106 106),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u4 Z1837 4),Z6929,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2721 53),Z3873⟩,⟨⟨(R u65 Z843 65),Z5843,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 Z2024 103),(R (R Z7306 u64 64) u128 128),(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R Z2883 u64 64),(R (R Z4556 u42 42) u106 106)⟩,⟨⟨(R Z1126 u94 94),Z6234,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R (R Z7747 u64 64) u94 94) u128 128),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,(R u121 (R u117 Z3148 117) 121),Z5111⟩⟩,⟨⟨⟨Z228,(R Z5404 u90 90),Z228,Z228⟩,⟨(R u91 Z1597 91),(R (R Z6650 u64 64) u128 128),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2493,Z3671⟩,⟨⟨(R u78 Z633 78),(R (R Z5769 u42 42) u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u53 Z1891 53),Z7005,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u117 Z2747 117),(R (R Z4150 u42 42) u106 106)⟩,⟨⟨Z930,Z5982,Z930,Z930⟩,⟨(R u103 Z2059 103),(R Z7448 u94 94),(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u57 Z2922 57),(R (R Z4584 u42 42) u106 106)⟩,⟨⟨Z1172,Z6302,Z1172,Z1172⟩,⟨Z2336,Z7787,Z2336,Z2336⟩,(R Z3235 u64 64),(R (R Z5155 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5169 u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1180,Z6326,Z1180,Z1180⟩,⟨Z2347,(R (R Z7814 u64 64) u128 128),Z2347,Z2347⟩,(R Z3261 u128 128)⟩,⟨⟨(R u78 Z262 78),(R Z5411 u90 90),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R Z6670 u64 64) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,(R Z2505 u128 128),Z3696⟩,⟨⟨(R u78 Z679 78),(R (R Z5774 u42 42) u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z7023,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u117 Z2752 117),Z4162⟩,⟨⟨(R u91 Z954 91),Z6018,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z2068,Z7456,Z2068,Z2068⟩,(R u121 Z2932 121),Z4592⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5270 u42 42) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6394,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2395 u106 106),(R (R Z7852 u64 64) u128 128),(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3376⟩,⟨⟨(R u4 Z347 4),Z5562,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1760 u106 106),(R (R Z6710 u64 64) u128 128),(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2602,Z3763⟩,⟨⟨(R u15 Z706 15),(R Z5793 u124 124),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1959,Z7185,Z1959,Z1959⟩,(R u117 Z2784 117),(R Z4266 u90 90)⟩,⟨⟨(R u117 Z1053 117),Z6094,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2191,Z7503,Z2191,Z2191⟩,(R u57 Z2950 57),Z4668⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5328 u90 90),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1470,Z6478,Z1470,Z1470⟩,(R u103 Z2438 103),Z3505⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5669 u42 42) u106 106) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u103 Z1808 103),(R (R Z6900 u64 64) u128 128),(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2668,Z3830⟩,⟨⟨(R u15 Z722 15),(R Z5829 u124 124),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u103 Z2005 103),Z7279,(R u103 Z2005 103),(R u103 Z2005 103)⟩,(R u117 Z2836 117),(R (R Z4474 u42 42) u106 106)⟩,⟨⟨Z1098,Z6178,Z1098,Z1098⟩,⟨Z2239,(R (R Z7672 u64 64) u128 128),Z2239,Z2239⟩,(R u121 (R u91 Z3040 91) 121),Z5071⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R (R (R Z5379 u42 42) u90 90) u106 106) u124 124),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1568,Z6594,Z1568,Z1568⟩,(R Z2475 u64 64),Z3621⟩,⟨⟨(R u4 Z555 4),(R (R (R Z5758 u42 42) u106 106) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u68 Z1854 68),Z6941,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2735 53),Z3878⟩,⟨⟨Z873,Z5864,Z873,Z873⟩,⟨(R u103 Z2029 103),Z7365,(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2904,(R (R Z4564 u42 42) u106 106)⟩,⟨⟨Z1134,Z6258,Z1134,Z1134⟩,⟨Z2295,(R Z7756 u94 94),Z2295,Z2295⟩,(R Z3181 u64 64),Z5130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5185,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1203 u32 32),Z6340,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2356,(R (R Z7831 u64 64) u128 128),Z2356,Z2356⟩,Z3331⟩,⟨⟨(R u78 Z274 78),Z5526,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u65 Z1689 65),Z6682,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 (R u53 Z2524 53) 57),Z3726⟩,⟨⟨(R u78 Z685 78),(R (R Z5778 u42 42) u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u117 Z1917 117),(R (R Z7033 u64 64) u128 128),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u53 Z2756 53),Z4182⟩,⟨⟨(R Z966 u84 84),Z6034,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2082,(R (R Z7467 u64 64) u128 128),Z2082,Z2082⟩,(R u121 Z2936 121),Z4622⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5275 u42 42) u106 106),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u121 Z1280 121),Z6414,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u15 Z2405 15),Z3413⟩,⟨⟨(R u68 Z361 68),Z5575,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1764 u106 106),(R Z6738 u94 94),(R Z1764 u106 106),(R Z1764 u106 106)⟩,Z2609,Z3780⟩,⟨⟨(R u15 Z710 15),Z5801,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1964,Z7197,Z1964,Z1964⟩,(R u117 Z2788 117),(R Z4286 u90 90)⟩,⟨⟨(R u117 Z1062 117),Z6114,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2206,(R (R (R Z7530 u64 64) u94 94) u128 128),Z2206,Z2206⟩,(R u121 Z2977 121),Z4679⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5333 u90 90),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1487,(R (R Z6492 u64 64) u128 128),Z1487,Z1487⟩,(R Z2450 u79 79),Z3546⟩,⟨⟨(R u65 Z418 65),Z5686,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u4 Z1825 4),Z6908,(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2698,Z3854⟩,⟨⟨Z758,Z5833,Z758,Z758⟩,⟨(R u103 Z2011 103),(R (R Z7289 u64 64) u128 128),(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R u117 Z2847 117),Z4488⟩,⟨⟨Z1108,Z6206,Z1108,Z1108⟩,⟨Z2247,(R (R Z7686 u64 64) u128 128),Z2247,Z2247⟩,(R (R Z3075 u28 28) u64 64),(R Z5080 u90 90)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5391 u90 90),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1581 96),Z6622,(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z2481,Z3641⟩,⟨⟨Z599,(R (R Z5762 u42 42) u106 106),Z599,Z599⟩,⟨(R u68 Z1862 68),(R (R Z6958 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2739 117),Z3882⟩,⟨⟨Z885,Z5871,Z885,Z885⟩,⟨Z2046,(R (R Z7391 u64 64) u128 128),Z2046,Z2046⟩,(R Z2909 u128 128),(R (R Z4572 u42 42) u106 106)⟩,⟨⟨Z1151,Z6278,Z1151,Z1151⟩,⟨Z2316,(R (R (R Z7762 u64 64) u94 94) u128 128),Z2316,Z2316⟩,(R (R Z3206 u94 94) u128 128),(R (R Z5148 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5194 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1212,Z6350,Z1212,Z1212⟩,⟨(R u78 Z2378 78),Z7837,(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3352⟩,⟨⟨(R Z328 u79 79),(R (R Z5545 u42 42) u106 106),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1712,(R (R Z6697 u64 64) u128 128),Z1712,Z1712⟩,(R u121 (R u117 Z2551 117) 121),Z3738⟩,⟨⟨(R u78 Z693 78),(R (R Z5782 u42 42) u106 106),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1937,(R Z7134 u94 94),Z1937,Z1937⟩,(R u53 Z2760 53),Z4206⟩,⟨⟨(R u4 Z982 4),Z6050,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2105 u42 42),(R (R Z7478 u64 64) u128 128),(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u121 Z2941 121),Z4636⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5290,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u92 (R u91 Z1372 91) 92),Z6430,(R u92 (R u91 Z1372 91) 92),(R u92 (R u91 Z1372 91) 92)⟩,Z2413,Z3422⟩,⟨⟨(R u68 Z371 68),(R Z5585 u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1789,(R (R Z6805 u64 64) u128 128),Z1789,Z1789⟩,Z2623,Z3801⟩,⟨⟨(R u15 Z714 15),(R Z5814 u124 124),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1969,(R (R Z7237 u64 64) u128 128),Z1969,Z1969⟩,(R u53 Z2808 53),(R Z4310 u90 90)⟩,⟨⟨(R u117 Z1069 117),Z6142,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2220,(R (R Z7577 u64 64) u128 128),Z2220,Z2220⟩,(R u57 Z3001 57),Z4688⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5339 u90 90),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1498 u94 94),(R Z6550 u94 94),(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2458,Z3568⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z5695 u124 124),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u4 Z1833 4),Z6917,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R (R Z2716 u84 84) u124 124),Z3861⟩,⟨⟨(R u96 Z804 96),Z5837,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u103 Z2018 103),Z7302,(R u103 Z2018 103),(R u103 Z2018 103)⟩,Z2878,Z4506⟩,⟨⟨(R Z1123 u94 94),Z6222,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2264 u42 42),(R Z7738 u94 94),(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u57 (R u53 Z3123 53) 57),(R (R Z5105 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z5395 u90 90),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1588 96),Z6638,(R u96 Z1588 96),(R u96 Z1588 96)⟩,Z2487,Z3647⟩,⟨⟨Z619,(R (R Z5766 u42 42) u106 106),Z619,Z619⟩,⟨Z1871,(R Z6998 u94 94),Z1871,Z1871⟩,(R u117 Z2743 117),Z3886⟩,⟨⟨(R Z915 u90 90),Z5970,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2056,(R (R Z7433 u64 64) u128 128),Z2056,Z2056⟩,(R u57 Z2917 57),(R (R (R Z4579 u42 42) u106 106) u124 124)⟩,⟨⟨Z1163,(R (R Z6290 u64 64) u128 128),Z1163,Z1163⟩,⟨Z2321,Z7782,Z2321,Z2321⟩,(R Z3232 u64 64),(R (R Z5152 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5233,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1224,Z6370,Z1224,Z1224⟩,⟨Z2388,(R (R Z7845 u64 64) u128 128),Z2388,Z2388⟩,Z3359⟩,⟨⟨(R u4 Z340 4),(R (R Z5549 u42 42) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1736 u42 42),(R (R Z6705 u64 64) u128 128),(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2581,Z3758⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R (R Z5786 u42 42) u106 106) u124 124),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1948,Z7173,Z1948,Z1948⟩,(R u117 Z2780 117),Z4236⟩,⟨⟨(R u53 Z1027 53),Z6078,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u121 Z2126 121),Z7483,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2945 121),Z4650⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5308,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u91 Z1393 91),(R Z6454 u94 94),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2428,Z3472⟩,⟨⟨(R u68 Z379 68),(R (R Z5665 u42 42) u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u103 Z1797 103),(R (R Z6862 u64 64) u128 128),(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2661,Z3826⟩,⟨⟨(R u15 Z718 15),Z5824,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1973,Z7260,Z1973,Z1973⟩,(R u53 Z2821 53),(R (R Z4384 u42 42) u106 106)⟩,⟨⟨Z1087,Z6162,Z1087,Z1087⟩,⟨Z2233,(R (R (R Z7651 u64 64) u94 94) u128 128),Z2233,Z2233⟩,(R u121 Z3036 121),(R Z4722 u124 124)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z5374 u42 42) u90 90) u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1509,(R (R (R Z6568 u64 64) u94 94) u128 128),Z1509,Z1509⟩,Z2465,Z3595⟩,⟨⟨(R u91 Z535 91),(R (R Z5754 u42 42) u106 106),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u4 Z1838 4),(R (R Z6931 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2724 53),Z3874⟩,⟨⟨(R u65 Z845 65),Z5852,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u103 Z2025 103),(R (R Z7342 u64 64) u128 128),(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R Z2884 u64 64),(R (R Z4558 u42 42) u106 106)⟩,⟨⟨(R Z1127 u94 94),Z6236,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z7751 u94 94),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,(R u121 (R u117 Z3149 117) 121),(R Z5112 u124 124)⟩⟩,⟨⟨⟨Z244,(R (R Z5405 u90 90) u124 124),Z244,Z244⟩,⟨(R u96 (R u92 Z1637 92) 96),Z6654,(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩,Z2495,Z3675⟩,⟨⟨(R u78 Z634 78),(R (R Z5770 u42 42) u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z7006,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R u117 Z2748 117),(R (R Z4152 u42 42) u106 106)⟩,⟨⟨(R Z938 u27 27),(R Z5990 u94 94),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u103 Z2060 103),(R Z7449 u94 94),(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u57 Z2926 57),(R (R Z4585 u42 42) u106 106)⟩,⟨⟨Z1176,(R Z6310 u94 94),Z1176,Z1176⟩,⟨Z2342,(R (R Z7790 u64 64) u128 128),Z2342,Z2342⟩,Z3237,(R (R Z5156 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5170,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1181,Z6330,Z1181,Z1181⟩,⟨Z2348,(R (R Z7816 u64 64) u128 128),Z2348,Z2348⟩,Z3263⟩,⟨⟨(R u78 Z263 78),(R (R Z5412 u90 90) u124 124),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u1 Z1663 1),(R (R Z6672 u64 64) u128 128),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2506 u128 128),Z3706⟩,⟨⟨(R u78 Z680 78),(R (R Z5775 u42 42) u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R (R Z7026 u64 64) u128 128),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,Z2753,Z4166⟩,⟨⟨Z956,Z6022,Z956,Z956⟩,⟨Z2070,Z7457,Z2070,Z2070⟩,(R u121 Z2933 121),Z4602⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5271 u42 42) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z6398 u64 64) u128 128),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2401,Z3380⟩,⟨⟨(R u4 Z351 4),(R Z5563 u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1761,Z6716,Z1761,Z1761⟩,Z2606,Z3775⟩,⟨⟨(R u15 Z707 15),Z5794,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1961,(R (R Z7187 u64 64) u128 128),Z1961,Z1961⟩,(R u117 Z2785 117),(R (R (R Z4274 u42 42) u90 90) u106 106)⟩,⟨⟨(R u117 Z1056 117),(R (R Z6098 u64 64) u128 128),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2194,(R (R Z7511 u64 64) u128 128),Z2194,Z2194⟩,(R u57 Z2951 57),Z4674⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z5330 u42 42) u90 90) u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1471,Z6482,Z1471,Z1471⟩,Z2439,Z3531⟩,⟨⟨(R u1 Z398 1),(R (R Z5670 u42 42) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1815,Z6901,Z1815,Z1815⟩,Z2671,Z3833⟩,⟨⟨(R u15 Z723 15),Z5830,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u103 Z2007 103),(R (R Z7282 u64 64) u128 128),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u117 (R u103 Z2844 103) 117),(R (R Z4475 u42 42) u106 106)⟩,⟨⟨Z1099,Z6182,Z1099,Z1099⟩,⟨Z2240,(R (R Z7677 u64 64) u128 128),Z2240,Z2240⟩,(R u121 (R u91 Z3041 91) 121),(R Z5074 u90 90)⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R (R Z5380 u42 42) u90 90) u106 106),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u15 Z1569 15),(R (R Z6600 u64 64) u128 128),(R u15 Z1569 15),(R u15 Z1569 15)⟩,(R Z2477 u64 64),Z3633⟩,⟨⟨(R u4 Z557 4),(R (R Z5759 u42 42) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u68 Z1857 68),Z6942,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2736 53),Z3879⟩,⟨⟨Z877,(R Z5866 u124 124),Z877,Z877⟩,⟨Z2030,Z7367,Z2030,Z2030⟩,(R Z2906 u128 128),(R (R Z4566 u42 42) u106 106)⟩,⟨⟨Z1135,Z6260,Z1135,Z1135⟩,⟨Z2296,(R (R (R Z7758 u64 64) u94 94) u128 128),Z2296,Z2296⟩,(R Z3182 u64 64),Z5131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5190 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1207 u32 32),Z6342,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2362,Z7833,Z2362,Z2362⟩,Z3337⟩,⟨⟨Z277,(R (R Z5542 u42 42) u106 106),Z277,Z277⟩,⟨(R u65 Z1692 65),(R (R Z6686 u64 64) u128 128),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 (R u117 Z2538 117) 121),Z3729⟩,⟨⟨(R u78 Z687 78),(R (R Z5779 u42 42) u106 106),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1924,(R (R Z7035 u64 64) u128 128),Z1924,Z1924⟩,(R u53 Z2757 53),Z4184⟩,⟨⟨(R u4 Z973 4),Z6038,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u57 Z2095 57),Z7474,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2937 121),Z4624⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5276 u42 42) u106 106),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1305,Z6418,Z1305,Z1305⟩,Z2407,Z3415⟩,⟨⟨(R u68 Z365 68),Z5582,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1765,Z6787,Z1765,Z1765⟩,Z2610,Z3782⟩,⟨⟨(R u15 Z711 15),Z5802,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1965,Z7198,Z1965,Z1965⟩,(R u117 Z2789 117),(R Z4298 u90 90)⟩,⟨⟨(R u117 Z1064 117),Z6118,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2207,(R (R Z7538 u64 64) u128 128),Z2207,Z2207⟩,(R (R (R Z2998 u90 90) u106 106) u124 124),Z4680⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5334 u90 90),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1495 u94 94),(R Z6538 u94 94),(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2454,Z3548⟩,⟨⟨(R u65 Z424 65),Z5692,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u4 Z1827 4),Z6913,(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2704,Z3858⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5834,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u103 Z2012 103),(R (R Z7291 u64 64) u128 128),(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u117 (R u103 Z2848 103) 117),Z4496⟩,⟨⟨Z1114,Z6210,Z1114,Z1114⟩,⟨Z2248,(R (R Z7687 u64 64) u128 128),Z2248,Z2248⟩,(R u57 (R u53 Z3110 53) 57),(R Z5083 u90 90)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5392 u90 90),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1583 96),(R (R Z6626 u64 64) u128 128),(R u96 Z1583 96),(R u96 Z1583 96)⟩,Z2482,Z3642⟩,⟨⟨(R u15 Z613 15),(R (R Z5763 u42 42) u106 106),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u68 Z1863 68),(R (R Z6970 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2740 117),Z3883⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5954,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2047,Z7392,Z2047,Z2047⟩,(R Z2910 u128 128),(R (R Z4574 u42 42) u106 106)⟩,⟨⟨Z1153,Z6282,Z1153,Z1153⟩,⟨Z2318,(R (R (R Z7765 u64 64) u94 94) u128 128),Z2318,Z2318⟩,(R (R Z3207 u94 94) u128 128),(R (R Z5149 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5225 u42 42) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 Z1217 96),Z6354,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2382,(R (R Z7839 u64 64) u128 128),Z2382,Z2382⟩,Z3353⟩,⟨⟨Z334,(R (R Z5546 u42 42) u106 106),Z334,Z334⟩,⟨Z1724,(R (R Z6698 u64 64) u128 128),Z1724,Z1724⟩,Z2560,Z3739⟩,⟨⟨(R u78 Z696 78),(R (R (R Z5783 u42 42) u106 106) u124 124),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1939,(R (R (R Z7136 u64 64) u94 94) u128 128),Z1939,Z1939⟩,(R u53 Z2761 53),(R (R Z4214 u42 42) u106 106)⟩,⟨⟨(R u4 Z986 4),Z6054,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u121 Z2121 121),Z7479,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2942 121),(R Z4640 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5291,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u92 (R u91 Z1373 91) 92),Z6434,(R u92 (R u91 Z1373 91) 92),(R u92 (R u91 Z1373 91) 92)⟩,(R u15 Z2414 15),Z3430⟩,⟨⟨(R u68 Z372 68),Z5586,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1790 u39 39),(R (R Z6828 u64 64) u128 128),(R Z1790 u39 39),(R Z1790 u39 39)⟩,Z2634,Z3803⟩,⟨⟨(R u15 Z715 15),Z5816,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1970,(R Z7248 u94 94),Z1970,Z1970⟩,(R u53 Z2810 53),Z4374⟩,⟨⟨Z1070,Z6146,Z1070,Z1070⟩,⟨Z2222,(R (R (R Z7596 u64 64) u94 94) u128 128),Z2222,Z2222⟩,(R u57 Z3002 57),Z4696⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z5353 u42 42) u90 90) u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1499,(R Z6558 u94 94),Z1499,Z1499⟩,Z2459,Z3589⟩,⟨⟨(R Z464 u42 42),(R Z5699 u124 124),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u4 Z1834 4),Z6923,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R (R Z2717 u84 84) u124 124),Z3866⟩,⟨⟨(R u1 Z814 1),Z5838,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 Z2021 103),Z7303,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R Z2880 u64 64),Z4508⟩,⟨⟨(R Z1124 u94 94),Z6226,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2266 u42 42),(R Z7739 u94 94),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u121 (R u117 Z3136 117) 121),Z5106⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z5396 u90 90),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u91 Z1590 91),Z6642,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2489,Z3649⟩,⟨⟨(R u78 Z631 78),(R (R Z5767 u42 42) u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u53 Z1879 53),(R (R (R Z7000 u64 64) u94 94) u128 128),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2744 117),Z4134⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5974,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u103 Z2057 103),(R Z7444 u94 94),(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u57 Z2918 57),(R (R (R Z4580 u42 42) u106 106) u124 124)⟩,⟨⟨Z1165,Z6294,Z1165,Z1165⟩,⟨Z2325,Z7783,Z2325,Z2325⟩,(R Z3233 u64 64),(R (R Z5153 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5248 u42 42) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z1228 96),Z6374,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u78 Z2389 78),(R (R Z7847 u64 64) u128 128),(R u78 Z2389 78),(R u78 Z2389 78)⟩,Z3372⟩,⟨⟨(R u4 Z341 4),(R (R Z5550 u42 42) u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1738 u42 42),(R (R Z6706 u64 64) u128 128),(R Z1738 u42 42),(R Z1738 u42 42)⟩,Z2582,Z3759⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R (R Z5787 u42 42) u106 106) u124 124),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1949,Z7179,Z1949,Z1949⟩,(R u117 Z2781 117),Z4240⟩,⟨⟨(R u53 Z1032 53),Z6082,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u121 Z2128 121),(R (R Z7485 u64 64) u128 128),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z2946,Z4652⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5309,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1447,Z6466,Z1447,Z1447⟩,(R u103 Z2429 103),Z3488⟩,⟨⟨Z384,(R (R Z5666 u42 42) u106 106),Z384,Z384⟩,⟨(R u103 Z1802 103),(R (R Z6873 u64 64) u128 128),(R u103 Z1802 103),(R u103 Z1802 103)⟩,Z2665,Z3827⟩,⟨⟨(R u15 Z719 15),(R Z5825 u124 124),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1974,Z7261,Z1974,Z1974⟩,(R u117 Z2833 117),Z4408⟩,⟨⟨Z1088,(R (R Z6166 u64 64) u128 128),Z1088,Z1088⟩,⟨Z2236,(R (R Z7659 u64 64) u128 128),Z2236,Z2236⟩,(R u121 Z3037 121),(R Z5057 u90 90)⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u76 76) u84 84),(R (R (R Z5375 u42 42) u90 90) u106 106),(R (R (R u68 Z174 68) u76 76) u84 84),(R (R (R u68 Z174 68) u76 76) u84 84)⟩,⟨Z1518,Z6578,Z1518,Z1518⟩,Z2467,Z3596⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z5755 u42 42) u106 106),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u68 Z1848 68),(R Z6936 u94 94),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2725 53),Z3875⟩,⟨⟨(R u65 Z849 65),Z5856,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u103 Z2026 103),(R Z7353 u94 94),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R Z2885 u64 64),(R (R Z4560 u42 42) u106 106)⟩,⟨⟨(R Z1128 u94 94),Z6238,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z7753 u64 64) u94 94) u128 128),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,Z3158,Z5113⟩⟩,⟨⟨⟨(R Z249 u14 14),(R Z5407 u90 90),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u96 (R u92 Z1638 92) 96),Z6658,(R u96 (R u92 Z1638 92) 96),(R u96 (R u92 Z1638 92) 96)⟩,Z2498,Z3677⟩,⟨⟨(R u78 Z635 78),(R (R (R Z5771 u42 42) u106 106) u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u117 Z1903 117),(R (R Z7008 u64 64) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2749 117),Z4154⟩,⟨⟨Z940,Z5994,Z940,Z940⟩,⟨(R u103 Z2062 103),(R Z7450 u94 94),(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u57 Z2928 57),(R (R Z4586 u42 42) u106 106)⟩,⟨⟨Z1177,Z6316,Z1177,Z1177⟩,⟨Z2344,(R (R Z7793 u64 64) u128 128),Z2344,Z2344⟩,(R Z3258 u128 128),Z5163⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21235 ok21235)
