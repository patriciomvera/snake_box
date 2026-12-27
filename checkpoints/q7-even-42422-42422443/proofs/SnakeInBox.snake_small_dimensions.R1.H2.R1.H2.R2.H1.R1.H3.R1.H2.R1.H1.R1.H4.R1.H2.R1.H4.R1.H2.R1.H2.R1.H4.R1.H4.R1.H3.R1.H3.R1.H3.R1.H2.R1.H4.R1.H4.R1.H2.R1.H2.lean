import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1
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
private def s27671 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309881) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 1144050653250650140) (lf 1351717) (lf 1351717)) (node (lf 4094107681) (lf 1022435873004388378) (lf 4094107681) (lf 4094107681)) (node (lf 107598678076773038304280644) (lf 8117540273311982485564) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 7379454317793767374980) (lf 3449251) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11745452171) (lf 9372062977818008420398) (lf 11745452171) (lf 11745452171)) (node (lf 15638143177) (lf 1022425979681292348) (lf 15638143177) (lf 15638143177)) (lf 7315693645)) (node (node (lf 5570207763) (lf 837768495663366196) (lf 5570207763) (lf 5570207763)) (node (lf 12550840499) (lf 9298185946023162839116) (lf 12550840499) (lf 12550840499)) (node (lf 1794259) (lf 8117414146134136815628) (lf 1794259) (lf 1794259)) (lf 8523800663)) (node (node (lf 981886983751221386) (lf 1135043454465704056) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105016045559963) (lf 9372081032898448162936) (lf 105016045559963) (lf 105016045559963)) (node (lf 14698569883) (lf 8117396139432208695322) (lf 14698569883) (lf 14698569883)) (lf 3547567))) (node (node (node (lf 1335435) (lf 3342661) (lf 1335435) (lf 1335435)) (node (lf 8412490009117514285188) (lf 9298122878036193493036) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14161600707) (lf 1022424878290599968) (lf 14161600707) (lf 14161600707)) (lf 135805324288167)) (node (node (lf 1155085) (lf 95666437472284) (lf 1155085) (lf 1155085)) (node (lf 103915728511141) (lf 9298167918430513791028) (lf 103915728511141) (lf 103915728511141)) (node (lf 51132458688581) (lf 1044959921408114758) (lf 51132458688581) (lf 51132458688581)) (lf 7449927759)) (node (node (lf 10182836929063844724740) (lf 1144016568860000314) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916265447603) (lf 9371981930616901648462) (lf 103916265447603) (lf 103916265447603)) (node (lf 120960776290500) (lf 7010501416418004992014) (lf 120960776290500) (lf 120960776290500)) (lf 66527500640313)) (node (node (lf 51131384602653) (lf 1135002771930857500) (lf 51131384602653) (lf 51131384602653)) (node (lf 33539064504349) (lf 1022438071088152588) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103322218715) (lf 7010555469509138186272) (lf 139103322218715) (lf 139103322218715)) (lf 3244303))) (node (node (node (lf 122887) (lf 3227993) (lf 122887) (lf 122887)) (node (lf 2751782949) (lf 9371756733043346669614) (lf 2751782949) (lf 2751782949)) (node (lf 8412634141899923931268) (lf 1022413883576811558) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16712016103)) (node (node (lf 1171471) (lf 126450682527751) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122169894) (lf 9298122885732774887482) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121509793800333) (lf 7969669056758351577100) (lf 121509793800333) (lf 121509793800333)) (lf 1941737)) (node (node (lf 2214797335) (lf 1008923973201428566) (lf 2214797335) (lf 2214797335)) (node (lf 12819308711) (lf 9371981935014948159574) (lf 12819308711) (lf 12819308711)) (node (lf 14564384919) (lf 6936696429023057936404) (lf 14564384919) (lf 14564384919)) (lf 1007675)) (node (node (lf 1319055) (lf 1026932871938015260) (lf 1319055) (lf 1319055)) (node (lf 139100906021045) (lf 1022401787740766228) (lf 139100906021045) (lf 139100906021045)) (node (lf 17114554583) (lf 8117423164328507850784) (lf 17114554583) (lf 17114554583)) (lf 3490077))) (node (node (node (lf 79791760605869320014184452) (lf 3424615) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12416524453) (lf 8265105211006091182126) (lf 12416524453) (lf 12416524453)) (node (lf 1646665) (lf 1022424879364341808) (lf 1646665) (lf 1646665)) (lf 614443)) (node (node (lf 2214731789) (lf 1135001673023848492) (lf 2214731789) (lf 2214731789)) (node (lf 3288719405) (lf 9372062984415078187066) (lf 3288719405) (lf 3288719405)) (node (lf 1695949) (lf 8560009903114404757516) (lf 1695949) (lf 1695949)) (lf 2023603)) (node (node (lf 12416458905) (lf 1117015861816655968) (lf 12416458905) (lf 12416458905)) (node (lf 12416622761) (lf 9298185957018279116896) (lf 12416622761) (lf 12416622761)) (node (lf 14564384921) (lf 7010483406417541988374) (lf 14564384921) (lf 14564384921)) (lf 1148555360443678910)) (node (node (lf 2214830097) (lf 1026940568519524380) (lf 2214830097) (lf 2214830097)) (node (lf 17114325179) (lf 1022407285433204758) (lf 17114325179) (lf 17114325179)) (node (lf 1843417) (lf 8117414165925346115632) (lf 1843417) (lf 1843417)) (lf 3457321)))) (node (node (node (node (lf 286739) (lf 3473723) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 6862999537914772619308) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 499745) (lf 1044959918455324698) (lf 499745) (lf 499745)) (lf 130307497435301)) (node (node (lf 1812062219) (lf 3416479) (lf 1812062219) (lf 1812062219)) (node (lf 1417261) (lf 9371864822732938641460) (lf 1417261) (lf 1417261)) (node (lf 6107537483) (lf 1044959920737026108) (lf 6107537483) (lf 6107537483)) (lf 7315497005)) (node (node (lf 12013707411) (lf 1026919680013271092) (lf 12013707411) (lf 12013707411)) (node (lf 1466531) (lf 9372062994310682837068) (lf 1466531) (lf 1466531)) (node (lf 14430134419) (lf 8560262104693537964044) (lf 14430134419) (lf 14430134419)) (lf 16712130775)) (node (node (lf 51129505521691) (lf 1144052852743716988) (lf 51129505521691) (lf 51129505521691)) (node (lf 105015911211163) (lf 1022401787203895308) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332555817037) (lf 8560262112390119358490) (lf 53332555817037) (lf 53332555817037)) (lf 3227913))) (node (node (node (lf 1597603) (lf 3293511) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 9371927868729675431980) (lf 1368103) (lf 1368103)) (node (lf 55530236715075) (lf 1022438072430329888) (lf 55530236715075) (lf 55530236715075)) (lf 9076870068535266394278)) (node (node (lf 80999653353768227677749252) (lf 102263507337244) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 9371981916323250487348) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249124504285601153092) (lf 5903597691702104670220) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 7449731119)) (node (node (lf 12147957909) (lf 1026932874152804428) (lf 12147957909) (lf 12147957909)) (node (lf 103915996995733) (lf 8265123247394833252438) (lf 103915996995733) (lf 103915996995733)) (node (lf 120960776175764) (lf 5903633724897170210836) (lf 120960776175764) (lf 120960776175764)) (lf 136905775325369)) (node (node (lf 51131384569869) (lf 1026919677798285340) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860061) (lf 1022399588314824718) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101305037) (lf 7010591498306157215776) (lf 15101305037) (lf 15101305037)) (lf 3227925))) (node (node (node (lf 1171591) (lf 3440987) (lf 1171591) (lf 1171591)) (node (lf 3288670245) (lf 8043618181331607306286) (lf 3288670245) (lf 3288670245)) (node (lf 56630687948871) (lf 1022421580158320678) (lf 56630687948871) (lf 56630687948871)) (lf 136904835899561)) (node (node (lf 81605370723237347941498886) (lf 138547391594524) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 97318524510351) (lf 9298140900131284402234) (lf 97318524510351) (lf 97318524510351)) (node (lf 1504262753983479822) (lf 6936669403027247153164) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 958563)) (node (node (lf 3825410069) (lf 1144031962157006934) (lf 3825410069) (lf 3825410069)) (node (lf 16577405079) (lf 9150593986731289870426) (lf 16577405079) (lf 16577405079)) (node (lf 14430036119) (lf 8117288049742616723476) (lf 14430036119) (lf 14430036119)) (lf 2056379)) (node (node (lf 1269911) (lf 1144026463994478620) (lf 1269911) (lf 1269911)) (node (lf 1135011022429913260) (lf 1022413882368851988) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 17114521807) (lf 8560262115688654241824) (lf 17114521807) (lf 17114521807)) (lf 3277089))) (node (node (node (lf 1384583) (lf 3359083) (lf 1384583) (lf 1384583)) (node (lf 15637881001) (lf 9298140893534214635566) (lf 15637881001) (lf 15637881001)) (node (lf 5973286981) (lf 1130524464560963632) (lf 5973286981) (lf 5973286981)) (lf 1941707)) (node (node (lf 10805715087) (lf 810743599364210734) (lf 10805715087) (lf 10805715087)) (node (lf 97318524526737) (lf 9371873843126332932172) (lf 97318524526737) (lf 97318524526737)) (node (lf 1843407) (lf 7231862344203410636812) (lf 1843407) (lf 1843407)) (lf 1859795)) (node (node (lf 1269787) (lf 1144037459580928096) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 9371981940512506298464) (lf 16711622809) (lf 16711622809)) (node (lf 16711884953) (lf 8560136009401529499670) (lf 16711884953) (lf 16711884953)) (lf 8523817057)) (node (node (lf 6509830161) (lf 1026943867054456860) (lf 6509830161) (lf 6509830161)) (node (lf 17114325167) (lf 1022424877619511318) (lf 17114325167) (lf 17114325167)) (node (lf 15101272225) (lf 7231970454783723536440) (lf 15101272225) (lf 15101272225)) (lf 3457325)))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 9297996777246626889772) (lf 99517413499043) (lf 99517413499043)) (node (lf 401441) (lf 1022413883174158368) (lf 401441) (lf 401441)) (lf 1892455)) (node (node (lf 11476770955) (lf 3539325) (lf 11476770955) (lf 11476770955)) (node (lf 90671650296583557193433100) (lf 9298122882434240004148) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14698520779) (lf 1130524465500487742) (lf 14698520779) (lf 14698520779)) (lf 1941677)) (node (node (lf 12013756563) (lf 1144013270459334708) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 9298140911126400680014) (lf 1482805) (lf 1482805)) (node (lf 14564352197) (lf 5903651735997144842254) (lf 14564352197) (lf 14564352197)) (lf 2089207)) (node (node (lf 33537051025421) (lf 963864884028997660) (lf 33537051025421) (lf 33537051025421)) (node (lf 9224218816401005428890) (lf 1022408384273760268) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 51133398229021) (lf 6936714450018637217824) (lf 51133398229021) (lf 51133398229021)) (lf 3178765))) (node (node (node (lf 172037) (lf 3490125) (lf 172037) (lf 172037)) (node (lf 88859811084653856798556166) (lf 9371954890327439704108) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11953940559313576148996) (lf 1022418281489170468) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 57731273498697)) (node (node (lf 81000834017453136398098436) (lf 117656804573212) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8707709976289488486540) (lf 9298077849736501100602) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14832738507) (lf 5903624713299868942348) (lf 14832738507) (lf 14832738507)) (lf 1958063)) (node (node (lf 10256777027746147745798) (lf 1135019265209892940) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101716973625493) (lf 8486511197877514797142) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 6493947549655459119124) (lf 48934106488855) (lf 48934106488855)) (lf 136905708208312)) (node (node (lf 10805797015) (lf 1008908577555300380) (lf 10805797015) (lf 10805797015)) (node (lf 4094009373) (lf 1022413881966198798) (lf 4094009373) (lf 4094009373)) (node (lf 15101288663) (lf 7010609512704666730528) (lf 15101288663) (lf 15101288663)) (lf 3211543))) (node (node (node (lf 139271) (lf 3342685) (lf 139271) (lf 139271)) (node (lf 7046832169) (lf 9371783754641110941742) (lf 7046832169) (lf 7046832169)) (node (lf 98531217821735768226848774) (lf 1022438072832983078) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 909421)) (node (node (lf 11745222795) (lf 783720902088310828) (lf 11745222795) (lf 11745222795)) (node (lf 131404458762415) (lf 9150593969139103825978) (lf 131404458762415) (lf 131404458762415)) (node (lf 13893197967) (lf 6125039685380314759180) (lf 13893197967) (lf 13893197967)) (lf 974931)) (node (node (lf 5973155865) (lf 1144034161046044762) (lf 5973155865) (lf 5973155865)) (node (lf 1107989974287270054) (lf 9298185953719744233562) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 66526963769431) (lf 7231970434992514236436) (lf 66526963769431) (lf 66526963769431)) (lf 139104127525053)) (node (node (lf 12819030159) (lf 1144027563506122780) (lf 12819030159) (lf 12819030159)) (node (lf 138551150149804) (lf 1022424877485293588) (lf 138551150149804) (lf 138551150149804)) (node (lf 1144037465285902542) (lf 7305703376888051138596) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 3227941))) (node (node (node (lf 1384581) (lf 3539307) (lf 1384581) (lf 1384581)) (node (lf 3154468899) (lf 9150593962542034059310) (lf 3154468899) (lf 3154468899)) (node (lf 1646791) (lf 1022421581366280248) (lf 1646791) (lf 1646791)) (lf 1958091)) (node (node (lf 11879456909) (lf 1008901983103090734) (lf 11879456909) (lf 11879456909)) (node (lf 11879686313) (lf 8265123241897275113548) (lf 11879686313) (lf 11879686313)) (node (lf 1843405) (lf 7231916387398939181068) (lf 1843405) (lf 1843405)) (lf 8389599349)) (node (node (lf 10404368996933625331722) (lf 1135032459349426276) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1531963) (lf 9150621013826612281444) (lf 1531963) (lf 1531963)) (node (lf 12765696388745191374922) (lf 6936696432321592819738) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 1024121)) (node (node (lf 1335331) (lf 1144037459110920220) (lf 1335331) (lf 1335331)) (node (lf 516157) (lf 1044959918186889238) (lf 516157) (lf 516157)) (node (lf 1876195) (lf 7231979464182001549372) (lf 1876195) (lf 1876195)) (lf 3457327)))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1204359) (lf 1204359)) (node (lf 125905692598437) (lf 9298086849239174463532) (lf 125905692598437) (lf 125905692598437)) (node (lf 5570650179) (lf 1022420480244023328) (lf 5570650179) (lf 5570650179)) (lf 108203214782563847118798886)) (node (node (lf 13624270987) (lf 3441023) (lf 13624270987) (lf 13624270987)) (node (lf 90673421238059478307602444) (lf 9371927873127721943092) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14698504387) (lf 1022438074846249028) (lf 14698504387) (lf 14698504387)) (lf 16980484301)) (node (node (lf 29139004465171) (lf 1008908577555300359) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339638464533) (lf 9371954909019137376334) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832836805) (lf 6493974567954688507918) (lf 14832836805) (lf 14832836805)) (lf 2039929)) (node (node (lf 33537319477269) (lf 1135001672419213340) (lf 33537319477269) (lf 33537319477269)) (node (lf 4094124077) (lf 1022421578413490188) (lf 4094124077) (lf 4094124077)) (node (lf 68725987057693) (lf 7010510433512864399392) (lf 68725987057693) (lf 68725987057693)) (lf 3293453))) (node (node (node (lf 1220741) (lf 3457359) (lf 1220741) (lf 1220741)) (node (lf 11745419427) (lf 9371981911925203976236) (lf 11745419427) (lf 11745419427)) (node (lf 125907840311491) (lf 1022424878559035428) (lf 125907840311491) (lf 125907840311491)) (lf 13282128667113555558440)) (node (node (lf 918813498284261508) (lf 125353251864604) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941189316623) (lf 9298086856935755857978) (lf 26941189316623) (lf 26941189316623)) (node (lf 13758931085) (lf 7010429357724455305228) (lf 13758931085) (lf 13758931085)) (lf 17114718383)) (node (node (lf 14429642899) (lf 1135020364721520718) (lf 14429642899) (lf 14429642899)) (node (lf 828761849185206420) (lf 9150611998930776129622) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12618104419007622332438) (lf 7969687075554907602964) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2056315)) (node (node (lf 10805764239) (lf 1144016568389681180) (lf 10805764239) (lf 10805764239)) (node (lf 68723570810925) (lf 1022435872199081998) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843415) (lf 8560136014899087638560) (lf 1843415) (lf 1843415)) (lf 3326231))) (node (node (node (lf 335889) (lf 3424613) (lf 335889) (lf 335889)) (node (lf 11879653543) (lf 9371864819434403758126) (lf 11879653543) (lf 11879653543)) (node (lf 8486430125394151096454) (lf 1022420481317765168) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 909387)) (node (node (lf 1187857) (lf 1008900883457245228) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651726) (lf 9371972912422530613306) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1695887) (lf 7010483400919983849484) (lf 1695887) (lf 1695887)) (lf 111830139851395718072385586)) (node (node (lf 14563877015) (lf 1026943867054456839) (lf 14563877015) (lf 14563877015)) (node (lf 1107989973884518550) (lf 9298276025712291807322) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 12691900403601495359512) (lf 7969687076654419230742) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 1139548160517701820)) (node (node (lf 855771900466610318) (lf 1117010363385823260) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 8523341871) (lf 1130524462681915412) (lf 8523341871) (lf 8523341871)) (node (lf 6510321697) (lf 7231979452087373643814) (lf 6510321697) (lf 6510321697)) (lf 3211559))) (node (node (node (lf 1646737) (lf 3424627) (lf 1646737) (lf 1646737)) (node (lf 12550774955) (lf 9371972905825460846638) (lf 12550774955) (lf 12550774955)) (node (lf 14564270277) (lf 1044959920468590648) (lf 14564270277) (lf 14564270277)) (lf 2056363)) (node (node (lf 1450129) (lf 1135002771930857479) (lf 1450129) (lf 1450129)) (node (lf 3959857203) (lf 8486511192379956658252) (lf 3959857203) (lf 3959857203)) (node (lf 1008919579920498832) (lf 7969822179145682452492) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 7852564533)) (node (node (lf 14698111115) (lf 1135033558861054054) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124558541550600218) (lf 9372081021903331885156) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12765696388194831515674) (lf 6789194537325686030362) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3195139)) (node (node (lf 11476967587) (lf 1117019159478976540) (lf 11476967587) (lf 11476967587)) (node (lf 4228259873) (lf 1022420479841370138) (lf 4228259873) (lf 4228259873)) (node (lf 1876069) (lf 8560145037491505184828) (lf 1876069) (lf 1876069)) (lf 3473717))))) (node (node (node (node (node (lf 548869) (lf 3359035) (lf 548869) (lf 548869)) (node (lf 55528894275619) (lf 1144052852273938460) (lf 55528894275619) (lf 55528894275619)) (node (lf 499769) (lf 1130522264061280282) (lf 499769) (lf 499769)) (node (lf 107598678076773038304280612) (lf 8560262131081817030716) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1138699) (lf 3187075) (lf 1138699) (lf 1138699)) (node (lf 12550758563) (lf 9372080992216517935150) (lf 12550758563) (lf 12550758563)) (node (lf 1663051) (lf 1130512370738184252) (lf 1663051) (lf 1663051)) (lf 7315693613)) (node (node (lf 1812127763) (lf 837768495797583924) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 9371972922318135263308) (lf 12148170915) (lf 12148170915)) (node (lf 1728707) (lf 8560136003903971360780) (lf 1728707) (lf 1728707)) (lf 7986798679)) (node (node (lf 18143888236565) (lf 1144050653720461432) (lf 18143888236565) (lf 18143888236565)) (node (lf 103916399648939) (lf 1022395190134030348) (lf 103916399648939) (lf 103916399648939)) (node (lf 14698504347) (lf 7010609509406131847194) (lf 14698504347) (lf 14698504347)) (lf 3383707))) (node (node (node (lf 1597579) (lf 3162439) (lf 1597579) (lf 1597579)) (node (lf 8412526037914533249156) (lf 9371909854331165917228) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14161633475) (lf 1022425977802244128) (lf 14161633475) (lf 14161633475)) (lf 128108608413863)) (node (node (lf 24740957921293) (lf 95666571690012) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318390243469) (lf 9371954894725486215220) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 1022438076188426328) (lf 42336231399437) (lf 42336231399437)) (lf 7449927727)) (node (node (lf 10182836931262867980292) (lf 1144016568994218042) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101716973740197) (lf 9298276019115222040654) (lf 101716973740197) (lf 101716973740197)) (node (lf 120960776290452) (lf 7969786151448175050766) (lf 120960776290452) (lf 120960776290452)) (lf 113643491687329514818043960)) (node (node (lf 33537050976269) (lf 1144009971319816220) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860085) (lf 1130524462145044492) (lf 68723570860085) (lf 68723570860085)) (node (lf 14832853197) (lf 7969786161343779700768) (lf 14832853197) (lf 14832853197)) (lf 3293455))) (node (node (node (lf 188423) (lf 3277145) (lf 188423) (lf 188423)) (node (lf 3288670247) (lf 7527109347266800336942) (lf 3288670247) (lf 3288670247)) (node (lf 1630279) (lf 1022418281623388198) (lf 1630279) (lf 1630279)) (lf 15638257833)) (node (node (lf 43433863553039) (lf 126452897726492) (lf 43433863553039) (lf 43433863553039)) (node (lf 91277957943850287122169870) (lf 9371909862027747311674) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854107422429315212) (lf 5903651734897633214476) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1941681)) (node (node (lf 3825410071) (lf 1008923973335646294) (lf 3825410071) (lf 3825410071)) (node (lf 12819308695) (lf 9298276023513268551766) (lf 12819308695) (lf 12819308695)) (node (lf 135804250415303) (lf 7010483405318030360596) (lf 135804250415303) (lf 135804250415303)) (lf 2072827)) (node (node (lf 1564833) (lf 1035940071326973980) (lf 1564833) (lf 1564833)) (node (lf 139100906021037) (lf 1022405086275698708) (lf 139100906021037) (lf 139100906021037)) (node (lf 1794263) (lf 8560145022098342395936) (lf 1794263) (lf 1794263)) (lf 3522845))) (node (node (node (lf 1106053) (lf 3457383) (lf 1106053) (lf 1106053)) (node (lf 15637749925) (lf 9298122879135705120814) (lf 15637749925) (lf 15637749925)) (node (lf 4899528773) (lf 1022425978875985968) (lf 4899528773) (lf 4899528773)) (lf 109412288176133264657432618)) (node (node (lf 3288473613) (lf 1135001673158066220) (lf 3288473613) (lf 3288473613)) (node (lf 3288719401) (lf 9372080998813587701818) (lf 3288719401) (lf 3288719401)) (node (lf 13893214353) (lf 6493992581253686394892) (lf 13893214353) (lf 13893214353)) (lf 2056419)) (node (node (lf 14563942553) (lf 1117015861950873696) (lf 14563942553) (lf 14563942553)) (node (lf 12416622745) (lf 9371972933313251541088) (lf 12416622745) (lf 12416622745)) (node (lf 16711950553) (lf 7969714098252183502870) (lf 16711950553) (lf 16711950553)) (lf 8523849849)) (node (node (lf 53328528777233) (lf 1117012562409111580) (lf 53328528777233) (lf 53328528777233)) (node (lf 12819325103) (lf 1022408384944848918) (lf 12819325103) (lf 12819325103)) (node (lf 1843361) (lf 7231979457584931782704) (lf 1843361) (lf 1843361)) (lf 3375405)))) (node (node (node (node (lf 548883) (lf 3506491) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 8264952087519248678956) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 3825606689) (lf 1022407286104293408) (lf 3825606689) (lf 3825606689)) (lf 1062977070778040516)) (node (node (lf 5033287691) (lf 3441021) (lf 5033287691) (lf 5033287691)) (node (lf 33538393350181) (lf 9371873829932193398836) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107553867) (lf 1130531062436134972) (lf 6107553867) (lf 6107553867)) (lf 1941733)) (node (node (lf 14161191059) (lf 1135006071070359604) (lf 14161191059) (lf 14161191059)) (node (lf 1466515) (lf 9372081008709192351820) (lf 1466515) (lf 1466515)) (node (lf 14698569923) (lf 5903624714399380570126) (lf 14698569923) (lf 14698569923)) (lf 2040055)) (node (node (lf 15944730714125) (lf 1144052852273938439) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227824150620029098) (lf 1022405085738827788) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725987057755) (lf 6125057710773940551712) (lf 68725987057755) (lf 68725987057755)) (lf 3260681))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628003282983) (lf 8412724198492798189612) (lf 56628003282983) (lf 56628003282983)) (node (lf 55530505150531) (lf 1130524463487221792) (lf 55530505150531) (lf 55530505150531)) (lf 9076870067985174806694)) (node (node (lf 81000833945388945089052676) (lf 102263641554972) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6936768500368374268044) (lf 9372062981116543303732) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249124504285601153036) (lf 6493893502061884063756) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 1958119)) (node (node (lf 810731505810817156) (lf 1026932874287022156) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 99517816152213) (lf 9298140915524447191126) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 6789077440436839301140) (lf 1761367) (lf 1761367)) (lf 136904835801273)) (node (node (lf 85837127663781805736280084) (lf 1116991671687872540) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094074925) (lf 1022405085873045518) (lf 4094074925) (lf 4094074925)) (node (lf 16980386013) (lf 7305739403486046912544) (lf 16980386013) (lf 16980386013)) (lf 3277077))) (node (node (node (lf 1237127) (lf 3473755) (lf 1237127) (lf 1237127)) (node (lf 3825541157) (lf 8264979110216524578862) (lf 3825541157) (lf 3825541157)) (node (lf 98530627489893313900199942) (lf 1022424878693253158) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16712016073)) (node (node (lf 9961593105863934074886) (lf 138547525812252) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 105015240155303) (lf 9371927876426256826426) (lf 105015240155303) (lf 105015240155303)) (node (lf 12322920480632667160590) (lf 7010456379322219577356) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 958547)) (node (node (lf 5972893717) (lf 1008926172224684122) (lf 5972893717) (lf 5972893717)) (node (lf 12819161239) (lf 9298167939321234718810) (lf 12819161239) (lf 12819161239)) (node (lf 9076770979996205891734) (lf 7010501419716539875348) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2072701)) (node (node (lf 12819062927) (lf 1008919572671741980) (lf 12819062927) (lf 12819062927)) (node (lf 138551150198964) (lf 1022418280415428628) (lf 138551150198964) (lf 138551150198964)) (node (lf 1761487) (lf 6494001601647080685604) (lf 1761487) (lf 1761487)) (lf 3522851))) (node (node (node (lf 1646727) (lf 3391851) (lf 1646727) (lf 1646727)) (node (lf 1400875) (lf 9371927869829187059758) (lf 1400875) (lf 1400875)) (node (lf 7047028805) (lf 1044959919931719728) (lf 7047028805) (lf 7047028805)) (lf 1941675)) (node (node (lf 11879456911) (lf 837765197128482862) (lf 11879456911) (lf 11879456911)) (node (lf 11879702701) (lf 8265105227498765598796) (lf 11879702701) (lf 11879702701)) (node (lf 15101190289) (lf 6789194529629104635916) (lf 15101190289) (lf 15101190289)) (lf 1859763)) (node (node (lf 50031738724379) (lf 1144037459715145824) (lf 50031738724379) (lf 50031738724379)) (node (lf 136901614280873) (lf 9298276029010826690656) (lf 136901614280873) (lf 136901614280873)) (node (lf 136904298930329) (lf 6051252716781923729434) (lf 136904298930329) (lf 136904298930329)) (lf 1040505)) (node (node (lf 10625756950164750401552) (lf 1035951066443415580) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 2089151) (lf 1022425977131155478) (lf 2089151) (lf 2089151)) (node (lf 1859683) (lf 8117414170323392626744) (lf 1859683) (lf 1859683)) (lf 3506477)))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 9371783753541599313964) (lf 125905692565667) (lf 125905692565667)) (node (lf 11806195463340117327904) (lf 1130500274231050272) (lf 11806195463340117327904) (lf 11806195463340117327904)) (lf 65427989127207)) (node (node (lf 13624254603) (lf 3359103) (lf 13624254603) (lf 13624254603)) (node (lf 90673421238059478307651620) (lf 9371909858729212428340) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980235) (lf 1044959920871243838) (lf 13758980235) (lf 13758980235)) (lf 16980484325)) (node (node (lf 14161240211) (lf 918836587491065914) (lf 14161240211) (lf 14161240211)) (node (lf 29140480991253) (lf 9371927887421373104206) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564352149) (lf 7969687072256372719630) (lf 14564352149) (lf 14564352149)) (lf 16577781975)) (node (node (lf 51129237069837) (lf 981879282806915100) (lf 51129237069837) (lf 51129237069837)) (node (lf 9224227823600260169882) (lf 1022413881831981068) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605853) (lf 7010501426313609642016) (lf 68725718605853) (lf 68725718605853)) (lf 3195149))) (node (node (node (lf 303109) (lf 3359055) (lf 303109) (lf 303109)) (node (lf 10847144904496058220550) (lf 9298185928430976794668) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 11953940561512599404548) (lf 1022420480512458788) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 57731273498665)) (node (node (lf 95117487743115) (lf 119855827861532) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709974640019669132) (lf 9371864826031473524794) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980237) (lf 6493920523659648335884) (lf 13758980237) (lf 13758980237)) (lf 17114718439)) (node (node (lf 1252047977019793414) (lf 1135019265344110668) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 103915996881045) (lf 9150593984532266614870) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426915254295) (lf 6789095454835348815892) (lf 65426915254295) (lf 65426915254295)) (lf 1121531562716496056)) (node (node (lf 10805797007) (lf 1026922976333217820) (lf 10805797007) (lf 10805797007)) (node (lf 8389107757) (lf 1022418280012775438) (lf 8389107757) (lf 8389107757)) (node (lf 17114603739) (lf 7231970441589584003104) (lf 17114603739) (lf 17114603739)) (lf 3227927))) (node (node (node (lf 598023) (lf 3318163) (lf 598023) (lf 598023)) (node (lf 7046897705) (lf 8043699246124900122670) (lf 7046897705) (lf 7046897705)) (node (lf 113812943986883) (lf 1044959919260631078) (lf 113812943986883) (lf 113812943986883)) (lf 893027)) (node (node (lf 113811198697611) (lf 837764097616855084) (lf 113811198697611) (lf 113811198697611)) (node (lf 7010555477762724118670) (lf 9298167921729048674362) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1695943) (lf 6493974566855176880140) (lf 1695943) (lf 1695943)) (lf 811091)) (node (node (lf 10268893333) (lf 1144034161180262490) (lf 10268893333) (lf 10268893333)) (node (lf 1107989974287270038) (lf 9371972930014716657754) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 66526426882121) (lf 8117414150532183326740) (lf 66526426882121) (lf 66526426882121)) (lf 139105000063196)) (node (node (lf 1237135) (lf 1008923970718318620) (lf 1237135) (lf 1237135)) (node (lf 1564735) (lf 1022425976996937748) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 7010609514903689986084) (lf 1843297) (lf 1843297)) (lf 3260709))) (node (node (node (lf 1646725) (lf 3285391) (lf 1646725) (lf 1646725)) (node (lf 3959808043) (lf 9298167915131978907694) (lf 3959808043) (lf 3959808043)) (node (lf 14564270279) (lf 1022424879901212728) (lf 14564270279) (lf 14564270279)) (lf 1958059)) (node (node (lf 1187981) (lf 1026916381478387758) (lf 1187981) (lf 1187981)) (node (lf 11879686289) (lf 9298140910026889052236) (lf 11879686289) (lf 11879686289)) (node (lf 1679505) (lf 8117360102938608271372) (lf 1679505) (lf 1679505)) (lf 8121131061)) (node (node (lf 12550627475) (lf 1135032459483644004) (lf 12550627475) (lf 12550627475)) (node (lf 34638710399003) (lf 9298194966416557129828) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765696388745191374874) (lf 7010483408616565243930) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 1024097)) (node (node (lf 2617548835) (lf 1117018059967332380) (lf 2617548835) (lf 2617548835)) (node (lf 4228325425) (lf 1022405086678351898) (lf 4228325425) (lf 4228325425)) (node (lf 1892579) (lf 7305766440476973973564) (lf 1892579) (lf 1892579)) (lf 3309873)))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 1335431) (lf 1335431)) (node (lf 125906229469349) (lf 9371873825534146887724) (lf 125906229469349) (lf 125906229469349)) (node (lf 13356277955) (lf 1130506871300915232) (lf 13356277955) (lf 13356277955)) (lf 108203214782563297027211302)) (node (node (lf 11476885643) (lf 3473791) (lf 11476885643) (lf 11476885643)) (node (lf 103915728511147) (lf 8412724202890844700724) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698504331) (lf 1044959921273897028) (lf 14698504331) (lf 14698504331)) (lf 16980484269)) (node (node (lf 29139004497941) (lf 1008908580172857402) (lf 29139004497941) (lf 29139004497941)) (node (lf 33538661720085) (lf 9150611994532729618510) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832836757) (lf 6789122473134578204686) (lf 14832836757) (lf 14832836757)) (lf 8121032793)) (node (node (lf 51129505521685) (lf 1144008871808172060) (lf 51129505521685) (lf 51129505521685)) (node (lf 4094124061) (lf 1022424876948422668) (lf 4094124061) (lf 4094124061)) (node (lf 68725718491165) (lf 7969741125347505913888) (lf 68725718491165) (lf 68725718491165)) (lf 3326221))) (node (node (node (lf 1351813) (lf 3490127) (lf 1351813) (lf 1351813)) (node (lf 15503581351) (lf 9372062976718496792620) (lf 15503581351) (lf 15503581351)) (node (lf 15369543875) (lf 1022425978070679588) (lf 15369543875) (lf 15369543875)) (lf 13282196222757233557544)) (node (node (lf 7527046280383705464964) (lf 125351036682247) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34637904994319) (lf 9371873833230728282170) (lf 34637904994319) (lf 34637904994319)) (node (lf 15906611405) (lf 7969660049559096819724) (lf 15906611405) (lf 15906611405)) (lf 16040714415)) (node (node (lf 1761431) (lf 1135020364855738446) (lf 1761431) (lf 1761431)) (node (lf 846776247694688404) (lf 9298185951520720978006) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 119311441748167) (lf 8117261028144852451348) (lf 119311441748167) (lf 119311441748167)) (lf 1024123)) (node (node (lf 12819112087) (lf 927853678659469340) (lf 12819112087) (lf 12819112087)) (node (lf 68723570810909) (lf 1022438071222370318) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843407) (lf 7231979448788838760480) (lf 1843407) (lf 1843407)) (lf 3195163))) (node (node (node (lf 598033) (lf 3457381) (lf 598033) (lf 598033)) (node (lf 12416524455) (lf 8265069182209072152622) (lf 12416524455) (lf 12416524455)) (node (lf 8486466154191170060422) (lf 1130506872374657072) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 909355)) (node (node (lf 1140973581) (lf 1008900883591462956) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959783715618958) (lf 9298194943326812946490) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 113813078204559) (lf 7305631306099873546252) (lf 113813078204559) (lf 113813078204559)) (lf 2056439)) (node (node (lf 10805780629) (lf 1026943869403299936) (lf 10805780629) (lf 10805780629)) (node (lf 1515577) (lf 9372063002007264231514) (lf 1515577) (lf 1515577)) (node (lf 12691900407449987383320) (lf 6051252714582900473878) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 2089087)) (node (node (lf 1318945) (lf 1135024762163740700) (lf 1318945) (lf 1318945)) (node (lf 69823216705583) (lf 1044959918052671508) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510288929) (lf 7969849215037097885734) (lf 6510288929) (lf 6510288929)) (lf 3227943))) (node (node (node (lf 1384601) (lf 3506547) (lf 1384601) (lf 1384601)) (node (lf 11611234443) (lf 9298194936729743179822) (lf 11611234443) (lf 11611234443)) (node (lf 15638012101) (lf 855787289937690684) (lf 15638012101) (lf 15638012101)) (lf 1663147)) (node (node (lf 1204243) (lf 1135002772669693998) (lf 1204243) (lf 1204243)) (node (lf 3557187619) (lf 9150593979034708475980) (lf 3557187619) (lf 3557187619)) (node (lf 1728595) (lf 8117396131735627300876) (lf 1728595) (lf 1728595)) (lf 8523817079)) (node (node (lf 14698373275) (lf 1135033558995271782) (lf 14698373275) (lf 14698373275)) (node (lf 94905178115550791936065562) (lf 9298276032309361573990) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14832853203) (lf 7010555466210603302938) (lf 14832853203) (lf 14832853203)) (lf 3326211)) (node (node (lf 12013838499) (lf 1135033558256893980) (lf 12013838499) (lf 12013838499)) (node (lf 516145) (lf 1130507970409906202) (lf 516145) (lf 516145)) (node (lf 59930430971941) (lf 7305793462074738245692) (lf 59930430971941) (lf 59930430971941)) (lf 3178809))))) (node (node (node (node (node (lf 155659) (lf 3391803) (lf 155659) (lf 155659)) (node (lf 55528894308389) (lf 8264925065921484406828) (lf 55528894308389) (lf 55528894308389)) (node (lf 4094042145) (lf 1022438072027676698) (lf 4094042145) (lf 4094042145)) (lf 107598678076771388835266596)) (node (node (lf 1006739467) (lf 3219847) (lf 1006739467) (lf 1006739467)) (node (lf 12550758539) (lf 8264979113515059462196) (lf 12550758539) (lf 12550758539)) (node (lf 5302231115) (lf 1022435875286089788) (lf 5302231115) (lf 5302231115)) (lf 8389501005)) (node (node (lf 10134659219) (lf 981883683739484212) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 9371981929517390020684) (lf 12148170899) (lf 12148170899)) (node (lf 1728659) (lf 7969849200743446724620) (lf 1728659) (lf 1728659)) (lf 17114800375)) (node (node (lf 18143888236557) (lf 1144050653854679160) (lf 18143888236557) (lf 18143888236557)) (node (lf 103916399648923) (lf 1022398488668962828) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224362949183415074970) (lf 8117414153830718210074) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3178761))) (node (node (node (lf 1335443) (lf 3211591) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 8265123224305089069100) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8338874188302428700867) (lf 1022435873407041568) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 131407143297191)) (node (node (lf 42333143965709) (lf 98964972404764) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915728511117) (lf 9371972909123995729972) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132458688525) (lf 1044959922616074328) (lf 51132458688525) (lf 51132458688525)) (lf 8523735119)) (node (node (lf 10182836931263069331460) (lf 1008918475643289676) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 101716973740181) (lf 9372062995410194464846) (lf 101716973740181) (lf 101716973740181)) (node (lf 118761350267028) (lf 8117414147233648443406) (lf 118761350267028) (lf 118761350267028)) (lf 136905775456473)) (node (node (lf 51129237020685) (lf 981883680853491740) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064438813) (lf 1044959917515800588) (lf 33539064438813) (lf 33539064438813)) (node (lf 16980353243) (lf 8117360113933724549152) (lf 16980353243) (lf 16980353243)) (lf 3178773))) (node (node (node (lf 319495) (lf 3359067) (lf 319495) (lf 319495)) (node (lf 3825541159) (lf 7600896323561772761134) (lf 3825541159) (lf 3825541159)) (node (lf 56630151028807) (lf 1022420480646676518) (lf 56630151028807) (lf 56630151028807)) (lf 16712016101)) (node (node (lf 9961448974183116652550) (lf 136347495137287) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 97318524510375) (lf 8265123232001670463546) (lf 97318524510375) (lf 97318524510375)) (node (lf 1695823) (lf 6493947545257412608012) (lf 1695823) (lf 1695823)) (lf 1908913)) (node (node (lf 5972893719) (lf 1135024762902249558) (lf 5972893719) (lf 5972893719)) (node (lf 16577454265) (lf 9372062999808240975958) (lf 16577454265) (lf 16577454265)) (node (lf 119311441649815) (lf 7305631310497920057364) (lf 119311441649815) (lf 119311441649815)) (lf 2089211)) (node (node (lf 10403111055) (lf 1117004865827602460) (lf 10403111055) (lf 10403111055)) (node (lf 139100905971885) (lf 1022407285298987028) (lf 139100905971885) (lf 139100905971885)) (node (lf 1794255) (lf 7305793446681575456800) (lf 1794255) (lf 1794255)) (lf 3211553))) (node (node (node (lf 1187975) (lf 3506535) (lf 1187975) (lf 1187975)) (node (lf 12416589993) (lf 9371909855430677545006) (lf 12416589993) (lf 12416589993)) (node (lf 5973286983) (lf 1022435874480783408) (lf 5973286983) (lf 5973286983)) (lf 1941731)) (node (node (lf 3288604689) (lf 1144008872278605868) (lf 3288604689) (lf 3288604689)) (node (lf 11215841098488869093392) (lf 8043708269816829296716) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15101190345) (lf 6936714439023520940044) (lf 15101190345) (lf 15101190345)) (lf 2056403)) (node (node (lf 14564139161) (lf 1135030260326170720) (lf 14564139161) (lf 14564139161)) (node (lf 16711622837) (lf 9150621011627589025888) (lf 16711622837) (lf 16711622837)) (node (lf 15101272217) (lf 7010609507207108591638) (lf 15101272217) (lf 15101272217)) (lf 8523849825)) (node (node (lf 6509830173) (lf 1135026961187029020) (lf 6509830173) (lf 6509830173)) (node (lf 17114325179) (lf 1022413882503069718) (lf 17114325179) (lf 17114325179)) (node (lf 15101305049) (lf 7305766433879904206896) (lf 15101305049) (lf 15101305049)) (lf 3391789)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 9371756731943835041836) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 466993) (lf 1130493677161185312) (lf 466993) (lf 466993)) (lf 1062977070778040484)) (node (node (lf 9597722763) (lf 3473789) (lf 9597722763) (lf 9597722763)) (node (lf 26941055082509) (lf 8265105214304626065460) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893214411) (lf 1022424880303865918) (lf 13893214411) (lf 13893214411)) (lf 2072813)) (node (node (lf 10403111059) (lf 1135006071204577332) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 9298122896727891165262) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 6789068429939049660430) (lf 14698569875) (lf 14698569875)) (lf 17114783975)) (node (node (lf 33537051025429) (lf 1144052852877934716) (lf 33537051025429) (lf 33537051025429)) (node (lf 9224227824150620029082) (lf 1130491476795719692) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555816989) (lf 6493992592248802672672) (lf 53332555816989) (lf 53332555816989)) (lf 3293449))) (node (node (node (lf 1089541) (lf 3375437) (lf 1089541) (lf 1089541)) (node (lf 56628003266595) (lf 9150593961442522431532) (lf 56628003266595) (lf 56628003266595)) (node (lf 55530505183301) (lf 1044959918857977888) (lf 55530505183301) (lf 55530505183301)) (lf 1908841)) (node (node (lf 81000834017446539126980612) (lf 112159246352412) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486564) (lf 9372080995515052818484) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939107644646129676) (lf 6789041407241773760524) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2089199)) (node (node (lf 1237015) (lf 1035940073541779532) (lf 1237015) (lf 1237015)) (node (lf 103916265447589) (lf 9371927891819419615318) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106587207) (lf 7969669061156398088212) (lf 48934106587207) (lf 48934106587207)) (lf 136905708339416)) (node (node (lf 85837127663781805736280076) (lf 1135006070465789980) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094074909) (lf 1022407284896333838) (lf 4094074909) (lf 4094074909)) (node (lf 16980353229) (lf 7969822190140798730272) (lf 16980353229) (lf 16980353229)) (lf 3293461))) (node (node (node (lf 1368199) (lf 3490139) (lf 1368199) (lf 1368199)) (node (lf 7046766629) (lf 9150422825756193669166) (lf 7046766629) (lf 7046766629)) (node (lf 98531217785703672605851654) (lf 1022425978204897318) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16712016041)) (node (node (lf 9961593105863866925062) (lf 139646903238684) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 97318524477583) (lf 8412724206189379584058) (lf 97318524477583) (lf 97318524477583)) (node (lf 13893198023) (lf 7969687071156861091852) (lf 13893198023) (lf 13893198023)) (lf 958515)) (node (node (lf 3825475609) (lf 1008926172358901850) (lf 3825475609) (lf 3825475609)) (node (lf 16577257623) (lf 9371954915616207143002) (lf 16577257623) (lf 16577257623)) (node (lf 1777753) (lf 7010555462912068419604) (lf 1777753) (lf 1777753)) (lf 8389369917)) (node (node (lf 1269903) (lf 1117005965339246620) (lf 1269903) (lf 1269903)) (node (lf 138551150198956) (lf 1022420479438716948) (lf 138551150198956) (lf 138551150198956)) (node (lf 2089175) (lf 6789194542823244169252) (lf 2089175) (lf 2089175)) (lf 3178789))) (node (node (node (lf 1187973) (lf 3457387) (lf 1187973) (lf 1187973)) (node (lf 3154485291) (lf 8412724199592309817390) (lf 3154485291) (lf 3154485291)) (node (lf 7047159881) (lf 1022420481854636088) (lf 7047159881) (lf 7047159881)) (lf 1958115)) (node (node (lf 1187983) (lf 918829990421299246) (lf 1187983) (lf 1187983)) (node (lf 11879702697) (lf 9298122895628379537484) (lf 11879702697) (lf 11879702697)) (node (lf 1695889) (lf 6936768482219049484300) (lf 1695889) (lf 1695889)) (lf 1728691)) (node (node (lf 50031738707979) (lf 1035953267547095140) (lf 50031738707979) (lf 50031738707979)) (node (lf 136901614280857) (lf 9372063005305799114848) (lf 136901614280857) (lf 136901614280857)) (node (lf 9150593986187843141784) (lf 6493974574551758274586) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 1040481)) (node (node (lf 15100813465) (lf 1117015860944044060) (lf 15100813465) (lf 15100813465)) (node (lf 17114325167) (lf 1022435872735952918) (lf 17114325167) (lf 17114325167)) (node (lf 827491) (lf 8560136028093227171896) (lf 827491) (lf 827491)) (lf 3522861)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 125906229436579) (lf 9298077842039919706156) (lf 125906229436579) (lf 125906229436579)) (node (lf 1597507) (lf 1022418281220735008) (lf 1597507) (lf 1597507)) (lf 57731273252903)) (node (node (lf 10403045515) (lf 3383707) (lf 10403045515) (lf 10403045515)) (node (lf 90673421238059478307651596) (lf 8265123228703135580212) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13893198019) (lf 1022425980218163268) (lf 13893198019) (lf 13893198019)) (lf 15906676941)) (node (node (lf 7748434236364146507923) (lf 1008908577555300357) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538930286629) (lf 9150593980134220103758) (lf 33538930286629) (lf 33538930286629)) (node (lf 14832787605) (lf 6051252710184853962766) (lf 14832787605) (lf 14832787605)) (lf 2023655)) (node (node (lf 51131384569883) (lf 1008900880973791260) (lf 51131384569883) (lf 51131384569883)) (node (lf 1548349) (lf 1022418279878557708) (lf 1548349) (lf 1548349)) (node (lf 68725987057741) (lf 7305649331493499338784) (lf 68725987057741) (lf 68725987057741)) (lf 3244301))) (node (node (node (lf 565253) (lf 3408207) (lf 565253) (lf 565253)) (node (lf 127005338443943) (lf 9371972904725949218860) (lf 127005338443943) (lf 127005338443943)) (node (lf 11953940561512800755716) (lf 1130506871569350692) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 66527500755017)) (node (node (lf 112711552835723) (lf 123154228576284) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709976289488437388) (lf 8265069188806141919290) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14832738501) (lf 6789068428839538032652) (lf 14832738501) (lf 14832738501)) (lf 16040911055)) (node (node (lf 1253527) (lf 1144026464464650316) (lf 1253527) (lf 1253527)) (node (lf 846777897163571364) (lf 9298167937122211463254) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 12618104419557713788998) (lf 6936669407425293664276) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 1121531562716496056)) (node (node (lf 12819112091) (lf 1116994970222805020) (lf 12819112091) (lf 12819112091)) (node (lf 8389107741) (lf 1022424877082640398) (lf 8389107741) (lf 8389107741)) (node (lf 1843419) (lf 7969840204539308245024) (lf 1843419) (lf 1843419)) (lf 3277079))) (node (node (node (lf 598021) (lf 3514795) (lf 598021) (lf 598021)) (node (lf 89464347826477860678582308) (lf 8265060175009817395246) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 127007486173379) (lf 1022418282294476848) (lf 127007486173379) (lf 127007486173379)) (lf 893003)) (node (node (lf 13892968591) (lf 837764097751072812) (lf 13892968591) (lf 13892968591)) (node (lf 8781505959783715651750) (lf 9371954898024021098554) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040714439) (lf 6789122472035066576908) (lf 16040714439) (lf 16040714439)) (lf 811059)) (node (node (lf 10805780631) (lf 1026943867054456837) (lf 10805780631) (lf 10805780631)) (node (lf 1107986675349635222) (lf 9298194960918998990938) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 66526426882073) (lf 8560136008302017871892) (lf 66526426882073) (lf 66526426882073)) (lf 139105000063164)) (node (node (lf 1564823) (lf 1026938369496236060) (lf 1564823) (lf 1564823)) (node (lf 4228341807) (lf 1022435872601735188) (lf 4228341807) (lf 4228341807)) (node (lf 6510321753) (lf 7231970444888118886438) (lf 6510321753) (lf 6510321753)) (lf 3309861))) (node (node (node (lf 1253521) (lf 3482023) (lf 1253521) (lf 1253521)) (node (lf 3154468875) (lf 9371954891426951331886) (lf 3154468875) (lf 3154468875)) (node (lf 15638012103) (lf 1022435875017654328) (lf 15638012103) (lf 15638012103)) (lf 1859787)) (node (node (lf 11879587985) (lf 1135002771930857477) (lf 11879587985) (lf 11879587985)) (node (lf 797232803100295312) (lf 9371927886321861476428) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1843401) (lf 8560081960708442816524) (lf 1843401) (lf 1843401)) (lf 8389566565)) (node (node (lf 14698111123) (lf 1144039658604183652) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550665770) (lf 9371981942711529554020) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696388745191309338) (lf 7969714100451206758426) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 991329)) (node (node (lf 87650737709102135901454371) (lf 1135032458745249820) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4228325409) (lf 1130491477735243802) (lf 4228325409) (lf 4228325409)) (node (lf 1859779) (lf 7969849227131725791292) (lf 1859779) (lf 1859779)) (lf 3375413)))) (node (node (node (node (lf 1597575) (lf 3260741) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 8265105209906579554348) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624713411) (lf 1022421579755667488) (lf 13624713411) (lf 13624713411)) (lf 131407277777095)) (node (node (lf 13624369291) (lf 3506559) (lf 13624369291) (lf 13624369291)) (node (lf 95119232770189) (lf 8486511179185817124916) (lf 95119232770189) (lf 95119232770189)) (node (lf 8043708269824413548682) (lf 1022435875957178438) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 15906480301)) (node (node (lf 83417800140907063963435012) (lf 1135009369605242938) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93091568025198314593337380) (lf 9371972923417646891086) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564237461) (lf 7010483402019495477262) (lf 14564237461) (lf 14564237461)) (lf 8121032761)) (node (node (lf 33537319477261) (lf 963865983540641820) (lf 33537319477261) (lf 33537319477261)) (node (lf 8389107771) (lf 1022425976460066828) (lf 8389107771) (lf 8389107771)) (node (lf 12839492374438441746460) (lf 6789194540624220913696) (lf 12839492374438441746460) (lf 12839492374438441746460)) (lf 3162383))) (node (node (node (lf 1613957) (lf 3424599) (lf 1613957) (lf 1613957)) (node (lf 8486285992611741450374) (lf 9372080991117006307372) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758963909) (lf 1022435873675477028) (lf 13758963909) (lf 13758963909)) (lf 15638257893)) (node (node (lf 918828891447050372) (lf 125353386082332) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34637770743823) (lf 8265105217603160948794) (lf 34637770743823) (lf 34637770743823)) (node (lf 14832738445) (lf 8117234002149041668108) (lf 14832738445) (lf 14832738445)) (lf 1958121)) (node (node (lf 1253401) (lf 1144027563976278094) (lf 1253401) (lf 1253401)) (node (lf 12819308723) (lf 9371972927815693402198) (lf 12819308723) (lf 12819308723)) (node (lf 14564384967) (lf 6493974571253223391252) (lf 14564384967) (lf 14564384967)) (lf 1040507)) (node (node (lf 1319063) (lf 981896874993221660) (lf 1319063) (lf 1319063)) (node (lf 68723570745373) (lf 1044959917650018318) (lf 68723570745373) (lf 68723570745373)) (node (lf 2089185) (lf 7305766425083811184672) (lf 2089185) (lf 2089185)) (lf 3244315))) (node (node (node (lf 598041) (lf 3539301) (lf 598041) (lf 598041)) (node (lf 15637749927) (lf 9298086850338686091310) (lf 15637749927) (lf 15637749927)) (node (lf 8486466157489772093574) (lf 1022421580829409328) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 811083)) (node (node (lf 2214731791) (lf 1026915281966759980) (lf 2214731791) (lf 2214731791)) (node (lf 8781505959233624260750) (lf 9371981919621785370682) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13893165199) (lf 7969714092754625363980) (lf 13893165199) (lf 13893165199)) (lf 2023651)) (node (node (lf 12416393365) (lf 1035951068523839584) (lf 12416393365) (lf 12416393365)) (node (lf 8120639541) (lf 9372081016405773746266) (lf 8120639541) (lf 8120639541)) (node (lf 15101272279) (lf 6789122477532624715798) (lf 15101272279) (lf 15101272279)) (lf 14093884496544902529086)) (node (node (lf 2214830105) (lf 1144031961552699420) (lf 2214830105) (lf 2214830105)) (node (lf 12819325103) (lf 1022401787874983958) (lf 12819325103) (lf 12819325103)) (node (lf 1843421) (lf 6936804530807277813808) (lf 1843421) (lf 1843421)) (lf 3260711))) (node (node (node (lf 1646745) (lf 3252619) (lf 1646745) (lf 1646745)) (node (lf 11745452195) (lf 9371981913024715604014) (lf 11745452195) (lf 11745452195)) (node (lf 1777865) (lf 1022421581634715708) (lf 1777865) (lf 1777865)) (lf 9224444023323630321834)) (node (node (lf 1543675923) (lf 1144009971790233646) (lf 1543675923) (lf 1543675923)) (node (lf 3557187603) (lf 9298167931624653324364) (lf 3557187603) (lf 3557187603)) (node (lf 6107619411) (lf 7010609501709550452748) (lf 6107619411) (lf 6107619411)) (lf 8121147479)) (node (node (lf 120409073868947) (lf 1144040758115811430) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124557991190806554) (lf 9372063008604333998182) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14832853195) (lf 7010591495007622332442) (lf 14832853195) (lf 14832853195)) (lf 3416479)) (node (node (lf 11476983971) (lf 1144040757645852700) (lf 11476983971) (lf 11476983971)) (node (lf 516129) (lf 1022424877887946778) (lf 516129) (lf 516129)) (node (lf 57731139018789) (lf 8560172059089269456956) (lf 57731139018789) (lf 57731139018789)) (lf 3211577))))) (node (node (node (node (node (lf 286731) (lf 3440955) (lf 286731) (lf 286731)) (node (lf 55528894341157) (lf 9371729710346070769708) (lf 55528894341157) (lf 55528894341157)) (node (lf 499761) (lf 1130524463084568602) (lf 499761) (lf 499761)) (lf 128108474179749)) (node (node (lf 1812045835) (lf 3375485) (lf 1812045835) (lf 1812045835)) (node (lf 6862972516324592599178) (lf 9371783757939645825076) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5167996995) (lf 1022438074309378108) (lf 5167996995) (lf 5167996995)) (lf 8389500973)) (node (node (lf 10403094675) (lf 1008905281503756340) (lf 10403094675) (lf 10403094675)) (node (lf 1532083) (lf 9298276018015710412876) (lf 1532083) (lf 1532083)) (node (lf 14430134467) (lf 8117423153333391573004) (lf 14430134467) (lf 14430134467)) (lf 16712130791)) (node (node (lf 33537319477275) (lf 1144052852273938437) (lf 33537319477275) (lf 33537319477275)) (node (lf 103916399583387) (lf 1022399588180606988) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810525) (lf 7969849208440028119066) (lf 1810525) (lf 1810525)) (lf 3211529))) (node (node (node (lf 1597587) (lf 3260743) (lf 1597587) (lf 1597587)) (node (lf 8412526040113757855876) (lf 9298140892434703007788) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1613893) (lf 1130522264463933472) (lf 1613893) (lf 1613893)) (lf 9076870068535266394310)) (node (node (lf 42334217805837) (lf 98965106622492) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304812916909) (lf 9298194940028278063156) (lf 130304812916909) (lf 130304812916909)) (node (lf 51132458639373) (lf 1044959922884509788) (lf 51132458639373) (lf 51132458639373)) (lf 8523735087)) (node (node (lf 12147925139) (lf 1008918475777507404) (lf 12147925139) (lf 12147925139)) (node (lf 103915996995749) (lf 9372081009808703979598) (lf 103915996995749) (lf 103915996995749)) (node (lf 120960373522580) (lf 7305766415188206534670) (lf 120960373522580) (lf 120960373522580)) (lf 136905775456441)) (node (node (lf 51131384569877) (lf 1008905279020367900) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860077) (lf 1022398488803180558) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103053766861) (lf 6936804522011184791584) (lf 139103053766861) (lf 139103053766861)) (lf 3195157))) (node (node (node (lf 581639) (lf 3391835) (lf 581639) (lf 581639)) (node (lf 7046766631) (lf 7896044228741662457902) (lf 7046766631) (lf 7046766631)) (node (lf 56630687899719) (lf 1130506871703568422) (lf 56630687899719) (lf 56630687899719)) (lf 136904835899593)) (node (node (lf 9961593089371192508422) (lf 136348502523932) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 105015240155307) (lf 9150566947541339553850) (lf 105015240155307) (lf 105015240155307)) (node (lf 1504262753983479878) (lf 6789095450437302304780) (lf 1504262753983479878) (lf 1504262753983479878)) (lf 130857723297968)) (node (node (lf 2214797333) (lf 1144031962022789206) (lf 2214797333) (lf 2214797333)) (node (lf 12416508055) (lf 9372081014206750490710) (lf 12416508055) (lf 12416508055)) (node (lf 118211661586583) (lf 7969714097152671875092) (lf 118211661586583) (lf 118211661586583)) (lf 2056411)) (node (node (lf 12819062935) (lf 1135019264605519900) (lf 12819062935) (lf 12819062935)) (node (lf 103916332548268) (lf 1022408384810631188) (lf 103916332548268) (lf 103916332548268)) (node (lf 2089179) (lf 8560181050895361425440) (lf 2089179) (lf 2089179)) (lf 3244321))) (node (node (node (lf 1253511) (lf 3309929) (lf 1253511) (lf 1253511)) (node (lf 15637815465) (lf 8265123225404600696878) (lf 15637815465) (lf 15637815465)) (node (lf 7047028807) (lf 1022438073504071728) (lf 7047028807) (lf 7047028807)) (lf 2056429)) (node (node (lf 9731956877) (lf 1144008872412823596) (lf 9731956877) (lf 9731956877)) (node (lf 97318524526761) (lf 9298086866831360507980) (lf 97318524526761) (lf 97318524526761)) (node (lf 1695945) (lf 7010501415318493364236) (lf 1695945) (lf 1695945)) (lf 2056371)) (node (node (lf 7969822190145161576596) (lf 1135030260460388448) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16711622825) (lf 9298194964217533874272) (lf 16711622825) (lf 16711622825)) (node (lf 16711885001) (lf 8117414151631694954518) (lf 16711885001) (lf 16711885001)) (lf 1040509)) (node (node (lf 6509830169) (lf 1144034160575987740) (lf 6509830169) (lf 6509830169)) (node (lf 1564847) (lf 1022418280549646358) (lf 1564847) (lf 1564847)) (node (lf 15101304993) (lf 8117423173124600873008) (lf 15101304993) (lf 15101304993)) (lf 3440941)))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 1138821) (lf 1138821)) (node (lf 88255274414894044227608580) (lf 8264979109117012951084) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 466977) (lf 1022408385615937568) (lf 466977) (lf 466977)) (lf 1062975421309026468)) (node (node (lf 10403029131) (lf 3506557) (lf 10403029131) (lf 10403029131)) (node (lf 33538124849165) (lf 9150548929844295155764) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758980291) (lf 1130522266477199422) (lf 13758980291) (lf 13758980291)) (lf 1941709)) (node (node (lf 14161207443) (lf 1144013270325116980) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 9371909873022863589454) (lf 12550824083) (lf 12550824083)) (node (lf 14832836819) (lf 7305586271203111387150) (lf 14832836819) (lf 14832836819)) (lf 17114783959)) (node (node (lf 51129237069845) (lf 837764092583575580) (lf 51129237069845) (lf 51129237069845)) (node (lf 9224227824150619963546) (lf 1022407284762116108) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718605901) (lf 6789140497428692369440) (lf 68725718605901) (lf 68725718605901)) (lf 3326217))) (node (node (node (lf 106501) (lf 3457357) (lf 106501) (lf 106501)) (node (lf 10846892702916925472774) (lf 9298167914032467279916) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 11953832472922519257092) (lf 1022408385884373028) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 66527500755045)) (node (node (lf 81000834017453136196747268) (lf 113258757996572) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8707655931444491223180) (lf 8265060181606887161914) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980293) (lf 5682263784414951669772) (lf 13758980293) (lf 13758980293)) (lf 1958095)) (node (node (lf 1252013892092182534) (lf 1117004866834595916) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 103916265447573) (lf 8412724221582542372950) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106587159) (lf 5903651739295679725588) (lf 48934106587159) (lf 48934106587159)) (lf 136905708339384)) (node (node (lf 85837127663780156267462668) (lf 1144013269854748700) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389107765) (lf 1022408384407977998) (lf 8389107765) (lf 8389107765)) (node (lf 1135030266232520908) (lf 8117396142730743578656) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3162391))) (node (node (node (lf 1630343) (lf 3539291) (lf 1630343) (lf 1630343)) (node (lf 3825606697) (lf 9297996778346138517550) (lf 3825606697) (lf 3825606697)) (node (lf 98531217821732469624815622) (lf 1022435873809694758) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 9150634525732254580904)) (node (node (lf 11745239183) (lf 139647037456412) (lf 11745239183) (lf 11745239183)) (node (lf 105015240155279) (lf 8486511182484352008250) (lf 105015240155279) (lf 105015240155279)) (node (lf 1695947) (lf 8117261023746805940236) (lf 1695947) (lf 1695947)) (lf 974947)) (node (node (lf 5972959257) (lf 1135026961925505114) (lf 5972959257) (lf 5972959257)) (node (lf 855785096216887446) (lf 8486529214475047567450) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 53332287348809) (lf 7010609506107596963860) (lf 53332287348809) (lf 53332287348809)) (lf 114852565098911132447113276)) (node (node (lf 1564827) (lf 1135020364117164060) (lf 1564827) (lf 1564827)) (node (lf 1135011022429913260) (lf 1022421578950361108) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 2089167) (lf 6936768495413189017636) (lf 2089167) (lf 2089167)) (lf 3195173))) (node (node (node (lf 1253509) (lf 3506539) (lf 1253509) (lf 1253509)) (node (lf 3959791659) (lf 8486511175887282241582) (lf 3959791659) (lf 3959791659)) (node (lf 13490512069) (lf 1130506872911527992) (lf 13490512069) (lf 13490512069)) (lf 2056431)) (node (node (lf 10805715085) (lf 1008901982968873006) (lf 10805715085) (lf 10805715085)) (node (lf 11879702673) (lf 9371909871923351961676) (lf 11879702673) (lf 11879702673)) (node (lf 1679561) (lf 7010555458514021908492) (lf 1679561) (lf 1679561)) (lf 1126035161941164210)) (node (node (lf 10404224881745549475850) (lf 1035953267681312868) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1116994424494424216) (lf 9372081019704308629600) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1794139) (lf 6789122479731647971354) (lf 1794139) (lf 1794139)) (lf 8389599329)) (node (node (lf 123156108083344) (lf 1135030259721961500) (lf 123156108083344) (lf 123156108083344)) (node (lf 4228358177) (lf 1022438071759241238) (lf 4228358177) (lf 4228358177)) (node (lf 843875) (lf 8117423177522647384120) (lf 843875) (lf 843875)) (lf 3359023)))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 1138823) (lf 1138823)) (node (lf 99517413531813) (lf 9371864818334892130348) (lf 99517413531813) (lf 99517413531813)) (node (lf 4765294659) (lf 1130504672277626912) (lf 4765294659) (lf 4765294659)) (lf 108203214782563847118798918)) (node (node (lf 11476787339) (lf 3408255) (lf 11476787339) (lf 11476787339)) (node (lf 90673421238057828838834188) (lf 9298140896832749518900) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893197963) (lf 1022435875822960708) (lf 13893197963) (lf 13893197963)) (lf 15906676909)) (node (node (lf 1220629) (lf 1008908580038639674) (lf 1220629) (lf 1220629)) (node (lf 33538930286613) (lf 9298167932724164952142) (lf 33538930286613) (lf 33538930286613)) (node (lf 14161584277) (lf 6125039686479826386958) (lf 14161584277) (lf 14161584277)) (lf 2023639)) (node (node (lf 18143888187405) (lf 1035922479140667420) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094124085) (lf 1022420478901846028) (lf 4094124085) (lf 4094124085)) (node (lf 53332555702301) (lf 6789149504627947126816) (lf 53332555702301) (lf 53332555702301)) (lf 3260685))) (node (node (node (lf 1155205) (lf 3440975) (lf 1155205) (lf 1155205)) (node (lf 15503532199) (lf 9298194935630231552044) (lf 15503532199) (lf 15503532199)) (node (lf 13758931139) (lf 1022421580024102948) (lf 13758931139) (lf 13758931139)) (lf 66527500754985)) (node (node (lf 774698310208405636) (lf 123154362794012) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1433647) (lf 9150512904345811009594) (lf 1433647) (lf 1433647)) (node (lf 15906480325) (lf 6936642381429482881036) (lf 15906480325) (lf 15906480325)) (lf 16040911023)) (node (node (lf 1237139) (lf 1144026464598868044) (lf 1237139) (lf 1237139)) (node (lf 846777897163571348) (lf 9371954913417183887446) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 12618104419557713788950) (lf 7010456383720266088468) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 136904768684216)) (node (node (lf 1319067) (lf 1135009369000722460) (lf 1319067) (lf 1319067)) (node (lf 33538661785629) (lf 1022425976594284558) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101255887) (lf 8117414157129253093408) (lf 15101255887) (lf 15101255887)) (lf 3293463))) (node (node (node (lf 204817) (lf 3375461) (lf 204817) (lf 204817)) (node (lf 11342766245) (lf 9298077843139431333934) (lf 11342766245) (lf 11342766245)) (node (lf 7896134315035445444742) (lf 1130504673351368752) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 892971)) (node (node (lf 7600842263877932630150) (lf 918828890909671468) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781442908838841073806) (lf 9298185936127558189114) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13893165199) (lf 6936696424625011425292) (lf 13893165199) (lf 13893165199)) (lf 679987)) (node (node (lf 12416393367) (lf 1026943869269082208) (lf 12416393367) (lf 12416393367)) (node (lf 1107989974287171734) (lf 9371981937213971415130) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 12691792317210438467608) (lf 5903651740395191353366) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 139104999932092)) (node (node (lf 1564815) (lf 1035945568885194780) (lf 1564815) (lf 1564815)) (node (lf 8523341883) (lf 1022438071625023508) (lf 8523341883) (lf 8523341883)) (node (lf 53332555800609) (lf 8117414160427787976742) (lf 53332555800609) (lf 53332555800609)) (lf 3162407))) (node (node (node (lf 1384593) (lf 3359091) (lf 1384593) (lf 1384593)) (node (lf 11745468587) (lf 9298185929530488422446) (lf 11745468587) (lf 11745468587)) (node (lf 1646789) (lf 1022438074040942648) (lf 1646789) (lf 1646789)) (lf 1859755)) (node (node (lf 1319057) (lf 1135002772535476270) (lf 1319057) (lf 1319057)) (node (lf 1466419) (lf 8412724216084984234060) (lf 1466419) (lf 1466419)) (node (lf 1843345) (lf 7010591487311040937996) (lf 1843345) (lf 1843345)) (lf 8389566517)) (node (node (lf 12550627467) (lf 1144039658738401380) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 9372063007504822370404) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584816600607743361050) (lf 8117288053041151606810) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3162371)) (node (node (lf 11208532131) (lf 1144039658134208540) (lf 11208532131) (lf 11208532131)) (node (lf 516153) (lf 1022407285701640218) (lf 516153) (lf 516153)) (node (lf 1859747) (lf 8117423179721670639676) (lf 1859747) (lf 1859747)) (lf 3424565)))) (node (node (node (node (lf 1204363) (lf 3293509) (lf 1204363) (lf 1204363)) (node (lf 6641602578041397330052) (lf 8412679162496524402732) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13624729795) (lf 1130507970812559392) (lf 13624729795) (lf 13624729795)) (lf 135805324288199)) (node (node (lf 7453250302387237781643) (lf 3539327) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915460059277) (lf 9150593965840568942644) (lf 103915460059277) (lf 103915460059277)) (node (lf 1679437) (lf 1022438074980466758) (lf 1679437) (lf 1679437)) (lf 8523735143)) (node (node (lf 10182728842672787832836) (lf 1135009369739460666) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 93091568025198314593337364) (lf 9298194954321929224270) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832672917) (lf 7969714093854136991758) (lf 14832672917) (lf 14832672917)) (lf 8120901689)) (node (node (lf 51129505521677) (lf 1008901980485435420) (lf 51129505521677) (lf 51129505521677)) (node (lf 33539064504365) (lf 1022435872064864268) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101305051) (lf 6936768493214165762080) (lf 15101305051) (lf 15101305051)) (lf 3211535))) (node (node (node (lf 1105927) (lf 3211609) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 9297969756748374245422) (lf 1384489) (lf 1384489)) (node (lf 15369609413) (lf 1044959919126413348) (lf 15369609413) (lf 15369609413)) (lf 136904835916005)) (node (node (lf 918828891648401540) (lf 126452763508764) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34637770711055) (lf 9150548933142830039098) (lf 34637770711055) (lf 34637770711055)) (node (lf 15906480269) (lf 5903633720499123699724) (lf 15906480269) (lf 15906480269)) (lf 1958065)) (node (node (lf 1677910037) (lf 1144027564110495822) (lf 1677910037) (lf 1677910037)) (node (lf 12416606359) (lf 9298194958719975735382) (lf 12416606359) (lf 12416606359)) (node (lf 16577667287) (lf 6789122476433113088020) (lf 16577667287) (lf 16577667287)) (lf 1007707)) (node (node (lf 12819112079) (lf 1008918473160097820) (lf 12819112079) (lf 12819112079)) (node (lf 103916399665325) (lf 1022399588717477908) (lf 103916399665325) (lf 103916399665325)) (node (lf 14698602703) (lf 7969849211738563002400) (lf 14698602703) (lf 14698602703)) (lf 3375389))) (node (node (node (lf 598057) (lf 3359079) (lf 598057) (lf 598057)) (node (lf 11879653541) (lf 9371873826633658515502) (lf 11879653541) (lf 11879653541)) (node (lf 8486466157489704943750) (lf 1130507971886301232) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 811051)) (node (node (lf 3288473615) (lf 1035922481221517356) (lf 3288473615) (lf 3288473615)) (node (lf 1450033) (lf 9298276008120105762874) (lf 1450033) (lf 1450033)) (node (lf 131405532684431) (lf 8117288045344570212364) (lf 131405532684431) (lf 131405532684431)) (lf 2023635)) (node (node (lf 14563877013) (lf 1035951068658057312) (lf 14563877013) (lf 14563877013)) (node (lf 11511308765289616048152) (lf 9150612004428334268512) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16711885015) (lf 6936696430122569564182) (lf 16711885015) (lf 16711885015)) (lf 17114783983)) (node (node (lf 53328528777241) (lf 1008926169741606940) (lf 53328528777241) (lf 53328528777241)) (node (lf 1564859) (lf 1022405086409916438) (lf 1564859) (lf 1564859)) (node (lf 15101304993) (lf 8117396151526836600880) (lf 15101304993) (lf 15101304993)) (lf 3309863))) (node (node (node (lf 1646761) (lf 3424633) (lf 1646761) (lf 1646761)) (node (lf 12550791339) (lf 9298276001523035996206) (lf 12550791339) (lf 12550791339)) (node (lf 1908937) (lf 1022424880169648188) (lf 1908937) (lf 1908937)) (lf 8389501029)) (node (node (lf 1812111379) (lf 1144009971924451374) (lf 1812111379) (lf 1812111379)) (node (lf 1482931) (lf 9371954907919625748556) (lf 1482931) (lf 1482931)) (node (lf 1761491) (lf 7231970430594467725324) (lf 1761491) (lf 1761491)) (lf 8523800679)) (node (node (lf 120409073868939) (lf 1144040758250029158) (lf 120409073868939) (lf 120409073868939)) (node (lf 105016045559979) (lf 9372081023002843512934) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832853147) (lf 7969822186842263846938) (lf 14832853147) (lf 14832853147)) (lf 3514795)) (node (node (lf 8338730055520019054755) (lf 1135043453861691420) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4094107697) (lf 1022425977399590938) (lf 4094107697) (lf 4094107697)) (node (lf 64328208785445) (lf 8117459208518689669180) (lf 64328208785445) (lf 64328208785445)) (lf 3277113))))))
set_option maxRecDepth 524288 in
private def p27671 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dcc2f0896891c703e436d872f04ca2f6404086db0e5a1d143b387730bc225aa46aced30dc61b6c3378a77174625cc32286c70c161cbc306826501f200f40408e4511c619bc37186db0c52013c3a2874911aa305c481c76712fd23561d983af073a235410e890291c719bc37186db0c52013c3a4897b123e305c1cc839711c608744864c179916311c30a8c8292e73b4c3378c1712e6099432686c69da71b6c768c64b17eb11f4396497397461d147688b7912e225cc5fa4c6f81ee020260bcba314ee1d1436d872f0c9a192c60b8c6f081a103c62d8ed31835305e5d186db0e5e19343258c1698af0e8c4fa4c178e8a101c204840318ae305c769c0f518061d9c4b8897301012fee45e808097472f643228ba297b31b6c39681650e5d2e8e53b807b00fa2fec5ec816517452f663a28bfb16f21b6c398856b17b12fee3a287671da615ac5fd4ed38e921d143b38ad90db61cb439886c506da058455283a318b6104460d4c8f8ece2fee3b98b6294ef1b6c647873117f629dc3b387450ee6158c5b14c8f9da6323c325826917f629dc768c7451da13b4e3a4836d07953b463b38c030ee613dc5b14e738ab61e2e030878b1085383619783ca991f2fec53b87450db619bc363872d04ca03e423e81650ece300a603c04905b91f4643e87d0980725d44bb808097f71b8c33787490c8a3b44363860d05420f225fac08109ee2f625d1c9730e8a2de4372876d16c213dc72b85dd0a452d460b2808094ef1d2456b874716a21d145bc83950e7227d40b58ba30b0e29dc59d83d7109929de53b874716a21d2456b89f502d61d145bc8bf507ae2fea5faca770e8e2d443a48ad713ea05ac0e185b917ea2d842ed855f180529de0e78a76909b1c0427e8573109a2154405889d06f2196c3ae4a77980e2e8c4fa874915ae1d1c5a8874516f20e5433c81cd036e307c1e68c8f1d9e16e453b8b3b0d4e1c047394c8f8e8e1d145b085af0bb6323c2af8c9189c21742603c74915ae1d141eb8b7897471d145bc8ba317b31db45b04ba38e8e2d443a48ad713ea05ac4b8874516f219e42788b010b22301c7068ed317462f6404a8ed5039e324276ac3d307b63b3c53b4bd98e8e1d240c0810717b2065c0db8c2a9da7023c27b80b89c1b1d1c5a8874915ae27d40b58b010b22301c4b88a33014e38345d14ed18dc61b6c322872f065a1832767c2eb1d9b1ac416c4ecb86f23b142bc4ec984920822763c42108361482762c80d102a213a761c7450e1a1acc3b04e718e8e39c2737c7431cdd20f6440883c9077215441d4ec182ca099475fc0f9010138c63a0816b0b2238c275ec8151019218e43a88629cef198c73b88089d7738944434eb99d0619f2419c887112a20ca30dc5ef0c353ade33a86e90b093ad622486169d671a343aa4eb18b2e1a240538e229d5f09941b74ead88f60202705c4910a02168c2c244938e92142c1c88e0b061a0c3c2494eab89fa15c2754c78b00c1142e3a4867b05060a14285480190a62002753c4fd0a6d1e0e3c187e29d4b21b43314ea3860e39f2750c27f0cf93a7e247867c9d3b22544224e758e920c1c73a4e9b8e920c1c1ef838c9d33140c282802a9d2f1c5c09d83589d2b1abc33e4495892e125401543e987d21d82749c25d04ae1832748c5f30bee08f2434c78310d2198a747c74f0cc6221c44a88689d1b13c424e4e8b906221543f5477f8efe2132423c889108d124e24d84929d1302740be8493893200aa247c493091e00aa3bec77d108d3a1e04e8423022600aa742ce7b11313a0e2fa85f7005520be43a882e9d031a747234e7f81aa09fc1f182d89cfb1c5c09d83529ccb1cf47324e7b9102218230dc4490c35399613683d905c21d7473282c09cf3198c4258e7790ea21b273ac3df071539ce39f827307b605ac710ce210eb939c62d287529cdf16ac3a94e6d8ae220b62558845112a20b2735c16506dd39a64228895110d399e43a87f09ccb1fc443a889a8f1721cc3c5410f86161bbc08783529cc7106c22c4e618076095c0fb82229cbf03d40f740b7806e0a9405b410b910a1f12084c10b02121bba72ec3010715396e17f83529cb300e417f830b0255382638a8e089caf00e40ae80809cab17cc312867c9ca707dc1104e51809e107c24684569c9f133c2f084f89c9b17c42fa84409c9736f42338dc29c9311c4269845c9c8f1d2413c867c9c8b013412d80809c87041c0954e41820e05740954e3f84ee1a7471ec4910cf938ee0278475010138e60838331025538de71a80b90d3a0ab271ac037016d1f3e44287ce9047220c4114e338e76200c40587830efe221c42685730aea1b2c32a874e9c630dec36b85769c5f1d0c349875490ef11fc04046538ca61d3c4438783100621dc1ba865f0db1194e32986571c5b1b641ba88791102201a715ce130eb938a670886610959389e0ba81790055389644a88028efb1df444b4e23890a12aa708c6891c21388670983788c0b17b437c86830c09387e180833a9c3b17c43054e1b8e2e1bba409c3d71c1d1e063c088129c3311e43964e17843a38562f8843f0c1d384e44b880591122012708c0a7052d383e17c83748c0b081c302486b8cc6225c444886a912722544494e0d811e02f2705c5850dda0e42286c3b1014e06b2285c5850a1614340154e098be61adc11d862a9c0f1214702c449098d) (q (ReplayFast.packedGroup 6 0x24e448586551dce23843858c351dde24741cb83cb1ba530d601e86e512e2259431688f71272242c7738ce68cab00f4372897112ca19044bc801b11ee24e4485820711c2352c351807100c6004c11e84d1006e00ec3858eef123a19541cb82af0ce630d2777c30704f20d640d883929a9700f437289711216081c673c8e1006e00ec1ef865507960ad262dcd4b1b26065c67345ff863a216c43a87f889a33bbc2ff8dd90d62259401e86e512e2003c00a801b0e161f9c16f83e913123bcc183827f07ba0e4c33e82d909a2316c278817b09393bce470803b123a0e6449c83c9082236423f3c8e10d0618b42f6893912161be41d5860310b222043f3829304d609bc48e8ef1860e0f741e8838a9ddf17fc776cdd911c200f43728971040e3732775c73d0d3e1d726ecc03700760bac13b82ae8bff17fc6e6c939121517fe01e86e512e2259431688f70bfe3b9c47086f900363b5c01d86551bb20d6c2068dcc9dcf1be42f6868305c209b41d586030526216444087e69bb300dc01d82af056a3b9c13c83951006247444a82f90fea0c726e6cd8d081e373232ac6c512c917fe01e86e512e219542ff89391216081c6ec88e09dd31bb42924dd99272242c385801b11ee3b5c4b2864112f21a8c01e86e512e217b401b803b0d7a1b1415782b5072a30d46ec88f6986b1d844c486ff1869378e0e483929bb309ac35183eb1bc626243688c348cab376432a4e2d87960aca6f1c3df07d624744c48741072e0be437f8e2c9bb300f437289711272242c37c803d11ee01c403189650c82004c11e801b1dae1b146ec86e512e2081c77488e09bb3378c15c8dd89dd3006c76b89650c5a00f437289710bda00dc01d86c5055e0ad41358279072a24743a082f906ea200c44a88570c021a0449884f118b60fac4c44655807a1b944b8893912161be432a4939807200ec3f7c2ff1271195600d88f71dae259432089790d4618b401e86e512e21b1432a87ee9daf0f6476b870513111fbe2f68ee711c21a0c170826d0c020b0c42b88950fdd3b9e01c803700760abc15a826b04f20e5448e874106ea0bdc17c890b12730d9419c46558bda200c404889510ea215c41c86010caa1a0449884e1099224e2772c5e903dd3b8e1208c528f271e4c0304ee185920b3c1c94edf80c21e4c0584edd8d623b6e13f83dd05b93b66036807105e93b5e1e983d913123b5635687609da700dc01d86c71a4319cc1574d159a2a0ff469047359d8614f41a087349d0b1aac3144965803625944c4870519071ab41f5876098d3158c39649658eda259462fc5630e161cb2372c5f10dc930d639e826b04f224741ed8c3490c32184440883698b71db44b246e58c8a182a00dc01b18b61d144c48039007a1b943b68c1b12c9316e00d8039007a1b9460d8c5a98571d9c6154c5b8ece1d14615c77312d1309e43a885a9837158c2924a0b8d3e185a3c4c87d0f1201824b9c15701010b2e165823c92070da404047af91061eba471c863109523560b089728e73109c292466f8b0e148200dc8d50036238c320864d0c5a17e476986db0d8a19bc3988a0b0e721b9402586db009e152c00e87450e921d9c50789031292248c27884e9073a110449f85250892383464147398db61cc437a867f0bda1ce437280811cae05842928523084e161c30088591102222c3a784070812304a606c1eb18be1eca5c6cc5b023e20fc3d3c8850f4d283e3b3877312d5282e76988d511c6006c33786c50c9a18b407980f709ee13cc36d873106b61bd433f85f90bda1b9433c87491856161c3a685230a42045c21384410c0200a442d88750ff2283c6138c13171a306c2ea832f044630341578a0a941f17643b387470e8a2d342c78afe94170a345058a0f05f20c7a615ce8518d210446154e858e8e16ba62dc4690ab51e4e5ec87868cdf19bc27b87928cdf1cac32686e70db615a43378080988f03f40984aa788922da200dc8e30c9a3b4c37386db00361cc4337856b154e15a40404aa78db61cc43c9c7470e8a13b42af85d08217042c3c9456b8ad628de27b80808cdf012c0268354803719bc55388e30c9a3b4c33c801b07a628dc1b4808101da0b643a28749182e2b8c1ec8a4e982f0f5c1ea8a82946f0f4c37386db121b012c02683588037238c320864d11aa3b4c00d83691219006e3378aa709da03b427b80f70036238c39586410c9a18b446a85f90bda1d1c3a287390dca1b6c33c8749182e3a141b283410686089c16b8a370ba2311c5718aad150628f41cb82e118b53a1600d8e2b8e920f3200dc8e30e562a9c320864d11aa17e4769867906d2243407982b100360aba486c72b0bda1d1c3a287390dca1b6c3a480811c76012c4a7898d123e25ec2a5869f0dfe251427e83650eba243444c82f919171be443cc88110f21b6200dc7470e8a1b9436d832d044600a400d808101ee13dc2768c1708b20d0c2a585d0908321f4420479d91061e7262fc87d0f8d305e62f8411183d2a9e36288e2946f1d241e48a3715b6305c5534c478dfe1a7c2a584430eba3a1430b4c17872e305a61ac2f91c560dd260bc20718692f66442879297470d540ea835094ef058c4b9c0f50101238e76987450db619bc363872d0e5e2f6413280f911c625cc040898d0bc21db44b349738db61cb43a289890eda17844b248e38db61cb43a288e30ece) (ReplayFast.packedGroup 6 0x36e6322872c9b671a0c10382929b230c1c1ef8e969b171cfc39e8b5c9af317dc33b8223055d35b62b487309ad31bfc3808b3e9a230da4688460b9c32182a675c40f082233ac0c28d789aab1c242af87309aa3058c0f74d3d8306065c6674d158a021bba688c3670101342e385864d06ce1cba681ccd91a8606946e04cff9a2232a40c58d0a98b71c2c1b4813506a5216e68c840d1a35200e01c803d10b51e0e3c18802906717b441948958be61cd2268c7051da900b62688767005a225400d8939121e1c1467f48d3814e337a44ac4d1075e1bdc0168dd90e7600f4372801b11a61d9c62d870512ea19fc44a4c5b8ece316c67fc3ed1da9316e6ec803d0dca25d41d786f70e7619fc3b388959242239444a82f9040e09bc1fb83fb063a0a4c3fcc7f90fd321d43f448959242239417c820704de0dd440188950fc61fd4149840d0639234e016827f0622376400d8ef090b7158c294402d89a2006c01688d30dba24e43b3885a91a700b4469831109a20ebc1e5866d0dd219dc0368039006e00ec01e80710566316c17a89790d8d320e0c58bf298b700e401d8bcd18660c6463648d3805a006c03180711d221b7433b86eb07be378c1ac402d89a2006c01688d2986b1abc3634b8d807200ec70f48d38ece234a46fcd6d1a7a062c66948d38e1624e442dcc83121d20e61398e0e8e6b19043838e84805b00b43b384d0805b006c385802d11a600f43728975005a0c44268806d007601c400d85ed0cfe20e439a82f50792211442d83b9040e373c3b982e10bc623ba39ac01b005a1c2c39a88d383863b52436c29b0cf91cd626883af003600b441c867f0dee0c4439d88fd124209cc17c83d506ea200c44a88870e9e161c01b803b007a0f2c46682b30b3619ec39a48398e1601b40318013002a00ec0388073057a23f441c82f511ca211410382e11dce08f44be8dcb0ee618544b484e908b2374241cc3070e1601bc036800f00c6004c00a807104f20f7c7778393047a07bc355817b1c8e13c4274849c805b1c2c268803d0dca006c0168c830ece25d2016c70b09a20c440368071003600b417a884510720f243b3806d00e20bd433f85ed0076216c1dc82071b2210446e7485b8026003c143873b11ca234c46888df0d5a0e7413982f907aa1a8c33e8375090639da41cc2bd0ece20e2422c6410d561b1a41cc06d00e20bd4188803b11fa23941d782e1040e0f446e742bd87c23b52016c4d10ece006c268802d057a1c2c4228ed511fa24841d783d5107121161e9801b09a200b415e870b075e0fac41cc67f0bda1bdc39d88fd124209cc17c837510062254419c8570fea180c18e862d06b61cba15ec70b0dee00dc01d827905660e541ef8767060e0e4c76a867f0bda1cec036800f00c6004c01d807111fa2334300817b12a2164c3a7888d10ea216c43686030c5a20cc11e86ab0c4e3954266848301ae24f468a86a9057a198a419c359038a345415f83fd1b15180601c80370076316a016c4d1003600b430047f189fa15ca300c70b1daa1bdc1d78601106620e41d7873b0ece3b4c16f8ed5007a23f449083d50fe20a6c61a8df890671c2c76a8833107319043b3897c90671d9c13c830707263b5433f873b12fa23f442288cd0d56189c72a8443099a120c49e86a902f625442c9874f1066131a35fc875107118061d7870b1daa1bdc5c6876711fa248435f83d51da618b43004ce787b20f5c47546bf875e19fc2f6873b007a23f449083d50d7e180414d8c358bfa37c25c6c07100c6004c308823d060e09e41c98767108b05a4183867f0e76233474b817b128e254427e85930e9e221c44a88450ae500b6268802d0c822e343b383eb12f92e36016862d07a613441d7876707be0fac30049659026335c0c58d709027060c0cb8cc88c0319fc2f686f70e7600dc01e892112ca23f413982f906ea120c401889510ae221c300874f0b0e128439ac4c3126900b6268801b10262e342fe8ed305be0f4c385873b00da01cc1d783df0e6a00b25c6ced305be0f4c385873b00da01cc1d783df171a1cd614d87670ee61fc4356867d099e30d44ae84f90c4e3a1439a8e508fe324844be88fd04e60be41ba86ab0c4e3a1472a8809099a08a443a893d0fe21aa41604b8d807200dc01e8db319fe354420781971bd20d0474288be9027204c1ef84d106220ebc1e5802c8d7f259424186bf0cf900b601c8037005a00f438c8db91bfa3554681840f028e065c3b98ded068635a407e8b8d1c06178445a48138bfa0f7c03880630026184411e84d1075e339c4094d4b8a761bba673c311079530d6267800f002a16cc7464965924223f413982f906ea1a8c73b48138c22018c00a803d00e6375430a8dfb09a61162268c4d1007a1b944b888131bb225924bcc72b0a492596470803b1272242c10383ab07a230ca409c4d112ca18b401e86e512e223dc49c890b1026238442fc2071dcd204e33b803700761b1415747e7807200dc5e78b99032e3072268c03d0dca25c42688dd90d6225943208979003630d46e688e10d0618b42f686f90756180c42b885b0e160fa43f3889510ea262416f880310be1fe439e86ff0d3e18641148ce705aa09ac13f88131239339e1ee891d081a0be418e4c359dda134232ac5e703dd1346038806312ca1904009823d11ee1344316803d0dca25c401d801b1dae))) (q (q (ReplayFast.packedGroup 6 0x3d5e6d48f55881a36827a9c10302e204c43d987bc9ea31bac36e83549e9f097c1114f4d84c208827a5c70b06a13d262c78593137d3d1e3d981309d5b00f47564f459d5201843da87f30262002c2254f438dfa154429a4f4182ba0cbc1b74f3f8112031a79ecc9d189e1854652463b8f0e1f8431d4f3b96da18bc5b142c384e60b0a6e8c46f1ba13ce60f982089e6f0a8c1104f3597b60c6c61f4f33859e03ac17a4a1f8cfe1a1c50f4a0987660e741d78a089e63110c29c4f2f8e920c1c70d4f2d860e3c7a795c0ef017d3ca608e87a70f613c9e353875c9e4b0f0418087550cd60e42789c6a50e021d72788c30707c23c447894f238f2e1eaa790c2f9072e0dda78fc3dd04fe0e4a78ec48909593c6e7548f1a8f7f3a743df4f1b9086156278cc50707153c5e34d83c30ea93c0e3858f029e2b08ec1ac4f0786ca3c1a789c71107c21d82788c67307253c3e34d87549e1b0c1c3774f0b840e1be430146618cc20df2784c3a310713c1e17f83368d731c441f4c6b907d13c16184823c9e070d943984f0185fe0d9419a4eff84ee0b6277ec48b0d52132a77dc3850ddd3be63be85749def125433e4ef18dee1a1c7784ef5811a00aa426c16b10993aae37b8eaa9de71a1c1de82929cd31a147344ef187721d3a777c3010719374e3548dd29d730a141c7417f9d8a15d20bec17f02fa0e2475c4eed886e1482773c301066d3b861cc8edf84de0de276bc6bb0cf93b5613c838a9da70c043774ecf84f2382a765c283050a3a62764c0911c693ade28085209d6b03b416c4eb38836115a192c109064a04aa755c3bb0e9d191e217881900c1182e323860a8db31dfc36c4e49890a3922752c535107a2122749c15d02553a4613f838a9d1f04240954e699cd21d3a746c253048a21f2742c5010b4610fc2904d899afe1c746c44e7f8f5e1dea42cc5890912216273bc695087e38722d3c6990b4e1d4a736c6bf1095399634c87549cc71a6472ec5ad0ea5394e27e858f1c9f12242b84e498e7609cc1d48e8e9c73122c2b84e37891215d2718c67f0e9d381e139837c9ba709b44284dd18836116a419c6f9106535e60178ede9a7b1d047654d158e7e39b2329c73b0ca5311e2f88d788ad713d42b54a0b891238c2426c7411099235601b8e368c1717c430548898e063ad2442c6a71cc9220e0278e4891031a84703487f8962374a43ec5ef1ba121ee3a38d14857b1d1415e43e98e8a0fa243ac19b1a7921ce3a48ee09027066440948398e8220e2438c043188d21be2f78a0a85970134165486784ca23523f8c73d0fe1216639f8eaa90ab00cc764485388fa393a413c15d1c710de63a08378823b00c408e46178bde185a105c03304150836019820c841300cc1044433806a10ca217c035085d10c601a8430815b00bc05640af805e02ba054c02f015102ae01780aa816300bc0584131808604c2099c043026504be021812e824300c409040c580820312064c0410191031e02080c6819b010406640cb8082032a118c045046108ce0228232845f011411741258062049221ac0350869083e019820e824700c4091411f8062047a226c0470899113e023844e8897011c2254451808e114230cc5ef0c311f9644487e4903b21cc40e47dd90e61f723e9c8730fa51e5e4398796903721cc413481590fa206a3edc87d0fb51ece43e87b28f5321f43d441f5902a07d23f6c8150fd91f0e40a87c29063215441847c190aa1f02428c8751d49095643a82549057220443f47f791021fda410c88110b1203e40788509033203c41047f3901e20aa3f0c85310cd1f7e42987f28faf214c3ef47d590a61f523bcc8850ef11f2e44288188f7722143dd477791061dda3c7c8830fad1b6643d86d88cc721c4331478d90de198a12ac7e104a907d63e581f480c31e3c03047878f1a01823c2c78700c11dee3c28060801b1dec00647798ef20032710c3db0d4e1cf40b582731c4120364068815113e1d721bac74106e90df63a0837c86ef1d041bb437b8e820dea3a7c73b0e9d1d7639e875c8aeb1cfc2ba45798e7e15e22b8c73f0ae115ce39f85728aef1cfc2bb46038bda180a268c74509a139463a28ed49c9b17cc742401b8e86006a721c2771d9d39063a18eb2816f03c405b4e1f8be23a4a70cc04f1cc5383e35d8e7e9c171d2472e4e0384ae394a6fec0391c8137ee01c8e42847b013411e445b809e116a22fc04f08bd1166027845888af013c22b445d809e11723b0c7450ec1088601d822087271d241c945858e8e16123abc7430ead02f601b80bc817300dc05c41ff8bee07fa212c5f5084904ae01c812a81af012406b462b8be618aa05dc037017502fe01b80be8c1b17c430646298be618a2313c5f30c4d087e01d821e844f00ec11342238076088a112c03b0449110601e844087171d241c5438d8e920e321c7c749071d0e463a483908c1f17c430747598e861d623aac7430ea91d4e3a187529b171cec6c54df98e8e382a372c68b0dc937663488dd89be31d1c75b4ded809a3a426f4c03d1c991dde3bb800c9bc7026433e4ddd88b617d421086ee9aaf32fc694818b1aad142637781151ba9141e33b828505061bbc28385090055375633b8675013e3a0a6d3cdd51b4e10346cf4dd5881e10446ee4dd3899e177427c4dd18d3e18626e7c6dd0e59372e024804d05ad1cd62f9823b0e69) (ReplayFast.packedGroup 6 0x4940fd87ab044200ac3cb8289010602a2005c0151b26098c25b8dbf183a307c0058dbb0a22181c37781f183f6088a005c0151b26098c28b803b1c76014c6a180a101da347402a8223043e0a2417285f9010a12dc6df851700ba016c23080a90f2a1e443d488150f3a047c00580fd0866358425385451b821794063856d098a18fc22e4055810a014c00a8d93014212dc6df805b00be118460e8c1f005207c40fb81fb1b321bbc15c850f0a763704681845b094e184405585610461014e00a8d93007612dc6df851700b6118460e8c1f00a635cc043851d0a36144c6dd8dc108d6118c0c984a71b8636f40558263009e1e54040881500aa187c08486ef041f0cac0954053802a014c6c940558f3217e4219841509da1162029c5170076209c6fd8da906660ffc6d84015896e36fc02d8461183a307c146833f002a350c30e8dbb08c636f402a8053041e146c2898dc1094e06a40568db1010a0ca468e86ef09ae187c2a1845c841f12dc6df85171bf6146c6b981931b81014e30e8dbb067e0a3410780151a86151c12e8d9903e6017c02940558c3a36ec19f828d041e00546a1854704ba36640f984b71b7e016c02f851b1b82129c05880538f2a1e443e8885504160c44214851700aa014c0958dfb01f61ddc0438d728c3b00546a184b70a3a36fa2a3c039096e36fc28b8e3b1b7a118c28e8dba802b028425b8dbf022e005468185470a3236ea2a3c0150142045c1724015867e083c14685170faa10b400a8dbd08c636ec756804b0092358468e80fd010a1872216c05d00b6001c0048546802b083c19f8517009e0a343ea8ead1b7611840408015096e36fc02e805b00be1f7c3d5811f024a001407e80ff063202a46b08d731b521e542a287d108b60d1c10581c50c2236642168f611a391f7e02d805f0f2e1f4c058842d04151f5602e805f04ba09a46cc8da903e60c6409287ad04110cfe107828d014212dc6df805d00b6017c2308dc31c9611ac6dd841b0a3a14646a18d03067e1e5405480b1000a001c24f811f08821eac2fc87d304150cfe05084b71b7e11ac6dd85190a3a340c6a1803d0a2e017402f84610f521f6c08f8125000a002418c87d51b5218c472282331b31083e146820f1b86392c2358dbb01da3474042841b096e36fc230851d0c3a1f546a180fd0bf23584220854509c63aca107c28d067e36ec0768d1d041e3d1c3ef8dbb08c636f410084b71b7e017c230820b03e6366431187990d82183a7a3c33f1b7603b468e84631b7a0a3425b8dbf08c217e421687990c22188c6cc81f31ec11f7e04280a100b61f443ca80a905cb3d64681420f867e36ec0768d1d010a01dc146805b05ca1f443ca820f01510b9603b833f1b7603b468e82e50012118c6de828d096e36fc02f8461041617e421687990c22188c7b08d988f3301dc32784ed0abe1172172c08508c636f4146805b00be3d1c05487950f321e443e887df1eae0b941054f5788c636f402d805500a6017c214877705cb07c40f98d990c4608f415b82e49e8f0214107c4631b7a12dc6df851700b6017c2308c1d183e146c2898dc10352129c0c98db1015a35cc3ca8dfb0fa20c44194820f0dde17e4392861f0c9d0cfe19f8085069303b468e433f851a028425b8dbf00ba016c60e8c1f0a3a144428c861d1a86340c07e80a91ac21e543d48125063236a41a4833f0ddd1f5605084b71b7e016c02f851d0a32187468180090152082c3ea87988c3b028425b8dbf00ba016c28e85191a86340c2a3c0a91e46047a25bc4651b7a12dc2698f64896f3d5c0798cd901da347404280f91b4201dc2a38d6108d236ec2328dbd083611b46e1805d00b6118460e8c1f093e12bc25b84e308ae116429586110c3a188c33e8d991ece3d8405680091e8e1e527b3c289051a364c30381f904413d5e2a38d6108d236ec2328dbd0836013c2368dc30a2e017402f84611d5a097413182671b32364c6d081f31ece127c25c8cd9051a3d5c68e84d708ae1164295861104661f5c3db81329eaf016c02f82b9010a3d5c1174f6788363d9c2204f6588da370c2348dbb08ca36f420d84611ec9151e23084651b7a11a46dd841b0a8d3d8602d805f057202141188f57815a15865ec87d88a8f134c2a484568a2f11842b08dbf08d236ec2328dbd083601d42368dc30a8e3dbc25a851700ce01ec3628f571cae148a2a3c5611b7e11a46dd84651b7a11842698e188a2f15846df84691b7611946de841b08da370c23085171ede13fc6e845178ac236fc2348dbb0a2e15846df84691b7612d42a38d6108ca36f42368dc308c2350c07e8f5f1a3a135c7b445478ac236fc2348dbb08ca36f420d846d1b86016c23081530a8e374475984c509ae34747b08f6f8c7a11027b6cd0309723dae04780b89ed3106c22b84ff0a4612d47b2cf6508813d9e2698f658c7a1162106c05d00be083409287ad8faa1eb27b1c1f304653d8624f84b9096a33646818f55810a031c0558bd90f3d15862b08f5509a6392a14ec6970cfa0a743064f5f9a86017402d849f097233646818085023e3c8c05545618ac236ec2358f551b8515862b084611d66392c7aac1651b521b147aa4f5d810a03227adc40d1b513d662318dbd08c2134c2348dbf0a7a11742f28f5900ea3b0c27c85a30ba13d66230846b08d2118c6e18dbf1b7a14f422e86410ad9)) (q (ReplayFast.packedGroup 6 0x17c45668a850df226c43a9858717ba060c5d18bbe83eb09c4116820305f607d208cc11905fa0c7a215c6810856121c2564ba3912e211c44c87f7150a045c18f8e711cc61b5c5628e4f155d1e062f98acf0dfe1a7c1e9875d113e1e040eb81c317560f4c36e86eb0be617dc1f38d0b047a292c5d18c0f06b60ae420940e987861b7433680e91eea2b52074c6dd0cda03a47ba89f081d31a6c074816b0dba19b43a98f750b4a2d32074c6dd0cda03a47bac3eb0ec13dce13286c681d31a6c07487529ee33024653819b033e2f6c5d28f6d820e023c7414f2180ee03d40778c4681d30f1455183ed072a1bac34d85871ee23dd45f98f6d1e420f4c7b980e918b607ba7bacaa305f23dd27b8c3c515460be41f683950d363dc47bacf7507fa3c827bac5870be22d8c55186f9100e1fdc7ba840f063d3dd6405877f101220bc2f88b630dd2045c0cb8e711cc62d3457f8681091212b42bb842709fa14942af8b369ee3161c1e28aa307da1a6c7b881b503663dcc7b68f209ee719b437583d514ea316c72f8efe9ee3161c1e28aa30d363db479083d507f629d41758c109edb202c3bf8e711cc62d3471b8afe9ed3213c75e837687db0f0c1e283950dba19b434d8a9f13da2b443a985871ed22db43b083ed10161dfc7b685c70b9e2d2458a8f6f891615d27b6c16b0b8e2d221f6c3d310720fb45384f698be62d9433686ff07ae1a7c3ae889b112e218c4028f21107205ac5388b4905d6170c2e286c716662c5431685808f171e2c2ab4f679036210a7b2c6971c393d0e27e8f428c53088c73082630c513d86186828307153d7e30782631c393d6e0af8dfa9eb303d46a84f5789fa15e24d1c1cf0721222644489a29b7b225442282591b791c4e2f987131341130629284c10a453d1e3468f0d87821d524d0c4ff0ddd22264d088889cd31c2c1a94e539ca6163c73449a1983e1d9c4d048898eda267a2c0c5ef1111142e376857b0b02142c1c94ead867e01e46a84e4b8b02124a6e1c70b1b8538ee24284c69c2f08a443e4ddd811e0e3a6e1c7491e1936f607c82f49b770c1c1c54d9390d21f8a6b0ce9d0ae1340e3468752983f1a3473745038dbe140c396885588f61102429c5210a521b7c1978730902b1afc26347df8d16191430683310e6d1f5617f86ee8fa309bc1ba47b9887e1b923d2c7150ddd1a7634e8e168f330ccc29446c189fe15b2311c70b06ca396a30fc17b1bf11876326802d0101184639286ee8c130afc1174209863208222fcc6b705a9158607e81208abb0c3414183908a8f1854118453b8d2e183228bc7af025d1416070802f008603f43c287a709a913ae0cb80b089ab065c08f44cd81fe060c08f44bf8fe61ee225bc1170a4912ce03d856c8867143c377442d80ea15b2214c12f001208ba1abc16103dd0d3e36f852286932f64057433f82c615b2193c4670f110c8e17f8f4a853b1c5435b823b0c5109ee34d8758841b12cc25f867c83f7092c019804302863aa205dc3570dc20d3a02fc14b01fa014e2988130802b15b438386ee8017002c6d080f90016368400a8dbb08d61b146e14015801636843628e4b0176127c0058da108c200f428b804f0102097c6c982591b3207cc1328da9002a33646e18053096e36fc02e805b00be14746a181fb0632083409286310f4a1eac3c78797046202ac15b8083010a347426b80d68177002c6d08461007a145c027808104be364c12c8d9903e609946d4841b00a612dc6df84410a3a17e46a181fb04f5014e25b85191b7d002e0298dbd001633642318dbb097203cc00a84b71b7e307460f88530d7a1b0433e809101760a7c2038db084f70c6410641fb9a8637047b6818f1ae50156088808f070a0602029c00b19b2005428b803701e638ec1348f5a802b12dc6df8461183a307c6e18e4b08d636ec07984b90836110400a84d5099a0a7405f40159d66157427c400b80a600546c9803b0a2e1184005801900aa098c040834908c203ec01384b71b7e07ec6de84631b7614643038f5f088107ee28284b71b7e145c2308c1d183e07ec13d42e582221bba13dc0190076098c0408025004e116c22b861f09d615b431f86ef060a088a02ac4611b86392c2358dbb03f6134c759400b80a600546c984b71b7e002c6e1846b1b761464288805504ae370c2358dbb1c9611840fd8dd11d661ad438a862883f303f408f40559c96370c2358dbb0836013c01d84b71b7e145c2308c1d183e020402a84410c1207ec6e88eb30d6a13ac266867d0ada07e4383802b0dde09ec17f821e83f712dc29e8dbe80ab03b468e8d43096e36fc23084e31ebe3acc07e85451ac1002e00a8d9304c612dc6df851708c2307460f800b1b7a118c6dd85110c0e015437781fb0646088a02ac7250c9e1c4c2b684f109ee110400e8eac801700546c98263007612dc6df851708c238ec005861f0a8613b422e400b802a364c1318517007638ec02984b71b7e118460e8c1f00160c441728dbb00aa0cfc19386ee867f013c37684210a76377422b863f09d615b202ac0151b26098c28b803b1c7603b468e805500a6350c05084b71b7e118460e8c1f0f32088430886230512366419386ef0a1e370468184a7085a3d82193c0151b260c8e19383231b620ffc6d442e5809e098c6a1803b014212dc6df805d00b6307460f85190a22181c20d8d030dde) (ReplayFast.packedGroup 6 0x1f403f836e83bb05040a38bed1eda2f52085c10b03d5022e045869b1cdd022e1e285f10be61a6c045871903ba082c0fa8e8d182a30b412a864f09021c7c612425583ba1a6c1e2820b03ea3a34616826704a907d610581dd07da022c1e2869b0c5a111460a81f51e42354420944458be217cc222862f06ba2a6a222c35d1539106623b80e88417077434d83c5088a022c38c822d041630b2116c5f10be609a4327807d06dd082e38c866d0e363dc47358c2483bb022c38c83c50cee1a6c45088a903ba07842f582ae83c317c42fb877683bb022c1f68631174607840ee88a903b60f142f989150832080c28d82a104162a741ae8b95032e2f2a105c5f10be617dc144862f0c6a18dc54d895912aa1e1417882eb06ba1f3c11e8a6d1862082c1168c42974717c42f989eb0c5e27a248ac1db0fce24540cf8b9f0e422e5248acc770e42328a318c8a91142022c1e2869b122a18c438c85eb84ca0dbc03e816501d217aa48ac6770be217dc1578777174522a6450869b054a22a245fc41118d522a633686c68feb38943fa48a181161c647bb481d8bfa3082408c141026118ce40e87b48c63103c63c4613808e010c5f545eb8e321ba42098f410a4914f636e86e90be617d42a584d308b1104e20984198e361c7463a441398f21c7c65243ed8eea022a161c5f10bee098c11141e982d6079e27e857281d3398c6f4408b87da307407483c3078a1a6c04541018be617d429e845a81171b7433685f101160794080872f0e5a1b1c2228f7102ca11f428d82a505420bcc6168c0b17862e2c3b6818b17e631c460185fd184212d46f4408b8116040636285f10bee1934111864b0dd219dc2fa82af006e12f407980b90882245400f82031d2625e2045c3950dba19b433b85eb0be217cc144872f0e5a1b1c1ad84451ee2059428d847d05be0a9417982eb02020c7c20986a308320f5441c88091cce0b0c0f3808b11722fea0f3cc93174a30b45ed834303d2079c5f880fd025e02143d885fb97b202a220cc8ab11522ad2045c3d50115104e45f88c301010c7e45288a70101040645088a30101022e37c82f90c6618c43a082730d4620e440488071c4a399c3fb881105820b0c18f831d0826011411686130062051c2fd81e910f221443c281010832022c3bc43ed81d21b7433683ed0eda3dd45004f778be617c47bb8f7988fe193a7bbc07700f60bc413481ef04053d2e25a8e1788ee11021f6c69b078a03a40f28e170cda1ba42f885f51e961db455583ed1ee20dbc7a0807d02ca398c22085249ee30bc413486c687db080c15082f105c60fb47b6c153026e04aa7a5c4451d1b07d47908e4f83de01ec0aa83ec9c2f1b743368f7498e31b7433681cf0ec131760e68e42983b1a6c3a9481980723db21f6c6dd0dd617cc2fb835306aa0f9c11e41f580da01bc0f7406180c2206421a40e987da07d40744bc997922e840cb8bd69793066c0cf8b84974731e42058c6a923330a463b840b18cd1f9e3f38c291742065c0c28bd71eb630123f3c7e7171606240cd8b891eb62e123f3c19f032606945f98f5b17851116222816100da07ba17dcca703123dc20fac3c50d3607d417d87e712320a941eb8c5d081a10446388445183924664378918959b065c5ed491985f607d41e286dd0dd61a6c566890d12312b363f3807705e6311a48cc1f505f61f9c1e286770d36245448c8ab507ae30742078c70956b05940408265179124663f386dd1a221cc248ac6dd088a354439847e780da01bc0f788b507ae1f9a17dc3c50cee17c42fb869b1c2e245417d8acc922b385c48a886f03ea0f141ca85f30d362e8c2e283671232311c07c8ab51a21385e437869b0ea600dc1f38ba301e612f405c80171a210bee33b869b05f60b9c5e4c261055d2b3611182eb055d24562f9886f0bea116434d87530eb61b7437481d5159a152c48a495d81e613e248cc95d116a23bc48c894a9747075436e86eb0be617dc17d823d06a92b363ad869b0ea6157c48a4ab592be22dc478894d12331bfc71049158b4a1742437c6dd1da11e060bc81751d051dde13082228a0b10445e44487828e091c28244478df217f418e42fb8dba1cc4397807704ce354410142e3982a302c18c8bc28407080c12acc15081a3042101c40f082231520fac3c30d360f142f88acd150a1be448c8915122e17cc56789b1072a080c223889b1132227c41788630fee0b8c17d811904aa31c42228c1d03c2104462e82a1186e07740fa82050ef51116790835684ab111c44d88630be62b3c36e866d0cee1bac34d83d9149609541b3844506b2074c16e44478be62b3c34f86ff0eba0f641fe83fb1496390c175842b838230420fac91b123224542f88acd122e17cc567869b0ea6161c36e866d0cee1bac2f5825506ce11141ac81c9026e074c7418dd505ba020c05a80a114962abc0fa842b0eed11162f98acf0dfe19b42fb8229047a21f431682fd85d61b1a12ac6ff0dba1bac12a42fb8be62b3c37f86dd0dd60d6c12ac72f0c5a385c7a5420387861a6c1e285f3159e1a7c37f8919122a2a142f88acd13620e541e981d5039e1d7444d88630f0207740f083e714960b8c12a877b0f5e103c44c87f70be22b3454286f913620464097820284ab218c37f863304560814746825485c71bfc318886f088a111c55a85cb1579095617182548407)))) (q (q (q (ReplayFast.packedGroup 6 0x2142724c6850d5239226f3c6a910a118ae026804f0c551f7633d82ae8f6b08bc3ee87b48f7701fc11e416f8f7605ba6e0d0151bcd07de0fb823c87e70fcc2058dc09e533ca409750078bde401a80dc16b0b6a2d6a7edc3091fb540660b59012a02f0f9c78a501587ea3692809c3d504e60de2808c8630b01403e1cd826f20020e6c0538ee107f206b27afc02908723d7a806c30b0055402e08981808f8337847f78d00852b0a540d687c10fd5402612d82d28cbb15dc32e8878a00f1c0c43c50058e82212442788791d7a197c1be500387360e644cc4e3d8d1e38f2800c0a70d120a527ffc07b00ea0bd27fecd531a02065c6db4ffb8d1221427fcc26505e93fde0d181a51b6d107620e849c9feb09e418083bf07213b3e1df8ece9b03122c2bc4cfb9b0236bc0c28cfa9fe712242bb4ff19e9e023c1594fef81e202fa748c3dd1d213f7e1f18fde9fdb096c11e4feb81e63eca2fcc23b0bf13c5638a8f149fd30ac41a28efe9fcf04dc0154e1f9c3e08f27afc60f1ebe087a7f2c30707be0e4a7f1c2eb1c1d282e244866310a23af44258a0a9fc3023c05e4fdf84fe382a7ecc6b105d61a4436382ad0c5a08047ec4fdd89221a3c0be4fdb84fa08e40ff4fd98cfe1bd43014fd784e61a8c12ac74104a93f4e1d582e104da36ca7e1c6810bda081c13683b710d21f8c7084f838d6209dc175869105aa39841564f8184ee1a4433e4f719c120a7423a84569bbb12247e94091817a02446ee4f198fda224251bc4f5146d1f4617c839f0fa11876325861c802b17cc00a4e4b8e923c620bec74902f9000623280008f0f118c7c042e582860b92288c2470f0d140e28885028a0f1d242834d1589123452606c10318191e966f687a480bf119402f457b8af6392a623c665188d155e0a285568ab711b42ad4f5d82923f0a637c04b18dd0a660a48298815b038c056444d88d61132029c14500a507760a781dc9eab03ac7b844d5828e13527a4c0db1ea9151e12385468413092c1044f458b163d2279cc2631e8926ce23d89b29e6f17a47c1424184823ce254dc18515350c8e1b283228b031a842c04eb381b63d7243ec25f1e6d21c637f887c904f04fc43842cb84b20b2a3e5c039104d0af638882bc8c6302343e542c981d60b22073c0e70c61199e2378eb28037199c00d4e1988de3862701c03b1c053f5635d80d505b90c161f08dba86070c141814fd382d615d27e8c6ad1eeb1c447ba4fcf9d8a0dea7e6c77d0eb93e7638a862a96a309945a84f6781e602fa7a2c47b1f39155e29881030261000e7b385568003011c2988f45000600043da81309f97010c0a287889c3b38741104de381d6035c1648de29f9303fc0a5818f023d3f1e0a887888ab70544390855a9f8b03c47d94fc3863204927e0c0f703dd0ad607982b49f7f17a407b8d5090ef099c43b409d813a026c33e4303860600aa7dec02904413eee26c80ed09f13ee6357848d0d1e19f2254c6850912163c2544c6f82aa31ba769c7491da53ede36f87309f6b11c422c442d8f3a1ebc0638005025d0b6e03c842c85a70b6c33982d29d230c1c748437787420dda7d9c08f1c692a3e0db858483f304fc0fc48018e420c6454742e586be2004097411382260b927d6c0851f59385634a8e149f63178c0f74faf80f601dc0f74fad81b602aa7d5c1f3045d3ea610680b880230064008815f08fa02027d3c47301013e9639085588f933aa43e481ea92b303cc4ac4fa389c211027d0c4f308810ad625e8f6a85570aac33582b49f3f04c4319c4bf089d017e20b805f0c6610c23d2c025047a0c2c3d24f9d8c0e193a7cdc68b1c39195e32b84309f33062c7ca4f978bc215b27b2c21f1eca088a7cac087015530360a08c0d02613e4e13480809f2314042c2480190021eda7c7c08501b6031a7c6c6450d161b1a7c5c1651c8939d613c8e74868b023407380b8867b0d1419e86ee9f13011c1934f87802200640404f85801e005c0404f8388fa03dc27c4f81808e105c3234f7f84d2193a7bec32f1d2513360a384cc98af0cbc6fe4bfb8122024c33e49b38c0e11022cec74d0b3926a60188bfa904b26cc62b89a8889b105c30a844c8f97039c71a46578f96209226fc39707aa20e213dc3c504f5136e26d84df0cf90a6607f8319023902b614680ac85230a4432b82988f0f011423386150f0e08ce3eb82329ef709a4130860c903713fc2af85248007206c754800308953dde27c868f09850b2604b82c901ad21de07c88769ee30b3411e802101ad204e4098caf030e32da045c69b01161d525eacbd5033a061c5c44f4f855a0acc07880b89e4314c45f84401880231642058c6c89d7038427544018802101462a4ee3812a3a0a746cf35191137a61b281e098e3012c0268f5098630c546188c6d06362f2a0dfc13f01fa04ba0dcc6dd0dd606fc0dc835892ab25547718c3e97f73aa43d5811e97ab2fe40c28b9695370384536c0870151270e2f885f71e9d0c5e0ad81ee862b0c5c5e6831517890c5e18b83191865256625e80b892ab09341238c2e922b2e8c4f648a9938618bc4e045eb8bd62e5c0cb8bcc8bd706642f548a1802e019405c47778662078231ac04500822eba318c08d01ad17ae0ce8b84888b1114635824318a51116128824718810406239810087db30840c18bfc84ab2144404837a841701dc03a836e83eb) (ReplayFast.packedGroup 6 0x12b474b896312c21fa47338fd320020b045af8afb04521a547f280bb050a0a0c7f350619fb23f726d4ccf7030a36a27ecc4ad1e213c962568e9a875705f451684ad07560ecc54f8f2516d53c3624487be895b41842568b6d07ca12b45b68ef98e223942256c4ad13d910ee21d8526895b1d6c0b490af095a122477c44ad8eb642bc7a38a9f0d1a05f451684ad1df3398c57d44ad87621a242c880a70f7e15d4208884b105e1fa42568291084e0804103860f16bd3a5e0be8a2d0e92258c4b083d31df229c413f8f0d060e3cb40b489ed1fb2414481981731692430c1e883fd0d1a3a8424190c50f7e2bec74f8e970ba11efe2c885750f7e1432862cfd504723bda861cfd91e1a0f048574fd99df21ae4538461b8d42186a786cef91d2229c277cc3d9057a2db25b2c6c90e9d05f60be8b5f060a2dac1e18e2e8e27166c3428eaa860b1d2c7e890ae82fb0c141e18b6b0cfe05f454f89ed0e262d242c98eab110e3a745b285cd16662c5685485cf16292d9618283c3215d1c4e18283c30b8e42ba182c3051e1e42ba182c279060909ee047802a82fb3b3c77c83010e922d944b18691077e258413d817d16922bec4f685911fea09e47f8821d16be05a438984891d9e0f4c2ba884b0efe309c44e875d0d4e29c47868fd916d52d964f68ff516ca41860bd8b4896cb1ab45b686ab16ca1bfc3578b151d9e0f4c7fa8169091641b444b88470aea16448308afa84f73b3c13d8ef987ca2db213dc3010e921c4c8618b6b011609ec2c38ef8a1871d6c7eec74b215d3be67678ff512c625847ee8b4907a605a413c87491f723a0458a84831df141861df8e6516d641845a48ecf07a63fd40b483010e921ab43578b6d162a1c4c245906d112e211c2ba90c18b2627b285fc6a707b21d72389c6ff0e022d943898b329c0f161c2ba84890b5a2bea406c6d70da20f6c4068e06a17b1ae41ea8a70a12342444dc83b515c542ee01d8039067142e6317858082fb05f47fa50b788ea116230bc6a30c2d3a262f68e88a08b3fd40e78ece82fb05f476750118d8e03e427c4fcd81d60b348224e898d06374a724c2731bcd38f62cd8e488713404442542118d6238f20bec38902fa3fc41088e889f271a3c7504ec19f9a1fc2737c5630e612b76239845a8c171a2c3228f8d1b72182c760872e95b711fc7c94acf8b2242da3edcadd159e1f6c56d8e6e95bb1db47e88adca16f1a240538d14a16b161c3a94adb8d1a1f6e56d87db0ee62b3a859c59321511f6e3b385bd15b900960108025030110a63d987db085142c604280c4a15f41245b5876716d942b623c803d009203ac5a850ab854a3f1236cc73f10b213f436c45ff876e17fa76bc27f1dad107e20f849ca15313f471c50a782d23c7a852ce9d0ae93776405877f0b2e3772851c16b214316347b74f1d8b223c723ccce15087e1e6284fc39b0732266a84ec0fd1351426e2448850a0931dd48244ea18e923a8284cc7430fa93fde1d890309ebf065c7fb46958d2a3d7a801c39d200538f63a38e3ca06719dc8194f0b8d063c2a2ffc6831e16081c2ff4e778c7a39da84bca6314f6112452e509587420e94506503788fa13e232fc849109e21e475e865f06f51a4e3499036a12701d427c437584e60dd2848c39b073a280a847c3970639423620d84408cc32014423866085fb1a4435882fc963f18f458f4ef78d5e3bda845c5210a4610f4845437782d60dda330c6610af140563429014a0fb41f4403477d8efa41b2845c12901013fa613b8fe89df33be483650899c32152a44fc2770d620bac16a46599d7a227c405877f09fa1d7432c8578a10f05ac7f9c5911fe519760b5865ca1031a9c840508584ee0b5a841c6690ce21b1a840c6a514b941fe34886c69d770dd475d874ea0d31aac834507d8fee0c7283dc04b00920762834c68b20d141e623f84f89ff71d0413784851ff541de1e08e0b0cd63c3283ac6830f1941ce04e8180a0e3030416e506f9c4a215a836c6a50eb941ae7c08a2ea0d318f43634de78916379a833c691055d419679c8424a0c70be4139837aa0af415c19c4f5584b23d527ebc5ef1fad4036184900ca0c305ec7fa40bda0a602f44d84fd984ee3f6282fc69b078a1d5205ec39d13dd024e05e8fe101261612387c70f0ddd41763b589f09127224c3f1505b807600e419d5059a0b20ecc1d889eea0b328bc1da8994a0af086c10a823c85a70354169505587ce3e0a825d04b150a0ebc5695053876a0e6c569505182f63c7a79dcf3b16d1393638a8e4c94b71a9c52d504f860e0f74750890d1d0538fe3a386b11c7d1df63be8e38a09b0f645254e9f809a1d2434786b11e5a09fc11c817320663a7a52dc6a514b5412e1ce839715413a863588ea0a0931dac3b88b6e9f031ac47c0504787ae0f5453a504584b20bd2821c397208534f60b58d3ca0870e6c4d35041876a0ebc4d3502ba0560e4a81fc3870cf93ca607e813f1e51402e04e900aa07b068c6614537825a14da81dd00120731fb44275037807a00ec30750358c7a0a72819c6dd060e0f7c7f28177121a05cc741503184da0b84800502f97f602f2816ca1705c22962815c27907a10c0e18186eea053197c36a8374871f0e4c1c7830107a1377e6e08ddea04f1e4c7d650258316337a811c17b1fc9408613f83e3071d407e1808f1ea03b1c1c3135015890a)) (q (ReplayFast.packedGroup 6 0x2a026ddc1bb05123fe418a85f11bd20d941b48dbb11fa23fc53c8a410e1a43226ddc1bb06d20d9c18a85f105c236ec635864b180536ee0dd8365062a199442f82e1122210046354c83837619dc3329033007601bc47282b3055e0efc0168eae986330c48198c7d9bb22392618c2891d2206ec1e883651d7640ca200c3690c390d465c58c11051a302a1a5c7711401071e3b88a3a837706ec10181bb038e434c1a586eb066a3db461889af155a0ed48248c188697071c36e86eb06960a94868835107be1002636cc8317851006375834b038e100485d83ca86970d2c1e647f984b237b21a5c6eb07a242ec81941bb8be617dc3fc90d30376096411e82eb06960f340d88f2c86971fe40dd85f30bee096411e82eb21a60d2c0e386770dd60cd46dd8399141231b41fb8c7c873317c451e8aad15c60e648668c3283771fe486986dd0dd606ec1a8498580f201dc25647f998e21b7437590bd0ff2199433686c708fe1b742f885f3130a09740b187310c9d42f663890bca1c330cc62c828d172d42f636e86eb06a60d440aa89858cda17c433285f30d8e11fc07b825d0c3a193a0e3c03b0dba1bac2f885f7130a097c11082eb1bda071c1a85049881e31b24c2c98521ba098c8384985a0562614617502b8dba1cc2617c6dd0e5e25fe3628202862b1b74316897f0e5e0c524c2c03b08fa31c436e86eb01ee058c04082572179151625c844083a317cc2fa854508b5071e2f985f70596434c63886dd0dd617c44e190c310fa0cdc08281d1038e3752481cc2f0bfa312a18ac5f1130a17c42f9831520922df218ac97f21be434c2f990db18e21bac7f383151386430c12f833702a628da18ac3150be6240c4bf86eb0be2438419a8c33075e40aa870c97f21be17cc86d90e10be6436c81943158be6436c8198201120625fc86f862f0be6434c86d8ae1073a0c54870c3cd080331c436e86eb05d60bc41528ded08020d4218ac2010be61bac2f8833518da40ac7b68314a1bf18b486ec66d0cca1b1a86dc97d0c5e260a4bfc62d0cda19944bf86c69f4300f47d0466f8dd219ba7d0c5f10bea11dc7d08d1092ff436c13289030be6437c4bf8fe71e5e28dc1b190dca1bf436c2f889858be641245bb497f92fe18bc4c250dd8dd217c42fa8eaf03ea05940ae85250a4616a422050db920618b486cc665141e435e01690d4941f283c2f08dcea1ab21bc07c8d10920718b436e866d0be219942f98b79131a26245bf862f17021b1c685872f10de03e448150d38dba1bac2f985f706a63d461658f50903b207460544018dba19dc3758665055e434417582f106aa100409b81d11ba9434633b8665055e0bac1788deca19f266c10389f6a19b2de41038a3c8c331c0c30c50cba0660f1a864c207187d431e12e8deca16f17cc2fa90b6a18b079460544018dba1bac2f985f7047a071a1ffc401183230541ff8c10a18717c42fb82a12183097c1104acd959a2e9285ec3510ff306ec1aa431d85f21be413782071b661fe418e44d5800a1352771c10d1dc542be5de8c93057e314a83ec76b02f941d64c189890ede25a2838c47f095941862d18df909221a3c26184f31f654126824877116fd4126317877116f140ae5558aa50c5e2aa280eca0113ee18bc4fe50018cd619cc3634fe7a15e1db4824877317013f7614281771fc93f6607a8ff89b2336448198e669f4f40ac1c64f2f8ee2260a792cdd907a13c263b688d89dd7243c3b689069dbf25d44abc76d12ad3a8e46683bd1311399e27f8f2e9b230f7c7518d9104b61734733830700de0dbc82d83c11d2e3aee4c1877113113a5e3b587671301399e01c803d1035386e43188709c0f157c3964d81a01a386a430c88110c21602386c64b0c9a0202359c6b30e1a18aa6bdc6412039132672180c109912196224858110ca20ec2634cf78e1621ea5b6c0b9017e1a445fd4b6b809e3e9a1bbc2f906ed2d261d28ede966708a48384b1584160d5a57dc897100a2b461eb87d08f07137c3c18fd28cb31c0432c465b8cb6400254fc687077a1d3a0e3c351038e0d52538c48b215239b42654661832e33f21bec4fd0cb219841be88970cb61d72516c4fd1b011b363468e7082fb1b345b5868d02fa39c45a449ed88e2116a366c17d1692171c7ee461b85f21bdc75d43058e06186a181c7470cea126c181417d8d9a2dac346875302fa2b444f6816b0d9a2dac182877f1c0d258e37f8eea8d9b43047ee85cd0d9a2cca4b0c6d30d921b3c36a86528d9b0c143bf8b14895b17cc2f8864e860b05f456889ed060a2dac25686911016417c54f82f91ce22d241bb83d7217a2db21d3c3a70d0e09bc405888f0b2605ac3a786cd06f5163e34086f50b1e1d3a3c6c5ed0e8209bc83a45a78bda1a04242878c895b202c516817d15a20e643f5826f095a29c435c8b6d215e0f5c77089ed02d62d241f385a715f63d9c80080a70822103467b8cd90d2b03dc1ab44ad901605f456883990fd6404c7e890af13da05ac7fb8b490b4e2bea1d1c2f91e120e8c37b907c8757098c11042c1861a0a0c1c9417d895a3cb41ef8f2502fa28b453882e1095a3a5c8308b6b078227b4160820b1fca3fe41ab82851af6368471a818519dd0b06160889b07563a8c59943ab9fb22db45388701217d0b067ec8b6d1e4a41845b583c1153e27b453886a7075605f451682e104da) (ReplayFast.packedGroup 6 0x9943628fd91d5e30e464d8dcf040e2dac35c85e91dbd13765fe83ed1736062c07f81bf0f4e2f640a38a9b0a92047414483a318fe0c44630826501f213721f6cbfd07da03cc0df87a706ae17a42f38c971f9232622a4c0ff037e1e9c0c6811d06220c6c0f08c3887db03cc5fe80ff037e1e9c61083ed028e047418881e118720c6c63f861b18c2099415284dd85ea3cb41e343a38be217dc144828d1e9a30e20dfc7b11e9606fa1b9c2690e5641c20dfcc4b037e0dcc0a381bd18410dce1a18c8d0fb200c42f885f7074637a464d84611e7618240f98c39007607841308221065a3b3c63f8373176a037c06d8f7286e7012c2f985f51dc62ff41b987db0c2a325426e854908bd37a61a18c8d0fb237a461c81f30c1318240e98bb49bd309a46f490709ee72e6c43e8c608747090c12383a318c106fe3d881be9e970d1c0dfc1bf17d13cee02282470f093ce6022804318960d1c5f44b6b9426119c07c8b6b192911862308a1308ce074464a4f358dd6430c19b89c29b77146c6dd4f2981ba03945d84b5f8ed61db45af4e8d84ba41c2727c66d0cee012402682dc980f393c026866d0cee0f8c6038e4f8cde1bac78f4e25807217dc2fa8095020e00aa419ce25106538b60cb8b8e9b972f8c5f8861517d536ee2ed8c96986330c46114c93898a3862644c46708ca3292636c5f10bea3d2a618cc0f0c2a30b2509c46b08da325a507c5f30bea116c2df8458941332542fe8c3a92f3207461648e7880e1024608466f82e605dc741461b8822308220ccc110bb631920ddc7ed052d03a6785906f0fa101e603c86dd01d206ec18ec6c50e5d06ee07485f70be206ec04580791a16088433287530dba19d4371836506d2106430d8dcf10de03e42f28c031f0a3e1c17a8e5f0cde0c74827890f119a081c862431d86d206ec332886f0be2342c07c8c0308320d941ad82df0eaa0e5447390d512420c7448748e792220c74491466f837619943a98dcf0bca25a44b590d48c371b1407444198376022c47288e721a903a60dd86650ea617740dd80790cca022c3aa80e900da03dc1018365219503a603c86650cda1b1c3258d0b0516080c1b283691f0e3a4c0dd86650cda1b1c32580e90dd225e410142678902099a200c77514010e8e3628c9a80f30e8c03c43c998da0d9e0cb8185178101e603c828b06ce0e6633686650d8e0cc4101436780f20a2c1b381bb01161b14616840f07fa31e464983e71ff1099e13384ac86cf01e40dd808b0be217cc86f8315203a0e641d1828b06ce079420c881c8747307c0dd43998cca06ec3a985f116ee17743ba83678be217cc79d43158be217dc860428b86ae393a03cc0f900f217cc2f880770c9e4372116cc11051630620ddc3c906ce0e644c6822d03760c5433685f10cca17dc363826510fa186c1b1815d155a0e8c74643c986ce0cc40dd43678732263411681bb0cca0d9c079840086cf0e640dd8365155a37a411683150cda19941b38f35079232221b3c39903760d94556836906ce26341168315103219bc7be801f141203cc7c34a0980f213bc05c466f8cee1bac6448391072e2b8a1ccc22d03760c545048a1306ca0e64507847708fa19bc6188ca6941f19b433286c7006e03c45078d1098633a4c00f8958942719dc37585f10be630c4134864f1e8201ac40c8a1307222fe47f3877115c2406c5004c318cda19947b98f4119120ed44678a138cee1bac40c839121211f362f885f304d21f321e4c6c7074703c415290ab07460f22504c399141208b40dd90dd01e20a948558ff91e5a0f32504c22d062a19b437585f10cca17dc64483af076a26bc19d887d0d8d0e66116803720660e621d1cf2d1ff10e660dd826920e20e640dd836507950e660dd83310c961b140dd8de9045a00dc33686770cca0ab450980f318b2344450482e11b9623fa198c26920e108b60dd85f318620e8c116836107320cc47168f391b7538b60dd8c31074608b41cc832d06620c4418a8ba517b632240d183f11c5936ee37485f10be636ec3274e2d97b6324c1a18f2917e136ee2408524873306ec61883a3045a0d8418a83991b763d048388e2c9ef31dc45844a13873a0ecc5094e2d974a30fc644828f147a0e745094dbb873230c41d1822d0dd60cec61883cc8f9b11ec327461b9d7628dc7f34399837630c41d1822d06c219dc2f886650be60acc19783990c9e11ec24086e90a490e6633b866518620e8c11682b303760cbc868828906220c545d28c3f18a625545ed824103e61f343d7878f045e0e641a190af19260f544dc81b9032e30b21ccc1bf17e108b60dd83150cee19940f0822d1c5a0f2430d8398874730c40dd83150be219946f4836706ca0da41d18dbb05120f241cc83b3191230cc32584011806081c4884dbb837630c46f48365074619dc3328a09055e1b146dd898d190536ee61881bb06ca199433b8de90746282486c82ae9907199486b4a0983760d9418a866511ce0f2451e84010c37282464443a386b619dc3328c8307460abc1e48a3d1412316420880f718310e8e2f880f505de0bcc1e48a07146a28f45068a1307aa09cc33f8a090c360e8c5cb8c19033e433a641c28907920e641d98c33172e0a3407c8c58986330c40369032986330c40dd831519060a247fc8dbb1ef20b8485d4f798be217cc63582691ef142ee54190498ee2))) (q (q (ReplayFast.packedGroup 6 0x116e0f0805d0a362f420f0cc9903c230842ec805d17a203f437486750b0a0fb401c85f70bea22dc71343ed81fa19d437483ed1932161422d8a8f1841116e02e8bd10342067c63f8b9b2156315c630840b18e50fb60dc80fd00ba2f4436e857f17fa0fb428d86091842061c63f8f7d0e610fb607e857f17fa01745e8801f12b22e6c0c286091841078607e86750dd22a3a0dcc1e1184206e40be805d17a217642ed812319310b660af82bb88fa15b20dcc1b9114d07860dc80fd03c2070c64681c1176a01745e8815b00f219b433b8e5f18c20b643b4876305761b3453941e1837201e407e86770dd617cc2fa85c5036e070c2e1845f0726323464a83d70fb62afc2248ab68373171c07ec66503c239740f0805d17a206e436e866d0ec2070c61083ed007219dc33280fd0a3612f464b8b9b0bb605f46e7873110de1b140ae877704d2318461c82af09e6020414688da81fb078402e8bd103721b743368761038630841f680fd0cea199464c84dd098622e42ec81010abe325422d85930312259c40c8bfc88b706e42f989eb13a611242e789ca83c303f422d805d17a206e436e866d0ec2070c61083ed0cca022c3aa87530a36325c4c985db03c1264e0dc86dd0cda1d8402e8bd1065e0f941e344dd8dd2148222dc5af08fe32621f6c1b901fa01745e8877508b6326c38d8ba3192e0fb428d84dd1931116e36e866d0ec21c6402e8bd11326325c38f8c7304d2070c7a0845a932701745e8815f090222a62e6856c837306e4453c76b00f11ec60828e8289bb17c42f9858d0b262d9c3178b6088ff3d144d287b0863717c42f988a8837301745e8866d0cca264c0dc831b0b5e146c64b847f0d8e13740be85db1842056c72f447f80ba2f4428d8c97114e05f42ed8c2108fe06f429e48a780ba2f4428d86650eaa192c6aa832f1eda14f218dc99300ba2f4428d831a8373264c2e884e10371116e63f8409184106e602e8bd10dba17c433285f70b5e022c3aa851b192e06e422d817d13d2265426e873107560cbc61c8207134d116e02e8bd10cda19dc2f985db1842056c0e18e5f038206f44418c8d05b231845da8be9192a0aec298899c8373325c3328755011606e42ed88a683733d9c5cd8c9700ba2f4436e85f30bea05f40dc84e70e62116c1978c951eda14c45f4499381fa1ba43328c990ea6148445c855f0ba213847a28993134b16342c88afc932727bc2c484e1138d22e60be858b0b1a27fa3d8cf4513de16244e3431b807217cc2fa84ef09c212f42e88459063614f430dc04b020a07246ea44dd8dba1cb41f6c6650a361d4a18dc6dd0dd217440e9854a81fb01745e8831b1932146c64b87b11842176c07e8b4b00ba2f4418d8c990a3616bc26e807909e60fb226ec7b1184203f402e8bd10dba19b43b08409081e31fc63983e51c190fb64a680390dba1d8c0be872d0e62057438643a38ee6279207ec66507461374610875501160fb402e8bd1065e03f226ec08b0746264c18d8c9900ba2f440ad84dd173607bc2f885f700ee03d41108c61051a30e21d1c31b19320e8c30d88a798421ec607b805d062e2f4235cc4bd1ecd186e02e8dbb17a10e8e045831b193228941d18b9b014e16b4578460982b63f0226ec5ad1e550e8e045831b193216b47b3431b874613744a689df0b0e01745e886750dd219945a5859b0a422bc40af831b098513762c386750cca0e8c26e80a1098615242f3c9e50b2a26f22a4c5970b322bca18dc81917fa03cc0c4831a89bb2e6c2c386e90a4201745e8815f01e6176418d44618cca1d4a1f6c9930be227842fb89a5044a081c61c43a38cca42d218dc1ef184109ee0248e2483c31cc40be41bf8be617d44f641b9943a029c57541238a36325a08ec5f70bea00dc13d411784b20b346f6405d80ba045c610405d80ba04740de90d2823b318402e840d18e502a604380e30151045e02e80fd881e31ca02ec0fd18c2017430d40ff84a23e2202ec1b700b903f602e80fd024601740cb819b17360ad464c40fd80ba06fc3d381170dd617c42fb80ff173600dc047887d215630e463f833b063606e46108147023a03ec07e8e8300962fa20dcc66521560ad43ac81611d5e229c64140ff80ba03fc091c1b7184103fe09181bf17b206e45da808501520a2407c8265062a30e417a82b70d8a326c12680ff1e721e9c0188147023a03f45f484610f121e8485841b981fe01740df87a7036630840a3811d01fa07145f441238246017207fc05d01fe048e07080db184206cc5da40ff80ba06fc5ec80ff015202140e68bb481ff0c440f08c390d8a326c1268f390062081c07f813d02ca325c509871b0c7503fe18881e1187203e413286c5040e326c1268f39006217c475787191b9e3b9461081470c7622e45b5405d837e2f645fe83ed1736062c0dc8c6101fe1b1402e8c9a81ff06fc5fe83ed1736062c07f87a7024501760df8bd917fa0fb45cd818b0372318426e8c210cee017402b814b027e3e645368c9717d2127c1448f37068e0d0c7ea8fd88373038c1d18a6c80bb1374610831103c230e402e816117fa0fb45cd818b1e7206fc5ec80311d5e1c642a480db176a01240dc808b190506e67e681b88a93093453682070c75017626e8c2102c22ff41f68b9b031603fc0df87a717b217c402d805d14da152408e8289074631fc1888c612186) (ReplayFast.packedGroup 6 0x17d4220849f09722e7c05680e103ba2f64064802f194a096c1a88f3d189e074479d41dd81563eb40438bb904f630020e8cb9f0cee19942f981dd03a20cbc3bb82b3190a30f4147899684b712e45cf80c906a2329464e8047015a038401785f10bea017423b8441093e1ba4291803d009a17a45dc80ed04f6045c6008c65010e0944055845b0f2a3db412d908a8bd3038401785f30bee3eb43ca87910f3a096c11e82b72161096e11f825b03a23e22064c0c900b90d0633686770be617dc12d823d1c8a0d0407c8eb48b3b1674602818317ad16760c4819b17810d261a48189030e321a2adc04b0f610d2660281a117f1047e7d087cc810b02b406e85f300ba11dc29e8dd106a20d2430981fb023e02145d28b9f17422e1c5ce8b8f0bae14c4126878a810b01740fd811f015a03742f885f508ee110424f80851f5a1e543c887890f3a041415b80c485c717cc02e84770a7a37441a886130be217d4220849f0dd2148c0fd80ad007a17dc3bb811f05c60124076802b1cae020c11f826508b6156607280e11725116e1a487c90f0a2f640558b9f0bae2e821a8cc89193a11b46504349829e05045f642e3823e184c5de8bb917762eb45c18ba9176e11b40a785d7049a0384298878a8587011c0228c4c83a3053c0dcc14d18e9047e019802f171d041611f8ded12a902c66528f21194102be03381ee815b02b402e86e90be217d422d8bab009211dc63681fb01da11046148b8b093e041461680af01620a240dc8c250a46175413d877717e630540c98087023e156a0dcc0b1007a19b433b86650a3a2ad479a86c6816319b433283150d8d02be0828c2d08ee03b40fd86dd0dd6302c161851d178606e40578351215a305439782e306721c744d540af8a3a2f0c2f885f50882127c5c5803d03a21eac3cb87d3016202bc0718007182208248568c1483a32f0c02486770cca17cc0fc8f5d17be30540e88159156a391461889968587041461685f10bea11dc2208c6d185230946e785d50e360526278817c823f0d2441f410583f62e2c01785f10bea11dc220849f18da30a407680490dd217cc3628c1101c6041408f8c250a46175413d8bf3032629b43ca879b101e167460c84d91c32308c0238149181609244218c1504d2395a0a4c3330585047e0fd84770d8a04145c58c1101c617c42fa8441093e14741b98bc3182a06e40a480b10f2a1ea4092831105860b8a082c5f10bee0a241d58350818f135c70c40ad80ba02b40638105023d06c63b588c6820b017408286e918da148c07b85e90dd23544291410580ba07ec060803d0ab2012c08281b11ba9156602e84c50ab1186e3b389da8ab314742f98e190dd21b742a58c6d0cda19d42f181b70b0a17440aac1c30ec1047e2f984c51c3200f436e86e90be217d4611847718da07ec2208b8b093e00bc06d8fad0f2a1ea4420811f0a3a3094232815517be152c2988fcb028a275c11f85590c6e1c642568c2c82ab030430d411f8dba19b433a86e91786148c0fc85e117be15040e485850ba207543b040c7815a031c02e85f10bea11dc0fd8441093e03247a48b9c819317cc0b840c7815a01743de88b90be217d423b8441093e3d240fd8ba5018e2e4c0db80c8819b04fc84e40c981be11dc0fd803d171203245c38f3f0f421ea43d988a681932e24044825101be119c07b80410182012c63781551baa03ec0828b85135205245ca8e4504c22e445c782b903e603242a387d70f45031e0fd8477018200f40db8b890112033402b80c70f421ea43d988a7170e012c6ea8867020a2e540a48b84819b07ec06682b70ff22e4415f81c3173103360fd80c1007a2e2404480cd0f421ea43d988a7170e012c6ea80fb020a047c5c248b99172036c06f81fb0d8a2e4a45cc5f10bea11ec220849f11721e543d08fad03f61b145c980cb056e0ae48638b90917317c42fa847b0882127c7a487b30f5207ec0db8b89114e06f45c348a783f2040c5c280530a3a2e7a421c4651f8d1ef62f885f508ee07ec2208b8b093e3d222a2c6e90be217d422084790a4502b602e80ad08b607ec5f98b8b0792064c28f8c2888b7017463685f10bea11dc07b84410a8a058c22d45458bc63f020b8c1711c3112e60fd805c88bf1b7433687610ba1116e01e86e900f6019c84586e9087a148c0ad8f8702550fb61f68ae70b262b921f6c5910b362c420fdc5f10bea11dc2a241e18096043408e41b98be217d423b8c6d088230a425c81b8815b02b402e85f10bea11dc6368441097206dc5e18c29037306945c541718b963742056c05d0a3e14742f885f30bea11dc22084b902e2386424f80410be217dc0db8c25171630a4611808501b606a42328c1918ae30540a880ad00f6054c094822317be302c815853103f612b44218fa5185902b60db8c57182a0544232802f1bf607241998bdf181614c412581fb0f12210c3ca8559015a1c8460886c5185905c62f885f508ee3e8a02ec1710bc201720b8c4dd0bba0172091c6dd0dd2012c027854a81fb012477a405d80ba2f442f985f501fa15bc1f681e10afe2ff40dc8c2108b617140e081bd08be2ed45f48c950112040c0b887bd0f66014c091445b8b8603f20dcc05d17a2229c5f48f6d08b63c0c0dc48a788b6325c0a780fd03c215fc5fe83ed0ade229c5078c950a623d4c041808712b22e6a453c86f0371)) (q (ReplayFast.packedGroup 6 0x21428c851d0a8a127c0fd85591792042c06481250f8a1f1c0558b9301fe2e72092c0ad00ba021428e851903f62f240438559018e051c0f5410b815a021c0ed8203015a02140438373117d02ae5ec87a709aa02aa063c0ad010e0174042851d0a09021e02e80850a3a11e401e80f90d8a042c5ed80c717a6021c129824717963e2c5e340c789720174042851d02162e1428c85450272127c2f98e19018e13147a48ba6810f02b4085805d010a14740928bcb029a12e45c280e1005e14642a286c517b604e424f8f890f2a0fd47d68087179e2e9c0e58bc0824b02b425c805d010a14740858b8501c200bc23c85190a8a1b145ed80f90272127c01e90ad16a22e9c025803f009e3eb45df8bd30f2a0504193410b8292017404285190a3a151425c86c5015a1bac2f9810b01c203745d28b83018e045c8568b9d17223cd419c8b950c2a2e3c18c84f11539042e09c8125015a051c0a4810a824b017404285190a3a151425c85f302e204940e8825b173907460b88125015a017404285190a3a151409c849f03a23eb4042805d0be607e406381cd17fd07e60808bb682e3017404285190a3a151425c86c50272127c0568ba503a23eb460481cd1779049602380ad028e00c402e80850a3214742a284b901f204e424f8479007a119c0b880cd0f0a26a43d38005024a02ac1888b871386012c5c78b511eba2e520b8c05d010a12e407c8479007a094c126824702e22e547c58b9082e3017404285190a3a15143628139093e02b47d684eb05120c544aa81171759052625c805d010a146428e8545093e02b40a481dd174203840648c9f03f205c460241f9815a01740428519097207745d080e10a3a15143628ca70292051c0188139093e119c1178bbb1f5a1e545ec87a91f123cec0fc825318a22fbc1a38c76845f0174042851909721b140ee8ca717420524056803d0092045c7718c51090e2fba0eec5d9015907460708171899a3c8c043414980ba021428c851d015a17645eb413980ba021428c851d015a2f2409c90ab02922f5c0d08bcc829301740428519015a066c0cc8c868273017404285190a3a1674056408580ba31b4042411f8be217dc222887d12a903b62f590c31c5a2f12043c1851f29021604280ad03ca02143748523015a021c01780e1033e06140ce8ca3180a321c0a7827b18ae2eec63b804101da329c236872104a639ca076c0ad010a067c3748523030a30140ce8c8718ae076c3628918810f0214374805d08ee148c2f885f5088212e40568ba1031206845c48b9718ae2e5404386c508162e4a043cb95173e1b745d287330e420522042c1d10dd2017423b85230be217d422084b9015a00f436e86eb0be617dc08f81dd010a13cc11785d701c2021c07682cb04b2395c040815306a503b6635845b18cd021e02e803d08ee17c42fa8441023e094404280ad03a2053c25c85f3045e175c0178087018e0a3c07681710f25021e05684b90be217d402e84770882074408f803d010a08bc2eb802f04a2053c1a882c3010e1e243ca80ec810b047c37485230096006463882e30eee0212076c11f015a07440a785f10bea017423b8441093e12e401e85f3045e175c07680ab1ba2020c29e81391d05094637485230be217dc11f8955088a1ddc11190d3009603e484540ed805e02ac7d68007177a2ebc2888bb6810f047c05681d1029e17c42fa805d08ee110424f86e90a4612e401e85f7009203b411785d701c2021c11f89552116088a117c6dd05ad077608f80ad03a2053c2f885f500ba11dc220849f0dd2148c25c803d0dba17cc072822f03ba012407680c706a2094416180870bae0b5e6888732810f09ec01787890ef61e540558083000a021c2ad851717b9094608f85f300ba077406383510dd211dc291827b045e02b407281d1029e17c42fa8441093e12e401e82d70bae094402388bb118223143178ca084a300bc2f88d790f120a2414687951c063e545fb41dd8dd2017423b8523023e08bc05680e503a2053c2f885f50882127c25c803d03ba0a3c16b85d702e209422ebcba51742116e2eb84f112290b5e36e873306d20d02147c5f10bea11dc22085f3008e01045db825b89c23862128c02f0be21e246bc879505120a347d68e03175908be1288249049e30fc3bb8c7882e301742f9817106a1077605680e505be047c0e8814f0be217d402e84770882127c25c84450c6a0774017822f18a62ebc2369026845f02b425c85f10bea017423b844103a2047c0ee802f0c6a0b7c22280e5029e127c12d8bbd08da3cec6bc877b17b20b843c780ab000e08ba12dc02f0be63eb415c87950f221e243ce835119263aca0eec6770cda0b7c16b8ba11706096c5c8411f815a074402e84770be217d422084b90cda19dc362855903ba116c16b811f17222e0c5d08b9304b70ae42eb84f1133d047e31a805d08ee1b1405685f10bea110424f85f3005e0a3c6338c411762175c7d6825b0f2a047c62a8245108605c4631445b83ba1b743758049023e074c1aa41dd809a0772147c0ad0be217d402e847708820a3c62885d704b6047c2058c42851f017423b85f10bea110424f828f1f5a0ae43c8879d21610a3e2f885f500ba11dc22080ad1776175c12d811f08162eca12dc4f1116d07460e886c518ca104405641dd9d1a047c81541d18dd2017423b85230be2) (ReplayFast.packedGroup 6 0x25c04c8e550f76116202fc173061e3c7a02cc2cd09b63d543128de280af08243d6829880a3144c377401186160452004c7751369000e028805d00122f7c0018031084e1ba402c84bd1e56022c2d7805700210166004805100ba2f7c06c805880a3017408080098012178c00180511ece12f406c800900b300c421386e91aa21482028c00901b23544064808b0012000c25e85af00a2015e2e28f3680a31ba40048031084e00463048524801b017c018400980ba000c008808717e6040c00486e90dd6045406c801f0e96003460880df175600c40558c23082e02e424f805700b603f2006c01f12b230a45f98031084e19dc37585f10bee21f436280b712f230641c88195024e2092004c05d17e6000c2f885f700122eac06f8089182221f43628c0b00a202b400640518bee00242f982cb03b10036018805d1846105c616805100b200d46078c3103e600343bc87f30fb211340618230810f000c02e8031084e17c42f985f7010e0474004804d009e2eac06f8c1110fa1b144bc8c3112dd021e001810700620ad402fc4270dd2149a008c00301b200447d9808b0062109c37482b500be041c293405f80ba17cc08e8009009a013c4bd8bab1862037c3628c108023000c02e8031084e17c433285f7002200245d580df182221f4362897900be022c7b384bd0ea5017e36280ad00bd00463748003003e1bac08a895900ba03645f98031084e1b742f88521024e004404387771cc20d52043c0d9000602e424f8e350206017402b805b0062021c1528c1101be2eac0558c23082e03f62178517102d021e06c8e350cee0bc446a405f8be217cc2fb8b7303b20b2c6184009806e17dc2fa80fc8007017c00180e301b62ec402e842a8007434c001805f01b6017406c8009022e0d5c5d54009a1a61b1407f8087037e000c02e805700b6016406c803102160d5c6128c0f1862308c20b8531089e3e7c41480090465042e02f80db00ba2f7c0e08ba8810f1b7437480870a9503fe06c80031aa211f402f80e301b6017406c8031084e17c42f98bab1822012405586c5022e30c48698b51007625e44b640038bc21b7437480030a9616dc063400380be01740df80ff000604062f18bde81ff178c61240038ba6038c06d805d00ae016c01885e31756304461186c5022e105c2988c310006113a064c031084e137202fc05f173a04040df808788e214f202fc05d1716017c0e08b8280bf017c5c3805d1716036406f8b930bc6021c0f786c5174a2e1436e86eb00fa05840b1853d1e6a2e5419c8733173e20045c7408781be2e4c02e8b8b0bc614c47ac8b9e80bf01745c5815b01b23ec202ec05b01b200c407080dd00ba017c5c186c5022e2e945c880ab173a105c30a8087170e07345c48103019203fc22784bf102103fe0558b9d0062109c33a8531173e13642f0847d0a363dda064c05f01c2021c5c3805b01ba2e0c02e811717221b145d280ab173a185407f8031082e012406c8b85021614c45cf847d0191042e319882681ff00c42f885f3007625b42fe8b8e810f017c07080dd03a62e0a02fc5f700ba17c443e80dd00621b742f986c5010e2ef45d685fd015a2edc08580ff177204cc02682cb00be0d1c3998bb3024a1c8458d844902762ce202fcbb9176e076c0188ba900be2e9c40c81d88267037404380ff177202b45db803100ba1b145de85f70be221f45d685fd0dba17cc5d7861502661cb45b841338d8a1c6c5de412597722ef436e85f10be61ccc5d9872116e103fe06e8087015a2edc018805d0d8a2ef42fb85f110fa2eb42fe803701b217cc23e812501fe2ebc30a896f0191049623e803101ba021c0568bb7082e01743628bbd0bee17c443e8bad0bfa00dc02d80d9009605640408259175e1854092881f086104960f980590465042e01880dd010e02b45db841700ba1b145de85f70be221f45d685fd006e016c06c84c50216012c092847d02b202042188259102e2ebc411844c824b00dc04385f700ba17c443e80dd175a02b4085804b098a2edc01886c5177a016c06c84270dd2139c0928baf04b202040a984b7174d049601884170bfa195c226410b898a03745db803100ba1b145de85fd0dba1ba42f88ba9021611f42728bb90a9614c459781e313a9042e06e8ba90062105c02e86c5177a17f402d810b177214c432b844a82170374018805d00b2036407f8baf089a185441487d71ec503fe02680c996a2434a056c4d3018d02ae26b80c6810f0734043408d8062109c50486151205021e0248037011a3a0c02e81170d8a17dc2f8887d00a20364375808709b2035c15b8873015a031c0e980fb006219d437485f317ba2f845f18beb1b9625640f984170a8e1f6c2c280ab0fb1031e2f985f51f6902b602e80870d8a074c5f840ab806200d42f885f303e617f43bc816d169d021e04680d9010e136406b4087811a012401b8e83010e03ec02b812e810f017416782b7011a02dc08b85f70be221f402c87b70fae021c1f78c371f563122043cc451f5630ca042c7b5025d01760728f290ab2023402e895918cd017607285591e5201242c3805d0062109c33a86e90a4e148440c8585068a127c02b805b006213642f0810118c6075c20b842f08be205c29587af026501760e98be4806302b4043805d010a1464018841118cd00c60ee80ad018e051c018808700ba))))) (q (q (q (ReplayFast.packedGroup 6 0x1620ddc73b03750df6380837c86a31c0476043478e7e3922193c6f90bfd0c663a48ed6862b16342a442e38d4e2032038c49700e10b5e0778356846713fc11942cf82ba057c39b42cb8e764052151c73f1bcd0a661f98dc080030514000428f806a1e1a13dc2a31f89096e1de83b9135d094e72c805084a313fc2af85228467013c025855f0e12152a0f9c8591cda220202bc1f300ad08be17f822e8463003c56d422f8e2e2682104c02f01b61dea0fdc71703c704ec2a541db81763c141a941d181aa1aec76d41018d461862069c0d316de165c50140d38b2a166c4f840b78e12381a039c023004e0602038c28101a6027a037cd1b1b2e0ae46ce406d801e03e443b8b510e5d00e634586450c1900b6007804b12e5003e7e8800f005a00e405b402d8072003c016890f12161dcc2de8906805b00e4007802d1fa23aea031c4fd0aed00f617c84df0fea423a016c039001e040401e86e500c6262447b897109a200b434888e10f060f8448e4063807a1b9401c810100c601b4268802d0d1e076c49488ed0f060f84489406d8072003c0e8893480c71a1401e86e50072003c080870b00c623f447984d1075e00b415e83d30d2223ac46882f90fa2081c41940639fa21c2c01e86e50072003c037806d00c601c40398c03185631a4316861d10be1a4447241cb9e32384201ccc1f00da00e403985cf1cc613e20dfc197030633120a9c7530d360f1a085c87f0cf900ee1f284d08073003c60f896900721dd44c14039801e307c4b4810111fa00e401e81531cc6206c4a88935128e216442587e90076243c82f810b11ca2484466909f206100ee007815312a2398c49a8c1f12d200f401c881b128e21644278ebd10961fa43498975020223f426f8fd312423c5c47240378e7e282a009c68d0d5a1b1a007c0370076003c0df86930eda1d6c39e8101007200f4720839500263b7c47788b50d4e054c40d894b128212243808e211f86245c78b88d881fb1a0c07e403b837e1dac3b6803a801f06fc3b5876d001e00ee60f817c801f00dc00781bf0076072c784403b837e39041ca868d0ea6003c01d86810bda1d6c39e810120be3c5c4748eeb114a240435385a104e6282c482403b837e1a4c484905f11b9003e0df8693006e003c49c8908806f06fc3b680131cc62492009cc1f037d003e0df876d0202003c009810105123b640df876d006e00ec67180a7183e22d2007c1fb03c6003a0fdc1bf02020f64673810b11d1078e08081bf0eda004e1708c1f11dd003e080800f127223a2007c1bf1c8201bc036807100e6003c49c831e801f09b435381bf0d1a1a0c2f6810105123b643a1873d006e003c009803d1fee029c3f18cf119de2e4c43485fd090633d435e867d06fe0a1a0dfc76b0ece040401b803b11ee3a5c01681bf0d1e1a4449888e11db20b8446480a719c6081c0f141f987b609cc69e41eb9a9a33bc0cb8da083c737344c041bb87721a142f6820703d618140dd8ef1111a1fa40f188508377128425381bb0cc507ae1dc868510ae217441088690fda222c14b84a51de1078e251829683bb1aac6bd41db8d1e1a4446b41d18d1e00b20b6c13b0175052637a8e52820304040a4876702d905260a481cb02a6398c49c806f00da04043ad81d11dd637643468f090eaa07bc1e382071e5a0f740b4876d124a252c45a84890c020ff43df41d18292072c3498957020105b60a481bf0292376447089391216081c0a4802d0d1e24c46ec88e103a224e401b803b02da3c9467241d1829224e448583951d220e5c48e41cb8b56200a0dfc03d0dca25c2066c043019905c638386410e5905b605388c88293052460f8e970201056e2238604829304040a4876d02f905263b581018292056c080893502da05c42d4907482e301bc01c803d00e614a429384f10d8105b60378039007a01cc60f85ad0a521b042934101829205c44ba816d12a206fc4c48c1f12d216242448c7d1bb2056c4c1806f006e01c403981011092213c41e8ebd039613fc4a3856d0aa23d0c2218e09119a193c86d80a71a11072e3a1807900de00e401e80730a4a15b47338717119a24843779099212a09bc0b582f706f504060a4857502d23cb40808920837f05240ad8f2e82e300ec01e868b0c1d05b60a481531312140401c803d02da167c29341538a0200e401e815282db05244b4815b0ede260a0adc149007200f40ad85010a4e161c2d285a31312233449a868518fa1b940538ea312ea1bd43a7888d105e388c2e2893c82b705244a8803d0072206c4a3815b12d205b449a88590efe223c4258c271092162449c890f0e1613f439f807918fa1b9439a8ef112ea25f44c486f91e16401c3a1868d0c5a0bdc3a984330e5905b60a48951007a00e440d815b1921058e2f68c8a82b7052401e80391036251c27e88031836161c2d485ab0dda233449a89890d0a058c3bf888f1d56243c82d839502b5058e0a490871fe6429c490415b80de01b401e807100e6163c3728c02829316f40a4812500de00e401e8073115214920a9c5a50a4d052636f83e88273351c66e818b1ae904ce7b48572824b1c141f4411d9a9240946bb410b87822e32080c16b119903fe65b8d41030a34d207ec5ed10d21f8c6d940b792723aea055c04d00961bb436f835881330134024867b0ce20b7204bc46f2119021e06b80230042) (q (ReplayFast.packedGroup 6 0x2022adce130af50b4619c83d080af2e545c48b85171e015c5c842c7858e0b4433e4131904e04c40818d2e8a77208c22744bf8206204225cc4b906a50ee637583b888371a342ad42098082082209fc13f0ac1051e0a384be870b098c30342198c920862036c47d00d90ba6350886485cf06240c28ba08497092c52a859114cd092e2cb858d14a5092622182d4834f1d2477d41a58e920e1426e86ee833719ec0ff844483331b9c375869c832b013c01584310836149a0c9c2491b1a092c6ce418d85d20b9c0404187832606340ca8d49030e34ea0cac19b032a34ba0c6c193034e06640c64193832635040cd8d528327069c6db81831b09063e0838f5b0602060208ec11d0d26063c66181a51a5d063e0c9818f1961101e79f8f8f1985086610c853a8807101c2014441804e11020a9c1530795038e07186568807100c6d343c9879206140c18cb48b6f16dc397442b8a76084c21541a7834e066c0c78d708767400c4c783b3136d06fe0df88de8e671bac37484668d2721d408e8189033e32ba071c0e501c5100e20484031b3912ce25986931b6d179e18a85e68e4301ac033856c8e1f1bdc729470d865e1cba31dc2a51fdd047631d811c8d830e3c1e6419b833606840c48d348d6b04ac747801f1c6a1af234bced30875067634b86b50342067235accd30352369234bcde11b3e067c676400582860012259c4b30d6a34040c28d848967061c0d0869687630ed41d88a10837f12cc0df818519651af6332867509851866219861903e1193e7b0838d0c9d06760ce8cf286070c0c7c845e788fe179c4ef46b782f212e21a0c57f0b5d0c5618a83410b36164c57841158dd61ba408a418d831a35da127c043049d190e1fc8dee854f0a9c436463b90ea34ec0c28cbc81ff190c07f863b207a34ba259c1bf1a610f2666381971a6501fe03f84b286cf0f245c58367170a060c5c446b5833e0624664469d80a20ca421d4697833a333a349ccdf032235da337cc29183206545f945fb82ca07d42b642b38cca19dc15942b182260e04839420f8cca19dc158410982be04241078050885710c421544738cde11cc2fd8cb103523522337c66f033a06640d08cbc8cdf3ff40cd819f196d17ee0d38f5f19bd11ce66b8f5f1a811176239845c8877057c747425584de0952215c43b0055109633487dc83e3109401540619eca07c4030424f808e17ea08ac11508550926124824f1b1d01862fb86ee806700cc2fe846b00c119ae104879d1d65198e026825901011986335827d04ee387232bc6571a32036c669459f8e16167a12fc25f04ca0ce232bc0e101ba32aa23dc47b0836025c31f8458880f101c6d3462b8d6e18aa0a5c147029517ee0208d0e81c7037c0718ca886c3199c22b84210a4d00b61b0802c8297052c09f8d62897f05040a78d2c88a317dc33286eb1c3a0ce2041c0830bf50cae19586ee80a714c402984bf08a1193e75c802a8c8703fc0ce88128c7706340c88cb081ff259407f4005857200120aac7050d5a055231bc76d13cd18ce2de89b88c3310dc01546138e6a36f2307c4fd1d4a42a218cc4e5063118362f987150fa9156e383855a82c3058407b82308c0f181c7de89b28c1734dc6b98197199518162d28e710cd23e42300cfb70a4917fe0ec80d50ba1178e0c581851a85152e2af84ff0e123db4747854b0b9642da2d5c04b009a02ea221c04d04ba02021d2c6a71f850e7e27e8ace83470e7c66c8db10346350a1cfc5ab0332110a074c39f01d1056e1d285e2805f00d4019802f19d103a617c80e90fa218b440488070e6e309c3fb835b02b517962f290368bd7376c2ed8d988bd33e147c381808bc709bc34480368baf17f4235863a8b6f0eac19a45ab8cc2353a2d0c3231c061fba2cecfd1146a1d9c3b6859d1465167e1b2872e86f309cc1ed83788b3b307c515430389320c0a2cac6ef0a42109c018458f902a212a22ac22106690e3618781730719110e6a1819d197110a617c81628487110c0ee423b8c7a3e6a062c23b08a902165fd8fa8800f0e442ae86eb061e1332002c24308521e840628005000e02122c2c4a12011115635a8f9d08aa03541f382dd050209f425c802b026e405a2bdc3db1e4d15ae24485910ae1156e32088450c561cbc396847d02ca01b22acc16b169114d638381dd0c82110c396854d0a6905be0b7879e8a9308dc3218e4c843b0efc10e454790b205ac7e7454582d637741bd453d8eea2d1228bc773168d144634487e9105e029c714450b8e7e426a284c029084b10c4212421d843a1a7413c86971fe23fd2283c36b1cad14161ec84fd0e021df2054c0e304861e4c054434188fe0c545a5400f801e0d02275c00f0ab513960078c0689bb003c33744db801e1c32181c00f0605135e0078d8089ab003c30544cd801e3bda25cc00f201912de0078e9e894b003c81944a3801e28da250c00f16a10bee00782fa892f003c3c04495801e142a249c00f1d95123e007857a890f003c7254479801e141a237c00f188d119e007850888bf003c743445b801e3442226c00f14ed112e007856a888f003c2494445801e1252219c00f091d10c60078e988857003c741440b801e3912015c00f00550206007808087eb1a9c1a843f38dc21cc21f7c6f51c610f763a2870e8773003c373830f061a09e477b4397801e11f475f4059822e) (ReplayFast.packedGroup 6 0x2d8c2d78ad50072191414c817302ee1f2c21542b981123efc2bf817b1a062b545b783a905720f341bc90610a3a3fac239437981a6190c7f08d00857302240bd8ad50afe340c5b783a90b8a2c6459b896b0ace15a40e681cf02d21a4472182f314ea404c1ea880910c6211422e8b6908920c1469382b91bc902262b385690392073c0b4873d011239046818e630b0e169428c85d10dca1abc20d80d706f23d1c2c1849716522bac50e8a61165e2a3424483a48b07383c0e8804d05d9125e38084970fe21dfc44e90bf140a29545378f0d07fa258a24bcaf1144a299c85f88931fed0de631183c681af3c5c27680d705e217a2044c08920b20c3e078904520a502261bc85d10ace15a40e781691f7e125c3c08583061e02247e284e10bce1d9c4b38a2f15fa0bb40538a7307b2341a044c4c509c2179c14c8767011213b44b383b307a1160e3b383d7166a2d2c51786590ab1125e1bc80d98ba2159c2b486910d5e1d9c276896709b603621bcc17b20a605ec18785830b8a1d1c0b4876707ae2cd44b38b171e26125c44b880506f22d248358a728cb710441fe884b06a21fa432d418d8d76063477f464d969a1d942b9903b15fd18ee1ec83f48c17398c31d45e58bc60bcc2708fee8bc7138445044c78c16178c66c818319710b363929010844717b437a8e3d14e907160df8ceb081a062e69f8cd5031635ba0c4c725210503ae0c489ee81af1a3468187431e2e022c82f82b5004a035c392864d2016088c69040d7a10640043c182af098e179204ac09501d6071416680d68e4f0c1c73446e18dc21cba361c4490c1d0c0e28087470a360c0c747444594ea0f5456a41f1888a07c2249cb4d02d62b52163c94d12d623c4710891a828f051c0a58d46854f0a9c36182c705e90e4e6e182ab860e0aaa195c6e90e7200c2155c4930725083e107832b0555165637586e90b29087e130821e8db7387c73046539a063f9a2ebc70b0fa910a623284288bab1c9c37745579ad636542ab8d5a859b0b3405d458989fa15aa299c79116dd14be37e8b36898f01dc11140d381a62bfa21bcd1b01b6335206ec14501b910a62368dc685ef03cc17b8f6681bb05446ae400581ba368c68f8dad1ac600146cd42f79d92083213ec6db0dce0d4a072ccd104fa338206fc6df0a41024e2808df90125037606f80e501ba348a06fcda301be347a13ec61519b509363b58b0684231da44ff40078192001a05ec7410851001e3ab8007049a02f20c4c76713e103c682089ef075a2a8205ec0f10f2e001c2e280bd01e206247f382110ece2cdc58c827d0cce3ada13ecdff03ba2a9a109c2130071084659a8b6f07ae37dc70085c51d6e199c0ea8dff0a62359a0c4c39d0f1502f60788797031202f4078800705ee1d9c59b80d315fe17146fc9061039e05d40bc81c90cce10dc015821114ea0f546fa8d650a6237ca108c27d04210bde59a8b6f05ee171458b42f7945e0f5c3528f131136225c40290291dc23fec0b48df915f906260788797000e02f407887410312131c59b80d315fe38fc6fc8e8514ea05a40e781c916c60f548098c7b1bea359437a88070a5e14cc3b8887902fa0bdc67b44c78ece062600385c5017a03c459a8b6f162e0f5c3528f131136225c35f880513de17542c481891b6a36c40ea8d5f0a623e4424184c68bab05a40e781cd2026390c53945899b06404c1f38a72817b03c405e456185d63fa21d9c36d0ac10ec61d990030761141e26d872c888f19341b58736887f141c749440989e613bc04042a380fa424a078c00701e209360bd844681e303c43d1416f849a175a078c79b0ba9036617986c6800f0a8c3298409000e174426280899b6e0dc41fe840f082237dc6f58de103aa075c0e783e31ff2359c6928d8501b203c40818f3f011212cc0b74409881241643298007800e1742204c2a308121e3a104cf8f0f3a0822204cc910546194c2e880071ece10243b6877319be2c2c50180a71479001e3a482790d220ee400381cf1da90a8e2c486530f26179c59a8b4b16de1c043d3826b04f209fc3b08a2f14e610fc85f8b61113617b434182a309c22c5a3d3c5e70e921e7e7dc85d08b1317543a6879f0b121db46488b0a8f2b120c2bc46538ca61e543d1c79b0f1d1e7e3b68b5c8f371db484847958f2a194c3cd876d15c51e6e32985d50ca61e541cd876d140517562ea85d91b691e563b986528f1f38042ed8db68ca7194c3c3cf031fcd194e3ca87970f1e38046db840f07fa37ac6fb83431ace194c59a8b4b16de21344f746538ece1e1c59b8aa309fa14cc17c86f70ca51e563ca8797861e2b523cac793166a2a845a58b6f05f20f5c1be816b13dd1e4e3b387918f0e164c4f8478f9fce3c0c825478b873627ba3c3c76716991e0e3488e94806700c4019828f1875110e36384ed08851e0627085ae807b2a8c56a8a7506ba1bcc01e47698ed6280a3b2caff0b222d32321caff014e28c214cc2990c8636ba3b0c68f0cf60a1426184f31c691d2e3a5876f0ed2280a3a5c9ff0eca2802321c2990c86377a124c27705fa1ac4124474588fa3eea231c03108d6118c65043838e56080a187c76715a50c3617983d085df0c34187838309990bb617682ef01010bce17882f301011a4e2428fc28caf109c37240cf8d62033c77f464987aa0dd2303c3ef0cfe0d1c446456186d6))) (q (q (ReplayFast.packedGroup 6 0x15e2074d0530f2e03a47f3411d8e8e14046fc85a31dda1adc37740e9804204740c48f0316de0084550870b1b720f2c5b0905507ae03a451741899e062dbc539817116ce1bfc15c8aa0823b0084781802102e2006c1e5811d0ece2a8c17c8aa30e1636e4396873116c64154316835b064e28c208ec74101b21d9c59b807915462da453a82f90dee1c0c3248809100e1c2c43190070e5a1cc427d862d067a185c2968df482171b742ca40f184520c1206bc7b916c502861e4818a8113056415d40219fa202240be905d01e20a5c050808905b61c8403f80211fce1d0c34685d101ae0f0c17a84e505de3c7a06bcfbf0112028414b80211fce0b6c03f80d705ea06240ac83e70bfd035e2e8874302fa0bac04583c5053603647dc876b021a2cdc56a8b4d15fe2a8c24984fd210e1bcc17c900480430a5c050808905b63efc166874901ae1a341e180210ba21abc23e856d02b2057c08e836707ea0dfc08540218d1a0b6c3908020859b0a5c050808902fa3efc166847d0ada05940af81bf19d610343b584931add0fd626c81d8859b3f9c346874305b61c841668021817e38d476485ad0042007c16c800d060713342e842cd9fce1d0c16d808b053e1e7c5b686af0ba10a5e0508089052d0b1e5178afd162e2a84539869316c10a5e3028fe68447258471e410d8df614ba050c0a101e3390406b40a181ae0284044817b070e1c8426e868d0ea61a343a182db08fa1744357810a8143073c06b868d0ea603c406b808904460b7c346839502d205f428785ad0ba21abc08682eb0ed602820c4c72100fe0e5a086c74305b601fc17a808b078a41cc2fd810d0311088e0e7822281cf1ac4073422381ae1a343a980f101ae1a34044874300fe05f42c3850f0b5a11f42b6815902ca174435786c720e241cc0c480d51c861dac59b8a310c862d3457f84fd0d1234520c4c7a5017503c636680d681b30fd422240d781123f9a050cb3715aa2d3451884fd04de1932044cfd10111024e2528dc28113024c05089f113a61c040448fbf0a9a340c3028e630b0e17444ef89bf0d5e13f4244841b0ae227ac424877f0d3e20f444e8ea7217e1d74096899f07a617fa050c0eb012703640498089014228c46818b370b0e16942d68b4d15fe13f42b5884b109e1fa43e18ebd1fee29d47968ad50926403a050c0d901261a6c3a985670ad22cdc2d285ad0ba22d3457f84fd0ad6213c75e8f1712d62b54249839b202629d41f380d6812703645b78079166e25ac0448fbf014203c451883bd0126047428e86e516c61bd416385670ad217146fc8f91059a0c0a049c0f10142022404985d109c23d9a078c0a101b22dbc03c896b01123efc14b9045154603c437b842b0446062408e442b858e2cda14bc0a101b22dbc03c8b3712d602247df8ad507520a5c08e851d0dca2d8c37a8189058f17445a684e11ca62bfa0c4c5670ad20bcc7c8818906050a5e2b385690112088c1d285d08447159c2e28df912b9028606c8b6f01123efc2c385190a36088c51883bd014203fc3728b6307de223414b845d0a321b945b185ed16de28c4343873b15fe16bc2e28b1907a212141808dd320a229d214bcb6f14620ef456a829708ba190a050c0d916de088c51883bd0a361464287858700f2028437282971b862b5214bcb6307de22343f48a310d0e09bc14b8201040e1fbc55142238a1e036403c8dc30a32161c06c8b6f00f2022456a822315aa0ea42b38569166e25ac6fc85d109262d3427e84e30ae602043bf8219111e0fbc5b1422395fe16bc3a385c50afa1b9458c8f8104462d8a06cc2c71a06036428d8f1701123efc2d6850f08550b1e04482c708bb37e464842c788ba0b1c06c80891f7e3d9c08e84730bce12cc1e8832f19f61d9c2078afd11a628ba239c5130ace17146f88f9108e60b363348671059911ce3a4869688bb0b1c06c808908ba37e43c085d088bb146c2878fbf08573d9c1b38dc2874b13b435786910bc6179430e907e858f0364044819984f23f9206cc0d91c8206642e886af08360df416383c71a061d0c0448fbf0b5a143c28d8f6707490b1e34684e71c820e5468185690b5a10ac17582c705e510ae27684e70d5e1b1c221874509b6421416340d9833217442708fbf011206642e8878101b2179c1e68f67096503660cc80d887eb411c826437d8e021bfc59841998b8a1d1c0448fbf0ad2159c6fc85010c0a0df46f88f910cd219c424c90110e4a191442a86110a4e06641818967124e22842cd84b286fb146c04486050a0237e42b385c50e8e3efc1be895d074b0d9c2eb437d8796257407f430fa0862a1215cc3db0ab620e214ccaeb1fee2982125cabd155e1624562418d9496299c125884d14c1035e06a818c811305a404489f113a6035c4d8817b0ba2277c2b485670b06267c1ec83f50b0e340c27085e681af073c0e48089053227c44e9816907ae035c1be89de85330be431189a681af15fc68180ea811305a42b4856701122cdc15c85d1169a13f414c8d031cc6161c28c8aff0ae61b94425884f01ae1fa43e18ebd14623fdc8078a750b062b5214cc089166e0ae45a684fd0392073c0b48b6f0a6615cc3bf888f053228c4778862315450a660448b3705722d3427e81690a6615cc3bf888f109e3af45b785d112d6159c2b481cd039e3efc721830f05e629d41f784e12026) (ReplayFast.packedGroup 6 0x164c38084fd0ec62adc52683d90ef90bbe3b18ac685ab1d9c16a816b0b260ea4719877120322a0216ac7670b6a0b2e3b88b5a81d700842da80eb0ece29445658ac315761aa42c9848b2166212c3bf86bf111e42441f78ad90dca199c0ee8e050fb503ae2da83a90ece03ac5328b0f165a09cc354859320320f5440489610c0e0b2c11ccb3d0f722bba075c23907521c2c075859302d60924719877f111e0e9c1f7901911fe281c53c8219089636e2075ca6b07aa158c2788f0315ea03ac54c423987522c4c52f84fd2032164c1d4880b1d7a1dfc4489087046b0fbc57487b9163903ae37b80ea84471dac56f42138a92084a0f6c4a308960da409a81ed059e059a10fc76b14fd087644a82350427112c0b841b58ec62afa0b9c771168904363b88b2481d70ea42cd8222812b08e416a809505b9035e3858f0304a63c1a067ca97019e29a2069c8871d3a222c39d84fd0b261972067c3a1057100867e88020806f13f437e84491c72183c42588630e361602010c0cf0d1a034c01b89f113a61c0439e88b7004239c47318f170ea6277c4df89950b0e1dac27e84890d1205f42b8817110961dfc4f5889d0bde1a7c85f8851133e09ac252837d1fc9034e01b89f10042034c3b58f0302f9034e01b89b1019e27c44e987010e7a00844d382f907ae410c3b5817d1c8205c41e389eb0d9a277c15c896309fa267c44c86b105d6058c7c689e8819f03ac01bc0d31cc6034c0678b37006e05cc518861f1fce14cc5b783bd021a0fbc06b410d8a662d344438e9d215204320b9c0cf16de034c03c8b37006e05cc5518ff5043a05a40bd8b63169a14cc33f86f5076a1d3c4438e9d00c642a42418b190d5e3a020b9c0d3006e09e4067861f0a663f9459b8b4d09fa2dbc1dd896b02d205cc0bb85730efe223c1f78fe70426323a069c0cf06b600dc59b80d3036a28c432182ef0d1a01e44b5874906062bfc5a68489166e13f43b28a3114ea087c7fb430384fe017c1f182c185820c0a1adc037019e2cdc06981b51462190c30282ef95fe1a240b4817b169a1d9427e8489105a3fca14cc82f095506d601b8f1701a7033c57f8b37006e00845b780d30d0a06d45188643077a0bbc5a685af09fa0a64180835b1e3e29d41708ff70f821fac4188f1d084e214c7f3435b96de28c41de864301a62bfc0b48fe106f23fcc1c0884f1a0e1f0c1fe850c85330bbc2d78b6f14620ef457f83d106f20a62177cb6f14620ef457f86850e76034c0bd85c51632121414c830120a229d41368ff70d521f8c3f48869111a2d9214cca3116de2a8c1e887132042223453a87e91fed06d6067896b006e00841c985af05323fd476783bf036a001a14cc0cf166e00dc57f8393169a2dbc1da870f1545087e6b087e2819f087c648907d019e0a5c01b40cf85de00dc067821f004241f40b4868d1a063904309858707020f2414c84e51d4202641be4299892e0a6481c835a8793340c2c3816911b6287426e837d092d0dfe26785d086fb1a347508f471b861c2c685845f1b72089c7ed42ef806e3c5c067c03700423f9c06782ef1e060c661e88e9a85df3f9c0108f0302d2033c10f8fe7006e00841e882ef0d1e0d646de837d0ece2cd44b38b4b14e6137427e90bf0c76225c2c3884706310bbe1e885af0ece259c17740cf843e00dc13c8fe51fce05a413c8749019e1d9c59a896716961c0426e8fb9162e0dfc352848b10961dfc35f889d217e3c4c53983d30991084e10986e5087200aa067c5e70ece2cd45a5863b14e60bac7f182fd0c9613e41f180ce858f122c73c90a8843f00dc0bd8605006e05ec6fc80210f0e00dc0bd85c50e7a00847f3839307a240842ae8a5b043e1d9c163439384f2408a10fc6450072087c39b437f966a2d2c5168b1686ef0f7c191435b965238dc575432789ca017c1f183271d410d66272805f07c63e4c7b0809908650d1e0bd874909ca017c1f18f81064f0b040c443199696259c3a4802102d215e42458b171f720e1c177c1b7000d04b60968f30859b3fb41ac429d891a0c6214bc3df04970c1c25283930e1624320c4c49b09320622055c3df094a370c05584948313026401540e988da39ca01bc0e91cc603a4346803700422b5414e8abd0e02092c3bf889d217e292c3b5875502fa3c0c062c0d5078d00f61008e14806f03a4010803702fa0b3459b829d09262d3427e82ef1cca16b401e8a31078e1e645b185ed0d060a5c0628b690c5e13840c4429781b229d42ac8809068e04362708b18807b39941cd8b37169a13f42498079021a1d0c1e28aa305f21bcc14b803d0f2a3e0201ecaa301b200f41bb8201100e385405e8b6285df0e6c5a68aff0eca3fcc425884f0fd21f0c75e900f202628c406a8a74859b00dc83e40d587ce0bac72180cf01aa41e417e429d8d9a03a214dc2f90de60a5e3a0865e849305ac51640c58e2a382414e862b018a11d47638456831b13f48434037873603a4010868d1a0639c47318587006e25ac59b8aff09262d3427e8ff31096213c3f487c31d7a403c8098a3114ea1c2c1f382fd05d61cc40678369046100de01080e902e20df468185871c821c2c78187310e5a36e41e383690c96092406c818d0d4e09cc14b884d16622bac59785ef0d0200da14bc2b9152909261f382eb019e09220c5c1530ead062659b8b4d09fa2c64245858111c6)) (q (ReplayFast.packedGroup 6 0xc047ef8f1f072a05dc3b3806301820fbc3b88b3d02e62d12060c59306023c7c587816909160ef2031c3011e3e05dc0b48fdf072a0f8c76784e50b2615bc03190b30efe223c1f786b10432071c3438a9f01821bc45bb8b7d0d1608ec73b83a884331ac41f184e50ade05cc2ce89770d0e08740608b7482e71a2c3728ea109e21072031c5930ade018c3bf888f05260fbc58e868b0dca1ee41d4406389fa018c7f984831f262ba2014c0cf007a00a4086c3d11d2100a601080cf04d600f43b3802902e60f8c272874909e2227c17e82eb1c863e0432283451cc21092014c3e309ca164c2b78749021a122c859884b0efe1afc44786b109e2132444f82fd05d6390c7c086510d4203441a2849d1d562aa421280290c7a1884314410d821a08d454541ed9de21c4c50b403d84d6033c01081ed0ece0b541df821902e6288c3438a6504da1aa41da848b0b261cfc01e888d153e0fbc3648b3d10d21ee43f18378807b2994245873f0079086616a859321661dfc4478323038e086411c432385aa42cc3bf888f1096164c1918a07074e0ed401c87b90dca080452c84270a210c8e16a90b30efe223c03c859304320ed41f7859d06021d241ef859f06ca3c0c38583230c7e014482b43bfa08a033a1ded0a5110d0e9e53c83b507dd0b560fc810c847308e4540429394362c9411cc6f1153d086624585930e7e1a1c54f82d50d96212c71c41ed84d6164c06780210ece07b45498b0f0432288c778888d0fd213c41bc421982e609e41da859304321c4c1f782388433122c4438e9d04320c0c2bb421980f213ec6e141ed8b26033c010821914822a2c85983b510961dfc3f4888f07de2a943b88aab007207b41008a0d0d0e0b84136829283db24440f642198b260eec37b83a72166394c3bf888f1de20ef410c84f1142d0ef61dd86f71ca613c47bc42198b2642cc3bf888f0dee0eec72983ef09e224dc58181ed8c8a08640f643a78776164c52f83a714361a1c77882e104da22343f482931fa6080458e803902190e9e08682358776164c1d3871304690e9e13c84f1110e3a7427e8ae91fe60c0e0b48fe485ab2a7c3648dd284d7033c01083030b6a09ac5ae81f905a909ae1358e9107a20e0679683e318b909ae2da8b2b14d22c445ae8701217e226c431876b16b2253c385821318d22d54316826a8607033c01083030ece16d459684f1076a2c4c1808af50b360e0413f83e31e3e05dc1d380790ee20fbc5ad8b530d161b941d4c41d1d410e9e2428953111a1ac43b88b5b043a2d5c1d0c6a106e90e065898af5090a1a142cd873b14d61aa48228a291fee09b43f187e910d222343648a9e86f329945778ff714450dd622486bf10c6132c599830486d3158c6dc87df069d0c0e01087670b6a2c4c596877116b613c454c8af50e262234431856302e22d5c2c0862d18bd09ae224861681831cfc35080c083ff09ac2b5403d8fd209b41708ff71d123bcc577803d1679025635883011e3e3f7c1f1805f04fe13947c984b7086607fc196809485df12dc44f42dd8d561c5433e841f0c4d0b2e2188dc2858f2ab41db8a3c853716ec010426ba0723fda124cd931fed06d678186230a9a14da067c021183e033a0adce091ee21084306412d94363fdc57440a5814a1e12067c0210b76033a069cb0916b62a0480c84fd01a503c61d9873081a73b1484340cf804216f401085b51b16033c06980f1168e2c9c5ae8ae30492213c75e8849107a212c431816b09fa0f9c84881b517021bf414d8aad05fe06ec51e826f06f61b540968b7f0d42056c111c4f1161504b6704812d1e2906ee13b82eb113e17e4114830516fd06d64c686b10e6a1c2c0fc8b7f09aa2ab438180bd16f103c60dd82cb15722b04352822307ce247c35887350e1607e43ed84d507962b5c82a8a110d0606d4060c4490bde13f471c8a71058e212c060826b10c603c416e42cb83761ac41658b0d128a0f5c3b58b430e6a1c2c0fc8d6909aa2a441e5906d20aa2bec51042cb86060e6c1eb884d04ab13c41f641bb96562c4416a8ac907ae3c4c44b8805129e2b24358870b03f2135454b83cb20aa2b4451340d38b6a034c3b38acb15862aec2c990b310961dfc417888f21220fbc1778ad915c21b94278842709522aca069c1bb02d61d9c1d480d3161e122c0b989490d621cd438581f91682135454983cb0bde1a8482a8a1f05f2095451140d387ce164c1d480d3091642cc425877f0d7e223c1d383ef05961dc451d8b77099240d43508b7c85971c2c0fc83cb05960d6e3228c68859741542ce40d3821a24fc2c983a90d621cd438581f9164213545458703163a1bdc17c80d307dd06ee3b385b516260b2c1f389530d621cd438581f916ae135454c83cb0d422d4c7c18a2904de06ec2788af485c71c2c26a41f986ca03ae3858e6e819f00842da80eb019e2b8c55c8a4f15922b0427e870107b21df40dac59109e22ac2067c0eb004216d40678a83168e2c9c5ae8249109e3af48489018819f033c0b581b5161a298c24582e3073607e20dac701036a0c0e124877f113a0f5c78941b594ba0e6c71040cf965629a438080cf036a0b563b58b58836b2c441cd87010af6225c4028899107a226c43183db06ea1b5c2cf85350c5a16045aa40eb804216d407582d5036a2b2c5618ae121220bbe3788e5309e22aca0dac2ef036a) (ReplayFast.packedGroup 6 0x1a8c136870b052e13541c38b030cfa120c07e40958b0e034c0748859109620bc3f486bf02c60252074ca6b16262d5c51488811fee1f9441a40d395ea2ba45828a590d52056a04cc76d017a01e434683e31d4202640d640c58d9a174c64840bd8eda174c7318175017a2a4c5438a9915120e6c0c6816b109e3af480980c5148102f63b680bd0a7a1db405e8e6302ea04b45118ac3165a05ac577848905f20eb42e98e4102e203145a08a6509be3f5c40586810efe2cf485080390d5e2c3a05ec76d017a072c05e83ad02ea398c3b680e90eea034a074c0bd0eda398c0ba83ad0ba61dd406a8118817b1db473181750ba605c406280bd1566248c56587db03e62aec27384ed01d100e601c82a11f1902f61d6810d05f2071c0b981e70d5e139c27680bd04e6151c4a980e8817b29ac47f8a7d09fa06343818849017a0b8c53c417385f20eb40f484df04e620242a386bf02e507a653581f314f9071e0868af5038e29620f3cb1314be071e27e816b038d072e3ba8ae0838f0f5409941bb8eea2aaa0dacae107aa2a020d7c6b10d1a0f0c2b041ad9e2e340c7968dc30a1e0df20d5c17b064d03160628e40833301a4033836f0b55065634c829c82eb16940c5411d9bf205e40ba870b19ee0474184843b032a18620c0cec5214505ce4408b5682e31aac20d415b8892056a0b1c8811d6228e20adc48b0b1e42a209bc27f07c60d1c1c7401583ba1904383801b17ea1cbc0b8845702ca1084183801482332d6c2c68118825b0edc5778ac3165a0be4137854482332d6c5708119147504362cb858d15e903a6385845b1a1635b404040a78536030c0748b4715262cb45118aef03da1a1c24480a705322232074c10d0536030c0ad8137025a03a408d8ef10dee221c7298e9d03d22aca096cacb16ba28a457a826f03da04b40e5415b821a2ab454c8a0d15121a2405388591ca6212c37a882f154a195c78e4137818604dc51e8b5d16161a2405384fd1a2904de06181ed111a221c3f48e9d026e079c0b48296826f28a457a803d025a3844148826d05be383c535412d8402081c01c8b5282372b8c51e811985f209bc0b5837b1d8a079a01ec03d14510436163825b07762832074ca3d0e1e285a068c0730b56060409b84b8818716642c68b5c81830084052cc1f005102560968a5e81231a242f7826d0d46092201ec0a715e900de2f786a30a1500a601085bb004216f4067802104d600a401b83e3007a02447678a3d04460e7c5a34091964e2d1c1f184f100c72ab41d684fd04fe2c2c2c8856b1096213c43187c3037628f41e8838f014e02440b48cfd07fa06b201ec029004200f4031876b03f22d0a031c0370042033c1358029007a1ac41808f1f02d20f8c13f874909fa018c24586a50af2212c1ba81f902b603a2031c3011e3e05a47ef839507c63b3c49d8a19012a15bc1f68ae70fe2196c786403d805209ac067803707c613943a48021007a2c34245810d0d4a13c444f82fd05d6390c7c084c9045218b41a28425106e398473d906910e22cfa01ec3e309ca15bc3a4803d0b2204342c384f1113e0bf47218f8112660974068849d083a128c21185650a4100f627e83e3007a122c35290a910961afc264810c807b0f8c2728749021a13c444f82fd05d6390c7c08ae7045218b41a284250ad639844258e1b163d00de014826b019e008401b803d168e2a0c27e9045014900f601e85910356164408d8591208a030c24587010e7e42fc44d84f10b0e28547448b0106d2093201ed081007a2c3453183d9018228840318689035503061ec848b1fea05a40b985750da2030201ed08109fa1c0401e80c321521df442483d307b220f43b581b514fd030e3808a5d143222143b5822906ee2c8a01ececf1fea0f4c0b48350806f00a413580cf004200f45a38a83006e1644111403789fa00dc052ca3d03fe088a01bc4f1164e2ab40618b8106ba1a4413c83ad164e42a442787c31096218c613877f109213f403c873f0ade1d247ee8fe502d202945bc803716fe18f416e40a58fee1bcc08c86fd16161a4413c882b164e1aa44c5898700f21d2434085a72172058c13a827116fe1aac16e8e470c5a12743918603082a154c2aa820506261de405281ae818742a4424883d1096218c35f84fd1316261c38c856302e22dfc38184490b020c143078efd0a7211b411580c3028a39ca01ec02904d6033c0109081007a2c3453181990b2206ae2788aec8333122c548873f075a0f640cc8a2104da1dac1708063168603f43448b3b0f722bb20ccc3d904f205cc368906d112e211c1818f6e82e725143be8d690df6084c5a1406384da122c39f80630da21b4c435906c80c7122c39f8e390efa212c3678dd2807b00a413580cf004200f42c88063023713c452b40638ade018c12a40e98ed62dea060c77f113a42fa031c48b0e0213f485f8897108e15e40b4831909fa122c38090bf112e211c2bc8169033100f6380826b09fa00a40678021007a0f44031877d07a63d841ec88fb0ed629fc2528fdd0595018e52e863b02d23a6a01ec70109fa420413c803d21521df4425884f10c61f0c28288fb147e23d447c83ad07fa1dac53f8fe5042605a453d9097035606b42c083050c1e29c408d80db048e03a201ec70109fa297485f8897108e15ac2788ae6805309ac2b780cf0042164c01e84e50052)))) (q (q (q (ReplayFast.packedGroup 6 0x16bc2e0807e817f36fc6c381851a0901d603a8d7e815f39047f3409b9b5235f204bc2cd06a5025601880811bda04f431a8033851e00cc6504091897612c40804087851e320203bc4bd12b901d66d6818519f1015638e8d891a1206146e4401f8c9e05dc0154015802a364402a8087003d015600f81cd039e06dc02a8dfd00ea00542e585b90b86173403b819903ea082c73583c71f66161406881a280ef01d402a8015003e37f42dc85cd078e3f9c71784ff0a4a398c04b81fa803f00546c8807700ea00542dc8055003e0f1c34a80fe803f005400f805502ba025200fc0150b72015458a80151b2201dc00f80ff00ea0f1a013c4ff1cc641e4099401f802a364402a8e93003e0064013801509fe01d404883c70e861d5433284d680ef00542dc805505ae005403b855f002a364400a8077015e172c07380af00ea00542dc85c3079e061c04d85ae80ef01d402a809101aa05941b780771cc602fa06ac0150276005402a8075015e024431881d90e8613fc195833c815f01d402a8e93003e03cc71a409b89fe130203ac0750136021e0e480551bfa00542e5808680eb026c0e681cf02d200542e585b90b8617346c88fe7015e0e54721807502fa1dac7318aff15aa2c645a68a750eca12140bf9018815f00542e685b91e1e3f9a04dc0150b72015434a80150276026c05780d50b96157c073c7170e5a13fc731881b08f607ea06ac0150276364404d80af01161d0c2e585b90b86173402a84ff1cc60cf40ec8345098e0354068c07501b102be00a85cb0b7217340438fe68137005438b805502ba026c3a1808b1d1d026e02a815d002a024404ac0b70036152a048c0150b7202ba043c0b70c821c2427f881b0abe422202ac137002a16e46aa8055007b172c731803c80b31a3402c4055802a04dc3468d9100aa01661e3875480ab015400a813b21a6364438b81370b9a16e434685cb0b861d0c17882eb00ea03a40a384ff0eaa044c087860b0232016404a40758eea1db40da8aab075a051202ac0150b72170c09b874308060e5402a868d0e2e36440a383c71cfa05b437683090616054c04380750232034436d809b055d01d600a813b03b201d4048408781161d0c06a84b11f0101d634685cb0b721d0c08e812b03f6398c03a80d5010d015600a8d91002a100c1ca85c3026e1d0c1e3808b053e039c09d814703b2015473e4147802a172c2dc85c30b9a04dc1e983e7028a05f43b5818b092629d456a8b1915462d342c39063091605fa0a2c7750eda2c945408aab15c22d6c0c088388273268c1c54137802a16e400a8d55026d039e1a284e101ce083209bc015015f17347f34059827609f486987170b96170c095869d00fa016405781d8818b031409c411d8e86146c230811c82671a3436386af206e13e423b8524825b176c78d846508d2371208ec53f0875046e10f8a82810b03cc04241198be61aac07e41138e2e076a086c0bd03be0012080c749207d03f638b8d91201503a61d6830e81bb150c6a540d383be052c0a381451a5103160628cbb030a34e2062c19703063332061ccad1a1a065c68d40bd829e0372057c1c9039e172c38b8d910176434c0fd900b00e6189422c40ab97aa306202cc2c9017601640fd40a79bae37dc15f8d2481433d84012409581420fdc2634091898e0fec0df40159fa20052031c40d0141017e2688ec316b22c8c58381f316f500f61518fc0802b00f401480ab002a1dcc5564015815600f40148517012a00f401480ab0122030c2e98fe70ee626345ae805f00c62a0c00a80a70d2213b41dc84e707be316c685808080c702ac01e8b5d07c6018c5938fe3014d017e04880ab007a00a43b98b5d012a030c02f8a8309c200562e98fe7164e1aa400a815b16fd017e1ac805f07a1025601e83cb005202ac04880c3075a174c7f38773131a2d7457184fd02360be40b5813307a6305c3858f830d621352048c0ab007a00a428b803d00521dcc055803d0052025458580af0b8a2c9c05e8a83072628f40488ff6817b05ec09b40af807a00a42e980951fce1714055803d15c62c2c59380af1506137c35488090d7e220471d824316fd02be055803d164e2b8c1e58b0b0d6212144c683e70e6a1c2c5bf84d511021a845bc8f8310761e3451e4095807a00a42e98fe70c3e0eb4055803d005207941e58095131a1d1c03c8587023902ae01e876d0051025624885010b462a3c6db405f87be0bba01ec0c10eda00f40dd876d007a02bc54c8a9309fa244405e80791e2e28347318a8903fe06b4520403d8eda00f402f853c81233a2c758405f8eda00f405e868d03ca174c3a18d0302e23c5c5a08a2301562cb439f85ad15de12240488a6504fe0f8c02f8a23165a252403c8f0d02d20b0201ec0bd0eda00f404a80af1a0616b478b877516b62c245408a3b09fa07fa057c5a5017a05ec7c8867b2045026603280ae812b00f405e876d0d1a0f8c0d58095035e1dd45ad8b09073e28ea04ac68d017a06ac2e981950ba100f61d680bd0eda1a340f287431a0639040b88f170b0e1b340628099012a1abc069803d10b2212c42788630f861abc2c3807907be0c1c38582971b86342c486811309aa05a41c3850f044e143433e872d0336281c51c862d0452040201eca6b145200f434482e104da0a5c0b4829481a701e457a8937160a285c52c902d0e7e) (ReplayFast.packedGroup 6 0x1ddc7a782f5039e393a039c5f30bea01bc03a807f0066157c56e80730dba1ba437586e30be217dc10785b70a360674332875902be11f41b98777001e1044048403380fe01d4037851b01122064119806f00ea00b42f985f515ba03cc03f851b01123dac24f81e100062064026803f0cca1d64018808f04f61b1408f80910042077c01940918062109c2f885f31852306461889790e9a2dca047c07500fe01bc28d8089011e03cc33b88d50eee0ffa044c3490cdd01fe03a86dd002a0cbc4bf870c80eb003403a83670392073c311801480eb01bc016847d0d7201dc0458569074901ce28d87e680df1b74398806f0dba1cc419580730dc605746fe8c5702160dac2bf802d0cee1bac3328755068213cc43781390bd101ce36e8731065601cc015832f0029016e36e872d04d20cbc362805a80e71b8c085832b0dba1cb40ae8071897a03cc450823080df03dc016835680bf05440a78c1480b711bc1e840558dd617c42fb83ab05a100f601884270dd2306a016c5e10bba0322015cbd501562e2c0c88bf2804b174c2dc80ce80233f4400080ae801705f44ad862f12bd000600581bd0016000400a801101de0c5c16b86eb0be217dc19c82a91f5e0882008c001001606dc30486dd0dd21bac37180990382119a005c01100020094005860b0cea19dc0e48367005a13aa012c011000219dc0158025054a42ac01e4025800200ac86180110cea19dc00a802509d60724016c1d3013d0096012804b0dd60d9c12f83390682055c204402b8022000407480c9005600b435c84eb016602d42d785c50cda199483c86c6805b004400080e9065500ae00880010cee0054015802d007b0754360402b83920042012c1c90049004600a802b065e004401e8001001a1b7472881cf06ce014e15286b8807b00ac000866d0cca0cc4363402f80d601a4256402d8cee1994157833306cd00ae000800b0bee1b740088e510be63d42012c031084e199433a84c31be2009418a8c288023000400a800b00220cbc86180790be23f9c5af808b08c200c421386c512f21ae407685fd159900961738c05033e2e22008c00100161bac00a90c3067201e401884270be21b147f384610a36104c0be81e512f22d7a005c399000100160028c1502862f7a002c141029a2f9a000c0e7004a00540738001036e00147d7800b01ea0bd480f803d0799002e00080050b86172c0e181b701ce0054304809901ee3efc013802d001500160008695000a182400040058002070c0de80151cb61c5436f80bb000a0bfc7d78099036e039c008833903ee380c10a86b10d1600ac07f867d099a06242e8402b8d16005410a80010386070404c8ecd050200ac766867b0d621b1c4419064805b1b7c1a78525096a16ba000c0e7000200963a18e2a80170f34360830108f10006000822f002900163888e5a800300040128fd103a6075c7f3860507ea1742000c0010276009407380051cc60f347888fe6800b3f44010800103aa012c01280e7002a3f9c32983c10ea218142e884c50d5e40bc0448005065e0ca419981270252147c28a86ef069a002c06580711fb60b4c0f8802b08a60bb2005c0bf013617ac2ed8151048a336468e800b041100167f386050ba21abc817802103aa131c06586af0096005417f8135099e13b4273867d005a0204176900104c60ce2000c001004a07640738e6300bd000601281d907d6005411780e7004a076402f8605002a1a343a9831100421744357902f00e6014c19783330252147c01786af098a133c26984ed09ce001415386c50cc608fc02a80bd0bb610a402d8dab086e00046ae405b849e1c7c1af87fb0ffa1ffc3d787cf1d52155c02d80db0146090468b405b998632fc08182e480ab043c03a805502860b941af81030ff6344c6668d7501c210b2002c24f005e1abc2628443021a00142ed819300b636ac66a8d1b00de1194335405b8bb6038c38f812d0a9e1e243d0840710b50016002840f00e9014e35784c501a603142ed8d5719fe133c26984ed00fe1e842038f8f00b6038c6618cdb054e1b14081825901ca014a03fc7a90f6604fc09885311a8901ce073802503b2017c34686050ea6146c16d807f01ce00940ec805f0d1a1744357902f099e0aec15381650389017e1e683e51fcd009600a8025065e0ca402f81cf1cf9017e0128107002a0ca403985c700be0f0468185150ea21bbc3af907280bf01cc2e785c7039e0054012832901ce0f3402f851506821bbc3af809080bf0f34010805f05b21ab4728868f0dbe0404257852080bf1dcc3ba805f168501ce00a8025020e3f9c1e086530afe1d442e886af20e500967e880e71fce00947318fe0804b04442bf80151fce0f0401287510392073c03982ff01fa046438b86b1012d01ce7f38e6302223f9c3a88015078215fc2e886af20e603ec80586df013a035401281c9039a073c07380c300e61492065c76d0eea06d2039c3c100e6139c2768e1701963dec1b185e881970ce40b3821b1f0d030e28c807f0d5e131400a8311099e0aec33e813d02ca0a1c19c82b70cc21b1407180c307ee10340f540c38186032c3d087a90f6604840978d2a8223039c3298d03057a0f32087ccc11ac606146ac40ff8cf2096416281fd0c1a08f2074c5410111039e7e88015078a3f9a06ac6e7022241ca068c66d0cca1b1c25e90710656)) (q (ReplayFast.packedGroup 6 0x47c24f804b0006013c0d081df0002021a00bc065009e013400b80310be6014c05c8597094e2e445ce86151185009e002804b0006003c017804f009a0064018842717e232840a08027093e1af408f828e804f0014007802d0dc6006408587210a5600340178065002e00c405c8ba500ea129c456400d801e00bc02784630096000c026803f003200c401a8bef18a2327c6538141048e105c30a853b0ef5001600c8031084e015435e80f3005611f424f802d001e17cc2fa804300b630b4235800d02be0b64040852b000a13847da8c23082e10bc40b8823089e30c412b8663004d001601580190062109c02a847d0d7a03cc006815f010208fc007802d00860b6402d8c2d08d6127c01a85f10be617d4037881d086a207c3f08639008a22ec2708fb5184630c42a084170816000c0028646808b00b400780008087015400c8031084e017401686bd001a206402185d900ae011202ec05d0bb2010a02ec0190062109c02a86bd005a00ac0068819001e0b6402d80190a56017417d8c09181a15045f8405b801e00ac1338398801b00640064055803200b4021805b001a003c018806100be2e2c253807100a9017e00c802d0086016c00680610bb2017a03ac00f0342067c03a405f805a003c018805f008a129c0d0807580022e5a038c1a90002306202dc043005a0064006805b185a006417d803100c22e9425385d9137d018600c88191ece37c404585e680b7003c0158019001a00b416c8043008241e423085bf0bcd010e015802d0032003c0188035084e30a402e800d02be016c653846b00c21af423e82d901e620642958081180a08fc2a08bef0086050473f84be80c30064015800d00b600b400782d908fa0064007866d0cca40442e4865280bf003c0be85f10be62bdc3178af880b7006400785f10be6099c2408f7f1231015e00c800f00020d2202ac31b001e2712029c00f0be217cc497892d0c5e24aa015c0c9003317740158099003100ae00c806700ca01ac00785dd0056014c2b685ad0b9640da029c019001e00ac2ee86650eaa0004029402b8bba015400c801712b200aa02ac019001e232c463876f116d00ae2ee801900ce0194034806b001e19dc3758001005604e402340538246003c017804f009617c42f988b1118e22f4461862f0161011e2bf85e8808b003c48a4041801e261200cc5dd0032015201ec0f900b5006600c85dd007a03d4145403d8032430c2ee800f000201140188035084e17c402980410a3602b4023803d082605f44f9897900ba176c652816f1879014e00c805700a61b7404590c30dd21bac02f8339034a0f1a02fc01901f20cac02dc47d0941014e02b801900a6177400786dd0dd21bac371832b0b5a1d14074846680af006402980f92186177402286dd0dd21bac02b805b068213bc19584a1034a017a02dc031084e19dc37583d10d82097c02d845080af00642ee804501f202b486182eb05e2041402b83410392073424f84ef0006025202bc0450032430c2ee800f00020bac082805321a20bc414480ad08c600f4018803506560e5c09e815902ca000c08a805701061e1202ac6650eaa003c7e88fe6808b1b1400cc01900c2177430440278cee19941568031084e17c402240198bba0cac00c8061001e3ab407b85cb004d006619580550bba003c23e833f0b9606dc03b801880ab437402a832b001e17c42f984811efe0ffa02ad0dd001e0cac24084ad04c617742f985f11efe003c33b866500aa3f9c06882ae80c3003c1cc405f86720f3a02dc2650dba1ba437586e306863ccc233404184ca3d02019c76b0ece27fa007c00f1f7e003c37180330bbe042a019c0330132003a019c00f1f7e00ca00cc6dd0dc60062019cdcf001e1b740b08730803307040de8732801f30bc030800f003200cc36e866502ca1d540368071116e1dcc465400f803200c421386dd0dc6017c030800f02be010435e80f90d8a0a9438686b480830184007801902be017c2af83950dba17c4332875300e21b14036872f18ae37c402d804080e3158c00c406f8be217dc154806e80c319b433280610d8d01be199822480c30e0c00c405f8032146c007c6dd001e0c74007820280b719b43b68f7500f101064a1896712b625340a48926801f006439585f30bea157c56e846308fa01840b2800f12aa00cc36e85f1008201b402588c3117a000c6e5808d019a2f6a020c0190e56437200cc019205500f6020811705850066371810b0656006462b8777007a00cc15a8dcf0cca1b143aa805b0832017c4738c1880bf101403a405b856641648708994808b302c4bc822d0b390066195815d10de003c3bb86dd0e5a1b14019803d00e2006402286650eaa0acc33b86eb00dd00660ae832f0256006403887770dba19dc332872d0d8a08c415784ed00b639c41e38f1100fd01160188035190a2fe402f8b97186631646228469051a011405440618062109c36e86e90dc617c4130832d00c101fe37480c703f6174203ac5db190901ce1f285d0807b1b74398803d02ba00cc36e85f30e5a18b413484e909e2128c4618123116222bc43088ac80e3373c0ae86e300e2042a037c3910761017e60c814f1909011e02f81b9184901060238041176d00ce0378fbf00de01d403f8033005600c421386750cca146c261815f0dba19dc03986c500da03e43978069002e) (ReplayFast.packedGroup 6 0xe1c34680390a5600dc358802f0906016c2688ec313f2173c1d089cc80b71a340178c1f0d9a0dfa01bc00b0d9a307c03782bd133628042e8826d02e213844fe80371391014683b803987d601741ef8d031c82002c3a183c71e06143c028400b983e0234010876d011a1b347e88c1f001617440388fd10d9a279c00589dd183e008402d8f171e1e26e40b884e105f227f44e487030bde1b640f986f913a227dc357803880e3023460f807080b73f4460f805a80e3417c04e400b983e417c00a80210b9a01e42af8c1d0b5a01c437681fb0b9601c4376874300163552039c76d137101c62e6807080b7023402d4071a0be1d0c013801500b9019e19083f280cb0c4401d828900b100de344803680bb307c02dc0790041014e60f877500e20082027c77513c501362e98074807b0c840134033891611242c78f56801f02a42d74005800a0db47738301066a411403d82cf0c8a08847b081cf0ab900160028447001e1c24026400f80ce0c0401e804708ee139c372803300ca3f7c09c904505ea0a0c0078454807b0c0427680f90066019400783350272411433982831f1a0882019c5d100e61342007c3010e92014c8008138800b0c043a483df1d9e382c777800f0cf60a140bd803d02be00cc28e800500b6013c39286e520021ca402e404f88fa3e5a01ec3df1c1619cc7b08ecf08fa0c0419b833b02ca00f4130806704423e342b6853f009d002e38480b7004e157c23d800b1dd10136180804d027100ae015873680bb057c6fd80a1031e0172042c5d3014900ae00d84f109ee13d42ee802a809703ac2b18587003613c427b84f5005700ac3458db91ef6012c1a7402b810602140ae802b010e110406f40298ece2722003c0ab1bf2124428080a90b8e13c473180290b862a3c0bd83cd000d00a68308e63087a171c05485c500521d2c01040ab815213c40108d03074502a62d685a3015202ac4f240a98b5200842d680ab01521dd44ff40a9815216b40558a030e0a02b404a89990e7e161c2e789cf091642a442587b913ea0fa4744806e815b16b405580a90b9a280a055c5a9013d02a62d480a2813b0274010405f813a008402f8c1f135902767e8809c81471db4010405f9fa2017a04fc773004102763b689ae80531c2c3a380570abe0d84014409b8e163c0c2d0805782be015a03ac5bd00e902662b38569008d00960128010804301d44f88767004101e603c8400804300844f74095812a3f444ee40958c361db460f89d2801f0e34007409185d609dc833408f9c820f0400a808f0117307c045408f87be02240498c1f057a0f0400a84010041022e3b68020810b148c281852880fb022c03e808480ef023c525877500ed023e04885d3011d024604885cd14a102463b580778122292c52680770eda2942048c5d30b72023e067806e80ef01dc2e78a4480ef01dc2de8a4a80ef01dc2e38a491cc605c452187db03e6173452340778ee6293a014c70b005237e4185830902f201da046d05f0029005e38480b709fe35540058250801f003c00b403d801e00f2045c00f01e1022600782aa810f003c21f4085801e141a041c00f0765001e00780068103003c179407f801e0c3203bc00f0c3101b600784d480d7003c0364069801e136a033c00f09450196007848e809f003c243404d801e11e2025c00f1cad011e040800f808e012c007801080970034023400f802a1c2c007404991363c4a007c04d0096003a023c04700ee39044654047808e0fac46781b1008e0f9c03783eb119e0124455839500ce0194027804d009601a4035870b03ba230c37f808306aa0bfc03f4083808e0fac467804f03ba230c37f83e700de0124455839500ce0194034806b06ca01fe15c831e80930f7c023400f86ca003a023c0830092019c032806900d6011c32a907a809301dc465806700ca012460f81ee809341ec0b4817b1166020c2c3807f118e012426888ce8093021c4578f6f0efe227402487011b2222c2024c04d009242fc76e88a280ff021403f4087809a07442e5806f0c7622c2042c6b30b7a17342e788c3116e22c445787030aa21b0a041c0771a06232a03fc76b119d01de03b85bd0ee622da03cc76d20f900d617f8034804300842e689f120fa398c27f87430e12157c6aa80b70016206c2e5847b03c501de3b388ce806b13fc01a40758b9a0082038c3110029009e38484ff004d01be7e88888801b00540128f4700190186280874700a1017e3b389ae80bb430419a40038006021202dc00301b9015e001825280ab000c06b405380061752028c0030bad011600182f68087000c0d3404180060ac201fc003021100d600183dc8067000c0284031800633da017c0031d4100b60018fb88057000c7474029800621ea013c0030ddd008e4cd8ef1135d007e1c28338803b0e248544019842200cc1a540179ec2007a007c2ff06a900362e985b90051002e001815d064a1752002c023003a1422001c005005a02640014005800a00ac01680030cda1994363847d1f5e1132002c02d0056000c0208d50800700640078031084e17c42f985f7005a0014034804d009e00bc0018c29186230b44af896f103a0884045897b0b32230a001c005001e17c42f98027000622f4463862f1185000e002804d001e00bc0188427003200b4371810b0e4214ac00680270be617c400580170d7a))) (q (q (ReplayFast.packedGroup 5 0x1dcc06085b901b1000e00a8e4305d606cc6ce8d9f18260cb4001404982f6007c00a85c7009201840054073857a002a035c76d018100d6035807707b200d2024c5d300910196385835a809316c40604005876a001400c85bd00c900161da8049075e017c1ca800480cb0ed404f4049876a007a008c011006300c4010401f803e16f4024401f80321c2c00f40518c8a27da024c02100621c1400f402980423f44014401f9fa2007c023c02100531dcc014401380260d946aa40298eda00f200fc5bb06b616e404a84f10096011c00f89c1008226ec33f86f5073a1d3c4438e9d215226f42d98028803f0d6c2dc8095008e01940218485003e17b4340804900de01442de803c80a3121435283d71e26226c7fd805105fa18b432082e9008901263a082730d520f542de8851009200f2032c7670b7a0d6c4fb85bd0ece011c1ce85b9012a1bd472985b513cd011e03280210c661d9c02340658ee6011a003c00700c900c63b9877500ad000e358869104ee000c048400f93ce00c43b98b4d0b720302003c0210b16001a004c009001d0066004801880e3002408d406b8012305a033c00900fd019600485e680c700247d3405d801211fa02dc009071d016600483cc80af00244ff405380122792028c0091331013e00489da808f00244db4045801227ea021c009139d010600489c6807b00245014039801229ca01bc009150500d60048ae2806300245ae402780120f4200fc00913e9004e7818013042e0bfc018809909da3f442e840139e060d9417f83390e16006c02b400b9fce002660f800b0d1a002400087548017009c01a801f0e0a01f4009806b001604947ff40138e8600240058035003e1ab40228155004e1c1403e8e411a06146c366868d09a2010400981bf0e56018a00fc027006a00dc3668c1f003e174201bc7090abe01f201ac0271c82307c01a8fd10d9a13b42e840358e8600f46aa401f9c82002c01a84e1003d00d634684e70d5e340c041804700d21cdc36386e10a36097a00fc36d0ad204a40338737003e1802013c015001300dc013800b00122642013c035004e017c0298009006e01944ec40378b9a00d6045800913ba00d44dc802700be014c01b8a00806b009c005837100b1009e01a808b0e8600244ee8c1f00420bfc0138078806b002401a8094806f1c2427f8e410086023a004cc1f00421b3400486370d9a002401c8c1f0042134402740098012307c01080391df201e2004c00906e200e40058e41078e002c3a1802f8b3e191404d4009983e00bc0108009005e307c010803909a201ca017c0511a06017c0298e41011e161c27e8c1f004205a42b9884b0eda) (ReplayFast.packedGroup 4 0x1c0048f611bee008c18380251d2206dc0e681c91b6e029c1a9809707f208dc10582f51bc1003e013805f1336027c00c802f001e007403289f6803b22343f4801f1fa60092005c01f1cea007c015803b13ba09e4348830707263f9438583df13ce05a462d803313fa3b4404080210c5a01a427689d1003a012c0054021986a00844e8403383ba21142388066805f012c00c402ba08a0054018804d00310096748802b007600943b9876714ea16e4042806e805701cc01285bd20921d9c012c025005600cc268802e806700941f2802f806e01ac037402b857a01c2012c5cd006e16e43b6803880470f84183806280431a84019400f804600f2005c58b0b260082001c00f0016000c006824b003d003e0058003001e1ac4012870b00da006c00f80150026026a012c27f0702016a007c0030016134414b8024801700442de800d0031000e024816900063f44005802f008e16e402584f1006a003c01e89dd139213f424485770efe158c447802b07de014201ac4f1009616e43b383d900a6013c020806f0fe2122439a827f0d62212c02283a109d2010a017c003003d009601a877301b1002e7e880190007000c15e84d10049000e00a80030e923b3c006802f0015000e00a83fb07ee0ff4030800300b20034005801b05fe316c02a4061806a)) (q (ReplayFast.packedGroup 3 0x1600a80051e0e00340084005801a001400d8010800b004400a870b1e0200fc7814003803e0014004803d01460024005874907be0064001800680170014004803d0006009c01485b500a6002c02780251d361dac0b48057009618ea005c5b900510026026801f007600c2001c01f000a000c2e3803d014616d4001c0050056000c01d803c8007000c2dd80a280070014029875b0012010c05185b9009e1c0427e877d07a60fc4001400984f200ac3a485870096017401680170ba100163b3809f009a006400f8005208a1d241ef800780ca026a002c005001616e404f4005800a007c013800f009a171c38883e50076) (ReplayFast.packedGroup 1 0x3001a001c1ef8015000a00041b28727012607240444007800a005402c80130021))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27671 : (runProg 6 (evenMask 217) (s27671,get4 s27671 0) p27671).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h91 h96 h104 h106 h111 h120 h122
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27671 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3586,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,(R Z4902 u78 78),Z864,Z864⟩,⟨(R u32 Z1618 32),Z6274,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2581,Z7759,Z2581,Z2581⟩⟩,⟨⟨(R u68 Z174 68),Z3861,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1065 117),Z5311,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1864 68),Z6542,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2759 53)⟩,⟨⟨(R u1 Z396 1),Z4258,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1268 121),Z5696,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6844,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u57 Z3011 57)⟩,⟨⟨(R Z650 u78 78),Z4722,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1476,Z5872,Z1476,Z1476⟩,⟨(R u111 Z2334 111),Z7349,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3641,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z913,Z5163,Z913,Z913⟩,⟨(R u65 Z1700 65),Z6318,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2648⟩,⟨⟨Z228,(R Z3982 u78 78),Z228,Z228⟩,⟨Z1113,Z5401,Z1113,Z1113⟩,⟨Z1929,Z6646,Z1929,Z1929⟩,(R u53 Z2818 53)⟩,⟨⟨(R Z464 u42 42),Z4418,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1315,Z5746,Z1315,Z1315⟩,⟨(R (R u106 Z2183 106) u122 122),Z6950,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,Z3072⟩,⟨⟨Z668,(R Z4782 u78 78),Z668,Z668⟩,⟨Z1506,Z6014,Z1506,Z1506⟩,⟨Z2377,Z7425,Z2377,Z2377⟩,Z3385⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3727,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z973 4),Z5207,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1761,Z6402,Z1761,Z1761⟩,(R u120 Z2697 120)⟩,⟨⟨Z281,(R Z4031 u78 78),Z281,Z281⟩,⟨Z1151,Z5557,Z1151,Z1151⟩,⟨Z1968,Z6759,Z1968,Z1968⟩,(R u120 (R u104 Z2897 104) 120)⟩,⟨⟨(R u4 Z551 4),Z4594,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1372 91),Z5810,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u111 Z2222 111),Z7072,(R u111 Z2222 111),(R u111 Z2222 111)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R Z4843 u78 78),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1533,Z6106,Z1533,Z1533⟩,⟨(R u111 Z2439 111),Z7457,(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3456⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3787,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1010 68),Z5278,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1818,Z6462,Z1818,Z1818⟩,(R u53 Z2735 53)⟩,⟨⟨(R u4 Z345 4),Z4182,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 Z1184 32),Z5585,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z6791,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u68 Z589 68),Z4662,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1422 91),Z5841,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u106 Z2272 106),Z7193,(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u32 Z772 32),(R Z4877 u78 78),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u91 Z1592 91),Z6178,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u111 (R u104 Z2485 104) 111),Z7648,(R u111 (R u104 Z2485 104) 111),(R u111 (R u104 Z2485 104) 111)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3594,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z885,Z5074,Z885,Z885⟩,⟨(R u64 (R u32 Z1622 32) 64),Z6286,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,Z2605⟩,⟨⟨(R u1 Z186 1),Z3875,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1076,Z5362,Z1076,Z1076⟩,⟨(R u53 Z1879 53),Z6562,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2763 53)⟩,⟨⟨(R u65 Z421 65),Z4290,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5706,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2125 121),Z6876,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3028 121)⟩,⟨⟨Z656,Z4730,Z656,Z656⟩,⟨Z1487,Z5966,Z1487,Z1487⟩,⟨Z2350,Z7390,Z2350,Z2350⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3649,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,Z5171,Z917,Z917⟩,⟨Z1715,Z6334,Z1715,Z1715⟩,Z2661⟩,⟨⟨Z249,(R Z3994 u78 78),Z249,Z249⟩,⟨Z1119,Z5411,Z1119,Z1119⟩,⟨(R Z1945 u40 40),Z6716,(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u53 Z2822 53)⟩,⟨⟨(R u106 Z482 106),Z4490,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1320,Z5789,Z1320,Z1320⟩,⟨(R (R u106 Z2188 106) u122 122),Z7038,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,Z3088⟩,⟨⟨Z672,(R Z4793 u78 78),Z672,Z672⟩,⟨Z1510,Z6034,Z1510,Z1510⟩,⟨(R u106 Z2385 106),Z7435,(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3415⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3737,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z982 4),Z5227,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1782,Z6414,Z1782,Z1782⟩,Z2707⟩,⟨⟨Z304,(R Z4042 u78 78),Z304,Z304⟩,⟨Z1158,Z5564,Z1158,Z1158⟩,⟨(R (R Z2001 u40 40) u47 47),Z6769,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u4 Z560 4),Z4620,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1377 91),Z5820,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u111 Z2233 111),Z7078,(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R Z4848 u78 78),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨(R Z1548 u96 96),Z6122,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u111 Z2444 111),Z7481,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3472⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3801,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1016 68),Z5290,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1833 4),Z6480,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2740 117)⟩,⟨⟨(R u68 Z365 68),Z4190,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1211,Z5662,Z1211,Z1211⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6798,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,(R u121 Z2942 121)⟩,⟨⟨Z599,Z4670,Z599,Z599⟩,⟨(R u91 Z1430 91),Z5846,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u106 Z2284 106),Z7255,(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R u64 Z3270 64)⟩,⟨⟨(R u32 Z778 32),(R Z4883 u78 78),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u91 Z1597 91),Z6202,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u104 Z2498 104),Z7689,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z895,Z5113,Z895,Z895⟩,⟨(R u64 (R u32 Z1626 32) 64),Z6302,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,Z2613⟩,⟨⟨(R u65 Z207 65),Z3879,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1097,Z5388,Z1097,Z1097⟩,⟨(R u117 Z1905 117),Z6588,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u120 (R u117 Z2783 117) 120)⟩,⟨⟨(R u65 Z430 65),Z4312,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1288,Z5730,Z1288,Z1288⟩,⟨(R u106 Z2164 106),Z6917,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z660,(R Z4759 u78 78),Z660,Z660⟩,⟨Z1498,Z5978,Z1498,Z1498⟩,⟨Z2357,Z7401,Z2357,Z2357⟩,Z3372⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3677,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z940,Z5177,Z940,Z940⟩,⟨(R Z1736 u42 42),Z6358,(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2669⟩,⟨⟨Z254,(R Z4016 u78 78),Z254,Z254⟩,⟨Z1126,Z5530,Z1126,Z1126⟩,⟨(R u104 Z1952 104),Z6733,(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u120 (R u117 Z2836 117) 120)⟩,⟨⟨(R Z515 u15 15),Z4506,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1328,Z5797,Z1328,Z1328⟩,⟨Z2198,Z7056,Z2198,Z2198⟩,(R (R Z3101 u122 122) u128 128)⟩,⟨⟨(R u79 Z732 79),(R Z4819 u78 78),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u32 Z1514 32),Z6054,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u111 Z2428 111),Z7444,(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3424⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3749,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u4 Z989 4),Z5234,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1790,Z6434,Z1790,Z1790⟩,(R u53 Z2721 53)⟩,⟨⟨(R u79 Z321 79),Z4122,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1164,Z5569,Z1164,Z1164⟩,⟨(R u104 Z2007 104),Z6780,(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u4 Z566 4),Z4646,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1389 91),Z5826,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2248,Z7129,Z2248,Z2248⟩,Z3204⟩,⟨⟨(R u79 Z748 79),(R Z4858 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6138,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u111 Z2448 111),Z7505,(R u111 Z2448 111),(R u111 Z2448 111)⟩,Z3491⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3809,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u53 Z1036 53),Z5295,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u104 (R u68 Z1851 68) 104),Z6498,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,(R u117 Z2744 117)⟩,⟨⟨(R u68 Z372 68),Z4228,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u120 Z1221 120),Z5680,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6821,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z621 u15 15),Z4686,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1447,Z5854,Z1447,Z1447⟩,⟨(R Z2316 u47 47),Z7297,(R Z2316 u47 47),(R Z2316 u47 47)⟩,(R u64 (R u32 Z3277 32) 64)⟩,⟨⟨Z811,(R Z4888 u78 78),Z811,Z811⟩,⟨(R u64 (R u32 Z1610 32) 64),Z6226,(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7733,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z903,Z5146,Z903,Z903⟩,⟨(R u1 Z1677 1),Z6310,(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z2635⟩,⟨⟨(R u65 Z214 65),Z3883,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1102,Z5396,Z1102,Z1102⟩,⟨(R u117 Z1914 117),Z6614,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2787 117)⟩,⟨⟨Z446,Z4395,Z446,Z446⟩,⟨Z1302,Z5737,Z1302,Z1302⟩,⟨(R u106 Z2173 106),Z6934,(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z3052⟩,⟨⟨Z664,(R Z4766 u78 78),Z664,Z664⟩,⟨(R u32 Z1502 32),Z5994,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2364,Z7414,Z2364,Z2364⟩,Z3378⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3684,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u91 Z954 91),Z5186,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1744,Z6370,Z1744,Z1744⟩,(R Z2689 u56 56)⟩,⟨⟨(R Z276 u78 78),(R Z4026 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1135,Z5540,Z1135,Z1135⟩,⟨(R u104 Z1963 104),Z6739,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u117 Z2847 117)⟩,⟨⟨(R u91 Z535 91),Z4546,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R Z1338 u122 122),Z5804,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2215 u47 47),Z7063,(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3105⟩,⟨⟨(R u79 Z736 79),(R Z4825 u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1518,Z6082,Z1518,Z1518⟩,⟨(R u111 (R u79 Z2434 79) 111),Z7451,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,Z3430⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3778,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1002 68),Z5257,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1814,Z6454,Z1814,Z1814⟩,(R u53 Z2728 53)⟩,⟨⟨Z334,Z4162,Z334,Z334⟩,⟨Z1179,Z5576,Z1179,Z1179⟩,⟨(R u111 (R u104 Z2012 104) 111),Z6784,(R u111 (R u104 Z2012 104) 111),(R u111 (R u104 Z2012 104) 111)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u68 Z581 68),Z4651,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1393 91),Z5835,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2266 u42 42),Z7183,(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u79 Z752 79),(R Z4873 u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u32 Z1562 32),Z6156,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u64 Z2470 64),Z7597,(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3500⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3837,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1058 117),Z5302,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1859 68),Z6526,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2750 117)⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z4247,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨(R u57 Z1242 57),Z5688,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u104 Z2078 104),Z6834,(R u104 Z2078 104),(R u104 Z2078 104)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u79 Z640 79),Z4702,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1471,Z5862,Z1471,Z1471⟩,⟨(R Z2321 u47 47),Z7332,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3319⟩,⟨⟨(R u65 Z843 65),(R Z4895 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1614 32),Z6254,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2560,Z7739,Z2560,Z2560⟩,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3589,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z873,(R Z4903 u78 78),Z873,Z873⟩,⟨(R u64 (R u32 Z1619 32) 64),Z6276,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨Z2582,Z7761,Z2582,Z2582⟩⟩,⟨⟨Z175,Z3866,Z175,Z175⟩,⟨(R u117 Z1067 117),Z5312,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1871,Z6544,Z1871,Z1871⟩,(R u53 Z2760 53)⟩,⟨⟨(R u1 Z398 1),Z4260,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),Z5697,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6846,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u57 Z3013 57)⟩,⟨⟨Z653,Z4726,Z653,Z653⟩,⟨Z1478,Z5954,Z1478,Z1478⟩,⟨(R u111 Z2336 111),Z7353,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z914,Z5164,Z914,Z914⟩,⟨(R u65 Z1703 65),Z6322,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2649⟩,⟨⟨Z242,(R Z3984 u78 78),Z242,Z242⟩,⟨Z1114,Z5402,Z1114,Z1114⟩,⟨Z1931,Z6674,Z1931,Z1931⟩,(R u53 Z2819 53)⟩,⟨⟨(R Z465 u42 42),Z4420,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨Z1316,Z5750,Z1316,Z1316⟩,⟨(R (R u106 Z2185 106) u122 122),Z6977,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,Z3076⟩,⟨⟨Z669,(R Z4783 u78 78),Z669,Z669⟩,⟨Z1507,Z6016,Z1507,Z1507⟩,⟨(R u106 Z2379 106),Z7429,(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3388⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3729,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z976 4),Z5223,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1765,Z6406,Z1765,Z1765⟩,(R u120 Z2699 120)⟩,⟨⟨Z291,(R Z4032 u78 78),Z291,Z291⟩,⟨Z1153,Z5558,Z1153,Z1153⟩,⟨Z1975,Z6764,Z1975,Z1975⟩,(R u120 (R u104 Z2901 104) 120)⟩,⟨⟨(R u4 Z554 4),Z4596,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1373 91),Z5814,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2223,Z7073,Z2223,Z2223⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R Z4844 u78 78),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨Z1535,Z6110,Z1535,Z1535⟩,⟨(R u111 (R u79 Z2440 79) 111),Z7459,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,Z3458⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3789,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u68 Z1012 68),Z5283,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1822 4),Z6466,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2736 53)⟩,⟨⟨(R u4 Z346 4),Z4184,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 Z1187 32),Z5586,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u104 Z2060 104),Z6794,(R u104 Z2060 104),(R u104 Z2060 104)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u68 Z590 68),Z4664,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1423 91),Z5842,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u106 Z2280 106),Z7197,(R u106 Z2280 106),(R u106 Z2280 106)⟩,(R u64 Z3265 64)⟩,⟨⟨Z773,(R Z4880 u78 78),Z773,Z773⟩,⟨(R u79 Z1593 79),Z6182,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u111 (R u104 Z2489 104) 111),Z7652,(R u111 (R u104 Z2489 104) 111),(R u111 (R u104 Z2489 104) 111)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3595,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z887,Z5081,Z887,Z887⟩,⟨(R u32 Z1623 32),Z6294,(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R Z2607 u122 122)⟩,⟨⟨(R u1 Z188 1),Z3876,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1087,Z5372,Z1087,Z1087⟩,⟨(R u53 Z1885 53),Z6564,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u120 (R u117 Z2780 117) 120)⟩,⟨⟨(R u65 Z422 65),Z4306,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5707,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 Z2126 121),Z6886,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z657,Z4731,Z657,Z657⟩,⟨Z1495,Z5970,Z1495,Z1495⟩,⟨Z2351,Z7398,Z2351,Z2351⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z924,Z5172,Z924,Z924⟩,⟨Z1718,Z6336,Z1718,Z1718⟩,Z2665⟩,⟨⟨Z250,(R Z3996 u78 78),Z250,Z250⟩,⟨Z1123,Z5416,Z1123,Z1123⟩,⟨(R Z1948 u40 40),Z6719,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u120 (R u117 Z2833 117) 120)⟩,⟨⟨(R Z487 u78 78),Z4492,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1322,Z5794,Z1322,Z1322⟩,⟨Z2189,Z7042,Z2189,Z2189⟩,Z3098⟩,⟨⟨Z675,(R Z4796 u78 78),Z675,Z675⟩,⟨(R u32 Z1511 32),Z6042,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u106 Z2386 106),Z7437,(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3417⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3738,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z984 4),Z5228,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1787,Z6418,Z1787,Z1787⟩,(R u120 Z2709 120)⟩,⟨⟨(R Z306 u15 15),(R Z4044 u78 78),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1160,Z5565,Z1160,Z1160⟩,⟨(R Z2003 u47 47),Z6770,(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u4 Z561 4),Z4622,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1384 91),Z5821,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2239,Z7086,Z2239,Z2239⟩,Z3158⟩,⟨⟨(R u79 Z745 79),(R Z4852 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1549 u78 78) u96 96),Z6126,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u111 (R u79 Z2445 79) 111),Z7489,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,Z3486⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3803,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1023,Z5291,Z1023,Z1023⟩,⟨(R u4 Z1834 4),Z6486,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2741 117)⟩,⟨⟨(R u68 Z366 68),Z4198,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u120 Z1212 120),Z5673,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u104 Z2065 104),Z6818,(R u104 Z2065 104),(R u104 Z2065 104)⟩,(R u121 Z2943 121)⟩,⟨⟨Z609,Z4672,Z609,Z609⟩,⟨Z1435,Z5850,Z1435,Z1435⟩,⟨Z2287,Z7293,Z2287,Z2287⟩,(R u64 (R u32 Z3271 32) 64)⟩,⟨⟨(R Z780 u15 15),(R Z4884 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u91 (R u79 Z1598 79) 91),Z6206,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2507,Z7693,Z2507,Z2507⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,Z5114,Z897,Z897⟩,⟨(R u32 Z1627 32),Z6304,(R u32 Z1627 32),(R u32 Z1627 32)⟩,Z2622⟩,⟨⟨(R u65 Z208 65),Z3880,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1098,Z5389,Z1098,Z1098⟩,⟨(R u117 Z1907 117),Z6594,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2784 117)⟩,⟨⟨(R u65 Z431 65),Z4374,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1296,Z5731,Z1296,Z1296⟩,⟨(R u106 Z2166 106),Z6927,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u121 Z3039 121)⟩,⟨⟨Z661,(R Z4760 u78 78),Z661,Z661⟩,⟨Z1499,Z5982,Z1499,Z1499⟩,⟨Z2358,Z7402,Z2358,Z2358⟩,Z3373⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3680,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z941 u27 27),Z5181,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1737 u42 42),Z6362,(R Z1737 u42 42),(R Z1737 u42 42)⟩,Z2670⟩,⟨⟨Z257,(R Z4020 u78 78),Z257,Z257⟩,⟨Z1127,Z5531,Z1127,Z1127⟩,⟨(R u104 Z1954 104),Z6736,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u117 Z2843 117)⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4508,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1331,Z5799,Z1331,Z1331⟩,⟨Z2199,Z7057,Z2199,Z2199⟩,(R Z3102 u122 122)⟩,⟨⟨(R u79 Z733 79),(R Z4820 u78 78),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u32 Z1515 32),Z6058,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u111 Z2430 111),Z7445,(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3425⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3756,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u4 Z990 4),Z5250,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1792,Z6442,Z1792,Z1792⟩,(R u53 Z2722 53)⟩,⟨⟨Z323,Z4134,Z323,Z323⟩,⟨Z1176,Z5570,Z1176,Z1176⟩,⟨(R u111 (R u104 Z2008 104) 111),Z6781,(R u111 (R u104 Z2008 104) 111),(R u111 (R u104 Z2008 104) 111)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u68 Z574 68),Z4648,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1390 91),Z5827,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2250,Z7133,Z2250,Z2250⟩,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R Z4869 u78 78),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨Z1553,Z6142,Z1553,Z1553⟩,⟨Z2454,Z7522,Z2454,Z2454⟩,Z3493⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3823,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u53 Z1038 53),Z5296,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1853 68),Z6502,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2745 117)⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z4230,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨(R u120 Z1224 120),Z5685,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6825,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u79 Z637 79),Z4688,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1450,Z5855,Z1450,Z1450⟩,⟨(R Z2318 u47 47),Z7298,(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u64 (R u32 Z3280 32) 64)⟩,⟨⟨(R u1 Z814 1),(R Z4891 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1611 32),Z6234,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7734,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z905,Z5147,Z905,Z905⟩,⟨(R u65 Z1689 65),Z6312,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2639⟩,⟨⟨(R u65 Z218 65),Z3884,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1104,Z5397,Z1104,Z1104⟩,⟨(R u117 Z1917 117),Z6622,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 Z2788 117)⟩,⟨⟨Z452,Z4396,Z452,Z452⟩,⟨Z1305,Z5740,Z1305,Z1305⟩,⟨(R u106 Z2175 106),Z6935,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u64 Z3069 64)⟩,⟨⟨Z665,(R Z4767 u78 78),Z665,Z665⟩,⟨(R u32 Z1503 32),Z5998,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2368,Z7418,Z2368,Z2368⟩,Z3380⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3686,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u91 Z961 91),Z5191,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u106 Z1746 106),Z6374,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R Z2692 u56 56)⟩,⟨⟨Z277,(R Z4027 u78 78),Z277,Z277⟩,⟨Z1137,Z5541,Z1137,Z1137⟩,⟨(R u104 Z1964 104),Z6743,(R u104 Z1964 104),(R u104 Z1964 104)⟩,(R u117 Z2848 117)⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4548,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R Z1339 u122 122),Z5805,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2217,Z7064,Z2217,Z2217⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u79 Z737 79),(R Z4838 u78 78),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1519,Z6086,Z1519,Z1519⟩,⟨(R u111 (R u79 Z2436 79) 111),Z7453,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,Z3443⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3780,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1004 68),Z5261,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1815,Z6456,Z1815,Z1815⟩,(R u53 Z2729 53)⟩,⟨⟨(R u4 Z335 4),Z4164,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1180,Z5579,Z1180,Z1180⟩,⟨Z2016,Z6786,Z2016,Z2016⟩,(R u121 Z2935 121)⟩,⟨⟨(R u68 Z583 68),Z4652,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1394,Z5836,Z1394,Z1394⟩,⟨(R Z2268 u42 42),Z7188,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3211⟩,⟨⟨Z758,(R Z4874 u78 78),Z758,Z758⟩,⟨Z1568,Z6162,Z1568,Z1568⟩,⟨(R u64 Z2473 64),Z7600,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3501⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3840,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1059 117),Z5305,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1860 68),Z6533,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2751 117)⟩,⟨⟨Z387,Z4248,Z387,Z387⟩,⟨(R u57 Z1244 57),Z5690,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2083,Z6835,Z2083,Z2083⟩,(R u57 Z3000 57)⟩,⟨⟨(R u79 Z641 79),Z4704,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1472,Z5866,Z1472,Z1472⟩,⟨(R u111 Z2322 111),Z7334,(R u111 Z2322 111),(R u111 Z2322 111)⟩,Z3327⟩,⟨⟨(R u65 Z845 65),(R Z4896 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u64 (R u32 Z1615 32) 64),Z6260,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2573,Z7741,Z2573,Z2573⟩,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3591,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z879,Z5066,Z879,Z879⟩,⟨(R u32 Z1620 32),Z6278,(R u32 Z1620 32),(R u32 Z1620 32)⟩,Z2585⟩,⟨⟨(R u1 Z176 1),Z3868,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1069 117),Z5333,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1874 53),Z6550,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2761 53)⟩,⟨⟨(R u65 Z415 65),Z4282,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),Z5701,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6851,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u121 Z3026 121)⟩,⟨⟨Z654,Z4728,Z654,Z654⟩,⟨Z1479,Z5958,Z1479,Z1479⟩,⟨Z2346,Z7358,Z2346,Z2346⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z915,Z5165,Z915,Z915⟩,⟨Z1706,Z6330,Z1706,Z1706⟩,Z2658⟩,⟨⟨Z243,(R Z3986 u78 78),Z243,Z243⟩,⟨Z1116,Z5407,Z1116,Z1116⟩,⟨Z1933,Z6682,Z1933,Z1933⟩,(R u53 Z2820 53)⟩,⟨⟨(R Z466 u42 42),Z4486,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1317,Z5751,Z1317,Z1317⟩,⟨(R (R u106 Z2186 106) u122 122),Z6997,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3086⟩,⟨⟨Z670,(R Z4791 u78 78),Z670,Z670⟩,⟨Z1508,Z6022,Z1508,Z1508⟩,⟨(R u106 Z2380 106),Z7430,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3412⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3733,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z978 4),Z5224,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1771,Z6410,Z1771,Z1771⟩,(R u120 Z2703 120)⟩,⟨⟨(R Z302 u15 15),(R Z4039 u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1156,Z5559,Z1156,Z1156⟩,⟨Z1977,Z6767,Z1977,Z1977⟩,(R u120 (R u104 Z2904 104) 120)⟩,⟨⟨(R u4 Z555 4),Z4616,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1374 91),Z5815,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2224,Z7075,Z2224,Z2224⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u79 Z742 79),(R Z4846 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1544,Z6114,Z1544,Z1544⟩,⟨(R u111 (R u79 Z2442 79) 111),Z7461,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,Z3470⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3791,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1013 68),Z5284,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1827 4),Z6474,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2738 117)⟩,⟨⟨(R u4 Z351 4),Z4186,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1205 u56 56),Z5655,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u104 Z2061 104),Z6796,(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u68 Z592 68),Z4666,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1424 91),Z5844,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u106 Z2281 106),Z7248,(R u106 Z2281 106),(R u106 Z2281 106)⟩,(R u64 Z3267 64)⟩,⟨⟨(R u32 Z774 32),(R Z4881 u78 78),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u79 Z1595 79),Z6186,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u104 Z2491 104),Z7653,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z888,Z5087,Z888,Z888⟩,⟨(R u64 (R u32 Z1624 32) 64),Z6296,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,(R Z2608 u122 122)⟩,⟨⟨(R u65 Z202 65),Z3877,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1088,Z5383,Z1088,Z1088⟩,⟨(R u117 Z1900 117),Z6570,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u120 (R u117 Z2781 117) 120)⟩,⟨⟨(R u65 Z424 65),Z4308,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),Z5723,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),Z6890,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3036 121)⟩,⟨⟨Z658,Z4732,Z658,Z658⟩,⟨Z1496,Z5972,Z1496,Z1496⟩,⟨Z2352,Z7399,Z2352,Z2352⟩,Z3357⟩⟩,⟨⟨⟨Z35,Z3671,Z35,Z35⟩,⟨Z930,Z5175,Z930,Z930⟩,⟨Z1724,Z6342,Z1724,Z1724⟩,Z2666⟩,⟨⟨Z251,(R Z4004 u78 78),Z251,Z251⟩,⟨Z1124,Z5417,Z1124,Z1124⟩,⟨Z1949,Z6720,Z1949,Z1949⟩,(R u120 (R u117 Z2834 117) 120)⟩,⟨⟨Z493,Z4496,Z493,Z493⟩,⟨Z1325,Z5795,Z1325,Z1325⟩,⟨Z2191,Z7048,Z2191,Z2191⟩,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z676,(R Z4797 u78 78),Z676,Z676⟩,⟨(R u32 Z1512 32),Z6046,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u106 Z2391 106),Z7439,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3418⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3739,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z986 4),Z5232,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1788,Z6422,Z1788,Z1788⟩,(R u120 Z2710 120)⟩,⟨⟨(R Z307 u15 15),(R Z4046 u78 78),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1161,Z5566,Z1161,Z1161⟩,⟨(R u104 Z2004 104),Z6774,(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u4 Z563 4),Z4624,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1387 91),Z5822,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2242,Z7109,Z2242,Z2242⟩,(R u64 Z3174 64)⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R Z4856 u78 78),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6130,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u111 (R u79 Z2446 79) 111),Z7501,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,Z3488⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3806,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u53 Z1027 53),Z5292,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1838 4),Z6494,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2742 117)⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z4206,(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨(R u120 Z1215 120),Z5678,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u120 (R u104 Z2066 104) 120),Z6819,(R u120 (R u104 Z2066 104) 120),(R u120 (R u104 Z2066 104) 120)⟩,(R u121 Z2944 121)⟩,⟨⟨Z619,Z4674,Z619,Z619⟩,⟨Z1436,Z5851,Z1436,Z1436⟩,⟨Z2293,Z7295,Z2293,Z2293⟩,(R u64 (R u32 Z3274 32) 64)⟩,⟨⟨(R u79 Z791 79),(R Z4886 u78 78),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u79 Z1599 79),Z6214,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7695,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z899,Z5136,Z899,Z899⟩,⟨Z1659,Z6306,Z1659,Z1659⟩,Z2623⟩,⟨⟨(R u65 Z212 65),Z3881,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1100,Z5390,Z1100,Z1100⟩,⟨(R u117 Z1909 117),Z6602,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2785 117)⟩,⟨⟨Z436,Z4393,Z436,Z436⟩,⟨Z1299,Z5735,Z1299,Z1299⟩,⟨(R u106 Z2169 106),Z6932,(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z662,(R Z4761 u78 78),Z662,Z662⟩,⟨Z1500,Z5986,Z1500,Z1500⟩,⟨Z2362,Z7404,Z2362,Z2362⟩,Z3375⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3682,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z950,Z5182,Z950,Z950⟩,⟨(R Z1738 u42 42),Z6364,(R Z1738 u42 42),(R Z1738 u42 42)⟩,Z2674⟩,⟨⟨Z264,(R Z4022 u78 78),Z264,Z264⟩,⟨Z1128,Z5535,Z1128,Z1128⟩,⟨(R u104 Z1961 104),Z6737,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u117 Z2844 117)⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z4510,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R Z1336 u122 122),Z5800,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2210 u47 47),Z7058,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u79 Z734 79),(R Z4823 u78 78),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u32 Z1516 32),Z6070,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u111 (R u79 Z2431 79) 111),Z7448,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,Z3427⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3763,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z992,Z5251,Z992,Z992⟩,⟨Z1803,Z6450,Z1803,Z1803⟩,(R u53 Z2724 53)⟩,⟨⟨(R u79 Z327 79),Z4136,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1177,Z5571,Z1177,Z1177⟩,⟨(R u104 Z2009 104),Z6782,(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u68 Z577 68),Z4649,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1391 91),Z5830,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2252,Z7135,Z2252,Z2252⟩,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R Z4870 u78 78),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨(R u32 Z1555 32),Z6150,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u64 Z2466 64),Z7589,(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3830,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u53 Z1039 53),Z5297,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u68 Z1854 68),Z6514,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2747 117)⟩,⟨⟨(R u68 Z377 68),Z4245,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1229 u96 96),Z5686,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6827,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u79 Z638 79),Z4690,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1469,Z5856,Z1469,Z1469⟩,⟨(R Z2319 u47 47),Z7302,(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u64 (R u32 Z3283 32) 64)⟩,⟨⟨Z833,(R Z4892 u78 78),Z833,Z833⟩,⟨(R u32 Z1612 32),Z6236,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7736,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3637,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z908,Z5158,Z908,Z908⟩,⟨(R u65 Z1692 65),Z6314,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2645⟩,⟨⟨(R u65 Z219 65),Z3885,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1108,Z5398,Z1108,Z1108⟩,⟨Z1919,Z6634,Z1919,Z1919⟩,(R u117 Z2789 117)⟩,⟨⟨Z461,Z4414,Z461,Z461⟩,⟨Z1310,Z5742,Z1310,Z1310⟩,⟨(R u106 Z2177 106),Z6937,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u64 Z3070 64)⟩,⟨⟨Z666,(R Z4775 u78 78),Z666,Z666⟩,⟨(R u32 Z1504 32),Z6002,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2374 u42 42),Z7423,(R Z2374 u42 42),(R Z2374 u42 42)⟩,Z3382⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3719,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z966,Z5192,Z966,Z966⟩,⟨(R u106 Z1749 106),Z6382,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u120 Z2693 120)⟩,⟨⟨(R Z279 u78 78),(R Z4028 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1143,Z5552,Z1143,Z1143⟩,⟨(R u104 Z1965 104),Z6744,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u120 (R u104 Z2891 104) 120)⟩,⟨⟨Z546,Z4550,Z546,Z546⟩,⟨(R u91 Z1368 91),Z5806,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u111 Z2220 111),Z7070,(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R Z4841 u78 78),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1520,Z6094,Z1520,Z1520⟩,⟨(R u111 (R u79 Z2437 79) 111),Z7454,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,Z3445⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3783,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1006 68),Z5266,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1816,Z6458,Z1816,Z1816⟩,(R u53 Z2731 53)⟩,⟨⟨(R u4 Z339 4),Z4166,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1181,Z5580,Z1181,Z1181⟩,⟨(R u111 Z2021 111),Z6788,(R u111 Z2021 111),(R u111 Z2021 111)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u68 Z586 68),Z4654,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1407 32),Z5837,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u106 Z2269 106),Z7191,(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u32 Z770 32),(R Z4875 u78 78),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u91 Z1590 91),Z6170,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u111 (R u104 Z2482 104) 111),Z7633,(R u111 (R u104 Z2482 104) 111),(R u111 (R u104 Z2482 104) 111)⟩,Z3503⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3854,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1062 117),Z5306,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z6534,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,(R u117 Z2752 117)⟩,⟨⟨(R u1 Z389 1),Z4250,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1245 57),Z5691,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2095 57),Z6839,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3002 57)⟩,⟨⟨Z644,Z4706,Z644,Z644⟩,⟨Z1473,Z5867,Z1473,Z1473⟩,⟨(R u111 Z2323 111),Z7344,(R u111 Z2323 111),(R u111 Z2323 111)⟩,Z3331⟩,⟨⟨(R u65 Z849 65),(R Z4897 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u64 (R u32 Z1616 32) 64),Z6262,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨Z2576,Z7746,Z2576,Z2576⟩,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3593,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z882,Z5072,Z882,Z882⟩,⟨(R u64 (R u32 Z1621 32) 64),Z6280,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,Z2602⟩,⟨⟨(R u1 Z180 1),Z3873,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1070,Z5339,Z1070,Z1070⟩,⟨(R u53 Z1877 53),Z6554,(R u53 Z1877 53),(R u53 Z1877 53)⟩,(R u53 Z2762 53)⟩,⟨⟨(R u65 Z418 65),Z4286,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5705,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2123 121),Z6852,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3027 121)⟩,⟨⟨Z655,Z4729,Z655,Z655⟩,⟨Z1481,Z5962,Z1481,Z1481⟩,⟨Z2348,Z7365,Z2348,Z2348⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3647,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z916,Z5170,Z916,Z916⟩,⟨Z1712,Z6332,Z1712,Z1712⟩,Z2660⟩,⟨⟨Z248,(R Z3988 u78 78),Z248,Z248⟩,⟨Z1117,Z5410,Z1117,Z1117⟩,⟨Z1942,Z6694,Z1942,Z1942⟩,(R u53 Z2821 53)⟩,⟨⟨(R u106 Z476 106),Z4488,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1319,Z5752,Z1319,Z1319⟩,⟨(R (R u106 Z2187 106) u122 122),Z7002,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,Z3087⟩,⟨⟨Z671,(R Z4792 u78 78),Z671,Z671⟩,⟨Z1509,Z6030,Z1509,Z1509⟩,⟨Z2382,Z7434,Z2382,Z2382⟩,Z3413⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3735,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z980 4),Z5226,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1773,Z6412,Z1773,Z1773⟩,Z2706⟩,⟨⟨(R Z303 u15 15),(R Z4040 u78 78),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1157,Z5563,Z1157,Z1157⟩,⟨(R (R Z1998 u40 40) u47 47),Z6768,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u4 Z557 4),Z4618,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1375 91),Z5816,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2230,Z7077,Z2230,Z2230⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u79 Z743 79),(R Z4847 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1547 u78 78) u96 96),Z6118,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u111 (R u79 Z2443 79) 111),Z7472,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,Z3471⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3799,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1015 68),Z5285,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1828 4),Z6478,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2739 117)⟩,⟨⟨(R u68 Z361 68),Z4188,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1209,Z5661,Z1209,Z1209⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6797,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,(R u121 Z2941 121)⟩,⟨⟨Z595,Z4668,Z595,Z595⟩,⟨(R u91 Z1429 91),Z5845,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u106 Z2282 106),Z7253,(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R u64 (R u32 Z3268 32) 64)⟩,⟨⟨(R u32 Z777 32),(R Z4882 u78 78),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u91 (R u79 Z1596 79) 91),Z6190,(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨(R u104 Z2495 104),Z7656,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z890,Z5108,Z890,Z890⟩,⟨(R u64 (R u32 Z1625 32) 64),Z6298,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,(R Z2611 u122 122)⟩,⟨⟨(R u65 Z206 65),Z3878,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1093,Z5387,Z1093,Z1093⟩,⟨(R u117 Z1903 117),Z6584,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u120 (R u117 Z2782 117) 120)⟩,⟨⟨(R u65 Z428 65),Z4310,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),Z5724,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2163 106),Z6910,(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u121 Z3037 121)⟩,⟨⟨Z659,(R Z4754 u78 78),Z659,Z659⟩,⟨Z1497,Z5974,Z1497,Z1497⟩,⟨Z2356,Z7400,Z2356,Z2356⟩,Z3359⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3675,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z938 u27 27),Z5176,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1734 u42 42),Z6350,(R Z1734 u42 42),(R Z1734 u42 42)⟩,Z2668⟩,⟨⟨Z253,(R Z4008 u78 78),Z253,Z253⟩,⟨Z1125,Z5525,Z1125,Z1125⟩,⟨(R u104 Z1951 104),Z6732,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u120 (R u117 Z2835 117) 120)⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4504,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1326,Z5796,Z1326,Z1326⟩,⟨Z2193,Z7053,Z2193,Z2193⟩,(R (R Z3100 u122 122) u128 128)⟩,⟨⟨Z677,(R Z4798 u78 78),Z677,Z677⟩,⟨(R u32 Z1513 32),Z6050,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2398 u78 78),Z7440,(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3422⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3741,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z987 4),Z5233,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1789,Z6430,Z1789,Z1789⟩,Z2716⟩,⟨⟨(R u79 Z315 79),(R Z4048 u78 78),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1163,Z5567,Z1163,Z1163⟩,⟨(R u111 (R u104 Z2005 104) 111),Z6775,(R u111 (R u104 Z2005 104) 111),(R u111 (R u104 Z2005 104) 111)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u4 Z564 4),Z4644,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1388 91),Z5823,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2247,Z7128,Z2247,Z2247⟩,Z3183⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R Z4857 u78 78),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨(R Z1551 u78 78),Z6134,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u111 (R u79 Z2447 79) 111),Z7502,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,Z3489⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3808,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u53 Z1032 53),Z5293,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1848 68),Z6496,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2743 117)⟩,⟨⟨(R u68 Z371 68),Z4226,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u120 Z1218 120),Z5679,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z6820,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z620 u15 15),Z4676,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R Z1446 u96 96),Z5852,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2295,Z7296,Z2295,Z2295⟩,(R u64 Z3276 64)⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4887 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u32 Z1609 32),Z6218,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7701,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z901,Z5137,Z901,Z901⟩,⟨(R u1 Z1663 1),Z6308,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2634⟩,⟨⟨(R u65 Z213 65),Z3882,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1101,Z5395,Z1101,Z1101⟩,⟨(R u117 Z1913 117),Z6610,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2786 117)⟩,⟨⟨Z440,Z4394,Z440,Z440⟩,⟨Z1300,Z5736,Z1300,Z1300⟩,⟨(R u106 Z2171 106),Z6933,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z663,(R Z4763 u78 78),Z663,Z663⟩,⟨(R u32 Z1501 32),Z5990,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2363,Z7412,Z2363,Z2363⟩,Z3376⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3683,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u91 Z952 91),Z5185,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u106 Z1743 106),Z6366,(R u106 Z1743 106),(R u106 Z1743 106)⟩,Z2675⟩,⟨⟨(R Z275 u78 78),(R Z4024 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1129,Z5539,Z1129,Z1129⟩,⟨(R u104 Z1962 104),Z6738,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u117 Z2845 117)⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4512,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R Z1337 u122 122),Z5801,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R Z2212 u47 47),Z7059,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R Z4824 u78 78),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨Z1517,Z6074,Z1517,Z1517⟩,⟨(R u111 Z2432 111),Z7449,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3428⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3775,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z999 68),Z5256,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1813,Z6452,Z1813,Z1813⟩,(R u53 Z2725 53)⟩,⟨⟨Z330,Z4142,Z330,Z330⟩,⟨Z1178,Z5575,Z1178,Z1178⟩,⟨(R u104 Z2010 104),Z6783,(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u68 Z580 68),Z4650,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1392 91),Z5831,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2264 u42 42),Z7173,(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R Z4871 u78 78),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨(R u32 Z1557 32),Z6154,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2467,Z7593,Z2467,Z2467⟩,Z3498⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3833,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1053 117),Z5301,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u104 (R u68 Z1857 68) 104),Z6518,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,(R u117 Z2748 117)⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z4246,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1235,Z5687,Z1235,Z1235⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6830,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u79 Z639 79),Z4692,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1470,Z5861,Z1470,Z1470⟩,⟨Z2320,Z7303,Z2320,Z2320⟩,Z3317⟩,⟨⟨(R u65 Z840 65),(R Z4893 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u64 (R u32 Z1613 32) 64),Z6238,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7737,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3639,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z911,Z5159,Z911,Z911⟩,⟨(R u65 Z1698 65),Z6316,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2647⟩,⟨⟨Z225,Z3886,Z225,Z225⟩,⟨Z1110,Z5400,Z1110,Z1110⟩,⟨Z1924,Z6638,Z1924,Z1924⟩,(R u53 Z2817 53)⟩,⟨⟨(R Z462 u42 42),Z4416,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1311,Z5745,Z1311,Z1311⟩,⟨(R u106 Z2180 106),Z6941,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u64 Z3071 64)⟩,⟨⟨Z667,(R Z4777 u78 78),Z667,Z667⟩,⟨Z1505,Z6010,Z1505,Z1505⟩,⟨(R u106 Z2375 106),Z7424,(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3384⟩⟩,⟨⟨⟨Z88,Z3726,Z88,Z88⟩,⟨Z970,Z5206,Z970,Z970⟩,⟨(R u106 Z1755 106),Z6394,(R u106 Z1755 106),(R u106 Z1755 106)⟩,Z2694⟩,⟨⟨(R Z280 u78 78),(R Z4030 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1146,Z5556,Z1146,Z1146⟩,⟨(R u104 Z1966 104),Z6749,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u120 (R u104 Z2895 104) 120)⟩,⟨⟨(R u4 Z548 4),Z4552,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1370 91),Z5809,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u111 Z2221 111),Z7071,(R u111 Z2221 111),(R u111 Z2221 111)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u79 Z739 79),(R Z4842 u78 78),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1531,Z6102,Z1531,Z1531⟩,⟨(R u111 Z2438 111),Z7456,(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3451⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3784,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1008 68),Z5267,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1817,Z6460,Z1817,Z1817⟩,(R u53 Z2732 53)⟩,⟨⟨(R u4 Z340 4),Z4170,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1182,Z5584,Z1182,Z1182⟩,⟨Z2022,Z6789,Z2022,Z2022⟩,(R u121 Z2937 121)⟩,⟨⟨(R u68 Z587 68),Z4656,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1418 u27 27),Z5840,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u106 Z2271 106),Z7192,(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u111 Z3254 111)⟩,⟨⟨Z771,(R Z4876 u78 78),Z771,Z771⟩,⟨(R u91 (R u79 Z1591 79) 91),Z6174,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R u111 Z2484 111),Z7639,(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3505⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3860,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1064 117),Z5310,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u104 (R u68 Z1863 68) 104),Z6538,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,(R u53 Z2758 53)⟩,⟨⟨(R u1 Z392 1),Z4252,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5692,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6840,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u57 Z3010 57)⟩,⟨⟨Z645,Z4708,Z645,Z645⟩,⟨Z1475,Z5868,Z1475,Z1475⟩,⟨(R u111 Z2325 111),Z7348,(R u111 Z2325 111),(R u111 Z2325 111)⟩,Z3337⟩,⟨⟨Z859,(R Z4901 u78 78),Z859,Z859⟩,⟨(R u32 Z1617 32),Z6266,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2580,Z7750,Z2580,Z2580⟩,Z3585⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27671 ok27671)
