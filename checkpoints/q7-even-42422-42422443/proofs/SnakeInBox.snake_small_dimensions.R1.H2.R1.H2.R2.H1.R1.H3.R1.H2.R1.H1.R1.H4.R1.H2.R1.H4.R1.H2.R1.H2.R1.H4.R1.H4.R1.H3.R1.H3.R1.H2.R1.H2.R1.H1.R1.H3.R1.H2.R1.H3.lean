import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s34798 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260675) (lf 90117) (lf 90117)) (node (lf 7046832169) (lf 1080963975053443126) (lf 7046832169) (lf 7046832169)) (node (lf 1613893) (lf 9372080995515052818484) (lf 1613893) (lf 1613893)) (node (lf 1008928926708973774) (lf 1153049058022850582) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 1138699) (lf 3522869) (lf 1138699) (lf 1138699)) (node (lf 11476983951) (lf 119855828107354) (lf 11476983951) (lf 11476983951)) (node (lf 1679437) (lf 9298194954321929224270) (lf 1679437) (lf 1679437)) (node (lf 66528037642313) (lf 1153025969352065062) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14161207443) (lf 3342697) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025301) (lf 113262180548666) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709085556937) (lf 140754334236734) (lf 123709085556937) (lf 123709085556937)) (node (lf 1958119) (lf 1153030369009254462) (lf 1958119) (lf 1958119))) (node (node (lf 10805747853) (lf 15436144742) (lf 10805747853) (lf 10805747853)) (node (lf 103916399648923) (lf 8486322023603420708908) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526963769431) (lf 1153029266276384782) (lf 66526963769431) (lf 66526963769431)) (lf 8523800679))) (node (node (node (lf 1335435) (lf 3326221) (lf 1335435) (lf 1335435)) (node (lf 1417387) (lf 1008908580172857402) (lf 1417387) (lf 1417387)) (node (lf 118211393167559) (lf 8486484158687564480566) (lf 118211393167559) (lf 118211393167559)) (node (lf 123710025179345) (lf 7674638256163890004000) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1155085) (lf 3522881) (lf 1155085) (lf 1155085)) (node (lf 62125695672337) (lf 1135033558861054054) (lf 62125695672337) (lf 62125695672337)) (node (lf 1062963875027697804) (lf 9298194960918998990938) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 909411) (lf 1153024870511509552) (lf 909411) (lf 909411))) (node (node (lf 118209782161559) (lf 3539315) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730988573316399126) (lf 138552156323916) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6107619411) (lf 8191020978444014092300) (lf 6107619411) (lf 6107619411)) (node (lf 132507057856721) (lf 8560262136579375169606) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 123156108083344) (lf 810742499986800684) (lf 123156108083344) (lf 123156108083344)) (node (lf 8389107765) (lf 9298086849239174463532) (lf 8389107765) (lf 8389107765)) (node (lf 6376087635) (lf 7010555462912068419604) (lf 6376087635) (lf 6376087635)) (lf 13872496542763149099064))) (node (node (node (lf 122887) (lf 3326231) (lf 122887) (lf 122887)) (node (lf 90673421238059478307651596) (lf 1135019265344110668) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436416069) (lf 8043744288718243676218) (lf 5436416069) (lf 5436416069)) (node (lf 843875) (lf 1153025968949411872) (lf 843875) (lf 843875))) (node (node (lf 1187857) (lf 3244369) (lf 1187857) (lf 1187857)) (node (lf 3959840803) (lf 117659287601196) (lf 3959840803) (lf 3959840803)) (node (lf 131405666967751) (lf 140754333843470) (lf 131405666967751) (lf 131405666967751)) (node (lf 1663147) (lf 8191201146618365050936) (lf 1663147) (lf 1663147))) (node (node (lf 5972959257) (lf 3359103) (lf 5972959257) (lf 5972959257)) (node (lf 9076626847213796245654) (lf 139652339056726) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761367) (lf 1153030365653811212) (lf 1761367) (lf 1761367)) (lf 958515)) (node (node (lf 11342749859) (lf 1135001673023848492) (lf 11342749859) (lf 11342749859)) (node (lf 8523341883) (lf 9372080991117006307372) (lf 8523341883) (lf 8523341883)) (node (lf 1024091) (lf 1153035863748902932) (lf 1024091) (lf 1024091)) (lf 1153060609606910140))) (node (node (node (lf 79791760605869320014184452) (lf 3162407) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 6936768500368374268044) (lf 1035945571099918422) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663051) (lf 9298086866831360507980) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798886) (lf 1153024869706203172) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11879456909) (lf 3539291) (lf 11879456909) (lf 11879456909)) (node (lf 33538930286629) (lf 131953475846196) (lf 33538930286629) (lf 33538930286629)) (node (lf 53331750412365) (lf 972878682836893752) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980484301) (lf 8560289150480558047288) (lf 16980484301) (lf 16980484301))) (node (node (lf 1270064576834265106) (lf 12214919222) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 101717040857256) (lf 16107110512) (lf 101717040857256) (lf 101717040857256)) (node (lf 135804250415255) (lf 7674566188674247294990) (lf 135804250415255) (lf 135804250415255)) (lf 1126035163149123762)) (node (node (lf 15503532199) (lf 1080962875676033076) (lf 15503532199) (lf 15503532199)) (node (lf 4094042145) (lf 9298086853637220974644) (lf 4094042145) (lf 4094042145)) (node (lf 69825364451407) (lf 1153022669743390742) (lf 69825364451407) (lf 69825364451407)) (lf 9445881521099734106302)))) (node (node (node (node (lf 286731) (lf 3383707) (lf 286731) (lf 286731)) (node (lf 12416524455) (lf 1135007170581987382) (lf 12416524455) (lf 12416524455)) (node (lf 918844288368394372) (lf 8486340043499488362550) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1144036915530088654) (lf 1153024869035114522) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 5033271307) (lf 3522871) (lf 5033271307) (lf 5033271307)) (node (lf 16040583311) (lf 1144034161180262490) (lf 16040583311) (lf 16040583311)) (node (lf 5436448781) (lf 9298140915524447191126) (lf 5436448781) (lf 5436448781)) (node (lf 13282196226605859799080) (lf 8191327237512327004198) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 1220629) (lf 3457387) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 126456320278586) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 132506252353681) (lf 140751984681048) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974385) (lf 8191327250706466537534) (lf 1974385) (lf 1974385))) (node (node (lf 846764701211852940) (lf 983045) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 9224227824150620029082) (lf 7896044227642150830124) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120901657) (lf 1153035863346249742) (lf 8120901657) (lf 8120901657)) (lf 7986667575))) (node (node (node (lf 1597603) (lf 3260687) (lf 1597603) (lf 1597603)) (node (lf 1400995) (lf 1135009369605242938) (lf 1400995) (lf 1400995)) (node (lf 127007486173379) (lf 9371954895824997842998) (lf 127007486173379) (lf 127007486173379)) (node (lf 123710025113761) (lf 6936804522011184791584) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 9887797121270128132100) (lf 3227973) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11879686313) (lf 1135039056553410672) (lf 11879686313) (lf 11879686313)) (node (lf 52232238784583) (lf 9371981940512506298464) (lf 52232238784583) (lf 52232238784583)) (node (lf 811083) (lf 1153029268558086192) (lf 811083) (lf 811083))) (node (node (lf 7896026202252887867526) (lf 3424633) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015777091735) (lf 123159127523406) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698569923) (lf 7674566187574735667212) (lf 14698569923) (lf 14698569923)) (node (lf 141303419314385) (lf 8191327260602071187536) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 11208532131) (lf 918828890909671468) (lf 11208532131) (lf 11208532131)) (node (lf 12685107381) (lf 9298122878036193493036) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066955) (lf 7231952420594004721684) (lf 122610245066955) (lf 122610245066955)) (lf 1007675))) (node (node (node (lf 1171591) (lf 3277083) (lf 1171591) (lf 1171591)) (node (lf 97318390292621) (lf 981897977524863054) (lf 97318390292621) (lf 97318390292621)) (node (lf 7047094345) (lf 8265123232001670463546) (lf 7047094345) (lf 7047094345)) (node (lf 16443580613) (lf 1153030366995988512) (lf 16443580613) (lf 16443580613))) (node (node (lf 5435957263) (lf 3424597) (lf 5435957263) (lf 5435957263)) (node (lf 12550840499) (lf 131952938975276) (lf 12550840499) (lf 12550840499)) (node (lf 131405666967695) (lf 846764697520144416) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584194637) (lf 7969849224932702535736) (lf 7584194637) (lf 7584194637))) (node (node (lf 12416393367) (lf 3473791) (lf 12416393367) (lf 12416393367)) (node (lf 3825655861) (lf 14630715482) (lf 3825655861) (lf 3825655861)) (node (lf 48934106488855) (lf 1153049057351761932) (lf 48934106488855) (lf 48934106488855)) (lf 811059)) (node (node (lf 99517413531813) (lf 819754097153851444) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200551866551) (lf 9297978767246163886132) (lf 140200551866551) (lf 140200551866551)) (node (lf 8389402701) (lf 6789122477532624715798) (lf 8389402701) (lf 8389402701)) (lf 14093884496544902529086))) (node (node (node (lf 1646727) (lf 3309863) (lf 1646727) (lf 1646727)) (node (lf 8707709974640019669132) (lf 1135024762768031830) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107553867) (lf 981896877006602316) (lf 6107553867) (lf 6107553867)) (node (lf 131407143297191) (lf 1153043561404153892) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14027202705) (lf 3277151) (lf 14027202705) (lf 14027202705)) (node (lf 93091568025198314593337380) (lf 102266795671606) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62128917192777) (lf 855787289937690684) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211047) (lf 8191210156016643063868) (lf 7584211047) (lf 7584211047))) (node (node (lf 12550627467) (lf 13691314252) (lf 12550627467) (lf 12550627467)) (node (lf 101716906541208) (lf 17046683768) (lf 101716906541208) (lf 101716906541208)) (node (lf 135804653068439) (lf 1153011674090078222) (lf 135804653068439) (lf 135804653068439)) (lf 8121131061)) (node (node (lf 127005875298467) (lf 1135006071204577332) (lf 127005875298467) (lf 127005875298467)) (node (lf 1441185969645944864) (lf 9371909858729212428340) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 12913288357932669026382) (lf 8191210135125922136086) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 141304359002353)))) (node (node (node (node (lf 1138821) (lf 3260681) (lf 1138821) (lf 1138821)) (node (lf 15637749925) (lf 918836587491065914) (lf 15637749925) (lf 15637749925)) (node (lf 56630151012419) (lf 8265060179407863906358) (lf 56630151012419) (lf 56630151012419)) (node (lf 6510338081) (lf 1153049058291286042) (lf 6510338081) (lf 6510338081))) (node (node (lf 10403029131) (lf 3391803) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176731369614) (lf 1135030260460388448) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 112713566560397) (lf 9371954913417183887446) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789404841) (lf 7674674293757002055728) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12147957909) (lf 3441009) (lf 12147957909) (lf 12147957909)) (node (lf 34638441930791) (lf 139650460008506) (lf 34638441930791) (lf 34638441930791)) (node (lf 8855446076609906966672) (lf 140754334580840) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13577312605488510795824) (lf 1153035866970128452) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 103364428988556) (lf 16912449541) (lf 103364428988556) (lf 103364428988556)) (node (lf 1548349) (lf 837764096744439852) (lf 1548349) (lf 1548349)) (node (lf 123709622509721) (lf 1153049057485979662) (lf 123709622509721) (lf 123709622509721)) (lf 16577781975))) (node (node (node (lf 172037) (lf 3277077) (lf 172037) (lf 172037)) (node (lf 12550758539) (lf 927853682484691020) (lf 12550758539) (lf 12550758539)) (node (lf 8486466154191170060422) (lf 7896125300132025040954) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 141302345441441) (lf 8191183119025716002848) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 13758505101) (lf 3227975) (lf 13758505101) (lf 13758505101)) (node (lf 132503030833321) (lf 139647037456504) (lf 132503030833321) (lf 132503030833321)) (node (lf 100949364644900102929465414) (lf 9298240003512342544486) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 109412288176133264657432618) (lf 8191291214212866113584) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1677910037) (lf 3187075) (lf 1677910037) (lf 1677910037)) (node (lf 105015642841255) (lf 138552290541646) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973368853) (lf 1153018271025725452) (lf 5973368853) (lf 5973368853)) (node (lf 9445818464107210014928) (lf 1153049061915164752) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12013854883) (lf 981879285692973100) (lf 12013854883) (lf 12013854883)) (node (lf 16980091067) (lf 981879284820557868) (lf 16980091067) (lf 16980091067)) (node (lf 1126021967331868826) (lf 7969840197942238478356) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 2056379))) (node (node (node (lf 204807) (lf 3277089) (lf 204807) (lf 204807)) (node (lf 103915728511141) (lf 1080977169327194190) (lf 103915728511141) (lf 103915728511141)) (node (lf 14564270279) (lf 8855446063959214129210) (lf 14564270279) (lf 14564270279)) (node (lf 134156258181316) (lf 8191327234213792120864) (lf 134156258181316) (lf 134156258181316))) (node (node (lf 3288604689) (lf 3490135) (lf 3288604689) (lf 3288604689)) (node (lf 12282388643) (lf 100067638165556) (lf 12282388643) (lf 12282388643)) (node (lf 131406606491791) (lf 846773493613166640) (lf 131406606491791) (lf 131406606491791)) (node (lf 7315497005) (lf 1153029269094957112) (lf 7315497005) (lf 7315497005))) (node (node (lf 14563877013) (lf 11543830572) (lf 14563877013) (lf 14563877013)) (node (lf 3825639449) (lf 131956428636256) (lf 3825639449) (lf 3825639449)) (node (lf 122610110882003) (lf 5903633721598635327502) (lf 122610110882003) (lf 122610110882003)) (lf 2056437)) (node (node (lf 6641602578041397330052) (lf 927840488345157684) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228358201) (lf 8264979113515059462196) (lf 4228358201) (lf 4228358201)) (node (lf 53332690034775) (lf 6936723451720333836310) (lf 53332690034775) (lf 53332690034775)) (lf 141304358953183))) (node (node (node (lf 1646725) (lf 3440941) (lf 1646725) (lf 1646725)) (node (lf 11879669903) (lf 1008926172224684122) (lf 11879669903) (lf 11879669903)) (node (lf 14698520779) (lf 9371954907919625748556) (lf 14698520779) (lf 14698520779)) (node (lf 1071984270166769830) (lf 1153018272770555942) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 3422724115) (lf 3359079) (lf 3422724115) (lf 3422724115)) (node (lf 93091568025198314593222676) (lf 119858981978166) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 101553901350691461164236816) (lf 972880880249536572) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7449927759) (lf 1153030368875036732) (lf 7449927759) (lf 7449927759))) (node (node (lf 120409073868939) (lf 14362402902) (lf 120409073868939) (lf 120409073868939)) (node (lf 32439015923739) (lf 8264952087519248678956) (lf 32439015923739) (lf 32439015923739)) (node (lf 9076798002144061571222) (lf 7969786151448175050766) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2072821)) (node (node (lf 2751782949) (lf 837769595309211702) (lf 2751782949) (lf 2751782949)) (node (lf 4765294659) (lf 9371927873127721943092) (lf 4765294659) (lf 4765294659)) (node (lf 123710025162959) (lf 8191246163922941165590) (lf 123710025162959) (lf 123710025162959)) (lf 141304291885296)))) (node (node (node (node (lf 1204359) (lf 3195149) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 963872583899070522) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 8265105215404137693238) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6510288977) (lf 7969741125347505913888) (lf 6510288977) (lf 6510288977))) (node (node (lf 11476787339) (lf 3350935) (lf 11476787339) (lf 11476787339)) (node (lf 3288703017) (lf 1144037459715145824) (lf 3288703017) (lf 3288703017)) (node (lf 130305886822541) (lf 8855446081551400173658) (lf 130305886822541) (lf 130305886822541)) (node (lf 909421) (lf 1153022671488221232) (lf 909421) (lf 909421))) (node (node (lf 10256777027746147745798) (lf 3359091) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638307581975) (lf 123158993305676) (lf 34638307581975) (lf 34638307581975)) (node (lf 712787) (lf 1152999579327774732) (lf 712787) (lf 712787)) (node (lf 141303419363537) (lf 8191291226307494019142) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 6509830161) (lf 17046741118) (lf 6509830161) (lf 6509830161)) (node (lf 33539064504365) (lf 8043699245025388494892) (lf 33539064504365) (lf 33539064504365)) (node (lf 119311374549144) (lf 7305631310497920057364) (lf 119311374549144) (lf 119311374549144)) (lf 13872496543863466164312))) (node (node (node (lf 1220741) (lf 3211543) (lf 1220741) (lf 1220741)) (node (lf 33538393350157) (lf 1035940073541779532) (lf 33538393350157) (lf 33538393350157)) (node (lf 4899528773) (lf 9371864826031473524794) (lf 4899528773) (lf 4899528773)) (node (lf 1153045214564909216) (lf 1153024869437767712) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 9961593089371192508422) (lf 3440975) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3691421747) (lf 100067101294636) (lf 3691421747) (lf 3691421747)) (node (lf 114912858300615) (lf 138001326563388) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941675) (lf 1153043562209460272) (lf 1941675) (lf 1941675))) (node (node (lf 2214797333) (lf 3416479) (lf 2214797333) (lf 2214797333)) (node (lf 135801968320663) (lf 126458199326806) (lf 135801968320663) (lf 135801968320663)) (node (lf 729109) (lf 7010609501709550452748) (lf 729109) (lf 729109)) (lf 9445818464106941382832)) (node (node (lf 88253503491431971867082756) (lf 1080958477495304236) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16980091053) (lf 9371954890327439704108) (lf 16980091053) (lf 16980091053)) (node (lf 794715) (lf 1153025968144105492) (lf 794715) (lf 794715)) (lf 141304224653501))) (node (node (node (lf 598033) (lf 3195173) (lf 598033) (lf 598033)) (node (lf 130304007577741) (lf 1144027564110495822) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638012101) (lf 9372026955618059157562) (lf 15638012101) (lf 15638012101)) (node (lf 134156257886372) (lf 1153049058693939232) (lf 134156257886372) (lf 134156257886372))) (node (node (lf 10805715087) (lf 3342681) (lf 10805715087) (lf 10805715087)) (node (lf 6863008549520194945170) (lf 117659824472116) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8781650092566125297806) (lf 846777891659677752) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175177901) (lf 1153035866164822072) (lf 16175177901) (lf 16175177901))) (node (node (lf 1269787) (lf 12080701492) (lf 1269787) (lf 1269787)) (node (lf 94300641405253634983526424) (lf 131956831289446) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 135804653084887) (lf 1153003977508569102) (lf 135804653084887) (lf 135804653084887)) (lf 2023603)) (node (node (lf 10847144904496058220550) (lf 1008905281637974068) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 4228325409) (lf 8043699249423435006004) (lf 4228325409) (lf 4228325409)) (node (lf 69825498701911) (lf 7969786155846221561878) (lf 69825498701911) (lf 69825498701911)) (lf 141304358756543))) (node (node (node (lf 1384601) (lf 3375413) (lf 1384601) (lf 1384601)) (node (lf 12819243151) (lf 1080983766396960858) (lf 12819243151) (lf 12819243151)) (node (lf 13893197963) (lf 981897976518230094) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642343) (lf 7010609516003201613862) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12013707411) (lf 3178857) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 12214796342) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178595529) (lf 140750105829436) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194319) (lf 1153043563014766652) (lf 16175194319) (lf 16175194319))) (node (node (lf 12684894363) (lf 14630838362) (lf 12684894363) (lf 12684894363)) (node (lf 94905178115550791936065562) (lf 7527091331768779194412) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1777753) (lf 1153022669206519822) (lf 1777753) (lf 1777753)) (lf 8523817079)) (node (node (lf 3288670245) (lf 981884783251111990) (lf 3288670245) (lf 3288670245)) (node (lf 13624729795) (lf 9371954894725486215220) (lf 13624729795) (lf 13624729795)) (node (lf 140202699612375) (lf 1153035863883120662) (lf 140202699612375) (lf 140202699612375)) (lf 141304157569248))))) (node (node (node (node (node (lf 155653) (lf 3293443) (lf 155653) (lf 155653)) (node (lf 7046897705) (lf 1080963975187660854) (lf 7046897705) (lf 7046897705)) (node (lf 11953832472922519257092) (lf 7896044233139708969014) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1144037465621479638) (lf 6789194537325686030362) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 1006739467) (lf 3359031) (lf 1006739467) (lf 1006739467)) (node (lf 12819193999) (lf 1135026961791287386) (lf 12819193999) (lf 12819193999)) (node (lf 44535388921869) (lf 9298239990318203011150) (lf 44535388921869) (lf 44535388921869)) (node (lf 66528037642281) (lf 1153030367398641702) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 12013756563) (lf 3359083) (lf 12013756563) (lf 12013756563)) (node (lf 6936804533563976614036) (lf 117660227125306) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 132506252353741) (lf 972886377807675462) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114718415) (lf 7969930293024530235454) (lf 17114718415) (lf 17114718415))) (node (node (lf 12684894357) (lf 16107044869) (lf 12684894357) (lf 12684894357)) (node (lf 105015911276699) (lf 819749698234925100) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510288969) (lf 1153030365788028942) (lf 6510288969) (lf 6510288969)) (lf 8523800663))) (node (node (node (lf 1597579) (lf 3162383) (lf 1597579) (lf 1597579)) (node (lf 11611234467) (lf 1080966174076698682) (lf 11611234467) (lf 11611234467)) (node (lf 127007486189767) (lf 981884782378696758) (lf 127007486189767) (lf 127007486189767)) (node (lf 141302345490649) (lf 7969786161343779700768) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 9887652990688889487364) (lf 3547567) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7583703081) (lf 1135033558995271782) (lf 7583703081) (lf 7583703081)) (node (lf 1062962225558880396) (lf 9298239996915272777818) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1007727) (lf 7674701315354766327856) (lf 1007727) (lf 1007727))) (node (node (lf 118209782145171) (lf 3252619) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091763) (lf 139651667968076) (lf 105015777091763) (lf 105015777091763)) (node (lf 14698602707) (lf 1153002877862707212) (lf 14698602707) (lf 14698602707)) (node (lf 132507057856689) (lf 1153040265150922822) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1335331) (lf 819749699107340332) (lf 1335331) (lf 1335331)) (node (lf 8389107757) (lf 8043744281021662281772) (lf 8389107757) (lf 8389107757)) (node (lf 6376087579) (lf 7674638249566820237332) (lf 6376087579) (lf 6376087579)) (lf 1024123))) (node (node (node (lf 188423) (lf 3162395) (lf 188423) (lf 188423)) (node (lf 90673421238057828838834188) (lf 1144026464464650316) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5973286981) (lf 8265105217603160948794) (lf 5973286981) (lf 5973286981)) (node (lf 811075) (lf 1153029267484344352) (lf 811075) (lf 811075))) (node (node (lf 1140973581) (lf 3260753) (lf 1140973581) (lf 1140973581)) (node (lf 3959840787) (lf 119858310889516) (lf 3959840787) (lf 3959840787)) (node (lf 114912858267791) (lf 846758100450377748) (lf 114912858267791) (lf 114912858267791)) (node (lf 1126030764565676202) (lf 1153024871048380472) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 5973155865) (lf 3383707) (lf 5973155865) (lf 5973155865)) (node (lf 9076653869361651826838) (lf 123159932829786) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106587159) (lf 1153035863212032012) (lf 48934106587159) (lf 48934106587159)) (lf 974947)) (node (node (lf 99517413499043) (lf 1135001673158066220) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523341879) (lf 6863008549512073887796) (lf 8523341879) (lf 8523341879)) (node (lf 8389353549) (lf 1153040261795479572) (lf 8389353549) (lf 8389353549)) (lf 1139548161054703804))) (node (node (node (lf 1187975) (lf 3211559) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486564) (lf 1080981567373705302) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5302231115) (lf 8265105227498765598796) (lf 5302231115) (lf 5302231115)) (node (lf 108203214782563297027211302) (lf 1153025969217847332) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 14026940557) (lf 3195229) (lf 14026940557) (lf 14026940557)) (node (lf 33538930286613) (lf 12080578612) (lf 33538930286613) (lf 33538930286613)) (node (lf 62127843434573) (lf 140749837197368) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980484269) (lf 1153043562746331192) (lf 16980484269) (lf 16980484269))) (node (node (lf 1270064576834265098) (lf 12483338298) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 101717040857240) (lf 138554572243056) (lf 101717040857240) (lf 101717040857240)) (node (lf 122609976631447) (lf 7969714093854136991758) (lf 122609976631447) (lf 122609976631447)) (lf 2007157)) (node (node (lf 127005875314855) (lf 98964099989511) (lf 127005875314855) (lf 127005875314855)) (node (lf 3825606689) (lf 8043744285419708792884) (lf 3825606689) (lf 3825606689)) (node (lf 69825364418639) (lf 7010609507207108591638) (lf 69825364418639) (lf 69825364418639)) (lf 9445881521099733975230)))) (node (node (node (node (lf 548875) (lf 3178761) (lf 548875) (lf 548875)) (node (lf 15637749927) (lf 1135007170716205110) (lf 15637749927) (lf 15637749927)) (node (lf 1630279) (lf 9371783759039157452854) (lf 1630279) (lf 1630279)) (node (lf 1843297) (lf 1153025968546758682) (lf 1843297) (lf 1843297))) (node (node (lf 1812062219) (lf 3277113) (lf 1812062219) (lf 1812062219)) (node (lf 855780697633505422) (lf 1135030259721961477) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 5167947789) (lf 8486511197877514797142) (lf 5167947789) (lf 5167947789)) (node (lf 16175145191) (lf 1153040263003439142) (lf 16175145191) (lf 16175145191))) (node (node (lf 3556974613) (lf 3285391) (lf 3556974613) (lf 3556974613)) (node (lf 9002857884217955877012) (lf 131953878499386) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8855446076609906966728) (lf 140754334449752) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129454063665) (lf 1153040264614051902) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 87971266199692) (lf 1089656) (lf 87971266199692) (lf 87971266199692)) (node (lf 9224227824150619963546) (lf 8043618180232095678508) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66526963769417) (lf 8191327224318187470862) (lf 66526963769417) (lf 66526963769417)) (lf 17114783975))) (node (node (node (lf 7158066364012550996100) (lf 3293455) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1532075) (lf 1135009369739460666) (lf 1532075) (lf 1532075)) (node (lf 127008023109831) (lf 1135007169977974838) (lf 127008023109831) (lf 127008023109831)) (node (lf 141302345490593) (lf 7305739403486046912544) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 9887797121270329483268) (lf 3293509) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11879686289) (lf 138547391594616) (lf 11879686289) (lf 11879686289)) (node (lf 44535523106831) (lf 9298240000213807661152) (lf 44535523106831) (lf 44535523106831)) (node (lf 811051) (lf 8191246178216592326704) (lf 811051) (lf 811051))) (node (node (lf 963870386017198214) (lf 3449251) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 135802505339063) (lf 126457662455886) (lf 135802505339063) (lf 135802505339063)) (node (lf 14698569875) (lf 1153009474932572172) (lf 14698569875) (lf 14698569875)) (node (lf 141303419314353) (lf 1153040265822011472) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 11476967587) (lf 918828891043889196) (lf 11476967587) (lf 11476967587)) (node (lf 139100906021045) (lf 9371909854331165917228) (lf 139100906021045) (lf 139100906021045)) (node (lf 122610245066907) (lf 7969822183543728963604) (lf 122610245066907) (lf 122610245066907)) (lf 2072827))) (node (node (node (lf 1237127) (lf 3178785) (lf 1237127) (lf 1237127)) (node (lf 103915460059301) (lf 1008919575289135182) (lf 103915460059301) (lf 103915460059301)) (node (lf 7047159881) (lf 8486484160886587736122) (lf 7047159881) (lf 7047159881)) (node (lf 16443580581) (lf 7969930276531855818784) (lf 16443580581) (lf 16443580581))) (node (node (lf 2214731789) (lf 3359063) (lf 2214731789) (lf 2214731789)) (node (lf 12148170915) (lf 11543707692) (lf 12148170915) (lf 12148170915)) (node (lf 122609439695047) (lf 846766896543399972) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584194605) (lf 8191210153817619808312) (lf 7584194605) (lf 7584194605))) (node (node (lf 14563877015) (lf 3539327) (lf 14563877015) (lf 14563877015)) (node (lf 31339772813353) (lf 138553095848026) (lf 31339772813353) (lf 31339772813353)) (node (lf 52232641372183) (lf 5903624714399380570126) (lf 52232641372183) (lf 52232641372183)) (lf 679987)) (node (node (lf 11611218085) (lf 819754097288069172) (lf 11611218085) (lf 11611218085)) (node (lf 17114325179) (lf 9371765743541136310324) (lf 17114325179) (lf 17114325179)) (node (lf 1024077) (lf 7305631311597431685142) (lf 1024077) (lf 1024077)) (lf 14093884496544902398014))) (node (node (node (lf 1187973) (lf 3326247) (lf 1187973) (lf 1187973)) (node (lf 8707709976289488437388) (lf 1135024762902249558) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5302214667) (lf 9298140910026889052236) (lf 5302214667) (lf 5302214667)) (node (lf 135805189808295) (lf 6789194543922755797030) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1204243) (lf 3318163) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 112162400469046) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 101553310987325458780586000) (lf 882808887701962812) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523751535) (lf 1153025970828460092) (lf 8523751535) (lf 8523751535))) (node (node (lf 14698111115) (lf 13825515598) (lf 14698111115) (lf 14698111115)) (node (lf 1531963) (lf 139654889193596) (lf 1531963) (lf 1531963)) (node (lf 135804116066455) (lf 7674593210272011567118) (lf 135804116066455) (lf 135804116066455)) (lf 1024117)) (node (node (lf 15503646887) (lf 1144013270325116980) (lf 15503646887) (lf 15503646887)) (node (lf 1441185969377509408) (lf 8265123228703135580212) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 123710025195735) (lf 1153025968278323222) (lf 123710025195735) (lf 123710025195735)) (lf 141304359002337)))) (node (node (node (node (lf 1204357) (lf 3293449) (lf 1204357) (lf 1204357)) (node (lf 12416589993) (lf 918836587625283642) (lf 12416589993) (lf 12416589993)) (node (lf 56630687883331) (lf 8486421108292781178934) (lf 56630687883331) (lf 56630687883331)) (node (lf 53332690018385) (lf 6789140497428692369440) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 11476770955) (lf 3440955) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176731336846) (lf 1144037459110920197) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 130306155323589) (lf 9298194958719975735382) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175145161) (lf 7969822198936891752496) (lf 16175145161) (lf 16175145161))) (node (node (lf 810731505810817156) (lf 3457393) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638441930775) (lf 113263388508236) (lf 34638441930775) (lf 34638441930775)) (node (lf 8855446076609906933904) (lf 5903597691702104670220) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 13577312604388730732592) (lf 1153040265016705092) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 103364831641740) (lf 16912523388) (lf 103364831641740) (lf 103364831641740)) (node (lf 4094124085) (lf 9297996777246626889772) (lf 4094124085) (lf 4094124085)) (node (lf 123159866687688) (lf 5903633724897170210836) (lf 123159866687688) (lf 123159866687688)) (lf 16577781943))) (node (node (node (lf 303109) (lf 3293461) (lf 303109) (lf 303109)) (node (lf 1417261) (lf 963882479503720524) (lf 1417261) (lf 1417261)) (node (lf 8486466157489772093574) (lf 8043699252721969889338) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 141302345375905) (lf 1153022670414479392) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 13758734477) (lf 3260743) (lf 13758734477) (lf 13758734477)) (node (lf 132503030833297) (lf 1144052852743716988) (lf 132503030833297) (lf 132503030833297)) (node (lf 100949364644900102929465358) (lf 1135033558257041510) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958125) (lf 1153035865627951152) (lf 1958125) (lf 1958125))) (node (node (lf 2214797335) (lf 3219847) (lf 2214797335) (lf 2214797335)) (node (lf 105015642841239) (lf 139651802185806) (lf 105015642841239) (lf 105015642841239)) (node (lf 679957) (lf 7305739392490930634764) (lf 679957) (lf 679957)) (node (lf 9445818464107210014896) (lf 1153043564893814872) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 801734203301724323) (lf 1008900883591462956) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 12685058221) (lf 9298140892434703007788) (lf 12685058221) (lf 12685058221)) (node (lf 1126021967331803290) (lf 8191201126827155750932) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 2072701))) (node (node (node (lf 204805) (lf 3293473) (lf 204805) (lf 204805)) (node (lf 97318390243469) (lf 113258758340686) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012103) (lf 9298167921729048674362) (lf 15638012103) (lf 15638012103)) (node (lf 134156258181284) (lf 8560262115688654241824) (lf 134156258181284) (lf 134156258181284))) (node (node (lf 5436088337) (lf 3178841) (lf 5436088337) (lf 5436088337)) (node (lf 12282388627) (lf 102266661453876) (lf 12282388627) (lf 12282388627)) (node (lf 8781650092566125297862) (lf 140749300326448) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974509) (lf 1153030368606601272) (lf 1974509) (lf 1974509))) (node (node (lf 12416458905) (lf 12080021509) (lf 12416458905) (lf 12416458905)) (node (lf 8120639541) (lf 15033368672) (lf 8120639541) (lf 8120639541)) (node (lf 119311441748167) (lf 7305586271203111387150) (lf 119311441748167) (lf 119311441748167)) (lf 2007251)) (node (node (lf 1368103) (lf 963869285364187188) (lf 1368103) (lf 1368103)) (node (lf 4228358193) (lf 8486340042399976734772) (lf 4228358193) (lf 4228358193)) (node (lf 53332690034767) (lf 7305658333195195957270) (lf 53332690034767) (lf 53332690034767)) (lf 141304358953151))) (node (node (node (lf 1253521) (lf 3457325) (lf 1253521) (lf 1253521)) (node (lf 12819243175) (lf 1008926169741606919) (lf 12819243175) (lf 12819243175)) (node (lf 13758980235) (lf 9372081008709192351820) (lf 13758980235) (lf 13758980235)) (node (lf 1108013067185733798) (lf 6936804525309719674918) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 1812127763) (lf 3424615) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740197) (lf 123157516910646) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085573325) (lf 999902478013808700) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523735119) (lf 1153035866433257532) (lf 8523735119) (lf 8523735119))) (node (node (lf 981886983751221386) (lf 14630469637) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 94905178124558541550665770) (lf 9297969755648862617644) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076770979996205891734) (lf 8191147080333092323342) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16980549813)) (node (node (lf 3288670247) (lf 918834388467810358) (lf 3288670247) (lf 3288670247)) (node (lf 13356277955) (lf 8486511179185817124916) (lf 13356277955) (lf 13356277955)) (node (lf 140202833862871) (lf 1153030366324899862) (lf 140202833862871) (lf 140202833862871)) (lf 141304291885280)))) (node (node (node (node (lf 1335431) (lf 3244301) (lf 1335431) (lf 1335431)) (node (lf 3959791659) (lf 981886982274367546) (lf 3959791659) (lf 3959791659)) (node (lf 98531217821732469624815622) (lf 8486466144289054965814) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510288929) (lf 1153012774809681952) (lf 6510288929) (lf 6510288929))) (node (node (lf 13624270987) (lf 3375425) (lf 13624270987) (lf 13624270987)) (node (lf 62125695672361) (lf 1080990363332509798) (lf 62125695672361) (lf 62125695672361)) (node (lf 1062963875027697860) (lf 9298167939321234718810) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 893027) (lf 7674692308155511570480) (lf 893027) (lf 893027))) (node (node (lf 84023517546404981246148614) (lf 3391859) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855654) (lf 126457528238156) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 745555) (lf 7231790286609372577804) (lf 745555) (lf 745555)) (node (lf 141303419363505) (lf 8560226107782356140102) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1297089471455625232) (lf 17046683655) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 68723570860085) (lf 8265060173910305767468) (lf 68723570860085) (lf 68723570860085)) (node (lf 1008925627905540248) (lf 7674566191972782178324) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 13872496543863466164280))) (node (node (node (lf 1351813) (lf 3227927) (lf 1351813) (lf 1351813)) (node (lf 33538124849165) (lf 1080976069681348684) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436416071) (lf 8043708259921224646714) (lf 5436416071) (lf 5436416071)) (node (lf 1153045214564843680) (lf 7674701306558673305632) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 13892722831) (lf 3457359) (lf 13892722831) (lf 13892722831)) (node (lf 3959857203) (lf 102266124582956) (lf 3959857203) (lf 3959857203)) (node (lf 122609573945547) (lf 846753702403866636) (lf 122609573945547) (lf 122609573945547)) (node (lf 1958091) (lf 1153049059767681072) (lf 1958091) (lf 1958091))) (node (node (lf 3825410069) (lf 3441021) (lf 3825410069) (lf 3825410069)) (node (lf 7010591510958326464662) (lf 131955757547606) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973254165) (lf 1153024868095590412) (lf 5973254165) (lf 5973254165)) (lf 9445818463007429755056)) (node (node (lf 10773096719422698307588) (lf 1080958477629521964) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1135011022429913260) (lf 9298194935630231552044) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6510305357) (lf 1153029266679037972) (lf 6510305357) (lf 6510305357)) (lf 1153060609606975724))) (node (node (node (lf 335897) (lf 3227941) (lf 335897) (lf 335897)) (node (lf 103915460010125) (lf 981902375571374166) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564335817) (lf 1144016568390189114) (lf 14564335817) (lf 14564335817)) (node (lf 1892455) (lf 7674638258362913259556) (lf 1892455) (lf 1892455))) (node (node (lf 11879456911) (lf 3359067) (lf 11879456911) (lf 11879456911)) (node (lf 1482805) (lf 119858847760436) (lf 1482805) (lf 1482805)) (node (lf 8781650092566125265038) (lf 846777893270290488) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2072813) (lf 8191327247407931654200) (lf 2072813) (lf 2072813))) (node (node (lf 50031738707987) (lf 12214255621) (lf 50031738707987) (lf 50031738707987)) (node (lf 101717107974313) (lf 15436021862) (lf 101717107974313) (lf 101717107974313)) (node (lf 122610110881943) (lf 1153006176531857422) (lf 122610110881943) (lf 122610110881943)) (lf 2056403)) (node (node (lf 88859811120682653817520134) (lf 1035926879268028468) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4228259873) (lf 8265060178308352278580) (lf 4228259873) (lf 4228259873)) (node (lf 69825498701903) (lf 1153018271696814102) (lf 69825498701903) (lf 69825498701903)) (lf 140204310257855))) (node (node (node (lf 1646745) (lf 3391797) (lf 1646745) (lf 1646745)) (node (lf 16040583345) (lf 119854821228549) (lf 16040583345) (lf 16040583345)) (node (lf 14698504387) (lf 9298140911126400680014) (lf 14698504387) (lf 14698504387)) (node (lf 62129454243913) (lf 8560136018197622521894) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14161191059) (lf 3211625) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447589) (lf 138550679928886) (lf 103916265447589) (lf 103916265447589)) (node (lf 132506252353743) (lf 140754334220348) (lf 132506252353743) (lf 132506252353743)) (node (lf 1974511) (lf 1153049060572987452) (lf 1974511) (lf 1974511))) (node (node (lf 10403094669) (lf 15033475168) (lf 10403094669) (lf 10403094669)) (node (lf 94905178124557991190806554) (lf 7896026213243641315372) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510288983) (lf 7010609502809062080526) (lf 6510288983) (lf 6510288983)) (lf 8121147495)) (node (node (lf 3825541157) (lf 1008906381015384118) (lf 3825541157) (lf 3825541157)) (node (lf 14161600707) (lf 9298194940028278063156) (lf 14161600707) (lf 14161600707)) (node (lf 140202699612367) (lf 8560262110191096102934) (lf 140202699612367) (lf 140202699612367)) (lf 3162371))))) (node (node (node (node (node (lf 90119) (lf 3416479) (lf 90119) (lf 90119)) (node (lf 11342766245) (lf 100064484589622) (lf 11342766245) (lf 11342766245)) (node (lf 13758931139) (lf 8043618185729653817398) (lf 13758931139) (lf 13758931139)) (node (lf 1144037465621479630) (lf 7969786158045244817434) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 1812045835) (lf 3408183) (lf 1812045835) (lf 1812045835)) (node (lf 12819161231) (lf 1135026961925505114) (lf 12819161231) (lf 12819161231)) (node (lf 5436448837) (lf 8486484176279750525014) (lf 5436448837) (lf 5436448837)) (node (lf 13282160193960348811304) (lf 8191291208715307974694) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 14161240211) (lf 3391851) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 119859250413626) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709085556881) (lf 140754334302278) (lf 123709085556881) (lf 123709085556881)) (node (lf 2089199) (lf 8191291221909447508030) (lf 2089199) (lf 2089199))) (node (node (lf 12684894349) (lf 16107044871) (lf 12684894349) (lf 12684894349)) (node (lf 105015911211163) (lf 9297978762848117375020) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120967257) (lf 8191291195521168441358) (lf 8120967257) (lf 8120967257)) (lf 8523800631))) (node (node (node (lf 1335443) (lf 3211535) (lf 1335443) (lf 1335443)) (node (lf 12550774955) (lf 1080966174210916410) (lf 12550774955) (lf 12550774955)) (node (lf 127008023060679) (lf 8855446061760190873654) (lf 127008023060679) (lf 127008023060679)) (node (lf 123710025179297) (lf 8191147090228696973344) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 9887797105876965343236) (lf 3178821) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7583703057) (lf 1144040758250029158) (lf 7583703057) (lf 7583703057)) (node (lf 1062963875027648652) (lf 1135026961187274842) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 909387) (lf 7969849220534656024624) (lf 909387) (lf 909387))) (node (node (lf 819738705199775878) (lf 3375481) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101717107957911) (lf 117661569302606) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430134467) (lf 6493974566855176880140) (lf 14430134467) (lf 14430134467)) (node (lf 141303419347153) (lf 1153043563685855302) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 2617548835) (lf 819749699241558060) (lf 2617548835) (lf 2617548835)) (node (lf 68723570810925) (lf 8265105209906579554348) (lf 68723570810925) (lf 68723570810925)) (node (lf 6107521051) (lf 1153018271562596372) (lf 6107521051) (lf 6107521051)) (lf 1040507))) (node (node (node (lf 319495) (lf 3195163) (lf 319495) (lf 319495)) (node (lf 90673421238059478307602444) (lf 1144026464598868044) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7047028805) (lf 8486466146488078221370) (lf 7047028805) (lf 7047028805)) (node (lf 811043) (lf 7969885240535582031904) (lf 811043) (lf 811043))) (node (node (lf 2214731791) (lf 3342673) (lf 2214731791) (lf 2214731791)) (node (lf 92484965266054652776169490) (lf 123156845821996) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 131406606508239) (lf 846759199962005526) (lf 131406606508239) (lf 131406606508239)) (node (lf 1941613) (lf 7231979461982978293816) (lf 1941613) (lf 1941613))) (node (node (lf 10268893333) (lf 3408255) (lf 10268893333) (lf 10268893333)) (node (lf 9076653868811560468630) (lf 126458467762266) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232775721031) (lf 1153040261258608652) (lf 52232775721031) (lf 52232775721031)) (lf 974931)) (node (node (lf 11611185315) (lf 1144008872278605868) (lf 11611185315) (lf 11611185315)) (node (lf 69823216705591) (lf 8043600170231632674868) (lf 69823216705591) (lf 69823216705591)) (node (lf 794701) (lf 1153043560330412052) (lf 794701) (lf 794701)) (lf 2089087))) (node (node (node (lf 1253511) (lf 3227943) (lf 1253511) (lf 1253511)) (node (lf 8707655931444491223180) (lf 117655797940229) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107537483) (lf 9371909871923351961676) (lf 6107537483) (lf 6107537483)) (node (lf 131407277777095) (lf 8191291207615796346916) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11879587985) (lf 3162463) (lf 11879587985) (lf 11879587985)) (node (lf 31339638464533) (lf 138550545711156) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192783) (lf 140749837393976) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906480301) (lf 1153049060304551992) (lf 15906480301) (lf 15906480301))) (node (node (lf 12550627475) (lf 12483354682) (lf 12550627475) (lf 12550627475)) (node (lf 833265998702641304) (lf 139654083887216) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 118211661586583) (lf 8191075022739054264334) (lf 118211661586583) (lf 118211661586583)) (lf 8389599349)) (node (node (lf 12282290339) (lf 1135006070465789957) (lf 12282290339) (lf 12282290339)) (node (lf 1441185969646010416) (lf 8265105214304626065460) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 12913153249393756520526) (lf 8191201127926667378710) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 9445881521099197104318)))) (node (node (node (node (lf 286739) (lf 3211529) (lf 286739) (lf 286739)) (node (lf 11879653541) (lf 1144014369836744758) (lf 11879653541) (lf 11879653541)) (node (lf 56630151028807) (lf 7600977392753112088630) (lf 56630151028807) (lf 56630151028807)) (node (lf 6510338137) (lf 1153035864151556122) (lf 6510338137) (lf 6510338137))) (node (node (lf 2885902347) (lf 3326265) (lf 2885902347) (lf 2885902347)) (node (lf 1071961176731369638) (lf 1135030260326170720) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 114912724082885) (lf 8855446079352376918102) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257833) (lf 1153043561538371622) (lf 15638257833) (lf 15638257833))) (node (node (lf 10182836929063844724740) (lf 3375473) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857885867424645268) (lf 12483231802) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8265082710607389065360) (lf 140752387334238) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13577312605488510992464) (lf 1153043563148984382) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 103364831690900) (lf 983047) (lf 103364831690900) (lf 103364831690900)) (node (lf 9224218816401005428890) (lf 8264979109117012951084) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 103972048137830297584074776) (lf 1153040261392826382) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 17114783959))) (node (node (node (lf 1089541) (lf 3326223) (lf 1089541) (lf 1089541)) (node (lf 1400971) (lf 1144016568860000314) (lf 1400971) (lf 1400971)) (node (lf 7896134315035445444742) (lf 1144014369366933558) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 141302345441489) (lf 7674674284960909033504) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 13758472331) (lf 3342661) (lf 13758472331) (lf 13758472331)) (node (lf 16174686381) (lf 138547525812344) (lf 16174686381) (lf 16174686381)) (node (lf 52232238784527) (lf 9372026976508780085344) (lf 52232238784527) (lf 52232238784527)) (node (lf 1007659) (lf 1153030368069730352) (lf 1007659) (lf 1007659))) (node (node (lf 963870385950048390) (lf 3473785) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107859607) (lf 131955220676686) (lf 101717107859607) (lf 101717107859607)) (node (lf 981902380672499858) (lf 1153011673955860492) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 132506789224625) (lf 8560289163674697580624) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12013838499) (lf 927836090298646572) (lf 12013838499) (lf 12013838499)) (node (lf 12685107373) (lf 8265123224305089069100) (lf 12685107373) (lf 12685107373)) (node (lf 122610245001371) (lf 1153022669609173012) (lf 122610245001371) (lf 122610245001371)) (lf 2089211))) (node (node (node (lf 1368199) (lf 3211553) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 1035941173053407310) (lf 95119232770189) (lf 95119232770189)) (node (lf 13490512069) (lf 9371927876426256826426) (lf 13490512069) (lf 13490512069)) (node (lf 15637979301) (lf 8191291205416773091360) (lf 15637979301) (lf 15637979301))) (node (node (lf 3288473613) (lf 3408215) (lf 3288473613) (lf 3288473613)) (node (lf 12148170899) (lf 138550008840236) (lf 12148170899) (lf 12148170899)) (node (lf 122609439694991) (lf 846767996055027750) (lf 122609439694991) (lf 122609439694991)) (node (lf 8389501005) (lf 1153025970560024632) (lf 8389501005) (lf 8389501005))) (node (node (lf 10805780629) (lf 131950455947269) (lf 10805780629) (lf 10805780629)) (node (lf 66524279136309) (lf 139652607492186) (lf 66524279136309) (lf 66524279136309)) (node (lf 103367511432038939215151174) (lf 8191020979543525720078) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 111830139851395718072385586)) (node (node (lf 12148088997) (lf 837768495797583924) (lf 12148088997) (lf 12148088997)) (node (lf 17114325175) (lf 7527109350565335220276) (lf 17114325175) (lf 17114325175)) (node (lf 1567320846489043020) (lf 7674566193072293806102) (lf 1567320846489043020) (lf 1567320846489043020)) (lf 14093884496544365527102))) (node (node (node (lf 1253509) (lf 3375405) (lf 1253509) (lf 1253509)) (node (lf 11879669927) (lf 1144031962157006934) (lf 11879669927) (lf 11879669927)) (node (lf 13893214411) (lf 9371927886321861476428) (lf 13893214411) (lf 13893214411)) (node (lf 1108016365787996358) (lf 7674638259462424887334) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 1543675923) (lf 3342687) (lf 1543675923) (lf 1543675923)) (node (lf 93091568007182266614972436) (lf 113261912113206) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 101553901283135817486237712) (lf 891816086956720188) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584211023) (lf 7969876248729490063420) (lf 7584211023) (lf 7584211023))) (node (node (lf 14698373275) (lf 13825531982) (lf 14698373275) (lf 14698373275)) (node (lf 33539064487963) (lf 6862999537914772619308) (lf 33539064487963) (lf 33539064487963)) (node (lf 9076798002144061571270) (lf 1153012773601722382) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8389566517)) (node (node (lf 8486322021408760414342) (lf 1144013270459334708) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1441184869865881632) (lf 981883682867068980) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 123710025195727) (lf 1153029266813255702) (lf 123710025195727) (lf 123710025195727)) (lf 141304358904033)))) (node (node (node (node (lf 1597573) (lf 3326217) (lf 1597573) (lf 1597573)) (node (lf 15637815465) (lf 927843786880041018) (lf 15637815465) (lf 15637815465)) (node (lf 56630687948871) (lf 918834387595395126) (lf 56630687948871) (lf 56630687948871)) (node (lf 53332690018337) (lf 7305649331493499338784) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 13624254603) (lf 3473723) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176328683662) (lf 1144037459580928096) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 114912724033677) (lf 9298239994716249522262) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175145129) (lf 8191183127821809025072) (lf 16175145129) (lf 16175145129))) (node (node (lf 1237015) (lf 3482023) (lf 1237015) (lf 1237015)) (node (lf 31339772698647) (lf 117661435084876) (lf 31339772698647) (lf 31339772698647)) (node (lf 8855446076609772716176) (lf 6493893502061884063756) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 141303419363561) (lf 1153043563551637572) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1318945) (lf 16912449543) (lf 1318945) (lf 1318945)) (node (lf 4094124077) (lf 9371783753541599313964) (lf 4094124077) (lf 4094124077)) (node (lf 1008925627905540248) (lf 6789077440436839301140) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 16577650871))) (node (node (node (lf 565253) (lf 3326229) (lf 565253) (lf 565253)) (node (lf 33538393350181) (lf 981896878013235276) (lf 33538393350181) (lf 33538393350181)) (node (lf 8486466157489704943750) (lf 8265060181606887161914) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1153045214564909264) (lf 7969840204539308245024) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 7527046280383705464964) (lf 3293511) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1080961228892078224) (lf 1144052852877934716) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 100949364644900102929432590) (lf 9372081023002843512934) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2056429) (lf 8191327243009885143088) (lf 2056429) (lf 2056429))) (node (node (lf 3825410071) (lf 3375485) (lf 3825410071) (lf 3825410071)) (node (lf 100617327796375) (lf 119861129461846) (lf 100617327796375) (lf 100617327796375)) (node (lf 5570600981) (lf 8560117989505461846028) (lf 5570600981) (lf 5570600981)) (node (lf 8892402629997261095088) (lf 1153049062452035672) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1351717) (lf 1035922481221517356) (lf 1351717) (lf 1351717)) (node (lf 139100905971885) (lf 9371927868729675431980) (lf 139100905971885) (lf 139100905971885)) (node (lf 1126020317460381850) (lf 1153024868632461332) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 14020088513050675347516))) (node (node (node (lf 204817) (lf 3326241) (lf 204817) (lf 204817)) (node (lf 103915728511117) (lf 1135020364721520718) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399365) (lf 9371954898024021098554) (lf 14027399365) (lf 14027399365)) (node (lf 129757942939812) (lf 1153040262600785952) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 5436219409) (lf 3227993) (lf 5436219409) (lf 5436219409)) (node (lf 12550824099) (lf 112162266251316) (lf 12550824099) (lf 12550824099)) (node (lf 8191291231262545068174) (lf 140749300523056) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980517101) (lf 7969930289725995352120) (lf 16980517101) (lf 16980517101))) (node (node (lf 14563942553) (lf 12080685108) (lf 14563942553) (lf 14563942553)) (node (lf 8120639529) (lf 138553498501216) (lf 8120639529) (lf 8120639529)) (node (lf 119311441748119) (lf 7969669057857863204878) (lf 119311441748119) (lf 119311441748119)) (lf 2007219)) (node (node (lf 56628540153895) (lf 981883683739484212) (lf 56628540153895) (lf 56628540153895)) (node (lf 4228358177) (lf 9297996781644673400884) (lf 4228358177) (lf 4228358177)) (node (lf 69825498701915) (lf 1153012774138593302) (lf 69825498701915) (lf 69825498701915)) (lf 141304358887647))) (node (node (node (lf 1384593) (lf 3309873) (lf 1384593) (lf 1384593)) (node (lf 11879637135) (lf 1008926172358901850) (lf 11879637135) (lf 11879637135)) (node (lf 13893198019) (lf 8265105228598277226574) (lf 13893198019) (lf 13893198019)) (node (lf 1108016365720617126) (lf 8560118003799113007142) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10134659219) (lf 3457383) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740181) (lf 126456051843126) (lf 101716973740181) (lf 101716973740181)) (node (lf 132505178595533) (lf 1044938474623098940) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194343) (lf 8191327249606954909756) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805797013) (lf 14630821978) (lf 10805797013) (lf 10805797013)) (node (lf 94905178124558541550665754) (lf 9371756731943835041836) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076798002144061472918) (lf 1153018271159943182) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2007221)) (node (node (lf 3825541159) (lf 918834388602028086) (lf 3825541159) (lf 3825541159)) (node (lf 13624713411) (lf 8855446060660679245876) (lf 13624713411) (lf 13624713411)) (node (lf 140202833862863) (lf 7969930271034297679894) (lf 140202833862863) (lf 140202833862863)) (lf 1157564759124345056)))) (node (node (node (node (lf 1597575) (lf 3260685) (lf 1597575) (lf 1597575)) (node (lf 3959775267) (lf 981886982408585274) (lf 3959775267) (lf 3959775267)) (node (lf 98531217821735768226848774) (lf 9298122883533751631926) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6510223393) (lf 6789194540624220913696) (lf 6510223393) (lf 6510223393))) (node (node (lf 11476885643) (lf 3408193) (lf 11476885643) (lf 11476885643)) (node (lf 3288702993) (lf 1080990361923141639) (lf 3288702993) (lf 3288702993)) (node (lf 936861435992506508) (lf 9371954915616207143002) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1007725) (lf 7969840213335401267248) (lf 1007725) (lf 1007725))) (node (node (lf 10256777044238889312262) (lf 3424627) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 93696104730989123407855638) (lf 131955086458956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 680003) (lf 7674512144379207122956) (lf 680003) (lf 680003)) (node (lf 132507191877809) (lf 1153035867104346182) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 15100813465) (lf 17046757502) (lf 15100813465) (lf 15100813465)) (node (lf 68723570860077) (lf 918828890037256236) (lf 68723570860077) (lf 68723570860077)) (node (lf 123159866572952) (lf 8191075026037589147668) (lf 123159866572952) (lf 123159866572952)) (lf 13872496543863466033208))) (node (node (node (lf 1613957) (lf 3277079) (lf 1613957) (lf 1613957)) (node (lf 90671650296583557193433100) (lf 112159246712908) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5973286983) (lf 8265069188806141919290) (lf 5973286983) (lf 5973286983)) (node (lf 9445746397715736690848) (lf 7969849211738563002400) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 13892706443) (lf 3178833) (lf 13892706443) (lf 13892706443)) (node (lf 3959873587) (lf 112161729380396) (lf 3959873587) (lf 3959873587)) (node (lf 114912858300559) (lf 140746884407308) (lf 114912858300559) (lf 114912858300559)) (node (lf 1958059) (lf 7010609525898806263864) (lf 1958059) (lf 1958059))) (node (node (lf 5972893717) (lf 3473789) (lf 5972893717) (lf 5972893717)) (node (lf 9076653869361651925158) (lf 14362280022) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 565269) (lf 1153025967607234572) (lf 565269) (lf 565269)) (lf 974965)) (node (node (lf 10773132748219717271556) (lf 94567060668460) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1564735) (lf 9371981911925203976236) (lf 1564735) (lf 1564735)) (node (lf 8389402715) (lf 8191246162823429537812) (lf 8389402715) (lf 8389402715)) (lf 9445872513900345131196))) (node (node (node (lf 598041) (lf 3260709) (lf 598041) (lf 598041)) (node (lf 130304812884133) (lf 1008923973201428566) (lf 130304812884133) (lf 130304812884133)) (node (lf 15638077641) (lf 9372080998813587701818) (lf 15638077641) (lf 15638077641)) (node (lf 57731273252903) (lf 1153018272636338212) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14026940559) (lf 3391835) (lf 14026940559) (lf 14026940559)) (node (lf 31339638579221) (lf 123157382692916) (lf 31339638579221) (lf 31339638579221)) (node (lf 8781650092016033906830) (lf 855785090914435128) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941709) (lf 8560262128882793775160) (lf 1941709) (lf 1941709))) (node (node (lf 50031738707979) (lf 12214902838) (lf 50031738707979) (lf 50031738707979)) (node (lf 101717107974297) (lf 138553901154406) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804250415303) (lf 6493974567954688507918) (lf 135804250415303) (lf 135804250415303)) (lf 2056371)) (node (node (lf 10847144912192706764806) (lf 1035926879402246196) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 4094107697) (lf 9371864822732938641460) (lf 4094107697) (lf 4094107697)) (node (lf 52232909938767) (lf 6936804516513626652694) (lf 52232909938767) (lf 52232909938767)) (lf 140203773386943))) (node (node (node (lf 1646761) (lf 3424565) (lf 1646761) (lf 1646761)) (node (lf 16040468623) (lf 119855693889626) (lf 16040468623) (lf 16040468623)) (node (lf 14698504331) (lf 9298167932724164952142) (lf 14698504331) (lf 14698504331)) (node (lf 66527500755017) (lf 1153024869840420902) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10403111059) (lf 3260777) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447573) (lf 139650191573046) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709085573265) (lf 972881979761164350) (lf 123709085573265) (lf 123709085573265)) (node (lf 17114718439) (lf 1153029269497610302) (lf 17114718439) (lf 17114718439))) (node (node (lf 12684845205) (lf 15033491552) (lf 12684845205) (lf 12684845205)) (node (lf 105016045559979) (lf 8043600165833586163756) (lf 105016045559979) (lf 105016045559979)) (node (lf 8120901719) (lf 1153024868229808142) (lf 8120901719) (lf 8120901719)) (lf 8121147479)) (node (node (lf 7046766629) (lf 1008906381149601846) (lf 7046766629) (lf 7046766629)) (node (lf 14161633475) (lf 1135006070466347060) (lf 14161633475) (lf 14161633475)) (node (lf 140202699579599) (lf 1153040261929697302) (lf 140202699579599) (lf 140202699579599)) (lf 3187075))))) (node (node (node (node (node (lf 155659) (lf 3547567) (lf 155659) (lf 155659)) (node (lf 11879653543) (lf 100064618807350) (lf 11879653543) (lf 11879653543)) (node (lf 13758963909) (lf 8264979114614571089974) (lf 13758963909) (lf 13758963909)) (node (lf 1144037465621446862) (lf 1153018271965249562) (lf 1144037465621446862) (lf 1144037465621446862))) (node (node (lf 2885787659) (lf 3424567) (lf 2885787659) (lf 2885787659)) (node (lf 16040386703) (lf 1144034161046044762) (lf 16040386703) (lf 16040386703)) (node (lf 44535388872717) (lf 981902374564741206) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282196222757367775272) (lf 1153035864956862502) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 7748434236364146507923) (lf 3441003) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 123157785346106) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 132506252353737) (lf 999917871176597592) (lf 132506252353737) (lf 132506252353737)) (node (lf 1958095) (lf 1153035866567475262) (lf 1958095) (lf 1958095))) (node (node (lf 12684796045) (lf 16107233392) (lf 12684796045) (lf 12684796045)) (node (lf 9224227824150620029098) (lf 7527109346167288709164) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8120901705) (lf 8560226076996030562318) (lf 8120901705) (lf 8120901705)) (lf 7986798679))) (node (node (node (lf 1597587) (lf 3244303) (lf 1597587) (lf 1597587)) (node (lf 11611234443) (lf 102263642062906) (lf 11611234443) (lf 11611234443)) (node (lf 118211393151171) (lf 9298167919530025418806) (lf 118211393151171) (lf 118211393151171)) (node (lf 141302345490641) (lf 1153018272367902752) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 81000834017446539126980612) (lf 3195205) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124826914660876304) (lf 1135039056419192944) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1695823) (lf 9372081016405773746266) (lf 1695823) (lf 1695823)) (node (lf 909355) (lf 1153025970023153712) (lf 909355) (lf 909355))) (node (node (lf 963853893275631750) (lf 3408249) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015777091751) (lf 119860592590926) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430134419) (lf 6789122472035066576908) (lf 14430134419) (lf 14430134419)) (node (lf 132507057660081) (lf 1153049061244076102) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3422871587) (lf 837764097751072812) (lf 3422871587) (lf 3422871587)) (node (lf 103916399665325) (lf 963864886311043116) (lf 103916399665325) (lf 103916399665325)) (node (lf 104576584825607806998102042) (lf 7010591491709087449108) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 1007707))) (node (node (node (lf 581639) (lf 3244315) (lf 581639) (lf 581639)) (node (lf 103915728511147) (lf 963883579015348302) (lf 103915728511147) (lf 103915728511147)) (node (lf 5973352521) (lf 9371909862027747311674) (lf 5973352521) (lf 5973352521)) (node (lf 15906709701) (lf 8191246169420499304480) (lf 15906709701) (lf 15906709701))) (node (node (lf 3288473615) (lf 3391829) (lf 3288473615) (lf 3288473615)) (node (lf 12282405043) (lf 126455380754476) (lf 12282405043) (lf 12282405043)) (node (lf 122609573945487) (lf 846761398985261082) (lf 122609573945487) (lf 122609573945487)) (node (lf 8389533805) (lf 7674701319752812838968) (lf 8389533805) (lf 8389533805))) (node (node (lf 10805780631) (lf 3441023) (lf 10805780631) (lf 10805780631)) (node (lf 1515577) (lf 131956025983066) (lf 1515577) (lf 1515577)) (node (lf 52232775720983) (lf 1153043559793541132) (lf 52232775720983) (lf 52232775720983)) (lf 974899)) (node (node (lf 12148056227) (lf 1144008872412823596) (lf 12148056227) (lf 12148056227)) (node (lf 12819325111) (lf 8264961099116549947444) (lf 12819325111) (lf 12819325111)) (node (lf 1024097) (lf 1153049057888632852) (lf 1024097) (lf 1024097)) (lf 14093884496544902529118))) (node (node (node (lf 1384583) (lf 3260711) (lf 1384583) (lf 1384583)) (node (lf 8707709976289488486540) (lf 117656804851798) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5302214723) (lf 8265123241897275113548) (lf 5302214723) (lf 5302214723)) (node (lf 128108608413863) (lf 1153035864822644772) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14027071633) (lf 3244383) (lf 14027071633) (lf 14027071633)) (node (lf 33538661720085) (lf 139650057355316) (lf 33538661720085) (lf 33538661720085)) (node (lf 62128917192781) (lf 140754334187576) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 7969849227131725791292) (lf 1957999) (lf 1957999))) (node (node (lf 14698111123) (lf 13691297868) (lf 14698111123) (lf 14698111123)) (node (lf 101717040758936) (lf 16912449656) (lf 101717040758936) (lf 101717040758936)) (node (lf 122609976533143) (lf 1153009475066789902) (lf 122609976533143) (lf 122609976533143)) (lf 991349)) (node (node (lf 15503515811) (lf 1135006071070359604) (lf 15503515811) (lf 15503515811)) (node (lf 1441185969646010400) (lf 9298122882434240004148) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 12913288357932669026390) (lf 1153024868766679062) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 9408965512754617893054)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227913) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 1144014369970962486) (lf 12416524453) (lf 12416524453)) (node (lf 47834057990211) (lf 8043699250522946633782) (lf 47834057990211) (lf 47834057990211)) (node (lf 6510338129) (lf 1153040262198132762) (lf 6510338129) (lf 6510338129))) (node (node (lf 9597722763) (lf 3359035) (lf 9597722763) (lf 9597722763)) (node (lf 1071953479747289230) (lf 1135030259721961479) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 114912724082829) (lf 9298167937122211463254) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789404873) (lf 7010591507102250238000) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 12147925139) (lf 3408241) (lf 12147925139) (lf 12147925139)) (node (lf 1499191) (lf 138550948364346) (lf 1499191) (lf 1499191)) (node (lf 8855378520966094717072) (lf 140754334498910) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13577312605488510992432) (lf 1153030369411907652) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 103364831690892) (lf 1106040) (lf 103364831690892) (lf 103364831690892)) (node (lf 9224227823600260169882) (lf 8486340038001930223660) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709622509769) (lf 1153043559927758862) (lf 123709622509769) (lf 123709622509769)) (lf 17114783927))) (node (node (node (lf 106501) (lf 3195157) (lf 106501) (lf 106501)) (node (lf 12550758563) (lf 1144016568994218042) (lf 12550758563) (lf 12550758563)) (node (lf 8486430125394151096454) (lf 7600977394952135344186) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 123709622460577) (lf 7969822190140798730272) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 11611021453) (lf 3162439) (lf 11611021453) (lf 11611021453)) (node (lf 16174686377) (lf 139646903238776) (lf 16174686377) (lf 16174686377)) (node (lf 52232104501263) (lf 9372081019704308629600) (lf 52232104501263) (lf 52232104501263)) (node (lf 614443) (lf 7969930285327948841008) (lf 614443) (lf 614443))) (node (node (lf 1253401) (lf 3539321) (lf 1253401) (lf 1253401)) (node (lf 135802102669463) (lf 13825409102) (lf 135802102669463) (lf 135802102669463)) (node (lf 729171) (lf 7674638245168773726220) (lf 729171) (lf 729171)) (node (lf 141303419117745) (lf 1153043564356943952) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 11476983971) (lf 963864887317676076) (lf 11476983971) (lf 11476983971)) (node (lf 139100906021037) (lf 8486484153190006341676) (lf 139100906021037) (lf 139100906021037)) (node (lf 1126021967331868874) (lf 7231970434992514236436) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 2056411))) (node (node (node (lf 1630343) (lf 3244321) (lf 1630343) (lf 1630343)) (node (lf 103915460059277) (lf 1080977169192976462) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027399367) (lf 8486511182484352008250) (lf 14027399367) (lf 14027399367)) (node (lf 16443285669) (lf 1153035864554209312) (lf 16443285669) (lf 16443285669))) (node (node (lf 5435957261) (lf 3424599) (lf 5435957261) (lf 5435957261)) (node (lf 12550856883) (lf 139649520484396) (lf 12550856883) (lf 12550856883)) (node (lf 122609439662223) (lf 140754334040102) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389500973) (lf 7969876246530466807864) (lf 8389500973) (lf 8389500973))) (node (node (lf 12416393365) (lf 138547525812229) (lf 12416393365) (lf 12416393365)) (node (lf 8120639543) (lf 126458870415456) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038939215151126) (lf 1153002877996924942) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2023669)) (node (node (lf 12148121765) (lf 918833289090400308) (lf 12148121765) (lf 12148121765)) (node (lf 139650796044470) (lf 8043618184630142189620) (lf 139650796044470) (lf 139650796044470)) (node (lf 1826911) (lf 1153009475603660822) (lf 1826911) (lf 1826911)) (lf 115457101795695841518534718))) (node (node (node (lf 1384581) (lf 3391789) (lf 1384581) (lf 1384581)) (node (lf 12819243179) (lf 1008926169741606917) (lf 12819243179) (lf 12819243179)) (node (lf 13758980291) (lf 9298167931624653324364) (lf 13758980291) (lf 13758980291)) (node (lf 1108016365787996326) (lf 8560081975002093977638) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 1812111379) (lf 3514795) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025196665124454420) (lf 117659958689846) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 101553901350691461298454544) (lf 936852083230507068) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523735143) (lf 1153029269363392572) (lf 8523735143) (lf 8523735143))) (node (node (lf 120409073868947) (lf 14362386518) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576115739) (lf 8043591158634331406380) (lf 34638576115739) (lf 34638576115739)) (node (lf 8191327264458147414166) (lf 7674638246268285353998) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 958517)) (node (node (lf 1384489) (lf 837769595174993974) (lf 1384489) (lf 1384489)) (node (lf 1597507) (lf 9298140896832749518900) (lf 1597507) (lf 1597507)) (node (lf 140202833862875) (lf 7969885235038023893014) (lf 140202833862875) (lf 140202833862875)) (lf 141304224686305)))) (node (node (node (node (lf 1138823) (lf 3178765) (lf 1138823) (lf 1138823)) (node (lf 15637881001) (lf 963872583764852794) (lf 15637881001) (lf 15637881001)) (node (lf 98530627489893313900199942) (lf 8043708257722201391158) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332689952801) (lf 1153011675298037792) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 10403045515) (lf 3522875) (lf 10403045515) (lf 10403045515)) (node (lf 1450033) (lf 1144037459110920199) (lf 1450033) (lf 1450033)) (node (lf 130306155323533) (lf 9372081014206750490710) (lf 130306155323533) (lf 130306155323533)) (node (lf 1080992019110232232) (lf 8560118009296671146032) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10256632912558071889926) (lf 3539313) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 34638307680279) (lf 119860458373196) (lf 34638307680279) (lf 34638307680279)) (node (lf 1728595) (lf 7674485122781442850828) (lf 1728595) (lf 1728595)) (node (lf 132507192074417) (lf 1153049061109858372) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6509830169) (lf 16912539772) (lf 6509830169) (lf 6509830169)) (node (lf 8389107771) (lf 7896125292435443646508) (lf 8389107771) (lf 8389107771)) (node (lf 123159866687640) (lf 6789122476433113088020) (lf 123159866687640) (lf 123159866687640)) (lf 66527500640313))) (node (node (node (lf 1155205) (lf 3162391) (lf 1155205) (lf 1155205)) (node (lf 26941055082509) (lf 1008918475777507404) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646665) (lf 8486421110491804434490) (lf 1646665) (lf 1646665)) (node (lf 1013431976446263456) (lf 8191201133424225517600) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1215980696489771014) (lf 3342663) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 1466419) (lf 98967589650476) (lf 1466419) (lf 1466419)) (node (lf 100949364644899552838074382) (lf 9372081028500401651824) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941707) (lf 1153040263674527792) (lf 1941707) (lf 1941707))) (node (node (lf 5972893719) (lf 3391869) (lf 5972893719) (lf 5972893719)) (node (lf 105015642742935) (lf 123159664394326) (lf 105015642742935) (lf 105015642742935)) (node (lf 729157) (lf 1153022669072302092) (lf 729157) (lf 729157)) (node (lf 9445818464107209818288) (lf 1153049062854688862) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 29140078370853) (lf 1035922481355735084) (lf 29140078370853) (lf 29140078370853)) (node (lf 16980091061) (lf 9298167914032467279916) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956382669815962) (lf 8191210134026410508308) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 141304224719037))) (node (node (node (lf 335889) (lf 3178789) (lf 335889) (lf 335889)) (node (lf 130304812916909) (lf 1135020364855738446) (lf 130304812916909) (lf 130304812916909)) (node (lf 14564270277) (lf 9371981919621785370682) (lf 14564270277) (lf 14564270277)) (node (lf 134155989450916) (lf 1153043561135718432) (lf 134155989450916) (lf 134155989450916))) (node (node (lf 9731956877) (lf 3277145) (lf 9731956877) (lf 9731956877)) (node (lf 12550824083) (lf 113261777895476) (lf 12550824083) (lf 12550824083)) (node (lf 8781587041621250719886) (lf 140754334122032) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175177933) (lf 8191291218610912624696) (lf 16175177933) (lf 16175177933))) (node (node (lf 14564139161) (lf 12080021511) (lf 14564139161) (lf 14564139161)) (node (lf 8120639513) (lf 139653010145376) (lf 8120639513) (lf 8120639513)) (node (lf 122610110881991) (lf 8191029986742780477454) (lf 122610110881991) (lf 122610110881991)) (lf 2023635)) (node (node (lf 10846928731713944436742) (lf 981883683873701940) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 4228325425) (lf 9371783757939645825076) (lf 4228325425) (lf 4228325425)) (node (lf 53332690001999) (lf 7674638250666331865110) (lf 53332690001999) (lf 53332690001999)) (lf 141304358887615))) (node (node (node (lf 1646737) (lf 3277107) (lf 1646737) (lf 1646737)) (node (lf 16040468647) (lf 1035947770123173978) (lf 16040468647) (lf 16040468647)) (node (lf 14698537163) (lf 9298122896727891165262) (lf 14698537163) (lf 14698537163)) (node (lf 1908841) (lf 1153022670817132582) (lf 1908841) (lf 1908841))) (node (node (lf 10403094675) (lf 3506535) (lf 10403094675) (lf 10403094675)) (node (lf 103915996995733) (lf 131953610063926) (lf 103915996995733) (lf 103915996995733)) (node (lf 123709085573321) (lf 140750105632828) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114734831) (lf 1153040264479834172) (lf 17114734831) (lf 17114734831))) (node (node (lf 10805797005) (lf 14630469639) (lf 10805797005) (lf 10805797005)) (node (lf 94905178124558541550600218) (lf 6863008545114027376684) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076798001593970114710) (lf 7674674275065304383502) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2023543)) (node (node (lf 7046766631) (lf 927841587856785462) (lf 7046766631) (lf 7046766631)) (node (lf 14161584323) (lf 9298167918430513791028) (lf 14161584323) (lf 14161584323)) (node (lf 122610245099727) (lf 8191291199919214952470) (lf 122610245099727) (lf 122610245099727)) (lf 141304291786976)))) (node (node (node (node (lf 1204363) (lf 3293453) (lf 1204363) (lf 1204363)) (node (lf 3959775243) (lf 1008908580038639674) (lf 3959775243) (lf 3959775243)) (node (lf 98531217821735768159698950) (lf 8265123229802647207990) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 53332287299617) (lf 6936768493214165762080) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 13624369291) (lf 3440961) (lf 13624369291) (lf 13624369291)) (node (lf 7583703085) (lf 126452897874022) (lf 7583703085) (lf 7583703085)) (node (lf 8707800064226900869260) (lf 1035947769116541018) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 892971) (lf 8191201142220318539824) (lf 892971) (lf 892971))) (node (node (lf 10256777044238822162438) (lf 3473779) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 93696104730989123407757334) (lf 13691191372) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 679955) (lf 7969660049559096819724) (lf 679955) (lf 679955)) (node (lf 141303419347177) (lf 8191327255104513048646) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 15100813457) (lf 810742499852582956) (lf 15100813457) (lf 15100813457)) (node (lf 4094074925) (lf 9371864818334892130348) (lf 4094074925) (lf 4094074925)) (node (lf 1794139) (lf 1153009475469443092) (lf 1794139) (lf 1794139)) (lf 13872496543862660726840))) (node (node (node (lf 1105927) (lf 3293463) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307651620) (lf 1135019265209892940) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047028807) (lf 9371873833230728282170) (lf 7047028807) (lf 7047028807)) (node (lf 1153045214162190496) (lf 8191210140623480274976) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 927820697673220230) (lf 3211601) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3691405347) (lf 113261241024556) (lf 3691405347) (lf 3691405347)) (node (lf 122609573945543) (lf 846754801915494414) (lf 122609573945543) (lf 122609573945543)) (node (lf 2056395) (lf 7969840217733447778360) (lf 2056395) (lf 2056395))) (node (node (lf 3825475609) (lf 3539325) (lf 3825475609) (lf 3825475609)) (node (lf 9076653869361651925142) (lf 138552827412566) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12544308436063285182484) (lf 1153029266142167052) (lf 12544308436063285182484) (lf 12544308436063285182484)) (lf 958547)) (node (node (lf 99517145063587) (lf 1135001672419213317) (lf 99517145063587) (lf 99517145063587)) (node (lf 4228341815) (lf 1144008871808794668) (lf 4228341815) (lf 4228341815)) (node (lf 745549) (lf 8191291198819703324692) (lf 745549) (lf 745549)) (lf 1153060609606975676))) (node (node (node (lf 598057) (lf 3309861) (lf 598057) (lf 598057)) (node (lf 130304812884109) (lf 1008923973335646294) (lf 130304812884109) (lf 130304812884109)) (node (lf 15638143177) (lf 927853681478058060) (lf 15638143177) (lf 15638143177)) (node (lf 108203214782563847118798918) (lf 1153022670682914852) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10805715085) (lf 3440987) (lf 10805715085) (lf 10805715085)) (node (lf 29140480991253) (lf 126455917625396) (lf 29140480991253) (lf 29140480991253)) (node (lf 1712209) (lf 972878681226281016) (lf 1712209) (lf 1712209)) (node (lf 1941677) (lf 1153040264211398712) (lf 1941677) (lf 1941677))) (node (node (lf 1270064574753816586) (lf 12214255623) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 833265998702641304) (lf 139653412798566) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 119311441649815) (lf 6789122473134578204686) (lf 119311441649815) (lf 119311441649815)) (lf 1728691)) (node (node (lf 11342766243) (lf 1080962875541815348) (lf 11342766243) (lf 11342766243)) (node (lf 4094107681) (lf 8265069185507607035956) (lf 4094107681) (lf 4094107681)) (node (lf 69825364451415) (lf 7969822184643240591382) (lf 69825364451415) (lf 69825364451415)) (lf 9445881521099734106334))) (node (node (node (lf 7379454317793767374980) (lf 3473717) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12819194023) (lf 119854821228551) (lf 12819194023) (lf 12819194023)) (node (lf 8043708269824413548682) (lf 9371954909019137376334) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66527500754985) (lf 8191210143922015158310) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 12013723795) (lf 3309929) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 112162668904506) (lf 101716973625493) (lf 101716973625493)) (node (lf 132505178595473) (lf 140750239850558) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040911055) (lf 8191246185913173721150) (lf 16040911055) (lf 16040911055))) (node (node (lf 12684845197) (lf 15435874309) (lf 12684845197) (lf 12684845197)) (node (lf 105016045559963) (lf 8264961094718503436332) (lf 105016045559963) (lf 105016045559963)) (node (lf 5973401625) (lf 1153025967741452302) (lf 5973401625) (lf 5973401625)) (lf 8121147447)) (node (node (lf 3825606697) (lf 1035927978913873974) (lf 3825606697) (lf 3825606697)) (node (lf 945866985711370435) (lf 1144013269855305780) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 9371954918371161194702) (lf 1153043560464629782) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3195139))))))
set_option maxRecDepth 524288 in
private def p34798 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x197a407c923101e018242ac8c50336226442a507da0fa0182840c061210206e2851c14900fd234e4698837926220da682c1531a09246e49c891b0e9942860cd908fa11e20ea417c933105d427e845880c98cf172c633509d81da0462635cc6b0b7216fc6374c6b993617146354819829604920b1c1631031426e21884dca133142403f50978092013414748879256221a84ac92b123b24743a6487b927221ea46ac92311a9424e42588239262208a848c19b11aa423e491884ea0eb423c83a8c88a11f177c2f18c7aa11b22fc845c933103134460aa8d0581ca01fa667cd11199e19746825089872a0e4c4e181cf13d1421e073807ea10b010c41c8118a10701840dd908190b2203283fc06109e241f64078923118141ee024829490b7248c42d507981ba01fa7a5cf4b07c941de0ab807ea0eb178463b507384360e741bb5071855a41be37d8290a0db0d1419e80fd0292049a835c1f9037141a63d7870308ee1f9c3ab85aea0ab1ebc2d985b10d764152833c5b50d8614ac294822720cb088c015506381ce068403d8512920b0eb4482506185ae0b547f64ff78f5a1c147fb505f8f5a1e2c37e87e0a0bb1ea41e28596a0b703940d05031a0621f82467c92b119d3f26074807e912f228c44b48f5922a23d24a0c7a9078a3f22447c941111e1f263d287c90e8e0dca82ccf6f1269415e3878297051941563ab87e6a0a71ea41df8fc8a0a303a428a904f80fa0ad27e6c6411f9941363c086ef0f8d412e0f5828ea093036c05f5047882a197a822cf392087084c1b450418ace0d1281fc4f509ad40f6236849aa077116403f4ff18f623d141c68f4705aa0b5c7f850398daa1fda81bc84b108724c44214811902201827a2c7b10d8208bc1188f44a06b1ec41e587e4a0671b5c39850318eb20e1a817c6eb0f8d242648486b0a05b1bdc3ef502b8db211dc80450298f1a1f7a813c7a30f061f2a7f7c7b10ebe0b5416b8fef0b6d409629c8f08926f1ec449b85b0a0471ec40b685b30b621b0449bc75f071d20164028936a043138c388501f84561b0a80ecfed0d85406e3d8822b07961c143f38759071d40663d987f0a02f1ec411583cb0e0a0e1c3ac87e6a02b08ac1d690138dca02cc13348db9286236a3e6c7a50f9940462158f40a01f1bcc3e64f6d8f623db2806c6f70fc9402e49b89391139165e3c287ca8b2703f409645758b2601ec2cb456f8aea1d5c2b750098df21b0a803c47908ea00aa802cfcf2001400e21587910cea0a1426e50018f4a1e0437787c88cc719043314fff8dfe3ff62158ffb8f2219d27fcc7e90fc13fde1e587e09feb0f343f049038416081432948099012240c3584ff3927223727f8c47d1fdd05be04f816f1fdf11ec0154fed88e611bc01543fd813e0ff4082802a9fd70a7c3874fe991e6251a7f3c7830bc61f1a7f2c6e10f813f8e49b8939121d1ff63fe882301713f867a4890c9f8f1adc7e3865308461d3c3364fdf8dd63f763d287c89f8f1adc23684751f8d3f6e14f87109fb31b743614fd78ee21b6c3294fd584560a427e9c6df1f3d3f4605982649f9f3f044a048f3925623ca1b1c3630d613f3620a86629f9702cc1344fc9857a0dca7e3c4090ca93f1628c854c8f8f1e943e34fc382ae0da27e0c94312693efe38081ec9f7b03d40894fbb8e0200127dcc0611116204648588109f6f0b4c3b08101067d0c361f9842e86070c0c3aa830c82c724cc42641618a4616c207dc163000e058207cc0fb01f21d827dac2c9070d3ece0928795024d3ec6163833e9e831e4c7a04faf889e130428745518aa215643b04fad8072053c03f4fab8cce114c7c846698cd21b0a7d4c1a903a23e9e3ba83069f4b013c1fc846d08593e8e7cf86c30f5e05ca265c4cb07f210b27d0cfa11f4610cc21884bf07e6126a7d1c44d089e126a7d0c4cb1e7d3e7e3d882250d853e760ab845f1f313e6e23686c29f1b08847c64f91809a3e427ccc04d041201fa7cbc705079d3e5611086e51f2711c43614f9183da00a42184f8f889e12fc2894f8d8e020a3a7c5c04f08a601fa7c4ce590e16393a6cecd9f0fb236727c3ce250fb2389a7c2c17502f20c2a42cc93310b1001610280049f07054c0d04005809a06a40f64001801600140008f8180c2105c40588af926222ba280c50100fd3dfe3d586db0ee21ef27bec45d00fd3dee49a8809111e24641b986ab0e993de634d869f0e9a0dcc7bbc91d1256224a7b0c7af0bda3d827bac0730b293dce28c857b0a993dc638384dc9edf250c44745118f4a0af43c2837b1eb61f22285c50b00ee14427a1cf430b6d3db61c4838b0eaa1ae43e14f6b9076248c4134f698f2a1d827b3c7af08e216d2450c7ab0dc211c43e187530b69201e40388a09ecb10140154f638f5e148c2fb8f6188ee16ba7afc7af0a4617dc23b85b69ebb1db436783a50f693d5e3d28f5c91231e947ab8809126a3d544488805128a3d763e587cd0e7a1a643da4f5586ea1d047aa4f5b928a3d6649c88909eaf1e94447894106ea1d1c3e54f5586ee1a7c3da4f5388b21a5a482c22507150d8e49c890486c30d8c03c83609ea31d9436687b49e9f16043be8f4d8ed20d4c3ce4f4b91363d264a189409e8f16d43af838c9e8b16d47a1c5290a5600aa7a0c70103d619d279fc3f908693cf63c787e69e77175c231841509613ce603980790569) (ReplayFast.packedGroup 6 0x224a89cc22b071941f683e84ec9edb0ec47b65137844a3ed289ac1c304c544ce23885aea26310ac26943f787ee1022897c78b0dfa1f7a896c6e501661282895c6cf07461ed2894c76f2129449e45188c0a24b1a643e351238cee102c3364fcf9f9e1ed2890c7010cd906b60d681d0a23f15d4795511d87e610b288dc7b520b20dd288cc6fd0f16114488bc45f0cd9445607e8fb2a22715f42a651118db61dc43dd510f92721e64477c8ef1249233640288cca21b1b742038650a217246c4a250d58db64352884c805124d441e0a48124a20b055c2cd510382ae1672880c225071943fe10b8696a1fb1e7447688dea1f70ea41c650f9901a43de43481d6a1eb0a44149822903d943ce11583869ca70aec1ba4e199c32197472950f1839e0c12877c5751e6543b610181f5123d43663ff8824a1af046c41b8800a1ab1dc432850af812e4122852c097017d4276279846d09a542263829028a0e71c143f2492189c22482836c703205141ae37087baa0cf1aec3ef504781fa0492818c7670b0a1e62801c5eb0a4616ba7fcc2150d2d3fd638187de917322e47e5c8cf0a99135635d84d49d173a2c32e8f229f8f0fcc2184fa98afa1e627d0c6ff20053de601790ae9eab1ebc8334f47841e0d9223cc01708f13d0e864906c9e771ebc7a14d0580763ea234ec69d1ef1250e3d18f5492731e1c8234933872e4222498c7ad206124ae37f8fc69253013c7d049238f623d1a288c3c50a2124863788f3a923f190486c49198f5a3fd248ac0432139244e32090a49217084c68249098f5241ca483c03320d523f63728fca91e31eb47fc45978f4a165a1bbc7a906ed0436018810c8cbf190432f41bb806606ea0dec033037906e601981b8880700d420140a7805e029a054c02f0151028e01780a2814b00bc05240ab805e02aa08dc043023504660218118823f010c08f411d8086047208bc043022d02de02080b68173010405c41d9808a07620edc04503b5075e02281d683bb01140ee4419808e106220dc0470835105e0238416883f011c20f441d808e10723e5c7a50f951986320866090df24e443748c79272231a409c943102523be4a188f09197250c46548839286220a007c90b001d219e485886690bb242c42e481d92162072461c90b11f920a648588289167242c46148b1921622ca454c9231151219649188649077248c41d48a3924622c2444c8a311112206451888091a323bc4684901922a242247fc915122523b6495892890fb24ac43e48c99256232244cc89911d922b644c88ac91d7226448048d991322362462c899118922de44c88b691cb23ac47f487591d621d2434c8eb10d1217e475885e8fff24cc3ff48e39266238a453c933114d211649988448ff724c43fd487792622392430c93110c11d36490874c902b247c3a6481392321d32358c9070d610b1643b82c480c32054030480d90260182405c80d00c120064058060801f200400748039006003a3ffc7ff001d23764a2893911ba169a807c7a5201d0dce3d4837286f71ea41bd43758f520dd21bcc7a906f13d463d18f508f9f1e943e745a78f4e169a869c04f21a5434602790d4a18f0124868481980962062856c7ad2159412602490489b3313d46cc50c18dae431a85ac6d7218124163d88904a0e30884838500d8f5a4032816c7ad205941a62fd9068a06b1c1481a50298f5a40a27d9c04b1f653efe0268fbe9f7b00e47de430d809e0c322c9c04b0b253f963d58fe49fcf1bcc7f341618f5e05827dac7b11f69132e02784ca9f57082c7d541ed809a07b2218c04f086110d60278434885f013c217442d809e10b2219c04f08653cfe0278f3e8fc71eb43f147e18f5a1f823f2c7ad0fc91f7e3d687de8fcf1eb43f34f3d8f5a3cf22d9c7af0b6516c63d785b0871f1ec41c745b78f5e16da2d7c7af0b5d16d63d785b48f7f1eac3df41278096049a094c04b025104b6025812c8257012c09540bf809202fa05ac0370169044e01c8112824b012c09241d180760742204c03d08110e1e3d8838687131ec41c4438b8f620e2a1c6c7b107193d763d18f5c8f871eac3e147c18f561f023dec7ab0f791eee3d587ba9a5b012486b42398db242d211ac239046a34b23fdc7fb001d43ae3128594a1d30f8c72c409b81361b0a873cebb1d6e1e5c74c50e588620fec3b050e3846208bc3b090e18a4a149c01550df9c723b0c1f18ea0a1bb12ec28685ef08fd436e0c9818d012202d286cc6ef0cc1435e06e84bd21a1435625c90d387f210ba868c09b017d433e11583c70521433659885e3167d432e5aa85d51695426e027856e9b373b8c1f18e5698fb366c63e4479804611e484d4d9b8bb6175463d4c7d98fa178464d435f82ae0d7a6ccc6f908da13626a5cd9b1a9612ac6cc50c9809601341a250c78df213d439b488f8f46223a508c5cb14211ed63d187b4a18b21fc439c91510e5430e7308db505ca3b0a860c037007a140c2524247848e1b0a85fc6f909f61cda7e0c6f50e65223e3da8fc1111d22ee48a88baa17b177c3e350058f4640143da50bb8aa61d8285cc2bb05d142de10d839520a542d601b803b055a088413250b385720d2418d50b18d7a1cda48ec92b0a2e24727bbcf770e99427e84f8060a15f018484f80aaa15b1bdc3f050ab8d7a0992854c6f50cdd429e7b7889a8ffb01043fe50a58dde)) (q (ReplayFast.packedGroup 6 0x4ac79a8e589d17182c289851508da47d491a4e49923242246a28d2b1c86185c30a8e4907c60a7c3d687090c16351c28985150e063fd4236875723ea2b042e885af158539263059229220a3caa6a3c60b00ea01cc2cd83671a8d390e6958d452112182c7218e490c2e447a724ce4f1f12184c22f8e549c8710dc03e807b1a560a941518d4508b6113c22a8e8b12320d9c6a383e31caa392472192390286011c1f880351f01351e6a38e32a47339542a28e48a37f01f48df4e8b9a560a7c84487090c16129c2eb85d30a161eb43828b351f2a2b02695d089225e34ac2eb84e51d1601ec03e891915de2cf41b38b39069e19e476c845d1dc93a2e69584a7211244bc384860b08663a2c28980e901ba3ab42578d749d1734ac2728eb31e3a12bc91e8d889a5734ac2738d452112246491d807b00fa0d9c095924708b611742278e8b1d6e18547134e8b8e0a1f9489782731d16185472c8e331e6b48e46e74e8b9e6a37f47918e8b2481491e7278615248e3caa91dcd2b09ce12046a290890e12182c91d924f1c9e447e30a911ea49f03a428a523b8c16389c75986150a2a3dd475b4d2b9a8a42243848d2b0c2248ea926ce8b1e69491e48c807b02561c1422d84511d663c746fc923d0a96136c592523b8c16389c91d8e4f0c26491c72a524b80fa492603c8594a48f44bc3d689190e0a1f94139826f1c36491c2cd815702963ce47198dcf04b20c543618aeb08da2bb2923c07b08be11440958e591c92373c32e92418a962ce291dc0e1225e1eb438287e504e609bc70d83430a2a1174227845b1cb2392472a865d0a8a2ce2695cd45247606647138d2b018648f46b3523b9a8a4224384923b247a18446958d67248238cc04180b9104e209441d88652116029c1198f3912321c1409587e51b9e09cc09a8e1b03ea0c54922c117248700340eb52418106084c05c88252116029c1198f39247f24641b3523d8e0a09e43f2523b9a8a42243058e270c2a15d475b52398f2e151c59e52338c1615d26a2cd452112182c2ba92390c1e48ca91ccf2f0c323cca91bc453086548ce3068f2aa0c71acc35d84a09a8b42243d687090c16039c83187031f06068403d807902aa051c0a6851508da47d46a282b524653516152829f1a8a48d62c2857b174d47d637291849a8b3b7c7998dfd1b860f740768ef7030a05e46a28e0f0b4647d2919c60b24623ae43068eb6a46305542cd50638c161c24831522f9ede48b644d83e6a4573cbc841c70b1e6d19ee019867b210548a61f18ed90c2e366a913c817104602da7bcc07d00ea144a6a3c6151dbd1ff604587fc89d310fc4074255846606640cb8f2f1dc63a3427384e907be01147bc8ef904aa351a912c6c70eda0e843da52238f261c040f5866ea4431adc3608262a43f1b8c90ec7730f850d0e24784970d850cee1a187590675486e38384d8a43321840ec51e381ae478a90bc59509e610b290ac1030ec1484e32580f8a423157c093520f865e0c943b0520d866a1d8240fc85f103d482e25f85670859482600380a4a40f06f4902c1db2407218442b483390be20ca900c315034a076a8fbc08323ed47fe8458824a35704348d58118a3fb0fcc20451fb885613d434b51f7817247dc41251f981e6057c08c883b108d47de84580a4a3eb021405191f382be210c40b51f1811e035c05f47c99e923dbc3e451ef913a226c7ac8f490f9147b63d48743120222544a487c88e871d0c3a491eb9fba47a67ad8372a3cf0ae41a482e8a3cb03947c1503b826647340798827107604625eac03d20752dce5ea839516e52e4e1cf83931725478e04780b4a3c311b489651df8a4615c2463c8c7124d4776476879aa3730e5c8dc51db8d323f728ecc77f0efa30728ebc813124947563a38372a3a703cc08b51d1818e031471051cf829e0bf41b451cd811602e28e5c0d3019235728e4c14f0615471e42f880c8d13032440688e50d1147160a48366a3871b3c3b587b4a383226442049138f0240047f48912a37f01ec1b34fc7889a3f1a8dec8ed128d46ee0d281b8a3730e545d44b6d87460e5c1d08b6ca36f00f401b849ea36b1ec41678f68a36708941c551b18a32204a8d0c2cf234146be0a3812aa35b04348d5c82f107146a637f86c2a34f08ac8bc51a5879608ac7fb8759071d468e15d839306e946861e3919f84560e3a8cec7790f9524c61e58930a33707ac1a2519981fa049a8cbc225075a0e1a8cac78f07921f824a1c3971285464e37187bca3231bfc3c8842b0cd9463e15c9094a31b1dcc3de49198f1e1c1448c518b8ef642528c4c22104cd461e3ba8760a30b08843615183819602aa8c0c70507961f9a8bfc1cf061545f61d4917b859244e28bcc3a91f6945b61d4916ca2ef0d3c3ce50f18eea43c2871d0e3071945d63c88760a2631bfc89851738dba1dd43285171828a04928b7c1cf0ca545b61648388a2d723b43ce516980fa459e03c859ca2cb0af41ba5163829604aa8b0c8810e99457e33b865292631c141158930a2bb05542ce80770341456e35087c6a2b3054c1b35157839e23f28aac0730a29454e1648306a2a31e343f35101875a440212ec25d0d85453e0a38124a2271464889514d839e452e36f8658a29305b47f8514788e244b28a2c9470f95450e0b68f66a2831b8c1dc87c2a27f0e5410d8376a27b1c1c361513b91da) (q (ReplayFast.packedGroup 6 0x1b0a989d1f902be0154424881d01494c4638187e6a61f11b4986c70709a54c2e3b287b4a43f17f48c047c98782086c3e4506d8bfa41b2635c78507860d247a58fdc876b0ed490f4c67a61631ac2e38c66a6171704635427d84e209f436153098a920462983c0e3091e025405a481f8152207c8dd530581de0b940864245846e029a11ec23d0d3e0912981c14b0ab6049a980c13301e6428408b52ff8ac6040409352fd899a431a97dc0fd10314be6267842c9eeb01dc7ba52f783e206940de52f5842e083c32952f38a26143436b84a2a5e31134267911c9efb03a47be52ef806a110c40852eb811602da974d2e925d54bb661483bf18a94bae58883bf15f94ba61e083c315d14b9e56983c115cd4b967a487caa5c7121c06780aaa5c301a4032859ca5bf0b8c09d810ca5bb04c40768116a5b7116c2ce52d985ce46ea96bc03b006e09a28e4c36123920d9a840c1a521014b568de9000a5a720f408c52d180ea01cc1b452cf80f601f41b452cd8c661eea965c16303354b261a78bc6a58f04cc08c52c5898e47c2158c2b1042e1cca961c45501c6125428a52c181c6143295fc86110014af62f18b28a5770ab439952b98fd240b295bc45d0e5a4ad60748512a5670ee4958c7710f854abe0b5816700554ab637587791fb943fe3ba90fea38b177c2ea8c429d1731042ec8c4887f7010c1fd8d5893c71b7c32843fb87f61dd40238d8313c63e446c649e39f7a353c29d8d811f7a353c1fd86491b220fec0228d6d1d1635e43cb89e30a760b946c0864f1ad13e460a5855f1aff11442cc466b88ee13621fdc3fb1ace051c0228d6d008e360c6608d7f1f2219ac79a81249f2301146b680471b0633048a78027004a03fc0f6856b00fa10c26bfc3fb1ace051c0228d6d008e360c660833706720cd41968fb70ad6049a1fdc0451ada011c6c18cc1238a15ac1fd8f91066e0cb46bf83d91af13e460238d83238a33040228d6d0cd615ac7c892af1af115ae2b2856b0ec147160228d6d255a0cd495791c51af14abe1f183d91aea09cc6bf52ad840e0824955cd7507c635e2906c84d105e04327c8c1491d1604a416681010ec10fee0228d6d008e360c6608fc707f600147d5865687f70fec19b8339065a3edc09343fb80f601e42188f9107f60ce49064fbd828a3ef2954c1a903a14a9e32c82110ca14a9636e84050cb11c9e37282688e3b1c9c38e86c2a54711c42d94fef8ebe3fba118c6c1045e08c479d52a18a42169a8b5c3c30b2e0d3c8b58946a53f0f2479e529d8f0a3f728e3d1c712494636414884887571b541d5918c8e773f3c3e347398e761acc39c529b8dae140c39849398c8224e294cc147024d4a5e3af85ab1e8a0e3a94ad12b1fc63faa949d1090f314a4615c878910254a3e2fc87e6a51b49a4386528b9c4238ec1eb8e2ca21f1bb43208679221d4a260a4812aa50f44243ce4fef8b6e11f47f752858a4615b2941c42b0f2215b285ec78321793fc62d58ff0919b23342a75281928e23b43cc527f9e92413293ec89712963f7293dc5eb02c149e623b84d28f7b1fa43de527787863f7293ac5eb226549ce477865ea4e321ec493526f9fba1a9c1b9453190fa23b484a82eb0a621e72936cfeb24d71e6c934c8ed1221499e14f823ea1730d4c85c5265859e0e1a7f5c6cb1fd50dc635583711235498e34586f50e61498637b9028902b240440a525fa37a3f7292ec5f5225d496e1a982bb1236249c3cd5259a3ce0ae48b0525787ee10241f9856ca4ab17bc3ef52538572204a928c6eb078247b2924c34f077e42dc853d0a707c9491e3d6878f058e1d82920c29f07c948fe10d8372a47b19dc14b870ea07b13cc81e523b8eb20c1291cc1cf0dbe098a8eed1dd128d48d60aa922b81ce0682914c2cd021e0c1a90bc26b04ce070c113802aa2af08948ab5211822a3ec28e3cf490f8d46a63b6839b0f6945be0b6911f8a463d9a87fc6df22dd3fee7fd85b90b8e2eca7fdcbad1f3717045db4f81a42e10220dcc2e503713cde218842d1f4a46a279ac10101fe1d82771c46d0e0e47d2416c8b710593a36380828c894b052c908449d894a1adc24e485581a621542754e8b8292082419683649cd3102436e8f9a9c9320dc08b4e438aea167403c8ffb0d2d366e01780cf1001351635c86c1094134ae17f811290eb1dd432c44db916e210226ac4d509b50a9e37e87e684ab203443a82a683333514695819900f601f412a8eb9247e366a33dc61f1e6509560cc807d00f601dc6a28d2b1cae422438482b512321c141b387e502563b8c1398dff1d1a0c540fa8aef15f209542c0845b1e6506666a28d2b1cae422489787090c160664797861f1e6639642cd8f37245601e403981571d720ad4771870504061f941398254833335146958e5721121eb4384860b03323ae492780e90a261c0c236867b00f2166c483c61b1e650bee0fb82fa8cf747d415a42fb808a069433d81d910c2215c0dd41999a8a34ac72b8199032e4224897870905460a7c6cd83e121fe3be479b891906c20b6c17d8e690066390c74682091f2207b479281a3008e10fc8e389069c8701140d289070cf6351e90c88569a573514844912f0e12182c6958e431c92351c7278f890c26395472cd2490d2d351e8448d2b123235147248e43053e44bc3d687090c161c142ba8e551d1601d40398d470d2e) (ReplayFast.packedGroup 6 0x9cc0ef9221284e16bc3a991c8a87350cc95785b10b6614aca1bc47d005550d60f481b2a86714a423d85aea86311c405986e50945502e3bf940aa85f00ec037803900da0d9c181542da3920c12a15c1c3036550a616491008a0314142805427a84e1d7c2d754278b6616bc3a98529060a070c95754258df217b426c54238db208941315421a3ba4ab2635c6eb073e0a7c635541fa32a1af4a0750578e02488c0f5867720ad50761cb87b5126a3dbc1e0878520a61a9c7e7541b9f9e501e49a86a7280d506611086d90d85505e7a09223282b114c216527589e64782935c52324e948fe935870e9f9f3f3c7ee50998a0e42621ccc2bb073248faa08c00f1092057a9fec34d0efe1e6a721c45f1c85438e3d890e2a79f1afca0848c1819e23029d6c44d2759207e0f8881e8603053c180516b8ef245aa7c0c44f1f01443e3c3910ea3f7114c8fd50e5809e43924a0c78512814a961d992a4a69b1b1c9e747c9872a1f2281dc0f320754716079934c83bb07dc0ee50258ef24092745c13303351ab68e28e8a86e31ab41b84e5988be39628fec45523f91d0e35087429a0b0814682529d8dd64a72843c04b210d4c1609d9304a633032498c4245819a091298dc0c926354c2609b9308814f032405352d983e24b62158c6d9056147de06191f6837307ec0dc51578752455a959c6dd25654f960a593fca6df114c9f244c188a6130290ec3b724394cd60aa9334a63b188498e435f842e0d7a992c20b26dd49f63179324a43f1e3490f51bb83e246ea695c14f1a5524e63788938a4c71b4c931520b889e482a8e8c0c923a1472e06a91caa1db1e04876491f8f02247a48ac131122923c637b88f087f701041fd42a78f160a9a8a6c77522994476226911ca1a3113c868430d889a0c324a0c3c524fa2502a09c68b0fed504690a809f02e5503e1e49264a7af0b349eb540d9fda41840b2838ca8170d3c3cd50b98ed242e2832c0b308e23d5425186c302ce05ac2029064a3130ab48c4540987721f02a03cf6f06e54a963ba81cf11fa4a94113822300560b34087830aa80b0ee495851eba6be19b234cc6990d3e47aaa01c7930ce9500622f859ca0833d040f59040a0ef084c83b53ff8e0219c29fec56102514fee48d888506354e769ce8408a7f3111c06a8800a7ef116c2cc53f58dc21f0a9f9c44f097e10ca9f8c70723e14fbe38390a4a7db010c09b880ea7d706940dd53e9882e002c05c4287845a0a1c04d53e7809a00ac0f48124a7cb199c21753e381ba131c85253e18e0e135a9efc6d90e694f7635e86c109b9214e42f8852a74f038c9d34f7d842a3df29edc09f013a1b0a332c48126bd130633284c1085d4f6624a935ea7af0b2c01553d58df211b49e9c6d70d85421e0a39086a7a31e348565249872a49226ccc6d708da09f46cc53cf853e44ac9e6cfe30e214f2e227842ea7932d0459985dd16994dce3d68e698e0a1b0a62bce6908110a4e8e680f326e50a2e14986bd0515302e6058f4118ad4ac636d92b09cd3351473453bf828e4efc093852b0b5d4f1e0e281b2a78b1b7425053c3859e43ca9e0c0d921494efe0a393bda5fe46642da53bb8a4617e42d753b98f0e15f488753b78d8e46a2812c7650e7536de8128db69b17362c79484ab1e3d4ed637a866ca67f11041f884a9267d4ece7d992ff0ec1230699684a911814ec60a4832902493f1e46b858c9f4b13547e3935f1f4a1bfc26c53af88124d7c1fa84d2a75b44741f98e68a757422c9a953a98da6194a9d3c49501694e962dc815ea747209c9755321885a4c842185215820a48529d0c489273f020c06180a4a1ef43dc41f539d8dba194a9cdc3f126a14e662549350a72f183c2d185e4a72b06940eb5393806a1104408503b81160314099903b23f2174c9a65391894e47329c7c45100fd4e3620c84a723e14c660459318a5974b2c052538b889e130c2165389916e01829c3c455092a10229c2c811270721440cd537b81ba4dea9c0c4bd23e1077632e81dca6ff156c2ba5233a466066a875c45102aa155c875537d8902102284fc085019e427c9ac537b898602fa9bcc1550b3909ae22f937084c3098435c826aa6ef15042cc537589b6106a9b9cf6b022d4dc60aa84c89d37144c74d4fbf83da3efc336536f8cce07b2906d20d03354db622b8598a6d7055c9b4c45f0b314d9e00c801308aa421a9b2c8af083615040955363810602da8c3c2c7230d4d8601383ef024e150420b535f87e61134204535d892a14329adc4570b294d66067848701494d5e0679355891202929a9c08501494cce3c685fd2621230646088bf1146422c99993518876105a9a7c5a316854d3609990a102314d2e10b807ea693055406c81a0a68f020c06180b8a68b3cd4093534382ae0d9a9a0c45108594cfe2a58416a67b0cac1918760a67708447c54999933a266403f53398e061f9299bc21706d14cd622d862f0b354cce00580a489d3011c27453318026006403f532f8022005c03f532d887612a4275532b89160292994c073264f01dc2ce532588b6039c286532388b612fc2ab842c8603044c17a83010ec14c8637f866e8127024c04a86c2a63f156c98a531d88b6052c2ad8594a63712b405c52a9840a4aa298cc4ab01714c5e03a807d016a008c20440a78106121c053531582964662264c03701be01fa25ec4bd0992)))) (q (q (ReplayFast.packedGroup 6 0x52a440a834f297a51e41c88b8529562dd4a5c925902b2224c82988e10a3614645da927b175551e640a870928f152f640a87090fe252ee1db92b0a96f3ce4a3e54a9902a1c24a0287f0970b2e1440a8b10a9171e1c84a548991262384829472781663a3c393542b8c821deca2a42cb859650aaa41c6fd0f1619ba8bcc703291920563f687eb170a520c8bc83bb161e2d8c5b38ae5159a525ca4487a905761d9c365821b2942188c2fa85f30bde2cc459f8b4b0dda14643be857d08d233c440a51798fd62d9c11987ed0fd62c3c5b1948b15ca0aec1c9822122f22bec1df94b902b24964449837311c2145c28d8b4b0bde16c292cc3bf072652cc1f282a505761d9ca5b48e1877e0e4ca5983e5054a52e43bf82bb0f521d9c35583710e9a49644428927110223828bcc70529420f342fa85f3295245e2a5cc39305761d9c1df94b322ca0f9444982a5296f21f444388ed21722386175810b05f5237e3d488df11c2425444b94b58d560deaa59c77f07260aec1a987a9113e22742988f590d56414a298c7670a610bee3bf940b05f642caa58c457081152a60f5941700464122a41c7eb170a520c5b387ed0fd652a43f687eb29132c3ca448afaa907088438287eb0f5a264c4cb92a5290552be2f794389d1f0ecc0ce8111291d36a67478da88e4f1b9435e90630e4e4b5c0e48500a95b17d4988542b844650aaa46c46d2919520e36f914d2906527aa55c29f24915226a449249159952a61e6878f058e52842fa85f3288e45e2a53c29f07d1529611481e70365528e9e792150d8608b40b954a18e0a0f3479e448389061c42a4ec875293a194aa4fd14d21fe527622c8408a93711b42505499804e05caa4bcb0f292b0e54566517f8eea45faa36c1e728d9524e36b8f92a4e349c48f3518f8efe463aa36c791215151a607080b4970b2e143f787ed16d509a60bd82689b43070c1344b85970a3684a36545f81fa4ec21fac3f508fd3a3e29c853d1d9d36866d083cb292236841e591370e0a1fac1b08bc9075a465c482901705ae05b43118e8f1d92044c29b807b1d8a517c3729468a9230b3c8cb4da99b5214dc6d5548f8166064aa34cb4b0b7e2c828bccb6316ce2cfc598944f16b944de1d391369d1f52446d34da18fd652243f5948f079608ac38291791b423ce48228e8f17920b3c3c78f3d067e17cc8cc4e8f82ca0f2c11591791e72044c82287051b4e52443f3878d28d23a3aa48c6231d1f14e47644da1879608ac8bc87050fd63a3c9e18f3d02fa188c6d04e8f86c22f2474750218dda4082a47c7eb0796406c8d0948522da188c16b836117923b247478f390a72044c6d34c2b80ea01cc1b34bfd8cf21c3a5e4cbc917fa0d246154bc9869e2f22701ce030b463a52a46c4f309b1522e572835316cd52265b1829f1599521e3ab85b68933124424c86c2a90b0f2c8cf548387ea1b0aa40c6b328ff1aec24d547d84260d9aa3dc3e5100e24baa36d46d28f34ac43f84f658dba19447b28652838f071c01553c3878e4f0aa3bd44d21fa1022a3ac3f5081151ce03088c509d551c65b4835315cd36866d085391d4930b63be857d0f392ffe33b81b50ca52f2e5e58bff069230b2a37c1510225445e2cc8d7f222d49ce939879aa8db0ec43f853ef851a4fbc145546b8296049a746c1eb1d1951a679c94690b31466e3c9919aa8cf519c1eb83d91c4551a603b904ea8cf3a4c1ed8e2e970b518c5c24bcb86a60d3c5e548c7918e1e62a32c0e9056924de49b86c10b65518e1d892b087031d7c1c085b4a8c31b0c23b847108fa11ec824840925521962824c28d20920a52a2fc03d04561ec436183f50812418483dc04d20f551760f2828ea8b71a5c3295459a5523d4a953d2a70d2e194287ed44d00fa11640e88652970b2e143f890fd202d515e93286bd1e7943f63f883bd0b9e17d42f985ef278608ac5b390fd07152e161d68b8491df1dec37486790cc223bc3cd51d98bde408a7f7c6cb048132ce24e84a1007a3fb2460c48911812e163f883bd19662d9c3b38acd16c60a7c7f785ef054e46045ae87770f1a1ba433c8b851fd649a4a054fef877a1fc46598b670ece08ac7f785cf0c4617d42f991d907520d8487e838f056e2bec1a78b3f169615f43ce8cdf28aa249a87ed1d90ece056457d834f16622cfc5a584690afa148487e4fef96c62b341de82a723021ddc1d48b5d0dd219e47f78c1c99671c14167878f253e46842e785f50be617bc0ac94471e86074c1d49457196632846408bfb19261d9c28d846906a615f43be90fda1fa169aa2bcb630dd22d9c3b386790ef6198447988f5122224b47f587990afa2ea2a2ac7a70a36246a60ed40b0f362f261a98bc89207089436f82a70e0a46043a78c1d051a00144818f538ca63d4c32c4c1d8dbe0944329865908b23fe25c2c6e918562e1460e87670cf21b2c2be870f28a749a43cc545186ce0c22a27c76727713fbe9348fea846308c47f7838e9ecb071c7b2544d8cb24a9c0e8529d87864a72a25c6d90e6d48ee3a7923aa26b50e41119134a8930b1c0e19426a88f07aca0b8345067a009ca22c149024d510e0f5879324460cf433b83470f3551061158fb4a87f03d4093543d8be64222a1dc7851e923dbc7ee86a720a5509e11481e50365476e3bc8765113a226c4028f4923b61ed28e4d43904460b2c0e181b3079a) (ReplayFast.packedGroup 6 0x26ac50ec5ef172d26ae1e5913729222f1218fc31f069e2c6a18fc6c7063e26ac49e88ef14392dee37486790ef6197c7f587991f52102c2bc886729422dea5bec3a92291287647f834f068e1b1c48187d90fa21f542fa85f3143a0b3c19f822b234246640398f39214a0a4250ecc0f16fa305c14f902094371ba433c8feb1f522e8a481c8ff12060f2c15394a11841240e37486791fd652845be431f863e23be2f783cb2045219e3c69284863f0d4c1e5913717b10beea7787130ed60c7c17d886711de17bc9358903127623b461694e717123114a708a1092071dac8958aba91df1dac5c5912b142224ec1de88ed185a539c62094e31895219e17d88ef120617bc50b886724d230b2433c6c708e21eb450e88670dfa47d250bd26b1432285c13b490391de3014a5085f3188230b44938805244a286a477c8ef0efe1dac5cc8c2d29ce502c33b89031276221c5c08c4b29c22f325c0d26b188a2e041534bcd98961bf45e649038dca1eb49128bd30dfa1e2c337804d120611c493592a328661b0c50b8223255d2e664938805244a286c899875717021c143f34b8188e21eb43eb91f4943b1ba433c870d09be44b250dca1d1207286c9528bce85f71dac17d89030be617bc5cc85ef0be61f64112913729ee1b1c98592250722503c5e249a5a61644ac4d24903972e1dac5c0893b11da30b4a7394ed18350bee3b582fb0fb217cc2f7890317332b0ca7b912a942344ac8059240920744dc59a8adb185a442491242fb8d8e1dac48182fb077a0a9c5f18a11127623b46168b99183753f464242fb8efe1b1c3b58a11127624fc43e888711da201c3ce92410b12405c1c883e5054a0bec5cb83a916dd2f8e36394e7124e20145084b9782da4a8a481c30f172e0ef44814b99a4d62ce2481c903202d2e5e11286e504661dfc3d6876b170224ec49f887d110e23b44038c2d0f3a1624a7c83e5054a0bec5cb84711cd12e5e80b9181074e1e345f14b818d8e2846a7c930a863f53bc389831f14222c6e58d85ef0b9630ca58dd4a115d128463638b1b0be617bca6f8927100a2e641128a1096371b1c3b58b1b135624ec49f88ed100e30b4a738b81077a0a9ca5094fd18352e069208b8107920a9c5cb49a58722515c5be89a3134a45224d5c76b0b9626aa5c7c6df0ca92c6e58d82cf170f0f248cb4b1ba9f6405a508d30b0722172ca078c0f13e627d48a4431fa9de2c6c18f88ef8bde2c1218fc77f0e261dac4778a11127624fc44388ed100e30b4a73940b0f3a19dc2bc831f077a0a9c622870522a10c7e9208b8b17122e3c3c685230dfa19bc2b881d3022a0c7a508c76b2256172c5c348ef8e261dac4778c2d29ce502c33b8a1085f70ae417d82e8979b3104625878d0cde43fc0e990b3179d28462e58a111866284c6188c3728721e3437e81e70cdd23be3b58927100a48942e58a111866284c5e694390596074c47781e7186d2c6ea77871316361f642f985ef257e44dc5cc94f7927623b4a6fcc2d16692e663b5912b0b962e6295fc77f257e24ec4768c2d17c60e84a7b52bfa44a2f662e58bd8963753bc38994df16352e5e8118bae857f0c7418f82bf008a4afc0ec4b1b8d8e1dac2e589ab127624fc4768807185a539c58d924117322e5ca7fc16d24f52c6e1de82a7163553f63c69180a9f70f2c48154f98722405aa7bc2b9196926ae985912b072226a44d59149173153d62be8ec8a9e7424c0cd54f19096066aa77c5c10e254b2e04280cb25952e065c094ed8f164602a75c6dd0ca153a68d6811697a743fc5e9520d81de04e49064867a9423022162c1d710ce0b12a73c6790ef61e6aa72c6791fd549061d19240a8af0f24a2b54e38be60a9aa70c3bd054d537e1d6901684ef11c43d786e5016644b4313913328721d7c11181c520ca099413b81b2a9171904a45480390d2200aa6ec15929b5509e1689426a9b711dc2f685b2a9b308b4114802a902b1e2484a4713902a1c4c5b44f778f520af485b87891eed53460598d45093a193413254c9a16e44eca0554bd877e4592a59c00f107921c61c98353077e52cc1f24713902a1c4c43887ef16c932d63b3887d11da0bac29c879c98af32d4a158926977b475c6164b858a461d82470c6f1101102be1d98775229a43fc0e7917f21e24bd422c8261015e3eb2438c81516d51c4ea5e8b8511c22054a6494d10e121fc437087ab280a2b9c15d83930ee22ef456786cb043643140da8659080e535c1a994c70d9621c448882411fd61c4c05086e70dda137c62b8b32977b19dc5de86530d9606d486254d780521014a2654d585a600aaa69c15906f13ea63b38fa8a18b086c1c9823f218a42e2a29d4531fd55346a648b8511c22054a6887090fe250141c982bb06a62c8c36494d3298e21c4488870f0e261a9c2448fef159d534e33b867924462d7aa68d4bd102a2b9aa67c70708ee17b4a66d43904521b0aa65c7930ce530b63b38c2ca993205438487f1053e501456754c78ece531aa15c767285551e63769478a98f21f447682eb0a721e82a62c70708ee1b0aa61c15924f553061c990b8918f21d420088c6a97f05642d9526d8ef649b2a5cc6e124392ef633b867924462ef2463c7670ca60c2433b8109118d3ea63be8fa8a95321cc12048c7918e14faa3cc4e30e19404e110901291c320544708afca14f0e54853839891c3)) (q (ReplayFast.packedGroup 6 0x1dfc9294c3f81e230fc7344f658f520af43bf91d70e2539a658c85b9162d33f6163811106ba0c1a64fc6fd0cd9321e3be91d71f5132163d483bf057a1dfc3898cfd23ad31e6371918498cb52cc08c4c4b8ffe04c48424c458dd219e43bd94528cb31dc436d865898832bcca558ac4987f17140788c3b8b7e2d0a61bc39324b25222610c03d007619620e3c1c72939303e1e59440972b0d4c96447138efe45da11fd2cf220503c6078823f0fda2da2078cc0f047e1fb438980f1172a2f2c28186d708e21284050849b216a49ac3b580ad0df6308449e893b10e623b436b839716823ea433b8735052e2b3c10d86cf0481308637d87af2256271c202949304524abc015852b1ecd2f2e2819146973f0b1c5e64b958e2608fc3f688cd8b962c8a0b7d04903ca05ba3fec6d7058b11c425040f1981e08fc3f687130ed61bec61088cd0a061b5c238926b216a126c07881a7172a2f5c623912b06a630dc49d41a78f5e407a078c4010f5e1dac16d8c310ffa28bc623912b299e14642be877d127a24ec88e8c3f11ea2324476853f185a0d3c1aa8c0b17621bc420a866301e2069c16248cd8e2608fc3f68c0f18421dac4668b9f1276310461d88ed02da468493d8bcb185a172c6324c41986230ee2e58c38986305b48be4c21847e303c3f68713187630846184c3b8a061fb4618c5cb186130de4768c2c938b52a449e47fd972a27144e387fd22912e7e8958f51173d23361c883a3172a27144664c319872290c52288c698431bec36b82ad29a21cd260dc6410de211a44804a1b877e286a60bc1d3215130563459222982719048c54c0fa9de08fc3f68b4c98131a2c87f4c058292410a601d0ff0e5602ba5f1c58717c52ff6100938497c716249c24bd9869e502c1f28677052e1cd23c4c5cb0b8231b211fc7130f6608fc3f8469d872e1e8c1df82bd0f121a747bd87b497031b940598b8097a70ea49e14bcf8dfe19b25e6c3b321e12ec63b587a3175f1464a4547498d561d241b94ba388ee16ca5ccc7fb102d2e0e8f383e5036a2e0614b8264870308ac1c7838b05aa0b5c1c086bb08fa11ec824804d00552de601b8039031529fe224938494f70b2487d4a0588e21d4c2da48cd938e452240ac44909d51ff61d683a916e90bee06484eb0ffa22f211fc71305f608fc40a88cd29420efc57b4815902a2d824f9d0592255205640a88cd8bde233240ac5c129422bdc18fc3970ed60c7c58d869f26150c7e1cb876b069e1dfc15e90531636224c98588ed0d3a14bc3ce423f8e260bec4f9823f077e09dc2f7831e84ef528457c423f8ed60e5c36387b5127a23fc47a893b0f4609dc18788150fb217d42f985ef0b8229fc53d8c8718f21464376823f1762088482b8c9f291624e415d867721fe2fb211fc3970d8e1ed449f8807126a3dbc49e88ff10e6086c14f8a111fde0e6411f934d1fd60fa40fd813f019e2de240ad4a104ef1dac1cb86c70f6a24d47b7893b04ee17cc2f78af9072e1dac3d182bd20a61aac2e08c870a32205213bc5c10ed60e5c36387b5126a3dbc2e58a05216e2b2c5a48b1f131e262c13b4a05940a281c6118c15254609dc0ac890917052de61ac84491f71286e1cb876b163527ce389876b05f60e5c36387b5127623b449e88ff13e62de45c094a10be617bc2e08a1b166a2d145c5cfa9171319dc9114b818f1e0ef4a56893d11fe1b1c5c44b7993e6182c17d8713072e1dac36387b5126a3dbc49f8807127a21cc5bc8b8b0b8252842f78ac30b96086c14f913f14222e047f74b8b8f1e52b43b583970d8e1ed449e88ff17130884a5085f30bde17045938b350dda513c82b8b4496f30f344f94b77809a013c33a49f38c160bec38983970ed61b1c3da893b110e23b449a8f6f127e201c5bc89f316ed2dee3748bfc96f30d3c3bf82bd077e52f461683e707ca0c7415291c496ef17045bb85ef15e12dde15387050fce1e3457a8aef0cf23ea24f9c71305f61f643eb8b77077a17043b583970d8e1ed458d8af10b961dac1cb86c70f6a24d47b7893b11da24f447f88f510e61eb45bd8b8916f227cc4fa8c1304360a7ca1c8373047e08a40f382b7036a06ca5c4c471254605641bb82191fb12e061f483572595214e42981bc96ef0ef4389876b05f60e5c36387b529de2c6c5bb85cb15d625744b0827696ef1dac1cb86c70f6a0ef45788b1b926a3dbc49d88ed110e0d3c3bf82bd297a414c616879d063a087c2c491f885f70bec58582fb0e260f2c8ec88cc943b0d4c6164a178f1a17cc8c049ab8efe0ae429848cd8b822d1a17dc71305f6233458649a582da50a2481d08d09d52336477831e918f0eb48a4431f8b822d2217dc71329de0bec1a38353069e0c7c46689030bde49ac89992a30ea61d5c29588c729421eb43b589f113de2f0c5bb8c03225624ec4768fa90cee19e460486dd1eca194437e9121013a4eb2463c5ef22661d7c28b87530dca50c450b803d0efa15f413b89cd039e231a481cbcf180a0b1c3c794a1079a17d42f98c3b1882511ca278c4a919b0c7c1a783530d8e1dac4d588cd127a4c2c89589a507a20f7c3ec862b0c4617cc2f78e3d0afa2e8a466c31f143a23d41a38353069e26ac48185cf0fb21f442fa85f316360b3c19f833d022a074c33094470ed62ebc642912b0a321df42be88cc8cc31ba433c877b0cc12c6e8d38bc49357) (q (ReplayFast.packedGroup 6 0x148c2388cad0ef23d9c0b685af128652e4a718c5129f62fd2a71d29f0a4611c42d785cf0ece069c3ca8cad0ef23d9c0b690ab0f9625147ac94e329db0ee489054e3a972069c0b690ab02b22c1ca7d94ec9287173c0b690ab0f9625144028f5902b24194a6c8cab12863142a6cc7af0df63e52855d4d9160d41963e589451eb22014832912b227e314a832cbb7171a0e5c4484cad9ece05b462a94d920ca32b43fb90ab222232ba855cf6702da31540ac87af0d8e0e5c88d82b705761d843ba8bf8a0cb1ebc7b3815902da31548c38bf906a60e4c15d91a3112621f417481b51ede226c44b893f0dae0f9414b9065195e1bec3b894e30ec1419654a8a990f5e44ac5dc80b32156419294fd29f20ae462a94fd29f29d253e458354fd81a22f8aa7dc3c10ef21e941a982bb07261d0c29894f7912653daa7cc3c10ef21e943b38b430a362b7415d83930e9b1d0c3a69095112e53de4a3926ea9df4004a158944a9db44fc5b847438d561d0aa74c1a716ad538e54a8a990dc21eac3aa82d105a61f0c7f683b90d8608b4a6b802aa9c3170464e54dfa9be2fdc1cf8bb6a9bf0e841d18b70a9b30f045ab54d396ae2d0c2f08b28a9a31bec80f54cf9dee3bbc29d8db4a9531b3c1d18fcea92331242e08c5298fb31f465754538b8232aaa27ca910b8229d29dfc6fb28314bce22b859c9b3302cc0c748e18c8211a44704c379b324302612c397072a2eda0d3d3bf034e3094a48944f28a64bcc2ba8b9506c230dc3b394a90a3215f46708cdf295a531e1d8816d114152ce3d68705203d52b65e88fb9180d4efe6129491289e514c2ba8c37293a503c9df549d8f522e541b087670a3215f43be8c2d19be249c7b2891b05762f1a979c575172a0d843fc8ce519c63b7c2be8be518324bcc6475491a93a30dc0d39491295a0f2458354ad8dc21e3c238906923c22c1c16790c928ad52a66218a5d14be515aa4ecc3708e230940d3949127761b843d68705294231e42fd91e115ba28744be8ac505760e4c493924104363d64a6954918ff22462a44c9271859515e1d89148a8a7069c5a8544fa88e30da612cc37184a30c4583516d82da45b2a23c471277530f66218c3d289e313a95fd4a10bf6505a620c78d0bf21f8a612cc37184a4afc620940f8f5a1c147ca53bf983252ac5d252bfa57e24629d6c5fb1fe94afe0d394b90ff1475e2d787570fcd309661b8471034e1d9ca5c93bb0ff232ac64685190d3a24646124c378f8a069c0858c3723ae4afc9d693bf12620ec45aa53bfa222314a9d6cb9506c21f140858ce319322e541b08ce30b824eb28c7cbd1231e301a9d6c7a3172a307c5f592f38efe0ae491283a10a6224ea64cc7a3172a2fd461283a1135624ec64c52c98dc249628ebcc3722ee2c1a61bc1a7253e475c95f8c370f8a042c8884c37972a2fdc64d8cab184e146ca558c36a57f1f140d3810b1231326698585c10d8e326294fd4b92317475c5aa4b1b872e1d9c58d8a70834f069c8c5929ea56719dc854529fa2222d5292cc3b10f81462e0d386f70f46475c936918b24b215d43b3897b12fa2cdc5838af3229214642be83a91a123ee456e518b8dee069c8eb926d0ece24648c5526d8bf240a292cc6f7232a2c1a538ca7114ea44ac9528bac93f71d2448d41a78fd2069c5aa43778d161cd20d3c6f70f5a0ddc8eb89fb08e21b5c0d38b8d1442287c83249fba3ae0ddc4fd525391da28724fdc59f0dae1bdc3d6925313f62dfe1df831e93f72dfc4fe89fb20c9494e23886d70dee1eb4a5085fb23c22b144be906496371d9c58d8c1e86ef0ddc3b3912b127623b48eb8471277628728ecc78f059e4a7c1e490c9252d287656e8a1d166d46166218a1d17a10dde1bb9184a3172cdc9298af286ef0ddc8ec4a1b91da233c2be918a86ef0ddc50d52538a321a727d8c3b32241286e23886f70f5a47d4562437798621d9c89589351ede24ec47683a308e24eec2ba859f0dae1bdc3d6897b12fa2c1c59b92410436286c2be8c2d02b22bcc1a383770f1e0b1c1e68f431f620f641eb86c3277e09b4711524188e23d9c908c5290a56536436151e180e200f401b806b25e646da8ecd18523af17045a1518b985a0d1c908854ea30b1fa45aa5177859245461d48f7aa2430ab4809510389ea478287dc3b3044a3e7c47e81c328193abe30e8eaea1e30d3c1df8713125e201c1f350b581da04c4a7450178dd219e49364c3fa97a44ec389410b81e230fc0858b510b722d1a085c7f90dc248743b3877125664ac41c883b10216161485a90850d960a7c10d901706a60aec86281b50ca619dc3d0892d124e24bc4398f5910f6201c7f7837905d60fb40508159021206540c550858b722b0a085c4810ff21b8490e877125664ac41c883b1210a2b7487882bb021615f456286cb053e43140da86530cee528459b829f0d960d4c2fe8b290dda1c3ca63891082170d4c15d8767158a1b2c14f821b218a06d432986770f4224b4493892f10e63d6443d88071fde0de417583ed02164b2a878c7f925620ec45835085a10a42d42dc8ac329562bc285ac5b916093ee67dc8712a10b2e5484290b5183e3124a558baca16b146c58390b529562bca85acc3716fd4236365829f218942165e88bc729562dc25b7c39516dd415e1d893c2a02f16e456d500b82aa06827dcce6912493dee1e590f29cd3) (ReplayFast.packedGroup 6 0xdf412a84710dc2286c14c8b9506c2069c3b387c30ea616bc2e785870f4a1de41c283c322d61f2c4a383cf19ba14bc84a82bd231d161e1be82551142056450d8299172a0d840d3876718521ab462a8cdb0b0e14bc61f425584aa0df43a1c39125611ab65fc8393073e31545dc92c9202a0ab43fb425584aa0df41d892b106f9161e0d38a1b18520a645fc82b9172a0d843b38cd91cd23ee443c853905d509561be8a1b05322e540d3876704aa1de41c283c30b0e53ec15c8c490d5a53bc627879122220ae41e187790fee2a3465a86a1128e3f722c3cbd117d60af428d874c870b0a6450d8bc729f6301a12ac37d14360a645ca81a70ece2a5c5498bf918aa30a464e82bb0efe0efc28d89fb110a22744939111063a1fdc43883e70e26502c65a870901a208040998587112642dc12a437d8532250c1be83850722537c11286e525ae1d0c54891488e870e441d089d922910e161c2837d1286286c14c8361172a069c3f98a750ece3b0c60c83c31d9a0dfc7b3852317490e161be894314360a641b08b95034e1fcc53a916f19210df614c8a1b0e860df453883c314360a641be8a71172a069c3f9836129be02cc69b802f1286405414b87430ef2338c672876714e62a3c64d8bf70a360ae47dc8e6927f6226c49283eb183a032c1c24a7385320df41d08bf494e32f1c1d08c2686fb286c3a1837d07862bca1beca1b05322e541b081a70fe63b0c4a183ad14e23fec4a18a1b05322e541b081a70fe63b0c766837d0e86339c53993d516fa2fdc6358caa96fb286c14c8361172a069c3f98ce30ece284464c4a738e861de450d829906c22e540d387f319c633945398bf718fa2c6e4d5914494e71de450d829906c22e540d387f319c633943b3912b295224ec37989ab17bd29c68738c1e9287286c14c8361172a069c3f98a750ece29c44a18a7294eb15042be85751dbd29ce538859f034e286c62a8c2916fe32ba538d491053230dc3a1c1a729c232ba14cc74307521d0c14c8a6f859205b489c4299a9721d0c14c915715890a6614c83a316a90e160fb8be28533286c3a183a9285e069c3f98c19069e3b0c14c8385202a2c6c032947c870b3e6c60c834f0e860ea45be81a70fe63b0c1e18eeb0592286c1c294b71d420a7ca2943858f6244e41c293d50c0a534c77c429994361d0c1d4942f18320d3c5be83c30ece29d45378a73193629c458d91db12762eb41f283e711da0a6414e8be30e25306650d8af296fb1d0c0d38a99152a2df40d38c9d034e52e42e08cae96371b9489b901504f643ea546c51b069e1de43d2876728aa4fec49381d32566502a3a6c7a50e991d0e85c8a1b034e52e43f987430a8215f42ba8b1b180e0f0c5464b1b87822a361e78f0a8e8752e485c8a1b034e1d9c3a18943951a301c62183c312852a363bc83c11286306464782bd072e2a2e34c941c928711c43bc85231ec63d9c2d781591286173c384943120c91d0e58d94b92172524428d94b90ece0f048c285c115162a3c5468743236e3d92546d4b9184a52e45468a91254946de15e834f07821de43d287670e8650ec9fd889b07ca0f9c0f994fca30b286c873c5c1184d2c6e85c8c49078252e450d8b1b193542e60d390b918a931d628c8c74a173069c50d8c29077e52e465785c1063d3f6e3658fda9a17102c7a04c8d85760e4c3d483530efa15f428c8767185a249c43d891b217219046848cf1036a32a43fb87b70d16194a356c779230a1ab4972892498eb52244fdc7a91eb227ea61bd4fb17ee2fd62e08bea977b1fcc2ba876719222fe462a85190afa1df41a987a9057634245de4b97a42216d250ec7932151286e50e905714352876a748a1d14bf2c1ca7d8adc943b52e450dcbf50aea069c3f98a1b172e2d5c8558b37143a2d5456e87b1045615f44938a5f100a4f549128b5097a705b48d04b97834e286c5e990aa9437069c5fa8a1b059e30dc5ab81a70fe61d9c5d28c750b9e177c5cb8b4298eb15f43bc87f30aea1d9c3e58f33128e251430188ed100a05b4616910106a62dc48958bf6974b1de45f28c8f06a60e848ed83e5052e40546468ba5218252a43798c74986f2f4c50dc1a70fe62fd42ba8a1b16ae29742be8d0b14be3b8c1dd94df1ded297e3038c8b1e6529765f294fb1885286e5fa94e923161ebc3bc81a70fe61d9c61b8a1b2546056452e8c8b1dc62d545a88a5f158932366468c8f174a297e37594a894bb1de42ba87671e6641942be944914ba297ca1c4c8ba57a2cda50dcbf529d230dc8c587af0ef2069c3b385cf0c0e1c1c50d81591f2a419250dc1a70ef21f2c4a28805128e23b4467894911fe129c3d782c70fe62fd42ba830f0ece3d9c28b87571dc6419450d8c8b0afa153c6168fa9022a0d1c1ab8677068209cc14290e71b1a031c1494c8b991e44ac5d24a1b91da1de416387671436510c6468ba519161baca724c37a31611c43d781a70fe61b5c37d8fb1236e4a8ca1986c302d6059c1148c3723c225f401551b78df61b5c23887af0ef2069c3f987670b9e181c83287cb09ea05644a391b70e6223b492086771f52297a656c6eb0d8e3f3a5fad29f0a4611c43ca81a70ece3d9c7b185af02b205b42e78cad0ef242ac5fa87090fee50c48889064a86311c43729431016644b48f084550a26018c155822104ca10140e292ae97eb1d9c0d38795253e))))) (q (q (q (ReplayFast.packedGroup 6 0xeb41e5838a834f098c0d38c53280a0ada0d3c1a704c616b62e58c3484c7098c2ba889b0b5a269452e949d192126962d682630aea0adc4d286e313fa53ec6468c9093fb0adc371889b070a2fe45f287790a3215f43d78221298a2f7c2f18fe7128e233c2a6840b082a3d045f949a58b5a2694131889b177a53ec50d45ad84c615d444d89fd04c616b415b86e3070a1ebc3b382210e0a2464a628c790fd211ec95f8b37169e2d449dc8b288b5b0adc1c2878f0f5e0884382891929420f343fc85fb20e21b6411c82ad009247c4146826503ca5064143847b0b5a431c696802b01b24f7c909818a85a70ae43bf83531969098e15b94051526287c3a182b7143e0b4c1318c1d11362e541b083b91749287e13182d3183a226c5ca83610fe60df61e78ecc84c70adca0282b704420e142fc90890e0a1e3416981a70ff21b6411c82ad212e098c0b0943902fe07141324263855a1b6411087050f5e099c13194c523e20a3c002837d0c96327c9ef844f25810b4e60c8795070a148c50f82b707720b4a5b8c2d129a90b4e1c282b70dc60b4c54cc7f70f810b4e37187af04421bec1568c79212e098c37187af0ee207143b082d31531287e60c89a51136286ca7d8a1e9437172c5fb49a59136069c63894fb17b5226e44d83b5056d226e15b8385134a226c0d38b7114360a6444dc89b176e1fcc15b83b31822301c62a83c317a130465db889b182230761e092ec9823226c15b83b3176e1fcc5e8c3cf1dd52ede44d8c1d15260adc1d98bd10aea069c3b38bb70b96323c28c857d19e23d925e8c1a718220efc5e84c1d91360e1452f8385056e1e342fc88a10ff21f5c60e4c1f818a066a60ec5f9076608841568239212e47225e8c3850b3e069c6088c6f063e30d244dc2b7076a0adc1c289a5113522461e088909137069c5e8889b16e12f4615b83b3183a1fcc0d38bd10aea3bdc2be8c8f0b96318a5e8c385171b1ebc2918b7d8f2a461a5b8cc35072e31ba58dd3bb0d7649b254cc6c108f611f496b802a952f338466f8812952b1dc43294a8f8f1a1d8252fcc411f2e49b2436c7c910d91ac636a87e90f750ade5478255076e0e141d882b707221d9c3588361172a2a5c3d28a9514ba2a647b1817d079e42ac6d38cdd14be14e429994ac95330f3c8558a9894bb1e945ca83610ece15d452e85190afa52745be4a99972a0d8466e8a990aea53d452e4a998ef21e945ca83851ebe058452f85cf17a22c6c6034a5f834e53ec10d8bdb07022f7a358c6b1151e09541db83b114bd2a565478255076e0ec45c694fb16e11ac65478255076e0e141d882b707221ebc0d38c5517722a646388a9517f21ea410d86d106a60aec36d91110fee1bec60a8ca90c821dec298889306f205645cb846108ee1ac43788c7e973741644844b798de652a254bc2b716ad1cae2e58b1887031b4454b42b7870a0adc0b6901b070a0adc0b68a8f07521cac1c04af3a8ce3b221c0caf30aea2e541b0838516f217ec1e5838096f300f401c8da895e70e14433c78d0bf24602395c2b7070a05b416783c90f1e43241c7816d16f23d1215bca8f070a069c3b382b70e560d845ca88670aea2bcc62185190afa33845beccdf29592bce15b872b070a2a3c0d38b9510ce15d44fed49d166d219e1dd83610f5e148c3c685f902c24eec7b192b92866059c0be86c10d7649b43db876105b206c443390c7051e3ce415a812500fa16742b8486780ee01cc204859d1b511cae54783b70e56069c5cd472b951e0edc15b872b15262a3c1db886707222cdc3b3851913fa15f41c281a72866307c0ac85b10b661d4c29586b708fa071e61081c693fb2a4434e89fc90cf15d40d38767166e14642be8af30fb234245be8f7710cd2bce3b38c8515e51cae1db8391070a17e43958a93183e30960ac81609527069c5494c1f834e1d9c61f8bb79822219e2e58c268e570e142fc85230b5e42243fc878d0e0a15e44338571009e11dc360816102ce049403d806d00e6434ca1c90c728da079c395828e856f52841c28a8f183a0eec3c787af0e0a24641e687b9056e1d7c2d585a921922e5c5bcc06b00da06845bc42b7983230741c285fb151e0eec48c87e90f721edc1e687050f1e2edc15b82d1151e0e441c287af034e5134a3b90fd26be11eca308f410b6a08640ac925311260de461e8c50976f1ebc3b04b9b9736172c5db47499eb21d241b14c1d983a5282450c7e311421f9a60eca8f076e0e14163878f0f5e1c1448c83cd0ff2432436991870eea30842d585a9172d30661c28bf58bf252825f5cbeb0eaa161a5f5cbe30ea6161a5f1c16d071a2f1e36085b4975b05b47af4ba5879e3af25becc1118c614647bb4a978de6118c8f64a93943630d2547d2b104a929ce382894294e317ec9884a1f8b9632ba50dc5cb18a5250e3c6928e91431bdc3fc425584aa226e2e58b5490e30514a1f46ad8ee6161a1bec6f506f9161e3df90390f850e1661d825486fb1a2c8f5865085330e5c5aa42559632069e1be8255298e0df412a84710dc21eac50d8299172a161c1c881a70ef20e141e186ad1442287c5e882b9196a251c2cb8fdd0b9e1b9ca6646ad834e0e141e187790b0e0e443b3852f857a50ec3a689250a5e1c4a0d3c58707220df40d38c552222069c50d8c290efe0a645fc82b904aa2e543fb8cb5112642dca6c8bb88b0f) (ReplayFast.packedGroup 6 0xc3c2f583cf192e33fc28c857d1ec9070e55a8ab3286650e411181c311fa527a52ac52f064229545bf8ca694ab14bc19085c116d514be29781a70e86087a46fc34f113a249c1f38713032a42aa1c2c39107260e543e087bf0dc61dcc5ba4375864216e42cf838501e2146c1df834f0ece1dfc15e87a90b1227ec442889d124e0c741f383e50e2606540688579238a237c1ba88930c7242542e786a90b4d14463b3877f057a1ea42888a55034e1fe42c291370b72087c4938397151a41b42ba8d09123614646448c950bf60662546ca55034e087c1cb8a8c94ab144452a8b6f08ee17b419080f1077e0d3c3b382bd16fe3d8ca6d85af02b2145c3ab93ad192e30b45d0c57d124e3d947ac94b496df295428883bf063e0c840788767194e41b492e8c89194214642be86411ec92a36190851116d529562e0832101e214441df87670efe0af452a906d0bea497453a89271eb251543558c111a1929d61a78767185a502c64a8679192529562e083210a2232dca558bc124ea16fc6394511877e0d3c190877f057a0c3c29781a7226e249c7ac90b70b72087c1c88510843f16e415e877f077e0d3c89b892511060c744938f590b0a1d9c2c490f1187e0dcc099821f23f1144652a87c10f7e1444371874f0ee63d8c9d6836114ea2eaa52acf590ece1ea43fb810b08ee17ec2d785b30a2e0564a5a891a8b131d9c63a452f864203c488845118f821efc371877306c23b0c1c98b6e878b1e446574321975216242888767078a1dfc1908fdd0de61b9c350900120ba4ab415e87a9069e2954546852f1696146c2ef874d27f60e548dc81d31ffa2eea546c3c5057a1ea46518cb10a36177c9fd9039192914be15e83c506424ab482e90010efe3f7435086f30a22295429784fb16ba1b64156837694ab31ec83a8c8119061e44546452f8642417486585118b1253ec1a78767064241742e783c50efe3f7437986a720024ab429782bd0a221adc23b8c8119062f8452a8ba1216e0e54a6488930e9a19dc44385190636305c63b4a5594aa295c5fdc2ad22691446a5f851086430c845d4c52f256127962f58523189e1f0a4dfc39305d10c861908589872e369a190c9451eb2251c47683210b120d3c85b8c2d128e23b45d48767231e502a2c4c94711da0d3c616832129f62f9a190cc91057a1dfc1e28947110e0c844a28f5911da15041a790b7063a2fec16d876728aa502c38986ab0c86191433b858906f605740ad811910721ffc4f289be97f7251c44383c5057a1dfc1a7831b03a63244476876729de53eca0590e717f532468a289451eb2251c44383c50efe0af41a790b70636074c7fd83c50f8a1dfc1b5830f079e2b347cd8c9116c53fee3e2836b078a3fec3f88887057a1dfc1a7831b03a60c3c1e78f9b15993fee18783cf1ff545164a28f59128e23b48a290b717661d9ca7d940b17de463e33b90fea28b148c8a28947110e0f143e2877f057a0dac18781a70bd6286c2d783cf1ec61b0435d904903a60d3c18d51859db21874719516f8db21bec95d515786c22fbc1c98ec2a28b251c47691378b0a1d9c3894c2b98563e0a7fdc30f1ff5448e37c84d6a1fb139438843778dea0dda190c04500860c8287dd0ff247a48e2873c6771931432635d84a2a1731dcc3df50ab8af218e2632c76927f9301e09b8c64923b1ea410d86cb120114461e282bd0f520dec2888c0711261a8448e508991da53da628c7ab18a141960ce84770bda1be427d8f6309a635fc31a503983a63ff2817c6d70a06117c22b947f253532ae27d8caaa0373dac9754ffb86c20d3c7664fcb869e0c727cdc2210df60ab414646a58d4a169a7bbc6fb051d3c2e360828e9b4f1dfc3b28a8a9a8f19e449c4ce7834a351c0de49e5a1fe279262acf5918aa49ea66ec1590b6132d62c281a68a5f0e442974caf885615da297c767078a1dfc29747cf8de617843e74cab8bda18ea545c2bd078a2a2a654c221051d32762b681570c71326e35b86bb0e6532663c887010cdd32463b392ad2842251c33b88ed185a43fc5d4456d8c724fdc31d44258f2210942b64c8f8dea19c2646c5030c75321e37586f3165931fe5809191161131f60568473094131be36e8fed18de00aa63cc7910ae131c60a2812898df101424d4c638a4644ca0e3c6d30eea071a62ac15922c9314e34c8fce98a31c1c63c4c4f8e9e15c2620c0191881310e2fd8477290e4eb25dec6f5177931060328112987b084c7d64c178f22305a61dd42b124e539a61bc47127ea1d4c2d74c07878a0af42d785b50b9e056460387ca91e31d3c4784c3584362502614c14b2801309e0a48128977b1b4c5de4bf98a4617dc5fc8f5e983b11dc9df4c19844248e2608c5a306f5301e7ad837a97f31e44215928325f615da5fbc6790cbd2fce3bc902e97d71bac85e4be58ece14646434bcf8f262f3a5efc6f50f260eba5edc52323692f462e787ca977b1a2c3994bb79f96251a5d2c6d30ca12e5636c8264969f079419e4a938ebe2dc423d85b694bb50cca1b85ae943f3d247b7926e943705ac23e85b693fb079482449a58db2099a331c6ef0cc5226e2ef8b368a9b0aec34c941b23510ebe3be857d0a32233c476854d22463ea215bc39d2385098e0e890fd28b5095606c80be834f069c15b838504c609541d78bea871705b48804263856e069c112838502da)) (q (ReplayFast.packedGroup 6 0x327e1a791db07cd326637985e10f8d32568328caa99271de48ee8bf2990b1c243f84c838f8a03c2639c70309a531b6228843098bb11dc2fd85ae989b039415a4c4788ba4d2a61cc3530ed21e6a600c7790f8d2ffe36a87ba97e308a46044be98f0a49da5ebc1f121012f0641d886524892ee60628e8b21264baa5daceb71b4a14ec7544bab8ed221f447691e717fe31925bac3db1d99290e2ae84d493d7038415a49ab8dae1cd439985030fe514ce07881a685db14cc17681c307622c42299cbdd05da0e441878361069e070c5b587a319c614cc4f58bd7188e26ac49d85c71ea2069c61c85c124d631324f5c34f19c61e8c1c88767075a27ac4d5893b2256171c5dc8bab0b8253fc5da49eb875a1d9c5f48b75225624ec4769137034e53fc52145338f461d9c1a7857d0a3230b47dc892717ae20141d6912b16e90bb62998bdd0ece0c3c1b0834f038633947618ce313d60ae41d0839f18ba2acc55a8bc1044a231c653851b1f7239a443c85bf18e623f40da853905d92f7607887f293d714cc60089ed13d6070c5eb9149148717045f84533948614cc2e281a68a670c3c1b08bdd0a66069c521c0f11efd14ce0e185331872290c52294570b7231b2299d1370c160d3c0e186e10f821fdc2dc8533073e324c6424533924e21ec49282b90ece336c17585331905324ea638b10990b53b45da4bdd83862f5c5ee89eb13da515c6428bf10b72069a648c46d09ea126a642c0f11fc9320e66c8e68990313d437c903298f708ac89e4c778cee3f5a39bc6d70e6d313e1cb8c4e93e727cc85b4c7584420ab41d9923898af3f5c954866e98ab1d943898927189f3d6440290530d3e1ed261fc1f119cd2f8e1d88be291c31e9c4704c3b8f62534260bcbf5257d304636e94d698131ebca624bfb8f5e524a5f7c4fb28490dde36983768cc71e04331492385a250d228bc3b102da0e343aa851712452f9e2f786b30d6e2f8692a87570b5d2eee2f9902897671d3c95c4ba98dc650225d0c78b193d2dfe0f08c988e6f140c39b4b6f8be61e3446f4a8d84220c0a53ac4df094129a62818c8d0c6a40bc68849fb8bde44ca34dc69b2351237e3ef8f970fc5220e279863a86f701ec1bd4773876e42e2386c7eb2221162636d8c208a5f14dc6dd45178d6e1f0a1bdc0730a1d087e3748679043d0dd637684e50e190c7e374870c863b022c8fc431b8fda1dca165cb5d0cf22d8a10fd28d2061070e1ba81a7043e0e5c2c2852f0ece145c2ba81c31a122ea47b241c38a2e0dec3d482bd0efe1d9c0e1852f06ea069c2dc9137124e087c1c98397072a16242ba834f077e2494441831b03a60c742c2831f11be0b2c3ec8ba91909237e2978375034e087c1cb949486f70dd42ba81a7043e0e5c1c985850a5e0d3c3b3830f06c22f9c66f85191ec90b2e7ac87a90596237c28c891b0d56341c1bd854b02b2340c951935f2299237e5358a692871144609885108b1332245f78bb30a32162448d4517869e0efc15e877f06ea069c89b892511060c6c0e9831d022a249c7ac821f07220c7c0e188df0f1a17e429191330aee15c4228859d00da01cc0aa815121b617e42918a1b0dee145c11082ad017e0a3a46fc375034e087c1cb85b90a5e2d2a2c4c641181232821bac9fb06ea0af43bf834f077e16240e1831f064203c43b9852f0ece29d446f8c8894eb0dd45bf49fb864203c40e1831f0dee27ec53a92550eae17bc80687730a5e0efc1a78767057a16c40ac8a8d185a14645d04a8d872e0e4c1c891b914d629a48e48be694eb0e541cb839303860c7c19080f10ee614bc1a7876717de2ecc64485190afa3d946718d0926d643fa4fdc39703860c7c19080f10ee614bc1a78767057a146c59f8c2d0afa249c7b2942b19c634245ae8157223216623b9c5f324c10e163f49110863f0c8418f81a7043e0e5c1c28b6a8a2f1b6437c84770a4617dc7af8a1b02b2059c1bd82191f45144607691aa870b070c36a831f034e087c1c98321243a2b9a1bec32116990c7e1df838506ea0c7c288837d070a0c840788767151a145a288c37d070a0dd41df8321063e329a1bec32101e2070c1df834f06d60c3c36a87bb0ee60d841be4385864203c40e1839107260e5c1ca838518022acc55a8bc10db214446538a8d17f514460e18321057a1d9c87f86770d16315ca05438581e20e120e1c34f0ece1dfc15e87a9061e14bc0e18511034e1fe42c291370b72087c492839713f629d42fc85751a122ea44094a758f520dac0cc912f1962297c32091b1192927ee1ca839707221fe48ab8a8515062ecc9528c668a23070c3b3832101e2144453a88df8bde145e1df877f057a237c7ac89fb22ca145c66e4a758a220dd41df852f063e2d2a288c30f06d61ea415e852f03860c8407883970a2217bc897877f14be29d449385ef0ece2dbc48d8ba98a322cfa5b7c641177514461cb852f16de2d2c1cb83930722070c2978511069e1d9c15e836b0a362ea45f085cf0be62cfc572949716622d742be86ed0dfa1e2c1d78f6512221a6c11090fa97c30c8407881c30a5e2eee8978b5c97531d9c61d4b6f872e14bc5b141c38a5e0c840e181a7043e0e5c5b54a558d9240820e1ca550b3e14bc3f883bf069e1d9c190877f057a2dfc65b94ab17822a340e1858911be315464b41c387220e4c0e18c00951b0efc3b3832106d6) (q (ReplayFast.packedGroup 6 0xb4c0e1858914510b4e2c48a0880271dec33c9030802301bc036896f00220d9c1e58039007a01c48d3893107620b4c50489e71556004c3b782b913263fdc3c685991b51264e3bf806d007200f403880f10b3a497465a913719c236ac7678cdf0a6b249429a881285a725bc49882d3234a264c3f689b18b8e4972169c3ad07220f2c8d3801102da17044fc89d514fa26c4169893b238524c64b7806d00d600e401b893112f6264c3f681a10325264e3d98cdc92f716244c940139412279c1a68aaa80231e3c3829195059e4f0c8d083cb00da01ac01b8013002200f40379057075205b41b4833f024e285c90f87f9017e49bc397849d18cd25be4b791a120ae05b455985c1150d25be5068aaf12de0bb24bac08301864ff49b1496f955e283485c81c3059228b24b5c42f0aed259e01d803d0dba1a5c32a49559ee201fc2e794a112ea26644aa8f6312de17644bd91c912ce16242e5899292ab25ac2f1896f2892264c5c6895520ae258ca7d898aa893176c4bd85e312de49ac2e58966a39300dc01e91c892eb173ca508f7100fe25d401b803d133217542f0897b12d616fc8e489668b131dc42c44f718b9e52847b88998a8870134025875f0eae0d12a0ec04d00921b0435d82949ee33dc4a0e943f92e2178c4b6541d809e012c2e787950aee148c953c96d0bc225e27b8c04f1e82012402585cf09aa3dc423b846d0d6e50743ca857723c20fdc4bc85d512fa13ec953541d92e2177c4bc4903a73e12ac481444f81ba113c261850e906720cc9824b7f898650745bf911ca877062c0c6825f0169342e6858b08a6eb4dd448a4057834a016402b886910be23940ed92f7069a1a1aa1bc05500b250dc08c441787e2105a87bd0f7022d50de41e88b1082d50d621d8810a86310fc40853aba756202aa17c21717a94baea7992eaa85712ac42a542585b63ef2a10c2171f595076261830ca83718948055419894e176ca69482b90d220aaa0ac5a30a9647e2a04c14703413dae7b58914a80f051c8cc53fda3fe028a806d00d27f716fc2e58b4aa01b403459053f5819647129efc04b009e15ca9dcc0f526053a2e3088e8aa75b32d42c6538f840213a29a5c48901554b5607792d4a6770524a3e4825904a4c460619362a5db034c0cd52e5808a07dc40552d5827204328ddc23b23754afe0fa831503ad3f8e3878fe311b54af61df8b10a57718b42ce52b98c364972959c63f24b94a7e03a807903414a3e994928d88b6144a399c6b90d7a1cca93bc67916bd49be37d90cea4db116c84c859ca0f3116c83c5261a09a3fa4331525d834e2d4a929c6cf261507a601481e9085d491630e861b1e5548f665a879c9ed32dc47b451e18e9e1d4c8f04bff97fe143a91ccd89095e3c7290dcf2f1e4a12ac6c74f2d9e323a1432e86971e59484e3c6852323c1451623b9144a4231c0c23684dca3d301a48f4503f8df2013c024846d207d47ae2e38a20a3d301942cd4c018de630028eec6fd0f162dda7a8c06500d2166225dc6f90d6e12ec3984caf8eca1b1c37587791ea232bc1e883d3247d32be7a887650d8e1bac3bc92ad284232bc4a44f518d8e1d947a8930aa3ab00ec99d51b1961646c48ea94ff23b94786025804f0aed293e5288a4f005547765b28b510bb62eb459651d5a3622d948ea8b3b0bb22d428ead1b1161605b45b294db1676178c59651c989e6127286cd0d9017146e63ca82d10ec146c658583cb236146de0b694daa36346c458551b58c2638ea8d8c5cf204546b62a285491bfd46ae24484ad23ed3ebe09b91f89dd70f841ed8eea8973113c7d7850f09721b0a8c7c31503b545c607a9170a313013c9c7516d969217545b44a05940a41aa8b2c1492331457e1e08398a2af248c325866ea28b1c0c26e513d88da486a48fd0011fd2247a89ac87d29ed2a563458a94a25319dc49c47418e821ed27e6c7871f991d3628c87830e9916ae3ab85ab0fbd444e0f49402a1f7146c89450f184360e741e0888f911e43c43a091e8a1e33f7439e888e91b71b1c3da43658cea19bc1fc941485ab085c1b2422f85aa08bc1c7446f88de328a183c77506160c1c10791588d4b3d2446d85210bbe1a9485e4fcd8de23f325c2c7b922be1c3a3a5c7af17091d1638487f68e7f1d2c3a2873f072e439e1e08c538d32314ca0387b4a1731dd4037803b007201b4a2850ab8aa615d27d0c46d1f4141d683a8b02a127185c78140af8dbe02ba840c1c315f53bb6078925c9b6336c429e8eeca0eb070c5775065960a070c5784bd7808a2f5a819c6f7206531561cb8c549fa31b947e850398db24622817c5c11699126e238849aa0531b0424d50218efa444a806c5c1162d3ff62f980f10fbd3fee1e5916c9f47172c58b4f9b872e0f048024f97872e0f047e74f6587864b54a054f518dd61de449e893b126a23fc4768f490e1e1e6c1eb92ac96f30f0c5bc4e6981761352657c8ff195d109e21384d2978f05b45e38a7a97df11dc5f74dbb8ef20f043e54da78786165a686c3c10d4d34262f08b2e8d4f1f343e586a723a930a62fd847702da16da1e2c3c518524642655c7ed1955341e076813123592fe68088bf89a07171c5a94cff81d2143a673c7851515337607887f899b71bec5fd4cb78b8e069a5cdcb9b056d32c68cd8f911e811c8e39186c2995f0f743874cab8dee4952651c6d71875) (ReplayFast.packedGroup 6 0x43ee0089148a1cf00449574f7d80223df2872c011252d438e00892169fe300447f850e18022438a86dc01121c1435e00890da87fb00441fe4d1180223442485c0111215418600890609e8b00447a24f5580223d52803c011200d3fb60088fec925700444954f3b80223cea7ccc0111f313e760088f9c9f1700447c5402b802200aa03fc01100fd42e669d82371cc12a3e3d68a8ea1470ea41824fc98022116c7e45091826a045a0e5c49503964c5a085c7c5021537c60238df0a0831e9c87d4a3b82a628ea122c1f904893a2e0658e8a97af00cc5eb4ffd8f8a3ff27e5c77f1f9531ee3d88c7aa0631f14a0c501f87864af21b2c6bb06c93bb63e28eec9f0b1dd47c24e478262391a20bc439082d40761d1925292cf0f1c4b34fc583e24e5200ac5f900293f062fd914499fb1dd467e4fb98eea454a7c0c77524513dc63ba9246860b1dd4182430b8eea0c2a7b2c5f924251d463a887530e9e0c027a5c7691f71300e3698c02937f0aec4df4f438d96499a393c3b30e4d3b3e1f98f809c9b004422f82151a21391e076810c9c83199c8724e2b865a441a6f8c0d32869372e09880ed0a96279c9694daba92e35961cb83a31575357e4028f59057646a434f837299bf1e0c8734231868a0cf4080944482e300440b69297046105be00881710d7611dc0b742658092013c13284d519be180c027804908ee4f8266fc2651ec6337c4be89790b7625a26a8cc47031533863c88b7699bf01240278265196f11b49f04c4780c6005c1dc80b4933b1acc35b84d684cb09944ce4c21809e01240258d510956372a5f1c74f0ea615ca132c2651567171c4be426584ca52ec4cb4265931e25b43bc897d12ba251c476899712b209944ac876912fa25744a388ed0bb61de4559804f0092012c5f18d8b0f3a181c1a685230ae61e544b04be3809e012c2c089710a4615cc3ac879512c22f8c1908964982f3f5ca0281d0976b050409f879c96eb05fc1624ab3954225f2557cdf1095637da555c06500c60682553c9790b7a265a550c5b912f12a6e02780491c9a35942558e46951718647264a87958e2afc20a8ac0950713cc84e84d527e2418a53ec6d708da30ea036c14b08a201b2199c3330ec10c263ba8308947f156c8b14a3ba5a20682516d091275928a665a8b530af62cf2511c14925fe483c092812b0ad23cd250bc0111f6e4072508c6911f81026669680bf0a26143404c86fb27a52836253941929a6174c5a64a098022311a500c54b2389091611b8245001206ea4fcc02f275527be06292ea93cf20a445893e893bf192c3b049db805e033c40649d582a24db24e4c15125e527060aa89b98c4a16724dac07700ea1a5a4d4c0111efa1cb479c49a38bc62cd24cfc23b103d262e065935292f700443ae9061203d25be1ca839906a648ba4aac9551c820f5c719495587c62dd2166c775059a0c2a447c179028e03f40929407012e03649e180bf1ec605ca43ac13702310a36115828c8f9b0044280912c8e1f38b46af84ab1c5514d6008804b2145145e7508d310476397216fc6f909f617b493c406f8f0601ba132c5791e9908e63c185d90e7501c61ce888e80df17643e3406d8abe1652035c3c3053e3d2c94e403d8f0a0e5c545403b9e961f3201cc6eb0e1d00de1e094f6805b1bac7f54011806e08cc008897b13161d943bc87b30f8a01b40358039007a01bc038912b127624d44768f49005a25545f9904d233a08e433b879b0f320d4c1eb857900761fc415a8bb480771b4c01d803d182a21d44ed4239807600f49118a9b0da61952016c01112f6262c01b8765225624fc403893b11da221c1d186cf0ef200b411c8265069e0f0ca05871312c640141f3844b0282080414e8685057e23ac021806084cb00ec01e8a010da6195443a86770a2e1e6a11cc06f00da0d9c008897b131600dc3b2912b126a3d2411987b30f8a01ac38486eb053e4a743f882b50f923a644f7896f0a2d00de4bd898b002200ec01e803704ca32bc33b86550dba08e2132c037002225ec4c587650ef201b4035803b007a01bc03889b904ca195443a86770d16267c4da83531eca1e6c4d1892512aa49fa132c037137225ec36b82398b9626a201bc97b047200dc13286e50b9628ea132c239006e00443e2897b0f661fc44c587650ef21e940368039007600f40378655229a19dc1b489df06a636b43cd8ce31da2397c16f8534806f0884008897b13161d9401b803b007a1bac36386df04ca4b5c14b839111b624f447f870f0cee19524c9c04321ad25be16490b892cf4684167901103d61e4c7a1496387860d3c1f2495d8bb63002498c5db0de61cea2c4c353247d14ce2c0877d0f39121e243939e8a2f0d3c1a989c889970aec88d42d38456145a10fc3bd14210046036806b00de01c40088998802b1e348ef4011802200544c589631232070c4ae4015802a262a0d3c4151f89005600880150fda1fa411c8cb500da01c42ce803b007a01bc65b8a2913820e54369887506d20eec4f383531d7d0056008806b006e00f40378071002a288c0e18a0129420f343c780f1034e162455385c91476259c36e8f4118423e3c3aa849f2082132a00ac5330022005403780710b8e087c34b858905a6305c2dc8a82843f00442e3803b007a0b4c911821f0d8a195210fc58900de01c4550877b043e259c2738a3e85a7)))) (q (q (ReplayFast.packedGroup 6 0x9cc1b24d538086354a945c45728e93a4603e8e90a23301dc03985989d47117c34b8e9180f216621c1d433070536560a58d1e9b2709cc13c94830861091e12b82468f4308546b042598492096436143f9a2320fe2334cd951b25097622884328497092c12e43f98f5a520c5d083f90cd11e7e3cf873d0f4139ce998932f02e5396e382828e9bbb1c1487a4dc99bba3af418c8e729b474a2c75183e307b63b1a6cbcda31d220b9472d4d2980424e4a68dc031006a00bc68d4d179a2e34a26a9c0471aa5364e6e48d93026a365aa34d4b51631452e7bc94649a2f034468b4d299a2e03540668d288707008ca4c433187c63b5a16cc3830ec106c60d8833105b110c626a8451086139bea348e6f22954e4e0128172a0531ae481453838b46380e56d835316911366069804302664e4c9c14475957e2c9c5978ad7053e0d4c70144318e06136426a84750861374e0218dd29adf03446b754c5854e1c14a5090f4a92352446b74d7781a603146bb4d9582723652a48c0d529210fe61fc842ca97f05a4015540985ca41e26e9c047008a374a98dc85903794b5e026820700fd4af606c9408a397139c2728a30813b02740b9467ba57a19ea798c703294539b6041931a9baf034c8e54dc9827604e40988dc89a5f34bc6d14d6180924b5a69ad32f016934ce69a8d231a6535767138ea107be3a62697ce911bae41e47364d259a4a3cc421f8f1c9a4b112421d8f269a2f345c06580d31a5d345e69280cf1c41345668a8d5d01863492689cd171a263582a5ac4e709ca2c4a689c0cf0192344a6b0cd290186358268bc0cb01a6031468b4ea39d220f6475154af8266487a6cac13f02663652a56c61d0c223ac28e8c04901ae01fa8e5c0c51b1135be8e891cb1add3abe30d8eaea8631154a184d158196031468a54ab833a067c03f549d8c3a3aca7f1c6c70eca3f8aa4bce991c4e0f64753543181c650c235ac6b50d7e1282a4ac29f1595437e14b90df07c20f7471954939db20f8c727409b845a026c1475491818e3582a44c69723ba01faa43c04f089a01faa3fc3b70ff151de48c91629aa701046a9546d818e0334689546181da046aa18d32f274d348e02394309a3f03f40944d1d9a4634743168d1e813b0274147545b9f020492648c6d71921515e0a5859aa6b705549ad5455800a0a52a29c91510721444422839b01f5427e220909ea8a31f643f94e9789564c6441684169ceb38c471283dd1c6d0be63ba82f90ec139be12994689cd739bc735820103e639d2735ce6f1cd607dc74b4e6f83ea080c0ff8e6e984f0ca4613544d868602d2a24c7910ae5505e7a09417223a00a4a2643338aaa0cca6e5c4af1b95511621d84a91b954f9e25793e69a7f511424484851a7d5116788848b1a8542e66ba84ab1d5937b690d84ad0952360a6a0cd190956350228bc53d1bd908d628b8235217101ae1a7806aa87317d499c4741873a086c367874106e550d62c08f4aa833054c0738a08a81b08849fec6df0d8501c610d8070a7d316ec9cf4be18d821af42f78be08b1b04dc2a4858c8023012400853e78186372a9f0d4a10fed4f5e10682510569093612681ab83560742469c0f3088e32d446953d3840600c409d84e8a6bb038c22a935ca78f0374024815714114eae07692c6a72b4adc2c88f7ca6c73cd494c4cdf85760e4c3b68cdea62f06c40f652d781b601fa44dd2d711362d5a979ce331dbe187c76c52eb88da1bfc26b52d98096013419d5031809a082c03f44fd8c1640c227bc4fd09ee01fa5a1c6b70d66012402784dc9137226c5a1467b8cf63cba708ce071c1a1c2c70852d7a5ae2d342e88b40a5af17642ea8b34a5a736249888d42a57b185c30a8f2aa0f71ae4359907a9917322c2ed85d9164940c681885d5164d4abe1418d2d0d854a963b6839b19cd48f615d839306e50eae3f783aaa3db1d9c91e434d869a1dfc3ce44838dd6086c14f83c1072a1f2443691ed121a120a3a6c76f05761d324b3c70104560f1c0f591a112ce412404b8294a2ab01ec8aa5279a4f2001294bc211042e0c2218fc6c909ce0c7a93fc5d90baa322293cc68b17493d6e1e08fdd1eb6468a937c223278d49b6109820f04c1499e07692dea4a700bc066881091a704dc2c688d310e9357e1cd8d5ea48f03cc0af5241809a06a48a9416f845646841e3941d02dd48be3bc878116b543de1638304978307cc5e08827016e001c00490f6a45305449ad521f818653cc98850e3841a0c12436c21b0dd60a7c4368fee8fbf1acc3ef4a1d8a4a438a348c0930169078e0f1869114390e9e22e851484d30e9ca148225059245fc36f81cf04d1485e1c888daa42703a495b910d0a2546a6071850e86f70dec31b4fe98d3e46a2785c6fb0e6122561e190008d3324e47f48fe685df3c2c9f040f981f251ba121c21b057600bc019803122be0f0444a889310e621f412182ef0e7a1a6283cc315216922e696c82e710ba20c472345dd8f0e105437885dd08d2148445c84b08023004483c51df802249b28c4c01123113da60088f6894d300445344c6f802231ba5b8c01116e129760088a5c952700445494b9780222e5a8ecc01123b147260089240918f00444635195802252ba280c0110a01454e0089438a133004484c50878022421a8a4c0112819451600892a4a26f00449f3510780224f5a83bc01120ed) (ReplayFast.packedGroup 6 0x9248f894c7016244bc12e81070e1218ec72c94690d02371a083c2490e12041c05989e31d2231324f1c1070492037c805862f02aa531c058912f0e123a8c4f18d7f150527ae8978cff2671041e38494c7016205541248107225e3a44751859913d6115c5c74ba19bda48e490d410782aa35fc12480b1298e2e847fa87590eae037c0bb8107201618bc897843123c64ce414282830e06425c269926f200d2e8612480df02aa402c31794c7016244bc3848ea313c709248f894c7016244bc12e8dc70d0214f42cc84571e2e1c2c75445179df635f471c8db51bce3be47788517018a372a441c8830ae91a066928d891e3a37e47978eb3018e372a282c0c901aa35d213fcf7501c618ea124c505029609fc12445058a0a346c38494c7016244bc1248ea30aea3a4488c863b056a40d448c907304de1b9446f93730e9e1234a7545059a361c24a6380b1225e092475185790aea18ec279825d1d2218ec0c584df13c644bc305863b09e614148528ba11aa632742b6812f206a246446f8757226634a46ce8e6b1782066c9c292ab109e487c3408d489a3709240aa93352661278e018802f1a391a0627486811da635bc57c424993c60924a6380b1225e1c246c98ff526721c0c3a7875719fe116c9278f6104f2064c0c5837f070631b426e86b70f76403267fc2790861317e38485750c76303622d8cfe93c70924606870918be166c12494c7016244bc6c98ff526721d3c3ab8c5d1b9e130c751856d193a04bc0c9818b012e0dfc142838302e652c40758d1b2222278a6cbc29f29ad278e6e98e6b13c60eec16d8d971dca43a475d4d978a2e535c152880b105e04346cb4dcf9b2602c4a638ff50eae317499c8249225e3a440c9818b06fe0e0c6948c6d1b3a4f7472d459b88b6166a6c9c70918be116c88c850e98c3088472d4c5fa98e0924617c0b10c7615d2606d31503150926a6380b1225e15e43848155266a3a4475185991afe115c1248c4d206a246483982791752458c6c98dcf1a7e37b46308c5f185e31546064249a98e4cd438480b1225e3a8c0aa859908ae371c12494d70a7a1c2c78b4e83819a033c7594ddd81ba143a6e7cd251bf2350c6e08f1d1e5e4f9c6c44d6f9b9e3a0a68ac6c7279a236a5d0d46d1a29193e384850b28d23aca28bc445087e3c3a124cdc10a7a3c42058c0b1049205eca70824907f3054413fc59927ee193a124c3f9049253248f842498e12531c058851708be537c1fc87ad0aea3a4488c936b1d4617d482f86fd0f1605fc12480b3056a09fc86f94d684ff126488e827f0ce9092638485171d461e2c37e94c720be15d42fa911901620fe43d693171742092499793fc9743145c9b580b107f2531c0bf845f29be35723eed1070615145e1fc870929ca3a444f580b107f253940bf8e9128aa12042ba86210c4a17d4305931f298e3e246b78dc7006204e40cd853d109a20bc6ee87db0fba3e1c5d09117223a055c28b8eef24ce3b427c3c19b10a20fec12e8d2510223e1c100829b150e3c9a6eed4c71bb95396a2a80b307f1515605883f90122515488c80b4a8ab531c2ba85ef28572ea480643f981620fe42ba85f528550fe6a7480b1298e1c241fc845f1d46537c82f819306fe344c751878b0dfa1eb49e7c49d0dba192416294a29a2718842ba464f88ae12721fcd4e9090202c498f85cf298e1b742ba8e912232182c2f785f50c4a18841fc81931a8a418c24e84a11252115c2cc815728aa1f6c1bf93cf1a52193c6898d9d923207b2689cd25025e344c38494e51b3a0ad40cd8233109621344288823211622cc96991831a8213aaa2ac7090fc224643a794551ea553967c494e51cd600bca7a54e98aea1c34a74542ba232429216cc7db05b1386e06280cb1a31373e18a8df29783389c6b3942b1b9e2f0470d472b8e562d528b9c7050fc102c6a7085750c4202c40a8936902a23a442cc8457093a02cc36e865522e60744012946ea9ef038405982b4a9eb354c6928de11bae4e12a15ce331b9e0c5470d5331a6da12727c3cd751d6650ac75640b1a98e53842ba860b0c4a1884a7b85f523e23a4438480b313d602c42f785cf29f23e1c981814b2662117ca7a4f878e1202cc30591f11d2227aca6394f526d619a43868f87053e2b34a7ec5c115853e1e7c38e0713de35d2a7ace111f12371c09c89ef1b1253d46ba54f9a98e53842ba94f70bea47c47488709016627ac6eed05f12323772a7bc5750c4a062aa7ac70b1b2151b6068946ca9df1b941334de1826604fc6f054919c02376c3858df8a1931acc8644d6f9ade5242766c319062a3b32a76cdeb1baa0c446f04b8f84a62e3a73dc1f51cf5357686f8d5ca9d315d42f7900ca9cb34c46a4870b1a85538e30e93849b8f371c6d254e18aea17bc80694c72221537e31292308b3745542cd4dc79b8e1c2c6e04d9d9b9e36747198e1b2812385aa6bcda50a7a3aa2a6ac45b0a2940de81b815e9b3f524c7594d979b3e0f8c6d64d2f9b2e34ba7c4cf891c4d534664187f8a99b171c2dc8b4aa98f320ca6387090ff153262fa8574a98f1fac2ba54998dba194ca75824d09314e4e09a9392813b0274147822922a5027690a809ca62f024405a4a7f8c3a29fa2dbd0c70b6d40a6002931706110fe65d083f9223a40a2638c0f518e1443e3b2910ea8d352d4a3484e316514e4e18a8bc0a65f)) (q (ReplayFast.packedGroup 6 0x371c3f98dc11949371e2dc8c889b8318343088e54994b1fcc2dc8ca50b02180c7994d9f8b8e3402697cef70c3638e268bc0c529e64732624c5c1189127be4f78d7c9a030a643f9889b0c063be214cc299160d32de5b48b1103862bf2639c6d920112f062e28b1e9487290c5e04c698b8a31a25c7c77907820aec8448f4c8133037404c4a8f9be6380432e8dd486631874198496b8df213720efc28b0df6079c0ef90f48ebb117c22d87388d6b012402784d48cd71e943c0910b209917de44f83e68ab32c742708b2c835b431c13e4093835a024c38483b9141913469cf91ff262106b604981ad0cd61c2435a93330fea2a3c2ac84d1099a09d42ad85f7075a091c3ae8d01068a4ba22fbc0930e1228320d6c6b5151e17dc2ab81ad12d52a3e35a866b26661c243fa8093151e06b4549c7d724b919ae04986b5035a19ac2ab85f704f225ae65b8c668cd706b435a80930e0e09e4335913d18cd1fe6337896a8d6b1c243fc8b8f152606b4291859f01262a3c2a094691c9e31cc2ad8df902661ad406d90af218e16d235acdf91b120c74706817f02fa1ad2639c093151e1f5c3954b8f98ce2a4e0d68d1d0a4611c42da817f0dba0b12547c15520b5283679c9329209e16723f1cf6318cd1f5e3eb8e4f0c223cba3ebc60f0c3a395a13dc78d0fc506b6384809308b64ad4927846d035a1f5c2ce426f84de09ec36147d798a23ce20d6c7090126116c0d692b48d6b37049698f6b1bf11a0621d93748c9f423c9d545dd8c2e066a288d0072619139e1a083cf05151276457841a88eb11b4863437f85962d9a199c84b109a20dc845920902310a8e845898a849b03cc96341b188da31ca04eca1b1525024e04e855b029606c4049915d28023e2434080f98c22497204ed15d049a19dc07c809d0362024ca0081571b3e4974a3484e720da2c7c5908caf1645093607c809d0362024c7c49491026615049948c670b3e148c7b1824d1c2216d48fc9469218e022c6c4424da92205f46e3864f0a2251a4a4982db047d02768ae870901260274888845f03624ca4a00807902a21a5c3c882a30dba418c6a286b50316526c9e790a506fe0a4204ec1b10126093404e82a382fe447c68e409d81260934a488f890902345c24e84570b3a05440ab8dc70266150492e809d122a52742ab82a2849b3e241db823f24ba52741f19184836303e4384928f035b3d8c68e40f98126444204ecd1d18c61a04308872a81271c2404987af0a463d8ca3f87f70f1a4eec7b28a730bf24ca435d8161218e2e3c0b3816d151e06c404e4093a2ba024c12687090fee4ccca3f925d047e03e42728da281f316e459340938e121fdca3f824d0fb21f5c5c787f90f720ccc3d683b926521e3407c83b12946062c3488093047e1c2492e8a0d08be500403c806518221a5c7d08475035a436c85581e71c8506b6272878d0f5a2a3c2bb8f69035a4dbc2ee8d2f0ba64194a4a4a0d87724ca407c83b12946062c506869086671e343d6814b06652836886916729310936384845b28fe1fdc3d6878d0b3a4a3c03c815102aa455499985fd0e0611b45c787f907621ee4a5192af0d86062c908824d258647ec32b43339e6a0ccc09244fd941a534c27e8b3284631d7c11849038876240a329c2970ca53676067934a98371e9c60d458d887a1632241c6c90905090e1cf82429b2f1b1c1ba49a38bc2268a6c9c1f1240136163c68ffc9adf17d48bc4d538262518254ac6d5152935260f893ea9a67196c7964a17a5b2285a5c2c77117092ffe8358bfe93f3032c4fc4903819e240a5cbc7af172d34a63d791c89a4f1b048a44d259c2608dc6934d1da99a462a68dc5230bf216c267fc611269d0cc6308833129592a9e553944e994f0fdc9af8576993b115c9d74c5f8d661ae41474c2f9d4e376c1898e9892ab2554a4b4bc1a17613525c7c7b70ff10a8e0188839107a422c151829f07c6460c69949eb907a20a498849e38116491a441c61d25d91f7ea6d90c70b651efe93f8ca68d033cbc8418eb88ca71aec36090968bbb3b5c7428dbf1cca50246fb459b9fbe3f8401c456da55206b419e451785560aa403f447981a603146c2443182da180a1fcd22522123d32083c1871ab902c6a6380b1020e05442ba856d020e060421883f9020d10c62ba80b1298e041c0a8856d020e531c0588175030610c480685b10b661d5c83344318f7e1f043a787de84ff116c6ee424981ce18bc9464107a98e51dc08394c7016211e444184790162531c7fa875718ba1d3c124843101c209fc0bf93172326403213fc4310162531c23c81070e12145c13f863a8a2f166c4f54479849210c408394c7016211e42ee85170c75177623c824908621c2492594f68a2f123c24b907304de4dca23cd4c7016210c40838c5e8863041ca6380b10a2e220c12481070a2e10c405894c71fea1d5c62e874f04fe05fc3df900c84ff02c4a63870326720924083827f0f5a11e4047943b255d11e605894c71fea041c0c6870908b61d3c381824904fe44bc23c80b52876096c7518652886302c4a638ff50eae3174897863b0862478c5d48c668a2f531c0588249020e44bc2bc870904ba1a0475189e309be125405991f10bba05fc7f28517206a36aa2eed12f2546365c5608ac7157e177456149e3a98e30ba340d4c701620924083827f0e121a0422d850e8d03) (q (ReplayFast.packedGroup 6 0x442e10493eea113177c56c49a3a79242249e489a30bbe2c92884c7752859440e8b892891f4d3e7e36c8f9e8e631b4c34a8730a1e32c9c59a89391689109e8038427005542ee56b90bb15b1144629381e70a2141c69df8d2d20e143a61e18af0a1bf070c56850d782ca52fa863c6ff22624a0c21591130a4e401a85dd19115bd42c61768afca1570e4c3a6509f95fe2bac0e18b1ea1032c3c8408b66a11f08ac38e508993462c9a841c0dd214941962f08b308d7b41945a446b98d721af4398507595f241d45974fc791863f1a83ec0fd222a4a1409342d98f5a0b62468c8d1204141d63798be8a0cf1dec1aa867f0f35418e59f85df1695418674287caa09f2d144b38af0a0731dec5fb502b92322bda0d6c0db035940261e08b0497ef1ba45fb4ffd967a3f9c5974ff5a4462c227f1d27716d119be35d847d226e19ba7f0c57d16053a5656085e3157d3a163bc87831679287e1c98a1e897712ec26a460d8af21832047c049011d24de7428936813b1d7c04e45118d6a14425ffc62d17fd2e3e0508e9491230e5c448486d87262e3a1fac39510d908c63ab8230812b02541fa4d9f8e02367a6efc1411bbd3f6631792349ca312347284a2d828228b27e5c031213d2ffe22d8bfe8e57370439540718d9e01c27d0c1472455127624e88009f1312142784f87a9420d827b5c0e908b641da5c9c56702552dce17e8c4096db2db45c98b729ed3084418242ef8e0e0bba7aac06900c61452611cb2f1eaa2bb23dec6d50f792d4630d8ed48e4720dc43a47178956308a2acc55916a10c6638b8722862753b418983189eab2c041908b3296571bcc5954f2f8c0a447c3034e919d222b441a78ae29e5b2be42c08aee91e323c43bf878516d123c657c877915f91ac647886b09d9b3a047668dea9e2f3bdc30c8ef296a351a45a84f038f2a0d020d5c1ab1fb139e65918b1f15fe0c845754e7796c22bdc5b283211615378e3bc925f0f3937260fb8d2286330c6473b4311862237246f183151cf139ee35c90b09ba3080c73d44918c32187471743119b920c4c1888dd087eb12441fa4ef59a8a1284830838e8ae71d7c2b9442f8062203a12fc56f0ae21e44217424f849e097c3614eeb8e9e1d4c2b84a1f8ef20d4c15d83c1143e48b2774c06700ca0da496c41a78f0e069a1a6c7690699308e21d907c97db1d949494bc598462f141a78bec98470d4c6114ee58df61cda611cbed0692308a76bc6d50fde1eea335c6410cd529d692887110142118453a4e7f84e60854a414d9f8452367a15ec3bf05791a3e3478e7e9da31d943cc42bd8eca0af22a1c41520410af615e854318a91a762f1873a8a871a746278543110a3f2a760c76924b516263b485889d5f11f423d941d00553a9677b8de70a8e3be2751c6791fc539fe2118bce9ceb1bec156944a9c4b389473a4de99d9637a418a8e7e9d3f031c9c94e5b8d6e1aec39844bb8976448a712ce251d820f8c74f4e139cb6142a306c60d1c253a5670d80c31acd3a461a9834915f13a1687285b49cd72aec1df8ab89ccb083c0e84e5ba81e452a72cc07b00e6144a64bcc971b630e5c1d08ad28ab352d42ac467b9cb219ec6d84e598cf6395234ac6950d2601fa72bc45507ed394622a94749c9f02140458d189c8b3e64990408f811e07940154e438daa1f0271dc459206138de1638fa695e72bcca338e3d07c63a926e0c5c71b8138961f083df1d293886074872d074d386635c86bd0e6936c672b86131c9d0f567758ea107aa3a9a6bdc9e3231a473269ccd7b23ee34e26d7cdb10a6e14e46d74dc38a7a370a6efc13f0266377a709ceb50c363892708ce191c89383637082c49bbb3abc6ee8e209c0311c423b850a9bef484c2854ded8e0e50326eec6191c4537560f5833a9b97372c30c861b1c75358e6b180d1018a35c26b1ce23018e358a6e9d0751679373e37d8b969b973c0c30e8e3c9b3f079c1474d2f8ef2471c3cd4b5796220e545674b3787822c2a2ffc11321ad0a6695885ff21f60a622d6c76b11b50a6669785ad0bfe0a645ab8b55160e2d4456287f58d8e1bac87842998fea0a6459b8ef70e5602cc8a3819310e2379c2a385491df23bc425f86069a5f17fc87d85ad0fea34bc6d585ad0bfe171c3fa89070c0e1ebc7718dc0992f2c3c1c98ae48b5b17fc87d85ac99171bbc60ec6cf21e12ca61148cda8b5b325c5838c1d0b5a325c2ff8ac516ae2d5436783c121e21bcc5948ba302b22e6a60ecc97160e173c2d68c9716aa2b145ab8b370782409c4a287419eb220143a045ad983a325c2ff85ad22a6088c6528d9f160e2d5c1e08c8b1dd1367e11183cf0df60ab46cf90388b5b307464b85ff0b9e181c5aa8dcb220616b26e5c6d908ee1be47aa815911222d5a6cfd1f128b9307660e8daa992f17fc87d8dca8f9f325c3e74d019b3e34026e5c7f3183a36ac6974c1d8bfe1ebc60e86fb055a088481c93bf244232948f89241051d30762ff87af1839371e111802a983b30743034a8ba48a395430c8e4e8f9f1f3c5458e509b8317145904ca58f5e40aa483cdc1120d325e30686110c1e392a3e7c61b0c3a3ca22ffc5ff24b91efe23488dd0f9d17fe2e385ff0f7e1fd430189068bff1fcc3df8ca5120e17fc53e8c66920f241c72b47bfa4fe1efc64b4d9f8c1a184471a4d019c6e186c77a47bf8ba21efa652cd011b3e) (ReplayFast.packedGroup 6 0x212c41b817b1b4a2454a6b854b27b23ab2040ce2702663acc31d88831096213441b908b105e020470380871aea4e84698817b02fe369475080ed1c8e4b7496f82db05ce0c3c74c8e5d02ae3d1a043c13311062144459884d11c6422c069860b19aa334c557827f23e234c42448d9d0666029442a84f10a82022404380b10dda1b2c1b188090c12251449a859f02da3f9c2e682b7162109fe55781331106214445980d30c16129c2f684cd09d612042448d3123c631449fd40819c4e04cc759863b0c1605646fd80811a62167c13f8bb91aea035c8f191f125fa3144806427f9c4e04cc759888310a222cc425882301a618ec305848104fe129c27591cd155e35d213fce270c162ee48f88d748103389c09980091d66220c42588430c16381c06993011bf634c431d89e301f635d48f885ed0bea0df45a440099c0e03cc71386211d72168c0048d311d16021481b40099c0e188475c85a31c4e002404092a3191a13cc5a380b1134502067138e070c423ae42d1800901c6116c099860b04fe13ec14480b5004602049a094151d590a263058e271c0e116c3108eb904fe13ec2d1800901c60a241588a011d5a462488e815129ad0ac67138cd7018a19246ba42898db213ec3108eb91c0e389c3058a1104ba47c47568d75018a280213fc5a32352129c13f8a011af63ab42618d7484ff03cc09980c51aea113c756854b282a002ca1b400981c6188475c81330c16335c2a08591238a093481d91f9176620fc41c88411aea02040048869108a226407d85e50bce129c1e08ea705060a141448e710686513495f827f05623a626dfce83010a355e2448567a3e60292249c5411d6e14dc75484931bb6159c75c86390c6a15bc0ba93d91c0e34c450ec5a3010a3eba2b3c4931bb63adc2a085f10ad23acc31f84470ace05d47568e0701e621d441c883d2116445c6ba825523e202046988e8326a9124e66b80f5028a3ef43ba849322e20b1c9d944939f7a1dcc3ba814501ea012c66b86390c6a05d48a78181030611547d982c71d42495c8c390e11b56124c50e41cd839a43da2b3c5391b4a159c483c5371d51159e22686291d66111c2b38ddb026e010c027854102ea381c0798875106e0604a558d3103de366a2b4c5f10bd615043148e27120e34c42b48d278a723692483c6291c4e050430580cb120e066c703884d27c6422c6ba939f22224fea2b4c60b19ae05ec8f88e071aea03148e285691bb5322622a8d271a6212540bd84bf1d5a152458a85cb0b7e0fdca3a85b522223222693c61b0282241c70393e31a4d241e0a0861b0196066c29b8ea9109620dc29c8da5120e376c07991c52612150475684bf897e44722b4d17101ea051443885630ad2355a483d17110e21e542b189069aaf461c0894d27a43e35d25d9c0d3018a3acc0088d74955f111c21d84411d6e3ab475484cf0aae4472483ccd722e224168c38fbc8ea3335c0a0813f026604e475b8e991bb636948b880f510e20cbc19287510aaa1d8247ec0c5051235d2348c49508aa51d466b80e3092a4efc36986908c9334b49df91e2874f085c7c543838c22307a083c215042e06541c18ea9091634c408394d68707120447e8215042e3a6466b82111cba01e403a806700fa217442f88310c92191c34a83a7120a369417293051c8e381c6ed947526be1024852931f07064c3411584bc920b085466b821700f201f40ca94b126da50041fb80270a82182c0898d5d030e05f417b8d311c0e1d849fa85611bb50e9e10a82171d3204fc1088e5d0066082c738804503de01d40ca8eb722f20e9c759844701a6203247ec215042e3a641088e5d041639c40d281ef00f201d40ca81bb037a08cc16d82e523c6369469888fd046e38ec22c80a100921e84a1782351c4e39c474c817d027e381c7de81131bb6009c0758315081239242408817131523f670b88fd1cba24146b48049285e0f8c72f490591fa397426884891cce0f8c72f8c41141123f610a8c4117a9127e5578d56844b1814483419d833a08941d681c511f906760ce82d702ca44020cec3ad1a4e405437287b1033a09bc482419d81660eb40ce8d27202a1b943d8816900564484771826f080a43cc24f87551bed06761d68d271fa6089447e9015041a02cc3e6819d2192063c20290d68f7b2ecc3de4dbd871e05e49324d4d92d216fc4bc4d219b7a34846df89031a9937ee24492ca80b301640cd45458a9615146fd51fb8e0e1c041864a8d88be01fc10b8a8ca3df070c59751c983862d6a8e3cd6d062a3562621c703188616ac62e4f359e6a20628c9d06d0bea46360588638976b2ed41ab83e6881b103433e8912a2771de48af913b1871462e22d92baa2f318fc31c845d098e143a5f6cbed2039426e025909a9e5f3cbc95145ad872e16b25c2c87311fe2e128b3c68b21524aa49d4514b818a034c2595149853e2af289ec10b1231440ea318aff2976440a356c3b70d59440e56a910321562c52881c3c10786440c57f51378cee19e47fa5103a0ae2baa096c7650ef232b207fc12d01fe440a388c6eb053e1b2c1e0821b0f9247bc48694a70c3a1c42415c82b262144c636787b4976f1e0c85e85df0a422eda6e3c3531bc52e167a181b51709089e1138dc6a2330c34279935ea22f032425589e6a22b34747b3872aa22739ec1474dc5a16a3712886c8710311)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35ec4f184a7109221149a0884d1d5a066c20785c71322003a1bec15905f63adc3a8800900924fc48f884a706fa120423690c1070634742d984c71d665274557885487073f94370925d0aea34a42dc8093168d0df68f18ba90e550bf606980c51d660bf46ba436382a221c48b880f51f7a3ecc2aa91868687272475442fd85f63adc0ac800919ae116c69681011d7216cc67f42fb85f6002430d8b5285f7002465a4059908220dc46c884b00b24eb217ac4db04990ac618a813323a509862a3861311a504ae0429414824f011c01a843927090456004935d25861be434841078282112c30a93848203131c04c40878102376c07980ed022a381a040c009257a35d40a38009034248ac06080df1d6634c40419227274100260048ddb0102040475b813d1b4a03d40a18e990282389c043812f022634ac0c081830ee60bd413093b11d420e246d54101810200246ed8cd70202389c09f81391d32369407a810701020404713813f1d3200246ed81391b4a03d46138fbd05fa0f52080c0871c0e189475c85a30c5e3acc040805d025e00246ed860b0202150493d855f1d5a12a42f28b2711ce2a0c451939b26c252c47544101810e381c75c85a3010204bc0048ddb024e04ac07581010b620d0a043c2b1010e389a158c7510101041e2b080d78aaa0c02043c0810012376c0ba888f02ee36946ba8d31027a3adc98f862f1d7246ac75940818012376c1588eb7010e381c98f8eb90102389c305863b011235d460f884b10ee208c4578851018a03f40a59199094a150475684af13ce4d1c20b85e5087e34c4754859f1d7605fc24a900d0c8e1f02044c0fd01ba34b404b90a5262a4bec801817309e6415c806408785623adc0048ddb0296021c30580811c4e188475c82fb1a2e35d400881ef01ba168c0ac8cd701ae1f7c27984c312e625dc58b8ead020e3aec21f93852856022217dc2b11d6e021c3108eb90b4605640408e270012376c3058cd7094e035c6ba808b183e12bc4258ead10861294075815e81af052c06e91f1017e007ca3588191f66062c2aa8904810f020471382b11d6e00246ed860b1d6618ec6fd855b1a62021c253814b024e47c401393412171021e0408e271d66220c42588230c1637ec69880d30c7605641588eb70012376c66b91cd1aea035c97e8aaf27724fc442a818d0902093c8f1408185623adc3178eb30c4a3ae40048ddb05f6157c75684a90876011c2c7804b0c1602042d18e0702ea0df46d293c1006235d4282808709d651cc45f81ef21164dc49d08d3081030ac475b80091bb60bec2af854101020d8c703437d911e13521b1c62f1d66189475c8ead095210ec0048ddb0296182c2f288e711d2228c88b939b26c235d475480d9214a4c3ca58408185623adc3178eb30c4a3ae40048ddb05f6157c75684a90876163c2a0814b02b249ec9cb8b2711ce2a0c451939b01010bee1588eb70c4a3ae431780091bb6052c02594071c0e168c17d8da501de4a64095802522a60d0e0048ddb02023acc66b8dbf1a620614750834315b61dd49078f8086870e7c1d08ac317522d2a17dc00910e2376a158c5391b4a15e424980091bb614e44388da48513117481840878912021a040d3610101022606580c51a62478c6ba408188123aa2004c00901020a246d280891d060ac2044c60b010202241a18eb70512369429b8ea91d66111c0a68e0705f63ab41b181811a6200bc0428903014a35d440d88210092036446a93ed118a16340f784f10d062f5475d436389120ac217dc08101120d0c75b86350512369429b8ea91d6611341f98eb7088e381c305849326be4be421684811aea129c17d42839d66381c2a085491d5a06046988e83010a1224052881710460a0c4834343851236940448e0701e6020475986251d72168c6df82b1830234c2144c0891c0e020475985391d6e189475c82891d5a12a42a5939723822452144c0891c0e03cc0408eb30a723adc3128eb90b4636fc69881550212535c305935f090235fc2a089151072238c2e69453030a3a82141d2f1223a35d42829390822b05d46d2408981123aa404081751b4a14e475b862508ae04540bb93c10e0e4ebc13fc46d278904560ba8da50a723adc3128eb901023acc6ba8505288a3ab40448ea902ea369429c8eb708ae189404083f3022a15047d29340822b05d46d28d7501023acc48a883921164e840434089880205d4a6b40818c5e3adc0408906810f05dc69840818c5e3adc693808107e618bc04384932715021e3148eb90c5e3adc2a381371aea05d470385a3063902063178eb70a7236940ba86291d7218bc75b81150ade151c70385a31ca216cc59a40099c4e00240408621010e3adc75485691912349a040c0810c7d021e00486210a6e3ada004ce270266010c3058eb90c7218ec00480871aea03740448ea9006a14f46d2815102f605f40088d3103de032c745848b270a2134222843921163aec756918323aa08d2044c0871aea0a0c305808904fe193c6d242838a82152c75683f3271509fe72880970266335c0cd8e8b1a6205fc9d383d5050623f49fe4089810e35d4099815102f6004469881ef005e032c745885101123ab42a58d230666041c75d4089a2321a345bf4087826603141c1884b109a208c84580871a62020c9cf9347265612042578ea926be3ab2043c1330706) (ReplayFast.packedGroup 6 0x2b607a812927ca035a055c0ab1afa04546bc80ad16e6353a056c04b1ab204546bc806500ce02b418790b505b60da2056c1151af201940338366815704ac1cb812b024e02ac6b380ad02ee0694a1480b30b96284a0d2c12b0746049c0558d67015a05dc8be89a6825702ac6b380ad024e1dcc0bb812b22fa28aa095c3950156359c05681811a9e012c6ac81270ee601346b688b91386073c6b441278156359c05681770302353c1c881151af201346b6804b1ab2019400d8067024e22e46b481d1175204ac0d28933145506968d9910106463d1a095c0ab1ace02b40c08d4f009a35b40258d59024e22e46b48067003607445d480b3074227a42e589ce824f02ac6b380ad0302353c1c881151af20194031801b00ce01a41198e651a6a35a47f282e7074627a2056c0ad188234640558d67015a049c6c0848b02ea356c72781151af201346b682db05fe267c6b441278156359c05681751ab6393c68c81151af201346b6801d00d2049c16d82ff1ad2102411d8481103d049e62080ad9a320e4408a8d79009e360c0268d6d009635640328d4f015a35a409581270c9a3dfc6c8865d1e8e532c4ee83a11545049e6a7804b1ab20b6c7238831118601346b680ad1ad204546bc82f3026202ac6b38391009e360c03383fb22fe19346c881f70cba10fc929868500121c2462640ad847622e2055c391032a02ac0568c41032502b605580ad1ad2019c00d81d104a60f8400440ad8156012c6ac8133009e360c0268d6d00ca019c01981f1024e36040d28c411a9e22e40568233106250c46f88d88834b01346b680ab0096356468c823b11720a0a093c53d1a9e3104055c04d1ada012c6ac806500ce02ac6a781271c3603446eb800904b635a445c82330349096e032806704a60696a18812a824f0b6c0258d590156353c7238831006204cc0278d83009a35b46e48d91024e35a4326812b8a7a3602093c2db009635640558d4f1c8e20c442e804d25ee35b2055c2db0096356409981151af2013c6c1804d1ada007403482ff1ad204ac0938d19047646ec5eb885b0872206c6c0937d0155049e095804d1ada04546bc82ff1ad207c401982db00963564099804f1b0600741fd817b1ab6061c6c493871b0210e40938bd7101e16e41ca884701f5061e21d94e282571dd400b801d1982386c0688dd700124e1c3b98e6f00c6019c059848f056a423c6d54115809a012c6ac91c7050a096c08a82611a9d04560c38d19005e0a140278d830256359c5c78115087e10e46c88d810c9a06946b44115850a01340258d6d1ab204d408a80f307be356c0be8d7c82573464142804d0096471c6b681f51ab204d40278d8300ca0fec0c181751afa356c09580f31b1e046c41b83dd0012416c31486251b1236342238d9a830f06040c382e11acd096e00d806705b60a8c6b481d105c6096c1298d7d07ba0022171c06705b6006c1518d6903a20a14026804b238e35b40fa8d59026a013c6c183fb1a3200bc17d8d4f1aa60b8c41e8d7d04a2002406692531a4610e46c8864d1b010bee16d8c4085c30f7c6be42a3850a012c6ac813505ca0b846a78d7d0306061c0be8d671a32386c6ad8e4f238a09348fc88390b760a8a142c04b1ab2013c6c185491b1a15047a842839882353a0d2c04d1ada06940258d59238e0a0c6a78c4105b64bdc42b8861257d0a0e17282619a0e354a08ac1f5062a264a056c2e71c8d021e17f92a881030e7c1d08acc801300246d280870a723ada004c009015a389c0a682fd015a389c0ba8e07010e3adc0408ddb0012137c30c826111a60a0c75c4087815a389c0aa80092456021c0568e270012045417d8eb30c1e3ae424482850aae0c746ba90b923ed0c760568e2700124d22142c0ad1c4e021c0048f8300123dd2043ce9906863a840568e2702aa02046ed8009010e36941719267216a41e44188c2f1ce2207418e8eb3050a34c41bec0df20150a169d082851ae90c760568e27001248aa043c0ad1c4e021c74c831d0102376c09a82fb02aa002466b818102ea34c4703808506fa168c2dd8eb90b2a150408c883921164fa40528d7502023a0a1bec009015a389c0c08d3102ea381c04280870102376c09a815523f2057c2a0884924522074754935905f90c760568e2705f6116c22b80871d663aa429e8da5030205d418e8d3086870bec0568e2702aa00240c2922b1a62021c0bc8eb3063b381c2dc8dbe86074b644b042fb815a389c0aa800905f60bf69158eb285f700244be80ad1c4e05540408ddb05f63a6417e8ea1063a037c0c08da505c642d483c8add061e39c41818a8d1f4e00141028fbb0eb24624336431d9d42137c0568e27001234c42448b191a8a3f94a778b55158a0e941ce8add160e3ee40ba8a7a85fb137c0568e270012021c0bc81851c0e34c46df859f2222347217dc0ad1c4e055400493271f05045669880df1f0502b6056949d022902b617d8eb708b604543088eb919ae00240808d75015a34c4268800909024444395411580124972056c0ad1c0e05ec0048114815b0bf40ac82fb1d6e1d440ca800919ae02b4698818b06c6376c0798343010a4cac24588172596210c9d240ada22202b208ad25d29ae0454a4e40ad86fa35d404583fb05fa056417d8eb70ea2002468e872b222a167c88f80ad0a5614a4a3591e90056376c0d180f3063a)) (q (ReplayFast.packedGroup 6 0x13c0258c3913a600b45f191411341127e33c904d128e23b44a488f5009a012c52b89e91a8e1da46328a6b1926282c1a38f030f2a1d7c9ef4493932e1c24031804d0092019c1da921d056a317a23ccaad29761c2432d801b00ce098e36d8262878b0f144c7444fa43a006c03382638ee2098a1e2c1850be200e407883df0b9e41344a388ed129223fc33c83c516f61b2c7d48a6b280a26ba1efc0f10f661f14642818507be113c2348a470bd60f52234c5ed0be2298c52d903f0b8628ca227c5cb07be061401c80f10b9e41344a28805089e17b45298a31228e40744d6444f8a82061407887c50c12261c81f896887bf03c40c280390b82173c8268945100a0f7c22789790bd640744d791470b9628ca227ca810bd6299a1efc98f082a173c8268947119e40821e2c297009e013402482ee807306141e2803901e21fbc2e7804f009a0f7c1ce8c8f0cee113c5298a5713ee1d946d391bd2815113e2f6903f1a990f7e5268aa30bda40fc53b85c3147100e61e28185009e0134024844f23ba00e452c8ab10bda4bac37f8a89148a500c2e18a0f156a518c0e18a2e80730614027804d08d200e45298aad16c21bfc37583df0ce100e64c387790b9e013c026804917e6251c476803925d6295c37094b913a230e433b94cb0ce627dc3a792b107222eaa01cc5cf17e6252447f801b00ce11e452b8a310d9200e433b94bb182d00e60268049007200b414b8f8d135911e62e78bf3129223fc027804d009217c437f867109ae19dc23c9103148111e63648653007111a68ee9018889f29342fa847920322a8a1e2c185089e320c54f8aa50b9e30044a2880508d211e45518765225626dc1e290ff13b90f162e78c01128e23b43bc83c51e9911e600d80670fde1b6c3b894bb04c7501413144698b9e30044a388ed0ef2019c03486770d2e1fbc55183c51da1113e227868b030a173c4c7844f0cee4774031804f009a012403387f129764ac4a02946307220ad438094030cea1ddc1459097077a086423489ed13960fd4379834f007511a661c8927124a3d647a4923d180228ba227c04f009a4ffa1efcb610cee5014a3189bd144e1f24486802c87bb265c1eac5c112f10f162be85c114c217ac53b4323809e01240258df51aaa12ac6f74185830a320c024804f09aa25b40c2832324ba013c02489791eca25c42eb92e11452362a191c3230ba64972191c04f00920c8c9708d8a86474974027804b0af215bc1914185830a0f542e083df156a178428d83dd078a182c024804f0096178424f84690a82426c3188aad1536300423c91c511b90f7655a83dd15210f560c283d5132d0f165358065009e01240348aad0b320f121eac3df089e182c032806907aa124c2ed85d714d9124e03480650c16165402780491b1615ec4b8444fa4ba25e4078804f0092172c26a8493089d134e027804b29fe148c93589650aee28f4190879513e9124ea1f926b12d1113e2e5844f254625a2227c15902da10b6448896487bf012402784d512d90f562ce909a830b06141ef83d50fd2103a1eac049009e135403280630096019c03483d514b2292c52891dd291229345298679085a4b842b78a470b021514790442d8092013c26a8a5314a24774526867900ca018c03380692912013469991cb297227441b483531dc1103e032806300ce01a44cc43d58fee4974207806500d2013c024804b0b3a15bc1ea440f80ca018c03380692912175c2e9842d089e103c5338f651501113e5318f6514f1103e2728679081d10b68ee8a611eca29da207c04f00923c6c2578d8687bf06141ef43f593420a7c4f043df8f8a012402784d507be1fdc5258065009e013402580690b3a294c2b787790b0a1d9c52385d91d123c7c8b589f7073a2934826865d25010f7e92e83dd809e012c03280690b3a15bc02485db07ab362c191ccb50af6299a0c2c049009e1354032806300ce01a43f787eb030a15e4318859923c2450415a80f112da1bcc1ea8a9b06460f6c1f183df053e0f744de43df96c20f763b38de28647013c02483231d550f563f791e12282012402784d5254e53fc9358951130e25942418968830b182c024804f09aa0194031804b00ce01a431b856f030a50fc4cc4185809e012c2b78971030a012402784d50032005c00d801d149e2d841e2c57d1b150616024804f09aa25b402780490096362c24f85491e32138c958804f009206140c185391a410e76027804d0dea500a1c4c6f318390e0e37690fc85031de494092ac83cf0e0c1e291912802149c7ff87910dfe2ddc14084d303ce401a140c5270eb646447ff87910dfe2ddc1c487210e5a0a044b58d9f200d0a0614084bc87131d6c7ff86ff22aa11b436e84dd05021b0a1c1d19108be3ffc10587910dfe2ddc2c884f71cd201fa1a1d1911ffe082c84d812109ee431a191cd7309563ac218ec0e301690bf63068eb50c22388a17dc3530eca1df41cb8d5f113a249c5da83e507ce3d3c61c8f4d01a2112c5fe42f38eea441c3b042e78092013c35a92111ea90b8e925934285c31dbc5d742a38bde16cc2d886bb0eae4952142c6c9187249a4a3c42838dee2fea130c7af08e21b94137901284b711dc5f7827d217d08ee2368c7a834b1bac365829f04361f241ca83f5121a29d2095c18d0322037c0d04127877e2c2a08acf350ac2458a06bc0fd229d) (q (ReplayFast.packedGroup 6 0x462a01fc03f081e06143868997016a261c38680b5052a0bbc1dd803909be0944026804918c109461c891dd052e095c128898123ba019c3748d150ec63d4a177c3b31232018c03382b505de2aa424989c285df018c03382b5078a280c51289bb216e225c49f901d16c10a5614a870d1232282c51581c315590a5605a943d130e02c414a839712c90a56027804b1de2379c77b854912e1099673e83151d8505ce026804900ce0a2c14a822128c902d618d870d016a05cc655816d04c905ce05a80390a0613ec3d68019002e007423f8173211e013402483cb051502d68d2831b0e1a02d481682658f1e06664cb898f05de258205ac31b0dee00e4281870d0f5a018c00b801d00d218a42f790dd04ca06643d680630032005c00e80670eea0ecc05a818b239e0bdc29687610fb60c0c4cb898f05df25c415e896484cb00e42818017003a063c18e8259293e019403383691ab906669df83ba823701940348621096902ae5a1850e807f2acc23440398236099401c803f02360f5422783df130e0124055804f009a13545d48a410d92066414b8f8d05de0a2c5518a57077a400427189491e3a23fc24f947883331bac02780490332295c5d08a550b9e24347a48be9209a282c7a08aa28333066423c43df930e018c03384d087ab00e401f898700c6019c1ea83df09a30ad4004829f2222270a1efc03907aa120402480ab175249d40598a5709a20f7a26ac4d517522ad226ac06300ce0ad44e38493853e00221efc04f009235046a143d5807200fc4c383d500c6019c8a382b5078b002414f8950833317b435a411b807e00e4249811b130e49740cc83df15560f121efc5fd12d90f160588a8b24b9046e8ee806700d21a5c08d84d5130e0f142f9898f12e2260433c83de89ab046c4c3804f009202c42f98ba087bf013c026804b1e4e49342a48a8e878b013c0248ba08237046c4b641858796507483d94b2823717d435a403f8072013c024811b07be135401f83c5215a4f443c78185283a448c5238a5313ee0af450a43c5809e01241e28a59283a41ec61d83c1142900fe1ef811b0e1200e4027801d009201a40558f071e0210ec01f8db909ae120424284091df900fe01f82db023600e4783804f1e0210ec02480ab0192012c6f584d507be1c247238831116613bc2e484ec807f046c01c8f07009e3c0421d8049015603240268e81009637ac26a83df0e1200fc00d8067188236e401881310b9613b438b88bf03e607c484580091cc64e7c0e882531a79135e06484ed117a22fc411908b239a4e7c705817b1a7913561ef811b00724444024804f078a295a25dcee9140d0f7e08d8039009202ac02784bb09aa1c1473a941d20f62464a5983df12a225844b29249131d1356032806300ce01a44cc941d20f630ec1e0896489773c1c2558f00823700e408d8049009e173c26a8ba112d912d68f0859887bf013402482972225046e08d840f07be25b4249c039131e124c48c8960892701240558065009e019c1878367069e124a1efc039009e012481f912308ee0f7c234d111132d046e01c811b0e120ef435a903f0092013c25d8677224611dc8888469150216fc51e4469a33a1de43b3894711da1e6425a894711da32d47d48468896b290423cc5bf1509046e08d80392221046e01c811b08f1127e255865d1d0d046e1de900f129223d401c811b155a127c3b384b4893f00e49318aa30da601340258347069e0d4c50589e9058e3c0c24f912914d5046e01c9263077a403c4a2880502362a7c3b284b5068e0d3c80e835313fe26dc5cf89dc896b1b4c3798d2f0cee3c2a08dc11b077a403c4a28805007239d44de83a32385046e36983bd201e251c476894911ea00e43b2811b0de634bc33b849e823700e487683bd081a1e0436980490156012c24f86770d32244c768891f095610440a18df918720c5425a8e670c9a3c4408d88a50b96100a08dc83710c2490c08d44b5a5ee480c7e2449f809e013439c8ccf1cb609ba249ced909563b4a23cc3bd14a6295c8ce8945100a407473a89ac889f172c4b443238b8e172c51b418584560c8a01cc18500722aca1efc9690b8625e20c2c185132d0f16a0e91228647013402486fb0529098e027804b0eb215ca0c2c1850fd200e4132418580720194031806700d21fdc8ee9489030a1b842274185803a01a420490d480730f7c1e2803916c21fbc556403987be00e40278049030a26744cb921d04c506161ef83c5092611e401c81850b9e03c48268947119e0c8c1a3834f297601340258a0b058e3c0c2a18a6a8927295c3f78a50864700e40c285cf01e241344a388ed0f020c8c3b3879a864700e40c285cf01e2413416d83df078a124c4a488f50c56188c3058065009e013401f804900ce19dc33f867d093e0d9c18784b50646384426b8137216a20344088d4b10be20f417f811d082a3f3497b8e14864700fc9c2813302820c8a25ac677007206142e780f1209a252445d86ef0c56013402484db01a6031425a865d1ad5136e024830f0eea0b6c027801d00d2135c85a8d4b05fe4e7432b44d7809630846e6449f809e00fc024804b0e1e377c6bb93848927253c3f7894c88f30f7c01c899704c7196c00d80670fde098a1e2c3df030a00e407885cf209a251c476894911fe1e0431183c508f219e4249849f09ae1a6461c89d089af) (ReplayFast.packedGroup 6 0xc0e00b8c0285ef005c69442ef802e231a173c0170a0102be00b80ae84d7005c3934261802e454a12bc01721f5094600b90988363005c8a24199802e441a0b9c01720ed04ae00b84c88237005c13540b5802e439a055c0171ef901fe00b90e480d3005c7f84067802e2f52032c01721b5018e00b83fc809f005c688404d802e242a025c0171e89012600b9006807f005c7f6403b802e3cea01cc0171f5900ae00b802a803b005c03f401b80363c2430f8f0480371854849401395f2007457d803901622bbc2be80130fd617d477691931e662bd48d786791bfa3ea42a5801b1259004e92e80130b8a2baa009d25d00261e2c57c803915de007457d870308da00ec55c803f0cee52e462b403f8dc214643be8fa9125a23fc7f586a10d4652cc5748ec129722b4201dc7ad1dc5004e57c803915de15f43b387ad15ea19e40098c45125a2ae447f831f1dc62baa01ccaf90ece007457d87030f5a1c242fe93331b0a497465a803915ea19e43bd8013188a24b455c88f511fe1b8c5fb831f08162bac0d892af242100e68368bf9021500763e287090f6600745778cdd20d900763d987c50e1233742e3925d0bea15040588c430c6a2bc427985c315d5006e47a903880331bdc3614017803225c400b803b003649ec1ee4017807600e400e80170c5a189c84d401d803225c200bc03b0072007437086d5002e18a4173401d807600e4027804b0f76046c5f14019803a00647f38945100a00e401d803f0c4e18a4253854100361f143048049132e281400b40498076006c01c876b2256113c4a885031b32485c4c3403f803a00642f1803b003600e40268049007e265c1ee92a3089d013600e80190076006c7f3894911fe1bcc253803909be018c034804d0a1e261c9518fdb07ba50144a8404d8fde140c1284049809e012c79991ad1e4900664b6803b007213cc27d812b0036019400c80b50156044c0248d510319012601d803909f602ac5a1801d0f8a0194031804d0092012c0338633259a2ea492c874f0eaa0da415a84e6816b02d41ee412b816a00ec01c86270c5204ac279900d002f006c01c80650032005c3b98ba902260c740c5412b807600e43148627016a007452485c114ae1dcc0b98198816b00ec00d94db12d900ee05a9463025600ec00e87c5079d04ae00d80b51eda259417780b50036019413080190226095c1dc812a84af007419089bd003a1f1401c90b7072a30d444b86e70dde252c82e85cf04ae226c670898085df02d400d8f6d04c200ec00e89cb13e253ec25d42958dc2069212bc06300d24a8c5d1850c8077497400d80b500ca00e491582571542007437787ab0f8a00e40328063009a006400b804b04c2044c0c6818b07220ee46238497091e4a8c7978f670b9e131481f875f0eae510c826944d06820ef44a28219068e3d6401d83f5247a0a5212bc0391302018c027804d00d2500c1ce86ff0a2506163bc8c52816b26c44cb401b816a006c12b826103090a5663d8a25053e269a130c2610071095e00d80b504ae27644e6816d0b72275a12bc01b016a095c14a82ef14420bdc2e28a1285ef02d400e87c5207e098a177d46304ad0a5612b801b016a00743e2803900ca018c03380690a2614341b4829502da0ec4964922b0c0a13f43978e24852b007450a8a21144e1de44ae83530517251c47691ec830b0a2c0c24257816a095c145c16d154d095e00d80b5030b47ac515401b816a056400e803900c6013c026804900d20f040c2801b12b2468c44b894b2002260412b85150a2611b437f867509ba1ddc5e8425784420ab437d90968037007405a87c504ae006c131c7f72221006e12b81852222006c03381d100721ca47eb4185816a00e40c2825704c31dcca5c921d0e4a3d5212bc01d078202d40ac825704c22e6c4d94261803a056405a85c704af0f0454889c3072a44fc38888971552252c8008aa3073a2ab41908a0a830b06141d983b5003a0f0405a8159009222441cb85cf154e0c8c2408c6301660984a1f84a71a7106161da8996816b007401c804f009602d40c282570ade098c3bc878314cd098e05a818504c61fbc055828b05290b9e031806916861b8428740ab8072018c03494b90156487214ac159003a25e44c3895902da1bac7ad89648517167c0c2806500c6019c03492b1076239ca131c03904ae018c034863902f21f047218fe50155095e316803e830b02d412b89970b82007413181850b96134c4bc418582b2007452d816d287e0612131c03909e6098c2e085cb003a28d42698b1484c729ac5208f6308f1095e12b816d07b9095e12b89970a820074a1f81590859095e01c84f304a3113c4cb4199942a2744a7d8a52830b28644488a6a816b00e4314862700ca018c0338069016a39cc4bc81730b82265a0b9c06500c600641d8877317524b242ff40b58b9e056400e816d12ca0f044488997016a225c4a5919d131d02d68d1913f12b20ed44a8403f80c6046c3dd8b4317fd007601f80f1016a00fc01c804d00921fcc3fb872f0e321ca4654801b003a019c0348fd721aa0744a5c8408816b061401f8039009e012c05a87eb0c4e18b42b794a1033102d605a803900c601a428982e70e061f640b940b58fd200e438c872f009a012405a825105160f340cc4251a3ba0134024804b00ce1e3484d82630fb20d1487a40b580ca)))) (q (q (ReplayFast.packedGroup 6 0x21646658d49040e0c940f8830b10d623ac4348cc300620aac6758149008a003c40680c1081e33d434282a1180a33420f8c207011e333418786450c8203d47de8d2b05b6332c0f89206840f014c678820719860cdc29d8cea866f33640478ccd03ea0c3c322864103b6218c42c82071986094c665805319e221ac4758135066b193467a42538c8a0b940de420780a633c466c830f0c8a19040478ccd03ea076c43588eb026a33d41558ceb1f7a193487b41358c821e5c101844b0d0d023e19b8ce9065a336419a805319e20c3c0078641011e33d43cb820308961a1c47588e5111a0d641ec83d705b633246688fbd028e03941038cc3003a0b946658d0504a632ec29d8ceb089a11546768cef008e276a047c33719d20cb466c813508ba048c09080ab19de0ce42b2852519da177406480cf197e023c65d433980a633c422e8121015633bc2238541074e082c19b8ce9065a336419c833519721914321864116fa1d847de864b1986332c17281bd10ae22bc20d8ced07b23e2c0728cc888bb0ce40298cf1197211748c38fbd0ce714e4661445d86720cd465c875308ba177467684531c81117619c8cb908ba33bc069936319911176105845d210e33240628275197d17760298cf1087a011c1d3832d19b2003c32285dd19d6193487b8ccb1f7a00cc661880b05ca4c6a2eec05319e210f4023830f001e190c320803525de018444588b7083615f429d8359284a330a1d3c32d19b207ec665864d19d60aae02981158a6e33c2029c14b00a604541d38ccd065a336471b820303f607fc67a8ccb19a2117c81882ab25510e9e08a8cb903ea07c40fb83a719b2332c67a87950aaa0c944ef43a783ea07dc0a1ccd926d633d208ac1150286014c0c4d315031904560a1830f0c8a190408a8ccd03b621ac45b80530c8615042ad855f19e633b49cc841f19de129c2578cbf23e2420c0c44143861e19143208115199a076c43588b71972190c0a185410ab6157c02e8cf319da33d49cc841f08be33bc25384af0c5e026465f414380a6330c0a5853d26da33aa08ac11519920cdc674832d19b2014c6618143065f14f4675414388ae04bc09ac3d719a104be103804e823f157c6768047001e017421f9388822b0cdc674832d07b23362052c0d301a233bc668820707bd017632186410a82157c676843f0835016e0f981f719a20f5467a405399720d8a028c0d30bb9003e322864100b6003c6648139027e04cc6618cd9198a0144187832d1f7a3334902805c80a3003c6648133198a04e4661813f19b20504678812f197202b2007c00f00a2035c662813102ea330a028c00f00a2336409d8135198645c46624051998e01446618131198a04f4678800f1972014c3ba811480a7003c1b04051801e015402980510c8a190c0c08cbb010a45c4662813701e633c43fd8817265602946758489139218bc677405d8c8a047a007c05500b61914320830f001e33c409e81370286330c6628cd902ea03d4196832f198e33340ed88632116017208fc2db05fe0e9a02eccb9030232ec04280a5265612042448ceb19de395c180400f80ba33140988cc3061e015402980510c8a190c0ba8181198e32ec07980850ff6003c40b883d2656047c675854113a919c6042866d830232ea32bc08b094b05d466343a7837a332a02ec30f00a6014402d86450c8619041d38cbf00ba03ac07e80f5198e330c045813b0ffe3364431832d03b6333202ec30f00ba016c0978cb90c8a190c3209299094a3ecc2a0855519da461c20d88b510d2076c32b43a780ba016c0978cb90c86190406c83a7253212947d985410aaa33b48c3841b116a21a43298657999a0cb466c8fbd0276330a1d3c05d00b604bc32286430c82009c00f812301ea02fc66184a702763364196832f199a076443588b7083233b422883a71c89194e322864103b10d461a8819707cd058e0b188828c9f1ba491f464981a629fa077c5a301de18ae04280cf1aad1836295802a87030f0410d8395070118162dc925c88e70efc1a48b8288df328c237822b23421bec1e3847302ca27f401544e78be2139c94145ff875a508a2f3d08915b517962ea925c8b9b1fa408545a78b8a169a2ddc5231436005a2d3d25d1906169a2d9c0e528ca18fa2d3c5cb22222c3a2cac765250e44aa2c6c3c116191616808889a8447088c6d04327864e43da2b9c5bf163d15a628d85a68aaf0b1c3ba8871268a0cbc7d341c986b6072487b45458ef20a2c8ce45178b7e2c72286d0451476388a282c1b52981140673d84c90e6513de37b8f9e89e30aec1e08393226a26fa1a1c42b0be2139c1a1856e89db22741f344e78be2079a26ec6e9072e3a8a26dc133214204720f3c42b03cd135e0a583de89ab00fc8fa42f38fd2246200bc01705e5067600b819c844f005c1134427802e109a269c0170e61134600b8f6a8993005ca0c44c5802e3bd225dc0170d2912d600b8936893f005c6e74493802e30f214cc017053111fe00b8516813b005c04e4479802e32ca234c0170fb9113e00b94aa885b005c9ca440f802e50ba1fec0170f990fd600b897a82e3005c0b843df802e3f221eec01726e10f5600b8e4c878b005c4d443b9802e28221dac01728410e7600b91de868f005c8ca4341802e29a2191c01718dd071e00b81c68643005c5b8431f802e297218ec017172d) (ReplayFast.packedGroup 6 0x47141998067198d016e32186410a92106a01ac0350229015e3ff8824808b33641298cca806b00d429e8cc2806b00d43218151008a33d4222840300c2015a022c15108be016c67780ab19a2011466c83e300ba3322022c05b19de190c01a8045080605441dc80e3091632ea030d18b19ed016e3218035008a12142014057890a33ba022c1510c8a017c220843919de33b40558cd100ae332402280e710c6475442c8ccb037608dc336405782a202ac6688057197e4f1c097405782a202ac668845f0022331402b83b52062336474f8ccc80af191432080e31976015c666882b03b1015e0718cbb00223314007866700ae13fc4da40578cce4dbc12e80290a824c9418789eb023900d645588a5115a21a44118835006a10dc02f8443088211146788cef19ea015c661805b01ba038c65f93111975015e41b805680b7004466286450c8205441da903119b2463c66640578022331496e8e47061e0b6c1a4835f19b100d602d8cc9114a20dc0088cc50a6e33c429e8cc302a200d406880d3014a021c6688cef199a331c26882b119b100d629e8cc3006a22b429b8cf100223314021800f00c207bc02b8cd103fe07e466c8ccb05fe3f0a02bc011198a010c00788ad006a01840f7853719e214f46618151114e0f7c6778057197e358422f8cf525ca029a02bc53719e214f466181511152206c45288af006a02b4676805701c2121c65d40ad8c8619042558418814f09d4666408f83fe08040a140878196019e0bd8cba80b7229401a805b19e214ec0208cc280b722ac43480451152206c45688a5006a00446628043001e19143218fd919de019c06080e501b2037c0308cd1197e32ec02d81ff03f2029c0418ccd19b2332c11987fb010e03b466140679fb233bc0aa88ab10d2011445288af006a0044662805719da4cfca0d8cf280af22b44558011198a010c007864108a246240f780610192035465f8cd10f424b5c0b9820d19ea333466c805719950176317859c808b0044662864108861104222843919e233bc67a8ced02aa039c14484c923aa333466c8d93199501060088cc500861914321818102ea32ec663808501e61fea008c04503b60cbc0229171002233bc0208cd10c82019c0a3914f00ba230c42e808f19ea0804224870b0d09023e66180ad19b207fc129864d199501760228067229e051c02e8cc722e2330c418808f19ea02b466c864d260a332a056c2d50c9a0b32047c04500ce46bc8b88cc300620104668801119de0354100811f00a5019e02e8cc7008a45c4661804119a23324033883125aa0f8c16d836119b1019e0088cef008a190c458808f22c628fc2a0855f19e64e64676405d808a45c466192fb00a714e46784011808a019c67880111992035c40c9171004e4e1c0c8401180ce33c422a80110c16515c0338cf10ab61844679401180823344068806719e2052c022800f197219140088cc301ea31c49f28555015a3ef466c82db05f207fc0cd8853199500461508ced008e010466880d100ce33c40a58045001e00c40cd884b115e218498e8cf3002204a468f8053004e331c9c38085197500460a586430c82150402e841b083e33d402f84af0ca632fc666820b00210a860338cf10296157c76742078c86190421e849c835f0fcc2608647264a199c0d790d10d8504be1f18cd880cf01148b88672808301140208455040e33640338cc9028e421c05581ef041a33d4665812f19e204d447d885904a6076e8b88cc2825f076c99a40678082081c66c804500ce31c466182a119e2135c6ca81ef041a331c0978cca854301140338c710ce5019e020820719b211540ed8cf10c36019a0edc0e90296135c05592d703de083467a8ccd03b6332a103c2130651019e2bc804108aa019c2a080e9001e051424980ab003a4b5c66c8cf503de08346668ccb03b633c40f8c79708963f1c09a40418082023e022917100cf19cc67840538c8a190c09480eb0ff653c2020c08f1992014c66c8cef0296115c0208cf5042a1e840338cbf01c232ec2cc86430a82156c2af8cf319da39b441693988083052c0698045001e19143218203089207c4665820d003a35840708cbf197601040178d9b0106047c3fd80eb025107c610180450066047c6ca8c71198e330c097c83304a5023e0298cd9008a19040478cf108ae0f54027812f19ea37441068ccd1996076c6388cc305ca30fa0edc0330c82017408f80571169023e072814700a6336467786450c82023c96b801d199a07bc10a8cf5026a486447c408f888e051c02286430c8211642268cf519da04d49b288f880a74cec022c00f00a633c40478ccd040e05241558ceb008a07bc0fb81f319ea334403380ab01ca036c0708cef199232fc65d861f243d01160f88cc300620aac67582070292023c666804500a633c4187800f0c8a190c32081db10d6218443488b70542083c1928cd1065233bc2238d9b101a32ec06080c9290e32fc9c68cec865311540748534864b081c150820f061e1914320808f199a076c43081f1198600c41558ceb065233a4022805319e2003c9fc8cef08aa421c1ed8cc885430c3c3228641011e33340ed886310b20aac67582070292014c6788ccb1a9208cc1508447089633bc67a80ab042e3344a1882371975091642c908b27b24d7c65d848104890a8618786450c82023c66681db10c6)) (q (ReplayFast.packedGroup 6 0x3982030c0611b6a156c041c5391ded019e06980cb018a3bcc69d92c51af901860a280f50ac633ec092805d96fa3ef201ac447006a482c779405ba3c61b7c8f1822119f64e0202bc48f092e09f2029cde71c723b0c09f8349022d011676182030c9a3bea020ccfb019e030c77981011af900e61e28e211dc64ada01ac43d08863bc41f98eee806710041ea94cf07aa3bdc072814d01ea03dc8ea80ab1bce38247788ef304ea152474b8d7c802316fc2e58ca0801f00e466180530072003c0208192801f003c0198cbf006a33ac0228455197218bc04c400f808a00cc65f800f19da004466280391986190c32084a7098e33cc2a5841f116e210448a40338c8619140088cc50072330c07680330086010465d808300ad003e0208cbb0022331401c8cc301da00cc01a8ceb0086191432183f300b64d042a0800f197e020c625400f80ba00d467583f3008232ec022932319e6016c9a0854123fa1204007405d808232ec022803519d6016c65c80cb019a030c8fe8cc919a232fc246824904e21c72007c03919860044662800f122a0ccc41c8e8b211633249a993c1198d016e0088cc50072330c0768033008a010c25384c3197e030c0418086808300e46618011198a010445b8841122a011401a8ceb27b233b40088cc50a82152c6898cf2808300d4675804527b233b49c38023008233d421f8011198a190c320841b0832152c2538cf30c424d72020c045006a33ac9d3823301c600e46618011198a1934665804110ba20c472382e519b2055c1dc40418072330c3228d49037233347ce8cd8807300e40a88061008900e66788039008232ea01cc039008a00d46758011198a4f640c0817b19da3324663843d05ea016a020c045006a33ac050805d19960104107806680830174665803519d6336419a80390066003c0f881350c3623e40208cc880cf053c69580f726ce063a02ec03519d6011422a805d03f207ec6688cd901d2124a02ec0670c3633240ba805d198d019e01c804500223314007806719ea112c0f88cd9014a214446b93ad19ee18cc3138cc91d1633ca052c033006a33ac022845500223314021800f1022494c060849319a1019e0198045006a33ac0088cc500861914321864100ce33640528cc901ce05340ba8e3b198e333407980851006364a052c0390066011401a8ceb00223314021800f1972032c10384db19da0c3c18a81af1999019e01c8033006a33ac022845500223314021800f029e13241da80ab199203046688207033633b4122884c80bb00e40198011198a010c322864301e6021460340398a82011401a8ceb002233142a3854919e612fc6764033806a33ac0228031198600cc665802f1976017467880e3092a19044bf8455002233149ec81cb1cae19346768039289233d42a48cd90f2e299202ec0e308aa05440e5801c808b00d46758011198a33bc02e8cf108ae019c66480d3008a00c40178cc3197605440bd8cc70c3a023e9bb91c480bf1e442cc4045808a32ec67780671992034c01a8ceb00ba33c422b8011198a003c24488830666064c2a081510b31011667780671992029401a8ceb014e187402e8cf102f6330c0088cc501da034c007888310962134428883710b222cc96392dd0a82023c676911d26be129c2408855102a017c67a864d26d60112053c0a5197e029c6618011198a03b40338cc9197e33bc01a8ceb00ba33c422b800f1106212c4578837258e15040568ced223a3e942ba862319ed02b621d80ac814f019c6648cef001e05ec65d8163274102966778011198a331c07980a5197e022c05340a580ce33240088cc5198e33bc069803519d6003c35086ab014a021465d80dd108a18748e28883260215044258877011e33b4978911d19e6129c2d185e9128203ea047ccef00ce332400780d3006a33ac02e8cf108ae00446628043030e07bc04791d119a2055c13c8275062103760338cc9002233140798cef01a60174678800f109a20e49638541246502960088cc501e6010c32286430ffe21340338cc919de003c4414067806a33ac02e8cf108ae33bc0088cc50086003c322864302aa029466380f300ce32ec01780cf010a1ffc3fd881701ba32fc06c801d03de202c21d93530cca33b206ec011198a03cc053406780ce06046614067806a33ac02e8cf108ae0f740528cc702aa03744dc803519d60174678845719de00446628cf3122a019c4208ced11320fcc9cb84a726820c342a9855d23f61a340f087f881bb055401a8ceb08ae4dda052c03519d60174678845700223314052854124621894679854b19da4d7c88e86dd02ee526a052c011198a00d46758175198603b40188cef00861914321891510721ffc0338ced26be1b740bb8cbb2936020c9e08cbe80cf190c320868080bb0174664853919860044662806701e61292033c05d199214e466180a5197e019c06e81750ce2331a033c011198a151c0338cf281bb004466280430c8a190c43a883901ba1ffa052ccef00ba332429c8cc3014a029c06ec02f0cd9029e064803519d600446628043001e191432187ff010e20e425384ab023233b42a0911c814b14e432b8cc2810f191432190d880bb01743394067806a33ac0088cc50a8215249788cec80bb33bc30f80d3088e00d46758011198a003c0cd884b115e016c676935f09022154253911d0a82) (q (ReplayFast.packedGroup 6 0x15040018de702ea2874704404182ea000a019c1751c1100be0068d3b005e007c6f38ef7026e1504001814d008605d470480f30066182c2c18f1701ce115400e804103de1c8c4004033803e379c00181751c1203cc0068d3b1dee150443a883921164974042862926ae3bca006c1810007000c00f8de71c72003477b80331c120114305804d238a15042a48ef10c7e12fc023c5371ddd011671c800d25723bda019c00d1dee38e495c8e390c160034001801f1bce18fc9f18d7d02f652bc69d400d801a3bbc22b80451c7201343058151003e379c019808f1c1100ce0068eef08ae01140a8859900061884779817b1a76122471c804d0c161504019400d9c720114026860b003e379c0068541238a38240bd8046801b000c02286211de612142208e39009a182c00f8de70266066c42688a7001a3bc41f88402808f000c02286211de638e4026860b1a76063c2428441003e379c099819b10aa13644268851094e422c45992e327423e246be829b215e3a82022d25d02a238e430e8056800738e477c861100064972019c01f1bce04cc0cd91c5066638240bd8d3a8023114402f8c6c800700cc00185411df2007c6f3854b1de200360a88d7e800f0c3c00f8de726d63eac1324003803e379c71c8133009a066c426908b109620dc0198151238a136c9638e0901d6000c003800d02f618ec69d932b06663bbc24094b10226395ca1982db13aa12049af8ef11efe52c4014884d10b2213c00f85770f22004402284e9037a3bec3268e60808b0c3c0f781d503da39f2019c639003e3a9477b8e391df2007c6f38133008e01647798875049a001c704817b1a763a2c065884d066628b484584810916112c0518eef1df619347108234803f007c71c80331df2184492e801f006618ec0288ef7029601149fb404d81a601347794051803e00cc2bc863924b901160198ef9003e38e40228ef70c2a0142022c14b008a007c71c80331df2014430b8057a5b63bca028d25d008b007c71c805b1b6a04e401980570c7a157c7788ef30c16150421d8045003e38e40198ef900a221544258481115e4e6c9a88eef07de52c202dc0570066007c31e8cfb06c5015e00f80330c72150467d855f0b1e3bc41b1805d003e38e467d83631b6a04e40a5804d0c1601140cd80890326212c42688511afa038c4578823105e279c05c801d082e10fc0038eef1df604340e583b921850116022801f00ae00cc31c4045808a016c03084a700663be42af8ef1095e35f48f890830321018602b801f006618e4022801f0311017600f818c80b7007c02b80331df23bcc31e84a91f223bc202bc01f1c7200cc07c8ef8809b33ec06880cb018a3a8469d8d7d00ae016a023c0d3088e28b2022c01f1c7200cc77c8cfb008a18541b18ef6808b33ec43884a700663be40228ef3008e35f42578ef10aca0172023c01f23e2420c0c7404590e2007c0198ef909be12a4778855f0c7a497200fc01f008a00cc31a801f008a00cc77b8ef31df2184c92e40459f42007c77b85391b6a011400f8ef719f614dc777845507ee0172022c01f1dee14e46da814705ce3ef48b8835b039900d60c08d3a803f007c0a388711b6a14f49b68eee803f00d43178ef30c16051c0198ef90a82163c2af8ef1087612a400f804d0012035402380df02563e6410b8e7d1df61c2c32e84ef224e107200fcec30aaa158467d8061004e007c00b804480c300cc77c80350c1618bc77985410abe3bc467d80471d8615540a3812502ee2df470481612705011e4608d3a808b00cc77c812301fa38240b085a3178900d60198ef924ba183c7ec8ef2806700d40308ec300ce382405386250ab64ee49818db5027643ac7788047263a3bcc019806d06fa34ea019cec303ea07fc10181fb008a39f47508efb1cc200cc777406d9f964d6c777405d90e201748b84061806a051c67d806d00c239f2036ca230eea1d3c19682091c562e4c16a80251f7d01860308d7d00ce3824045803501560fec67d8a230eea051c04380b7104e01b41878a3f22e20b5477b8db51df604f4225842e80db01846be80671c12022c01a80ab016e209c4328cfb1446051c0418d3b030236d40528efb0a72077477b8ef10c4a01b2055c0c701923a84779862923c9029606f8217081e046c6d74087806a33ec5118775028e07dc99b8efa81071dd44ba93110466209c4328fc51cc2399432581a31df607dc0eb4067806a4c7c0ba80a480c300d403088711b6a019c312808280cf4af401a4061806a4af401a888f19f6288c3a7814725fe17c48f882550322007c18040359c7200d4030861b1ded018601a860b26fd00d60558ef11f2238e4030803522ca38240558ef11dee05044f784cf23e2443201ac0ab1de20184056803525e221c4a67403581563bc40568ef7006a38e4030806707f621c404340ad9c723b0c09f80ab1de2018498f8e0913de114497c8027260502ae0568ec3014e4c7c70480ab1b6a38e409c814b00ce48340cd90c31096213c41193d3263a3bec779845f04224c6400e83e31afa036c75040ad814e4c7c70480ab1b6a38e409c803100c2019c0cd884b10a2208c98e936b1de63bec98c8df11b9208046be8e7d04ea3a82055c06110e1029e0308871014b3bdc04cc5391b69021ea678087008b3b0c0fd8044810f3bdc6da80311c7205049c24045808a) (ReplayFast.packedGroup 6 0x2e92029c01d00a500be1648f7b059244e4a20801d00a60b247d3809b268601cc3d887750592026c7d380790a46007413c802f0aa2517c16d830f014613f46e28dfe81470b247d380730f621dd404d80790a4a149c2a882c9013605a41a081c680e70b247d3809b00e6025e9e1934280f34cf49a14073803a18fc218867b2565007604b8079181e007405182990c7201cc0348bc680f3025c16480a70a0e113c04d8079071a1ccc2808f68814f039c9158f83014d02966968c3a812f025c1d5850314de403204bcc0f0146025c00e8298812f1c9460787750c6602b2039c60309f61822032c30702ea44e200ec2c91ef61dd400e850900ca1c940564065814608ac00e80e70a1213fc164838d24ba05b4112401d80e60b2405b8065014a0074182910928fa085c64d401d816e019405280a3059208ac1c68073208e025c37d82c9071a028c3ba8e5124f20a3c04d816d00390196164822b071a01cc05187750f622df45ed80ab003a06fc032401d84a20074915925d09f20892055c7b116fa0b241c68fb5064e06cc032c16900c902963d8822b0e3a0b241c6807301461bec82386c3012e317c05280ab221102de3d8822b0e4a1cbc38c82c91f6a01cc95780b704a2029414740b78e4a1dd4056c7c30fe501e60ba8f85041e3e9a039c22b05920e34039807901461ec49e191090156044437d8fa702a6052404b828f0e3a0ab49838192812f4f8c04b937b0add02ae9e18fb504e62ef4002407380e601ec16487750f621c643978725014e053c04c830b015608ac1c693db017e0a3c0d4800500ca45d2055c2c9014e053c185807300f6026439287290e5e1c648c8800504561ec425e828e814f04447dc40a38592028c7d381570616083c1ce40a382a20e7416480a502a2028c22d86fb04560a3c89c908309f61672052c209040a0c12051c3df0137084c871401f805604a42b5801e81330d6c1ae801c812343fc207914c811f1f5c31d925c81170984010822913fa079435d9003046216ba044d26b0bda021e23b87af0dba4a8c899903d150613cc2509433012204142038f3704520c8a042c72f27ad020e116809b050e0a4203bc2d1169d01d682583ce80db09fc204406780ea442a030d26d06cd00663d680188037006c71e91b51c7d017e8318b6a80bb14e4297405b80be001491d40598aae03fa02bc7ed0e6d01561dd8b6d0005014e54592b280a340342f7872a809b1e145bc40478f5e16ea022c58509f9010e3d7825a80830e5c68640118aba004201ac1e7250500ce3d48ec080631eb4798402f8aa2290a00fc06507fd00361898ecc80172b4c64b839f000f501455d400380023bdc00180988003007c6f380031b6a04c467c800f001a182c0008e39009a001c0cd884b109a20dc417891525ba391c2a085190ede0ae41a592911d8621e49b582e903fa3bea003c00d000238e4026860b003e379c0018db5026200c4021819b270a212c00388371de6245431085411df2152c29e8ef11dde4d7c279911c800f00340008e39009a182c00f8de7000636d4098843b08923bc477d819b109620dc48a92dd0a82001a000c00d0c4a3be43178ef302aa007c6f380031b6a03b4098853d033e3bbc22b801d03de00bc70480331de210eca0a84a90a96002ca1b80008067000c6da800d0c4a3be43178ef3005e382407785a30322067c0aa8cfb26be3f9495180b316962b0c36791c3127a21cc8fd849909a608645a3829f048100be006819f0c4a3be43178ef302ee34ec8d58d7d27821c1c64e8475278900360018db5001a115c01a400da6f20034779801f1bce000c6da80ed026238e4441884b109a20dc41789151c8e15048828052801b003400192350319003601781771a7600342ba8541003e379c0018db501da04c40198481023220e4845939f1afa4f8c6318d1c80671f8c93e402f8aea15040018db51c7200bc0198d3b092a00d629e8eee8067120400f8de7000636d40768131023220dc425883921164e7c019402f8aea150400f8de7000636d40768131023220dc425883d105238e4006845b005e34ec98880339afa4f8c7458ef8805f1f8c960400d9fca4ca472194d48007000c019801f1bce03cc01a800d00823bba006c00d1de600bc001801f1bce011477b887526123a9425f8ef0808b18bc914404180060034779802f0a6e010201ac00d1de600bc001803500834cd477b40359072211401a8d7d008e007c6f380f3001a3bcc0018cfb08aa060469d808502be168c77c8629020100d6001901b018600d2006c00d003e379c0208e0901e600bc00180450c4a06049148d3b1dde02149ac881710864e9492e4045803e379c0208e0901e6000c77c85a3030218ac69d400d801a3bdc2238d3b019e122426f8f17008238249a98821118a13ac253801f1bce206c41d80f3005e4c24778911d008d00be0178eef008a14dc77b4045808a163c03b8003029a0682022c00302ea38240178eef0a82007c6f381811a76122c02289c11df1011604280f30b464c4a017c5410006007c6f3802f02ea382407980450c1618bc3128ef31df201442ae8ef109524e5c47388e9114620ec459939902320fbc02a94b109024cb2028c003005e05d47048457008a189477c85a3003e379c3178ef301e6329c0c084811a7602140678566808b2724017c003006a007c0178ef91dee))))) (q (q (q (ReplayFast.packedGroup 6 0x415c3f78b37019a033c06b913f02b2536c5a394b90a2d035e449889711da252c8008b592446404433b8fa91675033e82b80cb0fde2c2a066c0cd0dde415c06587790fde2cdc570900106a60e7c3b489471bc621f44768c390cee3f5c0da853905e1033682b80cb0fde2b84585860b0ed20d4c3bc83c1143e21b489d824309e2429c0688141089619dc0db938524462a72065d2b107624ac4365829f0dd61de406592ad0b36252433b8679018a086c7fa40cb8d960a7c3758779078252ec0658b0924462b4c33b858881971de433c8b7b122223b461c8ad2818b1b2c1c88b8481872d2c8328b6a8183070c58540bfa9a21fc205cc0b9169a2bf404f81c3162230c417640b98dd623c404f87650d8e1ecc6578f970cee02e497494a91f9e2aec87f8c968173027c37587650d8e02e487494a91f9e2b0c1d0826915b502e637587650d8e095c1c8873b025a02de2e783bd2045027e0418b670082340a041c04116a6027c5e040779822020c03b832114464bd48cd94590689027e0208b53013e16e45a4407780ee3edc50b822d0055027e37087ab08e2027ca028acb053e02dc00487bb04de1d3c8b940b7a56201045a980b7165e13943768fdb121e21bc7ac829f08e21eac37080b9013e1f5436182190fb2511c38483911fde3d0c05081b529720b4c70684a3161a39647bc8455216e4ef41b4851315f237544da8fd6817302dc597804116a6027ca238b3d0bae1394058870914523ca47098eb5280a525205bc09f08e21b843d5804116a63d8c8348c5d0e0617ec05885290a561b0c9518c37044e05e4565826f053e0bf204fc0410e12098a020c04116ce027c5b49405159602dc5868483052a2c7a05bc04116ce0b4c5a4857300822d9ca028acb013e2da4a5c8ae318d6415c57c40418e12010404f901880830104571877316ce02dc1d48c3100062d241d18acb033a15ca05bc09f16d21bac0208ae30ee62d9c5868c1d072e2b2c056c3b30005010688880ad16ce2c349db89351ede3d24363809f16d202dc5a48b0d05760e6c3b6858d0082337c88d85cf184a2cf205bcb67161a4edc49a8f6f1e92027c5b492a515f20e6c3b686c717d62cf42c68041200a34241a18b5a815b2d9c3b686c705b6027c5b486eb0e1202b41d0800311b60eb449a8acb1e924a7414f934d15f2002426f8795059e46841e38f39208605e419f808f0ab618fa056c76d015a2d2459e8e850b86177c58f873b033a0e9456540ad84ae53fc8db8391167a3a1434e8b2e813f027c5a4870d0b822d9a04fcc830bde44bc5ad82a31636310ca19816701622cf459784350c7210547918f252532151c6f94067971a0052000c0010bde463202dc75713f5013e3af82d102060c7a023c8d111ed00560238015000217ac29194ff20063d841308a5f24f650cc36086bb015a030c2c785911cee1424128804f0976326a027c42d25ae08343fc87590365011e00a86330c5a400c6968f630bd650cc06080b70e5e148c93d80fd063e320ca7f83cf03bd00562f58015008e18dc97d8160808f17ac06b8160802b0054027804719061fc416983ce808f2c6c023404f802a0c6c023d4ff079d00562f5805b002a2bf45b481c329fe2c4200ac5eb002a0004801927b2866027c0ba8047009e2bdc5b083c303860d3c8d88eca809f00547b1806724f617aca199003013e05d402386bb0d82016c291906f20920abc027858f084a3bac81494ff02f23b5c7488c9725d23af2027c04f04bd019e2f580150a463d8c06c93c10b6d016e641827a808f45641b0820f02f211a200ac0150bd618dc9a1859128fa400c93d86c100cd00562f586370b22163c93590031ec649eca1986c10d76027ca7f8167002a05f4a37804700b6412200ad28b013e1aec3608a7328663d8c00a81990612490482440159d2239e49748ec7090a3b12000c5eb24d6148ca7f90031ec21adc06280010c76320c642921d06c20f3c05f8e9125d23b1a000c5eb0172400c35b943324f605aca7f870902ea05e400a863100021f0464b8199060d005600a80c313ca1fc2062d0030d821adc05c87090bd649ac3d780c5033e18bc25c856e818b400c69685eb0172148c7b08e510d761b0435b943304c21c2493580c10b1e30342878709051e367c92089b50ca9030e2f594331ec6148c63c856f279618d2060c5eb0a4631e42b793cb0c6d02fe73c84e3184502e638480b78bd649ac7b1927b01ae4bec1bd9046815b035c97d8638815706d463b8c38814f1e543a5406181660d841d98e8f00c1028e1d981c901373a3c37280b305ce088c23c409795de0d3c59e4079875205d403c40958e0a3f52049c5211e9501e6164830680e7025412740698e0a4ba2022c0451689018e1c1938f06e9014e04985748093176459e402f871e05fc1c3401d8e2a1c7c361401180a600443ae82c9003a1ce43ba87b1005e3e9c94b8096805f0544a0081510b32154431d401180a6007416487750f6200440178551152500be008857500a500468bd81690592014c3d88775003a18ec2a8802f22f603dc0248029002201a42964011805e014c16487b10eea007431d855122f60124014822b1f6a09e40a8876105b2018c008825722461822031c15126d2396a024c2c904563ed43d887750aa203dc015807308f6018c02482d90c1101ce164822b0f621dd42a889d50632) (ReplayFast.packedGroup 6 0x33e36086bb08fa11ec4fe83211d5e14ac3b0404981c60b4c02494bb15a5012602480cf018a4974a5c94050b8a2af2067c04901c6501455b404981c601242fd8c4329761fa406293e101c1012623b80cf0daa4874024849e819f3d8c07180c501ca033c3568ae681cb038c06286ad15c1038e071803916c203943f48c4281cb03941c8847701c600e45b086d50f561be436182191ec60b4c16d804901b22e8c2e78b0d05760dcc44b894b20c22da2072c0e300722d8436a82db08ee390c3e187e90ea601242da40e38072020a024c2d300920366973808580720212024c0531ec60b4ca0280d90072038c5b4803902b23d8c1698b3d00920e7c3c187cb128a3d647298b0c81c72e9c5df90ab172103660ac80531ec6031435682d3280a2adc5718ae701b2176456c40d9a33a25147ac913f15a5035e3f9878d114102162c68b6880ef1e947a4915b1025014e062925c80730314005925c80670e7c14f83ec801700cc062800b0072014c1a98cb50b8a4444a0282db28c64ac41c88077036a4aa40428edd290619e4563908d161102160da87690cee19343cf8da9124e042443d82f080ef4ac41c88fd70cee1e7c497880700ee0ef43ec83e70c223b6a03bcfd70cb2116438480c51d9201dc34b8ff9253e519a03bcec928c61dc436d8709280a1eac37e878b0d1a0a9c0428e93053e452403b8e6a810b1c2462680d880a700e40628053256100e688880850072002ca028033018a0d4c3f48ac9196a0e7c06b8ebf07621ee42e285b90e0a030458e8b4715ee0bdc1e6817915e5035e3f480c505b61eac2ba916923164a3c22d91550e0617f423681e703561a5c7eb40858072002ca028033018a0d4c04287e9159232d41cf80d722ba15d40718da31c5a1f6419840e38fd2183c30e85b91c6217e45a340d78fd23afc76a87b90b8a16e42488705163a2d1c0bc82f68073002ca028033018a0d4c01c80850fd23ce4506905b01ad021606291851db218648ae8ede807303a43d580c50072444495880851fad036606287050f561e2c62b803901af12445a88e2c80631dec06b400b80660b6c1b082f301b2031416d823f00660d843c7830f14764b44967940506a61eac822800b20ae038c07280090f6e1ee46ee8a2302023e3c2898fc1094e17f40188a291c0a14346ec8d711ac6065c14940e585b600cc0628353280a036400580e3047e28ec1b083cd12321c1465a87b70f7203946e583db1c9644f42fd855916ea0bda072c705018a0b6c1b083cd208a1e3c96892cf0f5601dc28a40e3818a411411f8a3b25a24b3c00187d901ca32d407183db1dcd039674e8e1f1452187c2fe8e9a80170b6c1b0803307220e4c00582d30216507a06cc2db1f0e00ce01980d9000e50141cf8ace81b3036416d80c5076232d4072915d06a628ec75f40e5818a32d416d835301c50366a02800705b600cc5ab80e501ce0364062823f196a39543fb87b90f6e1bec2dc85c5169a2c8c59482f7182202d206cc2db000e031458881c315fa00cc567896f077a2d5c07280e728e238cc3fb87b90df632d42dc85c51c5e2d34591857522d2318c59480d905ee07449bf817f1a4a0cec1368e1c81cf0314a388a3b02f203140c1915d01ba16e42e287f70f722d3459186fb05ed03960629471196a038c51d915d1d7d038e0628e29047e38d2055cbf1045227f2003c5b90db6031400383530066287c1cf9463160a1de43b891110fee02ac60a8b090dde0a2c3bc895d0f8e2c042e78bf104c102ae1a98ae925d22eac2fb40078066287c003940501c500cea0280ab00662aec071c2d3210900ce01983c110da185407140ab806602ac1a9839f01ca16e43bc8353018a53ec8f68b05124a24bc7a488cb100e25744b18b0115d23d8c58185d91ee6413468540e58ef2031416990570b7247b4874947a80670b6c0728b5f0066039c58840e585b60d4c0ca80ab280a2b3c1cf877101ca1da48b38a950f221e4c0da8b4115fa49c47a740e5a80a03143fb8b65000600248358053208a41449794033818a5014567899b0156196c07281b50cb23f5c22c80330fee3fe400440e58ef6086c15d839f032e1da4a6090c510fe21e444086d110e63dbc497823d06f2419c7a6858b13f100ce1a986fb0ef61904a028acf04360aec3d486db073e1da433b86930f3600cc4938f5910f60de41748159036a196428d8be5169a2d0488f9475063902aea0283530ed20b6c1ed83e101ca2b3c14f8b6501ce2c4415d81c307322bf44498c1510fa23b45af82e90ef602aa073d057216103961ed829706a61da407286150bb2176c4368de30dd61bbca3180c516062c2c5848c7f28262ef2072c3db01c70d4c062854481c3437c57140df96c2030457b40dd9dbe14e46d640db960247bc576405d80ba370c78940d98f561b847c940c5818a444206bc6790c9d031607880c50fde01060208b60814f49ec2f5804f014d033e24182952205031695883b7280a0312066c6770cf2488c56f40c58762031455b94fb15750316a3180c481970a7408340c5818a1fbc58580cb0e8601aa065c0cd0196320ca3192e8819b0a7c06280cb255a252c40386db25620e441f2835328c648745e140c58782086c06686eb053e4ab44a480c5256103360e180cb0fde2bda065d05701961fbc58580cf01961fbc0668b2d070252e458e40cf8196)) (q (ReplayFast.packedGroup 6 0x36c41c886e50166088c3d6940f20261c1426a82a91f02171c62480111d1e0f341b3407d872e169a02ac4fb00a901ee47a88ff0cc22dec0e982970519009e6af894507361a9c82c8f5680473d74571401f99060a8a00dc0932301001e2de8af0800b00144a18011024d001600280110c02001c03f9143023d001e0978011136100160a080db027a004492e87ad0fce001c3a787590eae001400f80fd15de2cf404b8b03077e31543b28ecb0af227cc6158ac120e2006a00fc01124ba007c07c80f701de0d3c1df85811e120b8c765401f82860a9c008925d0f5a007c2de85c9160a44cc57f401f828a2be45ad83bf082a3bfc21a911d08663cfc0118027005201ec03e91bf003e07b46f44145857a172457585bd22662bc20a1cb2f01f62bb40a18b248283036c008925d0b9e1f9c00380050282175c59780fb15da050e15e8b00828303f45778b3d012e2c0c3b28c55072e0efc627861509d904fe2dc80f4827b02fc06dc01120be1f843c68005027a036a06fc09f16c1036e51480df0092374c06d812f221e027a09ec7e50fc21e3400880050022417c92e8a290092374c06d8575082a3c8c9f992371e5640cc270909e8023320c48c907322e617bc00886bd0b8204ba086c09319063fda049c3cb0023001409f8c830c161e3c3c687591ef652142c98145002205fc8bb817902fa3a443348d791c66487c69b4011a78242bc4aa4005a4ba001400880930af604f2049c78f15721e3c3bb80f915f21d9480e893b11da1e748bb8e9080230044002813d0f1e1d648cb838b0fb61f4c0498f330ba22bc2049c78f0f1a3cb2008c78d0ae900361d48010800b171c0a087db0f1e1e343ac80050b26467a002c145028605043e887db027a1e3c3c58759001a0014851810d19ca338c07b80f50b02024c07441458f1e1d648a8836082871d640b69484828304f43c681410fa6050c877858101ed050e09e87570bae174407d8c2901e9050607b9023027a1e2c07680f50c821e9c290943522ee03a209fcc83287104f63c68759290a05b409e85c1166904f63c680fc82771de449d8947224a4c2a053c0a7002904e61a491e707ca06d414b85fe826f008409b8b4d24d6233209bc5c1004104d607f800281af3c343188db6802f1ebc3068016800f001c06b40c3800e030a02fc00700bd04ce00390cc8103001c0404131800e4192097c007210104ae0038dc08253001c64b4127800e3472092c00706fd047e003872a823b001c806411b800e514208cc0071b55045e00393fa822b001c4d54113800e2f72088c007059504360038bc88217001c6334107800e432a081c00713290406003899081ff001c3f940bf800e02fa07ec007167d03ee0038b3081f3001c57d40f7800e2d9a07ac007169503be0038b0e81db001c5ae40eb800e0eea074c00715c9039e0038b2081cb001c566404b809608bc25a838f08f611f416b802a81c705340c0905b134903860038b6281b30aec3d18947128a4254402869a81831e3464185f311bd02ae3c78caa80a32f84141404180a20104041c08301560302062cc8328790306641943d123240d46e940ab800e17bc2f98b350b822cfa041c007190601442a080ab16c602c448c870521020f2c8d290351faa17d404140ab80a203142be854119060024028912f015650cc5f082a317ce310c21a88ef01b2030481540d9990644bc00480b1053e18e4791817902ee099c54340c5990600242f780ab800e1df42be900d0b822d1c14f83f915862b6c1d9901280a3001c64180c500a202ac816878f2101031602880c50dee015c641902d0f1e172c84f40c5990640d2055cc83206a014600386f700ae0142041d3e3278218fa02ac4e71ffe10ac2f8851080a7001c02a402f8df61b5c1fa83cb005d012658491c915e900e627d8c831ce900865b58007818a49742dc8021280a001c5614021818a49742dc8049004252e4003803915b50126062925d00a602aca3183b7000e020c0248007072a000c2e68c688157001c56d800700722d22042c77b23d9020e1db8775018a161a029c5b900a5018e1e08afe8093169c6194021800e2d22005c4e5096612c403193a2800f001c062925d00420124005940505a652ec56b895712a62adc569808315c21fa448c80e08107086c1ca87a90dda139414f8fdb0d96243c48b8f5910de1d24403913f06e63fbc231846708d60fa416182c11732262a005c00700720e140414007818a497495883b7000e2da40058ae6800f012495883b7000e0b4ca0280c524ba00842ed900f128a3d640428ab715a60e0489f8ad502b23cba042c03915960e645864007818a49745998b2f000e2b5a034cb2f15962c7c1c08b0c80430084a31806901b1008601085f928c64ac41de8049018a50141db86b124ba020c0058ae115a62b6456b8ab70dda13941df8fdb15a2244406686db0ee2505c479893915bd020e0418b6080d3008402480c50c0e2e34974402180d202143de86d5077a0b4c13092e900421bec055408580d20ef402480c505a602149748261153200840f282290d664122042c069018a0ef492e8049186e142ca02905514e615d43e7929f27823134a6240698762038c04283bd25d201a48eb40e387621aec04283bd018a4ba43f387e512861d5c3f485b11c0205e402987cf0162049c57b4085a9420ec404283b725cd) (q (ReplayFast.packedGroup 6 0x2cd45a68503007a3f9c4a388ed1f5219dca40929a808f2c5c28187650c161c2437b8bbb0022015c81982790cee35bc023808724c600f459a877d0cee25cc4bb8b45246e105437892731b063c741aa83570192110483f40878dee015c28180110dae09e46b7803d17763c446c084ad09563c5478792631251011e01e8b35223a2e842e79263168a43c420a804680c7018c36b850308e20b14018800302fe127a031c063164632ac0558093213d018e64a8087007a018c49a8f491fce009458a4063810e00c400187790eca44c455e83ad0766018c57f854d15a9021e01e86f30ef2140c36b82c523e249ac24d911d1742173c3e38945100a4074059808680a31c244c68989169202ec58f86d700a2140c93582c50936010c5b48b3d23e2447401e8ffd0bc625244a388f5119e498c5ad86991f9a069c20a81f7089615fc6c186891e3902ee2e580f6814f04cc03380c280fb1904076406180fa018403e8705025e024c08683cb24ba04f4538813e80b7320c02d925481332e24076407d80fa049c04c807d24ba1bdc05391d92286171407340a78132029c43380fc814f026403e80f7196a1d9c07c8713124a150428c85751ff603dc07c877f069e03a41b082b9152d026603e925d013203f437b80a717f603dc097878f01763dc42948017845208b400b40bb8ece1df428c80ef0f5203a409482bb1e9e249c48d94d901d6003a053c07d023d02665fa812e80fb004403e83cb01dd01f61b58099025d00f601e925d0b8e03ea038c705000900f607d807d15da01c458080a716661dac01e40a780fa01c46418b6f028501c603e8aed01f600c40388b2d0ed6236c49a8f49253a0434599407d81f600c40388b2d0d8e01f40538b33190e259c8d0922f004a1dac39d816d1345029e1e4801080fb01f459980999906246203ec071165a03ec0188b01078204b4597407180e2140c04c8b1280e303ec038807d0b822c9a03ecb3301e203ec028807c80e3029c07d8b2f0eca170459387af00e21c6c04c8b1317f611c410c87fd052e00c40508259003e1b3c4e2912a8133172c07d4071965e1de407d8025164a170459380710cee1ae404c40a780822ccc07d8b2f004a2c943bc80fb0b822c9c03886771c32026666d807d8b962c4a038c57d01f6172c5f68b13157e02cc3fe40358efa00c43b288950786502c389834f1b4e258c03e8bb5089608042a380d1057d00964d88025002a00d42e0803121d22bc459387850ed61bcc0268ce71f9e2b0c0a38b04806b26c40128015006200d42e08af1028225143b5880519ce1ed458286c504760472034ca7d023900d64d885f1004a015421581e7006a15bc293914f017e18e2014c7070be21e54279948d213a02ec05e840b0842198c0e9833d068a052404c83690246083ca138426804b1704012876b014e2c1439f9009136200c40148b2706862d143c086ef200232b403880d9168e2b0c63a8ada805300940538b0516920e2456194fb15b606c408e4025814e052c2e78795136200c43d7926b00ce148c3b5826120063d848dc927b0d6e05340908025029e00a432a81c1038a0da404380690ada1b3c3bc83bd200a2cac7e74029861a4a2c83e40258d82009401489230c9619ba0a7c5230f5e46e43259426829b1aec36087950aee15c42c790d303d2455a0a5c14b136249ac93d81591122036a0a5cb052012009c56d8b49233a25143a085cb158606c458b40a7814e052c5a4830f0062413c9e186ef075a40943678086829753fc4d840a7936253fc05389b0828f1b340a2c19d162d029e3b5830f2786413c1d686ef010e029c5a392950cf22d22053c3c7234e2b6c9e183ad010e3d7449d88ed12ce48bc8d081790b9e1bec5a48e031e9a029c2bc86d30c6e1cbc05290ce82832d1444a8af082230f0489b8cae81bb037c2bc80e101de04bc3b3814101d20b1c06e811107820a020a0c0df01de15e443640dd8af2488c6588677077a0a0206bc5c11609029e3bc87650f3619dc3ce916f0062000c2e7857900a6029c06e81830c71029e2e78361078e0b3c1158dbd0c71026e4b38b38812f24fc4a58f56803f021c56785c1003d021e04b8abd010e170c5614087812e2af436680870062171c92e94ff00ce49ec0538abb156e05643b183c10995025e04385c724ba49aca7e4087a9fa172c55e85c724ba025c2e780871d29025e04b8ab718622aec1e085cb157a11c45608891204e05644a288050b5a1b7424f8ac8812f171c92e8ac10eda337c55d816d236e012c55f83bd0de62b2c2be8dc680fb00c464f401f9586171c382925d11de17bc641801f177652840ac85ab157244cc03e8b15173a0af457f407da9422ae401886cd0b4e52f444b893f26162b2a030c0bf123100c61d1806129fa17040188061033a3e8a030c0310722095a018c9b10062025c08c807d1b620e5c1c8809b02821dd406d80b31d1e018493680a307fa043c35f948f0322485419587950c12268c06b4141872e046493a80da8137026c08c83970722404c06d409b872e36c408c80db07223e04154809a81b7172c57f4031872e1dac1e883d3023201f46d8839125d233f40a08c19203e4ba4156847f01b61b1c89b8031195e3fd42298c0a8283163462d40db966e316204bc3970f5e04646d885c70b96497457f826b1f2901fe999800480fb35941cb807d15fe) (ReplayFast.packedGroup 6 0xc3c3d2806101ea017c85e8bb7128e102c46488cf11da153c6168fa901e6424433b843f10722f3c41788a701da522c20984030a7e0b74723401d806e00744a388ed01fa03dc0068b8b128e23b407b80ed00c6008437780ef128a3d6401080f70ef200341e08f5b227e01a407483b3058e2f340578cfd027a024201bc01d01fa03dc030803700f201ac00a816d24ba03fc2c085751c1d01ae07e801d006e01e44a388ed00d625147f9800d01ea4a84232806501cd01e64a4807901ca01ee4a388ed004203dc3bc8125187209a4074407981da23d407b800d1a8e1b2c01e83c70e0e01ea035c0fd01ee0184010805f0bb2497400a8063824a3ea201bc96700190076010800d003a03bc01b904d00c500de01080fd1fce00f4030805f0bb246dc92e401d802e00dc00e802101fa3f9c01e806100be11dc3d7802101ee0dac1e08119255a08840c04017802e00760108dbb01ed005e15d80e9004203dc07e8fe7007a003403085df00be17643d7847724ba0f049569001008605f407684290f26488c00b801c806f01ac01080f70ef200da035c0fd11da03dc00680210f4a1d9c28c8fa918260262032c1430476066a00fc5bf01e9003609780f900420f0c3c281030202068c072800d0dd63f7c14f8c6b0d9625244a580e90b3623fc4038fdb089203dc05f834f00d61a0c00483eb072204fc0b080d31862516c6f080f50b724e12006c0f9025e050403e89451fe6068c00f80e902de1184032800d01ee04bc00a80f522fa05642b4400d81f204bc0d1801f01d2018407f917d00f20032032c14d025e08ac010806524ba041c2ed8c09007901962e780f901ee04bc03e894b100e251c476806100420f0c05381290ece0b2438981670af20e44032863680fb00841e18be90b2e1bcc01e816f08ee069c083401f81ca00841e187850206040415c83490102007c0e990b3110a221c44480f710f6227c4a3892f0ed20ba41f283e70b2e0d3463281b70195007e1158349028200841e180f700fa227c4a383e520020a5c076801f014a05d203ec2b9028200843c287a511da2eac632874f0cee054c03e8530834f018401083c30b2e400402f80c300aa03b20d1c1a3025e067412b811c83470eb4097401f9eee007a047c709011d032638480c880cf019c00f4015802a007a02ac055003d011e023801e80a3014400f40dd8e120372021c043003d068653e801e801b003400f419f89ee007a09cc139003d00e601c801e81c7038c00f419b88de007a017c02f003d007600e801e8033006400f40a5814a007a0cccb95003d034638480d0832f2f2c00f419397be007a0c8d071003d063e347801e831b4ed400f41899652007a0c3d06f003d060e652801e830331cc00f41258e1204920bfcc91003d05f616f801e82f7078c00f4179a752007a0bbcc81003d045608a801e82eb0ddc00f41738636007a0b7cc3b003d05aea6c801e82d30c0c00f416797b2007a0b1cfb1003d058638494b682bf2fbc00f4157a77e007a0aad3d5003d054e854801e82a31a2c00f40bf8e1202fa0a7c729003d053637d801e82971be400f41498dee007a0a3c6f5003d051636c801e82871b5c00f41418da6007a09fc7091e7104f6159801e82770ab400f413789ea007a094c4fb003d048e39a801e82431ebc23b8ded175a014a011d01d004502e62ea80b882270e0c01e40fb8bc21efa017c22b005d037e018900480af015c06f409d806204ea000cc830001013e027809c812b0f2c04a40eb99062f82070c031261503661c9847281a316cc15a40c9817e000a05dc031026902ae28d851f0a3a504200fc0e10b8e007a047c093017e3fda041c1c524de09cc7e8401fa4ba03843b585c10b962d1c58e926b08e22cec041810d011e46dc1778b65077a321c00f87832951020e58580e10b822d1c2e58b1d24d62cec23880310ed62d8405f800301562b841d9801f225624d47b7808316ca2cdc3e4913f29ba321a041c0bf0f5e00440418be704dd02ae4c1898501c2337c17d8b65077a0042047c16d0969015e02b80f6810f07cc06390f880ef49742e3802180c20082034c01f01c9019e2e7808f09f604dc4d1405780ae2da401885c11692019c7fe8945100a172c8e18b1f17962b2a033c5c116921ebc8db847729b62c342c68159173637b45654057804a2da2025c0931fed00562cf80431906044c3bc8057002a46dc01e86f305de05b412b83a900963a441de8fdd128e2514476880500ce30b407e4067a03a007a02bc6d300ad018e4b380ec80af05bc61d4047808600c46418b4d00d200f43798047204a00944d140478d9e1b340a28ac28087011c2e58042808f010c0288061004203d464a804700ce03a4a7f94fb01dd011e369804701fa0184010803d1fce252445d846302661bd403080210de61ebc9318bbd0d16137c258840b276a323c3a7826d0ca23944361404781fa0184010803d1fce251c467813300ad010e028804700c2008407380f50dae140c935804301fa00f40998fe7128e233c93180578a8603b2023c05100c62c5c0238057004a2d3202bcb4d0a061b5c028805700ee00f44d18609223a343c5d081ad1dc901de59a80510ef2140c3b28c810cee11640438c8d0c7e173c2bc8799124a14647a488cb00ee153c3e5904d20420c5c5a2840b1e822bc2043d0c11902085422740579922)))) (q (q (ReplayFast.packedGroup 6 0x1c445d88ff1ede201c37683bd0706446c91e82a50d5e0d4400585d300c22bc201cc05b15a200342a08039244a004c49d88ed00e21c141de805d00c6497202ec00d0d8e00c402a82bb22360564912893f100e24ec43e80b10f5a016c00480691d22320c1f382eb000606540848001031601cc02e403980b62b444ad895f001a052401c8005077a0bec57c40639e9e2be201cc7ad001201a401c82211dc6060c085405b801201a40318067001a01942e385cb24ba2bac135805a80cf018c02a800900d20dac006803125d22bf40128aef0f0617046568af10b8e49742e5819715d5018e004806900c600341b581c30d7a027c2e18163213d01960068031024e320c0564063801a01540188ce7001201a41d9800301e2017c030d40f023d017e00680550062339c0e18b6880ab1dac0064051817e2462004c01f00a2320c006800900931704021400980a20044641823306d6003414f89190012030405880d11cfe01940244051843608cc006803100c6014414f87f516be0154078876b056e00244f9893d15fa21cc9118f411fde0f142148423014201b413f8d3f16450156028803d0dda018c00680510fea2d7c1b5876b252a2e2465b4051801a014401e838900c101460288055028e003402b901d1276070c0358afd00be2d04078879302f6063c2cf83af089e019a035c05100aa003402b901d126a3dbc49d88ed06d60f04484815929b600b435e8b8b166901460068057203a24d47b7806304662d7c02883c1007a24240ac85c129b62d12031c063001a0a7c032c4dd013d018e0068c8b00c3170402f4051801a012c3b2806913e6086c80e893d126a1b3c1c4805116be238402fc0f10085014664180431836246457a404b803a00340348b5b15c6012c5868c8b16d2017c64185c100a1017e006806916b60074571804b161a322c5b4803100be470c49a8f6f216e09da02fd25d001a01a40258b0d00be173c0068c8b16d200c42fc85fb167a00f43c38415238624ec4678f7280bf16f45a4404b801a00c40259177075204d2025c10d00ad007600e8b5b00be018c586804b1906017c0a48063161a012c0498061001a01a47ae893d24ba046c032803d14e2049a032cb0d117600342de8b4902e217e48a18b3d12422c7a031c05f0292018400680691eba24d4367821b0576018c2fe85f9007a23845a44063801a01a47ae893b17622cf2030c00d00d23d7449a8f6f0eda006c586839913e60ef479e8af880bf00340348f5d126a3dbc7a4876d0d9e2da402b915f01be413492e8b0d077a173c811916c803b00340348f5d127623b41a9801d00be30b459c405f803e00340b9802516bd007e4d8800c803b0d4c00680691eba24d47b782db0ef6165400f8053003a005c078915f1fc1005e00b800c803b0074006402980520032016c5c10019007e006801f00530054010c5c1008d007e0068069003b3d7449d88ed06a6021200bc02501e10036010800d01ee1de400b801d003e3f741de8029005a0b3c4b380ed00be53fc8cb91a701ca03a43b48353202e068408e405f801a00b400f802101ee1de44b38029003a1f1c00b8061007a030c053801524d603a4092828501cd00b601080f70ef2007400f802d1fb900a601080f70ef2007400f8fdd005200b61e080ee8053008400e80f70ef2007c3e38107016e3f7200fc00d005203bc0168bd300ca007a016c00d005203bc4a488ff0042259c092807b005a0392014c05f01ea1814031805f005200841e0802106d6037407a8017004203dc3bc85bf0a36039c07d803d0be213cc05f863480c7017c07a8029128a3d6400e802101ee1de47ad83c101d244fc07281630b7e039a02fc029003a003400b802101ee1de45c68f5b01d100de11087af02ae05340c38183028a064409191f1019e192c0cc4029802e056403580e7006e018c02f80f70ece0074010800d061e040c080851b02ba056c014803d026201e4076866b06de0b041b6840d1296201c4a388ed129222ec3bc9067176a01bc20887ff1016452c1f480d5018e12ca03cc00d02a2488a037c94b100e252447a88bb0cbe498425884b70c92021c1f440298b3e018c03580e70286252447a801d002e008407b8779001a01840a58137024e05fc63e83430be22a0ca468405064203b420580290cbe09e433b811480d70564037406380be03dc3b3894500421de4081810100c602341b8821d0155017e0ac8947002e0034354806b01ce017c5c685a501e901ae00b846308ca00f47af80f480c70564031806b00df045c00b85c524f64972035c159002e039c36e911f01ce191432180210206040407a815d02b61fec40b806b034a0392035c233016602a405f8cbc80c7252401087a5003a05644a38901123a1b2407280e70362017e00b802101ee1de407482bb208200de88f80f4803b005c00680210de61bbc01e901101d9005e0068021006e1bbc07692230cee00740ac91a101de1a8407e80f70f4a3ea45f289251e92005a01bc0fd004203dc0068037007a04cc7f3894700be03b43c98701075d017e01080fd006e00f47f38947119e04cc2a180f6806f00dc02f811f29ba007202fc037003f007c073403781fa008407b8779001a018401b808924ba17640378947119e23b47b98fa9081619dc5e7812501fe05da01bc0fd01ee15f428c8767090200740108779001a) (ReplayFast.packedGroup 6 0x9456c4013801a002c0348023127623b4004876b00060524009925d002e17247a785330b7a2b547488adb23b2450a00bc0090016005c56c83cb00160034009925d000605244a185bd15b5005e01080090006052400e801712ce0012010c013003f00243d880030456055408f401787960022009c10d0013002c000800d15a62c341a980131622005c581877d001201a402985951906160492e40098002004c588800d0012035a00bc00100262c442d38aff000605cc92e800d0b7a511c5824013801a00040108001161a1de40058ad306a6000c006801324ba005c2f185df007a001c23b87af0afa16540ab8068802f0034005800115a62c34009925d0006009a009cf4f0bb223b404e4011801a1db41e180030062369c04b89451102201c40281391eba01a2001c00b0022023c001801315fa0bb45b44013801a0044005808f00062b9c912893b11da1db45b4947129ce259c5af40038dd60034363800b0062027c0968caf0ef240941e18013000603345684003801a1b1c04f80e1127e201c49d88ed0b9e00c405f800300220d4c7a685790c72065401983ad00d1004e00680310d8e1bac04f9025002204b4657867907861de4005876b017e023c92e85e5047224c405c904f007a048404d4011801a1b1c005800100622b4c3b6801124ba004c58886eb04720082009c0bf0002004c48c8ae88027002c006803100a61eb4008925d00022b4c912893b10fa24f447f876d0d8e479c2d381b504422bfc7e88ee3052e044a008c00d001600045699225127e201c49a8f49127621f43b6803100262ba48f3929d069206d458885a71906004457f8053077a08845c083e480270034005800115a6489449d88ed161a004c89b8c38802700043bc877d16220314581400b8002005c5868001002e004c588800d00161b1c3b280e1017e24ec476801f15d20d3ca0594e70cee2c2487f905f043e01a200fc00b017e000400b801312322c42009c00d0016005c00080310f8a2c34096811125d1002e00b801324ba002c009925d0002005c586801f1622003458185c1160a009c2e785e3286600f45d1815f1ec2041405e802b0312036a013c001001a1704582857d0eca02748b588cf15d240840c9840b161205f420a803c80430094581401f803e00346418048802f005c086800d00620ea400180bf001a005c61880198042015a00bd177075202ec006400b8002003400b80251622246406040098b4e503c57f4007801a011c5824001805a00e401b800700020c3c0048069001a00c400c82db076633f40058059004e268c3048de5216a36cc08780a30239002e01c80170015009e0048069007249d4003811c8033009c01c80370016001c006801701e2179c00c8056804f00e40058007001a03c41e085c1004e2b6a016c02d0d7e00e401b800b000e0024034800d00622d341e08017166a1dac3a6878315b632b487f814f0b9644b458b4039806e03fc0054037800e002c64181268017000448c8039006e0034024800d0016015a01cc00d000e40ba01bc0070002003492e8037007216f45a64039a4ba003401883c10b7a2b6c3b682bb004e314c3c08044806f0034018800300120ecc034400b80620f040964007801a001c01b9225126a3dbc000800900d2002c92e803903d600ec02194db1ec20564020823080871c040f587930f5e0d94a06403b8686010a01cc00b24ba00e40068007006e489449a8f6f000200ec7b1804280770034912893b0d8e0aec3b6803b001a1e8c5af82e11681010e2f5927b01160564020c3bd234500ee1e08cdf01be2ce2005c007001a1ebc00480690c1600ec771803d001601da01dc00d006200dc01c860b0e8a000c00480690442001c3d7800106d6010401e84770e0e091c125942700863d04746842900ea133c05a80bd0075010e00686c70eda010c2e48f9b1645010e0068b5f19be3d8c59c4041801a489449e88ff1b2e002c33b92231fc500e601b8051000100de000800900d200e43c783cd027600da01cc007001a167c009925d00ae010c078801985761db401883c10309004e2e3800c80170f042ed8026800f00040048069001a00c4003800b24ba004c0b585c915a9004e0a282c7171a0ecc0e7830b026a15d40878f710a52089c00c80e30b523402005c00d000e002403481970026167c0218001001201a41638168800f00040048069003e001c006800b002217bc1a380eb009e020c009c5cb15a9002e006800b128a20142d6400b801a1b1c1b5803115ce4b9c7ef873d0e8e1e0c88d94c315b1001e0068031001201a41d980c88003003402a8007189e227402d800900d200c411080010016182c2de810b15b61b9405980d910f221f47b7893b1fd2414a005c00b001a01540038c4f113a0efc02d80311d220f9414b804124b90006005800d00aa001c627889d077e016c018859f002649747488c8307ce010c0ca80008027002c0048069281e04aa005c05f000f016c0068ad1000e2bf466f802515dd001e02d8ad105760024034800d006200e4577800b029201fc1de822102762be4003869f0d9a0dcc57588931fa221f42824007801a00c402a803915de002c0a4807f077a016c56882bb223605641b580c124ba346c003400b86d600e457780c124ba016c56882bb12b601540048069001a00c43639225002624f449a893f007a)) (q (ReplayFast.packedGroup 3 0x133400240018012002c006876b000600c40348023127624d443e8f4900022b8c025800715f2479c0da814102a205e432a816f0e9e1d544958e5102a60634a52907502ea4d7c01f8b6904e600bc0b284c4800f000c000804b12ce0022000c0090006005c00e89670006004c006800b00d2008c49a8f4900121dac4788001007a001c64c895d009a2bc400a925c800f004c00590b08003003400480030002007c00a85c1000d005e009800d001601a4011893f100e24d47a4893b11da221c3b58ae712a61de400b8e9115a21e6c44a804d006a19dc85d4017801600340348023126a004c573800917a6468456d81590d4a) (q (ReplayFast.packedGroup 2 0x4d2007c009059e2e1c0004007800a001c0008009001a0bbc0ce8788800f001c0008009001a1dac00180310f461f143bc82ef075a06740078135008e170c57582b9078600448ed81390b424582003c0010012003401880070f8a015c009c3ad0269001e5b4800580060024000819f029204ec00d83cb012a) (ReplayFast.packedGroup 1 0xd0062002400080030026003c00240038006002c0038ae300520022003c003000e003c000800905de003401883ad0032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34798 : (runProg 6 (evenMask 217) (s34798,get4 s34798 0) p34798).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h42 h46 h64 h78 h79 h87 h96 h106 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u110 := (R u46 Z2348 46)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s34798 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3323,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z989 4),Z4354,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1712,Z5417,Z1712,Z1712⟩,⟨(R Z2449 u79 79),(R Z7292 u64 64),(R Z2449 u79 79),(R Z2449 u79 79)⟩⟩,⟨⟨Z175,Z3570,Z175,Z175⟩,⟨(R u87 Z1167 87),(R Z4640 u124 124),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z1924,Z5745,Z1924,Z1924⟩,⟨Z2683,(R Z7604 u64 64),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z428 65),Z3800,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1330,(R (R Z4968 u15 15) u79 79),Z1330,Z1330⟩,⟨Z2067,(R Z6600 u64 64),Z2067,Z2067⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7781 u64 64),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4104 u15 15) u79 79),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1479,Z5097,Z1479,Z1479⟩,⟨Z2248,(R Z7015 u64 64),Z2248,Z2248⟩,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3380,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z4396,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1796,Z5483,Z1796,Z1796⟩,⟨Z2485,Z7428,Z2485,Z2485⟩⟩,⟨⟨Z228,Z3619,Z228,Z228⟩,⟨Z1198,Z4702,Z1198,Z1198⟩,⟨(R Z1974 u110 110),Z5830,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2726 53),(R Z7651 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z529,Z3841,Z529,Z529⟩,⟨Z1367,(R (R Z5000 u15 15) u79 79),Z1367,Z1367⟩,⟨(R u57 Z2095 57),Z6745,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2897,Z7825,Z2897,Z2897⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4128,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u32 Z1513 32),Z5146,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u46 Z2296 46),Z7109,(R u46 Z2296 46),(R u46 Z2296 46)⟩,(R Z3078 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3430,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1100,Z4508,Z1100,Z1100⟩,⟨(R u4 Z1831 4),Z5551,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7460 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z334,Z3691,Z334,Z334⟩,⟨(R u57 Z1253 57),(R (R Z4912 u15 15) u79 79),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2009,(R Z6100 u64 64),Z2009,Z2009⟩,⟨(R u117 Z2751 117),Z7694,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3880,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1391,(R (R Z5028 u15 15) u79 79),Z1391,Z1391⟩,⟨Z2189,(R Z6868 u64 64),Z2189,Z2189⟩,(R u57 Z2918 57)⟩,⟨⟨(R u114 Z894 114),Z4182,(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R u32 Z1557 32),Z5192,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u46 (R u42 Z2354 42) 46),(R Z7162 u64 64),(R u46 (R u42 Z2354 42) 46),(R u46 (R u42 Z2354 42) 46)⟩,(R Z3208 u110 110)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3498,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1123,Z4604,Z1123,Z1123⟩,⟨Z1871,Z5661,Z1871,Z1871⟩,⟨Z2635,(R Z7530 u64 64),Z2635,Z2635⟩⟩,⟨⟨(R u68 Z372 68),Z3741,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1299,(R (R Z4948 u15 15) u79 79),Z1299,Z1299⟩,⟨Z2032,Z6515,Z2032,Z2032⟩,⟨(R u117 Z2787 117),Z7730,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z4064 u15 15) u79 79),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R (R Z5051 u15 15) u79 79) u124 124),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2225,Z6940,Z2225,Z2225⟩,(R u121 (R Z2945 u113 113) 121)⟩,⟨⟨(R u87 Z950 87),Z4300,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u32 Z1620 32),Z5371,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2415,(R Z7247 u64 64),Z2415,Z2415⟩,Z3259⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3341,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1004 68),Z4362,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1760 u106 106),Z5426,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2453 u79 79),(R Z7361 u64 64),(R Z2453 u79 79),(R Z2453 u79 79)⟩⟩,⟨⟨(R u1 Z182 1),Z3579,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u87 Z1175 87),Z4648,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u46 Z1939 46),Z5794,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R Z2692 u50 50),Z7624,(R Z2692 u50 50),(R Z2692 u50 50)⟩⟩,⟨⟨Z440,Z3806,Z440,Z440⟩,⟨Z1338,(R (R Z4974 u15 15) u79 79),Z1338,Z1338⟩,⟨Z2076,(R Z6685 u64 64),Z2076,Z2076⟩,⟨Z2859,Z7788,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z699 78),(R (R (R Z4109 u15 15) u79 79) u124 124),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1496,Z5106,Z1496,Z1496⟩,⟨(R u42 Z2258 42),(R Z7026 u64 64),(R u42 Z2258 42),(R u42 Z2258 42)⟩,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3386,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z4414,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1803,Z5493,Z1803,Z1803⟩,⟨Z2489,Z7434,Z2489,Z2489⟩⟩,⟨⟨(R Z253 u14 14),Z3635,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u87 Z1209 87),Z4716,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z1982,Z5846,Z1982,Z1982⟩,⟨(R u53 Z2731 53),(R Z7666 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z543,Z3860,Z543,Z543⟩,⟨Z1373,(R (R Z5005 u15 15) u79 79),Z1373,Z1373⟩,⟨(R u121 Z2126 121),Z6787,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2902,Z7834,Z2902,Z2902⟩⟩,⟨⟨(R u65 Z840 65),Z4142,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u78 Z1532 78),Z5163,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2332,Z7120,Z2332,Z2332⟩,(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3446,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1105,Z4524,Z1105,Z1105⟩,⟨(R u4 Z1837 4),Z5559,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u114 Z2600 114),(R Z7473 u64 64),(R u114 Z2600 114),(R u114 Z2600 114)⟩⟩,⟨⟨(R u4 Z341 4),Z3710,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1268 121),(R (R Z4917 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2013,Z6309,Z2013,Z2013⟩,⟨(R u53 Z2756 53),Z7700,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3884,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1395 32),(R (R (R Z5033 u15 15) u79 79) u124 124),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2198,(R Z6883 u64 64),Z2198,Z2198⟩,(R u57 Z2927 57)⟩,⟨⟨Z901,Z4254,Z901,Z901⟩,⟨Z1592,Z5325,Z1592,Z1592⟩,⟨(R u46 Z2362 46),Z7191,(R u46 Z2362 46),(R u46 Z2362 46)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3505,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1127,Z4614,Z1127,Z1127⟩,⟨(R u53 Z1885 53),(R Z5684 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2658,(R Z7565 u64 64),Z2658,Z2658⟩⟩,⟨⟨(R u68 Z379 68),Z3754,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1310,(R (R Z4952 u15 15) u79 79),Z1310,Z1310⟩,⟨Z2047,Z6533,Z2047,Z2047⟩,⟨(R u53 Z2807 53),Z7738,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4076 u15 15) u79 79),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R (R Z5055 u15 15) u79 79) u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2234,(R Z6958 u64 64),Z2234,Z2234⟩,(R u57 Z2950 57)⟩,⟨⟨Z958,Z4308,Z958,Z958⟩,⟨(R (R u32 Z1630 32) u64 64),Z5389,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R Z2425 u15 15),Z7262,(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3355,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1012 68),Z4374,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1777,Z5447,Z1777,Z1777⟩,⟨(R u46 Z2458 46),(R Z7397 u64 64),(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨(R u65 Z206 65),Z3591,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z1179 87),Z4668,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1957,Z5801,Z1957,Z1957⟩,⟨Z2699,Z7637,Z2699,Z2699⟩⟩,⟨⟨(R u78 Z478 78),Z3828,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1346,(R (R Z4978 u15 15) u79 79),Z1346,Z1346⟩,⟨Z2080,(R Z6712 u64 64),Z2080,Z2080⟩,⟨(R Z2883 u64 64),(R Z7807 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z4113 u15 15) u79 79),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1500,(R Z5112 u124 124),Z1500,Z1500⟩,⟨Z2275,(R Z7036 u64 64),Z2275,Z2275⟩,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3417,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1069 117),Z4472,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1815,Z5523,Z1815,Z1815⟩,⟨Z2499,Z7441,Z2499,Z2499⟩⟩,⟨⟨(R u78 Z269 78),Z3645,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1221,(R Z4728 u124 124),Z1221,Z1221⟩,⟨Z1998,Z5864,Z1998,Z1998⟩,⟨(R u53 Z2736 53),Z7675,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3866,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1378,(R (R Z5010 u15 15) u79 79),Z1378,Z1378⟩,⟨(R u42 Z2140 42),(R Z6828 u64 64),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z2906,(R Z7842 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u65 Z851 65),Z4158,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u78 Z1536 78),(R Z5169 u124 124),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R Z2344 u110 110),Z7132,(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3472,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1113,Z4540,Z1113,Z1113⟩,⟨(R u68 Z1853 68),Z5568,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u114 (R Z2607 u113 113) 114),Z7480,(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩⟩,⟨⟨(R u4 Z351 4),Z3722,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1276 121),(R (R Z4937 u15 15) u79 79),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2023,Z6453,Z2023,Z2023⟩,⟨(R u53 Z2763 53),(R Z7711 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4052 u15 15) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1406 32),(R (R Z5038 u15 15) u79 79),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2216,Z6902,Z2216,Z2216⟩,(R u121 Z2931 121)⟩,⟨⟨Z911,Z4272,Z911,Z911⟩,⟨(R u32 Z1607 32),Z5333,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2402,Z7217,Z2402,Z2402⟩,Z3243⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3530,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u87 Z1158 87),Z4622,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u117 Z1905 117),Z5692,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2662 u113 113),(R Z7577 u64 64),(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u1 Z395 1),Z3784,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1314,(R (R Z4958 u15 15) u79 79),Z1314,Z1314⟩,⟨Z2056,Z6549,Z2056,Z2056⟩,⟨(R u53 Z2818 53),(R Z7753 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z645,(R (R Z4088 u15 15) u79 79),Z645,Z645⟩,⟨Z1464,Z5081,Z1464,Z1464⟩,⟨Z2238,Z6977,Z2238,Z2238⟩,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R u4 Z973 4),Z4316,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u1 Z1663 1),Z5396,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2432,Z7275,Z2432,Z2432⟩,(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3373,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,Z4388,Z1023,Z1023⟩,⟨Z1788,Z5474,Z1788,Z1788⟩,⟨(R u46 Z2465 46),Z7418,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R u65 Z213 65),Z3613,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u32 Z1193 32),Z4672,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z1969,Z5819,Z1969,Z1969⟩,⟨(R u53 Z2721 53),(R Z7642 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3833,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1358,(R (R Z4995 u15 15) u79 79),Z1358,Z1358⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z6730 u64 64),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z2893,Z7820,Z2893,Z2893⟩⟩,⟨⟨(R u32 Z778 32),(R (R Z4118 u15 15) u79 79),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1505,Z5130,Z1505,Z1505⟩,⟨(R (R Z2292 u106 106) u124 124),Z7075,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,(R Z3073 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3424,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1090,Z4496,Z1090,Z1090⟩,⟨(R u4 Z1822 4),Z5531,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2503 u110 110),(R Z7452 u64 64),(R Z2503 u110 110),(R Z2503 u110 110)⟩⟩,⟨⟨(R Z303 u15 15),Z3683,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u57 Z1239 57),(R (R Z4906 u15 15) u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2004,Z5914,Z2004,Z2004⟩,⟨(R u117 Z2741 117),(R Z7686 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3875,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1387,(R (R Z5024 u15 15) u79 79),Z1387,Z1387⟩,⟨(R u46 (R u42 Z2149 42) 46),Z6839,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,Z2910⟩,⟨⟨Z885,Z4174,Z885,Z885⟩,⟨(R u78 Z1546 78),Z5177,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u46 (R u42 Z2349 42) 46),(R Z7144 u64 64),(R u46 (R u42 Z2349 42) 46),(R u46 (R u42 Z2349 42) 46)⟩,Z3199⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3489,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1118,Z4552,Z1118,Z1118⟩,⟨(R u68 Z1860 68),Z5583,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u114 (R Z2611 u113 113) 114),(R Z7488 u64 64),(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩⟩,⟨⟨(R u68 Z365 68),Z3732,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1282,(R (R Z4943 u15 15) u79 79),Z1282,Z1282⟩,⟨Z2027,Z6493,Z2027,Z2027⟩,⟨(R u117 Z2783 117),(R Z7722 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z599,(R (R Z4060 u15 15) u79 79),Z599,Z599⟩,⟨Z1418,(R (R Z5047 u15 15) u79 79),Z1418,Z1418⟩,⟨Z2221,(R Z6916 u64 64),Z2221,Z2221⟩,(R u121 Z2938 121)⟩,⟨⟨(R Z940 u23 23),Z4288,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u32 Z1612 32),Z5355,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2407,Z7233,Z2407,Z2407⟩,Z3247⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3563,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1163 87),Z4636,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R u117 Z1913 117),(R Z5729 u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2671,Z7588,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z421 65),Z3793,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1322,(R (R (R Z4963 u15 15) u79 79) u124 124),Z1322,Z1322⟩,⟨Z2062,(R Z6567 u64 64),Z2062,Z2062⟩,⟨(R u117 Z2835 117),(R Z7767 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4092 u15 15) u79 79),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1472,Z5090,Z1472,Z1472⟩,⟨Z2242,(R Z6991 u64 64),Z2242,Z2242⟩,(R u57 Z3000 57)⟩,⟨⟨(R u4 Z982 4),Z4338,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1698 65),Z5402,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2439,(R Z7282 u64 64),Z2439,Z2439⟩,(R (R Z3316 u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3325,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z990 4),Z4356,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1735 u50 50),Z5422,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R Z2450 u79 79),Z7332,(R Z2450 u79 79),(R Z2450 u79 79)⟩⟩,⟨⟨(R u1 Z176 1),Z3572,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 Z1169 87),Z4642,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z1928,Z5748,Z1928,Z1928⟩,⟨Z2684,(R Z7617 u64 64),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z430 65),Z3801,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1335,(R (R Z4970 u15 15) u79 79),Z1335,Z1335⟩,⟨Z2070,Z6633,Z2070,Z2070⟩,⟨(R u117 Z2846 117),Z7782,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4105 u15 15) u79 79),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1485,(R Z5099 u124 124),Z1485,Z1485⟩,⟨(R u42 Z2253 42),(R Z7021 u64 64),(R u42 Z2253 42),(R u42 Z2253 42)⟩,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3382,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1056 117),Z4406,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1797,(R Z5485 u124 124),Z1797,Z1797⟩,⟨Z2486,Z7429,Z2486,Z2486⟩⟩,⟨⟨(R Z249 u14 14),Z3620,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u32 Z1200 32),Z4704,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z1975 u110 110),Z5833,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2727 53),Z7654,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z535,Z3854,Z535,Z535⟩,⟨Z1368,(R (R Z5001 u15 15) u79 79),Z1368,Z1368⟩,⟨(R u121 Z2121 121),(R Z6747 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2898,(R Z7826 u64 64),Z2898,Z2898⟩⟩,⟨⟨Z811,Z4130,Z811,Z811⟩,⟨(R u32 Z1515 32),Z5157,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u46 Z2299 46),Z7112,(R u46 Z2299 46),(R u46 Z2299 46)⟩,(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3441,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1101,Z4510,Z1101,Z1101⟩,⟨(R u4 Z1833 4),Z5552,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7467 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u4 Z335 4),Z3692,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1254 57),(R (R Z4913 u15 15) u79 79),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2010,Z6129,Z2010,Z2010⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z7696 u64 64),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3881,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1392,(R (R Z5029 u15 15) u79 79),Z1392,Z1392⟩,⟨Z2193,(R Z6873 u64 64),Z2193,Z2193⟩,(R u57 Z2920 57)⟩,⟨⟨Z895,Z4184,Z895,Z895⟩,⟨(R u32 Z1560 32),Z5313,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u46 Z2356 46),(R Z7166 u64 64),(R u46 Z2356 46),(R u46 Z2356 46)⟩,(R Z3209 u110 110)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3500,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1124,Z4608,Z1124,Z1124⟩,⟨(R u53 Z1874 53),Z5673,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2639,(R Z7538 u64 64),Z2639,Z2639⟩⟩,⟨⟨(R u68 Z373 68),Z3743,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1300,(R (R (R Z4949 u15 15) u79 79) u124 124),Z1300,Z1300⟩,⟨Z2033,(R Z6529 u64 64),Z2033,Z2033⟩,⟨(R u117 Z2788 117),(R Z7731 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z4066 u15 15) u79 79),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5052 u15 15) u79 79),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2228,Z6941,Z2228,Z2228⟩,Z2946⟩,⟨⟨Z952,(R Z4303 u124 124),Z952,Z952⟩,⟨(R u32 Z1623 32),Z5382,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2418,Z7248,Z2418,Z2418⟩,Z3260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3351,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1006 68),Z4364,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1765,Z5430,Z1765,Z1765⟩,⟨Z2454,(R Z7369 u64 64),Z2454,Z2454⟩⟩,⟨⟨(R u1 Z186 1),Z3585,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1176 87),Z4665,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u46 Z1942 46),Z5797,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u114 Z2693 114),(R Z7626 u64 64),(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u42 Z456 42),Z3823,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1339,(R (R Z4975 u15 15) u79 79),Z1339,Z1339⟩,⟨Z2077,(R Z6688 u64 64),Z2077,Z2077⟩,⟨Z2878,(R Z7790 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R (R Z4110 u15 15) u79 79) u124 124),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1497,Z5107,Z1497,Z1497⟩,⟨Z2259,Z7028,Z2259,Z2259⟩,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3388,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z4416,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1808,(R Z5506 u124 124),Z1808,Z1808⟩,⟨Z2490,Z7437,Z2490,Z2490⟩⟩,⟨⟨(R Z254 u14 14),Z3639,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u87 Z1211 87),(R Z4722 u124 124),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z1984,Z5848,Z1984,Z1984⟩,⟨(R u53 Z2732 53),Z7670,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z544 u79 79),Z3861,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1374,(R (R Z5007 u15 15) u79 79),Z1374,Z1374⟩,⟨(R u121 Z2128 121),(R Z6792 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2903,(R Z7836 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u65 Z843 65),Z4144,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1533,Z5164,Z1533,Z1533⟩,⟨Z2334,Z7123,Z2334,Z2334⟩,(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3469,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1107,Z4528,Z1107,Z1107⟩,⟨(R u4 Z1838 4),Z5561,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u114 Z2601 114),Z7474,(R u114 Z2601 114),(R u114 Z2601 114)⟩⟩,⟨⟨(R u4 Z345 4),Z3716,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1270 121),(R (R (R Z4918 u15 15) u79 79) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2014,Z6361,Z2014,Z2014⟩,⟨(R u53 Z2757 53),Z7702,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3886,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1396,(R (R Z5034 u15 15) u79 79),Z1396,Z1396⟩,⟨Z2207,Z6886,Z2207,Z2207⟩,(R u57 Z2928 57)⟩,⟨⟨(R u114 Z903 114),Z4256,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u87 Z1594 87),Z5326,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u46 (R u42 Z2365 42) 46),Z7195,(R u46 (R u42 Z2365 42) 46),(R u46 (R u42 Z2365 42) 46)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3506,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1128,Z4616,Z1128,Z1128⟩,⟨(R u53 Z1887 53),Z5685,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2659,Z7567,Z2659,Z2659⟩⟩,⟨⟨Z387,Z3756,Z387,Z387⟩,⟨Z1311,(R (R Z4954 u15 15) u79 79),Z1311,Z1311⟩,⟨Z2052,Z6537,Z2052,Z2052⟩,⟨(R u53 Z2808 53),(R Z7740 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4078 u15 15) u79 79),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1447,(R (R Z5056 u15 15) u79 79),Z1447,Z1447⟩,⟨Z2235,Z6965,Z2235,Z2235⟩,(R u57 (R u42 Z2952 42) 57)⟩,⟨⟨(R u87 Z961 87),Z4310,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5390,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2428,(R Z7264 u64 64),Z2428,Z2428⟩,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3357,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1013 68),Z4376,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1779,Z5449,Z1779,Z1779⟩,⟨Z2459,Z7400,Z2459,Z2459⟩⟩,⟨⟨(R u65 Z207 65),Z3593,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u87 Z1180 87),Z4669,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1962,Z5809,Z1962,Z1962⟩,⟨(R u114 Z2704 114),Z7638,(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨(R Z490 u106 106),Z3829,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1347,(R (R Z4991 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2081,Z6716,Z2081,Z2081⟩,⟨(R Z2885 u64 64),(R Z7811 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z4114 u15 15) u79 79),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u32 Z1501 32),Z5113,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R Z2289 u106 106) u124 124),Z7038,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3418,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1076,Z4480,Z1076,Z1076⟩,⟨Z1816,Z5524,Z1816,Z1816⟩,⟨Z2500,(R Z7443 u64 64),Z2500,Z2500⟩⟩,⟨⟨(R u78 Z274 78),Z3647,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1224,Z4730,Z1224,Z1224⟩,⟨Z2001,(R Z5866 u124 124),Z2001,Z2001⟩,⟨(R u117 Z2737 117),(R Z7677 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3868,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1379,(R (R Z5011 u15 15) u79 79),Z1379,Z1379⟩,⟨(R u46 (R u42 Z2143 42) 46),Z6832,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨Z2907,(R Z7847 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R Z859 u113 113),Z4164,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u78 Z1543 78),Z5170,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R Z2345 u110 110),Z7134,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3158⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3473,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1114,(R Z4544 u124 124),Z1114,Z1114⟩,⟨(R u68 Z1854 68),Z5570,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u114 (R Z2608 u113 113) 114),Z7481,(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩⟩,⟨⟨(R u4 Z352 4),Z3725,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1277 121),(R (R Z4938 u15 15) u79 79),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2024,(R Z6489 u64 64),Z2024,Z2024⟩,⟨(R u117 (R u114 Z2780 114) 117),(R Z7717 u64 64),(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4057 u15 15) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1407 32),(R (R (R Z5039 u15 15) u79 79) u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2217,Z6910,Z2217,Z2217⟩,(R u121 Z2933 121)⟩,⟨⟨Z917,Z4280,Z917,Z917⟩,⟨(R u32 Z1608 32),Z5335,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2403,Z7220,Z2403,Z2403⟩,Z3244⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3531,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 Z1160 87),Z4623,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u117 Z1907 117),Z5707,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2663 u113 113),Z7578,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u1 Z398 1),Z3787,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1316,(R (R Z4959 u15 15) u79 79),Z1316,Z1316⟩,⟨Z2058,Z6557,Z2058,Z2058⟩,⟨(R u53 Z2820 53),(R Z7758 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4089 u15 15) u79 79),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1469,Z5086,Z1469,Z1469⟩,⟨Z2239,Z6979,Z2239,Z2239⟩,(R u121 Z2979 121)⟩,⟨⟨(R u4 Z976 4),Z4322,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1689 65),Z5398,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2433,(R Z7277 u64 64),Z2433,Z2433⟩,(R (R Z3313 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3375,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1032 53),Z4390,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1789,Z5476,Z1789,Z1789⟩,⟨(R u46 Z2467 46),(R Z7422 u64 64),(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R u65 Z214 65),Z3614,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1195,Z4694,Z1195,Z1195⟩,⟨(R Z1971 u110 110),Z5821,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2722 53),Z7646,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z517,Z3835,Z517,Z517⟩,⟨Z1363,(R (R Z4997 u15 15) u79 79),Z1363,Z1363⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6740,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨Z2894,Z7821,Z2894,Z2894⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z4119 u15 15) u79 79),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1507,Z5131,Z1507,Z1507⟩,⟨(R Z2293 u124 124),Z7076,(R Z2293 u124 124),(R Z2293 u124 124)⟩,(R Z3074 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3425,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1093,Z4498,Z1093,Z1093⟩,⟨(R u4 Z1825 4),Z5534,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2504 u110 110),Z7455,(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨(R u87 Z317 87),Z3684,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R u57 Z1242 57),(R (R Z4907 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2005,Z5989,Z2005,Z2005⟩,⟨(R u117 Z2744 117),(R Z7687 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3876,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1388,(R (R Z5025 u15 15) u79 79),Z1388,Z1388⟩,⟨(R u42 Z2151 42),(R Z6847 u64 64),(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z2911⟩,⟨⟨(R Z887 u50 50),Z4176,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R Z1548 u96 96),Z5185,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u46 Z2350 46),(R Z7151 u64 64),(R u46 Z2350 46),(R u46 Z2350 46)⟩,(R Z3205 u110 110)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3491,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1119,Z4592,Z1119,Z1119⟩,⟨(R u68 Z1862 68),(R Z5585 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2613,Z7506,Z2613,Z2613⟩⟩,⟨⟨(R u68 Z366 68),Z3733,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1288,(R (R Z4944 u15 15) u79 79),Z1288,Z1288⟩,⟨Z2028,Z6495,Z2028,Z2028⟩,⟨(R u117 (R u114 Z2784 114) 117),Z7724,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨Z618,(R (R Z4061 u15 15) u79 79),Z618,Z618⟩,⟨Z1422,(R (R (R Z5048 u15 15) u79 79) u124 124),Z1422,Z1422⟩,⟨Z2222,(R Z6931 u64 64),Z2222,Z2222⟩,(R u121 Z2940 121)⟩,⟨⟨Z941,Z4294,Z941,Z941⟩,⟨(R u32 Z1614 32),Z5356,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2409,(R Z7237 u64 64),Z2409,Z2409⟩,Z3256⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3564,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z1164 87),(R Z4637 u124 124),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R u117 Z1914 117),Z5730,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2672,Z7595,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z422 65),Z3794,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1325,(R (R Z4964 u15 15) u79 79),Z1325,Z1325⟩,⟨Z2064,(R Z6568 u64 64),Z2064,Z2064⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z7768 u64 64),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4094 u15 15) u79 79),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1473,Z5093,Z1473,Z1473⟩,⟨(R u42 Z2243 42),Z6992,(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u4 Z984 4),Z4342,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1700 65),Z5410,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2441,Z7285,Z2441,Z2441⟩,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3331,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z999 68),(R Z4358 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u114 Z1744 114),Z5423,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R Z2451 u79 79),Z7338,(R Z2451 u79 79),(R Z2451 u79 79)⟩⟩,⟨⟨(R u1 Z180 1),Z3574,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 Z1172 87),Z4644,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R u46 Z1935 46),Z5791,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R Z2689 u50 50),Z7620,(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨(R u65 Z431 65),Z3803,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1336,(R (R Z4971 u15 15) u79 79),Z1336,Z1336⟩,⟨Z2071,(R Z6652 u64 64),Z2071,Z2071⟩,⟨(R u117 (R u87 Z2847 87) 117),Z7784,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4107 u15 15) u79 79),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1487,Z5100,Z1487,Z1487⟩,⟨(R u42 Z2254 42),Z7024,(R u42 Z2254 42),(R u42 Z2254 42)⟩,(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3384,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1058 117),Z4408,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1799,Z5490,Z1799,Z1799⟩,⟨Z2487,Z7431,Z2487,Z2487⟩⟩,⟨⟨(R Z250 u14 14),Z3632,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u32 Z1202 32),Z4708,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z1976 u110 110),(R Z5835 u124 124),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2728 53),Z7655,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z540 u79 79),Z3858,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1370,(R (R Z5003 u15 15) u79 79),Z1370,Z1370⟩,⟨(R u121 Z2123 121),Z6781,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2899,(R Z7831 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R u1 Z814 1),Z4132,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1518,Z5158,Z1518,Z1518⟩,⟨(R u46 Z2304 46),(R Z7117 u64 64),(R u46 Z2304 46),(R u46 Z2304 46)⟩,(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3443,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1102,Z4512,Z1102,Z1102⟩,⟨(R u4 Z1834 4),Z5554,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7469,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u4 Z339 4),Z3696,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1256,(R (R Z4914 u15 15) u79 79),Z1256,Z1256⟩,⟨Z2011,Z6193,Z2011,Z2011⟩,⟨Z2753,Z7697,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z574 68),Z3882,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1393,(R (R Z5031 u15 15) u79 79),Z1393,Z1393⟩,⟨Z2194,(R Z6877 u64 64),Z2194,Z2194⟩,(R u57 Z2921 57)⟩,⟨⟨(R u114 Z897 114),Z4186,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1566,Z5319,Z1566,Z1566⟩,⟨(R u46 (R u42 Z2359 42) 46),(R Z7171 u64 64),(R u46 (R u42 Z2359 42) 46),(R u46 (R u42 Z2359 42) 46)⟩,Z3211⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3501,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1125,(R Z4609 u124 124),Z1125,Z1125⟩,⟨(R u53 Z1879 53),Z5679,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2645,Z7554,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z377 68),Z3750,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1302,(R (R Z4950 u15 15) u79 79),Z1302,Z1302⟩,⟨Z2038,(R Z6531 u64 64),Z2038,Z2038⟩,⟨(R u117 Z2789 117),(R Z7732 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4068 u15 15) u79 79),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1444 u124 124),(R (R Z5053 u15 15) u79 79),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2230,Z6943,Z2230,Z2230⟩,(R u57 Z2947 57)⟩,⟨⟨(R u87 Z954 87),Z4305,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5383,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R Z2423 u15 15),Z7254,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3261⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3352,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1008 68),Z4366,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1771,Z5443,Z1771,Z1771⟩,⟨(R u46 Z2455 46),(R Z7387 u64 64),(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨(R u1 Z192 1),Z3587,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u87 Z1177 87),Z4666,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1951,Z5798,Z1951,Z1951⟩,⟨(R u114 Z2696 114),(R Z7631 u64 64),(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨(R Z461 u14 14),Z3826,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1340,(R (R (R Z4976 u15 15) u79 79) u124 124),Z1340,Z1340⟩,⟨Z2078,(R Z6705 u64 64),Z2078,Z2078⟩,⟨(R Z2880 u64 64),(R Z7795 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R (R Z4111 u15 15) u79 79) u124 124),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1498,Z5108,Z1498,Z1498⟩,⟨Z2267,(R Z7030 u64 64),Z2267,Z2267⟩,(R u121 Z3037 121)⟩⟩,⟨⟨⟨Z35,Z3390,Z35,Z35⟩,⟨(R u117 (R u87 Z1065 87) 117),Z4418,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1813,(R Z5507 u124 124),Z1813,Z1813⟩,⟨Z2497,Z7438,Z2497,Z2497⟩⟩,⟨⟨(R u78 Z263 78),Z3641,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u87 Z1212 87),(R Z4724 u124 124),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z1986,Z5849,Z1986,Z1986⟩,⟨(R u53 Z2734 53),(R Z7672 u64 64),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R Z545 u79 79),Z3862,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1375,(R (R Z5008 u15 15) u79 79),Z1375,Z1375⟩,⟨(R Z2131 u106 106),(R Z6805 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2904,Z7840,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z845 65),Z4148,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u78 Z1534 78),Z5165,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2336,(R Z7127 u64 64),Z2336,Z2336⟩,(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3470,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1108,Z4536,Z1108,Z1108⟩,⟨(R u68 Z1848 68),Z5565,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u114 Z2602 114),Z7476,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u4 Z346 4),Z3718,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1271 121),(R (R Z4919 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2018,Z6409,Z2018,Z2018⟩,⟨(R u53 Z2761 53),(R Z7704 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3958,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1398,(R (R Z5035 u15 15) u79 79),Z1398,Z1398⟩,⟨Z2210,Z6898,Z2210,Z2210⟩,(R u57 Z2929 57)⟩,⟨⟨(R u114 Z905 114),Z4260,(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u87 Z1597 87),Z5328,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u46 (R Z2372 u14 14) 46),Z7196,(R u46 (R Z2372 u14 14) 46),(R u46 (R Z2372 u14 14) 46)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3527,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u87 Z1156 87),Z4620,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R u117 Z1900 117),Z5686,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2660 u113 113),Z7572,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u1 Z389 1),Z3757,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1312,(R (R Z4955 u15 15) u79 79),Z1312,Z1312⟩,⟨Z2053,Z6541,Z2053,Z2053⟩,⟨(R u53 Z2809 53),Z7743,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4080 u15 15) u79 79),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1453,Z5074,Z1453,Z1453⟩,⟨Z2236,(R Z6970 u64 64),Z2236,Z2236⟩,(R u57 Z2953 57)⟩,⟨⟨Z967,Z4312,Z967,Z967⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5394 u124 124),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2429,(R Z7271 u64 64),Z2429,Z2429⟩,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3359,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1015 68),Z4380,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1782,(R Z5451 u124 124),Z1782,Z1782⟩,⟨Z2461,Z7404,Z2461,Z2461⟩⟩,⟨⟨(R u65 Z208 65),Z3594,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u87 Z1181 87),Z4670,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1963,Z5812,Z1963,Z1963⟩,⟨(R u114 Z2705 114),Z7640,(R u114 Z2705 114),(R u114 Z2705 114)⟩⟩,⟨⟨Z493,Z3830,Z493,Z493⟩,⟨Z1349,(R (R Z4993 u15 15) u79 79),Z1349,Z1349⟩,⟨Z2082,Z6719,Z2082,Z2082⟩,⟨Z2890,(R Z7816 u64 64),Z2890,Z2890⟩⟩,⟨⟨Z758,(R (R Z4115 u15 15) u79 79),Z758,Z758⟩,⟨(R u32 Z1502 32),Z5114,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2290 u106 106),Z7042,(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3420,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1087,Z4484,Z1087,Z1087⟩,⟨Z1817,Z5525,Z1817,Z1817⟩,⟨(R Z2501 u110 110),Z7448,(R Z2501 u110 110),(R Z2501 u110 110)⟩⟩,⟨⟨Z277,Z3649,Z277,Z277⟩,⟨(R Z1234 u96 96),Z4732,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2002,Z5868,Z2002,Z2002⟩,⟨(R u117 Z2739 117),Z7679,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3873,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1381,(R (R Z5021 u15 15) u79 79),Z1381,Z1381⟩,⟨(R u42 Z2145 42),Z6837,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z2908,(R Z7848 u64 64),Z2908,Z2908⟩⟩,⟨⟨Z864,Z4170,Z864,Z864⟩,⟨Z1544,Z5171,Z1544,Z1544⟩,⟨(R Z2346 u110 110),(R Z7136 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3475,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1116,Z4546,Z1116,Z1116⟩,⟨(R u68 Z1857 68),Z5571,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u114 (R Z2609 u113 113) 114),(R Z7482 u64 64),(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨(R u4 Z353 4),Z3727,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1279 121),(R (R Z4940 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2025,(R Z6491 u64 64),Z2025,Z2025⟩,⟨(R u117 Z2781 117),Z7718,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4058 u15 15) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1412 32),(R (R Z5040 u15 15) u79 79),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2219,Z6912,Z2219,Z2219⟩,(R u121 Z2934 121)⟩,⟨⟨Z926,Z4282,Z926,Z926⟩,⟨(R u32 Z1609 32),Z5338,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2404,(R Z7226 u64 64),Z2404,Z2404⟩,Z3245⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3550,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1161 87),Z4624,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u117 Z1909 117),Z5718,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2665 u113 113),Z7586,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u65 Z415 65),Z3789,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1317,(R (R Z4961 u15 15) u79 79),Z1317,Z1317⟩,⟨Z2059,Z6561,Z2059,Z2059⟩,⟨(R u117 Z2833 117),Z7760,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4090 u15 15) u79 79),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1470,Z5087,Z1470,Z1470⟩,⟨Z2240,(R Z6981 u64 64),Z2240,Z2240⟩,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R u4 Z978 4),Z4324,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1692 65),Z5399,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2435,Z7278,Z2435,Z2435⟩,(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3376,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1041 53),Z4392,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1790,Z5479,Z1790,Z1790⟩,⟨(R u46 Z2469 46),Z7423,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u65 Z218 65),Z3615,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u32 Z1196 32),Z4695,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z1972 u110 110),Z5822,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2723 53),Z7647,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z518 u15 15),Z3837,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1364,(R (R Z4998 u15 15) u79 79),Z1364,Z1364⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6742,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨Z2895,(R Z7822 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z4120 u15 15) u79 79),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1509,(R Z5135 u124 124),Z1509,Z1509⟩,⟨(R (R Z2294 u106 106) u124 124),Z7079,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,(R Z3075 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3427,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1097,(R Z4504 u124 124),Z1097,Z1097⟩,⟨(R u4 Z1827 4),Z5535,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2505,Z7456,Z2505,Z2505⟩⟩,⟨⟨(R u87 Z323 87),Z3689,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R u57 Z1248 57),(R (R Z4909 u15 15) u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2007,(R Z6025 u64 64),Z2007,Z2007⟩,⟨(R u117 Z2745 117),Z7688,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3877,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1389,(R (R (R Z5026 u15 15) u79 79) u124 124),Z1389,Z1389⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z6855 u64 64),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,(R u57 Z2914 57)⟩,⟨⟨(R Z888 u50 50),(R Z4180 u124 124),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨Z1553,Z5186,Z1553,Z1553⟩,⟨(R u46 Z2351 46),Z7155,(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3206⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3493,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1120,Z4594,Z1120,Z1120⟩,⟨(R u68 Z1863 68),Z5586,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2623,(R Z7511 u64 64),Z2623,Z2623⟩⟩,⟨⟨(R u68 Z367 68),Z3735,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1291,(R (R Z4945 u15 15) u79 79),Z1291,Z1291⟩,⟨Z2029,Z6497,Z2029,Z2029⟩,⟨(R u117 (R u114 Z2785 114) 117),Z7725,(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨Z619,(R (R Z4062 u15 15) u79 79),Z619,Z619⟩,⟨Z1423,(R (R Z5049 u15 15) u79 79),Z1423,Z1423⟩,⟨Z2223,Z6934,Z2223,Z2223⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z942 u23 23),Z4296,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u32 Z1617 32),Z5362,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2412,Z7238,Z2412,Z2412⟩,Z3257⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3566,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z1165 87),(R Z4638 u124 124),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R u117 Z1917 117),Z5736,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2674,(R Z7596 u64 64),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z424 65),Z3797,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1326,(R (R Z4965 u15 15) u79 79),Z1326,Z1326⟩,⟨Z2065,Z6581,Z2065,Z2065⟩,⟨(R u117 Z2843 117),(R Z7775 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4096 u15 15) u79 79),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1475,Z5094,Z1475,Z1475⟩,⟨(R u42 Z2245 42),(R Z7000 u64 64),(R u42 Z2245 42),(R u42 Z2245 42)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u4 Z986 4),Z4344,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u65 Z1703 65),(R Z5415 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2444,(R Z7286 u64 64),Z2444,Z2444⟩,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3339,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1002 68),(R Z4360 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u114 Z1750 114),Z5424,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R Z2452 u79 79),(R Z7342 u64 64),(R Z2452 u79 79),(R Z2452 u79 79)⟩⟩,⟨⟨(R u1 Z181 1),Z3575,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u87 Z1174 87),Z4646,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z1937,(R Z5793 u124 124),Z1937,Z1937⟩,⟨(R Z2690 u50 50),(R Z7622 u64 64),(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨Z436,Z3805,Z436,Z436⟩,⟨Z1337,(R (R Z4972 u15 15) u79 79),Z1337,Z1337⟩,⟨Z2073,Z6677,Z2073,Z2073⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z7786 u64 64),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4108 u15 15) u79 79),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1495,Z5103,Z1495,Z1495⟩,⟨(R u42 Z2256 42),Z7025,(R u42 Z2256 42),(R u42 Z2256 42)⟩,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3385,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1059 117),(R Z4412 u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1802,Z5492,Z1802,Z1802⟩,⟨Z2488,(R Z7433 u64 64),Z2488,Z2488⟩⟩,⟨⟨Z251,Z3633,Z251,Z251⟩,⟨(R Z1205 u23 23),Z4714,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z1977,Z5837,Z1977,Z1977⟩,⟨(R u53 Z2729 53),(R Z7659 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z541 u79 79),Z3859,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1372,(R (R Z5004 u15 15) u79 79),Z1372,Z1372⟩,⟨(R u121 Z2125 121),Z6782,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2901,(R Z7832 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u1 Z825 1),Z4136,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1531,(R Z5162 u124 124),Z1531,Z1531⟩,⟨Z2321,Z7119,Z2321,Z2321⟩,(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3445,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1104,Z4520,Z1104,Z1104⟩,⟨(R u4 Z1836 4),Z5558,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u114 Z2598 114),Z7471,(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R u4 Z340 4),Z3708,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1265 121),(R (R Z4916 u15 15) u79 79),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2012,Z6253,Z2012,Z2012⟩,⟨(R u53 Z2755 53),Z7699,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3883,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1394,(R (R Z5032 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2196,(R Z6882 u64 64),Z2196,Z2196⟩,(R u57 Z2922 57)⟩,⟨⟨(R u114 Z899 114),Z4188,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u87 Z1590 87),Z5320,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u46 (R u42 Z2360 42) 46),(R Z7172 u64 64),(R u46 (R u42 Z2360 42) 46),(R u46 (R u42 Z2360 42) 46)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3503,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1126,(R Z4612 u124 124),Z1126,Z1126⟩,⟨(R u53 Z1883 53),Z5680,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2649,(R Z7556 u64 64),Z2649,Z2649⟩⟩,⟨⟨(R u68 Z378 68),Z3753,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1305,(R (R Z4951 u15 15) u79 79),Z1305,Z1305⟩,⟨Z2044,(R Z6532 u64 64),Z2044,Z2044⟩,⟨Z2806,Z7736,Z2806,Z2806⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4074 u15 15) u79 79),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R (R Z5054 u15 15) u79 79) u124 124),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2233,(R Z6945 u64 64),Z2233,Z2233⟩,(R u57 (R u42 Z2949 42) 57)⟩,⟨⟨(R u87 Z956 87),Z4306,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5388,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R Z2424 u15 15),(R Z7256 u64 64),(R Z2424 u15 15),(R Z2424 u15 15)⟩,Z3263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3353,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1010 68),Z4368,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1776,Z5446,Z1776,Z1776⟩,⟨(R u46 Z2456 46),(R Z7391 u64 64),(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨(R u65 Z202 65),Z3589,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z1178 87),Z4667,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1954,Z5800,Z1954,Z1954⟩,⟨Z2698,Z7634,Z2698,Z2698⟩⟩,⟨⟨(R u78 Z472 78),Z3827,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1341,(R (R Z4977 u15 15) u79 79),Z1341,Z1341⟩,⟨Z2079,(R Z6708 u64 64),Z2079,Z2079⟩,⟨(R Z2881 u64 64),(R Z7802 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R (R Z4112 u15 15) u79 79) u124 124),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1499,Z5110,Z1499,Z1499⟩,⟨Z2273,(R Z7035 u64 64),Z2273,Z2273⟩,(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3413,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1067 117),Z4420,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1814,Z5521,Z1814,Z1814⟩,⟨Z2498,Z7439,Z2498,Z2498⟩⟩,⟨⟨(R u78 Z268 78),Z3642,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u87 Z1215 87),(R Z4726 u124 124),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z1995,Z5852,Z1995,Z1995⟩,⟨(R u53 Z2735 53),Z7673,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z546,Z3864,Z546,Z546⟩,⟨Z1377,(R (R (R Z5009 u15 15) u79 79) u124 124),Z1377,Z1377⟩,⟨(R u46 (R u42 Z2137 42) 46),Z6823,(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨Z2905,(R Z7841 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u65 Z849 65),Z4156,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1535,Z5167,Z1535,Z1535⟩,⟨(R Z2342 u110 110),Z7129,(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3471,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1110,Z4538,Z1110,Z1110⟩,⟨(R u68 Z1851 68),Z5567,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u114 Z2606 114),(R Z7478 u64 64),(R u114 Z2606 114),(R u114 Z2606 114)⟩⟩,⟨⟨(R u4 Z347 4),Z3719,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1274 121),(R (R Z4920 u15 15) u79 79),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2021,(R Z6448 u64 64),Z2021,Z2021⟩,⟨(R u53 Z2762 53),Z7707,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3966,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1401 32),(R (R Z5037 u15 15) u79 79),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2212,(R Z6900 u64 64),Z2212,Z2212⟩,(R u121 Z2930 121)⟩,⟨⟨(R u114 Z908 114),Z4268,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5332,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2401,(R Z7201 u64 64),Z2401,Z2401⟩,Z3237⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3528,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u87 Z1157 87),Z4621,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u117 Z1903 117),Z5691,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2661 u113 113),Z7576,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u1 Z392 1),Z3763,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1313,(R (R Z4957 u15 15) u79 79),Z1313,Z1313⟩,⟨Z2055,Z6545,Z2055,Z2055⟩,⟨(R u53 Z2817 53),(R Z7747 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z644,(R (R Z4086 u15 15) u79 79),Z644,Z644⟩,⟨Z1459,Z5080,Z1459,Z1459⟩,⟨Z2237,Z6976,Z2237,Z2237⟩,(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨Z970,Z4314,Z970,Z970⟩,⟨Z1659,Z5395,Z1659,Z1659⟩,⟨Z2430,Z7273,Z2430,Z2430⟩,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3372,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1016 68),Z4386,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1787,Z5456,Z1787,Z1787⟩,⟨Z2463,(R Z7410 u64 64),Z2463,Z2463⟩⟩,⟨⟨(R u65 Z212 65),Z3596,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1182,Z4671,Z1182,Z1182⟩,⟨Z1966,Z5816,Z1966,Z1966⟩,⟨(R Z2717 u124 124),Z7641,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R Z514 u15 15),Z3832,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1353,(R (R Z4994 u15 15) u79 79),Z1353,Z1353⟩,⟨Z2083,Z6725,Z2083,Z2083⟩,⟨Z2892,(R Z7817 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u32 Z777 32),(R (R Z4116 u15 15) u79 79),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u32 Z1504 32),Z5129,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2291 u106 106) u124 124),Z7071,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3072⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3422,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1088,Z4488,Z1088,Z1088⟩,⟨Z1818,Z5527,Z1818,Z1818⟩,⟨(R Z2502 u110 110),Z7450,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3651,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨Z1235,(R (R Z4905 u15 15) u79 79),Z1235,Z1235⟩,⟨Z2003,Z5871,Z2003,Z2003⟩,⟨(R u117 Z2740 117),(R Z7681 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3874,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1384,(R (R Z5022 u15 15) u79 79),Z1384,Z1384⟩,⟨(R u46 (R u42 Z2147 42) 46),(R Z6838 u64 64),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨Z2909,(R Z7852 u64 64),Z2909,Z2909⟩⟩,⟨⟨Z875,Z4172,Z875,Z875⟩,⟨(R u78 Z1545 78),Z5176,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2347,Z7142,Z2347,Z2347⟩,Z3197⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3488,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1117,Z4548,Z1117,Z1117⟩,⟨(R u68 Z1859 68),Z5580,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u114 (R Z2610 u113 113) 114),(R Z7487 u64 64),(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩⟩,⟨⟨(R u68 Z361 68),Z3729,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1280 121),(R (R Z4941 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2026,(R Z6492 u64 64),Z2026,Z2026⟩,⟨(R u117 Z2782 117),Z7720,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4059 u15 15) u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1413 32),(R (R Z5041 u15 15) u79 79),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2220,Z6914,Z2220,Z2220⟩,(R u121 Z2937 121)⟩,⟨⟨(R Z938 u23 23),Z4284,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u32 Z1611 32),Z5339,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2406,Z7232,Z2406,Z2406⟩,Z3246⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3559,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1162 87),Z4632,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R u117 Z1911 117),Z5723,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2666,(R Z7587 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z418 65),Z3791,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1320,(R (R Z4962 u15 15) u79 79),Z1320,Z1320⟩,⟨Z2061,(R Z6565 u64 64),Z2061,Z2061⟩,⟨(R u117 Z2834 117),(R Z7762 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4091 u15 15) u79 79),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1471,Z5088,Z1471,Z1471⟩,⟨Z2241,Z6986,Z2241,Z2241⟩,Z2999⟩,⟨⟨(R u4 Z980 4),Z4328,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u65 Z1694 65),Z5401,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2438,Z7280,Z2438,Z2438⟩,(R (R Z3315 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3378,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1043 53),Z4394,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1791,Z5481,Z1791,Z1791⟩,⟨Z2472,Z7424,Z2472,Z2472⟩⟩,⟨⟨(R u65 Z219 65),Z3616,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1197 32),(R Z4700 u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1973,(R Z5829 u124 124),Z1973,Z1973⟩,⟨(R u53 Z2725 53),Z7649,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z519 u15 15),Z3839,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1366,(R (R (R Z4999 u15 15) u79 79) u124 124),Z1366,Z1366⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6743,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨Z2896,Z7824,Z2896,Z2896⟩⟩,⟨⟨(R u78 Z799 78),Z4126,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u32 Z1511 32),Z5137,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2295,(R Z7081 u64 64),Z2295,Z2295⟩,(R Z3077 u64 64)⟩⟩,⟨⟨⟨Z88,Z3428,Z88,Z88⟩,⟨Z1098,Z4506,Z1098,Z1098⟩,⟨(R u4 Z1828 4),Z5541,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2506 u110 110),Z7458,(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨(R Z329 u79 79),Z3690,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u57 Z1250 57),(R (R Z4910 u15 15) u79 79),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2008,Z6061,Z2008,Z2008⟩,⟨(R u117 Z2749 117),Z7692,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3879,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1390,(R (R Z5027 u15 15) u79 79),Z1390,Z1390⟩,⟨(R u42 Z2160 42),(R Z6862 u64 64),(R u42 Z2160 42),(R u42 Z2160 42)⟩,(R u57 Z2917 57)⟩,⟨⟨Z892,Z4181,Z892,Z892⟩,⟨(R u32 Z1554 32),(R Z5191 u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u46 (R u42 Z2353 42) 46),Z7160,(R u46 (R u42 Z2353 42) 46),(R u46 (R u42 Z2353 42) 46)⟩,(R Z3207 u110 110)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3495,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1122,Z4596,Z1122,Z1122⟩,⟨(R u68 Z1864 68),(R Z5660 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2634,(R Z7521 u64 64),Z2634,Z2634⟩⟩,⟨⟨(R u68 Z371 68),Z3737,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1296,(R (R Z4947 u15 15) u79 79),Z1296,Z1296⟩,⟨Z2030,Z6513,Z2030,Z2030⟩,⟨(R u117 (R u114 Z2786 114) 117),(R Z7726 u64 64),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4063 u15 15) u79 79),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1441 u96 96),(R (R Z5050 u15 15) u79 79),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2224,Z6935,Z2224,Z2224⟩,(R u121 Z2944 121)⟩,⟨⟨(R u87 Z944 87),Z4298,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R u32 Z1618 32),Z5366,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2413,Z7243,Z2413,Z2413⟩,Z3258⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3568,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u87 Z1166 87),(R Z4639 u124 124),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z1919,Z5737,Z1919,Z1919⟩,⟨Z2675,Z7602,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z427 65),Z3799,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1328,(R (R Z4967 u15 15) u79 79),Z1328,Z1328⟩,⟨Z2066,(R Z6597 u64 64),Z2066,Z2066⟩,⟨(R u117 Z2844 117),Z7779,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4101 u15 15) u79 79),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1476,Z5095,Z1476,Z1476⟩,⟨(R u42 Z2246 42),(R Z7008 u64 64),(R u42 Z2246 42),(R u42 Z2246 42)⟩,(R u57 Z3003 57)⟩,⟨⟨(R u4 Z987 4),Z4352,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1706 u113 113),(R Z5416 u124 124),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2448,(R Z7291 u64 64),Z2448,Z2448⟩,Z3319⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34798 ok34798)
