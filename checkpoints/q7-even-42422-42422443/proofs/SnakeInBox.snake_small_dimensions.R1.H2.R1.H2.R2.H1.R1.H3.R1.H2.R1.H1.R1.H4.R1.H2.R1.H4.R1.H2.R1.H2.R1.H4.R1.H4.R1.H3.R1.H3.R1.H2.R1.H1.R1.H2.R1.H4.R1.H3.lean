import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s39813 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 2089207) (lf 8560226107782356140102) (lf 90117)) (node (lf 10625756950164884619280) (lf 1080958476085460997) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 9224227824150620029098) (lf 125358016593996) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510256205) (lf 1022435876628267088) (lf 6510256205) (lf 6510256205))) (node (node (lf 9887652990688889487364) (lf 141304359002353) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7046832169) (lf 1135039055815114757) (lf 7046832169) (lf 7046832169)) (node (lf 112713432342723) (lf 1080987063388209236) (lf 112713432342723) (lf 112713432342723)) (node (lf 1153045214564843680) (lf 7010483402019495477262) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 1237015) (lf 3457327) (lf 1237015) (lf 1237015)) (node (lf 97318524510351) (lf 100067101294636) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323589) (lf 140752723230734) (lf 130306155323589) (lf 130306155323589)) (node (lf 614443) (lf 8191291199919214952470) (lf 614443) (lf 614443))) (node (node (lf 12684894363) (lf 3490145) (lf 12684894363) (lf 12684894363)) (node (lf 103916265447589) (lf 918833285667848244) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 1022420480646676518) (lf 1761367) (lf 1761367)) (node (lf 141303419363537) (lf 7674638259462424887334) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 1335443) (lf 17248985273) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 12482723845) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12685058221) (lf 131955757547606) (lf 12685058221) (lf 12685058221)) (node (lf 12913153249393756520478) (lf 140753059471464) (lf 12913153249393756520478) (lf 12913153249393756520478))) (node (node (lf 9961448974183116652550) (lf 3178761) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3959808043) (lf 9371765731446508404766) (lf 3959808043) (lf 3959808043)) (node (lf 15503777987) (lf 9372081014206750490710) (lf 15503777987) (lf 15503777987)) (node (lf 130307766132901) (lf 7674701296663068655630) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 6715326495144419672198) (lf 3277113) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1450033) (lf 981879282807242796) (lf 1450033) (lf 1450033)) (node (lf 14966939847) (lf 1130525562327777302) (lf 14966939847) (lf 14966939847)) (node (lf 9224444023323630321834) (lf 1153024869035114522) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 52229017165847) (lf 3342697) (lf 52229017165847) (lf 52229017165847)) (node (lf 105015777091763) (lf 123157516910646) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311441649815) (lf 1022425978875985968) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445818464107209818288) (lf 1153030368069730352) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 139271) (lf 1007707) (lf 139271) (lf 139271)) (node (lf 1026919682362613922) (lf 15435874309) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 105015911309487) (lf 138553766936676) (lf 105015911309487) (lf 105015911309487)) (node (lf 14967070879) (lf 1153018271025725452) (lf 14967070879) (lf 14967070879))) (node (node (lf 2214731789) (lf 3326223) (lf 2214731789) (lf 2214731789)) (node (lf 90673421238059478307651620) (lf 7896125284738862252062) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027399367) (lf 1022399588180606988) (lf 14027399367) (lf 14027399367)) (node (lf 9076870068535266394278) (lf 8191048005539336503318) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1319065) (lf 3211591) (lf 1319065) (lf 1319065)) (node (lf 1080961229026328744) (lf 8043600166933097791534) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 101553901350691461164236816) (lf 1022407286104293408) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 15906676941) (lf 6936804522011184791584) (lf 15906676941) (lf 15906676941))) (node (node (lf 88521357615255) (lf 3539315) (lf 88521357615255) (lf 88521357615255)) (node (lf 9076626847213796245654) (lf 9371954895824997842998) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348761) (lf 1022421581634715708) (lf 53332287348761) (lf 53332287348761)) (node (lf 2007219) (lf 7674701321951836094524) (lf 2007219) (lf 2007219)))) (node (node (node (lf 900812294652559494) (lf 14093884496544902529086) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 127005875298467) (lf 119855827861588) (lf 127005875298467) (lf 127005875298467)) (node (lf 4765294659) (lf 8412697194487219961932) (lf 4765294659) (lf 4765294659)) (node (lf 6510223393) (lf 7231799294908138962958) (lf 6510223393) (lf 6510223393))) (node (node (lf 7674638256168252850316) (lf 3277089) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 130304812884133) (lf 9298140884738121613342) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698520779) (lf 140754333827084) (lf 14698520779) (lf 14698520779)) (node (lf 15638257833) (lf 8191147084731138834454) (lf 15638257833) (lf 15638257833))) (node (node (lf 10671579275) (lf 3178841) (lf 10671579275) (lf 10671579275)) (node (lf 12282388643) (lf 1026916379263664174) (lf 12282388643) (lf 12282388643)) (node (lf 132506252353681) (lf 1022408385884373028) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194287) (lf 1153035864554209312) (lf 16175194287) (lf 16175194287))) (node (node (lf 105014031999119) (lf 3506559) (lf 105014031999119) (lf 105014031999119)) (node (lf 12416622745) (lf 8043744288718243676218) (lf 12416622745) (lf 12416622745)) (node (lf 52232909840411) (lf 140750239850558) (lf 52232909840411) (lf 52232909840411)) (node (lf 7852564565) (lf 8191237178713918963774) (lf 7852564565) (lf 7852564565))))) (node (node (node (node (lf 548871) (lf 17114783975) (lf 1153043564893814872) (lf 548871)) (node (lf 15100813471) (lf 11678048302) (lf 15100813471) (lf 15100813471)) (node (lf 9224227823600260169882) (lf 139651667968076) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1567305452923551820) (lf 1044959922079203408) (lf 1567305452923551820) (lf 1567305452923551820))) (node (node (lf 9887797121270329483268) (lf 17249050865) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12416524455) (lf 8043555122140730982430) (lf 12416524455) (lf 12416524455)) (node (lf 1026932878649893058) (lf 8855419057754612645974) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 843875) (lf 8560009904213916385294) (lf 843875) (lf 843875))) (node (node (lf 84022336846697872777953286) (lf 3260721) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015240155279) (lf 11543412780) (lf 105015240155279) (lf 105015240155279)) (node (lf 936861435992506508) (lf 1022407285433204758) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056429) (lf 1153043560464629782) (lf 2056429) (lf 2056429))) (node (node (lf 1319053) (lf 3424613) (lf 1319053) (lf 1319053)) (node (lf 16443187381) (lf 8486529193584326639668) (lf 16443187381) (lf 16443187381)) (node (lf 52232641470535) (lf 1022424878693253158) (lf 52232641470535) (lf 52232641470535)) (node (lf 132507057856721) (lf 1153022670817132582) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 106501) (lf 17248886969) (lf 106501) (lf 106501)) (node (lf 88253503491431971867082756) (lf 688133) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1135011022429913260) (lf 125358956118106) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 140202833862875) (lf 7674485122781442850828) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 10671497359) (lf 3293449) (lf 10671497359) (lf 10671497359)) (node (lf 11611234443) (lf 9371783745845017919518) (lf 11611234443) (lf 11611234443)) (node (lf 1646665) (lf 9298167939321234718810) (lf 1646665) (lf 1646665)) (node (lf 8707908163813707907236) (lf 1153029266276384782) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 7896026205551422750854) (lf 3440955) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11215841098488869093392) (lf 9371909854331165917228) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16040648847) (lf 1022405086678351898) (lf 16040648847) (lf 16040648847)) (node (lf 7584194637) (lf 8560289133987883630618) (lf 7584194637) (lf 7584194637))) (node (node (lf 17044242358287) (lf 3539307) (lf 17044242358287) (lf 17044242358287)) (node (lf 105015777091735) (lf 138550679928886) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976533143) (lf 1130525564072607792) (lf 122609976533143) (lf 122609976533143)) (node (lf 958547) (lf 8191327243009885143088) (lf 958547) (lf 958547)))) (node (node (node (lf 598041) (lf 2056411) (lf 598041) (lf 598041)) (node (lf 30239724199971) (lf 16912449541) (lf 30239724199971) (lf 30239724199971)) (node (lf 140200551866543) (lf 139653412798566) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202699579551) (lf 7969849200743446724620) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 5436088337) (lf 3277079) (lf 5436088337) (lf 5436088337)) (node (lf 97318390292645) (lf 9371864810638310735902) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564270277) (lf 1022408384273760268) (lf 14564270277) (lf 14564270277)) (node (lf 1908841) (lf 6936696430122569564182) (lf 1908841) (lf 1908841))) (node (node (lf 14563942553) (lf 3342663) (lf 14563942553) (lf 14563942553)) (node (lf 1466419) (lf 8043618181331607306286) (lf 1466419) (lf 1466419)) (node (lf 14027432081) (lf 1022420480244023328) (lf 14027432081) (lf 14027432081)) (node (lf 15906480301) (lf 7969840204539308245024) (lf 15906480301) (lf 15906480301))) (node (node (lf 88521357582479) (lf 3219847) (lf 88521357582479) (lf 88521357582479)) (node (lf 31339772813353) (lf 12482936890) (lf 31339772813353) (lf 31339772813353)) (node (lf 12691792317210304249880) (lf 1022435875286089788) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2023603) (lf 1153029269363392572) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1812062219) (lf 141304358953183) (lf 1812062219) (lf 1812062219)) (node (lf 8486322021408760414342) (lf 1008926172358901850) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13624713411) (lf 8412724216084984234060) (lf 13624713411) (lf 13624713411)) (node (lf 141302345490649) (lf 8559964868217642598414) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1269907) (lf 3195173) (lf 1269907) (lf 1269907)) (node (lf 8707709976289488486564) (lf 9298167906335885885470) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663115) (lf 1022407284896333838) (lf 1663115) (lf 1663115)) (node (lf 15638241481) (lf 8560117995003019984918) (lf 15638241481) (lf 15638241481))) (node (node (lf 14698111123) (lf 3342681) (lf 14698111123) (lf 14698111123)) (node (lf 6863008549520194945170) (lf 9298140893534214635566) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107603027) (lf 1022421580024102948) (lf 6107603027) (lf 6107603027)) (node (lf 2089199) (lf 1153043561135718432) (lf 2089199) (lf 2089199))) (node (node (lf 7010483411371519295630) (lf 10603446277) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 94905178124558541550665770) (lf 9371909862027747311674) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610245001371) (lf 1130517868833275972) (lf 122610245001371) (lf 122610245001371)) (node (lf 2007269) (lf 8191327250706466537534) (lf 2007269) (lf 2007269))))) (node (node (node (node (lf 548883) (lf 16577781943) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 1144009971924451374) (lf 1335331) (lf 1335331)) (node (lf 68723570860077) (lf 15301640276) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690034719) (lf 1022439175700070488) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 13758472331) (lf 3162371) (lf 13758472331) (lf 13758472331)) (node (lf 15637749925) (lf 95668115193886) (lf 15637749925) (lf 15637749925)) (node (lf 1630279) (lf 8855446079352376918102) (lf 1630279) (lf 1630279)) (node (lf 1892579) (lf 7010555459613533536270) (lf 1892579) (lf 1892579))) (node (node (lf 118207768879251) (lf 3424565) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015105872015) (lf 125355869110316) (lf 105015105872015) (lf 105015105872015)) (node (lf 1062963875027648652) (lf 1022420479572934678) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056431) (lf 7231844337501482516506) (lf 2056431) (lf 2056431))) (node (node (lf 103364831690892) (lf 3359079) (lf 103364831690892) (lf 103364831690892)) (node (lf 34638441930791) (lf 8043618185729653817398) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511432038389123694614) (lf 1022435873809694758) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507057660081) (lf 1153022671488221232) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 122887) (lf 1153056760913526968) (lf 122887) (lf 122887)) (node (lf 125905424130211) (lf 14630469637) (lf 125905424130211) (lf 125905424130211)) (node (lf 69823216705591) (lf 139652607492186) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025162911) (lf 7231844329804901122060) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 11745222795) (lf 3244301) (lf 11745222795) (lf 11745222795)) (node (lf 12550758563) (lf 119857371365406) (lf 12550758563) (lf 12550758563)) (node (lf 7047028807) (lf 8486529217773582450784) (lf 7047028807) (lf 7047028807)) (node (lf 57731273252903) (lf 1153043559927758862) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5972893719) (lf 3350935) (lf 5972893719) (lf 5972893719)) (node (lf 97318524526761) (lf 9298167914032467279916) (lf 97318524526761) (lf 97318524526761)) (node (lf 1071971074081079438) (lf 1022421579353014298) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7315693613) (lf 6936723457217891975200) (lf 7315693613) (lf 7315693613))) (node (node (lf 52228882915343) (lf 3441009) (lf 52228882915343) (lf 52228882915343)) (node (lf 105015642841239) (lf 8486421108292781178934) (lf 105015642841239) (lf 105015642841239)) (node (lf 8191327264458147414166) (lf 1022420481854636088) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974899) (lf 7010609525898806263864) (lf 974899) (lf 974899)))) (node (node (node (lf 1384583) (lf 141304224653501) (lf 1384583) (lf 1384583)) (node (lf 88859811120682653817520134) (lf 17046683655) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200551833759) (lf 963882476215369804) (lf 140200551833759) (lf 140200551833759)) (node (lf 6510338137) (lf 1153035863212032012) (lf 6510338137) (lf 6510338137))) (node (node (lf 11879456911) (lf 3195163) (lf 11879456911) (lf 11879456911)) (node (lf 95119232770189) (lf 8043744273325080887326) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638143177) (lf 1022421578413490188) (lf 15638143177) (lf 15638143177)) (node (lf 62129454243881) (lf 8191075027137100775446) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 50031738740763) (lf 3244369) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691405347) (lf 117659421818926) (lf 3691405347) (lf 3691405347)) (node (lf 15101206673) (lf 1022431475360464928) (lf 15101206673) (lf 15101206673)) (node (lf 8523751535) (lf 7969849211738563002400) (lf 8523751535) (lf 8523751535))) (node (node (lf 122606352326799) (lf 3441021) (lf 122606352326799) (lf 122606352326799)) (node (lf 11511025036863824265240) (lf 125356808634426) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14564384921) (lf 140752723607612) (lf 14564384921) (lf 14564384921)) (node (lf 1859795) (lf 7969930291925018607676) (lf 1859795) (lf 1859795)))) (node (node (node (lf 13624254603) (lf 141304358756543) (lf 13624254603) (lf 13624254603)) (node (lf 2751782949) (lf 1035951068658057312) (lf 2751782949) (lf 2751782949)) (node (lf 8338874188302428700867) (lf 9298185946023162839116) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 141302345490593) (lf 7010456380421731205134) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 12013723795) (lf 3227943) (lf 12013723795) (lf 12013723795)) (node (lf 8707709976289488437388) (lf 9371981904228622581790) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5167996997) (lf 1022420479036063758) (lf 5167996997) (lf 5167996997)) (node (lf 8855486620552901755048) (lf 8191201127926667378710) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 102815008776339) (lf 3539291) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363716799950966136882) (lf 12080283700) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14430134467) (lf 1130517866685792292) (lf 14430134467) (lf 14430134467)) (node (lf 62129856913457) (lf 8560081973902582349860) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 8191210140627843072142) (lf 1035914784774340638) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 94905178124557991190806554) (lf 9371954898024021098554) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1126020317460381850) (lf 140752723673156) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 16443547829) (lf 7674737355146901635140) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 1597575) (lf 17249001657) (lf 1597575) (lf 1597575)) (node (lf 11476967587) (lf 1144013269854748677) (lf 11476967587) (lf 11476967587)) (node (lf 139100906021045) (lf 17046683732) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364451415) (lf 140754334449752) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 918828891648401546) (lf 3293443) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8560118009301034123428) (lf 6863008537417445982238) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12027736550504451858438) (lf 9298185951520720978006) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 57731139018789) (lf 1153022669206519822) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 100615985488019) (lf 3424567) (lf 100615985488019) (lf 100615985488019)) (node (lf 8781442908838841073806) (lf 139649520484396) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027382927) (lf 1022431474689376278) (lf 14027382927) (lf 14027382927)) (node (lf 1859755) (lf 6936768489915630878746) (lf 1859755) (lf 1859755))) (node (node (lf 34636831121435) (lf 3178857) (lf 34636831121435) (lf 34636831121435)) (node (lf 34638307581975) (lf 112162400469046) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110881991) (lf 140754334040102) (lf 122610110881991) (lf 122610110881991)) (node (lf 141303419117745) (lf 8191210149419573297200) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 1171591) (lf 1153055660596461752) (lf 1171591) (lf 1171591)) (node (lf 125906229469349) (lf 15033171975) (lf 125906229469349) (lf 125906229469349)) (node (lf 34638307647519) (lf 138553498501216) (lf 34638307647519) (lf 34638307647519)) (node (lf 14967070935) (lf 1153011673955860492) (lf 14967070935) (lf 14967070935))) (node (node (lf 1140973581) (lf 3162383) (lf 1140973581) (lf 1140973581)) (node (lf 33538393350181) (lf 131951999451166) (lf 33538393350181) (lf 33538393350181)) (node (lf 5973352521) (lf 9372081019704308629600) (lf 5973352521) (lf 5973352521)) (node (lf 131407277777063) (lf 7010456384819777716246) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1253527) (lf 3227973) (lf 1253527) (lf 1253527)) (node (lf 132503030849681) (lf 98967723868206) (lf 132503030849681) (lf 132503030849681)) (node (lf 1712209) (lf 1130517866014703642) (lf 1712209) (lf 1712209)) (node (lf 16980517101) (lf 7674638256163890004000) (lf 16980517101) (lf 16980517101))) (node (node (lf 52231030431767) (lf 3391859) (lf 52231030431767) (lf 52231030431767)) (node (lf 135801968320663) (lf 9298122883533751631926) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 1130517868027969592) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023669) (lf 8191210153817619808312) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1646737) (lf 1153060609606910140) (lf 1646737) (lf 1646737)) (node (lf 127005338443943) (lf 981896878013235276) (lf 127005338443943) (lf 127005338443943)) (node (lf 1144019321196298398) (lf 1080976068271833164) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 53332690018337) (lf 5903633721598635327502) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 14026940557) (lf 3522847) (lf 14026940557) (lf 14026940557)) (node (lf 130304007577765) (lf 9371909846634584522782) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107521035) (lf 1022435872064864268) (lf 6107521035) (lf 6107521035)) (node (lf 132506789404901) (lf 1153012774138593302) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10404368998033136959498) (lf 3490133) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12550840499) (lf 126455514972206) (lf 12550840499) (lf 12550840499)) (node (lf 132506252353741) (lf 1130525562998865952) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523735087) (lf 7969876233336327274528) (lf 8523735087) (lf 8523735087))) (node (node (lf 122606218076311) (lf 3383707) (lf 122606218076311) (lf 122606218076311)) (node (lf 12416639157) (lf 139650460008506) (lf 12416639157) (lf 12416639157)) (node (lf 1794139) (lf 1130517868430622782) (lf 1794139) (lf 1794139)) (node (lf 2007157) (lf 1153043563014766652) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11476885643) (lf 9445881521099734106302) (lf 11476885643) (lf 11476885643)) (node (lf 3288670245) (lf 1144037459715145824) (lf 3288670245) (lf 3288670245)) (node (lf 55531042086981) (lf 1035947767908483156) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345375905) (lf 8191048001141289992206) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1253523) (lf 3440941) (lf 1253523) (lf 1253523)) (node (lf 34637770711055) (lf 783720898799976492) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436448781) (lf 1022431474152505358) (lf 5436448781) (lf 5436448781)) (node (lf 909387) (lf 8191210135125922136086) (lf 909387) (lf 909387))) (node (node (lf 120409073901723) (lf 3277151) (lf 120409073901723) (lf 120409073901723)) (node (lf 101716973740197) (lf 125356405981236) (lf 101716973740197) (lf 101716973740197)) (node (lf 981902380672499858) (lf 140752723410980) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13577312605488510795824) (lf 1153024869706203172) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1297054836638023696) (lf 918828887084204037) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 103916399648939) (lf 13690896460) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389402715) (lf 1022439174492110918) (lf 8389402715) (lf 8389402715)) (node (lf 8523800631) (lf 8191291225207982391364) (lf 8523800631) (lf 8523800631)))))) (node (node (node (node (node (lf 155653) (lf 2023655) (lf 8191327260602071187536) (lf 155653)) (node (lf 1297089471455625232) (lf 1144008871808172037) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 9224227824150620029082) (lf 126457528238156) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389402709) (lf 1130522267685158992) (lf 8389402709) (lf 8389402709))) (node (node (lf 9887797105876965343236) (lf 141304359002337) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7046897705) (lf 1135039056553410672) (lf 7046897705) (lf 7046897705)) (node (lf 125907840311491) (lf 1135030259721961556) (lf 125907840311491) (lf 125907840311491)) (node (lf 1153045214162190496) (lf 7231844330904412749838) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 47830836387863) (lf 3178801) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015240155303) (lf 102266124582956) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912724033677) (lf 140754333843470) (lf 114912724033677) (lf 114912724033677)) (node (lf 109412288176133264657432618) (lf 1153035863883120662) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1269901) (lf 3514795) (lf 1269901) (lf 1269901)) (node (lf 12685090997) (lf 8043699249423435006004) (lf 12685090997) (lf 12685090997)) (node (lf 52232775721031) (lf 1130506871703568422) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303419363505) (lf 8560081975002093977638) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 1597587) (lf 16443580633) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 12483354682) (lf 1351717) (lf 1351717)) (node (lf 139100905971885) (lf 138552827412566) (lf 139100905971885) (lf 139100905971885)) (node (lf 12913288357932669026334) (lf 140754334580840) (lf 12913288357932669026334) (lf 12913288357932669026334))) (node (node (lf 9961448981879765196806) (lf 3211529) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 11745468587) (lf 102265185058846) (lf 11745468587) (lf 11745468587)) (node (lf 127008023044291) (lf 8412724223781565628506) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108474179749) (lf 7969849201842958352398) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7895918115861830975622) (lf 3309881) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 62125695688749) (lf 1008900880974118956) (lf 62125695688749) (lf 62125695688749)) (node (lf 13624729743) (lf 1044959918186889238) (lf 13624729743) (lf 13624729743)) (node (lf 1941613) (lf 8191210137324945391642) (lf 1941613) (lf 1941613))) (node (node (lf 34636831121423) (lf 3359083) (lf 34636831121423) (lf 34636831121423)) (node (lf 101717107957927) (lf 125356540198966) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415255) (lf 1022431476434206768) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445818464106941382832) (lf 7969930285327948841008) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 204817) (lf 1007675) (lf 204817) (lf 204817)) (node (lf 1026919682631049378) (lf 15436144742) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 105015911309471) (lf 139653278580836) (lf 105015911309471) (lf 105015911309471)) (node (lf 140202699612319) (lf 7010609501709550452748) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 3288473613) (lf 3162391) (lf 3288473613) (lf 3288473613)) (node (lf 90673421184014633310388236) (lf 8043699237328807100446) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14564270279) (lf 1022401787203895308) (lf 14564270279) (lf 14564270279)) (node (lf 8781695141208057757862) (lf 8559982887014198624278) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1515673) (lf 3227975) (lf 1515673) (lf 1515673)) (node (lf 1080961229026328720) (lf 9297978763947629002798) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14027432137) (lf 1022408385615937568) (lf 14027432137) (lf 14027432137)) (node (lf 15906676909) (lf 1153022670414479392) (lf 15906676909) (lf 15906676909))) (node (node (lf 88521357615247) (lf 3252619) (lf 88521357615247) (lf 88521357615247)) (node (lf 9076653869361651826838) (lf 9298194941127789690934) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332425) (lf 1022424880169648188) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056439) (lf 7969849227131725791292) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1138699) (lf 14093884496544902398014) (lf 1138699) (lf 1138699)) (node (lf 127005875364007) (lf 123154362794068) (lf 127005875364007) (lf 127005875364007)) (node (lf 5033746499) (lf 8855419052257054507084) (lf 5033746499) (lf 5033746499)) (node (lf 53332287299617) (lf 7305586271203111387150) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1204243) (lf 3326241) (lf 1204243) (lf 1204243)) (node (lf 130303739076749) (lf 9371927861033094037534) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 1022399588314824718) (lf 13758980235) (lf 13758980235)) (node (lf 16175145189) (lf 1153018271696814102) (lf 16175145189) (lf 16175145189))) (node (node (lf 12550660251) (lf 3211609) (lf 12550660251) (lf 12550660251)) (node (lf 12282388627) (lf 1135002771931168814) (lf 12282388627) (lf 12282388627)) (node (lf 8855446076609772716176) (lf 1022413883442593828) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 17114718439) (lf 8191327234213792120864) (lf 17114718439) (lf 17114718439))) (node (node (lf 122606218043535) (lf 3539327) (lf 122606218043535) (lf 122606218043535)) (node (lf 833265998702641304) (lf 8265105217603160948794) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 104576584825607806998102042) (lf 140754334236734) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 7852564533) (lf 7969930293024530235454) (lf 7852564533) (lf 7852564533))))) (node (node (node (node (lf 155659) (lf 17114783959) (lf 1153049062854688862) (lf 155659)) (node (lf 15100813465) (lf 963865986829303854) (lf 15100813465) (lf 15100813465)) (node (lf 1548349) (lf 14362001492) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 1130531063778312272) (lf 1826911) (lf 1826911))) (node (node (lf 9731940491) (lf 17249050849) (lf 9731940491) (lf 9731940491)) (node (lf 15637749927) (lf 8264916051025648255006) (lf 15637749927) (lf 15637749927)) (node (lf 125357748953282) (lf 9298140915524447191126) (lf 125357748953282) (lf 125357748953282)) (node (lf 811075) (lf 1153009475066789902) (lf 811075) (lf 811075))) (node (node (lf 84023517438318590189256710) (lf 3309873) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 131404458762415) (lf 117659287601196) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707800064226900869260) (lf 1022408384944848918) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941707) (lf 1153049058022850582) (lf 1941707) (lf 1941707))) (node (node (lf 1548449) (lf 3457381) (lf 1548449) (lf 1548449)) (node (lf 12685058213) (lf 9371972909123995729972) (lf 12685058213) (lf 12685058213)) (node (lf 52232641372183) (lf 1022425978204897318) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507057856689) (lf 1153024869840420902) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 303109) (lf 17248755897) (lf 303109) (lf 303109)) (node (lf 88255274378863047984037892) (lf 688135) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564735) (lf 126458467762266) (lf 1564735) (lf 1564735)) (node (lf 123710025195679) (lf 1152999579327774732) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 11745239183) (lf 3326217) (lf 11745239183) (lf 11745239183)) (node (lf 11745452195) (lf 112160789856286) (lf 11745452195) (lf 11745452195)) (node (lf 4899528773) (lf 9371954915616207143002) (lf 4899528773) (lf 4899528773)) (node (lf 9003056068993060733092) (lf 1153030365788028942) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1253401) (lf 3473723) (lf 1253401) (lf 1253401)) (node (lf 11216124826914795126824) (lf 8265123224305089069100) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16040845455) (lf 1022407285701640218) (lf 16040845455) (lf 16040845455)) (node (lf 7584194605) (lf 1153043560733065242) (lf 7584194605) (lf 7584194605))) (node (node (lf 34636696870935) (lf 3285391) (lf 34636696870935) (lf 34636696870935)) (node (lf 135802505339063) (lf 139650191573046) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804653068439) (lf 1044959919931719728) (lf 135804653068439) (lf 135804653068439)) (node (lf 958515) (lf 1153040263674527792) (lf 958515) (lf 958515)))) (node (node (node (lf 79791760605869320014184452) (lf 2056379) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 56628540203047) (lf 16912449543) (lf 56628540203047) (lf 56628540203047)) (node (lf 140200551866527) (lf 138554572243056) (lf 140200551866527) (lf 140200551866527)) (node (lf 17114587295) (lf 8191237151226128269324) (lf 17114587295) (lf 17114587295))) (node (node (lf 5436219409) (lf 3293463) (lf 5436219409) (lf 5436219409)) (node (lf 103915728511147) (lf 981871586225848350) (lf 103915728511147) (lf 103915728511147)) (node (lf 15638012101) (lf 1022413881831981068) (lf 15638012101) (lf 15638012101)) (node (lf 62129454243941) (lf 7010483406417541988374) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14564139161) (lf 3244363) (lf 14564139161) (lf 14564139161)) (node (lf 3691421747) (lf 9371783754641110941742) (lf 3691421747) (lf 3691421747)) (node (lf 15101206729) (lf 1022421579755667488) (lf 15101206729) (lf 15101206729)) (node (lf 9298240007367613317292) (lf 8191201133424225517600) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 105014166282391) (lf 3375485) (lf 105014166282391) (lf 105014166282391)) (node (lf 31339772813337) (lf 117660227125306) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709622509769) (lf 1022439173821022268) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056419) (lf 7969885255928744820796) (lf 2056419) (lf 2056419)))) (node (node (node (lf 9597722763) (lf 141304358953151) (lf 9597722763) (lf 9597722763)) (node (lf 8486322024707362447494) (lf 1026940570868416602) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14161584323) (lf 8855446073854818779212) (lf 14161584323) (lf 14161584323)) (node (lf 123710025179297) (lf 1153003977508569102) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1466515) (lf 3227941) (lf 1466515) (lf 1466515)) (node (lf 8707655931444491223180) (lf 9371954882630858309662) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698504387) (lf 1022408384407977998) (lf 14698504387) (lf 14698504387)) (node (lf 15638241449) (lf 1153022669743390742) (lf 15638241449) (lf 15638241449))) (node (node (lf 12550627467) (lf 3391835) (lf 12550627467) (lf 12550627467)) (node (lf 1482805) (lf 9298167915131978907694) (lf 1482805) (lf 1482805)) (node (lf 6107619411) (lf 1022424878559035428) (lf 6107619411) (lf 6107619411)) (node (lf 17114718383) (lf 1153049058693939232) (lf 17114718383) (lf 17114718383))) (node (node (lf 8191075032088930599054) (lf 963857190736281630) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 94905178124558541550665754) (lf 8265123232001670463546) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126021967331868874) (lf 1022435875822960708) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2007221) (lf 1153040264614051902) (lf 2007221) (lf 2007221))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16577650871) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 12080021509) (lf 2617548835) (lf 2617548835)) (node (lf 68723570810925) (lf 15435874388) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825498701911) (lf 1130525566756962392) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 11611021453) (lf 3195139) (lf 11611021453) (lf 11611021453)) (node (lf 12416589993) (lf 9371729702649489375262) (lf 12416589993) (lf 12416589993)) (node (lf 12027664485213765386246) (lf 9298167937122211463254) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1859779) (lf 7674638246268285353998) (lf 1859779) (lf 1859779))) (node (node (lf 100615985504407) (lf 3473717) (lf 100615985504407) (lf 100615985504407)) (node (lf 131404458746023) (lf 126455380754476) (lf 131404458746023) (lf 131404458746023)) (node (lf 14966989003) (lf 855766399216762902) (lf 14966989003) (lf 14966989003)) (node (lf 1958091) (lf 7674566195271317061658) (lf 1958091) (lf 1958091))) (node (node (lf 1302559) (lf 3408231) (lf 1302559) (lf 1302559)) (node (lf 34638441930775) (lf 8264979114614571089974) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610110882003) (lf 1022439172344627238) (lf 122610110882003) (lf 122610110882003)) (node (lf 141303419314385) (lf 7010609521500759752752) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 188423) (lf 1153056760913395896) (lf 188423) (lf 188423)) (node (lf 99517413499043) (lf 14630469639) (lf 99517413499043) (lf 99517413499043)) (node (lf 34638576082975) (lf 125359358771296) (lf 34638576082975) (lf 34638576082975)) (node (lf 17114603743) (lf 7674566187574735667212) (lf 17114603743) (lf 17114603743))) (node (node (lf 11745353871) (lf 3260685) (lf 11745353871) (lf 11745353871)) (node (lf 12550758539) (lf 123155906297886) (lf 12550758539) (lf 12550758539)) (node (lf 5436416069) (lf 8855464099248444571744) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563847118798918) (lf 1153049057485979662) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3825475609) (lf 3547567) (lf 3825475609) (lf 3825475609)) (node (lf 97318524526737) (lf 8855464070661142249516) (lf 97318524526737) (lf 97318524526737)) (node (lf 1071978771065159822) (lf 1022424877887946778) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 8389500973) (lf 1153012774809681952) (lf 8389500973) (lf 8389500973))) (node (node (lf 52231030431771) (lf 3457393) (lf 52231030431771) (lf 52231030431771)) (node (lf 100617327796375) (lf 1035927976699134006) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 1022424879901212728) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 811059) (lf 8191201146618365050936) (lf 811059) (lf 811059)))) (node (node (node (lf 1646727) (lf 1153060609606975724) (lf 1646727) (lf 1646727)) (node (lf 88859811120685952419553286) (lf 17046757502) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 140200551768223) (lf 981896874993287244) (lf 140200551768223) (lf 140200551768223)) (node (lf 6510338129) (lf 8191327223218675843084) (lf 6510338129) (lf 6510338129))) (node (node (lf 14026940559) (lf 3244315) (lf 14026940559) (lf 14026940559)) (node (lf 103915460059277) (lf 8265105202209998159902) (lf 103915460059277) (lf 103915460059277)) (node (lf 1663051) (lf 1022424876948422668) (lf 1663051) (lf 1663051)) (node (lf 62129454227497) (lf 8560009908611962896406) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 50031738707987) (lf 3260753) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959840803) (lf 119858445107246) (lf 3959840803) (lf 3959840803)) (node (lf 16174948497) (lf 1130517866417356832) (lf 16174948497) (lf 16174948497)) (node (lf 7584210991) (lf 8191210140623480274976) (lf 7584210991) (lf 7584210991))) (node (node (lf 122608365609119) (lf 3473789) (lf 122608365609119) (lf 122608365609119)) (node (lf 1405154423445192728) (lf 126456320278586) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 15101272265) (lf 140754334220348) (lf 15101272265) (lf 15101272265)) (node (lf 1859763) (lf 1153035866433257532) (lf 1859763) (lf 1859763)))) (node (node (node (lf 10403045515) (lf 140204310257855) (lf 10403045515) (lf 10403045515)) (node (lf 3288670247) (lf 1080987064931844192) (lf 3288670247) (lf 3288670247)) (node (lf 1613893) (lf 9298239989218691383372) (lf 1613893) (lf 1613893)) (node (lf 141302345441489) (lf 7231817309306648477710) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 14161207443) (lf 3309863) (lf 14161207443) (lf 14161207443)) (node (lf 1433647) (lf 9372026940224896368670) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 1022421578547707918) (lf 42336231399437) (lf 42336231399437)) (node (lf 909421) (lf 1153024868766679062) (lf 909421) (lf 909421))) (node (node (lf 120407194820755) (lf 3195229) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363716799950764785700) (lf 117659824472116) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 14430134419) (lf 1022435873675477028) (lf 14430134419) (lf 14430134419)) (node (lf 62129454063665) (lf 1153018272636338212) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 8191210140077751713934) (lf 1134993976576671774) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105016045559987) (lf 8486529196882861523002) (lf 105016045559987) (lf 105016045559987)) (node (lf 9224371956382669815962) (lf 140754334285892) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023543) (lf 8560181070686570725444) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1204363) (lf 16577798361) (lf 1204363) (lf 1204363)) (node (lf 12013838499) (lf 12214255621) (lf 12013838499) (lf 12013838499)) (node (lf 12685107373) (lf 119861129461846) (lf 12685107373) (lf 12685107373)) (node (lf 52232909938719) (lf 1044959923018727518) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 1171471) (lf 3416479) (lf 1171471) (lf 1171471)) (node (lf 1400875) (lf 100066161770526) (lf 1400875) (lf 1400875)) (node (lf 14430052551) (lf 9371972927815693402198) (lf 14430052551) (lf 14430052551)) (node (lf 107598678076773038304280644) (lf 7010609502809062080526) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 118208171532435) (lf 3522871) (lf 118208171532435) (lf 118208171532435)) (node (lf 8781505959783715651726) (lf 8265060173910305767468) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040845521) (lf 1130517865746268182) (lf 16040845521) (lf 16040845521)) (node (lf 2056395) (lf 7010555466210603302938) (lf 2056395) (lf 2056395))) (node (node (lf 52229017165851) (lf 3211625) (lf 52229017165851) (lf 52229017165851)) (node (lf 93696104730989123407855638) (lf 12214501430) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653084887) (lf 1022418282294476848) (lf 135804653084887) (lf 135804653084887)) (node (lf 9445818464107210014928) (lf 1153025970023153712) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 1237127) (lf 2056315) (lf 1237127) (lf 1237127)) (node (lf 125906229502117) (lf 15033491552) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823216672815) (lf 139653010145376) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202699612375) (lf 7010555458514021908492) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 2214731791) (lf 3211535) (lf 2214731791) (lf 2214731791)) (node (lf 26941055082509) (lf 138549069316126) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047094345) (lf 9298194966416557129828) (lf 7047094345) (lf 7047094345)) (node (lf 128108608413863) (lf 7231817313704694988822) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10805780631) (lf 3260741) (lf 10805780631) (lf 10805780631)) (node (lf 132503030833321) (lf 8412526041208705155118) (lf 132503030833321) (lf 132503030833321)) (node (lf 62128917192781) (lf 1022435873004388378) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177933) (lf 7969786161343779700768) (lf 16175177933) (lf 16175177933))) (node (node (lf 52231030431759) (lf 3424627) (lf 52231030431759) (lf 52231030431759)) (node (lf 7010591510958326464662) (lf 8265123229802647207990) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 1022439173552586808) (lf 1777753) (lf 1777753)) (node (lf 2056437) (lf 7969930289725995352120) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1384601) (lf 1139548161054703804) (lf 1384601) (lf 1384601)) (node (lf 127005875314855) (lf 1008918475777507404) (lf 127005875314855) (lf 127005875314855)) (node (lf 1144019321196232862) (lf 1135019264605585484) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 53332689952801) (lf 6493929531958414721038) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 11879587985) (lf 3178785) (lf 11879587985) (lf 11879587985)) (node (lf 103915728511117) (lf 8265123216608507674654) (lf 103915728511117) (lf 103915728511117)) (node (lf 12175256454401242972170) (lf 1022439170599796748) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 15638257893) (lf 6789194535126662774806) (lf 15638257893) (lf 15638257893))) (node (node (lf 10404369013426501148690) (lf 3408215) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12148170915) (lf 131953073193006) (lf 12148170915) (lf 12148170915)) (node (lf 123709085556881) (lf 1044959918857977888) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194343) (lf 1153029267484344352) (lf 16175194343) (lf 16175194343))) (node (node (lf 105014032031887) (lf 3408255) (lf 105014032031887) (lf 105014032031887)) (node (lf 12416639145) (lf 9298077849736501100602) (lf 12416639145) (lf 12416639145)) (node (lf 6376087579) (lf 1022439173955239998) (lf 6376087579) (lf 6376087579)) (node (lf 8389566565) (lf 1153049060572987452) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 13624369291) (lf 9445881521099733975230) (lf 13624369291) (lf 13624369291)) (node (lf 3825541157) (lf 1035953267681312868) (lf 3825541157) (lf 3825541157)) (node (lf 97926090784102505085681668) (lf 1135026961187029076) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564909264) (lf 1153006176531857422) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 1482899) (lf 3457325) (lf 1482899) (lf 1482899)) (node (lf 91277957943850287122169894) (lf 8486285994806401679404) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5167947789) (lf 1022435872199081998) (lf 5167947789) (lf 5167947789)) (node (lf 909355) (lf 8560145016600784257046) (lf 909355) (lf 909355))) (node (node (lf 8043618172539877081226) (lf 3318163) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416622771) (lf 131953475846196) (lf 12416622771) (lf 12416622771)) (node (lf 5973385299) (lf 140754334023716) (lf 5973385299) (lf 5973385299)) (node (lf 141303419363561) (lf 7674701308757696561188) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10625756950164884619280) (lf 963864884028997637) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 103916399648923) (lf 117661435084876) (lf 103916399648923) (lf 103916399648923)) (node (lf 6107603021) (lf 1044959921408114758) (lf 6107603021) (lf 6107603021)) (node (lf 7986798679) (lf 8560226106682844512324) (lf 7986798679) (lf 7986798679)))))) (node (node (node (node (node (lf 548869) (lf 2023639) (lf 1153040265822011472) (lf 548869)) (node (lf 10805829785) (lf 819750798753185838) (lf 10805829785) (lf 10805829785)) (node (lf 9224227824150619963546) (lf 131955086458956) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389402701) (lf 1022439175163199568) (lf 8389402701) (lf 8389402701))) (node (node (lf 81000834017446539126980612) (lf 17249067249) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11342766245) (lf 94568603549726) (lf 11342766245) (lf 11342766245)) (node (lf 125907840344261) (lf 1144037459110920276) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859683) (lf 7674566188674247294990) (lf 1859683) (lf 1859683))) (node (node (lf 47830836371475) (lf 3211569) (lf 47830836371475) (lf 47830836371475)) (node (lf 97318524477583) (lf 837764094328520748) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323533) (lf 1022401787874983958) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958125) (lf 8191327228716233981974) (lf 1958125) (lf 1958125))) (node (node (lf 1548443) (lf 3375461) (lf 1548443) (lf 1548443)) (node (lf 12416622757) (lf 8265123228703135580212) (lf 12416622757) (lf 12416622757)) (node (lf 52232775720983) (lf 1022421580158320678) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507191877809) (lf 1153018272770555942) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1597603) (lf 16443449529) (lf 1597603) (lf 1597603)) (node (lf 55528894308389) (lf 13690830853) (lf 55528894308389) (lf 55528894308389)) (node (lf 16980091061) (lf 139652339056726) (lf 16980091061) (lf 16980091061)) (node (lf 123710025195735) (lf 5903597691702104670220) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 9961448981879698046982) (lf 3227913) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11611234467) (lf 8264979101420431556638) (lf 11611234467) (lf 11611234467)) (node (lf 15503909063) (lf 8486511200076538052698) (lf 15503909063) (lf 15503909063)) (node (lf 9003074085041039229124) (lf 8191210130727875624974) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7896026202252887867526) (lf 3359035) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 62125695672361) (lf 1135001672419541036) (lf 62125695672361) (lf 62125695672361)) (node (lf 14966939791) (lf 140752723296278) (lf 14966939791) (lf 14966939791)) (node (lf 7584194661) (lf 8191291202118238208026) (lf 7584194661) (lf 7584194661))) (node (node (lf 52229017165839) (lf 3391851) (lf 52229017165839) (lf 52229017165839)) (node (lf 101717107957911) (lf 126456051843126) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609976631447) (lf 1022435874480783408) (lf 122609976631447) (lf 122609976631447)) (node (lf 9445818463007429755056) (lf 8191291214212866113584) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 335889) (lf 2072827) (lf 335889) (lf 335889)) (node (lf 1026919682631073957) (lf 16107044869) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 140200551866551) (lf 131956831289446) (lf 140200551866551) (lf 140200551866551)) (node (lf 17114587351) (lf 1153024868095590412) (lf 17114587351) (lf 17114587351))) (node (node (lf 5435957261) (lf 3211543) (lf 5435957261) (lf 5435957261)) (node (lf 90673421238059478307651596) (lf 8265060166213724373022) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638012103) (lf 1022405085738827788) (lf 15638012103) (lf 15638012103)) (node (lf 9076843046387410583718) (lf 1153006177068728342) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1777817) (lf 3260743) (lf 1777817) (lf 1777817)) (node (lf 1080961229026295952) (lf 9371765740242601426990) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 15101206733) (lf 1022413883174158368) (lf 15101206733) (lf 15101206733)) (node (lf 16980484301) (lf 7010609512704666730528) (lf 16980484301) (lf 16980484301))) (node (node (lf 105014166282395) (lf 3449251) (lf 105014166282395) (lf 105014166282395)) (node (lf 9076653868811560468630) (lf 9372080996614564446262) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103971162662587912732344344) (lf 1130512370738184252) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2023651) (lf 8191210156016643063868) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1006739467) (lf 14093884496544365527102) (lf 1006739467) (lf 1006739467)) (node (lf 6715398561535624495238) (lf 138547525812308) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5570650179) (lf 9298140910026889052236) (lf 5570650179) (lf 5570650179)) (node (lf 12986944728738332016672) (lf 7674521152677973508110) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 1812127763) (lf 3522851) (lf 1812127763) (lf 1812127763)) (node (lf 130304812884109) (lf 8412724190796216795166) (lf 130304812884109) (lf 130304812884109)) (node (lf 1663171) (lf 1022401787338113038) (lf 1663171) (lf 1663171)) (node (lf 132506789388489) (lf 6936804516513626652694) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14698143899) (lf 3227993) (lf 14698143899) (lf 14698143899)) (node (lf 12550824099) (lf 8043744282121173909550) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 1022418281489170468) (lf 1728595) (lf 1728595)) (node (lf 1958119) (lf 1153040262600785952) (lf 1958119) (lf 1958119))) (node (node (lf 122608365592727) (lf 1105925) (lf 122608365592727) (lf 122608365592727)) (node (lf 1531963) (lf 8855401027962940342330) (lf 1531963) (lf 1531963)) (node (lf 122610245066955) (lf 1022425980218163268) (lf 122610245066955) (lf 122610245066955)) (node (lf 7852433461) (lf 8191291221909447508030) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 548875) (lf 17114783927) (lf 548875) (lf 548875)) (node (lf 15100813457) (lf 1008901983103090734) (lf 15100813457) (lf 15100813457)) (node (lf 33539064504365) (lf 14630469716) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690034775) (lf 140752723771472) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 95117487743115) (lf 17248952545) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879653541) (lf 9371720695450234617886) (lf 11879653541) (lf 11879653541)) (node (lf 125358017388738) (lf 9371927891819419615318) (lf 125358017388738) (lf 125358017388738)) (node (lf 811043) (lf 1153012773601722382) (lf 811043) (lf 811043))) (node (node (lf 84023517546404981246148614) (lf 3326257) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 131403519221903) (lf 119858310889516) (lf 131403519221903) (lf 131403519221903)) (node (lf 1062963875027697804) (lf 1022413882503069718) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1941675) (lf 6493974574551758274586) (lf 1941675) (lf 1941675))) (node (node (lf 12684894349) (lf 3506533) (lf 12684894349) (lf 12684894349)) (node (lf 9002857885867424759972) (lf 9371981916323250487348) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151174) (lf 1022431475763118118) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303419347153) (lf 8191210143922015158310) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 565253) (lf 15638143161) (lf 565253) (lf 565253)) (node (lf 88255274414891845003001860) (lf 1106004) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 34638576148527) (lf 131956025983066) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101321431) (lf 1153006176397639692) (lf 15101321431) (lf 15101321431))) (node (node (lf 96217938911371) (lf 3178765) (lf 96217938911371) (lf 96217938911371)) (node (lf 12550791339) (lf 10603888670) (lf 12550791339) (lf 12550791339)) (node (lf 5436416071) (lf 8486529214475047567450) (lf 5436416071) (lf 5436416071)) (node (lf 9003074083391570215076) (lf 1153040261392826382) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 2214797335) (lf 3506491) (lf 2214797335) (lf 2214797335)) (node (lf 11216124826914795094032) (lf 9298140892434703007788) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1071978771065159878) (lf 1022408385213284378) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 8389501029) (lf 1153049058291286042) (lf 8389501029) (lf 8389501029))) (node (node (lf 52228882915351) (lf 3375473) (lf 52228882915351) (lf 52228882915351)) (node (lf 101717107859607) (lf 8265060179407863906358) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 140752723509296) (lf 135804116066455) (lf 135804116066455)) (node (lf 974947) (lf 1153043562209460272) (lf 974947) (lf 974947)))) (node (node (node (lf 1187975) (lf 14020088513050675347516) (lf 1187975) (lf 1187975)) (node (lf 88858040197222780681601030) (lf 16912539772) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 105015642808479) (lf 139654083887216) (lf 105015642808479) (lf 105015642808479)) (node (lf 9371954918371161194654) (lf 1153029266142167052) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 9731956877) (lf 3326231) (lf 9731956877) (lf 9731956877)) (node (lf 97318390292621) (lf 1008893184392724510) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564335817) (lf 1022418279878557708) (lf 14564335817) (lf 14564335817)) (node (lf 57731273498697) (lf 7231844335302459260950) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1269787) (lf 3178833) (lf 1269787) (lf 1269787)) (node (lf 3959857203) (lf 112161863598126) (lf 3959857203) (lf 3959857203)) (node (lf 16174948553) (lf 1022424878290599968) (lf 16174948553) (lf 16174948553)) (node (lf 1957999) (lf 1153024869437767712) (lf 1957999) (lf 1957999))) (node (node (lf 122606352326807) (lf 3391869) (lf 122606352326807) (lf 122606352326807)) (node (lf 11511025036863824265240) (lf 119859250413626) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101272279) (lf 1044959920737026108) (lf 15101272279) (lf 15101272279)) (node (lf 2056403) (lf 8191246184813662093372) (lf 2056403) (lf 2056403)))) (node (node (node (lf 10403029131) (lf 141304358887647) (lf 10403029131) (lf 10403029131)) (node (lf 8486322024707295297670) (lf 1135026961925505114) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14161600707) (lf 9298167931624653324364) (lf 14161600707) (lf 14161600707)) (node (lf 141302345490641) (lf 5903651735997144842254) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1728659) (lf 3309861) (lf 1728659) (lf 1728659)) (node (lf 8707709976289488486540) (lf 8486529181489698734110) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698504331) (lf 1022413881966198798) (lf 14698504331) (lf 14698504331)) (node (lf 16175145161) (lf 7305757412386998288406) (lf 16175145161) (lf 16175145161))) (node (node (lf 14698111115) (lf 3440987) (lf 14698111115) (lf 14698111115)) (node (lf 33538930286629) (lf 102266661453876) (lf 33538930286629) (lf 33538930286629)) (node (lf 6107586579) (lf 1022425978070679588) (lf 6107586579) (lf 6107586579)) (node (lf 1958063) (lf 6789194542823244169252) (lf 1958063) (lf 1958063))) (node (node (lf 8191210140627843104918) (lf 981871586225405957) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 94905178124558541550600218) (lf 9371927876426256826426) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1126021967331868826) (lf 1022439174357893188) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16980549861) (lf 8560289153779092930622) (lf 16980549861) (lf 16980549861))))) (node (node (node (node (lf 1138823) (lf 17249001705) (lf 1138823) (lf 1138823)) (node (lf 87650737709102135901454371) (lf 12080021511) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 103916399665325) (lf 16107044948) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332690001951) (lf 1044959922616074328) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 13758505101) (lf 3227907) (lf 13758505101) (lf 13758505101)) (node (lf 15637815465) (lf 98966650126366) (lf 15637815465) (lf 15637815465)) (node (lf 12027736542807803314182) (lf 9371954913417183887446) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1859747) (lf 8191147080333092323342) (lf 1859747) (lf 1859747))) (node (node (lf 118208171548823) (lf 3522869) (lf 118208171548823) (lf 118208171548823)) (node (lf 7010555477762724118670) (lf 131952938975276) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027415695) (lf 1022424877619511318) (lf 14027415695) (lf 14027415695)) (node (lf 1958059) (lf 8191075029336124031002) (lf 1958059) (lf 1958059))) (node (node (lf 18144022454295) (lf 3424615) (lf 18144022454295) (lf 18144022454295)) (node (lf 31339772698647) (lf 9297996782744185028662) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748167) (lf 1044959919260631078) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303419314353) (lf 8191201142220318539824) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 319495) (lf 1108019664322756792) (lf 319495) (lf 319495)) (node (lf 125906229436579) (lf 14630838362) (lf 125906229436579) (lf 125906229436579)) (node (lf 69823216705583) (lf 126458870415456) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101321375) (lf 1153009474932572172) (lf 15101321375) (lf 15101321375))) (node (node (lf 6420178585566483398790) (lf 3293453) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 6862972516324592599178) (lf 125354929586206) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5973286981) (lf 9298185957018279116896) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563847118798886) (lf 5903651740395191353366) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5972959257) (lf 3178821) (lf 5972959257) (lf 5972959257)) (node (lf 132503030849709) (lf 8855473077860397006892) (lf 132503030849709) (lf 132503030849709)) (node (lf 1071978771065127054) (lf 1022425977399590938) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7315497005) (lf 6936768493214165762080) (lf 7315497005) (lf 7315497005))) (node (node (lf 34636696838159) (lf 3482023) (lf 34636696838159) (lf 34636696838159)) (node (lf 105015642742935) (lf 8265105215404137693238) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076770979996205891734) (lf 1022425979412856888) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 679987) (lf 8560136028093227171896) (lf 679987) (lf 679987)))) (node (node (node (lf 1253521) (lf 9445872513900345131196) (lf 1253521) (lf 1253521)) (node (lf 96218610196643) (lf 112159246417996) (lf 96218610196643) (lf 96218610196643)) (node (lf 860289795624386718) (lf 1008918473160163404) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6510338081) (lf 1153043559793541132) (lf 6510338081) (lf 6510338081))) (node (node (lf 10805715085) (lf 3277083) (lf 10805715085) (lf 10805715085)) (node (lf 103915728511141) (lf 8412679154799943008286) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107537483) (lf 1022425976460066828) (lf 6107537483) (lf 6107537483)) (node (lf 13282160193960348811304) (lf 1153009475603660822) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 50031738707979) (lf 3342673) (lf 50031738707979) (lf 50031738707979)) (node (lf 3959840787) (lf 123156980039726) (lf 3959840787) (lf 3959840787)) (node (lf 123709085556937) (lf 1022435873407041568) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523735143) (lf 1153025968949411872) (lf 8523735143) (lf 8523735143))) (node (node (lf 87421577519247) (lf 3539325) (lf 87421577519247) (lf 87421577519247)) (node (lf 1405154423310975000) (lf 131953878499386) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 15101272217) (lf 1022424880303865918) (lf 15101272217) (lf 15101272217)) (node (lf 1728691) (lf 8191327249606954909756) (lf 1728691) (lf 1728691)))) (node (node (node (lf 11476787339) (lf 140203773386943) (lf 11476787339) (lf 11476787339)) (node (lf 3825541159) (lf 1135030260460388448) (lf 3825541159) (lf 3825541159)) (node (lf 55530505183301) (lf 1008926169741606996) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709622460577) (lf 7305604285601620901902) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 12013756563) (lf 3375405) (lf 12013756563) (lf 12013756563)) (node (lf 26941189316623) (lf 9372080983420424912926) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436448837) (lf 1022424877082640398) (lf 5436448837) (lf 5436448837)) (node (lf 892971) (lf 7674701301061115166742) (lf 892971) (lf 892971))) (node (node (lf 102815008776331) (lf 3162463) (lf 102815008776331) (lf 102815008776331)) (node (lf 11363716799950966136868) (lf 119858847760436) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14698569923) (lf 1022439172210409508) (lf 14698569923) (lf 14698569923)) (node (lf 13577312605488510992464) (lf 8560118002699601379364) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1318945) (lf 11543085061) (lf 1318945) (lf 1318945)) (node (lf 105016045559979) (lf 9298185936127558189114) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510305365) (lf 1022431477910601798) (lf 6510305365) (lf 6510305365)) (node (lf 8523800679) (lf 1153030369411907652) (lf 8523800679) (lf 8523800679))))) (node (node (node (node (lf 1335435) (lf 16577667257) (lf 1335435) (lf 1335435)) (node (lf 11476983971) (lf 12214919222) (lf 11476983971) (lf 11476983971)) (node (lf 139100906021037) (lf 123159664394326) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825364451359) (lf 140752723886174) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 81604190059559036492267526) (lf 3514795) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3154485291) (lf 8264961087021922041886) (lf 3154485291) (lf 3154485291)) (node (lf 15503794375) (lf 9298194958719975735382) (lf 15503794375) (lf 15503794375)) (node (lf 107598678076773038304280612) (lf 8191201123528620867598) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 118209782145171) (lf 3211577) (lf 118209782145171) (lf 118209782145171)) (node (lf 8781505959783715618958) (lf 9298077842039919706156) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14966988943) (lf 1022435872735952918) (lf 14966988943) (lf 14966988943)) (node (lf 2056363) (lf 8191147086930162090010) (lf 2056363) (lf 2056363))) (node (node (lf 18144022421519) (lf 3228009) (lf 18144022421519) (lf 18144022421519)) (node (lf 93696104730989123407757334) (lf 117659958689846) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122610110881943) (lf 1022420481317765168) (lf 122610110881943) (lf 122610110881943)) (node (lf 9445818464107210014896) (lf 7674728336952530599984) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 1368199) (lf 1024123) (lf 1368199) (lf 1368199)) (node (lf 810742502202319010) (lf 15301640197) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 69823216672799) (lf 126459138850916) (lf 69823216672799) (lf 69823216672799)) (node (lf 122610245099679) (lf 7231916387398939181068) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 3288473615) (lf 3244303) (lf 3288473615) (lf 3288473615)) (node (lf 33538393350157) (lf 139648580960286) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047159881) (lf 124805710831654) (lf 7047159881) (lf 7047159881)) (node (lf 135805189808295) (lf 7305604289999667413014) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 12416393367) (lf 3342661) (lf 12416393367) (lf 12416393367)) (node (lf 132503030833297) (lf 6863008546213539004462) (lf 132503030833297) (lf 132503030833297)) (node (lf 12396644407632368042000) (lf 1022439171539320858) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16175177901) (lf 8191147090228696973344) (lf 16175177901) (lf 16175177901))) (node (node (lf 86441664369572614550798358) (lf 3473779) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9076653869361651925158) (lf 8486484158687564480566) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348821) (lf 1044959920468590648) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007267) (lf 8560289150480558047288) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1646745) (lf 2089087) (lf 1646745) (lf 1646745)) (node (lf 100617059360931) (lf 1135019265344110668) (lf 100617059360931) (lf 100617059360931)) (node (lf 1144019320927797406) (lf 8486466156383682871372) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6510288977) (lf 6936651389728249266190) (lf 6510288977) (lf 6510288977))) (node (node (lf 14027071633) (lf 3211553) (lf 14027071633) (lf 14027071633)) (node (lf 130304812916909) (lf 8412697169198452523038) (lf 130304812916909) (lf 130304812916909)) (node (lf 1679563) (lf 1044959917515800588) (lf 1679563) (lf 1679563)) (node (lf 16175145191) (lf 6936768487716607623190) (lf 16175145191) (lf 16175145191))) (node (node (lf 10404369013426501148682) (lf 3424599) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12148170899) (lf 138550143057966) (lf 12148170899) (lf 12148170899)) (node (lf 132505178579089) (lf 140752723378208) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114734831) (lf 7969930276531855818784) (lf 17114734831) (lf 17114734831))) (node (node (lf 122606218076303) (lf 3441023) (lf 122606218076303) (lf 122606218076303)) (node (lf 12416639129) (lf 1008908577555513402) (lf 12416639129) (lf 12416639129)) (node (lf 6107521051) (lf 1130525565012131902) (lf 6107521051) (lf 6107521051)) (node (lf 8389566549) (lf 7674728344649111994430) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 7453250302387237781643) (lf 9408965512754617893054) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7046766629) (lf 1135033558995271782) (lf 7046766629) (lf 7046766629)) (node (lf 97926681079912863791333380) (lf 1026943867054456916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976446263456) (lf 6493974567954688507918) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1482905) (lf 3522861) (lf 1482905) (lf 1482905)) (node (lf 97318524510375) (lf 98967589650476) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724082885) (lf 1022439170734014478) (lf 114912724082885) (lf 114912724082885)) (node (lf 811083) (lf 1153025968278323222) (lf 811083) (lf 811083))) (node (node (lf 1319067) (lf 3342687) (lf 1319067) (lf 1319067)) (node (lf 12685058227) (lf 138550545711156) (lf 12685058227) (lf 12685058227)) (node (lf 5973385285) (lf 1022413883576811558) (lf 5973385285) (lf 5973385285)) (node (lf 132507192074449) (lf 7969930278730879074340) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1297089471455674392) (lf 981879282806915077) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 105015911276699) (lf 119860458373196) (lf 105015911276699) (lf 105015911276699)) (node (lf 8389353557) (lf 140752723689542) (lf 8389353557) (lf 8389353557)) (node (lf 7986798647) (lf 1153035866970128452) (lf 7986798647) (lf 7986798647)))))) (node (node (node (node (node (lf 90119) (lf 2023607) (lf 1153043564356943952) (lf 90119)) (node (lf 10805829777) (lf 11677319173) (lf 10805829777) (lf 10805829777)) (node (lf 9224218816401005428890) (lf 138552156323916) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8389304397) (lf 1130525566220091472) (lf 8389304397) (lf 8389304397))) (node (node (lf 9887797121270128132100) (lf 17249067233) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11879653543) (lf 7895981169550786134046) (lf 11879653543) (lf 11879653543)) (node (lf 112163609419970) (lf 8265123247394833252438) (lf 112163609419970) (lf 112163609419970)) (node (lf 827491) (lf 8191075022739054264334) (lf 827491) (lf 827491))) (node (node (lf 47832447049751) (lf 3244337) (lf 47832447049751) (lf 47832447049751)) (node (lf 131403519221927) (lf 112161729380396) (lf 131403519221927) (lf 131403519221927)) (node (lf 1062963875027697860) (lf 1022405086409916438) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1941731) (lf 8560289131788860375062) (lf 1941731) (lf 1941731))) (node (node (lf 12684845197) (lf 3391845) (lf 12684845197) (lf 12684845197)) (node (lf 134702591025317) (lf 8412724202890844700724) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106488855) (lf 1130507971215212582) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303419347177) (lf 8560118003799113007142) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 873787397950750854) (lf 17248887001) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 55528894341157) (lf 13691314252) (lf 55528894341157) (lf 55528894341157)) (node (lf 16980091053) (lf 123159932829786) (lf 16980091053) (lf 16980091053)) (node (lf 15101321435) (lf 6493893502061884063756) (lf 15101321435) (lf 15101321435))) (node (node (lf 96216999387275) (lf 3260681) (lf 96216999387275) (lf 96216999387275)) (node (lf 12550774955) (lf 8855274911780210950174) (lf 12550774955) (lf 12550774955)) (node (lf 8486466154191170060422) (lf 8855446081551400173658) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041039229092) (lf 1153025967741452302) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 7896026205551489900678) (lf 3391803) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 62125695672337) (lf 8043744281021662281772) (lf 62125695672337) (lf 62125695672337)) (node (lf 14966907023) (lf 140754333909014) (lf 14966907023) (lf 14966907023)) (node (lf 8389533805) (lf 1153035864151556122) (lf 8389533805) (lf 8389533805))) (node (node (lf 52231030448159) (lf 3457387) (lf 52231030448159) (lf 52231030448159)) (node (lf 105015777091751) (lf 131953610063926) (lf 105015777091751) (lf 105015777091751)) (node (lf 118211661586583) (lf 1022439173015715888) (lf 118211661586583) (lf 118211661586583)) (node (lf 974965) (lf 1153035865627951152) (lf 974965) (lf 974965)))) (node (node (node (lf 598033) (lf 2089211) (lf 598033) (lf 598033)) (node (lf 1368103) (lf 16107233392) (lf 1368103) (lf 1368103)) (node (lf 105015911243935) (lf 138553901154406) (lf 105015911243935) (lf 105015911243935)) (node (lf 14967038111) (lf 7674701295563557027852) (lf 14967038111) (lf 14967038111))) (node (node (lf 3288604689) (lf 3227927) (lf 3288604689) (lf 3288604689)) (node (lf 90673421238057828838834188) (lf 9298077834343338311710) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027399365) (lf 1022407284762116108) (lf 14027399365) (lf 14027399365)) (node (lf 9076870067985174806694) (lf 6493974572352735019030) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12416458905) (lf 3293511) (lf 12416458905) (lf 12416458905)) (node (lf 1080961228892078224) (lf 102266258800686) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 16174948557) (lf 1022418281220735008) (lf 16174948557) (lf 16174948557)) (node (lf 16980484269) (lf 7674692299359418548256) (lf 16980484269) (lf 16980484269))) (node (node (lf 122606352326811) (lf 3187075) (lf 122606352326811) (lf 122606352326811)) (node (lf 1515577) (lf 112162668904506) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438467608) (lf 1022431477239513148) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2023635) (lf 1153025970828460092) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1812045835) (lf 115457101795695841518534718) (lf 1812045835) (lf 1812045835)) (node (lf 8486285992611741450374) (lf 1026938371845161046) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13356277955) (lf 9371927886321861476428) (lf 13356277955) (lf 13356277955)) (node (lf 123710025179345) (lf 8191029986742780477454) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1237139) (lf 3178789) (lf 1237139) (lf 1237139)) (node (lf 6936768500368374268044) (lf 8855446048566051340318) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1794251) (lf 1022405085873045518) (lf 1794251) (lf 1794251)) (node (lf 132506789388457) (lf 7674674279463350894614) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 12550627475) (lf 3277145) (lf 12550627475) (lf 12550627475)) (node (lf 12550824083) (lf 8265123225404600696878) (lf 12550824083) (lf 12550824083)) (node (lf 5839167571) (lf 1022420480512458788) (lf 5839167571) (lf 5839167571)) (node (lf 16040911023) (lf 8560289137286418513952) (lf 16040911023) (lf 16040911023))) (node (node (lf 122608365592719) (lf 126452897726469) (lf 122608365592719) (lf 122608365592719)) (node (lf 34638710399003) (lf 9298122885732774887482) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610245066907) (lf 1022431477776384068) (lf 122610245066907) (lf 122610245066907)) (node (lf 2072821) (lf 8560226103384309628990) (lf 2072821) (lf 2072821))))) (node (node (node (node (lf 286739) (lf 16577781975) (lf 286739) (lf 286739)) (node (lf 1008894837821472912) (lf 1035923580867362862) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 68723570860085) (lf 15033172052) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701915) (lf 140754334384208) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 11610988683) (lf 1157564759124345056) (lf 11610988683) (lf 11610988683)) (node (lf 12416524453) (lf 6862972508620426952734) (lf 12416524453) (lf 12416524453)) (node (lf 125358017413317) (lf 8412724221582542372950) (lf 125358017413317) (lf 125358017413317)) (node (lf 1876195) (lf 6936768483318561112078) (lf 1876195) (lf 1876195))) (node (node (lf 84023517546408279848181766) (lf 3375413) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015105904783) (lf 123156845821996) (lf 105015105904783) (lf 105015105904783)) (node (lf 1062962225558880396) (lf 1022418280549646358) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1958115) (lf 7010483408616565243930) (lf 1958115) (lf 1958115))) (node (node (lf 1548429) (lf 3539301) (lf 1548429) (lf 1548429)) (node (lf 1499191) (lf 102266795671606) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 1130517866820010022) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303419347121) (lf 8560118009296671146032) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 1105927) (lf 1153056760913527000) (lf 1105927) (lf 1105927)) (node (lf 99517145063587) (lf 14362001413) (lf 99517145063587) (lf 99517145063587)) (node (lf 34638576148511) (lf 138553095848026) (lf 34638576148511) (lf 34638576148511)) (node (lf 140202833862871) (lf 6493974566855176880140) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 10671480971) (lf 3195149) (lf 10671480971) (lf 10671480971)) (node (lf 11745452171) (lf 117658348077086) (lf 11745452171) (lf 11745452171)) (node (lf 5973286983) (lf 9372026973210245202010) (lf 5973286983) (lf 5973286983)) (node (lf 1892455) (lf 8560289127390813863950) (lf 1892455) (lf 1892455))) (node (node (lf 3825410071) (lf 3522875) (lf 3825410071) (lf 3825410071)) (node (lf 11216124826914660876304) (lf 9371927868729675431980) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 999913480043151502) (lf 1022420479841370138) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7315693645) (lf 1153011675298037792) (lf 7315693645) (lf 7315693645))) (node (node (lf 34636696870927) (lf 3408241) (lf 34636696870927) (lf 34636696870927)) (node (lf 135802102669463) (lf 8412634131997808754742) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571270) (lf 140754334122032) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974931) (lf 1153049059767681072) (lf 974931) (lf 974931)))) (node (node (node (lf 1253511) (lf 141304224719037) (lf 1253511) (lf 1253511)) (node (lf 88859811084653856798556166) (lf 17046683653) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200551833775) (lf 139654889193596) (lf 140200551833775) (lf 140200551833775)) (node (lf 1843297) (lf 8191291194421656813580) (lf 1843297) (lf 1843297))) (node (node (lf 10805715087) (lf 3162395) (lf 10805715087) (lf 10805715087)) (node (lf 103915460059301) (lf 1134993975838146590) (lf 103915460059301) (lf 103915460059301)) (node (lf 15638077641) (lf 1022420478901846028) (lf 15638077641) (lf 15638077641)) (node (lf 57731273498665) (lf 7674566193072293806102) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 32437673615371) (lf 3211601) (lf 32437673615371) (lf 32437673615371)) (node (lf 3959873587) (lf 11677630510) (lf 3959873587) (lf 3959873587)) (node (lf 16175079633) (lf 1022425977802244128) (lf 16175079633) (lf 16175079633)) (node (lf 7584211047) (lf 7674701306558673305632) (lf 7584211047) (lf 7584211047))) (node (node (lf 105014166282383) (lf 3416479) (lf 105014166282383) (lf 105014166282383)) (node (lf 1405154423445291048) (lf 123157785346106) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 14564384969) (lf 1130531062436134972) (lf 14564384969) (lf 14564384969)) (node (lf 2056371) (lf 1153030368875036732) (lf 2056371) (lf 2056371)))) (node (node (node (lf 11476770955) (lf 141304358887615) (lf 11476770955) (lf 11476770955)) (node (lf 1384489) (lf 1026943869403299936) (lf 1384489) (lf 1384489)) (node (lf 14161633475) (lf 9371954907919625748556) (lf 14161633475) (lf 14161633475)) (node (lf 123710025113761) (lf 6493947546356924235790) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 10403111059) (lf 3162407) (lf 10403111059) (lf 10403111059)) (node (lf 8707709974640019669132) (lf 9298185920734395400222) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 1022418280012775438) (lf 1679437) (lf 1679437)) (node (lf 16175145129) (lf 7969840199041750106134) (lf 16175145129) (lf 16175145129))) (node (node (lf 14698373275) (lf 3490139) (lf 14698373275) (lf 14698373275)) (node (lf 93091568025198314593337380) (lf 112162266251316) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698602707) (lf 1022431475628900388) (lf 14698602707) (lf 14698602707)) (node (lf 1974385) (lf 7010555471708161441828) (lf 1974385) (lf 1974385))) (node (node (lf 8191210140627843104910) (lf 981871586225405959) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 94905178115550791936065562) (lf 8855446063959214129210) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1126021967331803290) (lf 1044959921273897028) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16980549813) (lf 1153043563148984382) (lf 16980549813) (lf 16980549813))))) (node (node (node (node (lf 1204359) (lf 17249001689) (lf 1204359) (lf 1204359)) (node (lf 11208532131) (lf 12080701492) (lf 11208532131) (lf 11208532131)) (node (lf 12685107381) (lf 16912449620) (lf 12685107381) (lf 12685107381)) (node (lf 69825498701855) (lf 140752723837016) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 13758734477) (lf 3260675) (lf 13758734477) (lf 13758734477)) (node (lf 15637881001) (lf 8264952079822667284510) (lf 15637881001) (lf 15637881001)) (node (lf 98531217821732469624815622) (lf 8486529212276024311894) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 1153018271159943182) (lf 1876069) (lf 1876069))) (node (node (lf 118209782161559) (lf 3408183) (lf 118209782161559) (lf 118209782161559)) (node (lf 8781505959783715651750) (lf 138550008840236) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966988999) (lf 1022425977131155478) (lf 14966988999) (lf 14966988999)) (node (lf 1859787) (lf 1153009475872096282) (lf 1859787) (lf 1859787))) (node (node (lf 18144022454287) (lf 3457383) (lf 18144022454287) (lf 18144022454287)) (node (lf 30239992635415) (lf 9371783759039157452854) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748119) (lf 140752723427366) (lf 119311441748119) (lf 119311441748119)) (node (lf 132506789224625) (lf 1153024870511509552) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 581639) (lf 1153056760108089528) (lf 581639) (lf 581639)) (node (lf 99517413531813) (lf 15033171973) (lf 99517413531813) (lf 99517413531813)) (node (lf 69823216705567) (lf 131956428636256) (lf 69823216705567) (lf 69823216705567)) (node (lf 140202833862815) (lf 7010501415318493364236) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 1187857) (lf 3326221) (lf 1187857) (lf 1187857)) (node (lf 1417261) (lf 126454441230366) (lf 1417261) (lf 1417261)) (node (lf 7047028805) (lf 9298240000213807661152) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563297027211302) (lf 6493947550754970746902) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5973155865) (lf 3195205) (lf 5973155865) (lf 5973155865)) (node (lf 132503030849705) (lf 9298239971626505338924) (lf 132503030849705) (lf 132503030849705)) (node (lf 1071978770662473870) (lf 1022431474957811738) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16175177957) (lf 7010555469509138186272) (lf 16175177957) (lf 16175177957))) (node (node (lf 52228882882575) (lf 3359091) (lf 52228882882575) (lf 52228882882575)) (node (lf 135802505322647) (lf 8486466144289054965814) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061472918) (lf 1022431476971077688) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 111830139851395718072385586) (lf 1153024871048380472) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1384593) (lf 1153060609606975676) (lf 1384593) (lf 1384593)) (node (lf 100617059377319) (lf 963882479503720524) (lf 100617059377319) (lf 100617059377319)) (node (lf 1144019321196298414) (lf 1026932871938080844) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 53332690018385) (lf 5682272792713718054926) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 11879456909) (lf 3490079) (lf 11879456909) (lf 11879456909)) (node (lf 97318390243469) (lf 8855401012569777553438) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107521091) (lf 1022431474018287628) (lf 6107521091) (lf 6107521091)) (node (lf 13282160193960214593576) (lf 7010510428015306260502) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 10404224882845061103626) (lf 3424597) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12282405043) (lf 125356003328046) (lf 12282405043) (lf 12282405043)) (node (lf 132505178579145) (lf 1022439171941974048) (lf 132505178579145) (lf 132505178579145)) (node (lf 7449927727) (lf 7674728328156437577760) (lf 7449927727) (lf 7449927727))) (node (node (lf 105014032031895) (lf 3359103) (lf 105014032031895) (lf 105014032031895)) (node (lf 101717107974313) (lf 138550948364346) (lf 101717107974313) (lf 101717107974313)) (node (lf 1008925627905540248) (lf 1022431477373730878) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 9224480056518695862450) (lf 1153040264479834172) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 13624270987) (lf 9445881521099734106334) (lf 13624270987) (lf 13624270987)) (node (lf 7046766631) (lf 1144037459110920197) (lf 7046766631) (lf 7046766631)) (node (lf 55531042054213) (lf 1026940568519524436) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345441441) (lf 7674539167076483022862) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 14161240211) (lf 3391789) (lf 14161240211) (lf 14161240211)) (node (lf 34637904994319) (lf 95669054717996) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535388872717) (lf 1022425976594284558) (lf 44535388872717) (lf 44535388872717)) (node (lf 909411) (lf 7969849206241004863510) (lf 909411) (lf 909411))) (node (node (lf 120407194820747) (lf 3244383) (lf 120407194820747) (lf 120407194820747)) (node (lf 103916265447603) (lf 123157382692916) (lf 103916265447603) (lf 103916265447603)) (node (lf 14698569875) (lf 1044959919126413348) (lf 14698569875) (lf 14698569875)) (node (lf 13577312605488510992432) (lf 7010609514903689986084) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 53328528793617) (lf 11543830572) (lf 53328528793617) (lf 53328528793617)) (node (lf 105016045559963) (lf 9372026955618059157562) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510305357) (lf 1022435875957178438) (lf 6510305357) (lf 6510305357)) (node (lf 8523800663) (lf 7969930296323065118788) (lf 8523800663) (lf 8523800663))))) (node (node (node (node (lf 1597579) (lf 17248985305) (lf 1597579) (lf 1597579)) (node (lf 12013854883) (lf 1144014369970962486) (lf 12013854883) (lf 12013854883)) (node (lf 16980091067) (lf 126458199326806) (lf 16980091067) (lf 16980091067)) (node (lf 69825364418591) (lf 140754334498910) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 9961376916589078724614) (lf 3383707) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 3959791659) (lf 8412535039611866890270) (lf 3959791659) (lf 3959791659)) (node (lf 14430036163) (lf 9372026971011221946454) (lf 14430036163) (lf 14430036163)) (node (lf 107598678076771388835266596) (lf 1153024868229808142) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 118209782210711) (lf 3227961) (lf 118209782210711) (lf 118209782210711)) (node (lf 8781505959233624260750) (lf 9371864818334892130348) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040730767) (lf 1022439171270885398) (lf 16040730767) (lf 16040730767)) (node (lf 1663147) (lf 1153018271965249562) (lf 1663147) (lf 1663147))) (node (node (lf 34636831121431) (lf 3309929) (lf 34636831121431) (lf 34636831121431)) (node (lf 93696104730988573316399126) (lf 119858981978166) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804250415303) (lf 1022424879364341808) (lf 135804250415303) (lf 135804250415303)) (node (lf 8892402629997261095088) (lf 1153029268558086192) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 1630343) (lf 1040507) (lf 1630343) (lf 1630343)) (node (lf 1026915284316102818) (lf 15301927012) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 69823216607263) (lf 131956697071716) (lf 69823216607263) (lf 69823216607263)) (node (lf 17114587355) (lf 7674638245168773726220) (lf 17114587355) (lf 17114587355))) (node (node (lf 5435957263) (lf 3260687) (lf 5435957263) (lf 5435957263)) (node (lf 33538124849165) (lf 918821191039942686) (lf 33538124849165) (lf 33538124849165)) (node (lf 13490512069) (lf 1022395190134030348) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266394310) (lf 7674539171474529533974) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14563877015) (lf 3162439) (lf 14563877015) (lf 14563877015)) (node (lf 797232803100295312) (lf 100067235512366) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12396716473473078722576) (lf 1044959918455324698) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16980484325) (lf 1153018272367902752) (lf 16980484325) (lf 16980484325))) (node (node (lf 86441664369572064459407374) (lf 3506547) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9076653869361651925142) (lf 9371927874227233570870) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348809) (lf 140754334187576) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007251) (lf 1153043562746331192) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1646761) (lf 14093884496544902529118) (lf 1646761) (lf 1646761)) (node (lf 127005338427555) (lf 117656804573268) (lf 127005338427555) (lf 127005338427555)) (node (lf 1597507) (lf 8265123241897275113548) (lf 1597507) (lf 1597507)) (node (lf 6510288929) (lf 7010438366023221690382) (lf 6510288929) (lf 6510288929))) (node (node (lf 14027202705) (lf 3244321) (lf 14027202705) (lf 14027202705)) (node (lf 130304007577741) (lf 8855419026968287068190) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980291) (lf 140752723214348) (lf 13758980291) (lf 13758980291)) (node (lf 15638257865) (lf 7010555464011580047382) (lf 15638257865) (lf 15638257865))) (node (node (lf 10671579283) (lf 3490135) (lf 10671579283) (lf 10671579283)) (node (lf 12550856883) (lf 139649654702126) (lf 12550856883) (lf 12550856883)) (node (lf 132506252353737) (lf 140754333990944) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974511) (lf 8191291205416773091360) (lf 1974511) (lf 1974511))) (node (node (lf 122608365592731) (lf 3473791) (lf 122608365592731) (lf 122608365592731)) (node (lf 12416622761) (lf 1135009369000935482) (lf 12416622761) (lf 12416622761)) (node (lf 52232909905995) (lf 1044959920871243838) (lf 52232909905995) (lf 52232909905995)) (node (lf 8389566517) (lf 7969876249829001691198) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1155085) (lf 17249067261) (lf 1155085) (lf 1155085)) (node (lf 3825606697) (lf 1144040758250029158) (lf 3825606697) (lf 3825606697)) (node (lf 97926681115941660810297348) (lf 1035951066443415636) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564909216) (lf 6936696425724523053070) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 12080840850) (lf 3359023) (lf 12080840850) (lf 12080840850)) (node (lf 105015240155307) (lf 810742496564248620) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912724082829) (lf 1044959917650018318) (lf 114912724082829) (lf 114912724082829)) (node (lf 811051) (lf 1153030366324899862) (lf 811051) (lf 811051))) (node (node (lf 10805797005) (lf 3375457) (lf 10805797005) (lf 10805797005)) (node (lf 12148170917) (lf 139650057355316) (lf 12148170917) (lf 12148170917)) (node (lf 12544308436063486623812) (lf 1022418281623388198) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 132507192074417) (lf 6789194543922755797030) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1297089471455674384) (lf 1026915279751708677) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 105015911211163) (lf 123158993305676) (lf 105015911211163) (lf 105015911211163)) (node (lf 8389353549) (lf 140754334302278) (lf 8389353549) (lf 8389353549)) (node (lf 7986667575) (lf 8191327254005001420868) (lf 7986667575) (lf 7986667575)))))))
set_option maxRecDepth 524288 in
private def p39813 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x266c8bc818b1abd45e638887a11c3221248bc865f0bfa181c651855918c1229e2e4804b114e259a8bcc7110f423864424865f22ef31dc63e85ff0ab2315a4cdc18f22ce23a43cb8e0f0e363384286899aa2eb012c2a088a5138625428b9c33d00c1266e27c8c0091d31f0c38887bb0ede1e743cd882f0526037c266814b1c4645cc15b82db05aa33846bd802904fa45d436b899b139223a4115821320ce36628bac4b11bfe00fc030517390960e0c21451718e3a1c44833806122df00e418f48eb938623aa8b3c7cb0e22212c3dd86e322ce1e7435382d5085145b60698060a2d7091c1e05169829601828b3c7cb0f861fac371883107021a9a8b2c29f08220fb28b1c3350ec20c6a8a8c3ed22a2178a8b0c3c5077a03bc09e8122a2bf09e4114515d90921da4273887d0f8e17aa8add1390be21c842bb857522b30aa48abc2a5004d45560b19021883640828a9c36706ca436a876c8470ed643b28a8c92f126625c28a7c84710121d8c43c514d908610c44c051378ffe44da8a5c0db041d25764e2895ca1cb1d4430c87f721c945260a58293228f037c0305145926624ba4cbc9b5132d42ce42184312165450e421834f085e0fa28a0c4a50d7d275e4eb892510c320fc43087b107d144fe82889caa27b1ddc1908316a2771fd43aa885ea2731c5c3e885f0a26f041c1cf51358a8e14c2899c4dd0a0d44c62658060a1bf212c80a8407202e0d941b390de919f271c467512f91c244b6453804aa02b212c38f82b105664052895c8df123f270c48f492392f6248a894c56b0b1d449e39d879aa24b1d4442f5123934e1c0a890c75d10ed447e39e911d89ce43e288dc8570f7e17aa88cc80b10ed437642587d506ca0d9c86e85f2939b212c4e685eca22f212c0b785ef0bda1c7c4e6c7d50811226e44d89cc913f227c4e5884ca22b0ab43905113a1b61c82888c0b30a65443e0b190fea1ef43dc4ae510b8e92442a886c2a70836442e04b82ec90cb20fc4325109894a4042821c84b208526063fc8862913b22744c04921809624841ea510781de04a2882c7510ff2217a881c41b068144062de858ea1ff212c1af844308050d0e14a833e86830d0c02b83409daf041c21c824b1dad43f6409811f078943ee40983c48b6f095418f45b18b6e1f1c2d850f98ebe1c8287bc9c513b943d627484e5004d43ce41f87f50eaa218235bc6890d6d43c63488765094a203c36350ef89ba4332876c44910f143ae2278878a1d30a2c14286a6a1cf1a4434a8266a1cb269442f49a3913e268c38150e38e06272c4ec89a292df22744b750cb9096432a870c9cf12d5437e27690dd89d6009a86dc4e309be009a826d04d12d5436636586b4932b26544ee50d78d261a5401350d58ade18f42f950d38e8a2162868c9cd139e26ba867d019135943363a49086a197107c42d50c98ea2431e41f8860a18b1d0439050c38d1e1fb439f86a6a15f212c85750c181660ab4223831aa17f1a3c3a19086a17b204c08f83bea17742b44eb50b98faa16e24cac9c5132942de14e832305f542d604b82eea1670d3c1f450b18ace163242fc83f10bd266649f8998a15f058c20450ad93b2272a480c9b5120142ae132876704d142a607380fea14f0f4c02589219242229e4d588a68d730d8c3eb80f3077d0c1e01e86b9060e099a852c285042e0902851c3a907c505764e488dc82b70574005815aa14303040fc509f81da03ac3eb509d86b2100284dc1211026048a84cc357077d40464089010a12f164c2cd87d6a12b03dc2f38578a127050c03050798d76131483c5091842e08fa847c411124d423601e82a3054a099a845c287050a0ba2844c7410e761bc2290c5212112129c28b84670a0d422625f84c10a0d421e42582a70e4142163b2908389ba1c8283cc03d20f1420622a876b08b141fe13f83cca0fb0a8c3a4907b89c21c8283cc269004a129a83bc03f098a018283acf6b0ee63d82839c2db068d41c6348884710121f5a837c9c911d141a61429068a0db0f843718b78a0d7051c1075069807a085c134506586064192833c03d05120182832c03d050e09aa49fc9c7127d418e33f867b04160834830c55500c1417e10486370cfd4176422873f0fda215282dc83f0ff210f44335059899e018282bc9bb138a24a2818c8490c4e40c282ac0550bad414e2b385bd0b1905de3b6853682e705cc0bb8026a0a32764492504f907e0d3c3fc83f1205a2182826c89b13b5412e08f81f2a027404c2f95049907e10d43ac82a110ca40b41f650258d0e1f8c3989024a08f047c2d950458d1e1a92821c403080a1f04386885aa083231c4e188bca07f204c3eb503d909213842f8501f9092407a81dc4c9105d40e60a883f092ff40644bf41bd820e06f281bc483004d40d611b8060a06721242b786392063139c2f5502f909215bc31c84e70be540a63ef873308262132811c83f205d249e41f9029113e272c81189271136276c817c86310ca1e9c379884ca0470fac3d59022a05b276c815c9cf124d40a641f892513ae0fac3d88862a04f0d341f45025844e1a7a811c3ed0dea2132810c2a70809407e273856f0be5407641f8759053a21844d2c70313b6273c4d2501b88ce12fc3f4848aa03327644eb50178be21f5420350158be2404e2ba8577004d4046348876704c61b1a807c80d10f9403602a805b068d) (ReplayFast.packedGroup 6 0x1a4436046bf8d221afa200c84b0801100e4258402880b212c20244079096101a814c83d20511aa634786a88d5b1a3c356485b908a216a42cc84510b12156422885490a7211442951858e6e461289cc8492271439e01e90e691230af415c8e3880ef22440094075816a01d403b8720a4033acc0cb8f2ca3ff312c5ae8323162d47f6253869308da1f5a8fdc71905660ac43eb91f98ae215cc01351f79e9a3f4c3318fd6a3eb1c6438b807d21ad47ce1de81e5078147c63aa86b4a3df1ef43e2882ea3db00e401e8318a3771a4413191baa3b31fa434786a710620a3c8ec51eb8fd21b8c41751e98e62089c16051e786be110c87e5141900a1d7c34886dd2281479601f85b0a3c71a5438c824105d532763fa87f71939411e3189046a3a30f748e846a58fd240ec3524839822e474a41bc8370f7220e28f0d1930d05477e27480af00f9464e2e99192a3bb04fc09e8832a3b71f243e091d9905e20c40a583e2a3af1d7c8eac4dd0a65474e2e885b0a3a30f6c0304f11900e1bbc1ed88309d9b00ec01e83c49d073a0c76681a91e21473e3af85470f4145fe3af917e8227201c1ee8113077d46b649789332359227e41e889ea39b40644c251cb8d121d5c3fe91caa3931cb43ed82a1086a47228e5c24b0d6947263ac89d7907a275a8e3c687130a243c34e836f0d920f1c41851c58fb61cb4426c83d1099470e34891baa38320048cf50ed900243b28dfc91311f726d447d51bd8cd6083a813c2a1204d46ee36e8803233946e61658720a36f1d7c2a787a0a36b1d7c3ce50ad8dba1d6c3ce49d7909a42b44eb49258c32217a44fc89f124946ce2ca87d6a3630da43eb51af90860a8421683e8a35b278c879498b931626d448951ab858223e64c489c511f146a638a87a0a31712e48c55057a0ae1eda47fc9d911fd469e1138d66a34b09c46ca518ba316012a8d1c301061210228d0c04b231602228cfc75d10f146763ad86c0a33720142e6882ea30b1a3c3f486e30d4945e64da898a9af736bc6bd82bb19c122e601889c71172027a70cc84710960c2422d4e0f954637fe21e8b8e995310d46ec46b38eaa1aca50ec84710960c2422b496592a626ac47048a59386229402548e392aa07ec49888e28bbf2a4421a8aa28b931eec3e191790bbe1bbc3888ca90f4228748cb86dd0ede357c2e4882d230a36fc0998e0f0192035c068833919c2340c032803112ca027c6f9c8b9138e236c8504965908e212c0c981a308b6378a2e4ce0f0f761f0c8cb8d5f019220cc70c84b9026a198c29f8951138625942e485c70b0237fc25384670afa37ca6ffc71b0e2237fc2c38d27027a01840688530a3330c0c1335197933623a4419519592c2230e4e388c2a327175403048e9828e23a24dcc9cf13721eda654c5df22f2154c6544d999b322c0c2078afc9b3310442098b6c99531f0c3dd8ca910661e5c3778d99212546460fd8dc59b8a231a6ccce191b5e1f343e1871d0e2200ec01c803d007e349c6818d99063237fc2da82f50b0e282a8c7c5fd195531be2ff8c6ea31b12d42e4518b934e228a8c4c8df040532a62a98ca898ab17e462a4ca9905a1e5c3778ca8a30f17fc2fc8a5a995332a48c2c14500c1317e63a860718bd31562ff85fd18a932a638880390e3a00f418c803b0f861f3c1e08dbf1b5e349c6818d99072a0bd45024c838bfa303a636cca918b631b42fd8c8298b717d42fb8c5a995332a4632860118f5241e09f8120915f247c483415d82ba22ba8c1c56100c14606627843516b924664e28918a2ff154c3d0517d8fc626ee4e289bb0f6d45ee4e18964a2e3236c836c9c71171388e0fd8dcf92ca37164e188de9b0f0c6418b8d8381661162630cbd708622ea2535c7f50eaa16d453585b294fb1fd43aa85330a6229ae305849110ce26543594a1d8e361c4441d4a17929e269e4e488ae93370524474c0db00c120ee01c803f0a61177e47491790f961f0c38887bb0f3a1e6c4188a6b0526037c2ef806120ce00fc360883b14f9177e3ed872d01be1eec3e1883114d61a1c2ef483b9c4636643588dfe8bbf1c443e587c320ce1b041498061007e2124423883b1096294c5118a3514861d543fa899b066a45c44fb842b053e10446c1842907b228741a785df2165266e4238a530fea1d544248a351096288c41d8a09086a0a844cd83d9142e103c1a683e90bbf24ac494892f136a271449989a71376278c38187b70bbe219a4cdc84714a6212c5118a09086a115c50e824b1b0d23a68bc87cb0f861c4442587bb11d2266c63086e30f3a1e6c41886a70526037c0309067007e1b045268a231486360c208840f13ee08ec50b4d839b9e360c3588dc498c345e4388906d18c20a4c377879ca2f31f0c38887bb0dda1e6c8bbc4cd105d31864cd88e918c1459e06e8060a0db266c47487c30f7620c437786ed18c3374c630884b17a13186620871d082228fc5888061067a315e04982ec933723a43e1884b0f7629ac6e991770dc63104371899a94d71f0c3dd882f029620c24cdd06d081e2f42474c7bb0f8623a441886ed0dde459c620871122f2266c3d0871b0e2229ac0309077007214c2535c0d719c2383c424871b0a1a13e463085fd18ad266e37686ef109229ac42485fd0aa6266a8bcc7bb0f8623a48bbc145106529ae8bb85f918ed266e535806091d323a441691671882)) (q (ReplayFast.packedGroup 6 0x105c84e5291882e4a42957c35923f64272956c28d06894aae1259136a55343d4390491b92361eda953c91f07a94a968fd8406a547203c3eb52578eca495a950c7f1208943a63f490e8a53f200443d529d80d6009a94dc8030d8d4a663aa929313ba416a94bc13902414a5611d86a6a5271a243fe89baa5230d64201528f85661012946c6c90d814a2e14f841122854a26094910701e2100a943c8a9139544be89781f8a50b0d3c89b528391ca163a940c1070ffe44062b39100a4ff1c7c176527d820e1ffc894527b827e049a48ac9150f6d49e6144826aa4ef1b24353432f915e0cba93ac0550ac5489620d922485c30b84390527382760482938c23b0e861ab2937c741091549b60b790dea4d71384928526982de40f2933c74724cb109c42d52638eda1c82930c3590fad497e20382ad08b9410e20f9042a4bb025c287525b854e427292cc4e10bd543a640190e8a4af1294296525588d6121a929c8090ec621da928c749012e1432924c7e5137543de87b858ea1d31b6c35f86c50e0a1d9c874924904c9493e85d884ca49b086c11e524b81a60c6a924c2170d4d257e426913f07d523964af88e4a48f1d8c40484c309a21afa922c7b31391490e4a0893708f949061458264a47f050c1f1523d81de426a91dc82f0fd60f8a8adc49b22b548e623d893d927a012a91bc73f0fda214a91ac0750a611a9637486a4a4671d042429044a46320fc21b834d10ce48be4dc89daa45b0ab418f520f8e7e483a915c073016948a63f391e2a44f0a5c3785225854e101a911c417080d488614983e2a43f0c6c18e82ab04d148761568400925f10dc497896aa4370d341f55219844e425290bc8a312160cb288dc72f223548562a28680a427224c45d5211821a230c44b520f8fda4112906c5eb24171c2c42952098a8a137429652078ed648164008876a407139c2f551f18ed244628f1c74510a5471e3b4863310ed468e745819f1cd5468613f90a6a3331f9c4185165852a1bc28b0c0ef0241457e451890b065d456e2d885af0ae604828a8c625224715bc2f5511b88f21a6a875c2a107e1439640090b78ed221da297c7130a5d42d623384a6a14704cc85350958fc6471a535c83f14d529f641f8a7ca0e700a48d0504f9092456a823c84322a140e641f90e480eb00e403a50278d1e478a80bcecd22c1404e42490128d4b1a3c35249d99092446a290c03f0a41273e42590169393210c81c49c78862413a4e2c68923e1270e40990469383211c87549bf9096468a4dec843204d1ace34486b2936f00f48cc48e9852623a24dac84322c926ce015915e935704f485149a98ea642da4d0c749216916de15585b6930320fc4c0499d8b2642524c8c0d720e50fb642183ec8d371a1c34d422b805608aa116c02b045908a6015822888fb00b423e447b805a11ea23fc02d08fd02160148084810f00a4043408180520202041c029010502260148088821b00cc086410b8066042a087c033021d04260198108813b00c404e40a18062028204fc031013d029601880a4814700c4051424f806a093a128c03504a1093601a824c84a700d41294495806e125224bc037092d124e01b8492893300dc24c4863907e218a35ac6890d6923de4e788f6930f273c4c348a993b222a24c1c9d91321004e4d58012927726ac49d48b3935622ca484c9ab121122fe4d588be92a726ac4a949459356251244ac9c31129250e4e1899c9273270c49c48f1938623c2463c9c3118d24ce4e18942842b24cc10a491b9266246a48ac933122923f649988fc91b324cc46c495f9306257a4acc98312b1235e4c188d6933f26d48914989936a26ca488c9c51221255e4e2895692fb27144c44931926225f249ec931127925ee49889a092d324c44b44955926225524a4c931129125d64bd899e921725ec48548f392f623ca476c97b11d9224e4e4889292e727244b94937939224da468c9c911a101de4e380769297271c4ba48ef938e23ba3dbc9c10f6d23964df87b6915726f43db48a9936e1eda381c9a90e05136e4a584da842b239410a404b9156012a451c8a900952286451804a912f22840254013912e004a44cc8990025225644a80129127224c009492f925e24cc4f18866a1b31d3c34490d892d7187421b815107d61ed441f83ed0e021ec437d886713b6273c4b585e287d3210c1f443f190860fc21f5c84307d50fbe42183ee90cf20fc43345e39082178a34ec6870d391a7e343869e920f00ec48351c1908e47028cfc847233d4676348919ca3af151c8eb51cf8e76473a886c7492219172642285c8a043212c8105155909645528b1c2a322c544864239120a2bb18fc8ae5119908e446284dc03b21350c1e1438306a15700f485550e98d1e43a2860c76d2181441e01d9106a1a7211486950d59092435284ec84b213942461429090a0f30a2c83c4265807a0992133c03d04cd09a601e826884db00f413644a7807e129a43dc84710f521e6423887890ef211c43b487d908e21f2807c847201d09ae01e826a8bdf21242f745ed909217b2204c84b081117ce42485f28bd721242f545f1909217c242bc84510ad088634a822088e31a4c23846c78d221b1a091c03b0245049601d8124825300ec09441278076049a05ac0390169048601d81208d4f1a3c35346ab8d1e1aaa362c6910d891b0e34886c28d83) (q (ReplayFast.packedGroup 6 0x4e5c35e84a6877300ec1dc83b3075a20c435d91fca8730a2c41b543789ce14caa1ac5a70b5a1f5aa18c0351d1a00dc7558d031a0250c42d385ad0fae0ecc10f943504d20a2c4175435806e12947555431806a3a3401b8eab285a50c2a19c8df040150c601a8e8d006e3aaca199079286204f441b543387720eb44195431824a41e40108837285f0a24134542d8d761af441750a9827242a2a15c21704791b1614382950d8950a61b282b10801490636392410d7d509e3568291208950963a084830d59508e3a482eea843035c06f850aa83f206441087d6a83b033c91547918f221e14390541b807600e40f9541782f24374a0b541989c217baa0bc179282a102286ec7d521b9505638f82b10566404aa09c7f9218d50461478244a81f008412053eba38642b4a06828727d550363ad86dd0f35502e45f88d4a8131ce4964c4192591501e40383be8f4b493c42f47a38f4a1c143d154058276048aa01c7d50bce405420454018c7621f29ffc7e710fe478a86ec5f309da43729fec4a5101e16ba492c7f7124946264529188a5af201c96b50858d22421296bc84b25ad4fee80c913aa7f345144f190c6a7ef138486a53f582f24cf29f9c4e70a594fc6146833ea7df189492c53ed8c8e047c2d8490581860ca404089a712094fae06f833ea7d3431c37d83e8a7cf203c35f53e586be10029f1c97d0d3922ae4cf88aaa7c3495424384670b5d40ee24784cb20754f7e2478f9ea7bb18a443b53db852209129ecc4cb091d4f5e36d8834a7ab1eac3d387a90fb224644ae839b0b1e0f1c2dd8832a7a7211c40693d186ae1f5a9e7c7510e5214ec3ba53cd853e0fa29e5c6c906421dda81cc4d520714f2610b8264a78f151489953c588e6143a0dec43d03794f0e3e4838ca783261c4d753bf82924ef606e820ea7771d04283850f208a036437586e900c14ee617882ed04660aa401353b78d961a6a9dac7c710694ece40383d921314ec63ef840f10994ebe867885ea75b05142eb53ab82de4ea62b7903ca52b1d0c94a52af90964aba9d3d3a3027e048c483859707624e82596c12308a20492591c1cb0762241a590cb23165a2c842fc8b24965b17d43018b2c96631bbc0304b2396462cac2fe8b30a74b158c0698536a74703c407993a0a6bb4d7424353a19046206c3eb539f83524d1a9cec2f904994e6e05d819703f14e6684284a6a72f03cc07887d6a6ef13743b693769183252446053958042007406781c9027602d412e8120a7274e1c44b53918e0a1c4c285529ba5361bc2288c5110e161422471c0c911c614f29c7c35b06c20f8a9c6c3650562101a9c5c6b1049d4e2606489510a79420e24584870e82420a9c3c8c311de0424126819305e602d29c2c70d0e3e14323c4c147019e44c23bec7890efa1c829c1c38501fd4e063f886ac8a6b2524466452f8a5e14d29bfc76310f948ee26784cd00be017491d537d81be158a975c05b25d54dee0b285eca3ab1da48ea53798e0a1c4c28653778e924afa9bac77320154dce03488b8a6e312c4452536f80be0d1299bc357266d42e6409811f217243f29b6c8110ece098c360536b8e161c7c17453698fde216a1e1c4ff0a0a1c821ddc3c30f920eea9b3c4dd0a194d964cb88aaa65b033499653638d46122a9b0c0f50fad4d7e10d8240a6bb15142eb535b8fd21a9a9acc5810bad4d5e1d783a50fad22d647688b4a6ab176c46953538016020a9a8c8ef11cd4d3e1ca821304a14d3623390b50db6122a9a3c065268d4d2e4d388baa69330ec6048605189d028603280a0a68f027c9a388ba91a703940ac810b118e234a9a3c9a701054d160ac88cf1159218680c905110c14d0e3e987c507811ece42187ad133e24ac4ef88608f5b1eb43d99341a18e4cfe81683e8a67b139c32085f2a6770a341205339851e08fa99bc80707794cd60e980db20d54cce0ce812d263e039445e88c702154cc6351848ea65f36645be8b17081a2f5a996c06b01314cae05480ab08b5360e26e9250994b360c22b4c79988e329463f85f918f1329630185fd19494ca62b785b2a64f15e43eb53258f620fa2991c0e502114c8605e80bb1e714c7e034809ea63b032405f8e7ca6370e9c188845ca63312e47044d919bee36443588e14a62f03441848e1900e94c5670385851a354c4e39987dd109924c649888cca62347e42d9530f8fea43cc4ca86b2a61b1f542d950b5897e42d2114c21304514c2e16b823ea6131fb42458506a60f0c24068833ea60b03a4203530390960d643f584070e321f5a980c7c1080d4ba61af92e8a5ff04ec09352fd8eca098436352fb8eca1c8297cc75910cd4bde0d48e80a5eb1c3420352f386964a4a978c35f077d4bbe15692b0a5db09f489652b58e5e4ad2975c05506894ba622082ad08114b9e2368578a5cb47ec20052c5900e4b12971c26307894b860778122a5bf0a9c20d8400a5bb041c1cd52db901a111443c52d9886e2f5296bc35f0fad4b163f592c4a5ab1d9440784a50d7d4b4e11387e30d394b4621e8980a59f1c041f852cb887e4b2a966c40f13794b2e3ac8864a5931fbc42a49c1901a1dac4e052c78fce20ca962c3d910654b0e1ab83d907194b0615182eca57f0a8c39052bd8182022295dc15107dd4ae6113836e96671cb43998b32a56f1dac224887ca56b11e434f52b3882e0d6492f9290a563) (ReplayFast.packedGroup 6 0x56d61af921ca76f1c949db497fa24a25fc33255b38ade18ec2f555b1a5a206f446b89e0ab5f1c9c9d855ad8be2071c2f555ab8c7a448aa98c4b32a6156a684d94e90fad569e2d48122929f253ca9055a5827a0ea409055a3a25a259c2e355a18a5e42d4ab184dd0eca14caacfc4872ac611a4296559d934e555aacdc7370d4d5666337820eab2f0f44aa48108a6c303dc9b0559589f2563e032958eab27019c9aa55918a3216e2ac7c0b9010556362ed8158ab171d0435342d185a21c82ac4c4612aa9561e32985db0c410936109824cab0b00b4259912cab0723144d385f7010556060fd9373a6e6236aabfc017028a13340305491a922020aabec4c300c1547601480c9025a54729cfc4f9273d55ee40e8825213d55e60d7809eaaef13bc041557591c207eaab9c81f102e4e5a178c4cd2ae50b9e173870d05e155ce0a480dd2a4504360868535092d55c64648945092555be82081088d7b1af42e2556d8a0e314aab5c461092555a6265848aaacf1314253548fa91e07e2ab2c02308be048c2c08492aac7119c25f8486aac30744107555f8992175aaaec8cf02b1556e06284f70105556606284f90105555e0338082aa4f202c32291f0929f25444a78933134e549caaac4ad0925554e2ed8adaa32304b40ca91910215554614b8060aa9f552c747554d8292552e067820eaa93248c4655347817213ec9a3554781724d1aaa2c70b0a6d550e0e092e0aa830194a9fc0b9013d54f6371953b8e6e1e72a9cd397024554de0fc912b07a554d646e81f8a38322148e0553383aa53f2a98c4610b16124a1d5c0e703c2048a1d0c3ab07421f5aa97c29120ed22e645c88daaa5b13d44715529934e24dca94552b901a21eaa94c4fb08f6549e0068082a6e300dc9b855258fd60d6484b5523802e01821c3c01500c10de61c383790fad5486256853caa1f0764a87551f89f6020aa8ec033032a44baa8dc4690911264e4dc89930d6d546601b846124710e2607f837b07121f5aa8bc1a1291154562a89192aa2742d4a88c7650d8101c603780710e41543e2ce94fcaa1b133409f859d0bad542e3518488a6c7132c9b1550985f20272a15c2852855541e0d482f5013954160d4931eaa0711843588494aa03076c91554ff85ba0d02042c06509ee0212a3cc73d28f153f609f92e0a9f7145428f8720a9f313343398562a9ef234c0ac94bb808623544598082a3e31da443e4c6d8eda52ea62fc64523e13156235848c98a731546368c5f0c0618146294c5598aa31b2294c6410bd5148e29185290e410c36180830d0e4153d60ec92e0a9e7161c08548b581b213fc0388098810f021c45a8228a96709d4a594dcf83f6373c2e254f1827e167409154ef806a12c435888a304a323cc12854ed805604c401984bd25d953ae09680e5032a464408454e98b4a03cc09154e781de241a82ac05920a95396133801d016908b61388213045900164a2912d000a124aa71c73b0a1d416606f9058a9c301a404e54df8b0e348a4c3c69d130e264aa6ec69918f9422e84589b7077e09a2a6dcc330d9630d2a6cc07321ad4cce05d9332a98b1c64a6254d787b25152a6ac03b007a4d0aa69c039009a0c7c1a24e0f9c1e2f645d594d1885e2af2707ce0f086210dc54d54cf979e53362188ba0a99700ec07790d702c20482a64c4371529531e05d8cf8a98b0bbca5b82eca9871dcc6a854c1a11609a2932c7470f7a4992a59c391079952bea578def096638228d2d4b3234a35daa5fc3ad04d152f606694bb80d602d2a5cc067010152de3478695267552d60e8831ea96709f413b8d60a96300b40158d6aa95f12ec25b8de6a95b13dc83954ab8182032466b54a981a2529e1848344a94b0e14a2a54a3806a00c467554a1a94236ac1398d94a9430a0413b8d7ca8e7130ca39549f8f2e489aa4ecd951b560bd467f549b82621614a4cc10b232a1712a4bc0b922592de65b88b7908f22dbaa4ad06d0139524e0608067032a0204a48c15d03f5523e46d88c302115156347869528a95236828890ea9171a646a65489825a042aa43c0370066345a8afc0c722bd52163e287d10b6a145c2d954838cc23822a40c0a90a655196a3f94651aa951fe330865f1c0151f6347869505220902a3dc53b08f2379aa3cc33d0f4151de3478693091551d602b80d901be409aa38d4711a8525d64ba88a2a8e71a443498599094d51c63588d4ea8df269c040546d9c2e38343318d5ca8d7131c244546986760a5c3ce5467872a341aa32c65d1aa1518e3e287d30d221a541df83c1089a099aa30c4c70915517e26380d90a06158aa2ec68f0d22014c02886f0a35b10d48d689bca8b707241df4a739aca1a646d94a718d1e1a445388a6f0d9629caa19c8a5286551660a5806105260a3c17554578162435a8bbc7c50f7a133c8bb48ef91de225aa2ac28f0481514e3f1869906dd38466fc8e110b0e347aa28c3350f39513e074944d80da435aa25c68f0d22512602e805b0de1511e02b80db01aa409aa22c7ed10b5510e0b68169004d51063b4864b201d4a563f8929497c718643078be297c32f843098bea877300cc1dc8e6aa87f228c491907ea87b087c1b4543ba14a50ac3a19044a86304fc2d0812487730ee4755c7eb215124ee233848a8d7b24ec4b343b9806a3a3401b8eab1a063404a18813f0b42130c1dc81250046)))) (q (q (ReplayFast.packedGroup 6 0x13242435389914a4e227b3c71526f2508c11b855a9da718cc8f84e899ece3a240db8ed2ad0f1374b43529588d64a52b50c2ab04be0882b4fc52d2703144425f8508a01f1dac227900e8d4f4e04b4d86a6ad3b15542455295a4e24a54b4dc4cb090d5a662a29366ad2f008c0bd5695a6c205eab49c44725dd41ee39d907aad23016c02a833ead1f035c04c568d9e7a3c340d68ec6ad170a4c19f525b84660bba73fce7f1d9206dc7a54e9d81de569272ece9d1de2069472e4e9d8342067474e4415882a496ab44c1a51cb55a1e2a28532ad0b0ab420250378fe240dab41c7c70be55a0640285b2acff22a44c2567d89ba4442b3dc7050e26141ab3cc469091959de264848aaceb1d149e355b7ab6e101ab39c7530eed59c636d966f90061b0281bc741208a40dc353566d846a009aadac4412b6959ae2348486a4bf497c2015669888e58f2b33c04b12aa14f2b32c7e90db643a4b31c6a70d5612fc2338741090d59860a280feacbf00fc2518026a3cf0d7c85e91e70512099ab2ec7130be5593e8488317063e0a34b2752358e2a1c6438f9234acb704fc0915659852a0d1a971c81125c55896b1285eaacaf037c1a3565588de15e24e6c9cd0e3e17bab29c1630809594639582c4929f13e44a7564f81a20d1aa0ac1632c914376a0a90dd0811593631a80b303dd40de11a9036a84f1ab4a13823cac97058c974564986be110c20451118eda4442b23c2ad088e1022b22c9a31359590e39e87a0a7871ee49e15641a2f2262434e82b90eed58fe09e8122a7971d9c18b93cb0d8158f6156909cac7702a4297563981ce048ab1bc2232c6558d6155825d044158ce39687db0d3958c6315962fac56510cb16c5ed0bde15dc2768026ac5715d427585eaac53138404b96278e92143ab12c7d10e41588e0b1906186b248922adc55b20c15886b1087d50bd558862f785eb0f7e15d41c682332885450e426913f2285587e3af86270a65587639e82a705d1586e14e91e8a7cb4b6c38a93e4a27b1d9c9b682630d9244f2a12c9cb0df65092823c2a30e7a1c823d7c61d02a2219443186fb0df21ebc82356198a8a360a968c84d21764b42b0bd02921764b2a9f7c56f27dd4cee3a4942326760bb24ecc8590e1627624c3c7250d96261cb05524f88260a74191902923d2275647e89d4a307493c863455f8abe460ab0ad3b1227e4b32b05c6cb2395578e1a6840d2799264e344899296631bb459853bb8fd24eea952c84b25494b9642592e494d71a245354a7d8d1229f24d2c83f134901ee38d807aab2f1c9cb0546bd896a1af24a7c0c5129d54662559518aaf304bcacb408784e2021aa77c27729dd0e260a18388a9a70144a694005806e00129aec4c126b94c263a29308a53320fc94c51fb909647ea8fec03f23f94fe63fc93f88477108411d43d3826e0f4aa94c4bd2bc50c760d4831caa4b212ca92519181ca4642a83c0bf2af14e7e05f939ea7370304a944be380d2541a0dec61f03792f865f18be08f5b04cc9cd46f78dee1eb2497c61d125d409e3839026ac1b0d3cb0655cf8ec6573aa09c751282557e609f95f8a2cf00ec8b35613817e4c7aa81c4b72a0553ce09894f2810b02fc0425493825a524aa34c73d28d11e2614b8788a71709dc9c5534d89964d32afdc627242908563468214aa1b04fcafd5369884a4da21d5c1390755542e333950ca98b132ca85549589ce14a2114c2710451511e3839446a8eb1c1ca3a53838e0e531299bc14327052c8e1ec933681e303c459152fd90224bf2050c0b901414c2e146930aa64302fc990531d81964c72599c727166527163fa89c48d671fd435949b7850e26da4cec46b133926461498990920702f41969495120531b60668c6cac23222c91453c9850a4f221dcc031077124ee25f893aa8831144a20537f90124dfa938c7f124e1172638485c8ac1f1db4059831ea7f310c49fc90b2ac1b0a7c21883e8ab9f202492049a58d122694879407ba6c201ec0bd53e5888a4f92982c35d2b9d454e86d91532609582e9279412a2af025c34784e1209e143c390816902da120c8ab5609866a4b02b03c42710b144864009120840b081c1028060a84b41441f4423b8fe208ec4d0942505520a94b02c0fb004d4d0637986f52681580e40886c6ac0305f40c180e0a2d30a4c8b455ff8912007c04c55fd851a08f2afdc5a3024957e61d685970249572632e95c8abef121cac5848aabeb1d1442d55f38eda48aaaf8c03302622292950c23d254208faaf7c2770d3257b6109822aabd71d7c1a255e98c8e16c2af3c70b0a6557963b68530a663132c99855e38506578609b88a4abbf1cf43cf4009805a24e4452800908f5000e068922a80030004001815882bb057485055dd934e563aaedc30f0e4157660cb94e09213242447055d78292037489855d5900a16e282cc29520b1574e03d80790e41574606e8562ab9f0d6c01355cd804a08faae5c75f09ba1cec39051678276459aae4c4b30afa13d435ec6bd08f544864429120a4c3212c93055c786b60d7487a55c5a44a421cae1c16b02ce435aae0c73b09ba475cadfc30d2adf034403a431daa0a0394ab74315863a1c5418a55bd88864a42addc6db26d956e63f38856a88b1cfca2255b78e1a216a46cc9e310c906f60de88d913c6416aad8c61f2b6149be937850c8a13142428687411275) (q (ReplayFast.packedGroup 6 0x2d341918b06afeb2dec59c832315f946be1a791aeadf718b4b7d57f385420fa2beac80f2fa95fc619a8318afdf303c3078c0cafdb139c2f857eb88ce1222967d02b21c24b3aa5ac1d32969514639e876128a15fa60d488d2afcf1d7c29847298a761ca43bc57e58ea21dd258ecb1d0c022c92954c75f25515266098949891db00ac476822cafc700d4019839ea59f4b3c2f157e18e26143a3f7c7ef10ad5f7e421829f0e56267a95fc845257d5f762a786350d015f6ebc39068ad1f4cb4b4784e90a655f662a797d292df18b433d48cb9196042a496c4bd11491ebe4b5902d0f5d1be68a289e3125a25bc2b5861910ce1be42f157d78e3e0c62beac4a50b715f4614f97d0a41717b42f787bf24155f4e3138680af7b0d3c2189341109a5ef4bdf57d18ea24fe2be7c80f0ece1b0216cc2c905b21c82be6c0e92cc14d96344936523955f2e0b080ad03dd5f260af811b03d95f1e048816103215f1604884e30a195f063a090db2f82009abe1c13902495f0624185068fe30a9c19f46a78e6e1fc435356b590925ad2bdfd34123055ef64e586fb20a242ca95fc76d257d4a8e34892a2a7cf1d9c9f357adaf5a214aba3c75f2e8d5ece00b97b2ae7b236c0fe56838c7e139cb41973caf771cf43ce57878eb65e1abdcc7bf0e1617c2acbc7512b2d5c3e09491072e1d5ede1a797a2af6b597c36357b3809e03fa240c5570902141abd8c49f08e15ebe01d803903d14a8e2b792a2af5b1efc2f557ab853e4fe20ffc9dd10cd07f60fe804303fd5ea69cb8128a7970aac9e557a7827a0492bc3c7372f0d15ee4ee857b13751c060b28700af4b139c82357a3853e1044989913f07d14b2620c909d0e1a4b22b29c2ad083e594aad5c4e12b551c0640784a527fa539c2dc46fd8e021bf482b89c892e310bc1a7815112e15e868268924af3f1fbc20c92aeaf3b1d44492579ba1220f02b79c8112de55e661a68372af2f089c969898b06e55e5649d8506a91b52341b95793886e578abc8d1112f1f1c7c18d48ab907e1a243aa88aaaf1b0fbcbc5d05113095e263f7842510a95e1e36c879caf0b1d84424873b2e615e0e4069772af03371408748958e2a0bb226dc89509b55dfe12e83bcaefb1f54b5b84eb0be55dee0b2976caef305b427685f2aeef1cf417646b78eaa1adabbac61915a54c4e2089312a50f0d3494393b0aee71da443c561588665852bb8c16f24495ade1b096b6aecf0594bb55741ae825cd41fb87132ecd24c64988620aedf202c3eb576d89ce5db2440c7391102214abb6c6410bdd5dae31e901eaed3131c29657678ade18ec2f9576582de40babb1c7ef27a15d8631f91f0a803202ca005639827258e2bafc4a5101e1d94920575d9e6e3b7c0ce8e90aeb71d648c15759830207c2825c44d20955d5e0598314990f187c64357558ebe151c3cf46f7907e1bdaba9c41f221d5d463ac90c6ad8744e4b6185f0a7d305bca0c47b78ea21c9c8c146ff8f820d2442d840b07d11bde37b87b7137645144ee93e88def1bfc37b574f9d3e06947a651158ec24452adec1632b79411e3b09046ae9b13142d8574b8f7e16e2ba4c287067d5d1eae091ceae8b05bc948574389c256ca807c63f201d5d06405863b10f54dbe02c936eae7f211c3b5907cae7b18fc85b573b8c9221eab9cc55709155cde0b79014ae6b18ec88c57338c865aa2b98c4e1207a44e4b61c5750aee5b0c390572f8e76151c9b3572d8a8e1374285572b8546442a6c1c5471b055ca62108359054e57144d0823322a55c9e263848eae4b07a443881ea88a7114cb91c64b23e15c86080858eae3f107cada571d8292083a90ec44924395c6e3b186bea57f1d1c93292beae271324247566d90161dacb3646ad8fda1cfc356566d8c925c4a353d66d0d4d5c662259154ae2f1b2496a57158ed65c4e229887cae230134013570f8aee40f2b86c73b2e1713842865709828603fab83c16f055a488ab82c76108b95c0e3e2835f088659240ba8ecd02e2435ab80c16308b95bfe0b19290ad3b1434b4e850eadfb1c5c3eb56fb8a8a19f2b7cc8050fd60d648fd9222adef113489e56f582ca5b12b3ec6352cf95bce3b286beade34c143eb56ef8fba20f4b76c5672d4d5bae27385ee9fdb1dcc7f653cb84be4f2ab74c8070fd60f6441a56e78d3211f2b72c03d004d5b8e25d9432a76b1efc9da522386b2488ab70c76d0a654b763ff92dcacfb1514b3e56df855a5b762238404adb7200c35f564d888e5932b6cc7c10f9220d2b6bc03d007e1b1ab6ac16f20c1285e50b853cada7106c93656d1842e0f02b67c21704cd23be20b926c86a30e6c1ce8351006a23bc12756cda2e207eaa48c06701825242b65c74120895b264a8893908f95b1e33685552c56122ab53c6892d4d22664798898ac6b0d84b1a56c589ce189c2f751b1804600948d856c3855e0aac01356c189da13ac982802704660e32961c7eb25855afe40c8388ad7b113497156bb82ca18ac2f656b98ade1f5aa13c0250906509ab5bc363004d58963b684e70c4e58bc1559624ad6b1db42738720ad67122c28856b19022098c1e056af8e8a4da2b56c0c923214f069e08774ad5718acb54c16528315a9e3fd89baa51b24044c482fb0eee091c9464f67812e03f47b348ed91da2262b52c0e901fd25c6421896d12e226ec8a286ff07e15a8e08083c0a847) (ReplayFast.packedGroup 6 0x62a6146823eb14f1094c5354c39ab6530c6a258a78f8a1ef441a870f0e2e1f4c3e58691111e19cc2e985cd314b19a48fe852cabf3105cafc96e58f8a1ef441855f98f7a1f4c38c840701d257e43e287070d2a1a4c41a885b111e1734b1c816b2dca4d0ac51c70f0e2e1f4c38395c4a117422c9a158a18d9a429ac4fc83309a24592c4ecddf0346066467f8d3f29b303bca6c589b8f8a1a3c34887bd051620ccc4cc4d10de1625e387871904ae0c62c4ac765094a580ab24c70d0e2a1e72957c7eb255d45b6266916c932b44ec4ca86b69e5f3cbc71a82bb1e7d58b65a983231619579e38295e6a00b198432f900495cf110c409835f1d9a058cb238ae6aa8b0e0c1f1503fad6e40fa900c7052a89479e2b79258a26b202c2b78be48df3139c37c51178ed2137429b4f6b8ebe00fc01c84dd226932469008f6a97ef130c266852c82e758ac0b9962c97df1b74b6d4ae7823e191c221964924ee0acc8f391f92fa92a9e553976515cd2f9601d803f0b712b9e88b8be5189a2fbc5738ad70c2e3242573c6130c3e2b9a5f7d819154d2f9655381792ed92a9e88b8bf7312a2fbc309861717ca5d9c5535895a22e2fdc81996c517ca187c0b28aa6a22f445cc4b98948d831fa436d86c0b12f112c5ea589597aa2ae4c4a861502de40bc6105895b03230da88bcbd50c16445ac49c4f92a8d624609888d2a52f039c94b557d807e55f2c47c4dd0a06119c298588d8e8e216a380c56f0e01622e4ee8911069a10343f19889844e0dcac43c5450cf56216208829f086a594e3ac89d6934b1d5414f873513494c062239652883b1d1c20e82a72602216ac41c3bd03ae0f02942c42f25091bee05a922b251d1be63b4853687e318642b586f9259e0fc44ed86fb10cd620626e96e0938b43cc4ca89c4b0ff1304253587d8fee187c433587b8f562132b78c7eb10921c5c27696f0adfb2124b7e85f28def159c3fb86f6b0f31fd443358778f8e179c43b51438e66450ac3ac2612c0549262b49248a87b1a4440784a50eca5f543eb86c7023e4e5ca1e533f8122143a871c6870e5a438c8e249d793ae61d43d5933eb0eb431c3d389d6b0e710c4a095871884a0e32c37c72710995ae63f593c904ca0a241c65425852208fa93bc3650562102244fcef3033a3a7a3dac85124ee1dda3d4c8492d711bce3da87a90df61bcc44f83e8a6834d04bdf94251099602e2a49480b003058c91146c190121d8cb8d98010d813d0e26e980a9d333a64775819d1e8561b639d8506b0d715ac0a885e2b0d310444da913f2389619e15d8328ac131cf4b04586584320ad2b58d6b108b5618e39d855930c31384283581f8e76607ac2fc71f0a0d61767cf86991ee55d2606883052e912ec63038bb0b0b710d421d8b8eb0b3102c8e25857886e10448c15855887a2e7ac29c2c701860b02c28d67d16a525964b2853ea25704cc101912b0799587e273961eb09f10ac21f92ef169d6136893972f239e360c06b8342a17742ec432584b886a21921f6c43707d96126bea84a524ae4bf408e90f4a64b219443186fb2649415e41f834f20ae42cac23c75110c94a0e2b385bd2505450e14f841122854a0e421834f020e1ffc9415845a5d6452ac21c14d0bc55fe636597f8a483128492057bd8ff25ef2c20c76120f55ca63a48f672e5160fe39d9114b0731084c1c5691ad22452ac1ec6e30f4525d64ba86d4b0771da429656c7a4d658a411d96c6b0733d9c83e58378ea2187c3fb885eb06b14b4c19c4c3094d452640288348d4b1cdc371953d23d61a943cd91491061315e39e8c56ad2b574cb4a583180e605eaaa8c4cf2aa13ac6758819d1e1160be27397fcaf231ce44449824a16f200443f90b6aa57184c9f6c7f7224942e60b2903ca0971144a95421d85565ad20f8c21d078101e608f88130c8e1db4059844d209607c4bc890b904ba095cc16931127da16cc03c849b0faa0c6c47483beb05b052403084c3099a14ba85cc44d0c8e42e487e960f093e0abcb5b579181661db406e80db2f2160ae29685310166193217ec287043a0bf41325829900221f2af5c065013955be06895eb2add609e0938121100a4e5ac12c7e710a5608e2cf852eb043058cb23581f89ba60762a38506b037092c6245737ae6e273a009c01311aa055ab6ec2ad02c65b72c0cc16f2d895c0696f97012449449e2a3875f224d498e1569262b02f02cc90f581589aa267ac09d0c328561b02c08cb192ff7089c5bf57ad884a5112bb1c40f16fd1ebe21b87ae8903137c240511590964452b9dc8452ec55b9e25b96e6a0fb212483e54278e82509a83dc84920f5587e2a7961e87a70a0c1e9550780d2541a5f1c0bd17c54a8e42492a2a56b1f8495a46b78fea1adab96c80b2e755c0e39d972cabf31c64b81511b8fc2446a969c73125a54f7607995f88f1300e43c4488391064f724e7c41f02de101c3e097fb139d4e4e01a9392a7bb18a4c0888532f5a1ee438993dcb02318a4382870b27ba44663e385ea8c5f18bc88c580f8bfa181c6314a93885e2a4a906c7b90f8e4832c06c1650c56482ab03c7472c0d5c6e404971ab017151c296580990e23c12c03c877210221eac02c1071df9600e61885fd0bf6313cb578c08b0034f24b3152038c7e480a3f7c4250fdd5ffe3018c06affb02cc0bb57fb8e16216abfcc74f0ee95fa603497e8afef))) (q (ReplayFast.packedGroup 6 0xdc43de88350e1e1c1c112879f317604fcc5e8831111a1dbc1c786910d2a016402f84a90b9e132426198d3136e6334a77897514e553be3488695136e62eca6a87c50fa61a3c98580e72c720eacc4191f492eb0a0ca58948b0266635401a94ef1ade35b406486b112e953be34c82131bce379406494eeb1ab358434c8d88b1a71c3c38386c9044a1e7c3e287170fa61a4434a83bd31a3099cc5795e4b1471c5c38385073137511c62951a7ab86102281ad4d50f8a1f4c19a833b05b6439cc4d83bc811b435c38386932772023481a4c6f8826469a1bad44718dd0dc6529868f1886313c1ec83750e5a0f641e38b7f31462f64bb193b113a224443ed834d06e10dd61e398bd0fb62dfc58c841320522744488822706e9633eae18406b1931c3c383879b22ee037c8e858bb8f8a1f4c3488695077e26dc9a158ad83c2116aa45d48b1a8162960c4817d23e96276c6683c0b1371f1438c87d30e0e0bacc4d833506760f0422d98b3023207848fa589b8e321c1c17583350676439aa56c0e700d6435a5c6c68f0d222e3235ac7fb0d6931bea5685f918dd52b6655860518cd4cfe38b8707267d4a6e268929aa88f1a5434994aca633078ca784b8d97161b2c5c649ab9bea379427b8cd48d371c1c3de8852844b1a6c1ec8c4d214e293c5288a530d1e310cc4d869b0fa251545bf98a524ca313c1ed83dd319220a44158d771c2a0894c6789c3157a26acc5d91d128ea4c64a2349ab8f8a1f44c5685b51ab626acc4e58bb897e62eac67d0a71c2a1a44c678dfb216a62eac67cc250b0e160c6918e1b135653d433886351bbe34fc6ad81991579511e32780b7288e356c09a9188b19331348538e21189a1a6cc529265189e1a3c38b8691244e133c92898c8b14b2dfca2a90a70d1e310c58c82271aee20a46bc589b8d363134347989b111e49941ec94d71052310c8538b19314a2dfac63c7070f7a063442d58a5844e35dac4dc69b189a429c8458e20a8f7089c58c508b98761a3c62187170e0e1a4491384cf09963064a3d98a48d371f143e987bd2116512c9e6869b1066626c1de83c1318e6334c678c3a9b5b35e46d682bb19bd633e38387bd10a6313c6ae86550bf23874618950f227163360e5820eb18f1c1cc1286930d1e55a4c6387170e0e141cc65cc4f319330643038c08b18f1f143de88330e2e1f4433385eb3163313cc588c18b18b0a2c87353cd8d1e1a4492ec05900ae1bc234dd08b0d1e4974348888b0d92313438b87071886312461d87250e9e1a6c9e6897d13621dd429c853b314b141c60453cda4ca2c643478c430e0e1ef442d92d30f5710945bf469b989a1a3c62187250d22422c92e926516321c1c3de885b0816629436494d50f8a1f4c23984cb0de20a2c1de83c10856039c86b98c5136226bc4be902b25a61a6c5bf87ab08324f345ec58c58d2231243a7868f18861c943bb832316be02c4c4b525d8d1e422c36487d30d2a1ef4447925d284a313c5998c4316321f6cc5d84730d3625f44e89029238a2dfc205838cb1771c5c3e887071832181c60485070cda17acc58c5fd186149766278c4d2116629434787170e0e1c9c62198b11832181c92e8c08b1631f6c36487190d1e1c1c34898b0b1731a4462458b188e6132c34d86f112fa0a444e8985905d16296348868f21161c3c38b829522ca62c426784c50a61422e3e287bd10623134b7287c50f7a20d444590a7211552b6a219138a8b71324a3b50a78d1e1a44c5c8c42a11762948458c4d1b7a35dc8538cff28b6356c0a498bb1b5652b4c61cb5f06462c62a56ccff1b5602f4018827b0e1e1c6418d8319089a0ed41078d2300b2037406a812f28ee382466e8def295e0aeca5658bb8f8a1f4c1a080db22960d1c22682570779516e0188dbd211635dc13d802b071e02ec09984778d1e11dc62150a79b7a422c6bb827b005662941c7868f317636aca2d8d5b0266031c6218a5108ef306485384a908ee51dc6f7545b8292033c3e287d3041e073ca2d58c1984a30ecc5fc60d186162f63478c42b17762bc1a058b98d963122c5bc7731b595b963e2870f0e2e1f4c3e586910f7a5b92c52c7c50e1e1c5c3e987cb0d221ef493296e5906220d4b72888f0ba619ccc5258b58d32310ac53c2e9287f063c175508b8f8a1f4c347869521160904852824300be0f04932943f023a1f143e987bd0f961a448fe870f0e2e20c441a888f0ce619a4296543f8d2a1a3c845824329aa435c04794d521ae1a54347908b048649943e287d3214a0f041de824100b652dc9c1943f23ea078409196e58f8a1ef4afcc831106a1734447543f8fa61f141de83f700e6620cc4b845aa117535434786952bf2629ca1f828d261608fc932908b0272039c86b98b123ea62cc199806102c21f143de96392dca223c2e58834b1671f143e986910d2a099c1de988308b562c606898af0689422e3e287190fa61c1c3488695211562be3e287d306120c141de543fb14e0dac626838f0e321a3c38386950d2603ecc57823f05da442c0c4808f091a009ca1f803d294162be3e980fb2bf20dac626838f0f8a017c028826f050a51dc1de83c1315e50fe3478691188631245288a4f18321b2c6de8dab1ab637bc09980c708ee50fac57d0d702fa06240e591f50162116ac56c7c50fa219c433b85aeb14f1f143de98a7106162ae347869505aa) (q (ReplayFast.packedGroup 6 0x385c6ae86590a3a3872845c1cf20d51eae1ba832b105220b438b946d2b8a051c8a5933522210dd61958829105a1a440468695052e09a43e2870f0e2e1c643479227279a48eca36906b296a44421b8cbd9085a2eaa195cc3b06e20f84414882d0d22023434a829704d21a3c3838b5f06ea51b46cb84cf244e1e5c1958a1f22fe01821bac3e110521c3c34787070d220dd4913908b0f4203743d5508b8d1e1a4491383e101b61eae5298b3086eb1bb48458c4c86e3023414b923e86571a44c0d422591fa0b1a046c08d044a1f1438787071112294c195879d31924662195c08d24ca2c64529868f0d2a08943de88891e2208fc38787070dda0dc43d0832b23a203646d6432b8e1e1c1c112808d11120dc43d086ed28ee499458c8a4f14a2294c3478c430d2a1ef4788823f071e1f1441987ab06ea04fc8b38b7f1662089c05b855d1ad635946a08c0908ea0cac85147ab844a1c1c04687bd11121f14364926516321a3c62188550fa60efc9a1842b318a11045ec87ab079f4b4cbc595e286e3089437686c90d1e310c046926516321cc452987bd11121c1c42a840b0f8a0dc45bf91ab166247441e757898d1e1a54c5454d799a613e46f343dd9a8a0ae46a44375811a0dc63839788811b535c2058c4f0d1e310c3968a53300602341b882250e1e1c1c1ec83dd166220a45bf837523570c8419e833916322d7c11392d3053a46aaa6bcc4f14a61a3c6219803011a0894a6b83d907ba2cc45bf9859067a636ac2cc08d300620a4529822507ba2cc4627870f0e0e0dd63d085610aba0dd2c01c08d06e21a3cc01838328aa35dc6218b7f044e2c64627808d30060e0ca2a82250e321c1c529818f288e0bac61898c90bf2223461d580386e21c643e98dcd30b2600c0c184072ec7313cbb18bd8b0070dc404694551aee373438c8707300561661b88dcd011a1c643838385189e35dcb88980399ba0bbcbfdc2bf16315c4652987190fa61a54349944f080e2f642088b1901f6023c01355c58e1e1c1c3cf88290f4153562148c4f1b323732a3cccc51a8a0aec6a054758d2a1a4cb885471847e0e04176408da9aa023460c944730054d266828ce5033a34a2981c28b04cd22be38c8707287d0236627808d115e535438c870726060bac04b8c09288e17fc618530396fe313c3478c4306e22c64969897d13a240a2457c08d29aa1c643e9868f0e0e1ef4c5d88af071a310c6278b7f01ce435c81a8d67044e2c648afc08f05dd40d65bf870f0e2e1f4c383976308262f64ae28b18915f22bc20d8225115e023481a48afb17653543e287d3115e10a40c280fb031e47d4c579749315a0ef24bac28721cd22bec5d841721511e4e6cc8c4e8d9f1024214447780ae016c107432b84f609fc6b1408d8f8a1ef4195883528fa03f411287c50f7a0cac41988350f2a1a3c34a94250dda51f4a6a842101f60232195c32b044a1c3c38b868f0e0e1a5423b879f2616516c28598ca88ef53543e2870f0d1e1c1c34a87bd0dda1bbca12882728f21e8403083cfa3ba62ea195c225065e0cac33a86ce865f1f143de88350f2620ca195c22506e20caca6a838f0f8a1ef41978dbd106204cc3cc8dab14a2293c13f80c708ed0cbe111868f0d2a51f43cb94251886313cb19897d13a26164266814527890caea6a876f071e1a3c34a8d5b1a8e51f43cb86ef284a0dac6a282b704fe0cac19782f321ce4d0a1b8c2250f8a1ef43648c4f06e220d4418888d317a25d43cc934922be0f3a367c4cd29aa1f143e980dd02920184142989d07790f3e26682250ede1f143e9868f0d221a5462486cf079e08fc848805726050f3ea6a838f0d221a5415b947106d608dc197934328c6099c17993bf0657351c6a283cf115e0caa197c4cd027e459c0308d471a8a02dc19783cea8e313343e287d30d1e1a5412090a528ea4c0e02d83bd0782635cc669470a2bf1f1436487bd106a133411288310f321dbc3e9868f0d221a5498182410486429413782b70782635c6248a51149e1b34bfd813322be625a981c7c50d921ef441a822510621e644469302b12f36843588d7caff735fc3588db4a6071334a6a87c50e1e1c5c3e9868f0d2a05141c593c5047e424458c83bd0782635c07390d72ff64c0ca8780730a6d4c0e21587c50e2e1f4438c930300fa2f641d581e130d210442ce8abd0336372abfdc7c50fa21f4c3de944f00d64c0cc4b845b17b2079408f84112dfa63046e553c58e321c1c176823701b201829a4c7c50d920dc43de883512ea133411288310f3262f4a6a838f0d224d24961814503164f14bfd806104de516ca588a733142522abfdd4d50f8a1f4c02b80d901a6439c1de83c101ce47d41fb98b2a78b051426694d5278a01848b680d901f606148fa53c584ae0a629a4c7c50d920dc43de8975044a20c43cc98bd111a313c38c8707314e1f6c39698dd081647144e991791632063cbfd87170e0e1a7c9e29348b1bb2dfcc6dcc6f1631628609994ef018e312452898a0a9df358c34c8d9e92eb62f411287c50f7a1b241b88831111a20d4a6a870f0e0e1e7cc5d813f29de635cc68945b12e963663308df4b1a31a3c34a828d22e608fa4bac70f0e0e1b24112879f0ede1c5c348869512ea0a1cc68497594e61b24a5798bb071e1f143e983bd31a625d2c6bc6910d26168425358d381b66332a77c7c50d92) (ReplayFast.packedGroup 6 0x72c0f090d71a9233c40318133079702ec04ecd8501390f261e4808b1b6202343e9868f0d221a543de8033072a04bc6c0826904da0c44832906904de0a2c6788d9d071a373405e8a1917162e3436692168793022c6d8832b011a1a4434a83c9079640d46c0826904da0c44832906900b60a2c6788d9d1ace373470e8d1121c634bca278ccf0576019448250e380d206a485389029c3b039c70e5035811636c41e5808d072a344407381391c3b04840c981d7039607846978d4919e202eca708d85a0da35f646d81f8865700ec01e832a8f271e4cbd98793197a49945bf8b19081a20ec5ec4cbda06a313a3c9d8b902ea022c38c87d30d1e1c1c34a87bd071a088c5af8c430f261b24a129265189e1cb4b88963305da58244be8321189a26c453fc74f0eed1e4e04587bd0f8a1c1c41a945b10b6306438b8707189e181cb88850f18111d5e6858d230d62345a1bad4671a8505d604686910d2a0bcc136817508ae0dd46c24175811a0bcc38c87d30eae05d420398ab0d221a54136868f188638746b08417244a60423abc6910d2a0234179826d14a6387458f845d1b0905d6179808d0d220dd452986910d2a0234179826d1b0a35f422e817507ee102c04587c50e1e1a3c38386930f7a29fc0138793163232143ab879d0f4220cc26894250dde358415d8cc901b205141c3479385e61e4a53fc691011a1a54179826d1b0a11740ba83f708161f4c53f97010eaf1a446248757011a1a3c62182f30d2a09b46c2845d1afa32f438787d10e0e2c64642829d1112313c8e290e313a6265c8e586c90f3e4cf42a38c3109aa302253fc08d0d221a3c34a82f304da35f404587c50e1e1c1c3de883110661e4c58c8c85284a1e843778d610576332406c957e8f2702343e9970082eb1c643e986950d26101c0ba817114a6009a195cd11072a3602045c32b011629fc3c9808d26860caca5291a501161a3c349945b28ee123449d84a9098e223499a8d951aee385401a802b1c1213bc327870f0e2e14b43388d5b026a03249c4518f8c624a5a8bac05d00be0f8a642d8c3189929fea2d91ee8f271e4c045808d14fe017402f83e30d1e1a4cb57848c94ff51dc0454a779ae6353a3c9cc4f0116516c19591ef14fe0cac045870f0d1e1c1c349888f0f2612fc24485470f3e0a4c38b87070a1a035c8494793b172223c53f94a5011602349a1832b0e321a3c38386931b2232142578a77231e1e64263848909de140c2ae82eb21260f7c3c98d73026a00dc8d2944b0d6233746bb8dab018645d2a25cd611afa33240639175857641ca3c9c08d26860cac38c87d302fa062c203879329aa1ac46c04a77895e00dc3b7808d26860caca5291a501161c5c34787070d2614e424684ef0a1a29dc0c48d7294ef04d433180c914ee45d28c7ce090d6236326b9cd430d62356a642ca7f011651dc2638df50cba511c8c78c8494ff022c046934306561a3c348869300a600fc53f8489143e3dac4474a1f943e3882045cd7301160e04a2a408b8d1e022c6214e17896e12f46f5408b811a35cc91d808b011a4d0cc6a86911c2e35b43588c489c2f1c3c383832b1c2e0a4c3cf879d00be35cc34886931056129c1c190a929094d0e3488695285d365e38b8707303935b66f286991ad935ce19587c50f7a365c41794a518324d0c6cb808b0d1e310c34c857d1ae54d0e70b888928961c643838d6b1b864d0c3cc949f05de5fec669549f8e2e1c1c0c1850728eb44e462953439b8635ac38c870705d24d0c6cf546d8e0e1ef442d544b9c2e22346cb832b23dd365e70b832b0e1e1c1c4158d97099a1e6a6cbc14b0116385c195808d0e1e1c1c34886950d2620ac3cd879d0526037c1349523070e009cabe8a7f143f365c3588dfc81170cac710882b0115284658f964681170cac7108e17011a2844045805d111a0f8c0298a1f01f6435ca2393c5a67e314a508c32b0e321c1c14782931aee36ac5088dcd05d24d0e15c8b1894230cac6f78e150512365401a82931b560a3c6bb826f096a0e0c854818b031e348c6ad8cdd0262031c15d84fb20e5022e70b808d0116284491dc1432a892846348808d0d2a09a41958d951422050c91d83e29423023438787190d2200e4bf88a10a4771c1c38c870f00c20cf4aef93c505d1022e195808d028655141f186950d1e08fc0458a5300c1022e6e68d7701f651d4045923a943f0cac71088891c2d284650f8a7f0496284270bd4a51c2d4cd68538c4ca4775fec66e4e179c2e3134195882b214e37bc70a857d183146ae1499656a32f38846f886991af145fea458d5a9c2f0cac3478e211be262d46bc4b1f82e205d486b43759c3a2d7a195c08d0d1e1a4414b882d10520cac1ba945d2896489c9e69131099e0f8c70b8385163e06243414b1f8e2e1c6438382ef0a160d1c7068df119be36b427b8b1e9c2f0dd414b944b011a551241dc7190fa6633a1bace1706ea45fc3878717107545fe70b86ed10520a5c3e287bd232e385c41483750656428e41686829c3b606c5d54e17865620a438391b686570cac61d47ab8e1e1c6438383390632034c3d043758d1e1a4470b432b865620a44168691011a1a5414b82690e1e1c643478375062e0c7c06887ab20d651b470bc4cf293d1eae38c960e86eb0cac38c870f0d22023434a829704d20dd43d587970632034c8458829105a))))) (q (q (q (ReplayFast.packedGroup 6 0x375401e8ecd011a3624379839914091eae98c87170e0e1ef43d58d7d8312062c2878b1f90b6314a3d5d31903262e1438b87070f7a35343d5818f1b86216c58f8d7d2ad9367e01c929c9afb35f41c7812d170a145c6f28d9f03f6464446f8587123e37ac6c38db3294a4d0c41694b1234a4dc46f74d87871e04b434883951b0e36241ea906906da35aa6cfc691170a145c6f2838f025a00cc32f8deb1be2209c4158def1b6612c414183951b1244bc83494b09afb04b4072948e9ac3230c6be4b1f819202ec6b08de68f57064c6a6812d01ca05345c28cd30322019c06093390f560424a7588c5134e234404185f702b11eae1c78b1f0f5636ca58fcb1f1b3e0a4caa247ab87261eac0f38dd4a673334c5c294930cc2197c6f38deb1be2147441587ab1b654cd64d39534a633059489c52c98f324df290bc195033a34cc8688cf4a397039c86b516f87ce2f3a8afc0e726312e166f6915f1a66176c38b87d10bd61a3c38386950f7a45bc932936910b6090c0c58d6b1a9a19545c2516f8e2e1c1c8b7850f0fa2469e2f58c52970b328c5c28227165545be6f6915f1a66176c38b87d10bd606246a68655184d457e8af818319a5457e8688cf51bda05f46a681a50caa5504836973ca1cf195409681faa1a300e46ef50af9bca429e348869330fd40d615b82bf057a35acbc48d9e9c3b0a1c18290e69acb066c0cb8d649b3b019c06180809b0f1a3c348826f050609fc6f78d9f0f2e133c3784d659bda358628e8cf4997b19e46f84b8b8612540258fc68f0d2a0adc15d93391ad5284638b870705b6284253fc1c9041d29ce06481fa94a3160434886930b0a162c6f598331bc928663588dee9423141c99647ab99ea01940c987ab11b641b4a9f47ab8266064c850426d8d221a54134826d20d2240c13782f30f55241601d91f48f5735acc338d9e8e5b058486b46f38d221a5417982f904da3622366cc29044e2c32342c0bb018e33b21e4c7190e0e457a195d035032a065c671417581ce3432045c17508561eac0458b5f011a0cac38c87d3157a10bc8d38bd8811b1c3c38c868481171eac366817508560234387871916be0f240458685807200f418f43c98e1e1c643489069296e0c5a045c6850d9a32f41958175011a1c6434787070d221a5404583910de6359c6c094c107911bce3668a1117b21eac5af86850e321c1c214943f0d0a313c3478c430e5a1b343798b7e81171a14627868f18861cb43668cbd16fe02345088bd90f5605d42158b5f011636c421489050de70c8419a8c4d2b5e434437949058e1e1c6434787070d221a54349831705d609a4482809700be36f42448a72942305d421587190fa642ba3d5c32b02ea10ac38c87d30f551b36195817508561c643e986cd0f5710b421c8abd17b2294c58f84088d9b2d7c0ba842b011a1c3c38c86cd007a240c18d80fb28ad1b363e9832b02ea10ac3878719062e0c7c01c8ddf137e03ec86b80ad29a22f62342c32b02ea10ac045808d0f8a1c3c38c87bd24ca1b343d58bd9085a294c5af8831120a0c5c18f8b8d01a21a123d5c69524ca1a3c0ba842b0d9a4b2412187bd0656022c04687c5079220c436487aa8d9b1b34508841f17b128460ba842b0e321f4c2008bd88d9b1b340ba832b085a4994215808b0e1e1c643e9868f0f7a2d7c444964f30e11eae6b28d77072224146b046cd8656499458c8b7f081a2862342c7c50f7a20c4419814516610cae0468baa82eb02345d5817516be0234366890317160cac04587c50f7a294c3428a7f142220cc52887ab066e464a53fc8af0d2231243478c43189e1cb4046890331560c84205808b0f8a1ef48e289d313121bcc6268795066e0ce441a8a7f028a516c94b957d31aa29cc1ca875694ff022c0468dbd1b2a0e5494b8d228de71a4462490a714fd1a163488c490ffa1a3c6218b8b189e1f6c396883d0d9a0c84195840b0d0a2f641a791c513a627444e589891376414437983e9053e2c6419a8c4d214e1dda528ca110f8a1ef404588310f2e1a3c349956931452846045895f8f8a1a3c34887bd313e20c2481c6910d2a0a1c13448af942200f4457437586ea351a457c70f0e32111c8b78a108d9b02346ce86cd1b0e294422c81931c3a2e2c195840b02ea1c3c38c868f0d221a546218bd90e5a1f6c1a788af063209a4482826f1b5633fc8e5895f0ede01a448148af9b3a29444578b7f011a1b346c384590e321c3c8f686950d2602b4b0251cb81165b92508c7d314212946457832b082e2dfa366c6c9011622bc19581750f8a1a3c3de8b7f0716310c8e588350d9a29428e5c6c901161f1434787bd188653bc871d45b10692946a2d818b29151b3606382810d92022c3e2868f0d221ef45bf8c491886293c52890a707161b3441a921728b604cc53950359a0e06a46734e1d9716313a457cb8b189e22bc1b587df06960cac205868f18862f648e2841b13a20f2448883729bbf1a54349807301d2009a6c3c70f0e320c5c4828dde915f0f941b58b8b065610a46ce808d0e1e1c6434888af20d2361a6cec17516bd2e2e195842517152e369e6965897170cac2058b7f14331c1c3de885324ca1a3c1a58c4316321f8c3988889189a429cbcb49058d221a543c9c28b04d10cae0ba98b90f260cac6e043c996fe51ec621432b811636c4195808d0792344494b80e70326) (q (ReplayFast.packedGroup 6 0x16ccbe291ca9a9b1a3c62040879aca021a3c4c0e52931021e03187891a9a339c34786932ad2345c0434b358f8a1ef441a40879ab636cc6a0827d005600e438787190e0e1a4434a8d510976516c6aa80871a8a530c3cf8dc301963754af88d0701ce435c035947905d62cd46ef8289297d377e34787070d2629dc25f97c509113756065895128b6355434786930cba1504277848c810f516c3e287bd106a00e434986951aa2021c0628cc500d6009c0738d0728b6355470e80d10f8a1f443488293212612fc6a78a770b6a161c60f40879b66350470e8d4304260344a2d8d5521a2356c6a884bb04fa00ac01c87190fa61a543498087198a01ac01380e301ce341c098939307320e3c1ca8d4b1a8e0c24149923b068a101c4428ca4810f350c01a8d291ab6354425d8d4104fa00ac347869300ce021c45089a72aee1232043cd2900ce350ca2d8d55026e04c46a38d070526424c25f8a771baa13bc854836b0706021c15f8d489bab1a4427c8c029b871f143de85bb106936cea5287c50f7a438a3c4cd4d0f1235726c4c29721251e26031945b00c647bc6c487891a0136263de87c51065361e1048ad09afb1cb41074d4d80c61a3c6a68d651276353a6b5c7170e0e14326b2c0631a2e3592396c15f0e5935966b280629a9b35340314d6583122b4a6a6cd170e2e1244387809b0a6134ce0e595a49a2f131ca3b4d158bb6162c4694cf581ba06bc0d881a919a2336c660866f19a704ecc664cbd8f8a1a3c34887bd0cf2156433a92271065319638787170a612e16347869117092ed625795e0970b1e5c8b24b1f875a4d0a569c7170d1e1c1c3498a518a1a12324f3ce21316e3832465ce111196160c2c28d16919737dc2c58d1c8f5704ecaa14161807603bca26408da6960202031c161011a232c0b0808d0f56018c482c7170e1e14ca031c08d02c2018c6f688cb8cd237c2031c9051bce018c06488ca80c7018c68a8a510072377c699808d0c9e4644465c8cb1a99018e4828de700720584046864f01ce435c031806b19a6535c0628083116e2554a908de51217130cc6b490582c202343d5c6731be10586046864f1bd6232c6a6813513ce2b4c699890502c2242c68a80e50f56042c570c8c32e79242e482803b01ce435c0358cf51196353405d8ad31a6624140b0808d0c9e37ac09a9580920b2b4c4658d4d19a6030458f8d1501ce24144658ad30fa2353466980c1163e345485487170e0e143c69985f126d22b8438c92231216039c01c91df21ad2c7e5698d3313ce232c6a68deb011a193c3d5919095c3232c6a68ad31a6635944f34ad393ce37ac4658d4d026a023432790d1030a060c67a8dc319a602ec81a80650102269c46e81fb034a37b43368df093cf37ac4658d4d011a193c6f384b90192279c69990d1030633d466994d71433285cac749e791963534046867d0e0e1c5c28387d10e321f4c0a685f113ce063ca36840702c218d4485c90b13e22b3c502c5ff159527c62fd860715c1242e4858ac30bfa2afa4f3c08d119635346f380c91bd612e409a864f19a6535c03394910106064c90b88b11a2a45ecb1c85810b8d232e04687170fa21c1c0c4817d0be2143c69988cb29ae37c43388ded0bb62ff2485cc6517b6054456348cb997a02323d5c5810b0e42ba0b0d217032e345467a803b2959023646580e702720584046826d288e1eaa465c161011a09b438b87070f7a3454a2388cb10b6314ca428506919702346f5816104da511c5698d4d0cbe16040c2818f1a66334c379c0c1232109b63e287d1007600fc2da408d82c216045c2869128e616746f294871a2a09b401c803d19ea36242908d4d025a485c05d86f31bde12c4358827713ce27c444b808d118634cc072810a8de7209c6f845218e2e1f440be85f115a509b60b08b850b3a3454a2381450b021eac0718ad31a9a485c136812d119509b60b08b850b3a3454a238ad31a9a1bcc50294731bca1c5c38386911216248c1368c7918a62864283850f1b66063c6c38dc284db05845c2859d1a2a511c5698d4d0de6281438387bd10b614840c78db319a60e54060826d1b112b4e38b87070f7a35f23d5c70721ae03fc99f936918a51bce5028161170a167468a944728e637940a287170d1e1c1c34886950d261ef43798dc310b631e46298507267e143c26680270312036404b80e301f6353403082430f5628669a1882d14323622502c70702c22e142ce8d150f7a0e3c379885b1b86511c0a287170d1e1a543498c530a0e4cfc28784cd004e062406c809701c603ec6a68061048647443d5d21704de35ac6d9836d2af11bce0b08581031606140c78d4d1a66334c096921701820394033810929d6560c46945218e0e1ef4415885282c305840a286f282c30584b1c8d151bd61484a239139007e05f46f28d4d0b0e485c32f8ad28de71bcca2380530bad1bce5c281610c9a1c5c38387bd0bae13342838c5310fe214a290c7170e0e1ef42908d7d1a9914860b096391a2a37ac5c287070d22485c32f8acd15b62b4c2fd8587158a14846f24161970a1c5c3e887190e0e1ef40b0803b0272039ca7a81e321ae01f4048818f0be22c7a0b0c6910d2a1a4c68a808d1a661eac02e805b028605040a284a71b66518c6a68deb1bca09a42c38d89072a197c5da408d970a1f143e980e921a205840ef90d719ea) (ReplayFast.packedGroup 6 0x38746c68213007201ac86b80e300c611cc5088dc70e321f4c0b08dd7080207dc473822b14a23462115c043008a02dc1cc938683ef084c02280b70d1e1ef4116822b056e104c20680992bea2fd20b0c17502c20a4c06486950d1e4c2c0888d6f1b8638746c68213007201ac86b80e30086011405b83091a124c1c05a8db31a320adc0c981e7212608ac70284c311ce380446185850215058608880c902ea370c70e8d8d00c611cc5088dc70d2a1a3c9858d6f008601143e986910f7a36dc1c6836d171208b4837891d079a52cc1258dd706122cea088c0bb022224c40ba86950d1e4c2c674870f0e2e14dc0fb950b02221a540ba868f261602ec674893103ee00ec67b8b8519fe02dc0b088f319d60a1c09c806091e7018c34c9503128241bc396c22d0b6b0dac854416182221a540ba868f261602ec674893103ee058467b8063170a33fc34c87190fa61a442a685b5163e26446758cf1080e540c358894117a641bc116840d2bdd16d60ba8b85166907de05d8cf700c605d45c28cff0d3207d43e287d10d1e1a4434a8ce311e6014c266854b19f616d42c38c97191e1ac40fb8ceb15aa26dc39681e891e702ec671806302ea2e1467f8699016e1a3c34888f319f652142c38c9714ce1ac46758903050e424cc5d48f38176338c031869902ea011405b868f0d222a7c67595030d62251c53d88f322d24d3c6774a9f807a240c8b498ba937f010c02389be9263018c0ba8b850176044467f86950d1e4c2c6748699016e429c260851719fa00fc031868f206624c40b098d719ca33ec2ed857d18ed24c667e81f50f8a1f443478ce30b6606848b498bb19de240c6758395153e07ac0af944c8223044401c944e84a71fe41a783f0822324c40358175170a04445288d2282231a540ba868f26162e14035803921ae038c498851d0a322fcc05b825303360442129ce1d00c61f1438787190fa61a446968d2b1a0a34d4a8182131a121ac44a3887d081234c45e988f3011610d49c541118d2a05d4347930b170a01ac01c90d701c624c428e851917e61f4c3de87c50fa25bf470e8045016e018c239870f0e321a446568d0910fa10246ba808b016a0bcc08898d50d3235b4a818d690d62251c5e988f30862094a088c5190a3a00e403590d70f8a1f443478add0c32183c56a8ae50b5e04442a2916d06624cb2684c1e1061202d2656c0630d1e1a4468487570d32176c6564d7580d614740fa8a5103d92fce3e987bd0f8a1f44b7e81751c3a010405b8063005a1c6434786911b2635d469e8d1f1bf2386c1098d7708c21a64358950315da32b44a081e1112610240aa8bf2970b133c5c24d778326066405a83091bb524c649881950342147469e493182ea01ac01c90d701c63874021804700c6147428c89311b26362c230858b137f55c408549318202038c0ba8043016e24c4a44810911960e54abf82931b76162c6da493182ea011c46488c3128a236c4988df90caa07f2498c10100c6118424995030b16232c70d84cd17091a1632a85db0b1624c40854175818e26fc34280c91b4605d46bb81a11b3535de0ba803900d6435c0718d771b3714746d34d778caa07f446d88c3291216042c590a71b4105d601c806b02ea435a65bc26f05020a0c13e8cb71b35021e063820280c7018ca2d80869acb0674aa34d4d895a44b268ec4b12259345e1848db2999b1a3c34a94a12616469265bc7190d1e1c1c34a8d6328e251525c5c0d1171532d6ace88a099032b4c58f94868de31a3c34886f098fb0a0413c827f1aee52946de46f1865e1bc259bc70f0e321a4434a828904ce09a483383a701be492a599ccc7294a3332528c03b239524260cb9612810f018c34786932ad2021a194c20312120ca2043c0631a2e021a3c4c1950f1126fe06380c11995122609a812d1a39021e03180870e1e1c5c6ef9476810f2cd40318de7010e51fc0fa87d30e0e00e4a3b805923de2ccc24490d700d601ccbe28191070629446f289be95a700dc01a8d8a937f0d1cb458889137e10a2528c70f0d1e1c1c348879f17fe294461a8c370d9630ca528ce0909f23372244c06328ee2ccc2448b3523de379c52895c501ce38743e287170fa61a3c34980fb091a45d492893070789294638387bd111e216c38b868f0e0e1a4c0c78a508913021c031848923de2b4c01c86930d2a01ac013947f1666221443f94470d1e43440738b371aca32043658c7d194617f465a4c81810e51fc6408ca70bfa32da59bc69118f12b4e56980629667021c8f781f50f8a19f45998deb01152cce8f7888b0d222ccc62380391666511c3488b370bfa30aa59bc69118252cce04381f50cfa182c8f7913b13b6226c6f28b371a9a018c01c888d0e2e1a3c38386950d261234b4e97c5004e2ccc0c7883a96671a3c5998d99109a1f746084d9981f636626a6c06300721a3c3838693238a102c41d8d99091a03ecbe290d6966f021c0fa867d0c1647bc89d89df1bca45e401c888b0e0e1a543498d4d1bda5f1401380fb111a2df43f19025276e2cda6f6c0630d1e1a4c2464de580c61c5c34786931bc935364458d4c9bd721c47694de780be51da6f2d2510919377e25f85309bab065cb6695d89b870324a634db38e1e1c5c05a81e70a59359669f8e091a465ab470a94df1bf5122601c87c50fa21a3c38386910d2612fc85a85270912))) (q (ReplayFast.packedGroup 6 0x63c20387d10e2e17c438387bd10b6018c3e2868f0d221a546a280bd0196339c6a880450a3203ec6a780f90afa355408694a5214a090ca3e83c106ea442c6b98bb11785043638387bd10b61c641748d4107ba2c843398d5c81f3352438c870701f20ba46a083dd15fe2c942078b0481f31f143e9868f0d225294852947d07820dd453b8bb2808b1a543498d9e801f03e406182f108025214853800f1b4234346d2858700c611cc38b87070a1e07da007c40105e25214853817500d602dc03184730d1e1a445c2847f001e0e3c48187571a0e35546ad8a771a9e161c64b94a52915003e23f840105e25214853817501f202e40358043008e02dc03184730e2e1c6438387bd001e00f44ba8e1d19ce338c67d8cf70b0e41ac0c9810f119a25a42e394a5031662944578ce905de33c4287885b1b320afc58e400f88fe10045c282f1290a429c0ba806b0086011c02280b700c614843ab8d551a8629dc6a784610b0e125c0868947001e09423abcb8523de41ac14987c50e1e1c643cc91ab068a4994a5a9715111d148623f8401170a0bc4a4290a702ea03e405c806b016e1f143e986911a0e338c3ab908b20d60f140e888cb176d11fe2008b8505e22cd2200c2f102ea03e406180b9018a01ac05b8d511a3233e46d18e1d1b1a11fc6db98bb072a05047008d190f8a1f4410781d1080111fe70e8d8d1c0234643e287d10fa6051c845820f1bae0f140e88399080338142d9858517390bc607c80c30172031405b82f119f2368c01c8401098645a43e287d30f7a10043e58691098647f42c080f9018a0bc4a398e050186368c05c8cf91c3a363468c81751b6e62ec1ca80c500d635440a480b919f2010c05b87c5041e064c0e781c3021e375cb918d37118a022c072806711a6234430794cd02ad100607c80b9018a0bc467c806b1aa205240618da302ea1c3c38b852d03a2452a178c2f101f2030c05c8ced0a3210040a484cd02ea1f143e8851d0b72175a178c0f9017202dc0ba840105e2146401f90a728e633f467185810292010c10781931afa564c67242f1899a2a7c23f8b850f8a1ef4418806308e61c5c38382f088ff05241078293099a14843cc847e8a431c3c38b8719068a52d4bfe447f9a0200e48b4440181f2030c05c806b19ce351428e851900d62e1470e8a771ab6353c01c8d0700c611cc3e287d10d1e1a446ab85b90b16325ca45828d028a45b20bac0f9018602e4062806b00c611cc38b87070d2205d423f84010cea429c3338d0719ce35146a78d57170a38742c584fb14ee143c62e4401818a01ac200447f88021f143e886750cce564467344019aa219dc70641758f8a1f440ba862d0b6505d607c80c3017201ac0318175080224c449b852108fe341a49bc0630d22355467d8da50cde2e1470e88cb1b2213ec62e493180c611cc479c7170e0e143a290c64f018602e40358043008e018c34786910a42339c6a28d4f170a3874230858714ee125c62e8c97127e11e44b085c48a43018c23fc66f119607da200c17501f2031403184730e2e1c1c2858d191bea38042c38e0100c607de27d857d18a105d632780f901720314035804700c611cc38b8707214e142c6a88d1919f238042938e05041211fc8688d3681f301ac66280f919aa07dc2008cd7017e32fc1048174880319d4200417581f233540fb81750c9e01ac66280470a4219dc66f452180c611cc38b87070a32142c66d8cc10f8a1f4466c85b308fe4344661447f8b0a018c34780e5035a526456a8479158105d60358cc50cde05d2200d485214d0bc63cc850f29f107de0358cc500c611cc29041758a4e335c05f8cbe82c340cc6294111ae3a16ca07cccc100d633140238045016e018c23987170e0e03e42c5858719b633643358111197e02fc05e8cd7199613345c28a9f19ba3324358850f0ac61dbca8189990da904460358cc5028202dcab040f980c6118466080f919ae02fc65f90d1198603940888cdb035a26fa088c0bf197e01ac6628141008602dc03181d12b9246f466c40f980d6331403184611982010c02380f9197e02f46658b8519ba05f466180e519ea042c46288c9119a24dc4a28969092e1ac4664803d12060a1c8fa98bb05e20f1c66c8b330b8e1a64b73860108fd03e60358cc500c6118466080b721a2330c07289bf21a2330c0a08193035a566466d406b808e018c06080bb02ea01aca558cbf170a387466e8cc90a32335423086b101f233048688cc301ca065408884970a6a5222088c51919aa162c28e8cda81f3030403580bb197e00e4a6c806b018205d405d8cbf1c3a3324a558b8519ba146466a86b10072018c3e287d10e321f4c3478691198604e407c8ccf080e2f4c1f38cd103c20eac28e85af19b645b40cd828d15da1a6466340f980d603040ba80bb197e387466494ab170a337428c8cd50d62018c34786913156331c34c8c3c80d704446e1803900d6513c52880c9022234640ba80630d2a1a3c9858d6f02c21a6470482951b8600e403590d7016e34dc0ca81f71186236c0fe80f900c21344a3f422b852a01ac3e287d10d221a4c18480b51b66079cab39077028a16ca0fbc0c90222018c34a81750d1e4c2c6b781610d3238246e1803900d6435c0718e1d1b1a010c05b86910d26042c08485810732559c68b8dd682c3032434a81750d1e4c2c0888d6f1b86) (q (ReplayFast.packedGroup 6 0x187c82d45898b0616242bf517d8056103cbcc469f805600b43f1869ea2eb0dcc8df82c6a0ff06ac09783932116552483f5147978e103c5b74e3d81ca06ac0ab4b1d9c7a13ec58e4e3d9c7e13d471e5135981a444e2ff8bf8a2172aac55885fb1559442672282bb1ef1439e3ae9704a1c7211cbb750dd8f9e0d9c1b282a72551432eb2a857908da14b285dc6870fc60d2c4dc50af8fa21f1c3e687bf2f51429685d986ea12b13348a35093a34606d40d18ed4a11704bc08450838c2a4a0a6a6c0371a99415e4209248a06b10e495546a58d4a4f2207cc0e501f1405e06090e6976b00dc5da43f18fee0fc26efc71d1bbd0226062808899e3516c6784ff39096498a0bac43f02e91bc626786f09f3b033c8454cbd899e32f2380c6390e013d9e26e980a9da7186c93e4ecd895655aa058c4e9016131c62618c7092eb11044ba424d84e20932457c63b115d3a76320982e9c4702ecaec4e118ae25ec237cc63f0df137e605c95ea89031cec2404df18fd649826f7c7eb27a50e363f5838c9bdb070ca0e4deb8c7644d26f3c7bb0f7a1efc3dc83889bcb1c94b2048ab8fea22aa6efc70d2469375e3af95c09bab51dc8414dc788423d9a03dc71700f5370e01695189b7700f4a694bf588ce4d72004c4d1052a266a003c4f7001222c40418007001a2fd26a6c0c91a9936de27b8ce49b6b2aec551841115091bd644d902b069a4ec437a83e89b670f141de80f32c7d368e0b7940321b936863a2908494ab180c3028a5494cb29743008a649b3f1f9c8654d9b8fce216a6ccc40b0f5d365e20f944494c329842fc85f514c92986530860314d9364e01c803f1b22006402984dd2612216c0c7850c9b231c1438585309b1b068c0da8ece9b1748dc413920e9afb00fc01d856f2ba935de0d1819f1ccd35d6027804d041d35ce32e8f5e98db1514904852f18da4de26b7c06308e6365a6b6c30d2add1a963b0906910061b74a28942b21221fac3524d5787621f5a6a2c1e5024534de71185c69a6b04d432f81fa9a63033c8354d2d827a53a49ab8121024e16ac9cb47918d72444a17ec73b23861a442e490ad281a0bf426e87909a5712d42be80089a53162c8c84899806a22641274cb5805232d268cc1950215345e05d8dd49a1322fc4a2809f001a124a682c28902860dec1f14cff851e0e14a07933699fb0734ad4408989f20afc0444cfb834a07ea67cc0290172225a67ac14501fe1fac99b84c9105a2074afb846b071133c60a284c90bae209440e882d2af60e2499b85712bed33be0a4866b0bae2074abd859307112a06bc1864c94032a043a38a0099db201c41a4ceb81661db4223922c99d313349644ce58182555a671c4b309763fca667cccf3051336ea938645199f0c440bb4ccb8e560a7419182c0953b2bac54e8431154933260eb8e9c998f00ac9764cc3830204ec07781c102421eaca0e80732b6a40cc0bd4cc18262042a058c2af016201f265fc55b24a132ee0309169052a20c2656c0df20b245a44184c978ece56ecb38942b2cc9323e39b86e326b531de1df89b7078131c62d094310046129a62ec01f09c65f14628d4610a1d2fd601684f7096648e25f9c7050e2a0bba5f7c3232c352f6e39396149787068c0da8ec6976f20045d9c887238d2ec6af1822720a242525c4c567126d2e0e7cb8e41057e3dca5c0c8790e0a214a59dc7e325712cce1d087d706ee476a592c75f0a9e189c9f94b1f8fce222c42b4b1d89f23e7257fc41f0e071ce43f3888910a913c621a8afe844b13c427d82250e052c163ad8bee95ff0a84b294aef8822275a576c34b126d2b063fc8ac095cb622c89d4add93be2624bf24ad58ea21dda560c29f20ad2a7e40186dd105d28463a887270f49266618183c0932300cc9084975855a4ba41af910904c62044b079016928f514c812494189ba143a49bc68722f923962b588e524f924c60d881a91da1240e74381ad1cb123b678792f71d9522be4059328811b019405c808d2bd51ff644598248f97204c3f583570f511d5e23c90248a4310dc1a6840f2f7d11fe01e80390e3e1c4c18f447d80be017423e8697281e03fa200c461009625249ac849286eb12fcbf542f180be1274133425182e20d9cb23422b805200c4a4b41f796be05d621b8b46821b1cccc2b40f9832a04b4a47408f901a471a020c7fd26c9003e035800f008206246834041801e01ac05b806308e61c5c3e887190fa61a3c38386950f7a06240c1818f1a52216c2f88d49080e03e498580411aa2141c05f84f519ce011407d808f17b631c41f3917f0456352a047cd49011e103c5e3408f970617f45c0404180d6003c0c486950d1e03e49858d41030634a407287d30e32063c2038d490e0e1ef442d804100c611cc3488b8522fe0434673832b00d207dc6a7846104a205d46ae808f1a8629dc1098bd3081e23b2047c7990d2a1a4c01e8903004e62ec04791aa84a334a4195868f0d221a545778cbb03d226dc53b41f780d6010c85385170b024d546ab4175801e0624035818f1a9235740c18d2901f20434673806906561f4c38c84070fa21c5c2f887070f7a216c0218d4f1a2a355c3368c53012e3662086c6950d1e4c2c031847303122e148bf87d303061c640c784071a921c1c3de885b0d223874022851914ee03ec5e98b89081e32ea07cc00f030601ac0c487d30e32) (ReplayFast.packedGroup 6 0x17e45df442d908e10b45af460d9c0e2d2468d8849108e1f344258b970c1a0e641c997d51b1e49e46dc4b499092212c3078b41172210ec5a44b41886210d45a0548b9c0e212442387cd0f861c6c3888ad1291616cc0a4948f8a66193caa5548b8c9e04ecaa58f878e361c442994f83908e212432643b7876e5432460d61311823b326abd0a90fd6355a7bfc7eb06fe1f5a139cf831efe0a041398f869eff3e0c7bf82771f1d3e0e13a828304fe3e0a7c4cf8904e63e42a40c3a92f4d51fe0e5940487870f0c04c547b827e55f2a38c305050e0992947d28f004d43de3fb90f69ffb3ae4787819d1ce1394672881af033206ac72c4e5191da065c0ca8e5e9aaf165c6ab4931920624c40ca819b1ccd240e7288931120539467368eb5036e3c52440c87f0fce22044298747068d393672884f909ea3932728cffd09f63942a33c47126094bb63f392eca21309ec13f8f72800f12cc0034b83970622448845463898e158aa30c633253d515e208829f0e6661ec1f450bba176276aa29c7eb0d2220449e84a2190062882866d0db2199094e0a88252a8a319fc33d944d828e0374aa8544b854650fe34787430e412bbe14f8aeea84317dcac7541d8e6662129fcc29f08224fe28b6c03922d9503e14682d5068d4fce10c823ca32b039425c9194a7a72abc55e861915614ee616582dd0a451256a8388c10929373e09a8dcea76f12ccb64853c810b12ac2308085092a132e4a488b6860f085c183803d09961a8c84882d921b6546a9c9c0c9034213e480b88db11ba230c4d393532a2d4a1e0a485d6a43320f49434931832e24c23fdc687069a210c3fd967f24f923e611391e911f24ad27abc76d305532563b6981693170d344c548a9869a22a490c4bed843e09a25f4cf5709f638ca306cbe90c1a2fb2575c0d100c12b6e5688adb15d6325430d8caaa7171fd4497538989ba1d942985387807600f41dd53658eca4ce29aec61726b310dcaf19357a05a611a9aac03d051601829a7c597078101061a58040a6870dd4bb4848ea67b433c8644bb1869a10345d84c878aa2152c0304b3b8e161c1401c803f0a6d2b6e59d8c8715b52cee30e9774928f10344a349c9869e0a7c4e44ad98fc21a7254eca9d086e2b624c5cb3b13164092796c2bf0d322c42646cf1f1e4e1dcc7964b4bb11654aa56ccb4b17812b4656886170c2a18446464ad195a22b8c3068ad895a3184c3078ad0969710bc5f84b3d900a5d344174a9995422e5c21f8a98951f2d2c547843d16792a4e2188a92954310d4216843315414ce640186db3025251e1a683cf2bc61b244958929106e45e448883c7128d4ca6760819d1cf14c6602f805b0bad10663f58359083256da6b7cd6f2e8d4c2630b9846a5f310dc49352f78c6219fa97ac7eb07b220c2976c18110ad4b2620f938ca57309fc8c452ab89d65bc294ec641282d4a2e22291c0a50701541f1527d8d964b4a0b8c36702e2100a93ac85710b21f0497a52638fca0d3437b52618c4e58ba925c05d24e924de1a689368233098c08c5135a26a17f43038bfc87030e0411e5249899648ee235848aa47317c407680fe82af019c0ab523585260a3c173522d817252e26e2c131095e161c2e34201872608046e2908aa32b04c42e391951981485e203938d0fa60d9c9544701835e023237ac40f0de916be2b7902f0c7216bc380521190fe317a8efd85b167e10c45a351cb81ca06a40ac51c7980a0c8c5a651af911648da8bec68f0fd21f5a844c357071941060a2955e9c730734b1c4ca583a6452a527c19f0726043a522c1ed194a07aa08cc7652c061284059844d063e0abc15596b7004e0464b5e4a41886a4be251ec28d071928be40186db144b1fa44184a218fce1b74856940d2dae466441784cd029632b250dc5bb0b19281e3aa9878940759d449d8c6c94030a14b6749ff8ae24ee24fec553290127ee08790412a8127e6038809893eb133c2b1483990221d94b6b9895094a4b54130828b0b5e47e427492570a6e133c069883900c116be96a98950516098425288110eca5b5cc2485af2faa047409f90f522da14da4f4c4dd284203444f2d0b50a612636191967293072104c0a497b872a03e24acc81723792456371879a8b13221462f410d8b1204342fe8a2891fb200441946b3851e0f8a086c58914821a2435989e5145228c43ee8607144a4fbcb558a2f13d21fec2b398191442245450988fd110e5b1c52789f50eaa043248ac83d22fa0d3448a48fd94824fbc5179819144223f449496ab13d22794016806312b2286c8d7928b140e60e44fa49598fd64fbc424802d00c6201c1ab83d9258a1f5c41885d50ba615dc09183c1051642244bd48fd8ace1f7441e802d12ae2444b53857f22fa0d3c2dd8a13258a286a359c40b005200ac4f28a291462181c9368a25144213842078411142627d407e80972d8e32fc11b8e388b13290452488fd14525844015802d0ffa1c2c3a387390e7e28044fc89ff0fc217ec95a86cb13fa26144c6888322a240644c18959140627ec89d85890d6523f647e8a28931f102c58f48fdaf22222cb0887e7005200ac4f28a45144a1cac2fd8a31246e215c51e840b256a263c47e9737058e0a7c51051a38ac20cf43d150f78c3e041c87b91a2a37f5f5caf251bda13e59824bdc5450c4e57eca0c817f2e1524364bd890ca347)))) (q (q (ReplayFast.packedGroup 6 0x1c5cc1994d7204e19ccc1d5027a9a6535c81392650e2e1f4404b91a6a9af534c813866924ca025c0c39474a04f221ca69870f0f8a535c43e86910d2660cc38b876f20aa4c642109027068a53661848176a9af534c932945b0e2e1c1c33481450bae014c266850b31353fc6a218c529d87338c7f894329d5f06847574e6d9d8639b47c754d5899211acafb54b3ac5652caa4fc13f172946e631f8c529f1f527c0d081951e393dd6a5685109edb0b748dc4ee99dd23dd47b6827d1f1d534e40f884708422562850d315041d0fee1fd87d30e1e5bf41fb982887f7211c3eb90a107f65974c1454d1852a2baaa66d47318c9531e26e9626a4ff2adc55a8a912c162a6a6a8cab70d962ad2490c1331241353e1438bec99cf1c1c38c82ee998b0b3416f872094ef1c1c38c82ec912b1c2c93f42e18e0a2252167c2cf05c102160318a7719ce35446a78085198937fe21b8dfea98343d429852f1888a4bc2171cb990a762e82168c2e305a152fe5e986cb17a1400602f8053305a073c8f84ff1896e12c47f84ffb980e14ec61c4f718fbe61ba719c1332a6d38a67148e329e3740042558ffa9d43067c0ce8ea09df73bec0cc81951dbd3bee78d819f1d6d3b9e0d381a11df53b6e76d8ee69dd33dd47b84edb825a04cc76d87731dd138a60638e289c6738a406580c31c6552d679b8f3d03723b1aa59c01f2d2d52c61fe87d69e532a441918a849e0f17dc6c74ec39d8606540cd8f069d873b0c0d08f289cdb1dcc73654ad899a2502253c52f0986129aa3cd17f28f22c42a55c22121e946c626e853081f30e4c07c4b458c9652f2476cb4511d93c96386985e9dcf04b40998ee69e0701a404f4f018d2646c275fc0c9006604b4ac295749cdb39b40ca819b1e013aee01684f52ccd39ce739819d1d7536360d28e56843f087c0134d4d9cca363477a44a78ed214cc29784e5094d338e06481fb11be23844528d4d19c539b679281a11d7d39460638f0291db23b47288e6d036a3ad2186c30d068102f605e8f02a93f3adc0cd8ee0a93706540cf81a11e4551be01f852e8653031c194543b825a5e040fc50a1908e21ac1f987d6817b032c05e40938126018280bc1a1202d3dd6140827904fe09cc7ba409d80ca0674850809d11ba0c8ca374f719ee209ce137943b04e53dc613d82831ee133e6b1691ff0bf22e5a65ac0c109f632d2050ccf920da0282634c4f518d1525e01e828700c129fe067813b14fd523ea478f1b036a3adaa49ce971e3e06a4771548f835e06a476f548b9e7e3a5c0ce8ee2a6433cfc0ca8ee29be737ccaa04efd8cb6198c7d44ea7a1263a9c7aa819d1df94c7638682ab05464a82046c2f901192bae01c8aea9b6f3c7c7208db71f3d0e1e1c380989ffb00f40304b459ca23ff40d1819f1cad2a4e5498b44a62b223c4009722a5eb3eb42c28ee2a54f254c27c853ca1034204aed845487a30e541e84d15835a34528e3ce972a8e390271fc7eb07be20d2717cdef300d38a671480c1019238fa714ce2f018a3ce2709ce131cfa02e47174e259c5238948e35045a08a3a12712c0c5017e38928e3ce3301723a12714c0c1019202ec71450fd9e2e3a2c0d48ed4a0ff201c97a50459b1a3d3a7c3c19d03423a52793c039019a0182781d321263a3a4a759caa308622af2705ce0b1ee5389e73e8ec7036e3cf2709c0c10176389a705c22d1f09082e105820d00c1381e3308fa698b7316c6174de99bd2380e30285f917f937a65ff85ff184d25064a085629bb31c2438d850c9b7318146c7d1c7160d27de504832313ed36163b396d69ae33c9c7b081951e0502f605e8e849ab303940d6949a9aa70af45834d39833a3afa68ec27920e504f609e8d1c9a430774c184d1d875a049268dc1972a8132a61ef8060993702f40618e2497c33c2c0ce8eb2978b06940ce8f06813f361404f4bbf806e34725cbcb0f06462d525cac0ef02492e463e3883096cb12f44904b49aae6048a043c087254e237a5a1c0d90ac52d062d4812895eb039483f4ae386d60f524cac807078118368ef8b5e85e31fa4822411182220bc432a86531aa50bc60888d590cc2381a088c1110ca60bc4088864f132a183432e8e12932b212438d8709108a55b2306c1492abd10b642387110e12211444788270f3d0bc6088871b0e2214cc571860d039e0bc43298ddc85e3044438d92570e2214b4248849b0a662b8c30691110392073c3e782f1132a211c57a842d17552bd6423884b17b1265642488450ca637746908995086a10c45a085f916852656424884b108a2f4c4ca8399172217e45ca4ae38f9a1f0c09d81490b65183638d8711291d044638d87110c9e381c30681110c26183c57a8ae30276047caa5853295eb381c42488470e361c444258adb17c244442998b65039e32a2571c60d0f9a1f0c38d87110b7216cc29984c302921f3c32780cf041e0bc60e780cf217a419c87e411185e237647038849108e1c6c388864f0a66073c0678ad119a61f343e1811085e3183442387cf0f861c6c38887090f7610ac2968533019e2b8c88881c9077e0f140a3828920ce55f483b82f1097e126c7018e0b042e37a482293151ae21a6464d4ae39c0e1c6c388853316922124423884515ea17e45714b49837206cc68d8cc31a711836a458f870392073c6ec8e071092211c38d884522222d24306842d178a) (q (ReplayFast.packedGroup 6 0x87a78bd3af0ef13b56392872b1621279626e937913ca14421e7caa3150a2a541e78ab49d53088c665426984d23c5c76a81ad1ed138ae75484fb1c55541e069922a84d309a40ca819b1e113d6e71a84fb1eb5412eb1c904b294d3fee7678ffb2cc2008c24554b9970652e2a6fcb530bfe2d72735c1a5034239aaa58c68119f13fd605f80cb1d2d3e3e06080829d13144485a9208978b2f147444ec59daa3da40db8e8a9c4f030c0628fa6944b59dc9b18a249c273b147134c9b9936384a7c3c67526f13b167c396891dc1220625b84b11fe909a676281a11e5501ee134807b21c918a67c7968c84d309a40c1888104d203a40a280ff0c5241042eb8637899a1442314c8010c5218dc33385d30a22138c937899d1be205ea718c4f909ea38c244fc89f1e99519e3eb83fd2d294d7e1c2941086ff0dfc148935ea8834fcc390487390e652c28e3cf9f238e13ec72041f1855607c29ddcb0d0bee2c3a94dcacd15d2181c5624b33966620c2840c8012ee509a631982689e3749bc7fd90809d87338ca198ec31e354206288819109163b3c01196609ff71fa43a0935b213e4cdc4184eff8a221d1491b850d09be122a134d4d304d13bae6078eaf982e17e46064b4591b6237483689a7263e339471542698c96415498c888100f61dbcb8e8b4521da270493d92292776025c1a38eaf105a09a40c78eea9d5f18fc03d931920aa1dbc44093bb012e0d1c7fd922910022d143b588790c96270493d90ed2e3a3abc293831121021d0494d883104d21fac77f4eafa45239ec7574f2989ba57925a2d0552632192c440807b27762d1404b971d0ede0d1405e876909ba14c4a3d957d1cf604ac7948f3f1e3e3c0c74b53bba692220267cc76f19f139467288faea69341042884eff88523bae6da8ab31fa619847a64dc39d3243f40998dc31c5a065477f432b86564d2264dc0c7193539de3a482ec9ccb04b40998eea9ca33e143588fa09b771c14bf040bd9ca202f269ccdbb1cca065c69c4e659cee065473248818c6622028dcc831213e0e22440c88100f656e48dc5327961e104c5bb4f0b9ae229742fb8a6c9ae3296c53a85ff14d1323606b8cba84d309a464681951ae2353c3b98f0aa6430a3c92652f18cc250ca440c63325e24c6482a888123714bc60a292f1099a199c2eb52f18c664bc289ad135182e301c2fd8c2ea5e3200403d884726323fec73991b89d9f1fac1c188309d0709fc8974e738fce398621291bc940b3a0c7398197032a39824f8c9f1159e281455f4e7ba1fa3b3c73d819d1d8927c64f88ac313e217f456350818ed2211c292807513824202923d5471d2d432ec2e8faea0eb13342b14ffb8ede1a44347989913cd3c4e82a971c9e0f0a449264e2d9cf638b404e8ec49d9f065c0ca8e6a9d0b1dbc5cb8f072c5937a60688cba9b773b3c74281a91e25353e9908f1e965b4744b5b883126aa0f02434caab0a762aca253cde91ff509a683a8f3e80f7051486584a72c7205146a7876f25e203a40c280ff00f6221c0a287690bae2fdc273932680f71fac59687690c7e18cc43888690bae36ec98c882b248e130c1a382691a4201ec29842698fd61da484e82691bbd4bc697896eb264f05143b48847110e205c40f85d71b762fdc38b84e509d2427c8de9305264d4bc6596887f094e05143b48d4f108e18fc319887110d2175c4159247103e1dbc98c8347028a175c2618dbb208258e462984dd0a224eec9478f250a62063c8de94bd2766519a5f6caad15762a14bd18aa2862f1aec1e04269908e570c0b392f1055a0c5c1348bed29bd41c65568ab32003180c79bc5f5185d3c3679b81ab1e193abe5568abb121717f455844a7828a432c0a2890b01d203fc0b2864b0ed2129c0ed9828965b221c82a44a78fd61da42978533094e00fcb2a95c720e1242e48584cd0ce64eb2485cd4f2002192c3b4890b265a13745fb8145110e175a485ceaf0c96211c0f58b2d0a5e242cab95001828a4004865c4cd0ce6175a800d441294e21fc7578d4f2eda06443258769108e07ac0f68039015e21ac22584290fd603ec1be90d721961f5a6eac511270a13742648dd508ce14b2757c6770c964a1c82a8817200139a61be87d6978b2f147578e68a9f301b404c41f188aa0ad41b081f0a4df516c94744e38a22007c271926ea34f1984b7145e9a88e17a48d354ef831e1442a6fc7d7004a15e2a33c3172c9e519aa39c4e300f92cb60f58b2d03dd03869aa831101c13cd67ca8f3503423b72947c7070e2e141a0b8d42902e24a3a6a7cd4f012e51caa6bc2a52025529e07397c2965b04fc5965473910e21fc813546797da0e32813d02717fe5ffc5fc5027a04e30e4850c607181d409e3008605182d36ee029804f0bad353e443876f204e353c82a93191b7660a40a2957d0bae1334850538386060d12850c52f3076529c44a4dbb8ed60d141704d4fa04e1dbc334887110d221b482a9319105621fca3386910e3229dc9c194731b760d140a2909501f6428486b8d4f02da02c2a33c66928ce534e26693aca8cf19a40a285d700a6209c98c90552afa5c6c40f884712b221c4434909f208221fc415886d204e42846a796c10322469e0b685e728ce1f5a6a7c4150ede0644a878d212132469c1a282a31a9e0c7a8d3c8950a614286438876f2141353e8348d4f0719409ea6986930d22) (ReplayFast.packedGroup 6 0x94e2188252939310bc4e449fd8ebe27f2510c7391441293e0968a4e931b1cac4c646a5807a1a92656c12d1a3132460cc81fc920b5334482427184e257b25e1c75f1e850e06147838096c719cc6744b458276634a57ac4e51c211e469c387908fdb1d4c94642258e6a08923dac7ed0f6928662668cac9357191ca1e4959884258823a1c74322ad23fe0628a188a431f7c290488190925b0a38ec8492e611c2642496248d37203cbda44a78e3e454a216cf9b1e3e06cc7d643cf9d22396c0d58e6e86fb3ccc76c819d1d190a66bae8bc31cb6067c73e4273886e1c72054c43f086e2a3a04ec18f04e602a404e882b105a40cc62989e705323752139c18f206609ca046c08d1f3509ce05482732956314a139c0a9013a209440285cf07065ecc8de884b1eb61c22054c09d1056201434d409da066063c04e880504e61a6c054926f094e3832054c80504e61a6c04e80a9031606141be829904d237544f84299900a1a6c2e7859318a653bc6ec8b611ff5027640282730ede02743de870728b620c49e69075031e3dd204ec18f04e6317c1be82730316061404e826905310df640282730d3635ea14cc80504e61a6c05489f10152062c13988050d36061404e8d7b0a9217442e7937500c23f94a8c8299298e146459085b90f7e1f5441891bd26aa0a441b5841707823cbc22c8ab30caa2bd204ec18b04e60614402869b0b2616642ce851d19360ee404e8b6110623b3c3f49661004659dc14c8d4f1d32324487e8a0518a609fc0998881005a13bc8c490011b850a6664d91c7168a38d2139c18b030a1dbc139888f053215bc31d85ec85331dbc0c58273053210b40c78b630a22314a139c299085a20147398063005a063ca2d8827295e061440f80a90b02530c7148425215209cc76d837d1cda1664a438897127e3b346fa89ab31b2599a1bec58106fa16646df8da686fb018c01694af290e3b0c44b98d9127e3b3214cc827100a173c054876f03160a645a18563009a034c81992d518a606144228e7310fe47d4073832b0116499438787190fa61a3c212841f079e10ac18d83bf23bd0a660c785390ede207c2e88827100a102ca5694ab111e211cba1895916c60e2c1be84212d9636ec3eb909710fa165421586bf09ba445c8b68299048e336c47f4dbf8caa2aca6a8c6552aa534365568b698bea2ac2596c52f1dd214cc01f95c683ef17ec558417583ee05d42198bd8879f35441e7471da6ae0faa384c8450e121c74a2c8428815302a40c781852ed60e0c415881d105a209459689e7237a36fc6ec8c52965b02a41c1966101da42a440e8b2d0c8e5642596c0a9070642a45b440a9831e02a2427c427265903865cd85f5173d02a607081852ed6314c40280a90d371a6c4228e728153062c4278827165a038405481852ed638a44028dbf28b6499421282732152018c01694c3295e064c76d8e611b4e195405994331d0a00cc6864e6180c600b4a5781930b32521c8974dbf908a3982596c18b015206149e040e1815205140c2976b0ede14449c28dd9099251dc27194ad100a062c7148b2d00722d8c7fd882316c246f43ea85970b2647e4924838b084207b47f28221145e038413594b1071e3cfc7d38fad1e3e3b8c32994ea96c71324a3b8827103e25641c5837d1e1253548714b2d8a2213246ec9477100a062ca56876f165a07ac2c98b611e36207c7344b6190462d8a054c1850ede133405495d120ea0134069864703d6039c8fa8b2c8e231c4438d8536965b168cbb5876f21521fac2128e691af502a60c2976b295a13340a288052956062c5b08d7b16d200e405485150a3245b43238c5f016602bc7f285b903da38443df87cd165a46f420b84569af742a42cb87eb071610841be87d71af62c825b4c1850316191c0f54b63a7420df48de409d9936349c6df8daf025e02725b0c1450ede0614a568805103e209c0c58e6922da4b5405780b30c8e146401c85392ed6102c4479315108e10ac0f085b90fa215cc4ac90370716108414c824711ff3b5463c8b2119f21d3c3bc89af135a226c47f89a916d22d848e28b629cd3223c42397250076039c854859723ea39a2a8cc7090e36143aa56c845100a39cca55d45b11e54f06323852f0b4207aa7f6c7e90dd620c25b0cb6916c13f964028fe510621bac9248feca6eb29845318a750bfa29a28e5d2552ac616e2867c4c92b3d28e60f4859d03dd28de51b8a3928653fe63dc974a813b33846af8d27013a340a7f6c93b0b713f9640287bf203616e27dfcf9b1dc60e4c7c84ee98a5e24148d9427384e63ba27adc54918a5399660c85f518612dae03491ca96d32dac2fa860316d12dae5b385fd16d537569b393790e123752716c27f1c6538aea63922908512d167328b451c563c0c7164b459c5a2d140fc4e359eb638d2745c5f5161138d674595471c6929ce3308a729e1310944474af59f7e3eb47958fef15ea3c227afd00726ea3eb270dc71f295538163b6978f2bc91a769e0869c9b4f38146d387731c35393e86490cf15a9392e34986910e2e1c3cc1a4e319fca3fb47cc4be997d2392c27a8e4e97d313e427d8ff8866738c45f440cb819603240638fa481973cf40658f5e86630ccc1988060a77703740c694aca7134eec58349e5a7122792a8bd3af29b617dc61486cb18554ebe60086cb1805087e01f95110942))) (q (ReplayFast.packedGroup 6 0x2741ae8377a00230521aec8050ade18ecba0881f07f5029e3dd92110f76211c2e88805013a19248199001182a1d74442919f2242029c2c9859d0f3a1e8441186ef277e45b4a33835d1cf617e4565435d9cf62b3a053d1210b322c142c9875d110a54f4402919f108e1744385870d0e761cf4b89842908e21fac6f7909708aa0ddc1ae835b23da20c43c980271662029c18c46498f7602743249121143e3052566d2ab2245287e3dd809d11ef1924890860318951eee81987bb11ee287c20f8c0d182e2e348894a1f91ee107c50f8c79184d287e5f687ba91ef2ccc3dd840b11ee287c6758739111242b466d8bdd18ea2b3466e8c7e99b7336c39c8889215a102c5568bc919ba304a675ceaf17ba31d43d78acc99c32acc5e78c3519bb1d549c54cdb8e7222248568ab1179a30ac30b8437140e276c8158425084e2dd4653d5e31619287e3dd9791143e2fb463cc603185d2fb65c685fd0bf6301a5f0cabb178b10dc5eb4bb18dc647625d7c83f0fea48bc89d4b8da39e209c5b042dd8e761b8c598855d012a0b725b0c73b2ea92cce3dd97912ece29ee7759001143f30e450ec5fd184d23de3dd9791187630643018c4e90f717f461647bba06602743dd8c14909f2f543d78ab88f77027461b86cf813a17d4616460d813a312c60a809d0bfa180c65345b7a05a2902291c7311761137e8bc902481db622c503409d81da02743b7852324ca0d045c684250e2e1c1c26f806308e6141cc55868f0d2224148198e1d109e02cc8d285b7030a42a4a8b806308e652bc6ad8e0919ba34fca8e8d228a47027407684df0e2e1c1c03184730a0e148cad98c528a570e545d745238ede223c3e287bd0b9e17440b0890489bf0274076876f099a037c03184730e0e0df60c7894086d3287c53d430da99e30ea076c0ed108a201473942dd86d21432165d58f269637e20b0c0391bd103d63f3842706822114186916523320a4c59940ed830a02740b080ed05961dbca93888f01ea166c295852501a20b741828301007216741be841b1eda1f3c6f183c51c1d0df604e876f201a173c26f8cba85bb034401c876f25d64dbc1a08e5d1ed9058607a86390b3a0b2ca93876f111e027407685b706f903d607a82dd030e37540b042dd8596549c3b7888f013a03b42db902f05ba09a483842dd8596549c3b7888f013a03d42cb85a30b420b743b6852d0e3642a45b08ece85bb0d0421090a88597027407680f50ede0b2c2cc86450c7218341848f2918a50b2e07680f5013a1dbc16e888f10de0b2c98b830929fd0b2e3b780f501da0b74447880b108e207c16591bc85bb02743b78c5f0c1a1db418494373102314a165c7eb111e21bc4238b2c81db03b43b79315013a1b3c0598341084203449b792eb0072191c4028cbb0f761efc9dc90a90b7103b604e876f0d9e02cc068834505260a1c1a0864703c2108416582dd100a598407580ed078216e450e85228d9f21ec0c3816501ea191c367487b81ea4f040c680f50c8e40bc367cdd518a518361a0841b08b516de0a4914a89bf1f043f586ce86d3137cb59430d86160c0c36342db85b63d8432a900685b7194c3308f6883e7202c43d40f58ede027426680df26fa13740f982db292e43c47148745178a549c3f388450a720c84205841f084a109c8f183412356595c186940f100a209c3b6831f077601442db90c305360abc8fc8ed50fae3c041b4848b01ea143c9dd81e911da01fc3068779135e23dcb288a84978b2114731886b85fe0c2c39042dba01a4afc97541f383e64efc3b782db2a4e223c714903310d614741be486b8ede02740f993bf05b6549c4478e2910d600e428c8ff9126320142e88a1890d740cca93876f111e0df6753907083e71dbc04e82db2a4e223c714864703e602cc9758af083e75d640f942db9c521dbc04e84cd26fa13bc435837d00b640340a492eb29520b6c9bb8d271abe33846b28d0290d71dbc04e84cd26fa40cc06f8cdb21e210ac71484dd281e207c447882710d6191471a83412cda4adc1848177277e1654b3190e306922fb47308bc486fb38a467593bf0ede027481980df19b643c48388e2b0b3214741be81851c2224c49ba8c7920b21ac45f04e2b95e236fa675c76f013a13349be8e69031a191c81980df19b613749ba880522d2425465d8fe50fd638ac2878ceb29fd39a63b7809d099a4df4323903301be13344028af103d6061c1fb937522d2425465d8fe50fd638aa578c80501be133401c8af09c531dbc04e84cd26fa13742ce85a11c5221143a2842706820c340bb4e63884e0d02714c76f013a13347149527111e037c09f803b0b463aac65d4e6198f21b2ca6d9001182139763dd8cba9c5316842ce876f013a13349be84dd29b20d047148e35908e317c4378f6c9c5353641a0841b08b6047cbfe910308ad2bc628c8ff9197518363a8874f15e112562568494879f523c1e74371a3be0dc4306449788c212ac24b4d8d8cb607ea498c9311cea067475e4931832e065473149039262240c99481a11b193846134851d21f937d646d88dd1186269c9a9810a995b03946564dc3aef25df26dfcec51cd63ac26ddc74126cd36ce3e990dc99f702ec67d4007818a001a6d3c751214931760488c5c9af71f546d94cf5a8b633d247fc4ad11fd3466210972899d3397473f4cdb850e4e0a498c14d1261) (q (ReplayFast.packedGroup 6 0x1fdc3098c6b13ba25740b485eb0bde159407b8a790b1a2f8424893a482d356e43fb861318d627744ae8d9b0e8a1d1c3859445108a05a40c885f1265a48e42b2924b0b1a12446c8416982d2179c5f0848f18b531ae892886317aa10dc55c4c5b81fe5afc02d924b048a19846598ff71f763df41b68b7897c3017407f4a6f8cc2316c28e8fe294c71c0c1ad4521979218045e3435b94f649b453d977b14c60d6c53d888f183a2f3c61d8c39186e2acc3fb87510a422ddc61d8ab3179e10dc60e8c0f0c0e4b145ff8ba108b25c3cc024a6394f649b41ad888f14de29ec5f08641111e29bc5f2851d0c16298c6da8c6b0c0631d65848411179131ae6278c231896305c3fb952b0b7a27747b28ead12ba06748804be186b6223c5378a7b0c8229ec1ad888f14de2f84424860317ca1474813937708b631acb1c909315592f861ad888f14de29ec62586411846313ca9589df1312139c6278be1109229bc5f28c6b0a2e146c22d845920fa0a8c8088c07287e311c9e786cb18810d6e53d926d06b5318e155984092cb276c493d02b1136515a1adc35b14f6318c49389652d52409a4b2cc3b183a2f3c55984370c3e259463c8fc4924f29ec1ad8c630c16249c4b286411565259661d8bcf086e30e45878733179e13c48478b55029a5e14813492794f60d6c6318c3b179e1dbc63a8ab318f2249c21b8f451f863f0409a80c909722594101492794f60d6c6318c390c1630ec5e78ab318f210dc28e8f451d36065c4934c6398722f3c2088c63161d2fb61f08ca8959f1efc3e3882e959b2cc4417435b94f649b41ad4a7997da2b3a1adca7b18c631fc53c835b265d29e65668a7886b758bc010801d14de21241ad902709c21cec92c8cdd0f8e4ed481b8e3f07c2155c283970b127614da2abc55d0aae018266ec8290ef61e1c371838d0e420864a124c7f94f6190463f43a18742116266dc28d254131fe63f8acb0a8e409a565cacb1967197c3308fd098ff318c53d8db518fe409c0c897852c72116ca5e88ec98ff409c0c1972e98f7116432f86611c1e3f8a63cc8492f4a116a63ac64114f531ae7f5865f1ea9318e6c1902698b7197c751819d1ded0e861d08cec97cb40147b2865d1ec12b3e5f28d731ec52b1e5638601159d2bc6424911e94df29bc5784bed8ca219543298f5c97cb197c330900297bf4bac9104bdd81763c0a599c0d913f12cb65ba841316192bc67b4865f20112b3632886551e912b2e7a4865d1e8d29e67a5865f1fa929be32886551ec9298e7eb865f1e990b7637682dc9473309c6418c38944730e45e7840f16ed287e74381b51da11e363c0878c941b1cf487c49a58e161c4c3d0460d8ebe151c30691ce9263608c77448f78f0259ea46cc06309f613d466b48b580c611cc04b88f2909f213c494487993ba213e48898888f7722d43c6c78d0e410f0e06c83c28f27380c62d463ba0023aba31bc4d1099a1e7a29bcbc3265a1d7c29b43f5899218da07ac063096e12ac6fd40a7900a029c3e883f517ca18e407a458994c629bc23c8a5a87eb029ca2380f485ab305461f8479180903d604e80f5014e5e4460a85cf28ee018c34780af05aa029c2e79477015e03d404e979106bb30542fa860118c50b56659847918d503d6053871701ea029c1ae85cf28ee607c62940f58c72448a057c18f11e5029e053979101e9029e0578c0f015e0fd407a82d5014e4eac61c83f98c0e2ffa16ac63b2241029e2e785d1014e02bc07a82d507f2303a16ac40b066a0b5419d8a0d191e29d45118a79239229ba1fcc0af07ea201421487eb0f961ea41a483f9179e2c3c18697a287eb0fd420f85888c1b56fc2984589815e303c0578c270bfa0fe60578c3887eb0fd432280af07ea03d42c48599160a102c1fc8c3a8b13191c1fa4471a28a23621fac0f52f22102c05780f522420fd461d914107f3338461343f5815e303c05380f507ea1e641fc83fb807251ba1fcc0a701ea02bc89085cf0ba2102c19d8c3b18722f3c58787dd2f7a50745d0807916a90fd605380f5015e28ec3af85c90ba220142e7833b08521fac0b08931165903d604e8c37015f02bc20f80f4815f40cc07a80af103e201420b884b237902be07a83fb015e164c629884b2b96449c1fc93a0815f0fec07a80a7015e212c6eb8c52815f062c05742dba1ea14ca057c0f502c6201405383fb10960b6c40f87830f1e0fd493b8a392f5e191c05797c923f24aa41fc87d687eb106c0b1884b0ba220142e783f307ea1f5c84b87210b2e15cc0f5803915d65d241468e1a85b703d420b80a7215217440b1864703d62bc416d43fb81ea107c1ae437790fe43b21aed0330c1903d61fd858907f60d7443f80a7100a173c21383410ed6481c43c85930b3248dc07a435d88e20fec42380a70ba220142e783770ade18ec6f591232ef20d7438984eb06625004b9a8455103e40fa1bbc09d06ed11c61fd809d11ee30521fdc3fb2f2211c2076c43701d9192626a89a488e311c432490331d5e180c2058f37159e31ec3d78bde8c9340ccc58447187f6029c32484708d9f0cdc19c806088e3173c2e884711d5d19261fd85cf0ba2029c8008471900a18f46be835d06770cec8b943fba0660fec04e8c4d0816213c61643fb813a3054bb386ce86bb15bc5668428814f1eec2c480a7013a30da053c0a7083e1eec2c480a70f76) (ReplayFast.packedGroup 6 0x30b248ac73712293a663f486e924653a462c1858b1ddd1a76392869c9d1b13442eb430d8ad60c324aac323169d15064aa85409d130d0c3cd4e87931226324c9c24b08761d54344834b0fee07fc4dc8993122e162c1cf4e8596ba10ec5d441ff8eb210ec1a5929303fd39fe3b396da9cfb0c8c5a84e738e560c8c14e82c49ccf4b149d985bb2e412ebe3448bae88ff1c4c38f844d1cce593c226963508fd399e2268e6708fd05ce15581728dc31fac73946dfa6f23a2224ec765093a1b7cb6d425b90061b8412d425984b21b84b374e75acf24d0a739cbed106536168c9882e823320446c281189cdb10c45cf4e6b8d9241fa734cfcd1f9616147764e67846a58d2731c76704be1b1a730c263164539763ee87df16e1394e3b2966e9c931f24419447f89da13ac23f802682f3182c21581792836505a723cfd71de616147ec43f1869a0fc271ac1010b212e1e3ef92188fb71f7c3ed8b869c57200c3f493d68fe30ab43f84e298ffe0d3c4dd4e1b8ec20cd4b2149bd972e30da2dbc4350b6e26f2708c7df2b2d29065208adda05a2b72704c4e129c52b0634387e11581380e7dc8e031df1028601880a09c070e547c6425b84b654426fdcbcf187610d45aa4def8e161c4c3cd4b9184aa0c525c4c7bf172127d65c489f51ea534f663f8f0f03723ad268fcd3d032a347a18ec0b9063937ae13a827f1f0937a6159807c9bab500c2f84a7794ee3dfc17343bb851e0eea6ddc27f05023ed26bed65723560a5441a4d7398462f2c2078b7298eb31d460b4d65ad0a1bea0d7c1af1a0606ac7334d5f96c22f0c9a697028dcb1b9c37280609ab70864c544d53898e59aa0d7c1af1a0534fe2458dbb24a9349e06e906a9a470abca394b8993ea2e22681cea51e4606a477c4a6594aa29924ccd407100e2662675c52d2be614ba670c361280d33762a3875f2a7651aa563cfe71ef63f047238f2d1fb92a664038a62887310e454c485190a21e3c447435b86b62b1a659c437178d31ae435845a93eb31aca4d8ec1034e3ae23cbc0df0f2e27d2654c70d0e2a1e7a63fc1ad03663b2a63dd6bf01d6507a63cc799111d31ae0cc81951df12f760cb8bdc97e302e45f0cb6b281654125c9c84909ce535c50643938726422a54eca951576103c551419d9d4a3be40ce8f52865309fc19449e5953a2fc4552843d1725142628489e497133c540d58ed096f300b489747c38f861f3c1df4b65a8564fccb074add886a43aa568c7452e152a4e3b6944a951f2b74c2345bf8b7e197432f8f4e94c71fac9e8409f8176027a51cc2df209d17a65498a8e845f08bc1c645e38e4201c4c3245bf9fc619847a8435b8c06181455f417384be0c620b4c1690f7a1c1c42d835b02e628e220ec8b518a50d6e0b487bd0e0e216c31d8173a88e05a61ad816902e6309c6078d9b0e8a17ec5ff430d8ea25e842f14173a4da05a41ad94450da6366c3818745183a2f3c61d8c371866303c5ff8b0f0ace1fdc3a887e108f210645bb841d2192217c215830d086a182c59183a116aa09740b9441d8fc21a1c42189df13ba45e44dd911b069e1b24b748ba088331a1c421834d2cfe40920b4c35b16f205a21e1c613317d05a60b483c3113a298c1ad8169078622740b18419083a0644854932d03d6182c5b2841d03224cb4821842b08325114422883f0fee218c4ee895d0b7e1c0c6cd87050e161c345c48531080e12441a490530bd217dc606489d82f2437a1e1c16906b622747328a6316f22b4432686d3288a211453c87031b361c14385870d26862e2420c83a1029a05ac88380e107862f842de865f2b622ab25f0cfff1ca63c1427d810715552e269258b890322059c07f4b8987862d0c00d8be0913b49b40b4c35b02d25dec44e4937908624da44ec89d16f31d146cd4b65986229be60485fb1831298e60d85f51815227644e8a2b8bee28a63008c0c913b2ff4434c5f517f11b4e3f3988c8ccb17dc58345e997f22e24600416986b651145318d9b0e8e1d140b485e9186217dc60445e98bd2306c2fb8bfa8bd3193456887f718d6276c81593890bd22ac42fb8aaa8bd317a456884372f2616fc1d084591ea6197c7f445e9979a17062fb8bc68b7f2dd42fb8b6e8b1b49744fa43a1ac720d461ab83d92586201cbcd416986b6366c0b48c0b0e8a18045fd416994c60d6ca228d9b0e461d1c3a281690b8216fc2de8bc914562fe45568a29182a30646088b09086e1d44a95853b0fee622c4ef89dd16e2262448c93cf0ef21b2436586d3064e0c8cb748b651736041c1a8416986b6366c3a2874714c6511463c87f70c2605a46358f6313c2148444e86650742163421b8f5108b203f41ab83d92586201c2f494e92f3516364348ab887433d241d08f59091e12340118be087432de427a840d160d05a61ad8a6302d2366c3a287470e161c14a2287f70c2631ac4ef89dd132e26244ae83a1032217c499696390aca1f1c2c684911b222d0c02f84cf2cae1afcb74845911da487c93f8ab887430d6cadc8d9b0e8a1d1c391870d0e0a298ca22884502da0e84b158fd5091a198453c8fff07860b5472987510ef213ec6a943a182da1f9c42285e70bd231ec88383c32e4e0e822f4c8072e750e862f3851d0a2e17a440a88070742383c7ef8a6f1c924d1c75141699b361d140b48c799832316e3008c0882d3366c3a2870b0e0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdf21e4d5f5265d00c60188e1d15a50116044806308e61c5c3838045030a366c0c1850f204d0116022819100c611cc38b8707008a143c89c808b294a022434783832152521424490a719022b1c1ed882918a649942f994790792229c32f8cb71a7632d466c43c981160e0c1ed806308e61c5c38380450a1e44e404494a5215252148538c811052314c93285f3158e1224007802d07ba358c6d28dab04fa0f221eed4a5008a018c239838307b620a438b87070a1e44e404490a9011652148538c8118a6499434785f328f25e4443f8ac70912003c0168c7d137a341ca19851d01662b6c68f43db80c611cc38b8707008a143c89c808913d5011604594a50112018c239868f0e0e063c6cd8a5f105210742f980451a8245fc1ee8b10808b1a4434a818f0e321f4c2038a5f01121c1c6cd8829083a31941ec942f01f60114a5291a514ce44e4031847314ae229c1ed93c514a10f6e03184731c2e01aca51802d09120f6a632c089294a20a453387071b364cba533c0630d1e35246e48d671b9a15f432f94dc883b44e420e4a5f8e0e063c6cd808b01b244e40a180890f8a1ef441793752aa1295e5e78b0f082230e22f9c2930f32595a045c08900c611cc34787070116061494794651b3617ca045c08900c611cc38b87070116142ca3288d917fd022e044806308e61c1c9479139031e022a4f5d82518a5229e32f8e148be71624c4d43db865644ba1e4c57d114d022e6cd8c5281131f4c044808b07922cd4378805b05225a940c2838c8793022c04487c50f7a0614a5283c903062e1467391ef111a35f21e4c0890286022cb5283d9299652148538ac7091243443488695285e528ca5281850c9e018c01684730e321a3c38382e90306326c1e48829234a4624a3c43c98e0e022434887c50d1e1ef4417917718c90e1e031868f14ae297c23c8a6681170224327806308e61f1438b87070f7a022c4198b350de2222c3368b8505220e1c0c7850f0fa21c5c2f99134870f1c643e9870705d20e342af408b8112050c045819107065ecc1c38293190d0e1e04483870cda022c0c883832152521485388cb105203d46408489001e1f4438b85f3294a193c031802d08e61c64347870705d651e41e4826f1aaa568c60d8d1f0bb634ea1e4c089011606441c181432f66321a045c387105202243368887111a222ca52864f0e32063c04591ab13420f245289485214e03d44f583db01f6435a045c7190fa6063c203808b294a1c3c38386910d2a0ba42af83d901f650bc022831923be115c67981ef1bb637046a581a51b69157e38c87d3080e018c854932f1b9234bc6888dcb096a15f46ac43878112050c3e2868f0d221ef44179177052e489c2af838703220e0cbd949eb80720cac13688cb03d627aa1c3c7c50f7a20bc14b8b85294a050c38c8707031e0ba406c87c50d1e1a443de882f22ee489c2ac838698cb46dc9134ac79bee018a044c06308e61f1438b87070d2a1a4c3de808910662cd4445888d28ba2b1ca27850b288644d2563c0890f7a1f14419888b00c611cc9478f1481133c8c700864f00c600b4239868f0d221a540a194a5199a339c79780e921a2389433e868301fe221c41483d9011650bc75791a5294612246aa88a10326269c6328dff08b22b1c6688d6901123702632c83b007e3192797cf2303223336791946d00c611cc9478e010c9e1a4434a81830cfa1a0c446882907b60f6407d942f008a3334a518d071d5f463ca534d07801e12241958d5487b752940a187190e0e42a407f801b07b63abc91082e901310f6e38c870707b6341c1d38f2f265a38741744f2fa2720cac0f489f09a0f122400787190e0e33346838d0b1aaa0ba4996832a9e470614341818f111644e403184730e2e1c1c28591349a0f122400787c50fa6469468583c51aaa52a419544898912341a6aac063005a50cc8968d5512ce3c8a67bc063005a4622018c037006233da700c063096612d47004f238afa463278dc62722693c5689c91349e1b0a44c4c4efb85220e32763c679105e51444194d079aaa04c46834d0b806a00cc6854d478eda46fa2f1c2d10bc5350e8cb8dad162114ae383871700c611cc283868f1a8e341c8bf83330a56350a687cd0f1a8e04bc6834d0f825a04cc6874deb83ca58e269ccf831a7122566f58f8884830b841738895217e090269cd11d0c991e3e77d8f0d1d8d144e28987a08553212c3f8878f0e41005600e801500360aa49544a05940a13d469c4f0f9fae19747e94df7895612d46fb423da186483c11e8025090d3826b9c8e089e131a4442484e725f53c1604e807a9e075c0c26e90b50c1909169f990c504893c0613b8bbe9df320142e692c69de320143f38859014e20ca777c43b169d3bb628195629dd7153c33d48c19f4e3e8474b8f9f11823c7a774c70d23510b963af95e70f410b4e16982e50e410c5e18b8cec8f7316c401f93108b671ee43df85b28463509c01382312b153b6e2cf91b29db3195c79d4ecf90263b3a2e8c5d10b9e0182768c48327213b3e08f930d21791d1e93287469d8b0a248554ebd8cc6465275ac44b23811d1e153874705c222543904eb19faa161c7784eaf80ae4a0a756d3db05221d04a204ea58296175a510c4c12ba10b1e1138731058d1d6e444875b144121e63f188789d4710d423897f29d0b3a146274e9bac5a) (q (ReplayFast.packedGroup 6 0x45a2007c06308e61c5c3e88707001e00c402280530cee00bc6cd806b0a1e35d4ad6808480a70114018800f00c611cc38b8707304a014c33a806b0a1e05f489c80859ae23c2c8c3860514b101ae0c4800e80a701140b08030808b00c4007804500a605fcc63913926e9014e042806308e601140358031009a014c38b87070a1e25044448088810b1ef40318473008a00c4383928f011200bc42d404580d600c4136803f0076003c03184730cf219c4947804480d700c4007806308e61c1cc12808500d60226031868f015d021600787bd0f8a20bc018826d007e00ec042866f197a0112042c00f0c9e00c401f80390312090a022c8cb070d00c60229447001e00c433a802f0e0e366c03184730e2e06242878c52808b0114007802f0e0e366ca23806308e6314c035c18911e50116018800f0f8a1ef43378ec6806300bca23870700c611cc9478d9b226900be0c5800f80c600b43e9868f0d2a0114018806b0116022441382d500a600ec017803d007e013c0078d0f05d203d4175838d26165e2415b808516c619cc277907308023352042c06b01161f4c01882eb071a5e2415b868f0d2a4c2c0228089104e0b5401e82e9007e03d4031802d005e00ec0078d0f1142229446f89a7007235ac042832f11b24af452d866119ad0cbe327820285d75ecc16ac08b00d600c403184730e2e1f4c34787070d2a0b546cd82eb071a4c2c287989a85d700c43838d9b008a0b54044806b00c611cc38c94b7288e0bac26680df16c61e644a08183267e268452887190fa6101c3cc87c518f24cbc1a08d111a9234bc229819520e10caebe6819085d700c43838d9b288e0b540318473251e314a174c2e9050609dc6bf42e99b7a09d46ca42d5808a02242e6867306f9090e03184731c1a37f466f8e4d11fe3402044c06b0f8a1ef40458831170a0224022816180722412044c06b0f8a1ef40458831008a13444af80310e0e21540b08145067620ec04441618fa60e340a298d0811701ac02287c50f7a20ac0a5882d0526529404584cd01be2cdc50c957d00c611cc3478691232e0da2045c045105620b40b08243008a20b441594a500621ef40a5806b0f8a022c022882b00621c1c3de8855105a1c3c3cd816100c611cc94794a500d60a4c38b8059068e339c0c18a3918a5090e6ae870f0e0e1e6c7108e0d0cc229c2045cc8d01150586022882d1056018c23994a500621ef40a5806b005a1f1434886950d26193c2e685d330660584640824307b250bca5391a51aba003c0458183065612247614243808a174c0a5882b00d600c43e287bd2cc25ecc0748c8d0321022e673808a815f29942c4408b80c61a3c6e88e2119be3cb46bc406b80621f4c03580af01160e3403184730d1e1a5445a933f01f608fc02890d6811701ac3478695048601ac0318473251e23cc02287190e0e00c417482d5030644e43398d9b0115090e45a824285ab00c4057806b00c611cc94788f301b2011426687071b361f1438c87d30f7a20c4a3e82e9028a060c9aa8407267e4cbc5288d491b6234bc6c0800f12f63442057c06b00c611cc94788f301b20114266870f0e321a3c38386911056052c4168b370f3a02bc1ef8bed148e28fc521916d23da1b2ca4e8a08815f01ac031847311e600c43838d9b0e3251541748183227202bca2a808a815f01140a5806b00c611cc94784cd166e23cc38c870700625154174933f14a2342c00787d30306101c41694a11056366c01686910d26193c2e6983301ea35748c4932f025a3442045c63b05d502269978dd080d70114035808900621c1c6cd902681131c5c3e8888b0cd20b52035c0450f8a1c3c38387bd01161e7441894a5015e01ac2668b43011102be3de8707008a00c442a87170fa202bc035c08b00d50bae3478b77187230cc6378b0e8117022c01887070f7a2154813408b808a00c438387bd10aa1c5c3e8808b015f199c16a408b8e1e1c1c3d0945d288e44d2035c9e70e1e1c1c3d0808a8063018c23980af008a0bac01880a707ba415498c841c80631a443498045014e60cc197882705d62d8c415818f31561c5c3e8864f111619a40c285eb0abe38748d2806b1a1e62ec018852a80d742a4a5383ab164500c603580f5006233da2afc7170e3201f4528832b03d627c2244c12d1a490cbe0c291390e0e0cba20ed2652f220d1a1bec6691c950bae02280a706fa534c1be806308e61c3c34787070d224a3c175879f031e23646028bff29864ebca4143dd830a51d2175c06308e64a3c1be8691008a1c3c3478707104e1e84c4c8291031e23641758d5d0cc23832175c7190e0e0bac6d68b1a86fb01141be86730e0e60940c2913900c611cc38b818f0a1e44d21bec1852272018c239928f06fa222c89a437d8e0e1c3c1be879f00c611cc9478185227260944f3818f11b20f6e62c980f18e50df60318473251e01140c291390e0e209c197d82522690b562f59134814f1734053408b80c61a3c16a40898e321c1c175806308e61a3c6a1404580c611cc34787070d2a1a4c0448045166a022c1be832f0de2366c94794650b123fc2197c7d300b60a441c696a48117011459a80890fa61a3c38386912272022c378832f04de0a2c148858d116a0df46cd838d2152521468590a7158e18ec2af851d1a0d0df603184730e0e022c0448045065e2cd43788057099e) (ReplayFast.packedGroup 6 0x464c8d1924c99fb22346774ac997f6186c5644cf7911a3baa18cc45d21ce0c624b7c5cd111a153c4b74cf3946a28b42fd8a2699df0824bee4aa199e62a8437686ef0ab2223467786828eff1dfc59b4cf399e62a843778f6b012a464a679c5590e764d9a677cf6b04152a86446912690ab3acc21e8aa08b2b16542b78593014e1734296870b09ba21546294ce789f2524266fc977129645ec46d85c5008f011c0fd4cdd87ce38f266cc0e5073204220d1c1a305ee0f2a66bca6306ae4d3a483c7692d0661dc90147d78fae241a66ac0fd20ed144e19a884711e62214890875d0a2533468ee8aee93ab0e149af9445265d2136399884d13aa0b02667c03b23c92b06962907f1e1a4b0a454c7d7025121a683f92c50dda4eb23d4c8050f511b6636c919d2856566a1e2c5cd04120f12363c1510ad21874967439797f621a45fc8b990fce159c1cb8bff163e46bc933840b083e30045838ac1178d0e5e2b38b992f2230143a887f7107e184c89285bd13be277487b899712ba2aac8809053092222a45b78425199e300434387e113760d241a78397178e43640b196dd3002300c9c6871510065ae43634ccf907e1fdc2b386132f22301489289dd12ba414c24888a92f5a2dba454cb990fca2bb49798c0121d2300a434cbfb10d222a4bc88c0491532fe45e388070fee20fc2b38ccf086a32cc5a68aab11522ffc309912513ba25742fa905317fa124474e48a98fce2c7c44591af24ce102c2128c011daa2c1c5b786870fc222a2667c8070fce333c5ff8b1f111646bc933842518022c1c2918b6e999f1f9c3fb8613308e27744ed895d20564404080926719a22c1c2128cce99a31f9c9339445160e0d44667d5e316dd21a620f89cf163e2ff44348bfe939f273c3868d9e96cb2d94a15828d2ead3336403888d230a45f48f5846b2845331621d87f92eb532f6221929c95e70d5c962907f02263a32554c23318e50cee3c1872081270cec39e82a708365874176829101252136399884c8bd32aa42f48af2996f2044a8847b584461ed265ac2092df532be2a287150e1a5a649e380951276482431a8dde99131514ab140bf817e34225fbd071207a021256fcbcd08222c32244c48927a52b5e2688def17ed19e6a1b852f0eca60ca244c48915ae30c22f4c5e90cf12b5e30f8c1a955317a456b861f0c322b7a550c42f17b117a630e861f19110e1e2f48aa1070e2aa264fcb2314024b0a4fad25522f9122630e861b18490e8e4fa84890745326e43587a08e0f15ac3834c8d9dde2e6a640c1632c9931fe7368bcc9387386c479851522c50f1631889c30faa204c08f844d2f960f1263ec43516a50f168fc825d078931ee059814d085607ba63cc43f16a51ee601380e70f7115ce3b2925727fa1294c3a857321e90106365804098e720148fc88ca8e0f1ffc3834c6fa1925d445ad496d92da20049ea4c6b9cd23a447584c65820e2ea200ad5071b7d003e00780148efb003c3be4c63801e3c0a122c00f048931660078d388553003c1544b93801e3ab25c2c00f1db50b4e00782d296c7003c5c94b49801e31aa5a1c00f1efd2a660078a98843b003c10e4b3d801e318a306c00f0c192cde0078cc49667003c599478d801e1e32578c00f15e128360078a0c94c7003c5314b35801e31ea2f1c00f0bc521ae007886a8f77003c3dd4aef801e54e2569c00f23710b4600782d0859f003c1674ac7801e355a538c00f1c5d299e00790cc94cb003c5a44307801e0c1a4fcc00f13f1297e00791bc94b7003c6964a59801e35b252bc00f1fe51e46007879094a3003cc1f42d9801e0b62521c00f19f928fe0078cee8f97003c3e54a39801e40fa3d4c00f0f512826007982693d7003cab749e9801e4aa24f3c00f21dd2736007911492f7003cae9495f801e41f24a0c00f2e7d246e0079376920b003cb5a48ff801e41ea479c00f208d239600795ca91b3003c6eb48cb801e37c245ac00f2a4901c60078070914f003c9b04873801e53ea1bcc00f06f10e26007838890b7003cabd483b801e56a23fdc00f28691f5e00793968fa7003c9cc47d1801e4b5a3e2c00f27451ef600793a68f3f003c9d04075801e01d23cec00f213d1ae600786b88f37003c84b4779801e421a390c00f0e411d0e00787d68e331c9cbf24717900a1b82387c9af0ef11c1e344891b206907fe3fc81fe8de31ceca06469589062bd2349c70d0e2a1e6a16dc76905b51a465a9843b173d1a3e00f802509d6404a33cccaf0c36327a2f9c43d282516ce007884710e5163639b879e8b13181c60240a990ba02a22afc4e72dc114ae21e8ba889fb39f458543a393ea0e8c69e949b1d7112260d38d3c88fb1f047244453886e2f22186c619061910e63ac8ea2835f05340d7441d9baa273220cccdd0f4510063f1841887bb1f546e140f5825a03d21e8c8490e850eae1978ef08747066c63f4387832610e2022c12f008900c62e7803086fb185494043698e7a36ca1adc7c71af50cbe4458ef882e71d9c0b943298cea4efa175c7bf29a90ba61d18d0484b31d9c12c42d589fa354a164c2c91ab509b63ff88e4848704d469b421f8fc61fea100c54913d10586425921681eb067c10040af8ed2333a045c4a908f902260638e2c810b0d6c94d406b8f92087a031c1330651014e3998aee808b09d41e840318b662cf2017c0df099a))) (q (ReplayFast.packedGroup 6 0x19ec7d384b903121714720896309f2389cace43b98b76193c79f867f0d0606644fc89a10772160433d8dce87733cfc32780011dc616ec33f89f9033207ec46f891f1d5e0e3c341813901ce58e4a7a8d4503c63c7c7cd8e970772345c72082f901b23e141d68f9107a63ebc267c4cf26a934460cc81fa8023559400849bf818202ec720932d1d2d00462438f9e80030004327801102fa26fc7d58c899f4e12e478f81891c82389c03384f9142e020a4dfc17d1e3e03940088fa70cd63eb40d685db19161af60c48e4085ab06347cb40118c9e19bc33a8fad1f5604c42c282d51f3e15f425a8d591e3e26fca4c80110d7a13ec5dfc17f1c810b5616a85190cde3eb433a8fab0b0a04c474b817d1e3e176cbf442d582fa19bc7d686751f5626fc08085b10b0a3c7c2ed82d50bde361a4dfc1ad0f1305f478f40019e7e26fc0008667177e3eac7cf862d0f1100060008682977f26fc79f812d0332193c3338fab0afa2efc74b80bb03f6237c8bd918c977f14744dfcf3f025a0664019864f1f5a19fc34089bf1a223a5c0698bbf1f3e00b40a28183030a45b4720826f0182405c27d943311ba12dc25589a71f5e3e8495e952f17052efe6888e97025a06640a2818322da390413780290182405c4708c891f42162c5df8df51a3f0a547d74d11825a06641b68b6b91b641b40c18525aa823902000cf3f025a06647d3868114e623744d380011e3e149474b9595141914963bc8199025a29cc47089530192193c29e84f91419000679f8199025a3e9c34080c90c9e053467394eb000239042ec8d111a3e3a5c5b594bd265a149495f89f09a3f03240cc812d14e6236c83695049a233cfc0cc812d1f4e29cc470895311b641b406486810c9e13bc29e95050ef23a5a5b5c681020200e406681e71f363efc1cc8f8505124782000cf3f025a26fc7d38a7311b6233c3278f1f0192339c72088e10d0200cc5b580011d2e00e40668779225a09bc8f049bf9e7e3c7c3338fad0c9e176c4df8d2917c23e8428c8e96937f039409680bb1d2e14647d0858b1a2a00344df4c8b9c4e019c4ffc4f910774d14041467b8b023eac2be8f9f19161404771862d1f5a19fc33d85b102fa3bb478f8e410c63176c03398908a0336bc073813921521fac28086311d5e0d5c41d4501a1521fbc3f5813901ce00ec6458daf0cfe19ec104817d24e606240c584c721360d5c7cb93e114c64a946da850113fd322e6d7819303323cfc0a0817d19163b8c0739297213642a4531818b0b4a15c433d842d098e459cad28d0f891608e48444c8b83323cfc0be8f1f035a18b47d64789898e197c6888e410a06060c78f85171f4212bc2c3878917f6181c2fd92552cd65c9c2f8923719150ee609a81990cbe03040fd88dd1a1e3e7c46d88c30052019ca4884ef07723b8c07294f30f250ee66d78eaf01ce04e44d083b90b4a16ac53180fe877304e40738135033207ec46d906d11be37ac0918f9b03c60ee474b94332a123e1409e8f912a5244249988fae9a1f12d42be939a9a17060c7d5865f026a066472080c103f6236c8368d0f1a15344609a81990cbe03040fd88db20da14746884d0f9a1e3446aa08e969a1f237c8bd81d51dc6371428c8fa09a173eac09a81990cbe03040fd88dd134e3e9c25c959504863a5c0ee81d525e9057e0a5815f01fd341e7d5865f0332075474b80bb0485341606480bb1f4e45b474b4199832607d40cc948b1dc606847d6851d1f4e1de437384e51c0e34141018e41254e2382682c19903ea060c6a74a0d830639023bcc4ad0b6b149c7d04199832606647d587791f5a066c32c81a71e3e3e6c07795a51f224a5c0c1838f076a390444a80c10b6a44aa4fcc0c901763e9c28e8e968ef31de42d585a5032636bc94b8a632151268625787938a2e3e823bcc1932c7106660c9819901ce53c2373c0c90a3a3e9a0ccc1991f3604fc0c98daf1f5a066c78f9161247a2b1c97041998332069c78f950f1f5913966d78135026604b47d58f911dc60ebe94b80e72c720ebc1d28de70b2e1d0a168cdaf01b2140c26389a12f760b4427294c5031e4daa168c503098e123c6d780d90a06131c4d08a0d054a0b447b982d311e61cf48db97bb056e1a5cbc3905d0dce4c0c7c2827111ce41b43bc91311e4e00ec74b8ee30312060c79f8f1f017654123bccdaf01b2140c26389a1009e36bc1698f970e7a1de40c180fd209e1e4c51149a193f21cdcaff491d9fea4c7a1b6c65519f50a562778295052e3e4409982911ee60a2c7c2826f03ea34147cf84f509f63e9c72089a11a0e41bc48e88dd0306063c7cb836d03fa0f340c98d4f071e4a5a682c4ef1a09341e996818f056e3e5c1b682289a0b017c375848e9343195428e8fac8f0b4594b6c4345868a279a253c27504ee3ef21a2c7130836129ca149251221a0c2c20d82a713420a3406f87850689129e2538d0186ce059c91244a7812e106c153933b094e42fc88687491096341c810922510d60d7c680875d1a09341e04b841b054e4cec25390bf221a212c48d816702d6340401387851da1341620d84a7012e0a9c99d90bf221a5c041b38d010f0a4942680d2eb01fd2ec65d896f516e92ec65d88b7d0bfa2dc2666c88720bd2ec6b7a87e716e22dd444591e30bf62dba00cc737191e1b8c8c287e9154222342e491eb1762508c6668f110032) (q (ReplayFast.packedGroup 6 0x561a009c26f00b6015c02f81931f22419c147829700263cfc024808d02e2093c1688e511f4e03247b9802b1f0a00d40008daf1c0e50cc09681351dc63eac0738cf11bce432cb3d86ab0d8632c2168cfa701920a5c046828f1ee600ac02b805f00b6419c7c2803504de00046d78e07286604b409a8ee31f56039c6788de71f3e432c3558c68849f3e440098f3f02e23e9c0648297009202341478f730056015c02f805b20ce3e1401a826f03264bc402b805100be04b409a8ee31f56039c8e8943082e33e4414782970092055c8658f9f011a004c79f8faf00ae017c02d90671f0a064c00081710ac613bc1278fa108c2490ca81424f9f220a5c0248157051e017c02b80010326004c79f81710ac6141435490cb0a2e3eb432a96a91946176c114c1831e3d05c614782972196023402b8faf04de1dbc8e7875f28d253e44df932d1e3e3a5c98f88bd12861b5a0abc00128be1d7c168408d9f5e000425d84b709623e9c7cf8fa128be119c20c40499f22004c79f828f1ee600ac02b805f00b6419c7c28035052e3ebc720808d0092055c7d681df03ce3c7c74b8171097612c43c98fa682e30304137889720da346a0abcf9100263cfc72080c1051e3dcc015805700be016c8338f85006a0a5c7d7826f032600046d782291f56055c25b8cf11f3d055e0c9826f1f220a5c02b805f00b6419c7c28035051e3dcc01580131e7e3904060808d225e012679f80011b5e012409681351dc63eac66483a901ce33c478f94a728623e7c2c08fa11ca2055c2658498811b004c79f8e4101820a3c7b9802b00ae017c02d90671f0a084c01a82971f5e09bc0c980011b5e3e6c0468e9702e23b8c0f181d51f5a3c7c1148fab19e23e7c8658157116223ac3964229826a12f432c943282e3064c137805700be016c8338297051e3dcc7c282130056004c79f8e411f36023474b80c11f5e04b41cc81711f5653b4464810f19b2161478f81dd1f5905c60968f9b1c82030414b8faf00ae017c02d90671f0a0a3c1378f73005600d40008daf19e23e7c25b912d114223248378cd92bde3c7c0c28b8282af390403380c12a3d02360608f85006a3ebc03282f92a1222f4478939d049e0e3c1cc86af1ca23b8c6388fab026a24b2009c05700be016c8338f85051e064c00981c302fe07140c08e971c822e0c046401383163e5c78f800102be0a3c7b9802b00ae017c02d90671f0a084c01a82971f5e01440c981891c8248d45c1806705a608a499783e502ae004c46a845f116605c491681cf1d2d08a61b582291642239c2ec955c85a73e5c91b90d31e5a4f7a14acd151f59057e0088ee301ca1e22095cf1f1f5a10b4ac64011800205f478f801114fe3a5c0c58f9702be3e6c1f3812b07660d7c7c2831505f22d1a095c01102be3e6c0be8f1f000229fc74b80e724e6529c0e6972d02563eb20afc1cb07624a5a008c0111f2236bc073813b02be072ca3f92972136062456383b51c823eac7c28895026e00d401481cb0276000466993bd016e033c7d38e97231656520afcf9b1b5e05f478f80e70276000407f818b0fd61fbc9488f9714860f9c2168a7b204e5aa455140119b5e05f478f80e7027600046998f9b002258e494b83af2136062c1d28fab1f2e100c1f3815f1f5a16941c4415f83661944552401181ce34cc7cd817d1e3e07240e68e971f5a004408f972d0257064c0c4818b2ece39047cb85db01720f9c0ad88d5117e538417980738d2230c2008c1c91d2e039c6998f9b02fa3c7c09d8125027a3e1417c8189031639047cb90ff0e020adc4ea8b8280030004771801102be3eac07381371f2204d479f8073025636bc07f9337041206240c587eb0fde0dec17395a51f2e100c52d842d1b69057e00880011dc636bc14a8f3f02663e44073815f00220a5479f81331f22000477180e7025604941ec90a8852b08240008ee30b9a58e2039c07302f705f479f407380e616040008ee301de00440248daf026613946838f9102bf168c078c597071101ce0008ee301de004409587ab172a53d40918f3f0cfe04cc7c883d902bd00460008ee30c9e0ee47d580111e7e06640788f1f2a1e3eb434080731d2e2dac67d407381de075428a950700e654cca73915102f61514b8f89f081e3004479f819900023b8c1dc8fab0c9e053407886671f5a176c2808e97052a07847cd96c501660b4c68888db119e252c0ad8c7d0c450b4e79f80c11c82000477181e11f3605346d796c50a8a145428f89bf22aa0b4c7cb83e717990a561dc8fab00023b8c09f80f10c9e004479f81990cce3eb42808e9722da09bc2ed814d2d8a151428c89ed13de2b0c7d082951f5e12c4a1989bf2c0e27c2280c0bb26e633ea078c0111e7e06647d38a7311b641b4064868107723eac0008ee3263e457c74b401184120ee47d586750cd6000477185010b42004478f8cc30a5d00461dc8fab0cea3e9c3358fad00023b8c28085a11f4212b42e58581027e03c4ac3897718da24ccac4801081e305340008ee307723eac28085970b4619ac6d7842d01e23aac3a145018002182477143b980023b8c1dc85010c130824b1c450180023b8c1dc85bb0cf616044d0864f0c12171425a85008c130004771817d0cf63c7c7d685db0c9e258c4b986090312390427d85018a023e7a4d0c0011dc60ee40be8f1f0b76193c71c866f0b02) (ReplayFast.packedGroup 6 0x49dc087d14f06e103e604680111dc6161c7d080491f5a071c78f81d1032622fc74b8517263e3fd47d3408d80923eb40e38f1f0326004477180e501f23eac660808d1f4e074474b88c9117e2472046c0491f5a074c7cd81d11d2e043c095803d011904ae095813780260812095c19300223b8c0248fad038e3c7c07280f91f5633044648945098e13047cf8ecd1f41043e02486471f5903e60248fad038e074c7cd81d11d2e004c0c98149026e03e406e80611ffa3e1418a82f90c8e282a07cc19300923eb40e381d1026e004c07c803f040903e60248fad03a2004477181c71e3e03940e98f9b1d2e064c0008daf1f42230409588c9072633c47c8404980223b8c00980f91f5605240be8f1f021e3a5c01c80cf22da55f40308fa71f4213242c58f9f2a6224cc4bb8048821f03e47d580111dc6004c087858b1f4200fc2618204821f026c0be80f91f56064c0878137899a132426188c0821f004c102817d00223b8c78f80e501f23eac0c98001007e3e8409588c903863e440878ea4825722fc4a295412c263b347208fa702ae3e7a087c011007e182c7fc817d1e3e0004bb585db14d22cec4298a6081f305f478f80111dc6161409881930312564c72040bd8b0a195c8ca408d9f0a0c5417c8a0a8027043c0468f1f0026027e6858f3e8027023478f8a0d01f2004c04f85a11dc6043c09780bc821f02343c440bd81f2027c2d08581011a3c7c0c98f3f01820b440ed8df31d2d027e0009318811b03e400981930002027c277808d017a3cfc0088ee3025e06247208067021e41042888519248d043e2c0859911a6176c7d640bd813e13bc0098193026602f40878e40817b023404f814d0002063c869931927ee29ea046c09f09de004c137819300023eac09b808d1dc6004479f812b1c82093c05e865f11be34ac7cf81571f4e12e451b412b80223cfc0c9810f82ba339205ec0111e7e064c1278d34811b004c7d5809f09de064c0468f3f017a230c46d865f03f902f600980e5078e064c845839528723e12046c0e5026e064c04688c502160e4c2c280bc811b269c46881891c82563c74b81d1039e023205ec10f1f35027e07c8013032604ac79f8133017a39040ad8fad013e14647d3865b19cd027e79f8067013e3a5a0adc15b017a39040958f3f01f209bc28c81e31f4e3b8c3bc951c82b704ac79f801302663a5c5ee8f3e817b056c009812b1e7e04cc07c81931e7e145c2938fa71d2e02f49b98a7282b7004c0958f3f0266064c0008fad02b63b8c32a85011d2e4cb40f080b322aa3e6c94f8dfa82b73eb40958f3f029a03e41378193020207ac28c8fa70cb63afcab18f9e8257004c0c9801102be3b8c0958e9703a2073c7cd8393118a234435e808d82be0534046412b80260044771812f078e0624720812b1f5a074c7df831c8257004477185db17e103e60098fa102563c7c07c8f3f00223b8c07281c3118a23440e28e4102b607440e98e971f3601a40c68cdd1f2d056e0c98fa102563c7c07c8f3f0026004477180e50386071472088c511a23eb42ed8171039e3e6c0c6815b07ce3e5a0e2c0131f4203e479f812b1e3e0044771812f038a3eb40338d14838b004c7d080f91e7e04ac78f80111dc603940e188c9117e074474b80b92a09070e0088ee3025e064c1c9810b1f36162c087c1d31f5903e60e18e41018200a4095801302663c7c0878fa104de016c02b805100be064c00080f91d2e0b547d38563263e4d1c45e8f9f26e23ebc37293d881f3070c72080c102563c7c033801302663e840e28ee31a2a03e47d681e71f3507160e18e41018200a4095801302663c7c7d0803704de064c0f18fad0caa44bca4884b11a3d070e0878001038a0a5474b81c326590a56009813302563c7c7d0819301760b547d381571f3e12ac14a42d594e645c4b094295802604cc01b826f03262de20e2d76d0257043c02b800102ca04ac72094f90387581c629412b80260f1c7d0810f052a3b8c09781c302ca04ac02b805f000213e47d38563030a1c0c62941c39dc6064c0bf81c3038a071c7208e971f7e3eb42c589fa85a3004c77183c703263efca1d429583b20754087800102ca314c9009824821f3e84009826f032613bc08780111e7e04cc1688f1f03aa076474b8fad01761954aa382951c8214bc2818f9e85a3004479f8013026613bc137824f05a2195432f8e071f5a542c7d542d3a0823e7a168c0111e7e064ca4881fb1c8223844a982951f3e055ca908fa6852b00dc01684ab2865093e0a680111e7e000406480c113f23e9c7208fad09fe19542ed85ef184d043e2778fa10026064c771812f021e3cfc0958f1f01ca093c3428fac849f004c2778ee31e7e04ac78f824f1d2e079c7cd86e701f1093e77193331dc600042c0858726323eaa095cf3f1dc6004c1e3826f032604ac7d681dd03be3a5c7df80bb1c6504ae79f8013025e064c32a858b02563a5c0ed8f9b15c2293a095c0bb06da37d4506410f80263b8c0978fa1078e064c0958e97049e3c7c0e281c71f7e3eb42c5810f119222fcaa08bbe849f04ac74b8ee309de3e84009819301ca01a40b881d31f360e4c46289a711a2563c66e82d51c8105c674b806900263b8c09782948257004c771812f1f420f1c0c981d1039e070c7d68fbf1e3e162c072810f118a234435e808d9e3e019c09540498326)))) (q (q (ReplayFast.packedGroup 6 0x390406a906a8093029402486551f5a147474b808d1c820194060801309ca06640429335010502160458f1f030a0664009800109de56e404240a5802606640008e0715650236114808b811a02940a6808b1f56004c272819903ea00046d780bd1c82064404f8ee301ca03d47cf80a7208103d6033951f09f622b4a4888cf0bea056205ec0bd031e56e205ec0bd1d2e02340a6808b1f56004c0cc800120e202145fb85d9275215dcb2d8be11dc502f60a6801309ca066400080bd09de137491490710bde14747d38e070ef2238a05ed32d2c0e0212046c0c901763e9c0468e96814b05340458fab028a022c7d581990026000460786551c0e3eb426685d70b26029cadc8bf6813f0514b1c929701ce42a484d859714c502360a681990026000428a851d1f5a17bc6a8408b8332004c000865f15650126000819900262aca023c8cd118625a446d80470b8d004e0248f3f0026022c6858f1e8117023474b80a51f4e012479f809f1c8203040098fab01163b8c096819301ca14647d08d6129e502960098fab01163b8c0468e9700923cfc0c980f51e3e3af405e80a481eb004c7d584b900923cfc331809f1c8203040458ee3011a3a5c0c981dd1f5a1614121409f81ea03e4466896900263eac0248f3f01163b8c0968193013e3c7c75e8fa702ae3e7c25a865f0b8d027e009809e81f3022c77180491e7e32b411440f581163b8c0098fab011a3a5c2c280a58b0e16d47d64013814a012479f8e07011a3a5c00980f4814b023474b8013014a3e9c07ac14522d902960248f3f0192022c771812d011a3a5c0008daf014a3eb40ee81e71e3e3e6c07280f51f2233c468894eb11ba0e644d38f851b6e0ba40c7840322de3e5a052c53901163b8c0248f3f0002029478f81831c824e4c27c8bff0b024d22052c14500923cfc0458ee3025a064c00080a51c821bcca48858109ee0b4a052c08b1dc6023474b80491e7e004c0668f272afa13247d08f9f0b1654c429a8cac8117023474b80491e7e004c0c981e31f5a04e40528d0522da3e9c32d80f9019a3c9cabe84a9099213447d08f9f08c213d49db853d11c6432c4a8813312723e441c2808a81f3023474b81e31f5a075478f804903c2029479f8139002645b47d3865b1f36390427c8ce5134e237464840a5811a3a5c0f18fad03aa3c7c0248f3f03263eac09a865901f23e9c0528ce71c8102967d580f91f4e12e4052808d1d2e078c7d680491e7e196401c81930002090c2c0904b031e05a207cc0a5011a3a5c0f18fad00923cfc32c81390072004c0c980d300c212a42608fa10b06090a052c08d1d2e078c7d680491e7e196409a813903aa3c7c01c8013032602dc06480611f4e13042638fa11f3e160c2ed857d19be1882046c08d1e3e060c0248f3f011a3c7c05281df1f5a075c771812d06da236c83681930a4902960468f1f02c602940248f3f0176064c0008f9b01f23b8c0ec8fad0306390432a81fd11b6237483689a71bf2043c179972d1bf503e60248f3f032604b405d81f911ba269c052808d1e3e03e42c0810f8002060c8208e411f3e0194a8f40f980923cfc0c980bb0202023478f816500260004a1d838f1f7e48fc3f78a7a814b023478f809f8092027a046c0491e7e0234771812d17b9023604680491e7e36bc07380a5026a04cc7d58f91076e03c4a4040a580923cfc04681e51f5a064c32a8500811b064c0248f3f017601a40a6809b03de07a40468f9b05f23e1445c80491e7e064c052408d8326012479f8e23011a3b8c096906d11b602ec0fc408d811a012479f8e2320da236c6d780f903ca3eb40958f9105d204dc7d58135021d04de0738de727ba0edc3a1412ba0da236c02487ad1e7d043e32c8cfa81f302340248f3f1c4641b446d814d0176026c0c981ef014b029407380491e7e064c09e859d1a6a3eaa046c0491e7e388c83688db021e012479f80bb1c4602347c280f9117a0e3c83688db11d6064c0008daf02560dac7058d351f5633c441690ca8257050c00983e281f3012479f8e2320da236c05d80f9070a043e3d68f9081f30e3c07c8ee3072a3e440a186b281f30e3c0248f3f032604e435980a59f2204cc0fc408d9f0a012479f8e2320da236c05d819303f2064c0248f3f1c4622f4463808d1dc623c41268f7302663e441c290a8811b04b4991404980223b8c0248fad038e07440e98f1f1d2e3e6c034808d1176234466e818b1f2d02360c980491f5a07440e38f1f03a63e6c0468f851d2e0be403480a4811b01247d681d303a2004c07c808d02e6097464a408d807a004c10280f905e602340088ee300923eb40e38f1f01ca074474b81d30066004c0c984a9021e3eac09885871f42130426284bf1f4e3ebc7cf8ff5005a538445e88c72a5257c40848f9104fa0e3c7628f73263a0c6a087c0491f5a074c0e880f9099a130c70240f9807a01247d681d31f36074474b81c71e3e004c07c8fab021e099c3578137099a1324261812a821f03e47d5803d011a16040088ee300923eb40e38f1f01ca074474b81d30066004c0c98025042249dc10b8f730056043c13098331f42081403484cd09923e9c7cf961308c2484a087c0491f5a074c7cd8013021e09aa095cfa11f4e3e7c230849481f301247d681c71e3e004477180e503a63e6c0098193026203e4464839302123e441c7826524f2) (q (ReplayFast.packedGroup 6 0x5c6c444ff802e2cc227bc017147101e600b807889d3005c68c44e5802e27a2265c0172f8112fe00b86a6892b005cb5b442d802e5e7a20cc01711010fee00b978487eb005c38e43e7802e5b4a1f1c0172df10f4600b88ee8773005c81b43b7802e156a1d9c0170e110ec600b8dc68757005cb1743a9802e58c21d2c01712b10e6600b95d68477005c11d4393802e45a21c3c01707a10dee00b951486e3005c936436d802e510a1a3c01720b10c7600b92ae8637005c952430d802e4b92174c01723f10b5600b91fa85a7005c8f042d1802e474214ac017232509ae00b899a84c3005c474425d802e4052127c017209d093600b90f4845f005c86d4205802e418a013c017004d018600b806083fb3bf47d141ef8e7623fcb2a872083b33bf47d241b589c21c820b8cf3d03b23ce2027c1b51d8100fe0d08e80807b1d4478b403b8e4a5fe201cd2a303dd005e01c804f002e00ec10280fe807709340fe8a4c80730934117803f007a19b433785450c6a05c401c803b1cf627c2126c22f2d8a00fe01f822f9476013c00b8a2d0c0618045268a272d5e03fa01fca2d007e293401e8607045d00fe01e803f0cda05c201fc88b007d08be2a28a26840b2cec9b4403f807a00fc33f81811676216201fc673007d05c602780170fde03fa08ec1832eed01462fc8e9a809b3e2c1ca8fb6807f2cecc124007825e001a01ec11d040a0134523803f149a00f41fd86272c3205c2026c11d040a291c51d803f149a00f42fc8a3524d6295201fd607007b013401f803d007201441a380011a8e27da116c41f163d08a61918000842f08b49a8824c840b3dac01c803f2fce139c679411d840a047451d8603145905c651a85ff144d047610b811d148e081451d887f045200fc01c87e71b22294c0b887e707f6182c026803f007a00e4028875124ce0d1c6a389f71d263e045138729135a4064a95913b308e0be450790f1141508a629d8d93144d05c6afa818f26cd047610b820507f62a0c53a822910e221b4117811d02e227ca08ec04f009a00e401d8193041e0472117c03f007214ec8d88a5c845308144474217840a00fc01c888914ea3dac52e85f714da139cbf3420587f6222c526862703fb28d42fe8a2c83df43c432641e987b226520f3c8d917190796ba78fd881eb173440787652dae4b5426890f105160794bea813f00c220e436e8823104e05cc0f3854922da40ec9d2871115ea13a43e280f50f3e071401383651355079e296963b0e3628220f2d2d509a243c4145880f0eca5b5c2d781e700c2209c41681e50a9245b490083ab18a5079e2cb91d283cb1efc2ca4117a5aa43c41458ccf022e321c2b941e18682321400041dfaece2f2a06cc0d90131076e7d286511f45076632d8ed883a7151436f41cf8c9642dc0b841c7a52a49c20e2c7eb260a1d0a0e1c749054a1c820ccc01d260a2fb41174173894a43a20b8cbb7204e5ccc53d415b8fca5bb20a4c17314462edc0a4817314465bd4997815b08b60a8c0b88af1189505c60a4817102e6288cb7a815b08b610acbb18a9d265e21243a884e7206240cc549856516fa35cc620987d0fee24dc4ee4173829205c499788490c9e06646258b7d149a05cc819891b02ba35cc5ae8a9d182e10cc3a986150fca159c0e2863f0385071654e9763111e116c3fb8de12461070eb14926b0a8658ac3b483d1091506660a4932f1b06301c3008c1682f71d64c3e400f8e7a21240078b6282e7193c8134147828e0f8a0b8c14917ad057632096a882930524207932f02ba451cb0c8a2302bf180c5e4415d8292103c3038bc882b75bd40ae8c4f2dea2a745e2932f1092139c313961920661db45498c17180e35cc73a815b188105760a48a9d17ae5d8c1a68b5d2d8a40cc0a68d730fee187c520415b88f2187c7f0415788b62124270874916925caa0a4cb7116fa4cbc0a496190c06288a0a4cb7116fa181c8a3414396fa4cbc0a18a232c3217fc8a341438bf22df209bc133018e4ae2095ccb3181104768228ea11a9902c613f82830eed02a6054838680e301c4058410f81aa083a07ccbcf0f5e30ea07ac7d70b4649ea078c76b089260a205ec44f1cc10296409913d04c640443b393cb055e128c34d96b7023a4b8a046c0911a45022e26a830c810703bc93940498ff643ea009c0e7024a54340784011a3fe0002003c275072a2642000c0830002004c0248f3f0022001ca498085819e05041074083809205ea003c00100923cfc0098141011a012479f817d000e3eac29c865d1911001e0248f3f0292004c00093bd000e012479f8013000202147d380491e7e001c009800120d613e40248f3f019e491a003c0491e7e057c7c8800700223b8c097808b029200040c4817d1c823c7c03380a50bb617dc7d685d70b02042c46289a72842020c74b851d1c4d0296000801300923cfc0c48e4102fa3c7c033815f00223b8c097814911a605642c088d5208222cc7cf955b0119001e0248f3f00223b8c097808b099a1324268815f1f4e3e7c7d78283031205f47208f1f000e17d4645408b80923cfc0a480130002022c046d3bd1f4d022e0248f3f011606247cb853900923cfc00980011c8213e4562938521a639dc5748a8b0826104454b8aa502fa488a045c53900923cfc009800102be06040c68f1f1c82322c27c85d9158a0fd477f9070810b) (ReplayFast.packedGroup 6 0x64c0e48e9f20823f240c493471c89065e27795dc8143028409d81cd29d2374c09ed63912864a5a09cc1891c8902867a681390142197c7eb413982720286a878f210142374c0738deb294e457c7e3838f1d3e065c09e90a919ea3e2c1b583851f920be44168f791fb61a6410b41979e9a3edc0998bdc827302847a682711fae04d409c96391bd6529ca7a819303c63f1c1c78f2103f63a7c46d88df1a2e41b448f82f705f224247cb8f8b1fa60eb41a38fb707a63f6a077cfb704f609d47bc40a18b5616947a682711ba6039c0158389014100ae6e9802b1ef22d0c85440a18272039c2d28dd30142250c09040a19f6e16747eb85a91f9e12bc01b8f4d026a16040c982431d0647dc7cb8347225e0a0c7ed40659d3e3d347db800103f2064c0cb889f03ca3c8407794f11fae01947c580a11f9e04e4ad340a185ea09fc09984af0141019607794f11fae3d34000813300ca068c7e3807f005209fc06383b522c22d047e78bb50d4622c432791f72b1e020427782b71706492cbed909083f3019403f800104fe04cc06381f90796237446f82f305ea269c48f8f8b01020adc5c1942b27920dac1c783cc851f0c0c4db9065140200841d39660806b0a3c01a4289a65a374c16682df10e509e628e8fd884eb3edc6e9827504fe0a0c7c58f97060e3f6a003c12f006609ec015822302fa06247908e4501ca098400388a11f16269c14394b884c3031405c826080ef00ac26480771e9a09c46e9803305123f4c82081450c9e09e479080e919ea03fc7db836b04f62482245d4d1113d09e609680330056065467394331c8a09bc13c806101ae3e5a144c667208109c606480bb04c33f4c109c51d1d3d01de3359286806b3de41448f8b042600d414b8fdb00be0984000802b02fa06247908e451706019c6ce88b1115a23ac4d995ef04e20dac7e4869721523bcc072807708be122a469c5811fb205f4790818901ca06b480f95b91c8a176c629806702b2234c27794ba88cf12bc25a8fcf08ce3f224aac0c9095a599a4a8c76f24951a8e01b84af026d0a4614886a32b9a4d8a135c28d04d514d62668675250d0c1e9b18023060d125ea798535092d251640285d6892f161c24b49438e5a42a249cc0c91b190a1e143826a81070704041492d983a187c61d491d9a0623c647881b1035a397a478ce71036e3ae2477c84b0f86279221ecc3b087e10dc21e8b55179e4ba45d044a39196298c22c431f8ece098c80886e5063e128c056849482f3431c0bc885e91d350cc09a812d2251239e3a0889491ab2014afc400581920012466c0c9234d230603380c513fd22f62bb8026917710dc02948b98a8e1d7c39d8e89239d227653788b92c22227245ccc190bea30ea459c88f03c1227662784d98bfa306226bc4d709b201da440c61b30d5203e7c988711f2908a6114841f0e063052114c4270452365c60847ed8a7600f23bbc76f06820004117c955161108a61178228885b1c94343884109aa5914394422998322c243b7887f06ee0d041148b4e845f3034407860f085a2c24440822f13be4414a958b9b15ce302a117c80f181a10b458488810d96304c40187510e4a21144c48a2b17f21d141178b4f053a0c8c3b287770fd908be1568251088e1d9c9e5822f0e4122063658c13181a183c556889d13be24044408a2b17f12276556910525962e6c4ba8b4e91031b24422888106462d3c1568da091031d143a8884509ba36847298a570536091c5a7843f05f51fce3f3841f2be91dde20f97532dba3232216c60f0e4a1ddc4d889ad12fa406489298472a561fcc2158881085a302a3bbc751279e1ddc5fc874516120c8c26e8a57169d225626e8a5691032c249698b70901f08b46074471af2610dc238458d8dc616323fdc7fb10fe2f5c4078605179d203e44387fa8cdb17ec2fb8c0e8b9719b402e85ca8ff71dac902863f176e2f343ebc5f7179d1f162b58619175d1ee68198c248f5b2b7435946958c1620e456d44f785d21a5427b42a5854a496a3c9c76524810e9e1d390888f130644369c1412779177e21b9308884f109c36943bb82ea177c55e4285850a0eea177d08d14020bba3bcc3d7046e4222396c81314c505860b182a702c11c76bbd8b528e2f0e5c60447118f3a03fa384c13b27791c0638a886f21391bcec048ef68dcf1fac1ac82d530011046208829f10991b9608f96bc8dc31bac11c935a8a27470439e851308a91b7e43f95b88daf4cf439446639dd2198cb24454d8a9a0182274c4e90689045e252862d0d9e045c2d846cf8c5a03d2361c341000103d625280f48d7b04fc53246b38eb2612a2dbc40d0b6d07163ce9708802f005c0e24199802e0662007c017001d029600b80a4878b005c1e24345802e0d12355c01719791aa600b91588d4f005c3dc469b802e31ca049c01701251a3e00b8aa88d0b005c34742db802e0b6a017c017005d19ee00b87168cdb005c3704663802e513232dc017298108c600b82308ba3005c2e84623802e361220ec0170839182600b889c8b97005c56645b5802e2fb20b4c01702d1155e00b85568b2b005c36742dd802e0b72198c01706610f7600b83dc8b0b005c94e420b802e082a2c1c01714cd15ce00b8c8682c3005c0b04563802e49821b4c01706d1156e00b8cbe8a93005c6d14009802e00222a1c0171975149600b8a188a0b))) (q (ReplayFast.packedGroup 6 0x32401887bf0f8e164c2eb90410952130c2688fc91f9e3f6c418802d08c213d40518f7904fa24f4b7340319ba600c47db885b103a0e22018cf4d001a3f4c0648031028a0014779812d006600d44a2881b095213247ed8fc905063aea01ac00d1fa600c40a280051de63d340968033006a175c82084c309a23f247e78fdb005a13d41418954806b3d340068fd3019200c40a2800b000a3bcc09680331ba616042cc85cf23223f3c79084ad03063914195802909f21fac95c808115a6122c7cb400d806256e40a2800b000a3bcc7a6812d1ba613342eb89450b2600d47db80372cc203a40064037828a0dac3f58b430a4a00048848086806305140058f4d1ba619847e984cd0bae25142c98031006b216c1c44031828a3d343308fd3099a251400580311c8a0cac28e87eb0a4a0192018c00b028a13342eb95b90b2600147798f4d0306003679081950c8e2fda005cf4d1fb219540028ef31e9a3f640d0800b156600d46e995b9006e1604018976718a613bcbe38081016e032405d8089001a3f4a044c5d1100a3fe42dc8a5f0ae206641744081800a3bcc09681fb232237d479081831c8900de0a280051de6068409685d7208212a42668fc92a5a3f4a005cf4d009600d40a280051de63f640d0812d03f6236c46e88c3134e00dc2c0858b1f9e0204a7581091e42002c0c186811c8a547c5fa8fc8810300d401b85811fb20014779858b1f9e02847a6812d009606840fd88e100660224a1980051de600cc6e980811fb60a0c6638fb71ef2028e42d9336814305140168fc917ea1a02044c14501023f6c25b84bb1f922fd47e94081871e0014779882d20f2013201bc0051de63d34096804b1fb206840fd88df123e23744d388db118600d40a28dd32322522479080e30016060c722951f1f9203fc1b58cf51f6e03bc1ea40358cfe00147238fd71e9a3f640028ef3034204b405f80471fa63304656800b1e42060c7229017018223746fa8243134e13bc27d84bd08ce02047e48fdb298a1e5c5c140138a323f3a006c5191d3d001601a8f4d01423f6432a8005006a3d340508fd9001a3f5c09f80c70112415498c85d728f6132426684d11f9e3f247e98fdb006e00b4051949f024a004c790802119c6140414082771d3e3e5ca388f8a811300d40508681001a3f5c04480c7800a00d47a680a11fb2064c0cd94fd1e4102260068fd7000a529c09f80351e9a0e3c051882d068e3edc0448000814741fc854404b819204ec7e9400d8b760014006402ba16a406c9a6942d1ca50036a5392c5215100166e9802b000a3f3c2d685a72152039c3f583891065001601a8f4d00563f5c09a80a11fb219642c084af0b8e25844b1893f134e3b342498fc908be00340028fd3098e121c7a684ef0a063e3c72240058b0200ac7eb84af006a3d3409a80a11fb219642e38961127e1264249845f1d9a3f244b389530192001429f853d0da213bcb4d8fda805700d47a680a11fb2012c32a802a809700d47a68dd30266004c7db811f075d00ae09e85a30b2e00ac2d08fcf006a3d340508fd91ba6012c7e981770326068c79085011d3e028c06380c11f2e391428a851f01662cdc29b83408147012c7e9813d0b423f3c2d185970056028c0bb41a3827a16847e785a30b2e00ac0bb804b1fa600d47a681d51d3e02ec0514177806e00d47a680a11fb2374c559974f034e066c7e38f210f7a2e2c66494e71fb600047db838f0962031c8d0404b827a173c2d18597005616847e7813f0b0200d47a680a11fb2374c064804b04de05dc559974f034e066c5758fc71e4200043de8cc91b7505de2c085a103463f3a025c4ad006e599c02584ef129205da0d1c193095a00d47a680a11fb224e447188db09de24fc0bbd5892aaa3f2422f9422827b04f405080350d0104f601a80a10cfe00d47a6813b0c9e374c04f80a3827e16847e78581023e028c009c13f006a3d346e9813300263eda09dc0c7018202ec7cb8e451d3e151414440a3832600d47a680a11fb207ec46d88e120da252c31085db1e42075c0ea8fc71d3e342405184b105ee3f6c1a38f96817f032425c8242806b05f479080351fae02fc7e984b901423f6432b81891c8a13e4062811b942e555a05fc11b0e1204ec79080a11fb2176c01a8fd70ca202fc80f811b023e072c5dd8fc703e632ac218843b17d65a145b3413b82360704384411b823604860be8f208237028405f814d203e3f642ed811b181a00d47eb8dd30afa3f2410484c724aa04f208dc0a11fb200d47eb80bf029a407c2ed813b1ba60edc2aa90a9181a08242be813d252e3f2423583d71a1d02feb1c81cb03923a7c3d580351fae04ec0508fd92096529c87f8fc7032619441048189040e39146fd989305e63f4c16584ef09f63f24263946300c2165412b9756806b00d41049639006a08240508fd9006a193c33a8fd30b0216847e780bf02363f1c0bf8f21203e176c0d98ab08237374c0e5809e817f253c7224035834602fc01a811b065100d605f84cd22ce03740f180831e42068c2d185a1027602847ec81210392072c0f9901f0bb600d47e38fcf1f6e05dc00494970d8a3f6c7c583910d622ef20bbc07302ee2e4412640bf83c6020c79081a30b423f3c2c080a11fb23f4c25681e50326072474f80bf12f2561a0f2d29703c7068c08f8dd3013d068e09d80e70246) (q (ReplayFast.packedGroup 6 0x25ec038404b804a1e4a023c209190101164258746808721146d0403790060c5a01ac4dd0a1100ce420826c80633824b86402f877208c2016c83f132500ae3cd89308053232c5384013b09e114a006cf411d920e54798400b88d634fa004cb850a59001e2689354800b002c090800b00123f4c06e8141000a3bcc0038193035a56647ec4007800a3bcc0728029000e004c7e4400780123f4c003800b000a3bcc0158fd7198253cc0068e46805719d482040138016062472280670052001477980e500123f4c0038013115a233c0ac85db1fb200ac29a8fd6805700247e980051de653cc006401389f600247e980051de6547cac7804301863a7c0848f9700563f5ca798012805700247e9800b000a3bcc266802f050e0132014c0091fa6001c00588c5134e23440148fd70cea41047e481891c8a019c016951e80532314468802900563a7a016c0051de60394033826102b2176c7ec402b800a3bcc07280091fa6002c0c48e4500ce05642ed82788053002c01480b9027100a603480051de604c446488bf118a039400580091fa603740a0803329c20bcc0148f97068e3f6ca768f79051a018426384c11f923f3c0168461092e3c0444986af1f1608441334029800a3bcc09888bf001600247e980dd02822f8c7c584cf1fb612f4140822b02710026005800901aa39140678e9f00ca3c84002939f1de5002600580091d3e019479080051de64e7c09c40098012001477980651e42039429c8007001600ac0e8866b031241047228fc90a22393403380c50966556c5fd88ad134e233c0148ab302b217d455f4029801619ac0c48e45005205040028ef30066040c0d588a11f8e09bc6528f9d00c200042688dba8057001477980651e4203940058fd9035a176c0c488c11c8900260188fd70972391406284f90a723c3c032811b1e41001e005817d00123f240038fd7096a00147798f21006a3f6401b802b1ab100de0038fd7006a19447ec40359e4200247e480071fae12d40028ef30262160400580370c9e15f42e2803112c639144d38034806f00147798f2101ca001c0048fc90b02002c0a081891c8a019c01b8193008d00de7eb80051de6330446289a704c2547a015c0071fae00242be8fc8800f173c005817d1e4200247e4802d0b02001477980331ba6062472284fb006e3f6451f802b04c23edc0039557025e3de445888a504d609fc000403780ce03940d685db29ed00262c0800b000a3bcc01b817d1e420394004864f0cea19ac7e98fd9035a01142cf8fcf2b0e25dc4bc8933118e254caaa810b08be010ca1184ef2a410116005803702fa3c8426480090cd63f642ed80051de606b433a8fd301ca472c0c484ef1c8a019c062883a8013374c0058037099205f40a080051de633c44a295b911a606242c98045004611a4b3085f10fd62d0c569800905ce2e0c590404583121324b3b9423144a1fa47f695f714be0e642718016806f002c09c8005006e3f647eb858100163bcc0be8f21035a18c201bc0051de63f5c0988581001600c47228045006e193c3378fd3097217144b189a7006a048201bc0311c8a3f5c2c0800b009600dc7878121000a3bcc09880e5198223144d3851d1d3e5084bf4406582fa002a025c00b0242064c0058141000a3bcc023c1a92a963a7a022c0311c8a00a40028ef31fae04c42c0800b028200cc0be8f2101ca01142e18f0f01ba131c030826104de225c4618cc10352084a022c00b02fa3c840028ef3008a064c0d48e9f0c5a02140054045800a3bcc005817d1e4203940188e451fae160466088c5134e00d401bc647156500d6033866f2ab23f4a018c189001500ae25a84ab1fae16647e7400d8a2e3f3a005c00b000a3bcc7a6800d1fae00c4790802b0c9e012c8c885871f9e145c341402b9e9a00340188f21000a3bcc0ca8fd7025a197c607857d1f9200ac0238cac80573f5c0028ef30b02161c0158fce806300347eb800b000a3bcc7a6812d006603a4018865f030656e47228029018200d40cf889f1f8e14745c58fd3000212e427c81371f6e4cdc7bc8b831a3900d606080051de604b455981fb02ca077446e8c53032e3a7a018cf4d0096193c006800b000a3bcc09686830a3a3a7c44f81fb11b641b40c195411c8900360188fc9001600343338fd31e9a012c32780051de604b46e980351e4206540fd88df123e011401b882d10463edc0778ae314bd00de7a68145001a002c3338fd300623f24022804b0c9e001477991910b0204b40ca81fb11c200cc6e98fdb0976331c7bc80a3144a2e24011803701fd01160028ef3032a04b4019881b100620747ed810d01de233201ac0311f92002c00686671fa63d3402580051de604b40198dd3030603a44ce8e45065600a41b5803519ea3edc0778a99006e206c40193c31fb641a425d8f8b1146248c02240378fd600147798dd315a62d0c9a68f791f9e12b403b40358016199c7e981831c8a13e40748f4d0096193c00285810b36189404088cb1a42227a018c00b001a199c7e984f509663d3432780051de604b401881831e4206544714031801600343338fd309ea12cc0168f4d0096193c0028ef3025a00cc722819101d200c40cf889f1f8e2e2c00081371f6e428c99b8fdb17060a04839403189ea12cc0028ef3025a238a006c145001600147798f4d025a00cc6e9800d1fa6) (ReplayFast.packedGroup 6 0x52f494b890283af1c7c299408186822c745f48e9b0c3602020eac22f1829074616b8cda8397165c39641c9830a05a20e0c1d91e7906ce47d91790d0e0a7c206902525a647a4163877109e65f7a0d5c7cb2c71068e2e680c282432d7c879812116b2182c0d18b3f0ff231bc0d58b550a9e06cc5a8861f0c321c7403641b3a1e21294367975f0a5e16c49ca867c8357184c3078b510b5e2d4a0d1c1210c1643cc5ac81a30c2620e45a841a3a1e62d640908b55034601b430f811716a1068e5aa812103462d4430c871c834743cc08b8b58824343cc5ac984710c62d6c3fb914116a103a63bd87870e4101c602f805700c2141477d4009811201c47748359080e1e8c4d287eb109660f43af964301d2206c416879f114e0e34a12816f004a15e445a800881d303a462f87eb01d220144198359011201c4774840702d61a6c3d186ed0cf642740b1983d19fe088498d960081df2ffc2fd8c2681d3022434180ef011201c43af87a10e7660f442587eb06b21d0c3d18ee9080e059c0b786832c861bbc2bc8be5004a303c11f818317062c6c2fd8b2a80e30d640cd81ab00e202241ac816301fa58e407481a309fe1bb4371809306720d4422e909d28520b241c6882d214604820d1c0e902c605bc1ac819b281202243498def20fe427422e833914a20b4c62940e982c601c40b780e906b202243f5884b0eba487490291c1000616cc1ff857908de1c842368d9080e3317c402831d0fd60d6418d884b02c603f40d185cf170a1654582845d051e0f6403841ab880e1fc406b819083474b14402845d067202a20a2cc651845034e425851501a6273405b411d8a9e1932044c0fd023a1bbc1ac819b16c204741ef80890dde5ba441b888506b24ed4081805f00ae021c381814524be4fd4629419f8786306c3078c24828b05f4090411d8aa61532077c80102d1036614b8efa811302244028145099a153c2eb4089828a067c26683590fd6212c3a1879d013e047406c82ad2e0e488c0b580ef116a2e142a98088823b1e6429240d986b2036491282a7023903660cf884b06b2027c3f5879d0e8606ac0a284cd01b2488c0b5816f01de22d45c285712242022422e855d097e0d42077c4cd2caa175c3be878d01de20c206cc359099a1fac15983ff05aa068c29a855901b206420d5c145099a0d643f58415213a58f4a1482b30d3606ac2eb85610ce6150c27f96488357207440d8817071a037cb24419fadfe067c2668163034705141f185d6833f110c225966906b2212c33a85593002058cb8081910e1a1c54599419b852628f20ccc14502d1037e06f93f0832f253429e406780ce1b9480882ab055e0d8cb2f41778aca52520b0c9cf184d03fe1db851080db2ab40b0806d01fd05860b0873f02ee1ff4559419590fe48da0b0c161156605de0368aab0c022ab20b0c06d15562ab40b08abd110607da0b0c06d15562ab455a8479084e2a140b08aaf0ace1fdc44587ef152a100455189cf03ed0586445806d15562ab455a8479084e2a143f78a95065e08b458f83c71546102c4c5406d82c205dc4e7806d15662aec3018aac82ef01b46868ab282c32ab40368ab302c205dcbc88ab882ef2a8c0368ab3155a05dc55e8751032a2abc3fb86130c0654ac55d89dd0e8a257482984911b36102c3fb85671086109c9b48a85152a5eac2db87e5069a2a6c54896a720222ada0cac06d15662ab45b48aad00da2acc0b084e115462ab40368177032a2a541a68abd0e8a479c6cd93a90c16102c0a687ad1522109c542829f030e0fbc287892b228a11cc8bc89e3204a44ec55a8c97156d065655e8aa315661fac0ca8ab10f962a6c42a98730f52276c815860315761d14afa86ff08460a7c54241958bea2aca0bbcaad00da4ffc55981618c062aea036c06d176e2af2036caad2c222aec036890a82b324a42f083ee80db01b407bc62701ee280a036c06d30c603dc49d8b2480db4fbc5578aad02b20584305806c82c32ae43a88abb0e4e1f743fb87a508160dc46da823b029105669f7862718da1514b75962b12766184af3851102fe52f4066867d052a04f612c983281ef4fbc313806d89ce21243a0941924b24f1c63685450a1a58ac03680f7090a1f4c26595a1055652f209dce19260e52a4184873d13d504e61b0977e826f23c40dc81bb0366395a099c9f5091d04c6a148240808b0624022412f8d0245b46df412d82c60642022c2a71cee01141f39134824305ac34d8168821304245648c6682372a9c2f4410d90020b8443b8887054e011473b902682171cec285410997f6187c30c8ac2820733f408185d3111a0424085867504161bbc3d1410b95425e4444697d9226903be2e9888d0b9220b43d1856101dd042608185d50ba616545509791226a587c00196c4820733dcbc88aa11e3503fe55d8607155503be40e85b5104a297a073c0e701de187430f8b2681df2cbc30d8b2881cf2a345448619150d039618894e481c71b2c72740dd8a7229f206ac4a501ea57a2064c17d0be1031e647858d04320b64afe40c384124bda008c34100210016214932f000903064358340817f2ac45cf81071835023e0478454817310ac29140b78ebe01d2054c7eb0b95028e20d81608143210c7144087804a0662040c4fd184101de21b86c680e3204c66b40698f021eea033c44d063d01960c980a8809b))))) (q (q (q (ReplayFast.packedGroup 6 0x86e04e8039042e2f64036821b0c7230c210dc4271632103414f834d18861f8c42792ba842f273c0bac89d1861027601c826d01ee01b43058427013a273c326822902ea2c3c2fa8b0c82eb1fcc4e780f701de029e3f989cf014e30a42fb8c00814f20143f9841f139e1f9c3f18227014e277c8bc92d324fa1b2496a8c2b0bee300a053c75101ee416cc23913b08560c341af82e3174a5c5c34e409d84da1d4421380391daa01b4305809d014e2c0c5e887e3044e085c4ef905b308e44ec5c7842b02ea09d4052936d13621b249f1421784da01b401c809d014e2f442138b0322f24b4c36492d5297d029e0958639014d04ae21380f7228a278c2ef8b0f04c230ca053c4370fce109c1b580f72f2608c4587896b08160f24332409d807209b4036860b084e029c4ef89dd13b645e44ae902b025602743fb8567042e5e4c49b8b10842f109c07b8bcf16062f441be905325a62e3c24886c92de652fa053c0f7014e2f3ca958bca814f1d4407b84370bbe61f460e409d80da109c053406b80d61afa026c34d086e0faa01cc26d06d601b430584271b2e013404e803926ca09d450389db2056029e5e49793161100e604e8d9704da01b4305842706d600e49b28274807300e410b80a72889085e305804d013a281c4ed902b13ba255c01c85bb0fca365c39f806d084e085c09582f10ace11cc2bf4039813a01346cb873f04da03dc036860b0fce109c1b5823d044650ac01c864d042e394c13a8d9b140e102c4ef89db11f640ac0959263179e2c0c3008ccb0e2e09c45a3403986d6109c11e809d107e01346cb873f04da03dc036860b0fce201401c82750d121fd450389dd04360d241a687a9179e17d45e6421b8fca1f9c213836b108a26ec2b2874304363c1c6cd83812db100e6a158e2b264200e213ac751084e09da11ec26d013a1d440268d9700da182c21390c30d5a1b2436d8217047a09d413bcbd308e22c4a13ac8050fca20fc1b586890fea281c4ee89bb0aca42a4535423d900a1ba436d86c9108a0d241a6834b22fa04cc5e98b8f0b4a48a44e2882922d5085e36d86c90fca09b404e8751107e01346cb873f01ee01b43058427304a366c4148815081621944ef89dd13b6265c4ae902b02561fdc9318567179e2f4c35a96a725e6440412383492d462e3a095cbcb2f262c2a04ec04d1b2e09b4bc887e7084e2c645ec872b10860d34206829f2bc624ac49488fb0256306404e823d21861b6c10b423d98321f944888b1906d6088c160836f190a0f1c64b8c4902b630943d48f072291027607b836b1b2e306439f8d9b304a01342138b1917b2578c494834d108609b4422809d2632362c4138c250992430c0ad823d27e64214624412b81ee399461d404d9b2e09b407b836b009a30ec732873f1b36365c036817509ce1db40c28418809b03dc036817508561cfc30587e7084e1d446ff84372b762f3c5e9913b13be26240268d9b04e204ac9e787290d920c84861942b062a40cc2738905043a1db49f9838108320a14a998cec84e3509c10e876d06da0fd2026c0f700da10dc5e78dff02ea1cfc422864d179a1db402685f7025613dc26e82ab0e4109b61368d9704da109c1b5806d2f222c54626860b17aa4b64bc9914513c609be5038c4526721d34432426d884e01b4bc88b15189a30fc1368bd504c25e4a136c0f7186e273c3f9835c84d717dc6024261844e1f8c206834d2919097e218960d205a260212bc6890eaa260a12ac6110c2e30c2121c92d0c2a185c61242418d922d94861423f823230f2118cca7179908b60b192c881f303dc07c422b9b2e2f3210bcc4902b61ee20d7c841035d03de5db80f683472ec403640f7a35e584407b8217045629bc4458b6f1802109c1168397160e2f1c2e681a3128e10dc036422b842e03dc2ec91af11162274115822916e230445e4898f084e5e445848c15311661cc3d7979d0eee2e6c03683c5181508ae2fd80f683671d8464d40f781ee08ac55880f7235e08b4bc8888b0fde58442138181986230a45ba8bcd161a30b45fe812faf2606cc49540f7846208ac09781810c4a19bc07b41819116482c0c089d881ef222c97680f7072e46bc445823f031a0904429870b0be2315472642418f7e090c2f8412fad8a08ac313888b0cfe1754445867f241a0eac8d784270fde211403687e70ffa1734577870b0e1a17ac3ea824104421a0433f8dbf025e0954a834243acf23932120d41127b62e220dac8450e8a06d2118c2312d8908fe42b97b910b108c644582310c4e2762118c14d0462109c44587ef139e3064205823f16fe2f6458c834d0eae0a7cbc6423fa35e310a118c88b24523022115c22b1116107c0b192748457222c3f78bb10456082421391af11162f341a68c29161a0a7c20697dd0c6a30b490a8bfd181a06cc47c892b2c5a0fa463d83ee8457222cc06421791161fba109c3411d360002108d7cf27ce097cb2f40adb0021172046c0ad011901261ab811928a64044131804906b507ee395840b11f626243da82c083f325d460941d7aef630b203ac84b03ae11741af84070e1a1c5438f80750a65075e2028d650e2a075a09cc1390d721e44157802683ef10dc0a883f083e72204826987c83cb1dac9568bf283c73ecc4388fb083bb1fec5a341af869e10bc2b586fd110215ac4b8404f835e24740278e7883b3) (q (ReplayFast.packedGroup 6 0x27407b804300da00e4213815902ea309c0778c3707560a7cbc98751246e511449581fb043a26f20bac1751b2e14820ebcc2d139e2f520bac04300da027430b836b2f22109c21b9793228a278c2ef826e82c3309c5e6825526b230b20acc09d008601b46cb9445081603e43d785c0813b05d43dc89cf17b20d342138b19053e103401c8c192dd605341f78929125623ec421836b02b6312411882611885010e0ac809d02b2109c136815902c25d9c021840d00725e4461697d1173e047c03c80d516a646b4615416182b20584bbd8c1a82c31fdc021803902b2058430985b706d65e4410a821703be1d440eb42178aca159c9bd8c0c842b109c3438689042a18041cb96a916a630a464b8c2a842b1a243438b4f1822325c60941df8072010c0ac81610c261fdc1a6884303be1c5cbbd8a2883bf5aa4606885f0fca48ba0b0c0f72ef6309a0acc89d0bb2010c1a6842701ee5e440ac8b09181e3054bf7840d2fa210e45cd8b4f023201e46098c0b047a09c46084159af222274021834d07ca00e421380f70fca15a42fa8b0f186e0a7c206872b0ea25eac5d08159186a20e408c8c1d1bf61bda0acc8430d121fd44558baf13760562021c043042e2f62021c0f7008605846198d97179d0586021823f1b2e00e411580ef02c22f34b54852082c3109c4e7841f2ea6058cb6f87f315fe30b45cf86911d362ff43a887f90dad010e213804301de05840ef89cf2ea62c341208b9e83bf5dec5e64161808603bc309816103be2f320b0c7e30d2e109c4e7841f2ea6058c11696df15fe1b34616819f173e5d7c5a98987185503be07b8161179d010e07b804301de2f3a021c043045504e6113917911f64b4c66586c926da2d1a021c5d9049100e62138039043604e410f8043042a2c0c4e78b0d049317d411442158072086c09c8043042a5d4c124979117a9092601c821b0272010c10a9753043e182c11f977b179a1f9c3a8823d17a604645a3829d064610b45e395f508162fbc47a90192a5609da10ac60b047e087c10a8241171e273c5cf4241848209244e787f317f909263fc883f178e2f349149767217222245e5856517aa42eca9542418ff21cc412086011791090621389cf083e058cb6f8aff185a3a6c3f642158c1608fc10f8241042a097c2fb824884ef191c5e5425f86961f9c91487f32bea22242058bd510f24412124cbc726022d32120c5d9171e1fcc11485fb173108563ac829d044e1cc4343883f06961fe421d88670bea277c4ee89e322f2260c4cf891915da1a7c969902508ca5f8c2b684b708f624d426b8249042908fe5e889cf0fe630a411482258bf63002021c039043604e4112804304ee09ec30587e72bea102c914825f069a10e4444821f0c8e08fc13e827f02323114c45824084ff2d445ad988b2f3909f65d38b4b173908fe5ab823f174509ee30587e72bea102c914829f069a222434487552276277c4ed902b07de622c61f85dd2fbd09de305821b0fce0894afa840b00860a7c1a68139007209dc89d89db20560fbcc45814d2eda30a213bc60b04361f9c11295f50816010c12f834d087200e4bbd8c2b173e04645a940438072109c136842702722c443f1834d0072086c02187c50c8e2c2a021c21b084e08949148889162a04e41a687e72bea102c305843915ee00e410f8b1304ee276c8158119160242cc14d8042844b00e410d8139043e109c1128b07084e17dc1364277aa5645343598b0b1602019c57b4225869a00e410d81390c160a7c206822518025e4461f97d108722e8c5ab823f0e6a44ec4ef82572ef630a2112c40d069a086c30587e3044e08949fd890f06e508f63fa927d239a4492112c039043608943238716844b089c3f1840d053e0d3411287510eb208f44898372847b089c398917911f64b4c81291e930a611d4140832d121a1b52112c7310d0e103414f834d107e08944d182270e621f8c1b99175122613cc26f4225844e1a1c41f8985044a409210fc60b084e03dc5878c3301de2f3cc45821f186a1d6c3238c3727da307210fc0f7084e2b9458740ef81ee273c3f980ef045104e611e80392ef604e407b821f0e2e1fcc5e78bcd045717d45e4421f845603dc6cb87d68273086c01c860b084e0dac07b821f047a09dc14f979126ca09ec61b8c1d186a1cac2b58689027240e41cb427b86d6109c10f823d26ca5e44305821b069a00e413c86890fea09c4610912513ba415c605427184ee15ac13881398fea16dc206834d0e7e1f9c213836b108a48a4a13825f175e1f945cd8b4f100e11343b68b65027220a486142798bea304a13bc42701ee3a2c58742718bee0e5a11ec6470071087e01c8647047a0d3410d883f0c161f9c213836b01ee1c5c91495f51112102c21c821f185a309c60d8b532a56325c4ee8c0d02b630aa11ec039084e5e4411e826daef62c3211ec36b0072086c1a6840d03ae182c11e4241aa5644ec60f423d884e03dc12f84392ef6309c5cf8b5302321134615913b13be262412093ce84632c643ad86db192e31348618ea916bd087ebbd8038843700e444e809daef630c201cc0f70436193404e8c250072085c5ec8c430fc61a1c2138b19187609b403687e71832159c841821f17563124403849d18b6109c4228745210a317411887430aea15dc91d80272266145c97e423186c2125415a84a12021) (ReplayFast.packedGroup 6 0x9b6019863a84d700cca6f4261806644d212fc03319f1096e019900084ab00cc6294249806647fa120c033193908fe0198c60847b00cc447423780663102119c033149108c60198b16845b00cc603422b8066292a114c033175108960198bb8843f00cc5ae421b80662f9a10bc033188d08560198c92840300cc5eb41fd8066313a0fdc03318950796019842883bf00cc5be41db80661d2a0ebc033193107560198c1683a3097493b841d081213ac27681c586ce009a0e0c849103220840e241b590220d5cb1c96b12131024e1ec81b5071603f44348233046e201c39e83570126410482a85d7104e55f458281c12c72075419a81d105de327cc418b450321075639e875f0c6d07064039407078231dc50083130c6d024e1ec81b5071603ec07e8869110a201c39e83570fd620d40b486ed0f2a024c27f8207280a0624a0392c108b506660a08198836b0f642109088832b00cc61c4181806630ba0bac3612da1036e4068bb281831c4c38288470182036c0f2411587a22d4a06ac0d50d9e43c496a81150cfa0a2c2b94171806631d2002c033000905660198c22829f00cc0a78cb90c2a32820a7c0330c2e187c64941398066409a097c12f027238ec15c8e3682730afc15e8f6e825f3ddc7c982bb1c8503de0b59224802300cc447801081371cec3af809a81c700dc2d840dd8ea203743ba409ba39e080445c40338066038c04d80f716e23034b57866d17f1038e09796af01c65abc2fa809b00662dd2097c12f013603dc5fe8601184d04be2fd80f70bea2ffa082c171038219640fe40f9a0aa02d2077c76504b612747b3806081db0cec17640e381ee00cc5bb40a783b619743298fa88137029c019809b16e200cc04d8b7f01da19044e78b6d299240cc036860b0bb203dc5b98b770b7a109c57e829f16fe1fdc50a8a130fce5e445bd80e30ea254ac395871713ba276cafa895d2056102c858910107da0fa43d98105029e0d4c23184da8137273c076864120665abc9b497ad0e2e1ce404d80ef01f2180460c40f9a06603b432089cf2f5a4da439c809b01de116494b87230e0a5abc38b806d1bfe18043058c0b182230545cd853b151e041c77a86c90d96145cb6d8c1281df03dc60e8bcf187630cc61b89e517421fdc34390c9181e2774050c5670fc20282076c4e70bde05bcbbd903301ee01b412180ed0776116c819803301ee109cbc883411f320754bfa89bd190a1804b57839681db139c2f587d50bde40cc01980f7257e1db41d5821d05561ce439f87450e2e038c3f7842501361164b27817d071a20ac0b440e381ee2ddc3008b708173139c3b684188137109c21283a0809b31fc6184043900e21243f587cb19a24eca020c7f501c500e60838591037e124404d8f28806700e443f88010fce109c02680330082010c483977301722c32021c87f120e30a2020c04d008601042fa8c10813b073c036404180661f9c01c887f23c6200421397730856148c04e40338066010204ecb070bf62c22020c039014e21fc020809d0001029e43f8906813b109c5e6837715fe3a6a020c42700822f341bb8aff068101063f3887f23c6109c4e79791178e1fec1a04033809a1f9c01c887f23c600cc1128c10806700e443f87e723c6010c0208279229e494c30587630d0e1f8c04e8bf9178e4b6c2258b9900da0d2c9088bfb0b7a00ca020c841009a1f9c01c887f23c602745fc8c01178e1f942b4841f06ee2bfc9f28b4d180a01045cc409d8bb2010c11585fb045101360ca8038808703dc2138b0f007221fc40087e72f221b7c91b8b81186e107c7828c330856251c5e740398fce03dc01c804300da027407c804d014e1764bc8813901da03bc61b8bff025e30ca076c7e7007203e4053813902b206146cd870b0bd615bc38b8601014e5e444e78c1501da2f220acc0392dd6029a09cd62b0e8a57d4a0c84e1030e314456840a7809a027407b804300da029c91487f3111204e46138c2d26ba2f3209cc7e72bea102c91488890fe6013407c809d008601b430e87af17aa2f443f18227047a097c13a8b8f0272244c4ef91250f620dca053c0f702b2029c0b0cbff025717ec60740ed809a03e404e804300da04acbc940a7808601b404e81590c3a03b43a8804d08e217040ac85f7008601b404e80f9009a03b40ac861d014e0e5a0acc0ed0ede03e404e80f7008601b4213836b184e2ff40c0861702b2277c8829309173e5c7c63c415981f230a421386cd22f24ad460640ed809a03e404e80f7008601b40ac8c27185a30a430b8aff0eb62f340768c2a82b303dcbc8826b186d013604e804300da109c02681591619013607b804300da02742138b0f01f200e43f3836b139e5e445818b1502565bac0a6804d08160f245838601161103e604e80f7008601b401c84272f2203e45878b150c2e056458689cf288a2c0c584840b069a10dc3f282730dee053480f8b0a82b303dc2138b0f0fce17dc58387f32bea366458140f9813a010c03687e702b21fccafa840b02c203e43d7822a82c305643f99791013a03dc021806d02c205643f395f50fe65e4439f809d01ee010c0368039075650648f3818704862b4429c817503ae2f2c39587f7007a0c8c10e8b4682eb03dc021806d0072479c1219419029a0eac3f395f5081602741a6904908e209cc5ad874d055606d20acd7910e7e))) (q (ReplayFast.packedGroup 6 0x52f428e82d4835301441e8880111961fac088809d0326221c179884b10e203f450481b11dc20b5c07e8193041e033c74a81a902fa3c720d8c19310961fac07e8a0905960b6410780cf1cb606c40be8eb685b3064c42587eb01fa282416b42cb8326212c3f580fd141206dc0d682cb05af384c31494bd2a02541c16ac05904aa002c28842cb81fa083c9de80cf2c0239ba163c1931f2a3b7479a81b72a9d01465db90e500a20bcc31f82c7028a17e410942c78c7e420443a816193ce0952028c051210221d417982c7137a18fc613922506ca0d9c2c18160858f0bcc361908110ea279c5ff863f025704ac61340519002014446585e704f9014617982c7000205bc028834504a90b1e1a0834502de0952060d6d50181043e315810e813f105c04f408181020d12020c725008101ae3e4806a83e710dc0f94131882a04c215fc75f15ad071e4438c24837313740e341438292050a0bac88702e900fe0dc803e80931fac02440a38e7a028a043c057010d0a26b25828882f710fc0bd42bd910e18ba15dc73b18c50ae61fc819483df1f340f741ff90261a9a0fdc83f03fd071e39d860c818b1d0411a80c482af151494892b1285205ac0ab41b58a8a055e2658cae81e318fc078411b82363052097c111047a04ba08dc1fb0c06046a0a0c4370281046e15c82bd057e0aec0c9815707ca046c1658c4d03f61f740b7837107ce102c58a873325a22e9c9748b5a82af2f5415e8c4d05aa1fdc15d861f086e07ec0ab8b1512ca218a0abc2bd189a0b5415d861f058d010e424842100862a640da8ac102ae071a163c2cb16b60aec15e8c4d086e30dc0fd814116f6181c1638c0485970af462682bb186e10fc16582d502f6276c81582d703f6189cb759619029a26d458a42d78b1207ea16ac2bf18410b2e15e8c4d05760afc0c9811b03f62f541e883e716f6585c58a42c9878e16ec47e42c78762257a0dac3d903690afe0fd903310f50af65db8c36857701b4bbd82b990f607ea15ac42124d6025c3c442af82de1072150c7e90db64d6cb3187052db50a5e40288cb07c61594c21428f86ae201c54c83d90aca38d41e0404588360112112c7f704490a361ac838c83971fac40393b3258a072c668428b803602d2113c1df0462089c11b4289adba5a4c0b19647088e49dc3e482ad04a2212cb91804709ca43043c58851066e476a143c06d02ca0602014c0291bb90a160ea8601032909d613a8200839305f40e44283907e1fdc917952a84ef200414141b38a8e06ca134c2ab055e01f2106c76d0c5a204cb4392090156124424d86b7048e0b441de4169a0aa05a20f6c7e901ce07b4419420b86da40f20f6c6e3047906ce423888523821cec26e81b282eb18ccc43409f81fa212c887880707b24b0c962907f013e13440ba85d707c605ac34d408186b21054040970083a70cf462b407180e238fa022d845008901d6446807483a315cc40285cd0c5a19f4104915b0415050e0a18b7481cb03941e0419b84f610fc974821e82d34c6419f40a18d0e0282047c0eb110e023a00cc7e9154217248c28c8f0dc647ac2648831003249541bc41418dea276c2079325227e408a097c14504260d040b48000823b0a8421a875910c104460888445176e074413e4111976e05bc13e4109a64e0652028c9bd00a2092200ac01504d103de77483430d2503b62fc86031819002620b800881d7221ca3040e7906a007441740c5af8a132a060c73d06b203dc68082a720c2105c42587eb0fa24b0c0be81830d1e0024b2a80ec8103279c185910c80eb25bc341811d0cfd00a6215811111dd001e003820d20a9001e0c481ed052a174c33b81410316001c3df87cd0faa1f1c38885b500e22e22003c1ed041258e40c5817d052a174c33b866b028217b403a87c10f9e1f24075854315a61c441c480070dd60dfc0148a990946232c53b8e0f025e039c7018b0080eb07b4335817d0bda0824b1c818b0ba619dc33a8141020601d4423807b10024a7c903920522fa03047c382e1091e09dc040910a80eb040c33585ed041219dc33a864f00ea17a48038e551c3e3cac27c80c50f3e555c80588b70976150203ac66b0bda082433b86750212066c03a845a8337100c1dd84891fdd04262f682950ba60964084839303360cc44cc925f000904260848f5f1c3e1e7a084c1d30eda04248678e4c83db062429a90410a2204e20e0c371029105a62fc89bc828b0924361403f836e00fa056c0ad2561043e321863d02d102be1d181ed00d9008622c8a5108b90076010801d03822064410882b015e221442483830f3a0e242b78168815f20ac01081c1047a208440c863f07a221241f083d9039e282445783df07564e3cbb08455070a0aacbb084e710925a8411080af062247f4260855e80fb212445e8016804307041ef83e10ae620ac00e86270cf90076273884903825dec40c882900fa009400e8017028a0f841078059003a00840878d27027214441dc923a828b19c40be85ee80fb212459a977b038205141d583e11a4e34c48a5810f07b2206441485770aea179c013807d1bd232a4157823d05071154bb041458ce20eaa019c03302890a0601988d484ff00cc4594149806605220a1c033028509f60198a7a84f700cc295427980662f1213bc03307b509d6019918084e700cc742427180664cba137c0331445) (q (ReplayFast.packedGroup 6 0x113411780e30c062e5a071c44d045e078421587dd06ae0f943f583d901c6181c2fe83812fed038e3a880530e4e13c46d391830c161fdc3fa84fd15f6173408f80e283c310acc61844d16323064bdb8baa819f02740678b1900da0274067842b070600040f082ff060611340368c190fba5e8c30185fd08220d241a78bc11862088c11083a8870701b460c81c50bfa181c61896ab1811033e3a8842b00a61c9c1f2806d019e2c3c1c48b01089a0e2c1c686070bfa0e0a1c6c75100a61c9c2788af687170f940b884f115f10e263a8805300da0e16584875100a60f943ee85fd0c0e565c1c1cb0707035aac56f437f82de212412e828a86f30f6420b908906ef03ecb1c80c506a10dce3fb86190fbe28420bac887108e073c31982d900f605d20e0c40b0381046e75a811a80af015c08d40278ede009a097c76f025d010e3b7804280231dbc00842898512046a0d9c1b3023501d603a811a86df61b408d40218042046a004c0090235074e0e9811a8033006408d40c18182046a0a2c76f0289024e049811a86d346d408d409b8136046a109c76f04250d9e331811a8113022408d40e981d2046a085c10b02350c6618c811a8207040c08d40d381a6046a05bc0b702350a063b78280818f031c08d40a98152046a051c0a302350d96289811a84ff1dbc13f41e18ede07820f7c1ef0235079e0f3811a801f003c08d43638efe046a1b0c6d902350d76550811a86b7270c08d42bf857e046a1a3c6f102350d0e70d811a86835c3408d40318062046a15dc2bb02350cfe62c811a85530aa408d42e585ca046a19ecee902350cee3b78a2086731dbc23f4337922a046a19acdef02350cc654f811a865f357c08d432d8ede35f2195cca902350ca659e811a8643538c08d41b98372046a18fc55702350c6e47b811a85bb0b7408d406980d2046a18bcb8d02350c565b0811a8627607c08d430d8ede5122185d28b02350c264fe811a860f2f0c08d42fd8d4a046a17cc2fd02350bde1b4811a85eb323c08d42f1ac92046a177d59b02350bb627f811a85d32c1408d42e7b09a046a171d12702350b86bee811a85bf120408d42db87f6046a16ccd6f02350b5eb97811a85ab360c08d42cb91fe046a163c8f302350a66890811a8517239408d426b91b2046a132d3eb0235097e8dd811a84931dbc124424da30a046a11ed1c10235083e8e1811a840f475c08d41dba39e046a0ecc6e3023507163b7823c836f1b7408d41b1910a046a0d6c88d023506a63c1811a82631e0408d41298ec2046a093c75f023504863ae811a822b1cf408d41118e76046a086c737023504163b7834081ef0cd408d40f18a8e046a053c54f0235020e3b781da80a31e8c08d402b80a200ac10f405180a2020c4468b54810701446778b5480af588cc008009040e03da028c0512dfe014402b858516a5015e0138b5f0236087c59c816300a2408457b9029139640644e892772f3a2d445738b3f0ff20d2cbaf8b590d12415c5a74051804e046c215821f0242276c44d805716723dc4814840b15ee0d14304805080af087c5a785fd0229015626e854518da4e04a5e85330eca42d4b3d405184d62d32025c3650389009e0138bb700a22d5410f804b0c0a2d32028c0f1176e0954025c0450c7e4fa2022cbb704f900ae3018b4e804f012c40091f105e60144025802b0682106c0888045004e21b420a8bdf28524b7c680936f02361914126807b217e1e12025c2f300560d040228051110e05bc4378160808b00ac17992eb068220044259061244a1f04388402782ce50a40b580271002012a015c05500a2221c179802b2e320112015c11b0056029c02b80510056457443894190105029e1798051110e097a02bc11b00560bcc028888702de097a02ac11b0056014444382f300aa21c402b89bd014e4fa412f40a7814e363a067c6031611029e30282488107014444382f3049236e44de405780a2015443789e700ae221cbb8825480af00ac02a844b00da0144222887105e60ff41f9805703b2043202bc05110e20ff43ea85ed0236221c179825e80ab015c01581cf00aa0444a93928880ab2004bb0811b00a2221c179805480af027402b812911d9015e179880123e2046c01583230222015c94892772042092457e8b01107a1f7c1a5863f0a4e191458695cf16161c1c5894057822201441798193297a046c0158323110e48ac293864500ae020ca1481312b9e09945858b011dae2c4a041c16f0236015620d825e805702740c98051110e04440678871020a00ac97f808314fe1c2480f91d504a900ae082818b0236014404e81a9019e0414179888710e2064c022802b00aa1b4c053405590e210ac4438edd058e203c0db81ad00aa3a3ca808f18814f029c084402b910e064c438807b103e0ca4aa6802b06ca0d9c16d402b909600aa082c051019e21c40d4809d0326221c17981270c52384c1fb9507297a043479a810906560412093c111013a064c94b40cf822202740c980cf024e4a5c14c4127819e044404e819305e6049c3c7812982de0144443827c824f549c093812900aa0a2a067c09d03260bcc0d880cf03161bea0d8c111013a064c0be83cf2a4e4bfa0d4c111013a064c028888705e620043f588cb06b2105c1e8870103524a44186942910fa059c88392e7036237b407e93bd0cb506c60c982990df6) (ReplayFast.packedGroup 6 0x39e11680e901ce04e2074c5fd17f1039e0058bfc81a304e40058260819b1fac11a82ee815720cc07488348107073ca834063950211143264003a20e07140018314801b14e4031800c80cb13843a4824e80c7138431f983b2066018ca0c81872701018e31f84e1307647540e78063297a4e02031c63f21ca00743b498291002037403d84e1307647544a080ab06220c3c03187eb01ce496402d8cd480c71384424925928321f542ba93b506da2e4c110400da40614e431f80cd001a5baa01bcbcf17b62d52006c57701ba16bc03d863f09ce60ec250925326fe009c0e7816d06da0074715800d074a020c78496390259003631f84e730761efc40480dd0b5e01ec3b480e70d761284013836d0aee1f54424800d03ca0b3c3548220801b0374013863f24a61da4a1b88090b5e052403d84e73076558c0e784a1003a05f453c87bf01ce1aec715836d26fe2e2c0b685770faa10ac03696392d4a060c09680371e6a019413b82b705e600340318ee50342078a006c333001a2eb2066d2030f7e14e431f80dd09ce60ec3e3856f0aea01ecab380e6816b4de4b4f40878e3e1c34bca8dde807f0ba40db88030922286c073400380da1174001803e80cb020c784830c80175b1403296a53032189c00580a702a6021c33f8065029240c43e387bf01ce1b2429c96c5029a5dec036856309ce45445db9639030a33a428c95071cc631ac1d9830d038e1c8c35097e52c6a383c08b406580165b142b180fd0a9601942b940878016152c2b196c50baa0decb528065830a021a005d0310f8e1f54c0c86272ef65b14a59806d02da139c0a99151176e2124be9867d003a06b435e88270baa174c33c80b5265602ac06880cd077e019402a8e31001604f4b5283a502b60cccbfb94b482b7068477387731dbd04f677a81a11e9d02d66758295027a02d20a9c17d2d89054607881db051606e426e809b068e0b3485a810a81370444132809a828b0a6432586450362211c17c82e303b613740d9809b06c60aea0a1c1cf00da05140a887ff02861f640d74151976e073c84083e508aa06cc11485ff0bf22eb20a2cbb7039e317c84083e508aa06cc5fd85ff0bee08520a1c56b039e01b40a890e50c164204215834f259e245c4ad92dd05923b4a09bc40f0285037631f8298807f00fc06e412dac561c7c88c86a903e102160ef821702b60562027c06d010a013a057c6052141021604280ae809342d429683072a3500fe024803f1cbe0694765404f826e013a02dc7c70faa016c038412582de098206ec0dd0339034e092910d02de034a092c16f0352279c069c1ad04a902de08a884b016e034c1a1411995da08da08bc9af135a40ac44d901921921e9c3d887f730de0fac10d40dd9aee287a059c8710389022e020800480ef105c0444049807e069c0dd8e58806b05144e0823103fa1d4401a81df000a11041af92e9029a592c4ba816f00da085c0c087f50c3a217c4ef9179132e49f411b804902b207542fd822d041a09f2024c08b11ce08b201ac0b3028a27040fe87510092085c4ba8034809305144e081fd0326012403b92ef04f101de6f181ca809308c40a289c103fa08ac119842b088208040ea80490302064c0a2876d04621a242208201138207f43a8842b21e6277cbef84d313120d5c3958e6b0356037418881e880931a243a890f313be5f7c4c4829f13b61fd4395825700ee17d4735835506a64c3c72797e509ae12b41938196806b27040fe8201086e4db480882630092045c4248034822f12440fe8201086e00d43e5815930fa187c3fb89dd12ba0a3a01ac4c504020d5c0fe81810f5e09f4130840b01fa036483b83b7022e4cac04a80348093378c02440b3808201b40ea8145138207f43a880790232056412085670166217c4ee895d1ccd02ce3098619032a060431596bb02ca17bc2bb8338813b2d3c0b884f118310106036809d008202cc092800108ae2d1c0da8bc917b21f741ec87eb025a17f4bbd8ade825b1c9c21587b730de1fdc4e9898915aa1b241408bca8003000422182093002105c0b1812d01f60f8ca538152800304140e28001172e180c3bb41b586462c0a092c0b3008201b4223812502bf057c5e7412580da5dec02080b300da111cb3e8bc70bfe2f32067c5fd179102ce020806d0166111c10040b380da027402080110166082406784433002105c07e80fb025a04940a9c63505660ac40b1820903d606d499640cf80820802059c8050dce0802020c09d008201b40678011089a054c0f0816501661db43209437292a139c74e90d5067625442bb812503d507860ea8155830217ec1164153808201b40ae827c8083033c04e842b00da07840208249064a0c8c226967d03fa08a4a0989dd1232277c3a8872b045a08240fe829f0452271c0a6834f0ff208cc1f286352ef629140c081010c92260c0aa8153073e1a2c34688988083033c04e81fd03c2033c04e806d2ef60604020811d845a03be2fd81d4808318d41f2842b2cfa151422b821f023a102c11780fd046e03bc0208216823b0a7c395811d11ea26b416282c1131a01fc11186c90a223764b7482eb153108be3a086e104124b0c07e80fb2f8e08d41db84ca83c3033c11840e38e821b841db40cf813a10ac03680cf03c21d4402980e316020e14215806d013a033c0f0875100a62c243018b0e81c7)))) (q (q (ReplayFast.packedGroup 6 0x1224888807f00550216068854500221374508913b0ff2307c5ce897516a201fe739807f01690156068834500221d442fe892513b62dc444d801120522c22023c01100763074084837316ed000600880130076320c06884dd002258642a280b50002015415681832445000601391110001004e013801309b2004201cc0271139004e009803d1815004e008875101a2009c2ec80470c9a1514b0c806d0c161fdc2fe89250ad627744ed89e112ba226c46b8b0920522dc420b801300c24acc5cd814d02ce00e2023c03b002218d4641403b8bf2004201ac3e501a200443938035039e00ecb0c967d013a00f62fe80108077176413e40358bb209f41f280d10022586401a85fd02e100d60688011006a01b43d784d8806b1da415e81748067181c073402f8c06306200ac42b2ec100460178011050a039a008c011005e09f2008c0b302b2023c0fe802f032a54ac4ee895d13be262430981c50fee21240ea80b70022440410b810102ba01b4019819724d6246c29c897f007607d411b80150a360e1a008c0b3005e023c0e28035046e1a1c40184e1109205640fe81952a56276c81581d50ace1f841418349002214a4bf692690e8601b40a682790fd6056a008c08f03fa02cc0ac87f7005e0654a9589dd12ba184c0ea9053092244040e2803500224924b14819702ba00cc03640118aea07145678e7f2cee58a4008403590061fa474c86db145e3a94417402f81ee023c0fe80b30ea200bc01a81d5007a011c0a9841706b201b40ac856b03fa04f43fb8061045209ec92f905b029a059c4ee89e112ba235c2a28039807211740ab406181fa105cb1c835101c60de2023c03d006a0754017806d0166056404781fd0fee1d44100892f04a617ec205822901ce4b0c2a28376807b00d40ea802f00da02cc0ac808f03fa1d4401e820104a607cc2fd84d301ce08a421080fd0ef2156a01ed06109d2049201ac02f00da02cc0ac808f03fa077c0fb8201006a13a408e4035811e07f405981590ea2045c01a808f03fa02cc0ac802f03be08c403681f704021d444ef9179120200f410b89750eca087c124843f053a0bec1238cb72ce21b249698236807b277c4809179011e07f40598159005e077c118806d03ee080493e823703aa00f42fd843f01ce239c10f403d83aa023c0fe802f00da02cc0ac81df03ee08044258035100e0d7c8be87e9046217643a885fb01ce239c74c94270a8a1d0410f82490af24d9c14e82fb01e6025412382d1078100d60ef802f00da02cc0ac856b011e07f409e87f70ea220fc114827b006643dc82d834b0b76277448c811907360f1c715808503a900be08e8635005e023c0fe80b302b21d4449289dd12ba277c4c489010412064c09e864f0fee08cc11596190a8a59f411886810cfa087c12481050e5620ac413898d135200f479e80cb094e12ec474402f8856023c0fe80b302b21d4449289df11f6082409e8635008e201c07780e72c32151426e967d046200d433e80b5043e092408282750baa174c415881f104e01fc04a8091053a36a4ade80610d7200bc113872b058502ce04781fd016608c439580db0c1603ac0ca85cd0016060430e806d0412035433e82172df615442a580e7025a10ac02382d11d9d011e0fe823f008e09ca096c4d50fea1a24324901d0402011c10f40eb81b6023c0fe86170c1e04b206dc0eb00da5d9c0c0816d01b606520b6c0eb00da5d9c0c085cd041203bcb7d80e681d702cc1188173032e0634100829f001606042e6816d0e56201404781fd0ea2611c3d789df13b6102c1389179205603f41ab96e9258601c407581d501f61b2411180e715b20edc0628236832f023c0e28034831b05cc0ea81930b9a002c0c085fb01ce18b42a284dd2df631b405a849f012205fc0c6938d03fd05ce0598231011e07f43a8822920b6276c81581970302272410080db032a05cc2e6880501fa232c20b805b03a105ce11481df0696065c0c0808f03fa1d4482d89dd0ff220fc0ea85690fca046494c8173042d065e047819302da002c0e2976508b218e47f7416d8166023c0fe816d0302002cbb381c500da00d413d416d811e07f43a8816d10be44ec3fc82170452065c0368279087e25d410f419780ce2b9c13a416d811e07f40b681950b9a18b40ea85fb01ce151426e96fb016a08240bf806d033609e20b6c9dd085602cc04781fd107e193c0e2801103aa00d42b485fb045208fc07387f911ce4bbc08c81de816702cc819818082b708040ef8149243502ce05981952c3204720a9c5fb01cd036e0ea85d904b502ce2ec826c811f20045d9827d0016065442e8027011e5ccc036974302b2185403d84e1001a200442380b7120e036c8ae80b310de49641d590030f7e070c19682491f51036e013820110ba023cba1807b0016065405b8907201e002c0ca973300da5d0c0ac861501b65c3c01986f2827b186407b412d83020a1c8174117924a03de0058180811f023c0fe40eba48a260a047c08f0271036e2178228816f05642de81d4811f03ac05b807b199a023c07380db04520774036842b0016221c0ac803303021ffc30d84d5035e25b4440408f816e01ec66682f3011d02de4058bb3206602da074c5f7030102de0c080e70bee065203bc0f70836212c163936b2b6a0a9c0e9835b016e0bf418c405780ee015a000c0012dfd) (q (ReplayFast.packedGroup 6 0x1cc8bc808d304209443e0804b284e30a493e92d318561b243b3806a806b064c02096fe805f0034013800118621d440098b0d002a064c42580d100221c9c573835f2b7a5054b25812f1836068c596829b0e2a2d4cb1687f70fbe493c42687a51852201c111860b0fd23a6415091fd24110056009800d004e000406880110e4e01b400a802f038a00dc1af803918622c345ba87512052274c4e5899713124064c1b8c1b006a10ac63c80a5041a30aa01ac00100720044036800d004e30c40098b0d002a2dd481489cb203260dc60d87df006e00d46d390f30c1620e46154039806e00440008013002a0034013802f038a00d406884e102de49a49f482af003a397497487bf0c1619a42158ced30de369c36489d316323a1c5af4037801a009c01781c5001600440008013002a0034013803500da30c45ba8b9f30aa384201ac1c1165900be00a800d004e0344008802f09c20dc49f482af1cba102c305842b1b4e3064301800b187500be00a806d00260034013800101a200446188b0d16ea084c81489d3139645e480c85f3173e25d4615927d11ce30a200ac06d00260034013800101a2004439383d106b2105c6068c31161a1f743a88015173e615495985f32b2e059c0b589df04fa262401a802f006e1c6456a8de50a7230a41dc80c501b222440be809505a500de3f586c9233500d6036800d004e00041e88c31002200545cf85f313c2235c4ee895d1232277c4c49855181a09b4959814d0ff21d440098b0d146228cc3938c1b091202fc2b381bd0b22163c0df8135095e02ec101918911c202c4192839d1e02393a017c00d004e000406883d118621d440088c0d0fba004c586869b056202b40178c291bca1b243658211185500be20b8235077220a414640158002003401380d107a2105c3f58013109656d407e8213038a01841ec8a992586173414083e300b60a440c180fe8027003401380d109d202041a281c5013d0036068801500720574006803708b2004c017806d086e004401a88490e4e00ec0a48e5d09e2565c48d8b3e8077025c036926b2c52131c3a484e1084208ec152929724760eac28e80c91d4d00de00880d100260054017803d007600e401a800d00da00dc0218b70806f00440688013002a00bc01e800d028200dc121403dab56479c9d487cb00da182c0a6814925f100ee01780d1002a004c00887dd02ba01b401d843723ce1f2c30581491b4d00ee00887dd007200bc01a8015001a004c0368437006e090c6d38043029100e60088015007200ec5844039802a00440178035000a00e43e58751002622ec036808b00162bca01cc011005e1d44009803916124fe45cd40398072276c44d8011002a004c989803b8c06002c5874039802200bc3a880d1002a004cc398b0111760574036402f801a00dc61d802f002100de0058014806b0054006800b038900560068013000203440088c310ea200540e29619161a22eca0e985100d90056006800118621d4400980d10022005401a8053161a00dc4ef89dd13b645e437a8b75047610846068c290c0600e46138b9f0b9a028460d4039a0fe1b24b1b92c2806f00046189847219243cc30587f7185603d460d4035801a00046188751002603440088727085610dc0268c7d00da00d401b913b27da30ac0338c1a806f277c4ed899711364ec45ba93b3164641fc08f824704c61b2460d86b5185500d603c819f2cfa309a00ac00d000230c43a8801300221c9c00a8437009a31f403692c516ea00141a693b10546274c4e889cb1312406460696f718561a243fa913b2dde2e1c3058c1b0aca047cb404015802a00040068c310026004441e8de11fd630343ee8035173e1fe4c39834f0af500d60088001002600346188015181a1f743a88727258a04dc5ba84f12306275c37a8b530fea0a6c4d7913d185500560008c0d0002004c0068c310856005460d875101a2004439387dd006a4b1409b84f11b4e460c5a9860b0fea1134615869504b2081201ac00d08b2030c13e401580021d440088053161a03443fb90c913ba276c37a8b7504764b146068c2901422e7a006c04500260344008800b001a5ccc0368035002a00e45a7843300762c2493580372c5100ee3a987270646249c3874039802203444a08b090c7e4574a0c83ab0856053410e98690e82304200ac03500220344b99806d00261c9c0a48e5d16e261bcb0a89cb169e41444a08b092bc6200400a403581a25d0c0058013002200e401a8603183900e600880d12e66002c393860326264ec45878b7724d658a44a08037856a08ec49d80830df100d62b380110fba0344b99806d0016004c41e89d313a22624301803517420d3c8a180a12d4e2c3c6198c3512821b0201ac0d12e6601b40058011006a2ddc8078036806b0344ba1807b0016003400887272dd21b243ba874f0ea630d405e8b54802700045e680110016057a000c0350002033c008400181a2000401d801300da00f460785cd1969004e009801101a20d1401c87510e4e18742fe8e5d16e22c2420996170f4a4b445a787f503f22e6a009c039000217640688359082e20141f180fd0dce0c74036842b0c3a611c13e89db0b9a43840388297076e134cb7d862d02fe02d2000c0270bb2034400884dd002600e40008345008e151402a8b0b16e61f7c814841313a6272c47d9019010a) (ReplayFast.packedGroup 6 0x1400a801103be1fac0ea84e72066056405b800b0ace0cc4962821704521d5487b806d292a19043e383090151001601982b706d600140088027006900de30080e6806b039c30081d480670004118800f000204541b58015002201b41f38617029208041a68439043e0a8c482402f831e4222016c001035a09f2015c001062500a600080fd063d009e000837e80431fe41124009801207b200dc0091c1d006600481c8802f002422c4015801207f2009c0091831004600880091876005c0368013086e10f40b78bce8027000400980210029004e0048c3b002600043fc87f51742097c61a4015801200545bb8bcf069a09bc0ca87df268230ea00bc0130002059416d80e72142065200acc0f002a0594000801305b60ae200ad033181e004c4248195000204a400a8807153215d413482cb006500560048c0f183a159c61d87f700da090c0ca87dd00265c1c5e784370fd6212441e800117421164083834f253230d4401803f1152256c68989b88027002400a8b7716aa30ec0ca80110002006c5d083d10026005c5e7401580122d5461d801500da006460e817b13b640ac21f8195002200049668bcf00430dfc09c401b96aa000400d8009002a0e3c22e8b55187601b400c8c1d02f6277448c843f002244dc942834b179e5d145bb401b848e092c1078c34803340cc008401580225d9c00480191742065400d8b770fbe005461a8b551876004460e81770059006600c86ab0021006e00c83d100210066004819518762d545e78017002200040074015800200440078009002a2f3c5aa8c3b032a005ea0e8b0e802b000400883e7161e00546198687001206543998b55053a00440b28c3b0eb220f400b89d31396267c80c84d302f243543fb8c1c802f0654008902907a22dda00ac803041e005417a95bd2791003e0b28641001d00563f4836080271f2c0494011981e28740ca400980020a643228008801b00040d68139000700041898001035a00541038307062e4c6482a812709ba0aa47898009104e205c00684c90bae04fc0088013009e000c1829512802b000418b93190012182c3268015002d004e006800100120c5c26e81ad2632415409382a9002203c4088881f102e33843e193b30f2209ac06380170c990046000811100422d2422d87cf1331002e008977b00160954000801b00021374078801312760dba009c00109ba0c5c07880091eae05a404b904102150046005905526320004004800d00da053c00880e7062e005400b864d060e51ec009401789ba00040788111024e21241a08a590626623cb3b401589ba0c5c07881112632049c006824d05ea3a6424183370bae205c09f80130c9a3e0c19f926b06820914037821900f9004e078820704d604ec0144011801613bc09c400b80020d740058154801b20ac000882d002201441498335001a209440e836f01ce393406b862302710046000814b099a040c2eb4009801208f2006c81d0002052c26485d706ba0064b8940078002193c006826d0c9e001c00084e103320042003c001000e08f2006c0fb0019004698c85d7063e13241b7400da632044407e904105ba175c18f967b1e4a141c19a82df2f8a07bc38d8817002d00260e78009000e004400984548013004400080dd036243b4179814501ce07740a18c0d0c0e000406e8180800f00040d88011039e001c87683650009001e00880010362073c5db80dd08aa0034004800708ee5a440a3847d031605f40c484070f120cf2009c7eb000206c45db80dd08920034004800706b2105cb48817d11fa0d9c203401180022edc06e884708a2113c0d8815104a90026003800100122edc03a40098022000413680090256039a008c26d181e0004326830b028a0ae2004c1111096081c1358895297a0cba003c007002a207c40b80092dfe212c52f40098002003400382890022004c0738009003741041264013800205a418b4009801a0004003828902c60044009882700360024095401b8002488c20b816901120caa004c4ef000e0004221811b0011004e00384430002046c144800d0026015c04d802701ce0026004800d0bee2cb40c0400981ce038400d802f0fc61cbc0048001051200ac66280e8805f08dc2ff8c288037077c2ff8b74801317dc61840079096000400381ad036219340f38254800f000400380a701e20952003c0070002049c006884b066e002414c82d9057e039c3408adb00362fa4093932d2d1e0b9200dc12706ea0ba402440098002040c03180010c9a0514073927b21da001c004801b02ce598200dc06d20825984502801b01f1004600081ad0021009e00081d905ea043401a4013801a00440098001004e07640174035824e0da406f8336805f000409582e301cd009e00880010512015c015812b004e0be407340279876065460e8b77174230d461387db0c3215ac0fd401580020a240068011002a026c073401589de0952009c0010512110ca0a835f02d2415408982ed05e10046104800105c100360008103001a00040908160801b0004051800d00020bdc00092252e02034c03b400d800203041a2810304a9000600880d1001a009c0098015006a0004270837127d20abc0058e5d0816182c21584471b4e09fa000c00d0026005401a8163004e000406880110e4e30c45868751005e2e7c3fc8b2d16ea1f7c814918313a6))) (q (ReplayFast.packedGroup 4 0x1b400d80170c2e06147e24007800200840078021002600a4002801d001a15d401980390022079401b800109c20c84a0c80070312043a010c001002600a4002801d001a15d401980390aee1f1c3df884900da006c00b90af009e179401883130156039c05786a9004100a6002801d001a15d401980390faa004c0b78549244a10ac01e80e72ef600a4036403d800205bc42484e106420dbc12e8068806700343e387bf0026001400e884914be0022017c03301cd0036a4a802f09ce03240008005001a004400b801b0c0216fc07880e680775254018c00d000900a605780218022002c30b8021005100be0089269006d00a643189df13ba45e44ae8029044e4ad2014cba306fa075a009c011005200dc0008005003a212408884e107a2317401d8807153215d4018807d007200bc1948012807700041e88005002200ec85c903d0036005c00680f105ae05fc2df403b8002001400e8575062600e69249677276900a6000824d03b20bd406682390066039c241820b0aee00a4062403580020764126857528464ed2019c60100210056000926b02620192009c31b0bc5002e00a80130c060042002c011000a002c00081270c0a039c08882cb03b60c4c16b82e706020aacc47836d0171002e00280ed002100160ea8005030217d400840058002) (q (ReplayFast.packedGroup 3 0x342f882db0f8e0024043400d830e05fc565400b802218140ea80078026002c003802f000a005401381e4800f0044003802b006d001e000800b000a001c4038013003a0034007903d05b600543df87d50aea00e41b082f5001228048f98030801f001400e800f006a3152007c005003a001c403800b001e005c01d8008802f5c4c9ec96d8801f0004ab182e9000a00740068849026645f402c805d00be131cb3c848d003e008c012800f23e6099c22682c7280e02640e68190801f000409181270a6203941df400d90920f743429419091a00d48be400b82ca00c400c40078026002c008800d0052052400381650bce) (ReplayFast.packedGroup 1 0x2040c0028003206600b2001c27d0002002c073837f0002001400580e709c2001c00e88490022057400180f105160b5c16a809502e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39813 : (runProg 6 (evenMask 217) (s39813,get4 s39813 0) p39813).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h74 h78 h96 h103 h106 h110 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s39813 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 (R u121 Z3026 121) 124),Z7821,(R u1 Z4 1)⟩,⟨(R Z783 u32 32),Z4173,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1495,(R (R Z5592 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u46 Z2359 46),Z6654,(R u46 Z2359 46),(R u46 Z2359 46)⟩⟩,⟨⟨(R Z249 u14 14),Z3292,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u4 Z989 4),Z4713,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1739,(R Z5770 u106 106),Z1739,Z1739⟩,⟨(R Z2504 u110 110),Z6937,(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨Z493,Z3540,Z493,Z493⟩,⟨Z1158,(R (R Z5089 u32 32) u96 96),Z1158,Z1158⟩,⟨Z1962,(R Z6098 u64 64),Z1962,Z1962⟩,⟨(R u53 Z2735 53),Z7280,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z681 78),Z3762,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1325,(R Z5353 u106 106),Z1325,Z1325⟩,⟨Z2189,Z6410,Z2189,Z2189⟩,⟨Z2893,Z7572,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 Z3091 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z859,(R (R Z4369 u32 32) u96 96),Z859,Z859⟩,⟨(R u78 Z1543 78),(R (R Z5621 u32 32) u96 96),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R Z2423 u39 39),(R Z6710 u64 64),(R Z2423 u39 39),(R Z2423 u39 39)⟩⟩,⟨⟨(R Z304 u39 39),Z3351,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u53 Z1038 53),Z4965,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z1803 103),Z5816,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2599,Z7003,Z2599,Z2599⟩⟩,⟨⟨Z540,Z3585,Z540,Z540⟩,⟨Z1182,(R Z5149 u106 106),Z1182,Z1182⟩,⟨(R u103 Z2014 103),Z6224,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2752 117),(R Z7361 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z712,Z3800,Z712,Z712⟩,⟨Z1368,(R (R Z5436 u32 32) u96 96),Z1368,Z1368⟩,⟨Z2224,Z6466,Z2224,Z2224⟩,⟨Z2909,(R Z7672 u64 64),Z2909,Z2909⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R u57 (R u53 Z3122 53) 57),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z914 u66 66),(R (R Z4449 u32 32) u96 96),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1590,(R (R Z5641 u32 32) u96 96),Z1590,Z1590⟩,⟨(R u103 Z2442 103),(R Z6828 u64 64),(R u103 Z2442 103),(R u103 Z2442 103)⟩⟩,⟨⟨(R u4 Z345 4),Z3390,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1098,Z4993,Z1098,Z1098⟩,⟨(R u68 Z1851 68),Z5962,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2661,Z7185,Z2661,Z2661⟩⟩,⟨⟨(R u74 (R u68 Z583 68) 74),Z3644,(R u74 (R u68 Z583 68) 74),(R u74 (R u68 Z583 68) 74)⟩,⟨(R Z1230 u96 96),Z5214,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2056,Z6294,Z2056,Z2056⟩,⟨(R u117 Z2785 117),Z7434,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z732,Z3841,Z732,Z732⟩,⟨Z1391,Z5493,Z1391,Z1391⟩,⟨Z2249,Z6534,Z2249,Z2249⟩,⟨(R u121 Z2934 121),Z7735,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),(R Z3233 u64 64),(R u68 (R Z174 u66 66) 68),(R u68 (R Z174 u66 66) 68)⟩,⟨Z958,(R Z4560 u106 106),Z958,Z958⟩,⟨(R u1 Z1663 1),Z5681,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u46 Z2469 46),Z6909,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨Z384,Z3472,Z384,Z384⟩,⟨Z1120,Z5034,Z1120,Z1120⟩,⟨(R u117 Z1905 117),(R Z6028 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u124 Z2701 124),Z7235,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u78 Z627 78),Z3725,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u121 Z1276 121),(R Z5271 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2076,Z6350,Z2076,Z2076⟩,⟨(R u117 Z2836 117),(R Z7478 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z748,Z3885,Z748,Z748⟩,⟨(R u124 Z1436 124),Z5551,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2310,(R Z6597 u64 64),Z2310,Z2310⟩,⟨(R u57 Z2954 57),Z7773,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u121 Z3036 121),(R Z7847 u64 64),(R u1 Z11 1)⟩,⟨(R u78 Z788 78),(R (R Z4204 u32 32) u96 96),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1499,(R (R Z5597 u32 32) u96 96),Z1499,Z1499⟩,⟨(R u46 (R Z2370 u14 14) 46),Z6666,(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩⟩,⟨⟨(R Z254 u14 14),(R u124 Z3301 124),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u68 Z1004 68),Z4913,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1761 u66 66),Z5792,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6944,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z514,Z3548,Z514,Z514⟩,⟨Z1163,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1163,Z1163⟩,⟨(R Z1972 u110 110),Z6178,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2739 117),(R Z7291 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 (R u74 Z689 74) 78),Z3778,(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨(R u74 Z1330 74),Z5403,(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2200,Z6418,Z2200,Z2200⟩,⟨Z2897,(R Z7587 u64 64),Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u124 Z3096 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z885,(R (R (R Z4429 u32 32) u96 96) u106 106),Z885,Z885⟩,⟨(R Z1548 u96 96),(R (R Z5626 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2430,Z6725,Z2430,Z2430⟩⟩,⟨⟨(R u103 Z316 103),Z3357,(R u103 Z316 103),(R u103 Z316 103)⟩,⟨(R u117 Z1059 117),Z4978,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1818,Z5821,Z1818,Z1818⟩,⟨Z2609,(R Z7015 u64 64),Z2609,Z2609⟩⟩,⟨⟨Z545,Z3593,Z545,Z545⟩,⟨(R Z1203 u32 32),Z5164,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u103 Z2022 103),Z6234,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u53 Z2756 53),Z7395,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z716,Z3809,Z716,Z716⟩,⟨Z1373,(R (R Z5441 u32 32) u96 96),Z1373,Z1373⟩,⟨Z2233,Z6484,Z2233,Z2233⟩,⟨(R u57 Z2917 57),Z7679,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R u121 (R u117 Z3148 117) 121),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z928,(R (R Z4461 u32 32) u96 96),Z928,Z928⟩,⟨Z1594,(R (R Z5646 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2446,Z6851,Z2446,Z2446⟩⟩,⟨⟨(R u4 Z352 4),Z3427,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1103,Z5001,Z1103,Z1103⟩,⟨(R u68 Z1859 68),Z5978,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2666,Z7192,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z590 68),Z3651,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1235,Z5227,Z1235,Z1235⟩,⟨(R u103 Z2060 103),Z6310,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 Z2789 117),Z7448,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z736,Z3868,Z736,Z736⟩,⟨Z1396,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1396,Z1396⟩,⟨(R Z2268 u60 60),Z6550,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u121 Z2938 121),(R Z7747 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3243,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z967,Z4624,Z967,Z967⟩,⟨(R u65 Z1692 65),Z5687,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2486,Z6915,Z2486,Z2486⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z3489,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1124,Z5040,Z1124,Z1124⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6046,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u124 Z2706 124),Z7246,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u78 Z632 78),Z3732,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1282,Z5290,Z1282,Z1282⟩,⟨(R u57 Z2089 57),Z6366,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7487 u64 64),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z752,(R (R Z4069 u32 32) u96 96),Z752,Z752⟩,⟨Z1469,Z5558,Z1469,Z1469⟩,⟨Z2336,Z6608,Z2336,Z2336⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7788,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z3040 121),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z811,Z4252,Z811,Z811⟩,⟨Z1509,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1509,Z1509⟩,⟨Z2405,Z6678,Z2405,Z2405⟩⟩,⟨⟨(R u78 Z263 78),Z3317,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u68 Z1012 68),(R (R Z4924 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1765,Z5798,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6973,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z523,Z3566,Z523,Z523⟩,⟨Z1172,(R (R Z5121 u32 32) u96 96),Z1172,Z1172⟩,⟨(R Z1976 u110 110),Z6194,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2743 117),Z7299,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z3784,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1346,Z5423,Z1346,Z1346⟩,⟨Z2215,Z6430,Z2215,Z2215⟩,⟨Z2901,(R Z7642 u64 64),Z2901,Z2901⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u124 Z3100 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z894,(R (R Z4437 u32 32) u96 96),Z894,Z894⟩,⟨Z1566,(R (R Z5631 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2434,Z6785,Z2434,Z2434⟩⟩,⟨⟨(R u103 Z323 103),Z3375,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u117 Z1067 117),(R (R Z4983 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1828 4),Z5838,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2623,(R Z7035 u64 64),Z2623,Z2623⟩⟩,⟨⟨(R u4 Z555 4),Z3613,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1209,Z5176,Z1209,Z1209⟩,⟨(R u103 Z2026 103),Z6258,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2760 53),Z7413,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z720,Z3828,Z720,Z720⟩,⟨Z1379,Z5449,Z1379,Z1379⟩,⟨Z2237,Z6494,Z2237,Z2237⟩,⟨(R u57 Z2922 57),Z7688,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3199,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z941,(R (R Z4467 u32 32) u96 96),Z941,Z941⟩,⟨Z1598,(R Z5663 u106 106),Z1598,Z1598⟩,⟨(R u46 Z2455 46),(R Z6873 u64 64),(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨(R u68 Z366 68),Z3443,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1108,Z5021,Z1108,Z1108⟩,⟨(R u68 Z1864 68),Z5994,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2673,Z7199,Z2673,Z2673⟩⟩,⟨⟨Z615,Z3691,Z615,Z615⟩,⟨(R u57 Z1250 57),(R (R Z5238 u32 32) u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u103 Z2065 103),Z6326,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u53 Z2808 53),Z7456,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z740,Z3876,Z740,Z740⟩,⟨(R Z1418 u60 60),(R (R Z5515 u32 32) u96 96),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u124 Z2278 124),(R Z6566 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u121 Z2942 121),Z7754,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3247,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u4 Z973 4),Z4656,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1706,Z5696,Z1706,Z1706⟩,⟨Z2490,Z6923,Z2490,Z2490⟩⟩,⟨⟨(R u65 Z427 65),Z3501,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1128,Z5050,Z1128,Z1128⟩,⟨(R u46 Z1929 46),Z6062,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2715,Z7254,Z2715,Z2715⟩⟩,⟨⟨Z637,Z3741,Z637,Z637⟩,⟨(R Z1311 u10 10),(R (R (R Z5342 u32 32) u96 96) u106 106),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R u121 Z2123 121),Z6380,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2866,Z7510,Z2866,Z2866⟩⟩,⟨⟨Z756,Z4104,Z756,Z756⟩,⟨Z1473,Z5571,Z1473,Z1473⟩,⟨(R Z2346 u110 110),(R Z6626 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u121 Z2981 121),Z7797,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u124 Z3085 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z843 65),Z4309,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1533,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1533,Z1533⟩,⟨Z2413,(R Z6688 u64 64),Z2413,Z2413⟩⟩,⟨⟨(R Z277 u66 66),Z3325,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1018,Z4952,Z1018,Z1018⟩,⟨(R Z1790 u39 39),Z5805,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2576,(R Z6991 u64 64),Z2576,Z2576⟩⟩,⟨⟨Z531,Z3575,Z531,Z531⟩,⟨Z1178,(R (R Z5126 u32 32) u96 96),Z1178,Z1178⟩,⟨(R u103 Z2010 103),Z6210,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2748 117),Z7333,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z708,Z3793,Z708,Z708⟩,⟨Z1358,(R (R Z5431 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2220,(R Z6448 u64 64),Z2220,Z2220⟩,⟨Z2905,Z7657,Z2905,Z2905⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u124 Z3104 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z905,(R (R Z4443 u32 32) u96 96),Z905,Z905⟩,⟨Z1570,(R (R Z5636 u32 32) u96 96),Z1570,Z1570⟩,⟨(R u103 Z2438 103),(R Z6805 u64 64),(R u103 Z2438 103),(R u103 Z2438 103)⟩⟩,⟨⟨(R u4 Z335 4),Z3382,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1087,(R (R Z4987 u32 32) u96 96),Z1087,Z1087⟩,⟨(R u4 Z1836 4),Z5852,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2646,Z7179,Z2646,Z2646⟩⟩,⟨⟨(R u74 (R u68 Z574 68) 74),Z3635,(R u74 (R u68 Z574 68) 74),(R u74 (R u68 Z574 68) 74)⟩,⟨Z1218,(R (R Z5195 u32 32) u96 96),Z1218,Z1218⟩,⟨Z2030,Z6272,Z2030,Z2030⟩,⟨(R u117 Z2781 117),Z7428,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z724,Z3835,Z724,Z724⟩,⟨Z1387,Z5479,Z1387,Z1387⟩,⟨Z2241,Z6512,Z2241,Z2241⟩,⟨(R u121 Z2930 121),Z7702,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z3208 u110 110),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z950,Z4484,Z950,Z950⟩,⟨(R Z1602 u96 96),(R Z5668 u106 106),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2461,Z6902,Z2461,Z2461⟩⟩,⟨⟨(R u68 Z373 68),Z3467,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1115,Z5028,Z1115,Z1115⟩,⟨(R u53 Z1891 53),Z6010,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2693,(R Z7226 u64 64),Z2693,Z2693⟩⟩,⟨⟨(R Z621 u14 14),Z3713,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u121 Z1268 121),(R (R Z5242 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2070,Z6340,Z2070,Z2070⟩,⟨(R u53 Z2821 53),Z7463,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z744,Z3881,Z744,Z744⟩,⟨(R u124 Z1424 124),(R (R Z5520 u32 32) u96 96),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2295,Z6580,Z2295,Z2295⟩,⟨Z2946,(R Z7767 u64 64),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3259,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u4 Z982 4),Z4672,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1729,(R Z5763 u106 106),Z1729,Z1729⟩,⟨Z2500,Z6929,Z2500,Z2500⟩⟩,⟨⟨(R u78 (R u74 Z467 74) 78),Z3530,(R u78 (R u74 Z467 74) 78),(R u78 (R u74 Z467 74) 78)⟩,⟨Z1146,(R Z5063 u106 106),Z1146,Z1146⟩,⟨(R u46 Z1939 46),Z6078,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2728 53),Z7262,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z641,Z3754,Z641,Z641⟩,⟨Z1316,(R (R Z5346 u32 32) u96 96),Z1316,Z1316⟩,⟨(R Z2131 u106 106),(R Z6398 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2883 u64 64),(R Z7530 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),Z4141,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1478,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1478,Z1478⟩,⟨(R u46 Z2351 46),Z6642,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u57 Z3012 57),Z7805,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 (R u121 Z3027 121) 124),Z7834,(R u1 Z5 1)⟩,⟨(R (R Z784 u14 14) u32 32),Z4185,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1496,(R (R Z5593 u32 32) u96 96),Z1496,Z1496⟩,⟨(R u46 Z2360 46),Z6656,(R u46 Z2360 46),(R u46 Z2360 46)⟩⟩,⟨⟨(R Z250 u14 14),Z3293,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u4 Z990 4),Z4716,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1744,(R Z5772 u106 106),Z1744,Z1744⟩,⟨(R Z2506 u110 110),Z6938,(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨Z500,Z3545,Z500,Z500⟩,⟨Z1160,(R (R Z5102 u32 32) u96 96),Z1160,Z1160⟩,⟨Z1963,(R Z6100 u64 64),Z1963,Z1963⟩,⟨(R u53 Z2736 53),(R Z7282 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 (R u74 Z683 74) 78),Z3763,(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨(R u74 Z1326 74),Z5355,(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2194,Z6412,Z2194,Z2194⟩,⟨Z2894,Z7576,Z2894,Z2894⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 Z3092 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,(R (R Z4372 u32 32) u96 96),Z864,Z864⟩,⟨Z1544,(R (R Z5623 u32 32) u96 96),Z1544,Z1544⟩,⟨(R Z2425 u39 39),(R Z6712 u64 64),(R Z2425 u39 39),(R Z2425 u39 39)⟩⟩,⟨⟨(R Z306 u39 39),Z3352,(R Z306 u39 39),(R Z306 u39 39)⟩,⟨(R u117 Z1053 117),(R (R Z4966 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1805,Z5817,Z1805,Z1805⟩,⟨Z2602,Z7004,Z2602,Z2602⟩⟩,⟨⟨Z541,Z3586,Z541,Z541⟩,⟨Z1186,(R Z5150 u106 106),Z1186,Z1186⟩,⟨(R u103 Z2016 103),Z6226,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2753,Z7367,Z2753,Z2753⟩⟩,⟨⟨Z713,Z3801,Z713,Z713⟩,⟨Z1369,(R (R Z5437 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2225,Z6470,Z2225,Z2225⟩,⟨Z2910,Z7673,Z2910,Z2910⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R u57 (R u53 Z3123 53) 57),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z915 u66 66),(R (R Z4452 u32 32) u96 96),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1591,(R (R Z5642 u32 32) u96 96),Z1591,Z1591⟩,⟨Z2443,Z6839,Z2443,Z2443⟩⟩,⟨⟨(R u4 Z346 4),Z3422,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1099,Z4994,Z1099,Z1099⟩,⟨(R u68 Z1853 68),Z5966,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2662,Z7186,Z2662,Z2662⟩⟩,⟨⟨(R u74 (R u68 Z586 68) 74),Z3645,(R u74 (R u68 Z586 68) 74),(R u74 (R u68 Z586 68) 74)⟩,⟨(R Z1232 u96 96),Z5220,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u103 Z2057 103),Z6298,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u117 Z2786 117),(R Z7443 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z733,Z3854,Z733,Z733⟩,⟨Z1392,Z5501,Z1392,Z1392⟩,⟨Z2253,Z6538,Z2253,Z2253⟩,⟨(R u121 Z2935 121),Z7736,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨Z175,(R Z3234 u64 64),Z175,Z175⟩,⟨Z961,(R Z4564 u106 106),Z961,Z961⟩,⟨(R u1 Z1672 1),Z5683,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2472,Z6910,Z2472,Z2472⟩⟩,⟨⟨Z387,Z3475,Z387,Z387⟩,⟨Z1121,Z5035,Z1121,Z1121⟩,⟨(R u117 Z1907 117),Z6034,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u124 Z2703 124),(R Z7237 u64 64),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u78 Z628 78),Z3726,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u121 Z1277 121),(R Z5275 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2082,Z6354,Z2082,Z2082⟩,⟨(R u117 Z2843 117),Z7480,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z749,Z3886,Z749,Z749⟩,⟨(R Z1441 u96 96),Z5552,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2321,(R Z6600 u64 64),Z2321,Z2321⟩,⟨(R u57 Z2955 57),Z7782,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u121 Z3037 121),(R Z7852 u64 64),(R u1 Z12 1)⟩,⟨(R u78 Z797 78),Z4220,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1500,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1500,Z1500⟩,⟨Z2401,Z6668,Z2401,Z2401⟩⟩,⟨⟨(R u78 Z256 78),(R u124 Z3302 124),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u68 Z1006 68),Z4914,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z1762 u66 66) u106 106),Z5794,(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6945 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z515,Z3550,Z515,Z515⟩,⟨Z1164,(R (R Z5118 u32 32) u96 96),Z1164,Z1164⟩,⟨Z1973,Z6182,Z1973,Z1973⟩,⟨(R u117 Z2740 117),(R Z7292 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 (R u74 Z690 74) 78),Z3780,(R u78 (R u74 Z690 74) 78),(R u78 (R u74 Z690 74) 78)⟩,⟨(R u74 Z1331 74),Z5407,(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨Z2207,Z6422,Z2207,Z2207⟩,⟨Z2898,(R Z7596 u64 64),Z2898,Z2898⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u124 Z3097 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z887,(R (R (R Z4431 u32 32) u96 96) u106 106),Z887,Z887⟩,⟨Z1553,(R (R Z5627 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2431,(R Z6730 u64 64),Z2431,Z2431⟩⟩,⟨⟨(R u103 Z317 103),Z3359,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u117 Z1062 117),(R (R Z4979 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1822 4),Z5822,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2610,(R Z7021 u64 64),Z2610,Z2610⟩⟩,⟨⟨Z546,Z3594,Z546,Z546⟩,⟨(R Z1204 u32 32),Z5165,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u103 Z2023 103),Z6238,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2757 53),(R Z7396 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z717,Z3823,Z717,Z717⟩,⟨Z1374,(R (R Z5442 u32 32) u96 96),Z1374,Z1374⟩,⟨Z2234,Z6486,Z2234,Z2234⟩,⟨(R u57 Z2918 57),(R Z7681 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R u121 (R u117 Z3149 117) 121),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z935,(R (R Z4463 u32 32) u96 96),Z935,Z935⟩,⟨Z1595,(R (R Z5648 u32 32) u96 96),Z1595,Z1595⟩,⟨(R u103 Z2447 103),Z6860,(R u103 Z2447 103),(R u103 Z2447 103)⟩⟩,⟨⟨(R u4 Z353 4),Z3428,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1104,(R Z5013 u106 106),Z1104,Z1104⟩,⟨(R u68 Z1860 68),Z5982,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2667,Z7193,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z592 68),Z3665,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u57 Z1239 57),Z5234,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u103 Z2061 103),Z6314,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2805,Z7450,Z2805,Z2805⟩⟩,⟨⟨Z737,Z3873,Z737,Z737⟩,⟨Z1397,(R (R Z5512 u32 32) u96 96),Z1397,Z1397⟩,⟨Z2273,Z6558,Z2273,Z2273⟩,⟨(R u121 Z2939 121),Z7749,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3244,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z968,Z4628,Z968,Z968⟩,⟨(R u65 Z1694 65),Z5689,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2487,(R Z6916 u64 64),Z2487,Z2487⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z3491,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1125,Z5041,Z1125,Z1125⟩,⟨(R u117 Z1914 117),Z6050,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u124 Z2707 124),(R Z7247 u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u78 Z633 78),Z3735,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1288,Z5296,Z1288,Z1288⟩,⟨(R u57 Z2095 57),Z6370,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2847 117),(R Z7488 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z753,Z4088,Z753,Z753⟩,⟨Z1470,Z5559,Z1470,Z1470⟩,⟨(R Z2342 u110 110),Z6610,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7790 u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u121 Z3041 121),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R (R Z4261 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1518,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1518,Z1518⟩,⟨Z2407,Z6680,Z2407,Z2407⟩⟩,⟨⟨(R u78 Z268 78),Z3319,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u68 Z1013 68),Z4936,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1787 u39 39),Z5800,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6976,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z525,Z3568,Z525,Z525⟩,⟨Z1173,(R (R Z5122 u32 32) u96 96),Z1173,Z1173⟩,⟨(R u103 Z2005 103),Z6197,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2744 117),Z7301,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z705,Z3786,Z705,Z705⟩,⟨Z1347,Z5424,Z1347,Z1347⟩,⟨Z2216,Z6438,Z2216,Z2216⟩,⟨Z2902,Z7643,Z2902,Z2902⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u124 Z3101 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z895,(R (R Z4439 u32 32) u96 96),Z895,Z895⟩,⟨Z1567,(R (R Z5632 u32 32) u96 96),Z1567,Z1567⟩,⟨(R u103 Z2435 103),Z6787,(R u103 Z2435 103),(R u103 Z2435 103)⟩⟩,⟨⟨(R u103 Z327 103),Z3376,(R u103 Z327 103),(R u103 Z327 103)⟩,⟨(R u117 Z1069 117),(R (R Z4984 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1831 4),Z5839,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2634,(R Z7036 u64 64),Z2634,Z2634⟩⟩,⟨⟨(R u4 Z563 4),Z3620,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1211,Z5179,Z1211,Z1211⟩,⟨(R u103 Z2027 103),Z6262,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2762 53),(R Z7422 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z721,Z3829,Z721,Z721⟩,⟨Z1381,(R Z5468 u106 106),Z1381,Z1381⟩,⟨Z2238,Z6502,Z2238,Z2238⟩,⟨(R u57 Z2927 57),Z7694,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3205 u110 110),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z942,(R (R Z4468 u32 32) u96 96),Z942,Z942⟩,⟨Z1599,(R Z5664 u106 106),Z1599,Z1599⟩,⟨(R u46 Z2456 46),Z6875,(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨(R u68 Z367 68),Z3445,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1110,Z5022,Z1110,Z1110⟩,⟨Z1871,Z5998,Z1871,Z1871⟩,⟨Z2679,Z7200,Z2679,Z2679⟩⟩,⟨⟨Z618,Z3692,Z618,Z618⟩,⟨(R u57 Z1253 57),(R (R Z5239 u32 32) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u103 Z2066 103),Z6328,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u53 Z2810 53),Z7458,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z741,Z3877,Z741,Z741⟩,⟨(R (R Z1419 u32 32) u60 60),(R (R Z5516 u32 32) u96 96),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u124 Z2285 124),(R Z6568 u64 64),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u121 Z2943 121),(R Z7758 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3256,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u4 Z976 4),Z4660,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1712,Z5703,Z1712,Z1712⟩,⟨Z2497,Z6924,Z2497,Z2497⟩⟩,⟨⟨(R u65 Z428 65),Z3505,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1129,Z5053,Z1129,Z1129⟩,⟨Z1931,Z6066,Z1931,Z1931⟩,⟨(R u53 Z2721 53),(R Z7256 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z638,Z3743,Z638,Z638⟩,⟨(R Z1313 u10 10),(R (R Z5343 u32 32) u96 96),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R u121 Z2125 121),Z6382,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2878,(R Z7511 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z757,Z4116,Z757,Z757⟩,⟨Z1474,Z5572,Z1474,Z1474⟩,⟨Z2347,(R Z6628 u64 64),Z2347,Z2347⟩,⟨Z2999,Z7801,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u124 Z3086 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z845 65),(R (R Z4317 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u78 Z1534 78),(R (R Z5617 u32 32) u96 96),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2414,Z6702,Z2414,Z2414⟩⟩,⟨⟨Z281,Z3331,Z281,Z281⟩,⟨Z1023,(R (R Z4953 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u103 Z1796 103),Z5806,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2581,Z6992,Z2581,Z2581⟩⟩,⟨⟨Z532,Z3579,Z532,Z532⟩,⟨Z1179,Z5131,Z1179,Z1179⟩,⟨(R u103 Z2011 103),Z6212,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2749 117),Z7334,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z709,Z3794,Z709,Z709⟩,⟨Z1364,(R (R (R Z5433 u32 32) u96 96) u106 106),Z1364,Z1364⟩,⟨Z2221,Z6450,Z2221,Z2221⟩,⟨Z2906,(R Z7659 u64 64),Z2906,Z2906⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3105,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z908,(R (R Z4444 u32 32) u96 96),Z908,Z908⟩,⟨Z1571,(R (R Z5637 u32 32) u96 96),Z1571,Z1571⟩,⟨Z2439,Z6820,Z2439,Z2439⟩⟩,⟨⟨(R u4 Z339 4),Z3384,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1088,(R (R Z4989 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u4 Z1837 4),Z5855,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2649,Z7180,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z577 68),Z3637,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1221,Z5202,Z1221,Z1221⟩,⟨Z2044,Z6274,Z2044,Z2044⟩,⟨(R u117 Z2782 117),Z7429,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z725,Z3837,Z725,Z725⟩,⟨Z1388,Z5481,Z1388,Z1388⟩,⟨Z2242,Z6522,Z2242,Z2242⟩,⟨(R u121 Z2931 121),Z7718,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z3209 u110 110),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z952,Z4488,Z952,Z952⟩,⟨(R Z1603 u96 96),(R Z5670 u106 106),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2463,Z6905,Z2463,Z2463⟩⟩,⟨⟨(R u68 Z377 68),Z3469,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1116,Z5029,Z1116,Z1116⟩,⟨(R Z1893 u39 39),Z6018,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u124 Z2694 124),Z7227,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R Z622 u14 14),Z3718,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨(R u121 Z1270 121),(R (R Z5243 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2071,Z6342,Z2071,Z2071⟩,⟨(R u117 Z2833 117),(R Z7467 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z745,Z3882,Z745,Z745⟩,⟨(R u124 Z1429 124),Z5530,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u46 Z2299 46),Z6590,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u57 Z2951 57),(R Z7768 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3260,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u4 Z984 4),Z4676,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1734,(R Z5766 u106 106),Z1734,Z1734⟩,⟨(R Z2501 u110 110),(R Z6931 u64 64),(R Z2501 u110 110),(R Z2501 u110 110)⟩⟩,⟨⟨(R u78 (R u74 Z472 74) 78),Z3531,(R u78 (R u74 Z472 74) 78),(R u78 (R u74 Z472 74) 78)⟩,⟨Z1151,Z5068,Z1151,Z1151⟩,⟨(R u46 Z1942 46),Z6082,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2729 53),Z7263,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z651,Z3756,Z651,Z651⟩,⟨(R u74 Z1317 74),(R (R Z5348 u32 32) u96 96),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R u46 Z2137 46),(R Z6400 u64 64),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨Z2890,Z7533,Z2890,Z2890⟩⟩,⟨⟨(R Z780 u14 14),Z4153,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1479,(R (R Z5589 u32 32) u96 96),Z1479,Z1479⟩,⟨(R u46 Z2353 46),Z6646,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u57 Z3013 57),Z7806,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u124 (R u121 Z3028 121) 124),(R Z7836 u64 64),(R u1 Z7 1)⟩,⟨(R u78 Z785 78),Z4196,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1497,(R (R Z5594 u32 32) u96 96),Z1497,Z1497⟩,⟨(R u46 Z2362 46),Z6662,(R u46 Z2362 46),(R u46 Z2362 46)⟩⟩,⟨⟨Z251,(R u124 Z3295 124),Z251,Z251⟩,⟨(R u68 Z999 68),(R (R Z4908 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1750,(R Z5773 u106 106),Z1750,Z1750⟩,⟨Z2507,Z6940,Z2507,Z2507⟩⟩,⟨⟨Z506,Z3546,Z506,Z506⟩,⟨Z1161,(R Z5105 u106 106),Z1161,Z1161⟩,⟨Z1966,Z6170,Z1966,Z1966⟩,⟨(R u117 Z2737 117),Z7284,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 (R u74 Z684 74) 78),Z3775,(R u78 (R u74 Z684 74) 78),(R u78 (R u74 Z684 74) 78)⟩,⟨(R u74 Z1328 74),Z5390,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2196,Z6414,Z2196,Z2196⟩,⟨Z2895,(R Z7577 u64 64),Z2895,Z2895⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u124 Z3094 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z879,(R (R Z4421 u32 32) u96 96),Z879,Z879⟩,⟨(R u78 Z1545 78),(R (R Z5624 u32 32) u96 96),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2428,Z6716,Z2428,Z2428⟩⟩,⟨⟨(R Z307 u39 39),Z3353,(R Z307 u39 39),(R Z307 u39 39)⟩,⟨(R u117 Z1056 117),Z4972,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u103 Z1808 103),Z5818,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2607,Z7006,Z2607,Z2607⟩⟩,⟨⟨Z543,Z3589,Z543,Z543⟩,⟨Z1195,(R Z5155 u106 106),Z1195,Z1195⟩,⟨(R u103 Z2018 103),(R Z6230 u64 64),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2754 53),Z7385,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z714,Z3803,Z714,Z714⟩,⟨Z1370,(R (R Z5438 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2228,Z6474,Z2228,Z2228⟩,⟨Z2911,Z7675,Z2911,Z2911⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R u121 (R u117 Z3136 117) 121),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z916 u66 66),(R (R Z4453 u32 32) u96 96),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1592,(R (R Z5643 u32 32) u96 96),Z1592,Z1592⟩,⟨(R u103 Z2444 103),(R Z6847 u64 64),(R u103 Z2444 103),(R u103 Z2444 103)⟩⟩,⟨⟨(R u4 Z347 4),Z3424,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1100,Z4995,Z1100,Z1100⟩,⟨(R u68 Z1854 68),Z5970,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2663,(R Z7187 u64 64),Z2663,Z2663⟩⟩,⟨⟨(R u74 (R u68 Z587 68) 74),Z3647,(R u74 (R u68 Z587 68) 74),(R u74 (R u68 Z587 68) 74)⟩,⟨(R Z1233 u96 96),Z5221,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u103 Z2058 103),Z6302,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2787 117),Z7444,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z734,Z3861,Z734,Z734⟩,⟨Z1393,Z5508,Z1393,Z1393⟩,⟨Z2264,Z6544,Z2264,Z2264⟩,⟨(R u121 Z2936 121),Z7738,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z3235 u64 64),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z964,(R Z4584 u106 106),Z964,Z964⟩,⟨(R u1 Z1677 1),Z5685,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2479 u64 64),Z6911,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z3486,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1122,Z5036,Z1122,Z1122⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6038,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2704,Z7238,Z2704,Z2704⟩⟩,⟨⟨(R u78 Z629 78),Z3727,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u121 Z1279 121),Z5277,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,Z6358,Z2083,Z2083⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7482 u64 64),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z750,(R (R Z3922 u32 32) u96 96),Z750,Z750⟩,⟨Z1447,Z5555,Z1447,Z1447⟩,⟨Z2332,Z6602,Z2332,Z2332⟩,⟨(R u57 Z2956 57),Z7784,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u121 Z3038 121),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u78 Z799 78),Z4228,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1505,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1505,Z1505⟩,⟨Z2402,(R Z6670 u64 64),Z2402,Z2402⟩⟩,⟨⟨Z257,(R u124 Z3307 124),Z257,Z257⟩,⟨(R u68 Z1008 68),Z4920,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z1763 u66 66) u106 106),Z5795,(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6970 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z517,Z3551,Z517,Z517⟩,⟨Z1165,(R (R Z5119 u32 32) u96 96),Z1165,Z1165⟩,⟨(R Z1974 u110 110),Z6186,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2741 117),Z7295,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z692 78),Z3782,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1336,Z5411,Z1336,Z1336⟩,⟨Z2210,Z6426,Z2210,Z2210⟩,⟨Z2899,Z7602,Z2899,Z2899⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u124 Z3098 124),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z888,(R (R (R Z4432 u32 32) u96 96) u106 106),Z888,Z888⟩,⟨Z1564,(R (R Z5628 u32 32) u96 96),Z1564,Z1564⟩,⟨(R u103 Z2432 103),(R Z6778 u64 64),(R u103 Z2432 103),(R u103 Z2432 103)⟩⟩,⟨⟨Z321,Z3372,Z321,Z321⟩,⟨(R u117 Z1064 117),(R (R (R Z4981 u32 32) u96 96) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1825 4),Z5823,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2611,(R Z7030 u64 64),Z2611,Z2611⟩⟩,⟨⟨(R u4 Z551 4),Z3595,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1207 u32 32),Z5170,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u103 Z2024 103),Z6242,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2758 53),(R Z7397 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z718,Z3826,Z718,Z718⟩,⟨Z1375,Z5447,Z1375,Z1375⟩,⟨Z2235,(R Z6490 u64 64),Z2235,Z2235⟩,⟨(R u57 Z2920 57),(R Z7686 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z3180 u64 64),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z938,(R (R Z4464 u32 32) u96 96),Z938,Z938⟩,⟨Z1596,(R (R Z5649 u32 32) u96 96),Z1596,Z1596⟩,⟨Z2450,(R Z6862 u64 64),Z2450,Z2450⟩⟩,⟨⟨(R u68 Z361 68),Z3430,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1105,(R Z5014 u106 106),Z1105,Z1105⟩,⟨(R u68 Z1862 68),Z5986,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2669,Z7194,Z2669,Z2669⟩⟩,⟨⟨Z599,Z3689,Z599,Z599⟩,⟨(R u57 Z1242 57),(R (R Z5235 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u103 Z2062 103),Z6318,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2806,(R Z7452 u64 64),Z2806,Z2806⟩⟩,⟨⟨Z738,Z3874,Z738,Z738⟩,⟨(R Z1415 u32 32),(R (R Z5513 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u124 Z2274 124),Z6562,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u121 Z2940 121),Z7751,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3245,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z969,Z4644,Z969,Z969⟩,⟨(R u65 Z1700 65),Z5691,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2488,Z6917,Z2488,Z2488⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z3495,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1126,Z5042,Z1126,Z1126⟩,⟨(R u117 Z1917 117),Z6054,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u124 Z2709 124),Z7250,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u78 Z634 78),Z3737,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1299,(R (R Z5327 u32 32) u96 96),Z1299,Z1299⟩,⟨(R u57 Z2102 57),Z6374,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7501,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z754,Z4089,Z754,Z754⟩,⟨Z1471,Z5565,Z1471,Z1471⟩,⟨(R Z2344 u110 110),Z6618,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u121 Z2977 121),Z7794,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3083 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z833,(R (R Z4263 u32 32) u96 96),Z833,Z833⟩,⟨Z1531,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1531,Z1531⟩,⟨Z2408,Z6682,Z2408,Z2408⟩⟩,⟨⟨(R u78 Z269 78),Z3321,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u68 Z1015 68),(R (R Z4939 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1788 u39 39),Z5801,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6979,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z526,Z3570,Z526,Z526⟩,⟨Z1176,(R (R Z5123 u32 32) u96 96),Z1176,Z1176⟩,⟨(R u103 Z2007 103),Z6202,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2745 117),Z7304,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z706,Z3787,Z706,Z706⟩,⟨Z1349,Z5429,Z1349,Z1349⟩,⟨Z2217,Z6442,Z2217,Z2217⟩,⟨Z2903,Z7649,Z2903,Z2903⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u124 Z3102 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z899,(R (R Z4440 u32 32) u96 96),Z899,Z899⟩,⟨Z1568,(R (R Z5633 u32 32) u96 96),Z1568,Z1568⟩,⟨(R u103 Z2436 103),(R Z6792 u64 64),(R u103 Z2436 103),(R u103 Z2436 103)⟩⟩,⟨⟨Z328,Z3378,Z328,Z328⟩,⟨Z1070,(R (R Z4985 u32 32) u96 96),Z1070,Z1070⟩,⟨(R u4 Z1833 4),Z5841,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2635,Z7173,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z564 4),Z3632,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1212,Z5183,Z1212,Z1212⟩,⟨(R u103 Z2028 103),Z6266,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2763 53),Z7424,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z722,Z3830,Z722,Z722⟩,⟨Z1384,Z5474,Z1384,Z1384⟩,⟨Z2239,Z6506,Z2239,Z2239⟩,⟨(R u57 Z2928 57),Z7695,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3206,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z944,(R Z4476 u106 106),Z944,Z944⟩,⟨(R Z1600 u96 96),(R Z5665 u106 106),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u46 Z2458 46),(R Z6882 u64 64),(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨(R u68 Z371 68),Z3446,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1113,Z5023,Z1113,Z1113⟩,⟨(R u53 Z1879 53),Z6002,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2691 u60 60),(R Z7201 u64 64),(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z619,Z3696,Z619,Z619⟩,⟨(R u57 Z1254 57),(R (R Z5240 u32 32) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2067,Z6330,Z2067,Z2067⟩,⟨(R u53 Z2817 53),(R Z7460 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z742,Z3879,Z742,Z742⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R Z5517 u32 32) u96 96),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u124 Z2287 124),Z6570,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u121 Z2944 121),Z7760,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3257,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u4 Z978 4),Z4668,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1724,(R Z5761 u106 106),Z1724,Z1724⟩,⟨Z2498,Z6925,Z2498,Z2498⟩⟩,⟨⟨(R u65 Z430 65),Z3527,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1135,Z5056,Z1135,Z1135⟩,⟨(R u46 Z1935 46),Z6070,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2725 53),Z7259,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z639,Z3750,Z639,Z639⟩,⟨(R Z1314 u10 10),(R (R Z5344 u32 32) u96 96),(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨(R u121 Z2126 121),Z6390,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2880 u64 64),Z7520,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z758,(R (R Z4137 u32 32) u96 96),Z758,Z758⟩,⟨Z1475,Z5575,Z1475,Z1475⟩,⟨(R u46 Z2349 46),Z6630,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u57 Z3010 57),(R Z7802 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u124 Z3088 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),(R (R Z4320 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1535,(R (R Z5618 u32 32) u96 96),Z1535,Z1535⟩,⟨Z2417,(R Z6706 u64 64),Z2417,Z2417⟩⟩,⟨⟨Z302,Z3337,Z302,Z302⟩,⟨(R u53 Z1027 53),Z4959,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z1797 103),Z5809,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2582,Z6998,Z2582,Z2582⟩⟩,⟨⟨Z535,Z3582,Z535,Z535⟩,⟨Z1180,Z5136,Z1180,Z1180⟩,⟨(R u103 Z2012 103),Z6214,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2750 117),Z7340,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z710,Z3795,Z710,Z710⟩,⟨Z1366,(R (R Z5434 u32 32) u96 96),Z1366,Z1366⟩,⟨Z2222,Z6454,Z2222,Z2222⟩,⟨Z2907,Z7661,Z2907,Z2907⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u57 (R u53 Z3110 53) 57),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z911 u66 66),(R (R Z4445 u32 32) u96 96),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1572,(R (R Z5638 u32 32) u96 96),Z1572,Z1572⟩,⟨Z2440,Z6821,Z2440,Z2440⟩⟩,⟨⟨(R u4 Z340 4),Z3385,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1090,(R (R Z4990 u32 32) u96 96),Z1090,Z1090⟩,⟨(R u4 Z1838 4),Z5903,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2659,Z7181,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z580 68),Z3641,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1224,Z5208,Z1224,Z1224⟩,⟨(R Z2052 u39 39),Z6282,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2783 117),Z7431,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z728,Z3839,Z728,Z728⟩,⟨Z1389,Z5483,Z1389,Z1389⟩,⟨Z2243,Z6526,Z2243,Z2243⟩,⟨(R u121 Z2932 121),Z7730,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3211,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z954,Z4508,Z954,Z954⟩,⟨(R Z1604 u96 96),Z5675,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u46 Z2465 46),Z6907,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R u68 Z378 68),Z3470,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1117,Z5030,Z1117,Z1117⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6022,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u124 Z2697 124),Z7228,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R Z623 u14 14),Z3719,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u121 Z1271 121),(R (R Z5245 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2072,(R Z6346 u64 64),Z2072,Z2072⟩,⟨(R u117 Z2834 117),Z7474,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z746,Z3883,Z746,Z746⟩,⟨(R u124 Z1430 124),(R Z5544 u106 106),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u46 Z2304 46),Z6592,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u57 Z2952 57),Z7770,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨Z225,Z3263,Z225,Z225⟩,⟨(R u4 Z986 4),Z4704,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1735,(R Z5768 u106 106),Z1735,Z1735⟩,⟨(R Z2502 u110 110),Z6934,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u78 (R u74 Z478 74) 78),Z3534,(R u78 (R u74 Z478 74) 78),(R u78 (R u74 Z478 74) 78)⟩,⟨Z1156,(R (R Z5075 u32 32) u96 96),Z1156,Z1156⟩,⟨Z1951,Z6090,Z1951,Z1951⟩,⟨(R u53 Z2731 53),(R Z7264 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 (R u74 Z679 74) 78),Z3757,(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨(R u74 Z1320 74),(R (R Z5350 u32 32) u96 96),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R u46 Z2147 46),Z6402,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z2891,Z7552,Z2891,Z2891⟩⟩,⟨⟨(R (R Z781 u14 14) u32 32),Z4157,(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨Z1485,(R (R Z5590 u32 32) u96 96),Z1485,Z1485⟩,⟨(R u46 Z2354 46),(R Z6650 u64 64),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u57 Z3014 57),(R Z7807 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 (R u121 Z3029 121) 124),(R Z7841 u64 64),(R u1 Z8 1)⟩,⟨(R u78 Z786 78),(R (R Z4201 u32 32) u96 96),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1498,(R (R Z5596 u32 32) u96 96),Z1498,Z1498⟩,⟨(R u46 Z2365 46),Z6664,(R u46 Z2365 46),(R u46 Z2365 46)⟩⟩,⟨⟨(R Z253 u14 14),(R u124 Z3296 124),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u68 Z1002 68),Z4912,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z1760 u66 66) u106 106),Z5789,(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6943,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z512,Z3547,Z512,Z512⟩,⟨Z1162,(R (R Z5115 u32 32) u96 96),Z1162,Z1162⟩,⟨(R Z1971 u110 110),Z6174,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2738 117),Z7290,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z686 78),Z3776,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1329,Z5397,Z1329,Z1329⟩,⟨Z2198,Z6416,Z2198,Z2198⟩,⟨Z2896,Z7586,Z2896,Z2896⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u124 Z3095 124),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z882,(R (R Z4424 u32 32) u96 96),Z882,Z882⟩,⟨(R u78 Z1546 78),(R (R Z5625 u32 32) u96 96),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u103 Z2429 103),Z6719,(R u103 Z2429 103),(R u103 Z2429 103)⟩⟩,⟨⟨Z310,Z3355,Z310,Z310⟩,⟨(R u117 Z1058 117),Z4975,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1815,Z5819,Z1815,Z1815⟩,⟨Z2608,(R Z7008 u64 64),Z2608,Z2608⟩⟩,⟨⟨Z544,Z3591,Z544,Z544⟩,⟨Z1198,Z5157,Z1198,Z1198⟩,⟨(R u103 Z2021 103),(R Z6232 u64 64),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2755 53),(R Z7387 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z715,Z3806,Z715,Z715⟩,⟨Z1372,(R (R Z5439 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2230,Z6482,Z2230,Z2230⟩,⟨(R u57 Z2914 57),(R Z7677 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R u121 (R u117 Z3142 117) 121),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z917,(R (R Z4456 u32 32) u96 96),Z917,Z917⟩,⟨Z1593,(R (R Z5645 u32 32) u96 96),Z1593,Z1593⟩,⟨(R u103 Z2445 103),Z6850,(R u103 Z2445 103),(R u103 Z2445 103)⟩⟩,⟨⟨(R u4 Z351 4),Z3425,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1101,Z5000,Z1101,Z1101⟩,⟨(R u68 Z1857 68),Z5974,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2665,Z7190,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z589 68),Z3649,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1234 u96 96),(R (R Z5222 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u103 Z2059 103),Z6306,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2788 117),Z7447,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z735,Z3866,Z735,Z735⟩,⟨Z1394,(R (R Z5509 u32 32) u96 96),Z1394,Z1394⟩,⟨(R Z2267 u60 60),Z6546,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u121 Z2937 121),(R Z7740 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3237,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z966,Z4600,Z966,Z966⟩,⟨(R u65 Z1689 65),Z5686,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2485,Z6914,Z2485,Z2485⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z3488,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1123,Z5038,Z1123,Z1123⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6042,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2705,Z7242,Z2705,Z2705⟩⟩,⟨⟨(R u78 Z631 78),Z3729,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u121 Z1280 121),Z5285,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2086 57),Z6362,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2845 117),Z7486,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z751,Z3954,Z751,Z751⟩,⟨Z1450,Z5557,Z1450,Z1450⟩,⟨Z2334,Z6606,Z2334,Z2334⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7785,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z3039 121),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z809 u96 96),Z4236,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1507,(R (R (R Z5610 u32 32) u96 96) u106 106),Z1507,Z1507⟩,⟨Z2404,(R Z6672 u64 64),Z2404,Z2404⟩⟩,⟨⟨(R u78 Z262 78),(R Z3314 u96 96),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u68 Z1010 68),Z4923,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R Z1764 u66 66) u106 106),Z5796,(R (R Z1764 u66 66) u106 106),(R (R Z1764 u66 66) u106 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6972,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z518,Z3563,Z518,Z518⟩,⟨Z1169,(R (R Z5120 u32 32) u96 96),Z1169,Z1169⟩,⟨(R Z1975 u110 110),Z6190,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2742 117),Z7298,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 (R u74 Z695 74) 78),Z3783,(R u78 (R u74 Z695 74) 78),(R u78 (R u74 Z695 74) 78)⟩,⟨Z1341,(R (R Z5418 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2212,Z6428,Z2212,Z2212⟩,⟨Z2900,Z7641,Z2900,Z2900⟩⟩⟩,⟨⟨⟨Z88,(R u124 Z3099 124),Z88,Z88⟩,⟨Z892,(R (R Z4433 u32 32) u96 96),Z892,Z892⟩,⟨Z1565,(R (R Z5630 u32 32) u96 96),Z1565,Z1565⟩,⟨Z2433,Z6781,Z2433,Z2433⟩⟩,⟨⟨(R u103 Z322 103),Z3373,(R u103 Z322 103),(R u103 Z322 103)⟩,⟨(R u117 Z1065 117),(R (R Z4982 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1827 4),Z5834,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2613,Z7034,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z554 4),Z3596,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1208 u32 32),Z5171,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u103 Z2025 103),Z6254,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2759 53),(R Z7410 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z719,Z3827,Z719,Z719⟩,⟨Z1377,Z5448,Z1377,Z1377⟩,⟨Z2236,(R Z6492 u64 64),Z2236,Z2236⟩,⟨(R u57 Z2921 57),(R Z7687 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3197,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z940,(R (R Z4465 u32 32) u96 96),Z940,Z940⟩,⟨Z1597,(R (R Z5652 u32 32) u96 96),Z1597,Z1597⟩,⟨Z2454,Z6871,Z2454,Z2454⟩⟩,⟨⟨(R u68 Z365 68),Z3441,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1107,(R Z5019 u106 106),Z1107,Z1107⟩,⟨(R u68 Z1863 68),Z5990,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2670,Z7196,Z2670,Z2670⟩⟩,⟨⟨Z613,Z3690,Z613,Z613⟩,⟨(R u57 Z1248 57),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u103 Z2064 103),Z6322,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u53 Z2807 53),Z7455,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z739,Z3875,Z739,Z739⟩,⟨(R (R Z1416 u32 32) u60 60),(R (R Z5514 u32 32) u96 96),(R (R Z1416 u32 32) u60 60),(R (R Z1416 u32 32) u60 60)⟩,⟨(R u124 Z2276 124),Z6564,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u121 Z2941 121),(R Z7753 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3246,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z970,Z4652,Z970,Z970⟩,⟨(R u65 Z1703 65),Z5692,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2489,Z6920,Z2489,Z2489⟩⟩,⟨⟨(R u65 Z424 65),Z3498,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1127,Z5045,Z1127,Z1127⟩,⟨Z1924,Z6058,Z1924,Z1924⟩,⟨(R u124 Z2710 124),Z7252,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u78 Z635 78),Z3739,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1310,(R (R Z5340 u32 32) u96 96),Z1310,Z1310⟩,⟨(R u121 Z2121 121),Z6378,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2859,Z7503,Z2859,Z2859⟩⟩,⟨⟨Z755,Z4091,Z755,Z755⟩,⟨Z1472,Z5568,Z1472,Z1472⟩,⟨(R Z2345 u110 110),Z6622,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u121 Z2979 121),(R Z7795 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3084 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),(R (R Z4264 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u78 Z1532 78),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2411,(R Z6686 u64 64),Z2411,Z2411⟩⟩,⟨⟨(R u78 Z274 78),Z3323,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u68 Z1016 68),Z4945,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1789,Z5802,Z1789,Z1789⟩,⟨Z2560,(R Z6981 u64 64),Z2560,Z2560⟩⟩,⟨⟨Z529,Z3574,Z529,Z529⟩,⟨Z1177,(R (R Z5125 u32 32) u96 96),Z1177,Z1177⟩,⟨(R u103 Z2008 103),Z6206,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2747 117),(R Z7306 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z707,Z3789,Z707,Z707⟩,⟨Z1355,Z5430,Z1355,Z1355⟩,⟨Z2219,(R Z6446 u64 64),Z2219,Z2219⟩,⟨Z2904,(R Z7651 u64 64),Z2904,Z2904⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u124 Z3103 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z901,(R (R Z4441 u32 32) u96 96),Z901,Z901⟩,⟨Z1569,(R (R Z5634 u32 32) u96 96),Z1569,Z1569⟩,⟨Z2437,Z6797,Z2437,Z2437⟩⟩,⟨⟨Z334,Z3380,Z334,Z334⟩,⟨Z1076,(R (R Z4986 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u4 Z1834 4),Z5848,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2639,Z7176,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z566 4),Z3633,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1215,Z5188,Z1215,Z1215⟩,⟨(R u103 Z2029 103),Z6270,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2780 117),Z7425,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z723,Z3833,Z723,Z723⟩,⟨Z1386,Z5476,Z1386,Z1386⟩,⟨Z2240,Z6510,Z2240,Z2240⟩,⟨(R u57 Z2929 57),(R Z7696 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z3207 u110 110),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z948,Z4480,Z948,Z948⟩,⟨(R Z1601 u96 96),(R Z5666 u106 106),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2459,Z6901,Z2459,Z2459⟩⟩,⟨⟨(R u68 Z372 68),Z3465,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1114,Z5025,Z1114,Z1114⟩,⟨(R u53 Z1888 53),Z6006,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2692 u60 60),Z7218,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R Z620 u14 14),Z3710,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u121 Z1265 121),(R (R Z5241 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2068,Z6338,Z2068,Z2068⟩,⟨(R u53 Z2819 53),Z7462,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z743,Z3880,Z743,Z743⟩,⟨Z1422,(R (R Z5519 u32 32) u96 96),Z1422,Z1422⟩,⟨(R Z2290 u106 106),Z6578,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2945 121),(R Z7762 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3258,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u4 Z980 4),Z4669,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1726,(R Z5762 u106 106),Z1726,Z1726⟩,⟨Z2499,Z6926,Z2499,Z2499⟩⟩,⟨⟨(R u65 Z431 65),Z3528,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1137,(R (R Z5060 u32 32) u96 96),Z1137,Z1137⟩,⟨Z1937,Z6074,Z1937,Z1937⟩,⟨(R u53 Z2726 53),Z7260,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z640,Z3753,Z640,Z640⟩,⟨Z1315,(R (R Z5345 u32 32) u96 96),Z1315,Z1315⟩,⟨(R u121 Z2128 121),Z6394,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2881 u64 64),Z7522,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z767,(R (R Z4140 u32 32) u96 96),Z767,Z767⟩,⟨Z1476,Z5583,Z1476,Z1476⟩,⟨(R u46 Z2350 46),Z6634,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u57 Z3011 57),Z7803,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u124 Z3090 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z851 65),Z4368,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u78 Z1536 78),(R (R Z5620 u32 32) u96 96),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2420,(R Z6708 u64 64),Z2420,Z2420⟩⟩,⟨⟨(R Z303 u39 39),Z3341,(R Z303 u39 39),(R Z303 u39 39)⟩,⟨(R u53 Z1032 53),Z4960,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z1802 103),Z5813,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2585,(R Z7000 u64 64),Z2585,Z2585⟩⟩,⟨⟨Z538,Z3583,Z538,Z538⟩,⟨Z1181,Z5137,Z1181,Z1181⟩,⟨(R u103 Z2013 103),Z6222,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2751 117),(R Z7342 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z711,Z3799,Z711,Z711⟩,⟨Z1367,(R (R Z5435 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2223,Z6462,Z2223,Z2223⟩,⟨Z2908,(R Z7666 u64 64),Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u57 (R u53 Z3116 53) 57),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z913 u66 66),(R (R Z4448 u32 32) u96 96),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1573,(R (R Z5639 u32 32) u96 96),Z1573,Z1573⟩,⟨(R u103 Z2441 103),Z6823,(R u103 Z2441 103),(R u103 Z2441 103)⟩⟩,⟨⟨(R u4 Z341 4),Z3386,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1093,(R Z4992 u106 106),Z1093,Z1093⟩,⟨(R u68 Z1848 68),Z5954,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2660,Z7182,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z581 68),Z3642,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1229 u96 96),(R (R Z5209 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2055 u39 39),Z6286,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2784 117),(R Z7433 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z731,Z3840,Z731,Z731⟩,⟨Z1390,Z5487,Z1390,Z1390⟩,⟨Z2247,(R Z6532 u64 64),Z2247,Z2247⟩,⟨(R u121 Z2933 121),(R Z7731 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z3232 u64 64),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z956,(R Z4556 u106 106),Z956,Z956⟩,⟨Z1659,Z5680,Z1659,Z1659⟩,⟨(R u46 Z2467 46),Z6908,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R u68 Z379 68),Z3471,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1118,Z5032,Z1118,Z1118⟩,⟨(R u117 Z1903 117),(R Z6026 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u124 Z2700 124),Z7229,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u78 Z626 78),Z3722,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u121 Z1274 121),(R (R Z5246 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2073,(R Z6348 u64 64),Z2073,Z2073⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7476,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨Z747,Z3884,Z747,Z747⟩,⟨(R u124 Z1435 124),(R Z5549 u106 106),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2306,Z6594,Z2306,Z2306⟩,⟨(R u57 Z2953 57),Z7771,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨Z228,(R u124 Z3291 124),Z228,Z228⟩,⟨(R u4 Z987 4),Z4708,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1736,(R Z5769 u106 106),Z1736,Z1736⟩,⟨(R Z2503 u110 110),Z6936,(R Z2503 u110 110),(R Z2503 u110 110)⟩⟩,⟨⟨(R (R u74 (R Z490 u66 66) 74) u106 106),Z3536,(R (R u74 (R Z490 u66 66) 74) u106 106),(R (R u74 (R Z490 u66 66) 74) u106 106)⟩,⟨Z1157,(R Z5078 u106 106),Z1157,Z1157⟩,⟨Z1954,Z6094,Z1954,Z1954⟩,⟨(R u53 Z2732 53),(R Z7277 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z680 78),Z3758,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u74 Z1322 74),(R (R Z5351 u32 32) u96 96),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R Z2160 u10 10),Z6406,(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨Z2892,Z7567,Z2892,Z2892⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),Z4165,(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨Z1487,(R (R Z5591 u32 32) u96 96),Z1487,Z1487⟩,⟨(R u46 Z2356 46),(R Z6652 u64 64),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u57 Z3015 57),Z7809,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39813 ok39813)
