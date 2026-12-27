import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s36897 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178785) (lf 8191201127926667378710) (lf 90117)) (node (lf 34636696870927) (lf 8926396516) (lf 8191327247407931654200) (lf 34636696870927)) (node (lf 34638576148511) (lf 113258019799094) (lf 34638576148511) (lf 34638576148511)) (node (lf 122610379350219) (lf 8560280119092047478796) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 1384593) (lf 3293509) (lf 8191345245313766752282) (lf 1384593)) (node (lf 94569275629700) (lf 864777998195752990) (lf 94569275629700) (lf 94569275629700)) (node (lf 97926681079912863791333380) (lf 1035933474928508992) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6241853521) (lf 8191102044336818536462) (lf 6241853521) (lf 6241853521))) (node (node (lf 14026940559) (lf 3457387) (lf 7969930276531855818784) (lf 14026940559)) (node (lf 103915728511141) (lf 864785694777147436) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679437) (lf 119855089844314) (lf 1679437) (lf 1679437)) (node (lf 1958059) (lf 6493947549655459119124) (lf 1958059) (lf 1958059))) (node (node (lf 12416458905) (lf 9060712494) (lf 8560145025396877279270) (lf 12416458905)) (node (lf 65425170178103) (lf 126451354222638) (lf 65425170178103) (lf 65425170178103)) (node (lf 7583965201) (lf 6936642381429482881036) (lf 7583965201) (lf 7583965201)) (node (lf 8523604031) (lf 8191327227616722354196) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 1204359) (lf 3309863) (lf 8191327228716233981974) (lf 1204359)) (node (lf 122606352326807) (lf 139646433460229) (lf 8560280145480326545468) (lf 122606352326807)) (node (lf 139650796044446) (lf 7600923351756606799930) (lf 139650796044446) (lf 139650796044446)) (node (lf 8389369941) (lf 6493929531958414721038) (lf 8389369941) (lf 8389369941))) (node (node (lf 11476787339) (lf 3490127) (lf 7010510433512864399392) (lf 11476787339)) (node (lf 1384489) (lf 1144001175227105310) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768226848774) (lf 9371909871923351961676) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731139018789) (lf 8560117990604973473806) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10403111059) (lf 3187075) (lf 6789194542823244169252) (lf 10403111059)) (node (lf 26941189316623) (lf 1035922479812231212) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323589) (lf 846758100450377748) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 8560009907512451268628) (lf 1957999) (lf 1957999))) (node (node (lf 12550660251) (lf 9060712502) (lf 8560118009296671146032) (lf 12550660251)) (node (lf 11511056563710483300376) (lf 102262098051124) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 51133264076869) (lf 6125039685380314759180) (lf 51133264076869) (lf 51133264076869)) (node (lf 3162371) (lf 8191048005539336503318) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1220741) (lf 3375413) (lf 8117306067439661121562) (lf 1220741)) (node (lf 8191210140627843104918) (lf 927828389891784734) (lf 7674737355146901635140) (lf 8191210140627843104918)) (node (lf 4362477601) (lf 981886980059775034) (lf 4362477601) (lf 4362477601)) (node (lf 52232909938767) (lf 7010456380421731205134) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1171471) (lf 3359067) (lf 6936804522011184791584) (lf 1171471)) (node (lf 12416524453) (lf 86869741010974) (lf 12416524453) (lf 12416524453)) (node (lf 5436416069) (lf 9371927887421373104206) (lf 5436416069) (lf 5436416069)) (node (lf 130857454854310) (lf 8191237152325639897102) (lf 130857454854310) (lf 130857454854310))) (node (node (lf 47832447049751) (lf 8926494727) (lf 8117423166527531106340) (lf 47832447049751)) (node (lf 62125695688749) (lf 139646432886830) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232238784527) (lf 936845486160740400) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584194609) (lf 7305703368091958116372) (lf 7584194609) (lf 7584194609))) (node (node (lf 14832328845) (lf 105562176880704) (lf 8117450194722365145136) (lf 14832328845)) (node (lf 104466222637210) (lf 1144026463994478644) (lf 104466222637210) (lf 104466222637210)) (node (lf 65427317907527) (lf 8560027917512914272268) (lf 65427317907527) (lf 65427317907527)) (node (lf 3178765) (lf 7674584207470803320854) (lf 3178765) (lf 3178765)))) (node (node (node (lf 204817) (lf 3506491) (lf 7674692296060883664922) (lf 204817)) (node (lf 87650737709102135901454371) (lf 1035914782559338526) (lf 8560262136579375169606) (lf 87650737709102135901454371)) (node (lf 869298094524989600) (lf 918839884616663104) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 140202699514015) (lf 7674566188674247294990) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 927828394321764486) (lf 3539301) (lf 7305766425083811184672) (lf 927828394321764486)) (node (lf 837764100167843978) (lf 94566321913900) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8560262142083443769540) (lf 8322416724) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1007725) (lf 5903633724897170210836) (lf 1007725) (lf 1007725))) (node (node (lf 2214797335) (lf 94566926483500) (lf 8117360117232259432486) (lf 2214797335)) (node (lf 3691421747) (lf 113257214492718) (lf 3691421747) (lf 3691421747)) (node (lf 122609439662223) (lf 5460875833932270125068) (lf 122609439662223) (lf 122609439662223)) (node (lf 7986798647) (lf 7674692292762348781588) (lf 7986798647) (lf 7986798647))) (node (node (lf 990895282450497676) (lf 126452763508820) (lf 7674692312553558081592) (lf 990895282450497676)) (node (lf 11658900736126696767532) (lf 126451354222644) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 5973401685) (lf 8191183108030599725068) (lf 5973401685) (lf 5973401685)) (node (lf 3293461) (lf 8117360108436166410262) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 155659) (lf 3359011) (lf 7969849206241004863510) (lf 155659)) (node (lf 52228882882575) (lf 126452763590758) (lf 7969849227131725791292) (lf 52228882882575)) (node (lf 69823216705567) (lf 117655261069366) (lf 69823216705567) (lf 69823216705567)) (node (lf 122060556427418) (lf 5903624714399380570126) (lf 122060556427418) (lf 122060556427418))) (node (node (lf 1646761) (lf 3227975) (lf 6493992592248802672672) (lf 1646761)) (node (lf 30239724199971) (lf 918821193724297246) (lf 30239724199971) (lf 30239724199971)) (node (lf 109964384813188) (lf 1144019866925105216) (lf 109964384813188) (lf 109964384813188)) (node (lf 6241787937) (lf 7231916388498450808846) (lf 6241787937) (lf 6241787937))) (node (node (lf 11879587985) (lf 3441009) (lf 8117540257918819696672) (lf 11879587985)) (node (lf 130304812916909) (lf 9371864818334892130348) (lf 130304812916909) (lf 130304812916909)) (node (lf 51132727140365) (lf 126452159529060) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584194661) (lf 8117261028144852451348) (lf 7584194661) (lf 7584194661))) (node (node (lf 1269787) (lf 126452897726516) (lf 7969930279830390702118) (lf 1269787)) (node (lf 65425170161703) (lf 139646433361966) (lf 65425170161703) (lf 65425170161703)) (node (lf 114912791199944) (lf 8559955859918876213260) (lf 114912791199944) (lf 114912791199944)) (node (lf 17114710206) (lf 8560289130689348747284) (lf 17114710206) (lf 17114710206)))) (node (node (node (lf 1335435) (lf 3440941) (lf 6125039693076896153626) (lf 1335435)) (node (lf 87421577519247) (lf 774706000816341022) (lf 8117459209618201296958) (lf 87421577519247)) (node (lf 4362592313) (lf 7600977394952135344186) (lf 4362592313) (lf 4362592313)) (node (lf 14832845004) (lf 7231799294908138962958) (lf 14832845004) (lf 14832845004))) (node (node (lf 7453250302387237781643) (lf 3391829) (lf 8191102054232423186464) (lf 7453250302387237781643)) (node (lf 7046766631) (lf 9371909846634584522782) (lf 7046766631) (lf 7046766631)) (node (lf 127007486173379) (lf 112157703045196) (lf 127007486173379) (lf 127007486173379)) (node (lf 1892455) (lf 7969840194643703595022) (lf 1892455) (lf 1892455))) (node (node (lf 46732801155093) (lf 3416479) (lf 8191147092427720228900) (lf 46732801155093)) (node (lf 25841409253391) (lf 1144008871808827436) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323533) (lf 855766399216762902) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584210991) (lf 6936714443421567451156) (lf 7584210991) (lf 7584210991))) (node (node (lf 14698111115) (lf 1035930177937129530) (lf 7674692308155511570480) (lf 14698111115)) (node (lf 1531963) (lf 927847081589604404) (lf 1531963) (lf 1531963)) (node (lf 12544200349672429731908) (lf 7231844329804901122060) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3293443) (lf 6493974572352735019030) (lf 3293443) (lf 3293443)))) (node (node (node (lf 188423) (lf 3424567) (lf 7010555466210603302938) (lf 188423)) (node (lf 1318945) (lf 1035914782559289374) (lf 8560226106682844512324) (lf 1318945)) (node (lf 106115691421857) (lf 102262098395194) (lf 106115691421857) (lf 106115691421857)) (node (lf 69825364451359) (lf 7969687072256372719630) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 43433863536651) (lf 3490139) (lf 7674674284960909033504) (lf 43433863536651)) (node (lf 15637881001) (lf 94563637510188) (lf 15637881001) (lf 15637881001)) (node (lf 7047094345) (lf 113258020077646) (lf 7047094345) (lf 7047094345)) (node (lf 62129454243941) (lf 8117459183229922230286) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 84023517546408279781031942) (lf 1035914784774340638) (lf 8117504231320823922724) (lf 84023517546408279781031942)) (node (lf 62126769446957) (lf 918839882200645678) (lf 62126769446957) (lf 62126769446957)) (node (lf 100949364644900102929432590) (lf 855787289937690684) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7583965233) (lf 8560081965106489327636) (lf 7583965233) (lf 7583965233))) (node (node (lf 14832378005) (lf 112159112429644) (lf 8117459201921619902512) (lf 14832378005)) (node (lf 1548349) (lf 1144027563506122804) (lf 1548349) (lf 1548349)) (node (lf 103367511432038939215052822) (lf 8191102043237306908684) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3293453) (lf 6936723451720333836310) (lf 3293453) (lf 3293453)))) (node (node (node (lf 598041) (lf 3309885) (lf 7231979445490303877146) (lf 598041)) (node (lf 1351717) (lf 927828389891850270) (lf 8560262142076933308496) (lf 1351717)) (node (lf 97322144410151951708749891) (lf 927847083871420480) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1144036915530023070) (lf 8560009904213916385294) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 2214731791) (lf 3457383) (lf 8191210140623480274976) (lf 2214731791)) (node (lf 33538393350157) (lf 94566321930284) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107553867) (lf 981902374833176662) (lf 6107553867) (lf 6107553867)) (node (lf 1007727) (lf 6789077440436839301140) (lf 1007727) (lf 1007727))) (node (node (lf 3825410069) (lf 9060139054) (lf 7010591501604692099110) (lf 3825410069)) (node (lf 3691405331) (lf 7516880942) (lf 3691405331) (lf 3691405331)) (node (lf 8781587041621250719886) (lf 6124958620587021942796) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1777849) (lf 7674701299961603538964) (lf 1777849) (lf 1777849))) (node (node (lf 18144022454287) (lf 139646433132551) (lf 7305766438277950718008) (lf 18144022454287)) (node (lf 12685107373) (lf 139646433460276) (lf 12685107373) (lf 12685107373)) (node (lf 119311374549144) (lf 8191201122429109239820) (lf 119311374549144) (lf 119311374549144)) (node (lf 3227927) (lf 7010591492808599076886) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548883) (lf 3195173) (lf 8117450180428713984022) (lf 548883)) (node (lf 86441664369572614550765582) (lf 126452897906790) (lf 7969876248729490063420) (lf 86441664369572614550765582)) (node (lf 69823216607263) (lf 7517012022) (lf 69823216607263) (lf 69823216607263)) (node (lf 1810525) (lf 7231790287708884205582) (lf 1810525) (lf 1810525))) (node (node (lf 1812045835) (lf 3375437) (lf 7674584212968361459744) (lf 1812045835)) (node (lf 88859811084653856798556166) (lf 8486430102297896402974) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630687899719) (lf 927853681746493516) (lf 56630687899719) (lf 56630687899719)) (node (lf 729121) (lf 8117360104038119899150) (lf 729121) (lf 729121))) (node (node (lf 1204243) (lf 3359091) (lf 8560280130087163756576) (lf 1204243)) (node (lf 6936768500368374268044) (lf 94565516869676) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114947084) (lf 126452159610982) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389501029) (lf 6789122476433113088020) (lf 8389501029) (lf 8389501029))) (node (node (lf 50029859659787) (lf 102263641554998) (lf 8117540261217354580006) (lf 50029859659787)) (node (lf 1515577) (lf 7516635188) (lf 1515577) (lf 1515577)) (node (lf 114912791167120) (lf 7674521151578461880332) (lf 114912791167120) (lf 114912791167120)) (node (lf 1040509) (lf 6493947550754970746902) (lf 1040509) (lf 1040509)))) (node (node (node (lf 1597603) (lf 3408175) (lf 7010483408616565243930) (lf 1597603)) (node (lf 122606218076303) (lf 7600833264370896437278) (lf 8117504245614475083838) (lf 122606218076303)) (node (lf 35738222010401) (lf 927843785336537146) (lf 35738222010401) (lf 35738222010401)) (node (lf 8523604059) (lf 8117243010447808053262) (lf 8523604059) (lf 8523604059))) (node (node (lf 81000834017446539126980612) (lf 3359063) (lf 7010555469509138186272) (lf 81000834017446539126980612)) (node (lf 3825606697) (lf 981871588507598878) (lf 3825606697) (lf 3825606697)) (node (lf 8486466154191170060422) (lf 1144026463994773580) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 65427989127207) (lf 7305766415188206534670) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 10182981059645284720644) (lf 3539325) (lf 7674674287159932289060) (lf 10182981059645284720644)) (node (lf 91277957943850287122169894) (lf 117653515960366) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8117504253868195217548) (lf 846761398985261082) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735119) (lf 8117306064141126238228) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805797013) (lf 102263641997370) (lf 8560136023695180660784) (lf 10805797013)) (node (lf 94905178124558541550665754) (lf 105559827677236) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1761367) (lf 8117288045344570212364) (lf 1761367) (lf 1761367)) (node (lf 3547567) (lf 7231844335302459260950) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1237127) (lf 3211577) (lf 8560081968405024210970) (lf 1237127)) (node (lf 10625612834976808763408) (lf 837756396002246686) (lf 8560280149878373056580) (lf 10625612834976808763408)) (node (lf 106115557171377) (lf 1035930177198932026) (lf 106115557171377) (lf 106115557171377)) (node (lf 140202699612375) (lf 6051252710184853962766) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 81605370723237347941498886) (lf 3440993) (lf 8560118000500578123808) (lf 81605370723237347941498886)) (node (lf 3959808043) (lf 94561624293420) (lf 3959808043) (lf 3959808043)) (node (lf 14564270279) (lf 117656066375764) (lf 14564270279) (lf 14564270279)) (node (lf 108807456308923179341512744) (lf 8191291195521168441358) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 118208171532435) (lf 86870479208478) (lf 8191345250811324891172) (lf 118208171532435)) (node (lf 106114751766697) (lf 105561438289966) (lf 106114751766697) (lf 106114751766697)) (node (lf 114912858300559) (lf 936852083230507068) (lf 114912858300559) (lf 114912858300559)) (node (lf 974899) (lf 7305739396888977145876) (lf 974899) (lf 974899))) (node (node (lf 12684796045) (lf 1144026463994478599) (lf 8117504237917893689392) (lf 12684796045)) (node (lf 33539064504365) (lf 117654455762996) (lf 33539064504365) (lf 33539064504365)) (node (lf 119311441649815) (lf 7674638245168773726220) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244303) (lf 7969741119849947774998) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1253511) (lf 3522881) (lf 8117423161029972967450) (lf 1253511)) (node (lf 55528894341157) (lf 86869740535838) (lf 8191345279398627213400) (lf 55528894341157)) (node (lf 1613893) (lf 105561438453824) (lf 1613893) (lf 1613893)) (node (lf 778333) (lf 7674584203072756809742) (lf 778333) (lf 778333))) (node (node (lf 3288473613) (lf 3211625) (lf 7969876233336327274528) (lf 3288473613)) (node (lf 90673421238059478307651596) (lf 8043618180232095678508) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980291) (lf 1035945570361720918) (lf 13758980291) (lf 13758980291)) (node (lf 811051) (lf 7305586274501646270484) (lf 811051) (lf 811051))) (node (node (lf 5973155865) (lf 112159112134702) (lf 7010609516003201613862) (lf 5973155865)) (node (lf 33538930286613) (lf 117655261069358) (lf 33538930286613) (lf 33538930286613)) (node (lf 1712209) (lf 7674485122781442850828) (lf 1712209) (lf 1712209)) (node (lf 1040507) (lf 8560145015501272629268) (lf 1040507) (lf 1040507))) (node (node (lf 34636831121431) (lf 117656670666838) (lf 8191210153817619808312) (lf 34636831121431)) (node (lf 35738356244535) (lf 918839882200645686) (lf 35738356244535) (lf 35738356244535)) (node (lf 52233044189211) (lf 8117423153333391573004) (lf 52233044189211) (lf 52233044189211)) (node (lf 3162395) (lf 8191183113528157863958) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 8117504223624242528278) (lf 1204357)) (node (lf 105014166282395) (lf 9060712560) (lf 7969930291925018607676) (lf 105014166282395)) (node (lf 140200686117023) (lf 8322416694) (lf 140200686117023) (lf 140200686117023)) (node (lf 51133398294605) (lf 5682272792713718054926) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 10403029131) (lf 3359055) (lf 8560027928508030550048) (lf 10403029131)) (node (lf 92370185240710) (lf 981871586225848350) (lf 92370185240710) (lf 92370185240710)) (node (lf 56630687948871) (lf 112158508220492) (lf 56630687948871) (lf 56630687948871)) (node (lf 843875) (lf 7010591488410552565774) (lf 843875) (lf 843875))) (node (node (lf 1812127763) (lf 3506547) (lf 7010510435711887654948) (lf 1812127763)) (node (lf 8707709974640019669132) (lf 981879284283686956) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793849541) (lf 846753702403866636) (lf 121509793849541) (lf 121509793849541)) (node (lf 8389500973) (lf 7674566191972782178324) (lf 8389500973) (lf 8389500973))) (node (node (lf 10404224882845061103626) (lf 8926396470) (lf 6936804530807277813808) (lf 10404224882845061103626)) (node (lf 94298575369917379513745432) (lf 918836583665713204) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 6107619411) (lf 7674539165976971395084) (lf 6107619411) (lf 6107619411)) (node (lf 8389533761) (lf 7231817313704694988822) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 172037) (lf 3522863) (lf 8117288053041151606810) (lf 172037)) (node (lf 122608365592727) (lf 8486276979910565527582) (lf 8191327250706466537534) (lf 122608365592727)) (node (lf 4362575905) (lf 102262903570490) (lf 4362575905) (lf 4362575905)) (node (lf 6376054815) (lf 6125012664882062114830) (lf 6376054815) (lf 6376054815))) (node (node (lf 13758472331) (lf 3490135) (lf 7969786161343779700768) (lf 13758472331)) (node (lf 11879653543) (lf 1144001175227236382) (lf 11879653543) (lf 11879653543)) (node (lf 4899528773) (lf 963883577471844430) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563297027211302) (lf 8191210130727875624974) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 30238650343447) (lf 3473791) (lf 7969840206738331500580) (lf 30238650343447)) (node (lf 1450033) (lf 113254932594734) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898083468) (lf 846766896543399972) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911055) (lf 7010510426915794632724) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094669) (lf 105562042564672) (lf 8191210149419573297200) (lf 10403094669)) (node (lf 105016045559979) (lf 927853678659469364) (lf 105016045559979) (lf 105016045559979)) (node (lf 65427317923927) (lf 6936714439023520940044) (lf 65427317923927) (lf 65427317923927)) (node (lf 3227913) (lf 8191075027137100775446) (lf 3227913) (lf 3227913)))) (node (node (node (lf 598023) (lf 3359035) (lf 7969822186842263846938) (lf 598023)) (node (lf 12953329809) (lf 86867056164894) (lf 8191291226307494019142) (lf 12953329809)) (node (lf 869299194305118384) (lf 7600977398250670227520) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 140202699612319) (lf 6936696425724523053070) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 113810124955787) (lf 3391845) (lf 8117414157129253093408) (lf 113810124955787)) (node (lf 11611234467) (lf 963864884029063212) (lf 11611234467) (lf 11611234467)) (node (lf 15638012101) (lf 7517012052) (lf 15638012101) (lf 15638012101)) (node (lf 15638257865) (lf 8191345238716696985614) (lf 15638257865) (lf 15638257865))) (node (node (lf 963857191877664902) (lf 864785695381127212) (lf 6936768496512700645414) (lf 963857191877664902)) (node (lf 97318323159184) (lf 112158508154926) (lf 97318323159184) (lf 97318323159184)) (node (lf 131406606508239) (lf 1044938474623098940) (lf 131406606508239) (lf 131406606508239)) (node (lf 13651140118577370775602) (lf 8191183112428646236180) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 846764701211852940) (lf 113258624155726) (lf 8191345257408394657840) (lf 846764701211852940)) (node (lf 68723839311925) (lf 119855089664052) (lf 68723839311925) (lf 68723839311925)) (node (lf 118761685827734) (lf 8560081960708442816524) (lf 118761685827734) (lf 118761685827734)) (node (lf 3178773) (lf 6936768487716607623190) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1253509) (lf 3178821) (lf 8117504225823265783834) (lf 1253509)) (node (lf 88255274414894044227608580) (lf 837756399626174494) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 55530505183301) (lf 981890279399964736) (lf 55530505183301) (lf 55530505183301)) (node (lf 6376071201) (lf 7305658328797149446158) (lf 6376071201) (lf 6376071201))) (node (node (lf 5436219409) (lf 3342697) (lf 7969885240535582031904) (lf 5436219409)) (node (lf 97318390292621) (lf 7527136367765052981292) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893197963) (lf 119854284439642) (lf 13893197963) (lf 13893197963)) (node (lf 1958125) (lf 8191029990041315360788) (lf 1958125) (lf 1958125))) (node (node (lf 14563877015) (lf 126452897726510) (lf 7674701309857208188966) (lf 14563877015)) (node (lf 11363446580124630417428) (lf 119854284357678) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 7583965263) (lf 5903624713299868942348) (lf 7583965263) (lf 7583965263)) (node (lf 8389500989) (lf 8117504222524730900500) (lf 8389500989) (lf 8389500989))) (node (node (lf 52231030448159) (lf 119855828041818) (lf 8117504242315940200504) (lf 52231030448159)) (node (lf 35738356211759) (lf 112157702848566) (lf 35738356211759) (lf 35738356211759)) (node (lf 104576584825608357357961242) (lf 7969930265536739541004) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3440927) (lf 7305757412386998288406) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 548869) (lf 3211553) (lf 8560136009401529499670) (lf 548869)) (node (lf 52228882915343) (lf 9060614244) (lf 8191345261806441168952) (lf 52228882915343)) (node (lf 69823216705591) (lf 7516880950) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610379350171) (lf 8560289126291302236172) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 1646737) (lf 3342661) (lf 8560280126788628873242) (lf 1646737)) (node (lf 1368103) (lf 7600977379558972555294) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 1035933475733815360) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 761945) (lf 6789194530728616263694) (lf 761945) (lf 761945))) (node (node (lf 10805715085) (lf 3506539) (lf 8117504229121800667168) (lf 10805715085)) (node (lf 97318390243469) (lf 9371810775139363586092) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132458688525) (lf 1144034160576168026) (lf 51132458688525) (lf 51132458688525)) (node (lf 1663147) (lf 6789095454835348815892) (lf 1663147) (lf 1663147))) (node (node (lf 14563942553) (lf 139646432821255) (lf 7305793449980110340134) (lf 14563942553)) (node (lf 31339772698647) (lf 126452159529006) (lf 31339772698647) (lf 31339772698647)) (node (lf 101553901283135817486237712) (lf 7231790286609372577804) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 115457101795695841518534718) (lf 8560262109091584475156) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1335431) (lf 3326247) (lf 8191345243114743496726) (lf 1335431)) (node (lf 105014166282383) (lf 139646903238780) (lf 8560289152679581302844) (lf 105014166282383)) (node (lf 1581121) (lf 7896071256936496496698) (lf 1581121) (lf 1581121)) (node (lf 8389369933) (lf 6789077437138304417806) (lf 8389369933) (lf 8389369933))) (node (node (lf 13624270987) (lf 3539279) (lf 7674593220167616217120) (lf 13624270987)) (node (lf 2751782949) (lf 8043744273325080887326) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821735768159698950) (lf 981896876469731404) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13134568226422340206660) (lf 7010609502809062080526) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 84672462880915) (lf 3219847) (lf 6936768495413189017636) (lf 84672462880915)) (node (lf 34637904994319) (lf 1035922480617537580) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912724033677) (lf 792716004433461270) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584211047) (lf 6125057704176870785044) (lf 7584211047) (lf 7584211047))) (node (node (lf 14698143899) (lf 927843786745823290) (lf 7010609521500759752752) (lf 14698143899)) (node (lf 12953526441) (lf 102262903357492) (lf 12953526441) (lf 12953526441)) (node (lf 51133264076821) (lf 6493974566855176880140) (lf 51133264076821) (lf 51133264076821)) (node (lf 3195139) (lf 8559982887014198624278) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1351813) (lf 3424565) (lf 8560036932408750424090) (lf 1351813)) (node (lf 8191210140627843104910) (lf 963857187447619614) (lf 8191246189211708604484) (lf 8191210140627843104910)) (node (lf 96716463925156082222497824) (lf 981886980865081402) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 52232909938719) (lf 7231817309306648477710) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 25840603766799) (lf 3391835) (lf 7010591498306157215776) (lf 25840603766799)) (node (lf 15637749925) (lf 1144001175227334686) (lf 15637749925) (lf 15637749925)) (node (lf 5973286981) (lf 113258019979342) (lf 5973286981) (lf 5973286981)) (node (lf 127558852591782) (lf 8560172033800502018062) (lf 127558852591782) (lf 127558852591782))) (node (node (lf 84022336846697872777953286) (lf 86870478667806) (lf 8191210142822503530532) (lf 84022336846697872777953286)) (node (lf 62125695688745) (lf 102262098051118) (lf 62125695688745) (lf 62125695688745)) (node (lf 52232104501263) (lf 936845487771353136) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584161873) (lf 7674638249566820237332) (lf 7584161873) (lf 7584161873))) (node (node (lf 14832607387) (lf 105561438289925) (lf 8191237171017337569328) (lf 14832607387)) (node (lf 855787295844155546) (lf 963883575726948404) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 52232641372183) (lf 7010510422517748121612) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195149) (lf 7969732112650693017622) (lf 3195149) (lf 3195149)))) (node (node (node (lf 335889) (lf 3522875) (lf 7969840201240773361690) (lf 335889)) (node (lf 11208532131) (lf 86868935213086) (lf 8560289158177139441734) (lf 11208532131)) (node (lf 1597507) (lf 918839885421969472) (lf 1597507) (lf 1597507)) (node (lf 1144036915530088654) (lf 7969714093854136991758) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 927828394254614662) (lf 3359079) (lf 7674701306558673305632) (lf 927828394254614662)) (node (lf 1417261) (lf 1144008871808237612) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 139646433362004) (lf 1663051) (lf 1663051)) (node (lf 893003) (lf 6051207677487115059220) (lf 893003) (lf 893003))) (node (node (lf 3825410071) (lf 1144008871808172037) (lf 8191147093527231856678) (lf 3825410071)) (node (lf 3959857203) (lf 113258019799086) (lf 3959857203) (lf 3959857203)) (node (lf 131406606491791) (lf 5534662810227242549260) (lf 131406606491791) (lf 131406606491791)) (node (lf 7986667575) (lf 7969840197942238478356) (lf 7986667575) (lf 7986667575))) (node (node (lf 990895282853150860) (lf 9060614228) (lf 7969840217733447778360) (lf 990895282853150860)) (node (lf 11658900736126696718380) (lf 126452159529012) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 12691760790363645214744) (lf 8560117989505461846028) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3326229) (lf 8191147084731138834454) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 286731) (lf 3424547) (lf 8117423158830949711894) (lf 286731)) (node (lf 52231030431767) (lf 126452897808486) (lf 8191210156016643063868) (lf 52231030431767)) (node (lf 34638307647519) (lf 117656066375734) (lf 34638307647519) (lf 34638307647519)) (node (lf 999920078253801626) (lf 6493920524759159963662) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 7379454317793767374980) (lf 3260743) (lf 6789140497428692369440) (lf 7379454317793767374980)) (node (lf 56628003266595) (lf 9371864810638310735902) (lf 56628003266595) (lf 56628003266595)) (node (lf 112163609419908) (lf 927853679062138956) (lf 112163609419908) (lf 112163609419908)) (node (lf 761889) (lf 7305703364793423233038) (lf 761889) (lf 761889))) (node (node (lf 14027071633) (lf 3457393) (lf 8191327234213792120864) (lf 14027071633)) (node (lf 130304007577741) (lf 927836088755142700) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132458639373) (lf 8322416740) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389533805) (lf 6051252713483388846100) (lf 8389533805) (lf 8389533805))) (node (node (lf 32437673615379) (lf 8926396468) (lf 8117504232420335550502) (lf 32437673615379)) (node (lf 93696104730989123407855654) (lf 139646433460270) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 941365585509941392) (lf 5903633720499123699724) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17114579134) (lf 5903651740395191353366) (lf 17114579134) (lf 17114579134)))) (node (node (node (lf 1597579) (lf 3457325) (lf 6493974574551758274586) (lf 1597579)) (node (lf 105014032031895) (lf 774706000950558750) (lf 8191246185913173721150) (lf 105014032031895)) (node (lf 35738356162593) (lf 918836586081779770) (lf 35738356162593) (lf 35738356162593)) (node (lf 1826911) (lf 7305586271203111387150) (lf 1826911) (lf 1826911))) (node (node (lf 1155085) (lf 3424597) (lf 8560036935707285307424) (lf 1155085)) (node (lf 3288670245) (lf 981871586896986142) (lf 3288670245) (lf 3288670245)) (node (lf 127008023109831) (lf 1035940072803582028) (lf 127008023109831) (lf 127008023109831)) (node (lf 65428391796839) (lf 8117414147233648443406) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 10182836929063844724740) (lf 3441021) (lf 8560081973902582349860) (lf 10182836929063844724740)) (node (lf 34637770711055) (lf 3624304686) (lf 34637770711055) (lf 34637770711055)) (node (lf 121509793800333) (lf 936831194120192022) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735143) (lf 7010501419716539875348) (lf 8523735143) (lf 8523735143))) (node (node (lf 14698373275) (lf 102262098051077) (lf 7969840213335401267248) (lf 14698373275)) (node (lf 34638710399003) (lf 105558753935412) (lf 34638710399003) (lf 34638710399003)) (node (lf 12544200349672429731860) (lf 7305631306099873546252) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3326211) (lf 6789122477532624715798) (lf 3326211) (lf 3326211)))) (node (node (node (lf 319495) (lf 3473719) (lf 7674638252865355120666) (lf 319495)) (node (lf 2214846489) (lf 86868935163934) (lf 8117540277710028996676) (lf 2214846489)) (node (lf 106115691389105) (lf 102262903701562) (lf 106115691389105) (lf 106115691389105)) (node (lf 52232641437727) (lf 8117261024846317568014) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 43433863667727) (lf 3539291) (lf 7969822190140798730272) (lf 43433863667727)) (node (lf 1400875) (lf 981879282806931500) (lf 1400875) (lf 1400875)) (node (lf 7047159881) (lf 1144027563506401358) (lf 7047159881) (lf 7047159881)) (node (lf 62129454243913) (lf 8560181040999756775438) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 87421443301523) (lf 86868935032837) (lf 8191291207615796346916) (lf 87421443301523)) (node (lf 91880723694654925561987088) (lf 927847081589604398) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 100949364644899552838074382) (lf 855787291548303420) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 111225344864161882050265136) (lf 6936804515414115024916) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12684894349) (lf 112159112527948) (lf 8191246178216592326704) (lf 12684894349)) (node (lf 35738222026805) (lf 7516880948) (lf 35738222026805) (lf 35738222026805)) (node (lf 103367511432038389123694614) (lf 6936768482219049484300) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3326221) (lf 7010510428015306260502) (lf 3326221) (lf 3326221)))) (node (node (node (lf 598057) (lf 3309887) (lf 7305766421785276301338) (lf 598057)) (node (lf 29140078338083) (lf 86868129923102) (lf 8191345275000580702288) (lf 29140078338083)) (node (lf 13356277955) (lf 927847084676726848) (lf 13356277955) (lf 13356277955)) (node (lf 1144036915261587614) (lf 6493992582353198022670) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 3288473615) (lf 3506535) (lf 8560145022098342395936) (lf 3288473615)) (node (lf 33538124849165) (lf 7084387488397454164012) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107521091) (lf 9371927891819419615318) (lf 6107521091) (lf 6107521091)) (node (lf 909387) (lf 6936651393026784149524) (lf 909387) (lf 909387))) (node (node (lf 5972893717) (lf 102263641554990) (lf 7674674288259443916838) (lf 5972893717)) (node (lf 33538661834773) (lf 8322187310) (lf 33538661834773) (lf 33538661834773)) (node (lf 8781650092566125297806) (lf 6493893502061884063756) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15638143161) (lf 7969849205141493235732) (lf 15638143161) (lf 15638143161))) (node (node (lf 34636831121435) (lf 1035945570965700694) (lf 7674701319752812838968) (lf 34636831121435)) (node (lf 12953559213) (lf 102262098051126) (lf 12953559213) (lf 12953559213)) (node (lf 1794139) (lf 7305766414088694906892) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 7674674279463350894614) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548899) (lf 3227941) (lf 8191237156723686408214) (lf 548899)) (node (lf 86441664369572064459407374) (lf 8322416645) (lf 8117450201319434911804) (lf 86441664369572064459407374)) (node (lf 96114251527134608588390430) (lf 8322318390) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6241869909) (lf 7674512145478718750734) (lf 6241869909) (lf 6241869909))) (node (node (lf 2885787659) (lf 3440973) (lf 7969732118148251156512) (lf 2885787659)) (node (lf 88859811120682653817520134) (lf 927828392173748254) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 47834057990211) (lf 9371873843126332932172) (lf 47834057990211) (lf 47834057990211)) (node (lf 663585) (lf 8191147080333092323342) (lf 663585) (lf 663585))) (node (node (lf 1543675923) (lf 3391859) (lf 8560289137286418513952) (lf 1543675923)) (node (lf 8707709976289488486564) (lf 94566322176044) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939107644646129676) (lf 1144040757645934694) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693645) (lf 6936696429023057936404) (lf 7315693645) (lf 7315693645))) (node (node (lf 50031738740763) (lf 105562176487478) (lf 8191345251910836518950) (lf 50031738740763)) (node (lf 35737953558581) (lf 8321941556) (lf 35737953558581) (lf 35737953558581)) (node (lf 114912656949392) (lf 8191029985643268849676) (lf 114912656949392) (lf 114912656949392)) (node (lf 1040497) (lf 6789095455934860443670) (lf 1040497) (lf 1040497)))) (node (node (node (lf 7158066364012550996100) (lf 3440943) (lf 7231844337501482516506) (lf 7158066364012550996100)) (node (lf 122608365592731) (lf 774706002963824670) (lf 8191291221909447508030) (lf 122608365592731)) (node (lf 4362575929) (lf 927843786141843514) (lf 4362575929) (lf 4362575929)) (node (lf 6376087583) (lf 8191029986742780477454) (lf 6376087583) (lf 6376087583))) (node (node (lf 9887797121270128132100) (lf 3408215) (lf 7231916398394055458848) (lf 9887797121270128132100)) (node (lf 7046832169) (lf 9371927861033094037534) (lf 7046832169) (lf 7046832169)) (node (lf 8486466157489772093574) (lf 1144026463994871884) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 57731273252903) (lf 7674701296663068655630) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10268876947) (lf 3383707) (lf 8117396144929766834212) (lf 10268876947)) (node (lf 91277957943850287122169870) (lf 7516618798) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707800064226900869260) (lf 846764697520144416) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735087) (lf 8560027921910960783380) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805797005) (lf 102263507877946) (lf 7674701315354766327856) (lf 10805797005)) (node (lf 94905178124558541550600218) (lf 1035933474257109044) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 52232775721043) (lf 8191075021639542636556) (lf 52232775721043) (lf 52232775721043)) (node (lf 3383707) (lf 7674566193072293806102) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1368199) (lf 3227961) (lf 6936804518712649908250) (lf 1368199)) (node (lf 10805829777) (lf 864777994169122846) (lf 8560289157077627813956) (lf 10805829777)) (node (lf 106115557171361) (lf 102262903799866) (lf 106115557171361) (lf 106115557171361)) (node (lf 122610245099679) (lf 6125039686479826386958) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 81605370723245044590043142) (lf 3473761) (lf 7231970441589584003104) (lf 81605370723245044590043142)) (node (lf 3154468875) (lf 837764092583641132) (lf 3154468875) (lf 3154468875)) (node (lf 15638012103) (lf 1035947767908483156) (lf 15638012103) (lf 15638012103)) (node (lf 13282128667113555558440) (lf 8560226076996030562318) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 711652314142883974) (lf 86870345089054) (lf 8560280132286187012132) (lf 711652314142883974)) (node (lf 106114751766673) (lf 927853678659469358) (lf 106114751766673) (lf 106114751766673)) (node (lf 122609573945543) (lf 972880880249536572) (lf 122609573945543) (lf 122609573945543)) (node (lf 811091) (lf 7674674278363839266836) (lf 811091) (lf 811091))) (node (node (lf 14832279693) (lf 1035941173053407310) (lf 8191291214212866113584) (lf 14832279693)) (node (lf 68723570860085) (lf 117655261069364) (lf 68723570860085) (lf 68723570860085)) (node (lf 122609976533143) (lf 7969786150348663422988) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260687) (lf 8117315072439892623382) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1384583) (lf 3547567) (lf 8191210137324945391642) (lf 1384583)) (node (lf 88253503491431971867082756) (lf 7084387480700872769566) (lf 8560280160873489334360) (lf 88253503491431971867082756)) (node (lf 55530505150531) (lf 1144019866924777536) (lf 55530505150531) (lf 55530505150531)) (node (lf 6376103969) (lf 6494001589552452780046) (lf 6376103969) (lf 6376103969))) (node (node (lf 5435957261) (lf 3228009) (lf 8117450185926272122912) (lf 5435957261)) (node (lf 90673421238057828838834188) (lf 837764096207568940) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698520779) (lf 117656066588758) (lf 14698520779) (lf 14698520779)) (node (lf 1007691) (lf 7674521155976508391444) (lf 1007691) (lf 1007691))) (node (node (lf 10268893333) (lf 113258757996590) (lf 7674692302657953431590) (lf 10268893333)) (node (lf 31339638464533) (lf 117656066375726) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436465229) (lf 8190993956846249820172) (lf 5436465229) (lf 5436465229)) (node (lf 1007707) (lf 8117450179329202356244) (lf 1007707) (lf 1007707))) (node (node (lf 52229017165847) (lf 117656804884566) (lf 8560145035292481929272) (lf 52229017165847)) (node (lf 35738356244527) (lf 927847081589604406) (lf 35738356244527) (lf 35738356244527)) (node (lf 52232909905947) (lf 8191210129628363997196) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244315) (lf 8560117995003019984918) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 8191291199919214952470) (lf 1335429)) (node (lf 122606352326811) (lf 139646903238768) (lf 8191291220809935880252) (lf 122606352326811)) (node (lf 140200551866527) (lf 139646433361974) (lf 140200551866527) (lf 140200551866527)) (node (lf 68725718605909) (lf 5903633721598635327502) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 11476770955) (lf 3408207) (lf 6494001599448057430048) (lf 11476770955)) (node (lf 1035920284480454790) (lf 1035914782559600670) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98530627489893313900199942) (lf 1144026463994544204) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811075) (lf 7305739393590442262542) (lf 811075) (lf 811075))) (node (node (lf 5570224147) (lf 3539315) (lf 7674593222366639472676) (lf 5570224147)) (node (lf 8707709976289488437388) (lf 981879285088993324) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 112713566560397) (lf 846754801915494414) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315497005) (lf 7969714097152671875092) (lf 7315497005) (lf 7315497005))) (node (node (lf 10404368998033136959498) (lf 7516635143) (lf 7010591507102250238000) (lf 10404368998033136959498)) (node (lf 11511056563710617616408) (lf 927843783054671924) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 6107586627) (lf 8117261023746805940236) (lf 6107586627) (lf 6107586627)) (node (lf 1024065) (lf 7674539171474529533974) (lf 1024065) (lf 1024065)))) (node (node (node (lf 303109) (lf 3211569) (lf 8191075029336124031002) (lf 303109)) (node (lf 122608365592719) (lf 774706004842872862) (lf 8191345265104976052286) (lf 122608365592719)) (node (lf 35737953509409) (lf 1144016568389894202) (lf 35737953509409) (lf 35737953509409)) (node (lf 8523604047) (lf 6493947546356924235790) (lf 8523604047) (lf 8523604047))) (node (node (lf 11611021453) (lf 3539287) (lf 8117360113933724549152) (lf 11611021453)) (node (lf 12416524455) (lf 1035914783230836766) (lf 12416524455) (lf 12416524455)) (node (lf 5436416071) (lf 963883578277150798) (lf 5436416071) (lf 5436416071)) (node (lf 131407277777095) (lf 8560145012202737745934) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 47830836387863) (lf 3506559) (lf 8117414159328276348964) (lf 47830836387863)) (node (lf 26941189365801) (lf 119852807667758) (lf 26941189365801) (lf 26941189365801)) (node (lf 1695823) (lf 846767996055027750) (lf 1695823) (lf 1695823)) (node (lf 17114718415) (lf 6789194534027151147028) (lf 17114718415) (lf 17114718415))) (node (node (lf 12684845205) (lf 1035933476337795136) (lf 8560145030894435418160) (lf 12684845205)) (node (lf 105016045559963) (lf 112155823800372) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232775720983) (lf 7231862344203410636812) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260681) (lf 8560009908611962896406) (lf 3260681) (lf 3260681)))) (node (node (node (lf 204805) (lf 3391803) (lf 8117396139432208695322) (lf 204805)) (node (lf 864779649745617040) (lf 963857187447668766) (lf 8560226107782356140102) (lf 864779649745617040)) (node (lf 869299194305118368) (lf 918839882737614912) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 140202699579599) (lf 7010483402019495477262) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 711647915559436422) (lf 3424613) (lf 8191201133424225517600) (lf 711647915559436422)) (node (lf 12550774955) (lf 981879282806980652) (lf 12550774955) (lf 12550774955)) (node (lf 14564335817) (lf 139646433263700) (lf 14564335817) (lf 14564335817)) (node (lf 15638257833) (lf 8560280120191559106574) (lf 15638257833) (lf 15638257833))) (node (node (lf 963857191810515078) (lf 864785695515344940) (lf 7010555472807673069606) (lf 963857191810515078)) (node (lf 105564995944592) (lf 1144026463994478638) (lf 105564995944592) (lf 105564995944592)) (node (lf 122609573945487) (lf 936853182742134846) (lf 122609573945487) (lf 122609573945487)) (node (lf 8523800679) (lf 8560117993903508357140) (lf 8523800679) (lf 8523800679))) (node (node (lf 990879889287708812) (lf 113258019799047) (lf 8560280138883256778800) (lf 990879889287708812)) (node (lf 68723839311917) (lf 126450683117620) (lf 68723839311917) (lf 68723839311917)) (node (lf 999917878962077846) (lf 6936804511016068513804) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3195157) (lf 7010555464011580047382) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1384581) (lf 3195205) (lf 8191291202118238208026) (lf 1384581)) (node (lf 774711505958748292) (lf 837756400431480862) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 55531042054213) (lf 981890280205271104) (lf 55531042054213) (lf 55531042054213)) (node (lf 778321) (lf 7674593210272011567118) (lf 778321) (lf 778321))) (node (node (lf 9731956877) (lf 3359083) (lf 8117459193125526880288) (lf 9731956877)) (node (lf 103915460059301) (lf 7600923344060025405484) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698504387) (lf 119855089746010) (lf 14698504387) (lf 14698504387)) (node (lf 1941707) (lf 8559964871516177481748) (lf 1941707) (lf 1941707))) (node (node (lf 10805780629) (lf 8926396462) (lf 7969849215037097885734) (lf 10805780629)) (node (lf 11363464594523139899412) (lf 119855089664046) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 5436465169) (lf 6051198665889813790732) (lf 5436465169) (lf 5436465169)) (node (lf 8389369917) (lf 8191291198819703324692) (lf 8389369917) (lf 8389369917))) (node (node (lf 17044242358287) (lf 119855693922394) (lf 8191291218610912624696) (lf 17044242358287)) (node (lf 35738356211743) (lf 112158508154934) (lf 35738356211743) (lf 35738356211743)) (node (lf 104576584825608357357895706) (lf 8117504218126684389388) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3473695) (lf 7674692293861860409366) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 90119) (lf 3244321) (lf 7305766419586253045782) (lf 90119)) (node (lf 52231030431771) (lf 8926494820) (lf 8560280143281303289912) (lf 52231030431771)) (node (lf 34638576082975) (lf 8322187318) (lf 34638576082975) (lf 34638576082975)) (node (lf 122610245001371) (lf 5534689832924518449166) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1384601) (lf 3162439) (lf 8560289133987883630618) (lf 1384601)) (node (lf 30239724216359) (lf 8043699237328807100446) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115943859833552900) (lf 105561438683200) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6241853473) (lf 6936768483318561112078) (lf 6241853473) (lf 6241853473))) (node (node (lf 11879456909) (lf 3285391) (lf 8191291205416773091360) (lf 11879456909)) (node (lf 130304007577765) (lf 7600977387255553949740) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132727140421) (lf 1144034160576266330) (lf 51132727140421) (lf 51132727140421)) (node (lf 130857723052202) (lf 6936669407425293664276) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 14564139161) (lf 9060139060) (lf 7674737338654227218470) (lf 14564139161)) (node (lf 65424767508519) (lf 1144040757645852718) (lf 65424767508519) (lf 65424767508519)) (node (lf 114912858317001) (lf 7674512144379207122956) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203773386943) (lf 8191345242015231868948) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1597575) (lf 3375405) (lf 8560280124589605617686) (lf 1597575)) (node (lf 122606352326799) (lf 139646433460231) (lf 7305793463174249873470) (lf 122606352326799)) (node (lf 35738356228145) (lf 864793390553235514) (lf 35738356228145) (lf 35738356228145)) (node (lf 68725718556749) (lf 6936651389728249266190) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 11476885643) (lf 3211601) (lf 7969741125347505913888) (lf 11476885643)) (node (lf 3288670247) (lf 963857189192777758) (lf 3288670247) (lf 3288670247)) (node (lf 118211393167559) (lf 981896877275037772) (lf 118211393167559) (lf 118211393167559)) (node (lf 13134568226422340206628) (lf 7231970431693979353102) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 1220629) (lf 3375485) (lf 7674638258362913259556) (lf 1220629)) (node (lf 61027123601455) (lf 94566322405420) (lf 61027123601455) (lf 61027123601455)) (node (lf 130306960662733) (lf 792716006044074006) (lf 130306960662733) (lf 130306960662733)) (node (lf 8523751535) (lf 6493992585651732906004) (lf 8523751535) (lf 8523751535))) (node (node (lf 12550627475) (lf 102263507550266) (lf 7231970450385677025328) (lf 12550627475)) (node (lf 12953526425) (lf 1144016568389681204) (lf 12953526425) (lf 12953526425)) (node (lf 48933972254741) (lf 6789122472035066576908) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227907) (lf 6051252714582900473878) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1613957) (lf 3473717) (lf 6789194537325686030362) (lf 1613957)) (node (lf 8191210140627843072142) (lf 981871586225537054) (lf 8117504248913009967172) (lf 8191210140627843072142)) (node (lf 106115691421881) (lf 981886981670387770) (lf 106115691421881) (lf 106115691421881)) (node (lf 69825364451407) (lf 7305604285601620901902) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 43433863553039) (lf 3440987) (lf 7231952427191074488352) (lf 43433863553039)) (node (lf 12416589993) (lf 1144001175227432990) (lf 12416589993) (lf 12416589993)) (node (lf 7047028805) (lf 1035941171509903438) (lf 7047028805) (lf 7047028805)) (node (lf 130857387475110) (lf 7674737325460087685134) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 84023517438318590189256710) (lf 86870478716958) (lf 7674728330355460833316) (lf 84023517438318590189256710)) (node (lf 62126769446959) (lf 102262903357486) (lf 62126769446959) (lf 62126769446959)) (node (lf 100949364644900102929465414) (lf 972874283179769904) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584161841) (lf 8117360107336654782484) (lf 7584161841) (lf 7584161841))) (node (node (lf 10805747853) (lf 105562042761280) (lf 8560172052492199690288) (lf 10805747853)) (node (lf 103366643761306) (lf 113257214492724) (lf 103366643761306) (lf 103366643761306)) (node (lf 103367511432038939215151174) (lf 7305658327697637818380) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244301) (lf 8117306065240637866006) (lf 3244301) (lf 3244301)))) (node (node (node (lf 598033) (lf 3244349) (lf 8117414153830718210074) (lf 598033)) (node (lf 11476967587) (lf 86869740519454) (lf 8117540284307098763344) (lf 11476967587)) (node (lf 4765294659) (lf 9371864829330008408128) (lf 4765294659) (lf 4765294659)) (node (lf 1004422578034032798) (lf 8117288046444081840142) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1187857) (lf 3408231) (lf 7969849211738563002400) (lf 1187857)) (node (lf 33538393350181) (lf 837764092583657516) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302231115) (lf 139646433460308) (lf 5302231115) (lf 5302231115)) (node (lf 892971) (lf 6124994653782087483412) (lf 892971) (lf 892971))) (node (node (lf 5972893719) (lf 1144008871808172039) (lf 8560081975002093977638) (lf 5972893719)) (node (lf 3959873587) (lf 1144027563506122798) (lf 3959873587) (lf 3959873587)) (node (lf 8781650092566125297862) (lf 5903597691702104670220) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1908953) (lf 8117414150532183326740) (lf 1908953) (lf 1908953))) (node (node (lf 1302559) (lf 9060712532) (lf 8117414170323392626744) (lf 1302559)) (node (lf 106115557187757) (lf 8322416692) (lf 106115557187757) (lf 106115557187757)) (node (lf 14564384969) (lf 7674692288364302270476) (lf 14564384969) (lf 14564384969)) (node (lf 3162391) (lf 8560081966206000955414) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548875) (lf 3457315) (lf 8191210135125922136086) (lf 548875)) (node (lf 86441664369572614550798358) (lf 126452159528965) (lf 8560145037491505184828) (lf 86441664369572614550798358)) (node (lf 69823216672815) (lf 119854284357686) (lf 69823216672815) (lf 69823216672815)) (node (lf 120960977551514) (lf 6789068429939049660430) (lf 120960977551514) (lf 120960977551514))) (node (node (lf 1138699) (lf 3293511) (lf 6936714450018637217824) (lf 1138699)) (node (lf 56628540203047) (lf 8043708244528061857822) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 927853680135880780) (lf 1630279) (lf 1630279)) (node (lf 729169) (lf 7674638246268285353998) (lf 729169) (lf 729169))) (node (node (lf 14027202705) (lf 3482023) (lf 8560262115688654241824) (lf 14027202705)) (node (lf 130304812884133) (lf 927836089560449068) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551661581) (lf 139646433362020) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194637) (lf 6125039689778361270292) (lf 7584194637) (lf 7584194637))) (node (node (lf 50029859659795) (lf 9060614196) (lf 8191291208715307974694) (lf 50029859659795)) (node (lf 93696104730989123407855638) (lf 102258474139700) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 941365585509941392) (lf 6493929530858903093260) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 140203706269886) (lf 6051225692985136201750) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 1335443) (lf 3522861) (lf 6789122479731647971354) (lf 1335443)) (node (lf 122606218076311) (lf 6862963501421172195358) (lf 8560181067388035842110) (lf 122606218076311)) (node (lf 4362592289) (lf 918836586887086138) (lf 4362592289) (lf 4362592289)) (node (lf 6376087639) (lf 7674521152677973508110) (lf 6376087639) (lf 6376087639))) (node (node (lf 9887652990688889487364) (lf 3473749) (lf 6789194540624220913696) (lf 9887652990688889487364)) (node (lf 3825541157) (lf 8486484145493424947230) (lf 3825541157) (lf 3825541157)) (node (lf 7896134315035445444742) (lf 9371981929517390020684) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 61029942616103) (lf 8191201123528620867598) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 10182981044251920580612) (lf 3473789) (lf 6936804524210208047140) (lf 10182981044251920580612)) (node (lf 61027123585063) (lf 102258474123310) (lf 61027123585063) (lf 61027123585063)) (node (lf 130306960629901) (lf 972859989528608790) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449927759) (lf 7231862348601457147924) (lf 7449927759) (lf 7449927759))) (node (node (lf 120409073901723) (lf 102263507779642) (lf 8117414165925346115632) (lf 120409073901723)) (node (lf 33539064422427) (lf 963875879145439284) (lf 33539064422427) (lf 33539064422427)) (node (lf 12544200348022960848916) (lf 7674566187574735667212) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3416479) (lf 6936696430122569564182) (lf 3416479) (lf 3416479)))) (node (node (node (lf 581639) (lf 3522871) (lf 8117360110635189665818) (lf 581639)) (node (lf 2214846481) (lf 86869740470302) (lf 8560262135479863541828) (lf 2214846481)) (node (lf 106115691389089) (lf 1144016568390025274) (lf 106115691389089) (lf 106115691389089)) (node (lf 69825364418591) (lf 8191048001141289992206) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 81604190059559036492267526) (lf 3318163) (lf 8117396142730743578656) (lf 81604190059559036492267526)) (node (lf 3154485291) (lf 94565516558380) (lf 3154485291) (lf 3154485291)) (node (lf 13490512069) (lf 1144027563506499662) (lf 13490512069) (lf 13490512069)) (node (lf 62129454227529) (lf 7969930266636251168782) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 118207768879251) (lf 86870344990750) (lf 8560226089090658467876) (lf 118207768879251)) (node (lf 91882494649641645491159056) (lf 981890277923356718) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 114912858300615) (lf 882808887701962812) (lf 114912858300615) (lf 114912858300615)) (node (lf 974947) (lf 7010591491709087449108) (lf 974947) (lf 974947))) (node (node (lf 14832377997) (lf 112159246745676) (lf 8560181059691454447664) (lf 14832377997)) (node (lf 35738222026797) (lf 8322187316) (lf 35738222026797) (lf 35738222026797)) (node (lf 122610110881991) (lf 7231916387398939181068) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162383) (lf 7305658333195195957270) (lf 3162383) (lf 3162383)))) (node (node (node (lf 79791760605869320014184452) (lf 3350935) (lf 7674701303260138422298) (lf 79791760605869320014184452)) (node (lf 55528894275619) (lf 1035914782559354910) (lf 8560280156475442823248) (lf 55528894275619)) (node (lf 13624729795) (lf 981890277923520576) (lf 13624729795) (lf 13624729795)) (node (lf 6376104025) (lf 6789140487533087719438) (lf 6376104025) (lf 6376104025))) (node (node (lf 5435957263) (lf 3539303) (lf 7305793446681575456800) (lf 5435957263)) (node (lf 90673421238059478307651620) (lf 837764094328520748) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107521035) (lf 117655261184086) (lf 6107521035) (lf 6107521035)) (node (lf 909355) (lf 7010438369321756573716) (lf 909355) (lf 909355))) (node (node (lf 3825475609) (lf 105562042269742) (lf 8117396146029278461990) (lf 3825475609)) (node (lf 29140480991253) (lf 139646433132590) (lf 29140480991253) (lf 29140480991253)) (node (lf 8781650092566125265038) (lf 6936615359831718608908) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15571026104) (lf 8117423157731438084116) (lf 15571026104) (lf 15571026104))) (node (node (lf 52229017165851) (lf 117656670568534) (lf 7969849224932702535736) (lf 52229017165851)) (node (lf 105565801365676) (lf 102262903357494) (lf 105565801365676) (lf 105565801365676)) (node (lf 52233044189267) (lf 7674701295563557027852) (lf 52233044189267) (lf 52233044189267)) (node (lf 3293463) (lf 7969822184643240591382) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260709) (lf 7674737329858134196246) (lf 77978150488493595035746308)) (node (lf 88521357615255) (lf 8926494832) (lf 7674737350748855124028) (lf 88521357615255)) (node (lf 106115691405471) (lf 126451354222646) (lf 106115691405471) (lf 106115691405471)) (node (lf 6241869901) (lf 8191020979543525720078) (lf 6241869901) (lf 6241869901))) (node (node (lf 1812062219) (lf 3457357) (lf 8117306070738196004896) (lf 1812062219)) (node (lf 88859811120685952419553286) (lf 927828392979054622) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 56630151012419) (lf 981896874993287244) (lf 56630151012419) (lf 56630151012419)) (node (lf 12986931216839938277408) (lf 8560081961807954444302) (lf 12986931216839938277408) (lf 12986931216839938277408))) (node (node (lf 1812111379) (lf 3424627) (lf 6789149506826970382372) (lf 1812111379)) (node (lf 8707655931444491223180) (lf 1144008871808499756) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510062301387) (lf 1144040757646032998) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315693613) (lf 7010483405318030360596) (lf 7315693613) (lf 7315693613))) (node (node (lf 50031738707987) (lf 113258757996598) (lf 8560280133385698639910) (lf 50031738707987)) (node (lf 31339772813353) (lf 139646432886836) (lf 31339772813353) (lf 31339772813353)) (node (lf 5839167571) (lf 8559964867118130970636) (lf 5839167571) (lf 5839167571)) (node (lf 1040449) (lf 6936669408524805292054) (lf 1040449) (lf 1040449)))) (node (node (node (lf 1089541) (lf 3457327) (lf 7674566195271317061658) (lf 1089541)) (node (lf 105014031999119) (lf 7895981169550786134046) (lf 8560226103384309628990) (lf 105014031999119)) (node (lf 35738221944865) (lf 9371873833230728282170) (lf 35738221944865) (lf 35738221944865)) (node (lf 6376054863) (lf 8559964868217642598414) (lf 6376054863) (lf 6376054863))) (node (node (lf 9887797121270329483268) (lf 3424599) (lf 7305703374689027883040) (lf 9887797121270329483268)) (node (lf 7046897705) (lf 86868935606302) (lf 7046897705) (lf 7046897705)) (node (lf 8486466157489704943750) (lf 113257214541902) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563847118798918) (lf 7969849201842958352398) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 83572884127876) (lf 3408255) (lf 7010609514903689986084) (lf 83572884127876)) (node (lf 91277957943850287122137102) (lf 8321925166) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854109071898132620) (lf 936836690067718176) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449731119) (lf 6789149498030877360148) (lf 7449731119) (lf 7449731119))) (node (node (lf 12684894363) (lf 102263642095674) (lf 7969849220534656024624) (lf 12684894363)) (node (lf 94905178115550791936065562) (lf 105560632983604) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 48934106587207) (lf 8560009903114404757516) (lf 48934106587207) (lf 48934106587207)) (node (lf 3178761) (lf 7969714098252183502870) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1630343) (lf 3277113) (lf 7010591495007622332442) (lf 1630343)) (node (lf 12953329823) (lf 918821190502875166) (lf 7969930297422576746566) (lf 12953329823)) (node (lf 106115557105825) (lf 1144016568390123578) (lf 106115557105825) (lf 106115557105825)) (node (lf 140202699612367) (lf 6493974567954688507918) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 81605370723245044522893318) (lf 3514795) (lf 7674692299359418548256) (lf 81605370723245044522893318)) (node (lf 3959775267) (lf 864785690750517292) (lf 3959775267) (lf 3959775267)) (node (lf 14027399365) (lf 119854284357716) (lf 14027399365) (lf 14027399365)) (node (lf 13282160193960348811304) (lf 8117540248023215046670) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 7895918115861830975622) (lf 86870479306782) (lf 8560289139485441769508) (lf 7895918115861830975622)) (node (lf 864788446778294416) (lf 112155823800366) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 131405666967751) (lf 990895278759051324) (lf 131405666967751) (lf 131405666967751)) (node (lf 811059) (lf 7969822183543728963604) (lf 811059) (lf 811059))) (node (node (lf 14832607381) (lf 113258624057422) (lf 8560226095687728234544) (lf 14832607381)) (node (lf 68723570860077) (lf 117656066375732) (lf 68723570860077) (lf 68723570860077)) (node (lf 122060287959238) (lf 8117360102938608271372) (lf 122060287959238) (lf 122060287959238)) (node (lf 3293455) (lf 8191102048734865047574) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1646727) (lf 3359043) (lf 8560145018799807512602) (lf 1646727)) (node (lf 88255274378863047984037892) (lf 7600896314765679738910) (lf 8560289170271767347292) (lf 88255274378863047984037892)) (node (lf 55531042021443) (lf 963875880890449984) (lf 55531042021443) (lf 55531042021443)) (node (lf 6376071249) (lf 6936723447322287325198) (lf 6376071249) (lf 6376071249))) (node (node (lf 3288604689) (lf 3260777) (lf 8560172043696106668064) (lf 3288604689)) (node (lf 97318390292645) (lf 837764097012875308) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980235) (lf 1144031961552912470) (lf 13758980235) (lf 13758980235)) (node (lf 614443) (lf 7969669061156398088212) (lf 614443) (lf 614443))) (node (node (lf 10805780631) (lf 117656804573230) (lf 8560136018197622521894) (lf 10805780631)) (node (lf 33538661720085) (lf 1144031961552699438) (lf 33538661720085) (lf 33538661720085)) (node (lf 62127843434573) (lf 8559928838321111941132) (lf 62127843434573) (lf 62127843434573)) (node (lf 1007675) (lf 8560172037099036901396) (lf 1007675) (lf 1007675))) (node (node (lf 34636831121423) (lf 1035947770123173978) (lf 8560181064089500958776) (lf 34636831121423)) (node (lf 35738356244511) (lf 105560632983606) (lf 35738356244511) (lf 35738356244511)) (node (lf 52232909840411) (lf 8560145011103226118156) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277083) (lf 7010609507207108591638) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1597573) (lf 3227943) (lf 8560226081394077073430) (lf 1597573)) (node (lf 88521357582479) (lf 139646433361927) (lf 8560226102284798001212) (lf 88521357582479)) (node (lf 105565935583390) (lf 139646433460278) (lf 105565935583390) (lf 105565935583390)) (node (lf 68725718605901) (lf 6051207674188580175886) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 13624254603) (lf 3440975) (lf 6789149504627947126816) (lf 13624254603)) (node (lf 126455112851590) (lf 86868935475230) (lf 126455112851590) (lf 126455112851590)) (node (lf 98531217785703672605851654) (lf 963882477960216652) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811043) (lf 7674674275065304383502) (lf 811043) (lf 811043))) (node (node (lf 10134659219) (lf 3252619) (lf 7969741127546529169444) (lf 10134659219)) (node (lf 26941189349391) (lf 94565517000748) (lf 26941189349391) (lf 26941189349391)) (node (lf 121509793849485) (lf 936826794463068174) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906480301) (lf 8117288049742616723476) (lf 15906480301) (lf 15906480301))) (node (node (lf 10671579283) (lf 9060614198) (lf 7674674293757002055728) (lf 10671579283)) (node (lf 11511025036863824265240) (lf 963872580610506804) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6107586579) (lf 8559982881516640485388) (lf 6107586579) (lf 6107586579)) (node (lf 925761) (lf 7969687076654419230742) (lf 925761) (lf 925761)))) (node (node (node (lf 565253) (lf 3260721) (lf 8560009910810986151962) (lf 565253)) (node (lf 7010483411371519295630) (lf 774706005648179230) (lf 8560280146579838173246) (lf 7010483411371519295630)) (node (lf 4362543153) (lf 963872582355566650) (lf 4362543153) (lf 4362543153)) (node (lf 6375989279) (lf 6789095451536813932558) (lf 6375989279) (lf 6375989279))) (node (node (lf 13758734477) (lf 3211609) (lf 8191147090228696973344) (lf 13758734477)) (node (lf 15637749927) (lf 1035914784036143134) (lf 15637749927) (lf 15637749927)) (node (lf 5973286983) (lf 981897975981359182) (lf 5973286983) (lf 5973286983)) (node (lf 128108608413863) (lf 7305793436785970806798) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 47832447000599) (lf 3539327) (lf 7674701308757696561188) (lf 47832447000599)) (node (lf 35737416622125) (lf 7516635182) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232238784583) (lf 846773493613166640) (lf 52232238784583) (lf 52232238784583)) (node (lf 139654017630414) (lf 6936768486617095995412) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 14832328853) (lf 105560632983557) (lf 7305793455477668479024) (lf 14832328853)) (node (lf 105015911211163) (lf 112157702848564) (lf 105015911211163) (lf 105015911211163)) (node (lf 48934106488855) (lf 7674584201973245181964) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293449) (lf 6789140491931134230550) (lf 3293449) (lf 3293449)))) (node (node (node (lf 335877) (lf 3440955) (lf 7010609509406131847194) (lf 335877)) (node (lf 1335331) (lf 981871586225586206) (lf 8117540278809540624454) (lf 1335331)) (node (lf 869299194305052832) (lf 8043699256020504772672) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 122609976598687) (lf 7231844330904412749838) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 7600770206283894702214) (lf 3457381) (lf 8560136014899087638560) (lf 7600770206283894702214)) (node (lf 11611234443) (lf 1035922479140732972) (lf 11611234443) (lf 11611234443)) (node (lf 15638077641) (lf 126452159529044) (lf 15638077641) (lf 15638077641)) (node (lf 128108541313192) (lf 8560289127390813863950) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1253401) (lf 94566926286892) (lf 7305703377987562766374) (lf 1253401)) (node (lf 105564995911824) (lf 963883575726948398) (lf 105564995911824) (lf 105564995911824)) (node (lf 131405666967695) (lf 999903577525436478) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523800631) (lf 7010609506107596963860) (lf 8523800631) (lf 8523800631))) (node (node (lf 990895282853200020) (lf 113258758373454) (lf 8560289146082511536176) (lf 990895282853200020)) (node (lf 68723570810925) (lf 7517012020) (lf 68723570810925) (lf 68723570810925)) (node (lf 122060220711062) (lf 7231952416195958210572) (lf 122060220711062) (lf 122060220711062)) (node (lf 3227925) (lf 7674638250666331865110) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1646725) (lf 3227973) (lf 8560226083593100328986) (lf 1646725)) (node (lf 92370051022980) (lf 7527136360068471586846) (lf 92370051022980) (lf 92370051022980)) (node (lf 55531042086981) (lf 105560633278528) (lf 55531042086981) (lf 55531042086981)) (node (lf 6376005665) (lf 7969741115451901263886) (lf 6376005665) (lf 6376005665))) (node (node (lf 10805715087) (lf 3391851) (lf 8191246169420499304480) (lf 10805715087)) (node (lf 95119232770189) (lf 8043645201829859950636) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698504331) (lf 1035947768579670106) (lf 14698504331) (lf 14698504331)) (node (lf 1941675) (lf 5903651739295679725588) (lf 1941675) (lf 1941675))) (node (node (lf 12416393365) (lf 9060614190) (lf 8117423167627042734118) (lf 12416393365)) (node (lf 34638441930791) (lf 1144034160575987758) (lf 34638441930791) (lf 34638441930791)) (node (lf 7583965261) (lf 6493920523659648335884) (lf 7583965261) (lf 7583965261)) (node (lf 14020088513050138345532) (lf 8560226080294565445652) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 34636696870935) (lf 119855828140122) (lf 8560226100085774745656) (lf 34636696870935)) (node (lf 35738356146207) (lf 1144026463994478646) (lf 35738356146207) (lf 35738356146207)) (node (lf 104576584816600607743361050) (lf 8560226075896518934540) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3490079) (lf 7969840199041750106134) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 548871) (lf 3277089) (lf 7674701301061115166742) (lf 548871)) (node (lf 34636696838159) (lf 126451354222597) (lf 7305766440476973973564) (lf 34636696838159)) (node (lf 69823216705583) (lf 139646433132598) (lf 69823216705583) (lf 69823216705583)) (node (lf 122060556427466) (lf 5682263785514463297550) (lf 122060556427466) (lf 122060556427466))) (node (node (lf 1646745) (lf 3211591) (lf 6125057710773940551712) (lf 1646745)) (node (lf 56628003282983) (lf 918821192918990878) (lf 56628003282983) (lf 56628003282983)) (node (lf 918844288368394372) (lf 1144019866925006912) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 761937) (lf 7010555459613533536270) (lf 761937) (lf 761937))) (node (node (lf 14026940557) (lf 3408241) (lf 8560226086891635212320) (lf 14026940557)) (node (lf 103915728511117) (lf 918828889500385324) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388872717) (lf 126451354222692) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 7674539170375017906196) (lf 1941613) (lf 1941613))) (node (node (lf 7969822190145161576596) (lf 105562042269748) (lf 8560181054193896308774) (lf 7969822190145161576596)) (node (lf 34638307581975) (lf 8322416686) (lf 34638307581975) (lf 34638307581975)) (node (lf 114912858316945) (lf 8191020978444014092300) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114710238) (lf 8560280123490093989908) (lf 17114710238) (lf 17114710238)))) (node (node (node (lf 1204363) (lf 3391789) (lf 8560289131788860375062) (lf 1204363)) (node (lf 122608365609119) (lf 139647037456508) (lf 8191237178713918963774) (lf 122608365609119)) (node (lf 35738356228129) (lf 864793391358541882) (lf 35738356228129) (lf 35738356228129)) (node (lf 14832853197) (lf 7010438366023221690382) (lf 14832853197) (lf 14832853197))) (node (node (lf 13624369291) (lf 3375445) (lf 8117315077937450762272) (lf 13624369291)) (node (lf 3825541159) (lf 963857189998084126) (lf 3825541159) (lf 3825541159)) (node (lf 127007486189767) (lf 9371927886321861476428) (lf 127007486189767) (lf 127007486189767)) (node (lf 13134568224772871192612) (lf 7674692289463813898254) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 46732801122323) (lf 3391869) (lf 7969786163542802956324) (lf 46732801122323)) (node (lf 34637770743847) (lf 1144008871808729132) (lf 34637770743847) (lf 34637770743847)) (node (lf 121510062301325) (lf 846759199962005526) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584211023) (lf 6789140490831622602772) (lf 7584211023) (lf 7584211023))) (node (node (lf 14698111123) (lf 963872583764852794) (lf 7305757426680649449520) (lf 14698111123)) (node (lf 105565532782744) (lf 918839882200645684) (lf 105565532782744) (lf 105565532782744)) (node (lf 51132995510293) (lf 6936696424625011425292) (lf 51132995510293) (lf 51132995510293)) (node (lf 3260675) (lf 6125039690877872898070) (lf 3260675) (lf 3260675)))) (node (node (node (lf 122887) (lf 3408183) (lf 6936768489915630878746) (lf 122887)) (node (lf 8191210140077751713934) (lf 86868129857566) (lf 8191291225207982391364) (lf 8191210140077751713934)) (node (lf 106115691421873) (lf 9371927876426256826426) (lf 106115691421873) (lf 106115691421873)) (node (lf 52232909873183) (lf 7674539167076483022862) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 25840603750411) (lf 3473755) (lf 7305739403486046912544) (lf 25840603750411)) (node (lf 15637815465) (lf 94561490026540) (lf 15637815465) (lf 15637815465)) (node (lf 5973352521) (lf 1035941172315209806) (lf 5973352521) (lf 5973352521)) (node (lf 1908841) (lf 7969885230639977381902) (lf 1908841) (lf 1908841))) (node (node (lf 84023517546404981246148614) (lf 86870478733342) (lf 7969930278730879074340) (lf 84023517546404981246148614)) (node (lf 62125695672361) (lf 1144016568389681198) (lf 62125695672361) (lf 62125695672361)) (node (lf 100949364644900102929465358) (lf 846777891659677752) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129454063665) (lf 8191147083631627206676) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12684894357) (lf 105562176979008) (lf 7674737344151785357360) (lf 12684894357)) (node (lf 104466155389082) (lf 113258019799092) (lf 104466155389082) (lf 104466155389082)) (node (lf 103367511432038939215151126) (lf 7674593209172499939340) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260685) (lf 6494001593950499291158) (lf 3260685) (lf 3260685)))) (node (node (node (lf 335897) (lf 3277117) (lf 8191201130125690634266) (lf 335897)) (node (lf 11476983971) (lf 837756396002263070) (lf 8191327260602071187536) (lf 11476983971)) (node (lf 5570617411) (lf 8486430120989594075200) (lf 5570617411) (lf 5570617411)) (node (lf 1144036915530088606) (lf 8191075022739054264334) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 1140973581) (lf 3424615) (lf 8117423164328507850784) (lf 1140973581)) (node (lf 26941055082509) (lf 94565516623916) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107537483) (lf 981902374027870294) (lf 6107537483) (lf 6107537483)) (node (lf 909411) (lf 6493929535256949604372) (lf 909411) (lf 909411))) (node (node (lf 2214797333) (lf 9060122670) (lf 6936804525309719674918) (lf 2214797333)) (node (lf 3691405347) (lf 119852807913518) (lf 3691405347) (lf 3691405347)) (node (lf 8191291231262545068174) (lf 6051171644292049518604) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1908921) (lf 7231979442191768993812) (lf 1908921) (lf 1908921))) (node (node (lf 18144022454295) (lf 139646433132549) (lf 7231979461982978293816) (lf 18144022454295)) (node (lf 12953559227) (lf 139646433361972) (lf 12953559227) (lf 12953559227)) (node (lf 14564384921) (lf 7969840193544191967244) (lf 14564384921) (lf 14564384921)) (node (lf 3211543) (lf 6936804516513626652694) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 286739) (lf 3178789) (lf 8560145016600784257046) (lf 286739)) (node (lf 86441664369572614550798350) (lf 126452763689062) (lf 7674728343549600366652) (lf 86441664369572614550798350)) (node (lf 69823216672799) (lf 119855089664054) (lf 69823216672799) (lf 69823216672799)) (node (lf 122060489179290) (lf 6936642382528994508814) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 1006739467) (lf 3342663) (lf 7010501426313609642016) (lf 1006739467)) (node (lf 88858040197222780681601030) (lf 927828391368441886) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 47834058006599) (lf 927853680941187148) (lf 47834058006599) (lf 47834058006599)) (node (lf 5973352481) (lf 7969786151448175050766) (lf 5973352481) (lf 5973352481))) (node (node (lf 7674638256168252850316) (lf 3539313) (lf 8191345248612301635616) (lf 7674638256168252850316)) (node (lf 130303739076749) (lf 981879282807242796) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947140) (lf 139646433460324) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584194605) (lf 6493974571253223391252) (lf 7584194605) (lf 7584194605))) (node (node (lf 32437673615371) (lf 8926494772) (lf 8560226090190170095654) (lf 32437673615371)) (node (lf 93696104730988573316399126) (lf 119852807667764) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 114912791199888) (lf 6936651388628737638412) (lf 114912791199888) (lf 114912791199888)) (node (lf 8523849841) (lf 6125012669280108625942) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 1597587) (lf 3359023) (lf 6936696432321592819738) (lf 1597587)) (node (lf 105014032031887) (lf 7084324430306089467934) (lf 7969930293024530235454) (lf 105014032031887)) (node (lf 35738222010417) (lf 9371864826031473524794) (lf 35738222010417) (lf 35738222010417)) (node (lf 6376087631) (lf 7969669057857863204878) (lf 6376087631) (lf 6376087631))) (node (node (lf 9887797105876965343236) (lf 3490133) (lf 6936768493214165762080) (lf 9887797105876965343236)) (node (lf 7046766629) (lf 981871587702292510) (lf 7046766629) (lf 7046766629)) (node (lf 8486430125394151096454) (lf 112158508449868) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 65427989127239) (lf 8560136005003482988558) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 83418980840614172431630340) (lf 3506557) (lf 7010591500505180471332) (lf 83418980840614172431630340)) (node (lf 91276186993368266130636814) (lf 105557411659822) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854109071898132676) (lf 990874388038123542) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449927727) (lf 7674584206371291693076) (lf 7449927727) (lf 7449927727))) (node (node (lf 8043618172539877081226) (lf 102262098051079) (lf 8191201142220318539824) (lf 8043618172539877081226)) (node (lf 94905178124558541550665770) (lf 981890277923356724) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12544200349672429617172) (lf 7969714092754625363980) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3514795) (lf 7010483406417541988374) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1171591) (lf 3178809) (lf 8191147086930162090010) (lf 1171591)) (node (lf 4362346527) (lf 86865042898974) (lf 8191345268403510935620) (lf 4362346527)) (node (lf 106115691323553) (lf 1035930176393625658) (lf 106115691323553) (lf 106115691323553)) (node (lf 122610245099727) (lf 8559982882616152113166) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 81605370651179753903570950) (lf 3375457) (lf 8191183119025716002848) (lf 81605370651179753903570950)) (node (lf 3959791659) (lf 94566321864748) (lf 3959791659) (lf 3959791659)) (node (lf 14027399367) (lf 117655261069396) (lf 14027399367) (lf 14027399367)) (node (lf 62129454227497) (lf 8117504219226196017166) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 118208171548823) (lf 86868935032839) (lf 8117540260117842952228) (lf 118208171548823)) (node (lf 91882494649641645356941328) (lf 105560632983598) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 122609573945547) (lf 891816086956720188) (lf 122609573945547) (lf 122609573945547)) (node (lf 974931) (lf 7231952420594004721684) (lf 974931) (lf 974931))) (node (node (lf 14832607393) (lf 1144026463994478597) (lf 7969930285327948841008) (lf 14832607393)) (node (lf 68723839311931) (lf 139646433132596) (lf 68723839311931) (lf 68723839311931)) (node (lf 122610110881943) (lf 7305703363693911605260) (lf 122610110881943) (lf 122610110881943)) (node (lf 3211535) (lf 7674593214670058078230) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1187975) (lf 3375425) (lf 7969849208440028119066) (lf 1187975)) (node (lf 55528894308389) (lf 86868935229470) (lf 8560289163674697580624) (lf 55528894308389)) (node (lf 111063963566275) (lf 105560633147456) (lf 111063963566275) (lf 111063963566275)) (node (lf 6376104017) (lf 6936714440123032567822) (lf 6376104017) (lf 6376104017))) (node (node (lf 2214731789) (lf 3178857) (lf 7674728328156437577760) (lf 2214731789)) (node (lf 90673421184014633310388236) (lf 7896044227642150830124) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13893214411) (lf 1035945569556414550) (lf 13893214411) (lf 13893214411)) (node (lf 811083) (lf 7231799298206673846292) (lf 811083) (lf 811083))) (node (node (lf 5972959257) (lf 105562176487470) (lf 8560118003799113007142) (lf 5972959257)) (node (lf 33538930286629) (lf 981902372551442478) (lf 33538930286629) (lf 33538930286629)) (node (lf 8781650092016033906830) (lf 7010402336126691033100) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1024123) (lf 8191210134026410508308) (lf 1024123) (lf 1024123))) (node (node (lf 18144022421519) (lf 117656804786262) (lf 8117423177522647384120) (lf 18144022421519)) (node (lf 1564735) (lf 1144016568389681206) (lf 1564735) (lf 1564735)) (node (lf 52233044189259) (lf 7969849200743446724620) (lf 52233044189259) (lf 52233044189259)) (node (lf 3326231) (lf 8117396137233185439766) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 7969930271034297679894) (lf 1138821)) (node (lf 88521357615247) (lf 8322416647) (lf 8117459208518689669180) (lf 88521357615247)) (node (lf 140200686117051) (lf 126452159529014) (lf 140200686117051) (lf 140200686117051)) (node (lf 8389369947) (lf 8559955861018387841038) (lf 8389369947) (lf 8389369947))) (node (node (lf 9597722763) (lf 3490125) (lf 8191093047033168429088) (lf 9597722763)) (node (lf 127004935774371) (lf 9371873817837565493278) (lf 127004935774371) (lf 127004935774371)) (node (lf 56630687883331) (lf 112157702914124) (lf 56630687883331) (lf 56630687883331)) (node (lf 827491) (lf 6936804512115580141582) (lf 827491) (lf 827491))) (node (node (lf 5570207763) (lf 3473779) (lf 6936723459416915230756) (lf 5570207763)) (node (lf 8707709976289488486540) (lf 963864886579478572) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082829) (lf 139646433460336) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501005) (lf 7231844334202947633172) (lf 8389501005) (lf 8389501005))) (node (node (lf 50031738707979) (lf 7516635141) (lf 8560289140584953397286) (lf 50031738707979)) (node (lf 31339772813337) (lf 864793387331960884) (lf 31339772813337) (lf 31339772813337)) (node (lf 6107603027) (lf 6493947545257412608012) (lf 6107603027) (lf 6107603027)) (node (lf 1024113) (lf 7010456384819777716246) (lf 1024113) (lf 1024113)))) (node (node (node (lf 106501) (lf 3506479) (lf 7969714100451206758426) (lf 106501)) (node (lf 122606218043535) (lf 8043555122140730982430) (lf 8117540274411494113342) (lf 122606218043535)) (node (lf 4362575921) (lf 102262098264122) (lf 4362575921) (lf 4362575921)) (node (lf 8523604055) (lf 5903651735997144842254) (lf 8523604055) (lf 8523604055))) (node (node (lf 11610988683) (lf 3473751) (lf 7674638256163890004000) (lf 11610988683)) (node (lf 11342766245) (lf 86869740912670) (lf 11342766245) (lf 11342766245)) (node (lf 1646665) (lf 113258019848270) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798886) (lf 8117423154432903200782) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1237015) (lf 3441023) (lf 7674692301558441803812) (lf 1237015)) (node (lf 91277957943849737030778894) (lf 139646432870446) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854107422429315212) (lf 972865488697360416) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718439) (lf 6936723450620822208532) (lf 17114718439) (lf 17114718439))) (node (node (lf 14832378011) (lf 918839886025949248) (lf 8117423173124600873008) (lf 14832378011)) (node (lf 94905178124557991190806554) (lf 105561438289972) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232775721031) (lf 6789140486433576091660) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211529) (lf 8117288050842128351254) (lf 3211529) (lf 3211529)))) (node (node (node (lf 204807) (lf 3309881) (lf 7674674281662374150170) (lf 204807)) (node (lf 12953329817) (lf 927828389891833886) (lf 8117504250012521594950) (lf 12953329817)) (node (lf 106115288670369) (lf 1144016568390221882) (lf 106115288670369) (lf 106115288670369)) (node (lf 122610245034143) (lf 6789122473134578204686) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 113810124972175) (lf 3375461) (lf 7969840204539308245024) (lf 113810124972175)) (node (lf 3959775243) (lf 927836086473228332) (lf 3959775243) (lf 3959775243)) (node (lf 14564270277) (lf 119855089664084) (lf 14564270277) (lf 14564270277)) (node (lf 13282160193960214593576) (lf 8191327224318187470862) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 963853893275631750) (lf 94567060062252) (lf 6789194543922755797030) (lf 963853893275631750)) (node (lf 105564995944616) (lf 112157702848558) (lf 105564995944616) (lf 105564995944616)) (node (lf 114912858267791) (lf 999902478013808700) (lf 114912858267791) (lf 114912858267791)) (node (lf 679987) (lf 8117396136133673811988) (lf 679987) (lf 679987))) (node (node (lf 14832607373) (lf 113258758275150) (lf 8117540266714912718896) (lf 14832607373)) (node (lf 35738221977645) (lf 119854284357684) (lf 35738221977645) (lf 35738221977645)) (node (lf 122060287959190) (lf 8191147079233580695564) (lf 122060287959190) (lf 122060287959190)) (node (lf 3326223) (lf 6789194535126662774806) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1187973) (lf 3457347) (lf 7969930273233320935450) (lf 1187973)) (node (lf 88255274414891845003001860) (lf 8043618172535514284062) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 46734412161093) (lf 963875881695756352) (lf 46734412161093) (lf 46734412161093)) (node (lf 778329) (lf 7010510423617259749390) (lf 778329) (lf 778329))) (node (node (lf 5436088337) (lf 3309929) (lf 7674737335355692335136) (lf 5436088337)) (node (lf 103915728511147) (lf 9371783753541599313964) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698537163) (lf 1144031961553010774) (lf 14698537163) (lf 14698537163)) (node (lf 109412288176133264657432618) (lf 8117243013746342936596) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12416393367) (lf 119855827861550) (lf 7305766428382346068006) (lf 12416393367)) (node (lf 11363464596172608782372) (lf 119853479051310) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 5436465225) (lf 5534689831825006821388) (lf 5436465225) (lf 5436465225)) (node (lf 8389501021) (lf 7969930269934786052116) (lf 8389501021) (lf 8389501021))) (node (node (lf 52229017165839) (lf 119855693824090) (lf 7969930289725995352120) (lf 52229017165839)) (node (lf 69823350956091) (lf 105561438289974) (lf 69823350956091) (lf 69823350956091)) (node (lf 104576584825608357357961290) (lf 8117450174931155845132) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3408159) (lf 7231970436092025864214) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138823) (lf 3260711) (lf 8117540252421261557782) (lf 1138823)) (node (lf 105014166282391) (lf 139647037456496) (lf 8117540273311982485564) (lf 105014166282391)) (node (lf 139650863194298) (lf 7527136375461634375738) (lf 139650863194298) (lf 139650863194298)) (node (lf 6241820749) (lf 6124994650483552600078) (lf 6241820749) (lf 6241820749))) (node (node (lf 10403045515) (lf 3457359) (lf 6936723457217891975200) (lf 10403045515)) (node (lf 126455045701766) (lf 86869740781598) (lf 126455045701766) (lf 126455045701766)) (node (lf 98531217821732469624815622) (lf 963882478765523020) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 59930430971941) (lf 8191183109130111352846) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 10403094675) (lf 3449251) (lf 8560036937906308562980) (lf 10403094675)) (node (lf 34637904994343) (lf 94566322307116) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510062301381) (lf 936826796073680910) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906472108) (lf 8191075026037589147668) (lf 15906472108) (lf 15906472108))) (node (node (lf 10671579275) (lf 8926494774) (lf 8191183127821809025072) (lf 10671579275)) (node (lf 11511056563710617518104) (lf 981886979388424244) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 48933972369429) (lf 6051252709085342334988) (lf 48933972369429) (lf 48933972369429)) (node (lf 1729451534465237056) (lf 8117261029244364079126) (lf 1729451534465237056) (lf 1729451534465237056)))) (node (node (node (lf 1155205) (lf 3309873) (lf 6936714446720102334490) (lf 1155205)) (node (lf 8191075032088930599054) (lf 864777994169073694) (lf 8560289153779092930622) (lf 8191075032088930599054)) (node (lf 4362543137) (lf 963872583160873018) (lf 4362543137) (lf 4362543137)) (node (lf 8523603999) (lf 6936669404126758780942) (lf 8523603999) (lf 8523603999))) (node (node (lf 7527046280383705464964) (lf 3342681) (lf 8560081971703559094304) (lf 7527046280383705464964)) (node (lf 11879653541) (lf 9371981904228622581790) (lf 11879653541) (lf 11879653541)) (node (lf 7047028807) (lf 981897976786665550) (lf 7047028807) (lf 7047028807)) (node (lf 130857454854342) (lf 7674728318260832927758) (lf 130857454854342) (lf 130857454854342))) (node (node (lf 47830836371475) (lf 3277185) (lf 7969849213937586257956) (lf 47830836371475)) (node (lf 26941189365777) (lf 8321941550) (lf 26941189365777) (lf 26941189365777)) (node (lf 44535523106831) (lf 846773495223779376) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584210993) (lf 7231916391796985692180) (lf 7584210993) (lf 7584210993))) (node (node (lf 12684845197) (lf 105562042662976) (lf 7674728336952530599984) (lf 12684845197)) (node (lf 104466222637226) (lf 112158508154932) (lf 104466222637226) (lf 104466222637226)) (node (lf 47834326425623) (lf 7969732107153134878732) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326217) (lf 6936714444521079078934) (lf 3326217) (lf 3326217)))) (node (node (node (lf 598021) (lf 3473723) (lf 7231970438291049119770) (lf 598021)) (node (lf 2617548835) (lf 86868129906718) (lf 8191327255104513048646) (lf 2617548835)) (node (lf 869299194036617376) (lf 8486421113790339317824) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 140202699579551) (lf 7305631307199385174030) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 927820697673220230) (lf 3506533) (lf 7231979448788838760480) (lf 927820697673220230)) (node (lf 12550758563) (lf 94565516607532) (lf 12550758563) (lf 12550758563)) (node (lf 15638143177) (lf 1144040757645852756) (lf 15638143177) (lf 15638143177)) (node (lf 893027) (lf 5682272796012252938260) (lf 893027) (lf 893027))) (node (node (lf 1677910037) (lf 94566926385196) (lf 7674638259462424887334) (lf 1677910037)) (node (lf 864788446778294416) (lf 981897974504865838) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 122609439695047) (lf 999913473130086480) (lf 122609439695047) (lf 122609439695047)) (node (lf 7986798679) (lf 7231970434992514236436) (lf 7986798679) (lf 7986798679))) (node (node (lf 990895282853200012) (lf 119855827861588) (lf 7010609525898806263864) (lf 990895282853200012)) (node (lf 11658630518499585720364) (lf 8322318388) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1777753) (lf 7674674273965792755724) (lf 1777753) (lf 1777753)) (node (lf 3277077) (lf 7969786155846221561878) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1253521) (lf 3260741) (lf 8117540254620284813338) (lf 1253521)) (node (lf 94569074278532) (lf 864777997390446622) (lf 94569074278532) (lf 94569074278532)) (node (lf 97926090784102505085681668) (lf 105561438584896) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 778273) (lf 8117315068041846112270) (lf 778273) (lf 778273))) (node (node (lf 11879456911) (lf 3441003) (lf 8560181050895361425440) (lf 11879456911)) (node (lf 103915460059277) (lf 864785693971841068) (lf 103915460059277) (lf 103915460059277)) (node (lf 8043708269824413548682) (lf 1035947769384976474) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958091) (lf 6125012668180596998164) (lf 1958091) (lf 1958091))) (node (node (lf 14563877013) (lf 8926494766) (lf 8191210143922015158310) (lf 14563877013)) (node (lf 34638441930775) (lf 8322318382) (lf 34638441930775) (lf 34638441930775)) (node (lf 7583965257) (lf 6789068428839538032652) (lf 7583965257) (lf 7583965257)) (node (lf 2089087) (lf 8117540251321749930004) (lf 2089087) (lf 2089087))) (node (node (lf 52228882915351) (lf 126452763508836) (lf 8117540271112959230008) (lf 52228882915351)) (node (lf 34638576148527) (lf 113257214492726) (lf 34638576148527) (lf 34638576148527)) (node (lf 104576584825607806998102042) (lf 8191345237617185357836) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3522847) (lf 8117414151631694954518) (lf 3522847) (lf 3522847)))))))
set_option maxRecDepth 524288 in
private def p36897 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f1e3a28749231d4f169e293c716a20d0458053c7868a0d2456753c5990a2e1c19e8b24a7874f0c86a868d21ad4f0e3498691243149e68ac919907063f62450c8a1218210f485748a1887e11048cc454d8ee21cc42a3878324f22282236c54d08da12ba9e0c0a301b94efe3b9877518894ef638a827105d94eee3b987711a09342634b86991a1113e627285730a8d036687986a1212902a627c80d901514ee60c283a6a76f179c2ed53b59906126463b53b380e6008c13e522b9d7248cc29f922aa763438472d853f21c5397672e8fb103f640ca81cd0391f6e07ec73253ad8d321cbc3b093aca75f145496653ad851a1ada42cc16925c11ece3d98858a7574c1419853a98e221a5c3b788d710822494353837b0b4e1df29d3d12d1f7e0e0c88b53a5908a20ae486882a90df13a493f482f888621bc417528785a24a1a17bc2f70e094e8e19c8330913f243444f539b84e24e6a9d0c77505a20ffc1d7539f839e14da9cec37711bb23744868844a6730b3c1e69338a7371a5c38a833d059a0f5c35282ed2733236c48f8828a72f438c34690e4a72b20d442f529fa53e1d62983c72f0ec20a349838334a72724cc4175381a70201b29c8c06d270202d29c7c90d11b91ee648e87b900d94d76036935d04e54e3646d891f12554e2e0bb808aa71317342e882448fcb24843f249a99252244c3ac498993520f4c4c45387972e2bac1e98ad4972f0f541ee8b968fb7248c3ed538595c60f4c57b538380da02b49c0d36f0f6d4dfe41f88cd0fa94df60898144a6f74dec309861519314dee652861f19ad4b5e0bc81528f874b5c3e15379881a2d129b4cbed26d230729bbc75b0ec230729bac36306ca2e4a424c91f1091245648f89150eb11f3649087cca6e74cfc42f537187fe30729b7c9230f854db60c1810901154dae2019369880e2cfa9b3c10b01154d961248460a6c71f0c49187e6a6c301243f38144a6bf01b413a935d90221eda9add289108d204e48e8812a6b304040455357830a022a9aac2cf07aa0eca9a9c3b30ff217fa9a8c10b04b64d3e0438590a50706841f49282a69b06d40e190e6916b1dcc1b28193252617e43fcc86310e6232a2e4d34d0a921a3434985c9042222d448f87f8a69b227444f891f121a22d43fd85c90d2208429a5c7370f114cce3b19332a693042412d5347923e22d29a2c8d511414d0e086808aa68321cc431533f921a23a297bc77508064bda99ec77506ca10041d7533b8b1e249299cc77507e24bda99bc5990c5a17da99ac775032618cc2fd48999266226297ec69925f94cce0a0838ea663126435a486f926621ba997c4d901154ca699483c4a65b20043f8c9210fe14cae40387bb8f7601b2994c7030c19214e48e885291fb23f4494889a90af233442b53278b32171a3d9c7b31049249e48086f68f5b1eb449353238e3a4c8a992c2db07d24c8e05e8316a64324cc460531f81963ae296fc06d25be0e8298ec12102b50d6e2f085c686af0d6c0408356a637106c3c55319835a4c2a35cc6990d714c5e39c84ab0d894c5627792ca91f71ecc47d86f6a6271bdc19888fd125220c2988c6f7124a24cc47d47af8f5e2322987c0bd06314c3649488c2a617194c3074895921a2252965c71d259520e62cb86190bed1ec63d88838a61310bc1c553078d6e4c164199303923e239a980c2d106614bfe166834106614a0694086f6a5fb126435c52fb820a0d72974c78325d20cc297cc6f7118e243448052f786ca0eba18ec31d0a8d4bd62bc83370dea151a979c2d106ca0eda978c5950b894bbe460893311214bb63a4874323b94bae4608933124920d64868834a5d320d44868938a5cf038c070802700fe0552972c11d02690a660298298a5c72b7c571878f15c14b861cf806d25bf21543ddc9050f754b7602182b704c609f296dc05305720a6296cc7db25af248c40152d581de094202ec06300ba024405652d1a5a243e425d9100a5a74b4c85682b5217d4b4e15882b321a14b4625e84c721ed4b3e020817d01154b0635e84d325814b362a7858a8abf157c87a84c1220d43b687690ff097243d2876c4bf098a43b22afc4c9098a43ba25ac55f09694b2e16d8704a593061426f92c2a58f1ce42778704a10f421c85582a32131421e15482af210d4b1601f830f0a5202fa960c05325814b0e02982bb01154b0614d803109614afe26792bd8aa6164295dc05509a6022a95cc7450e92441a408c92310214ade226845708a6468a95ac05305720a72959c00d000a0004036849b0f6a22164908884a5630edc109885b90b624a43fb52af8ede216443087b30f5e249446485fb0dc61df2956c4050196083a955c2db063207041e252a987460e9404552a78ee21d742078782a54b137404552a3a5421df449287b310b224441d786f10eb14a8636f86e50eb20ebc94fc915123e217294ec07f0bd14a6e44b86f70f5e240a94cc5950bc217122c7c93310b116262c480830b1d14462b984e50a214a1634b871525094a5e3f4891d0fa14a56279860ca51b4a3468948718f6221c2949c193076d4a4632784f70c0d4a3e32784f70c1d4a363c88d10a51724d4944c92910b54a1e1b183aea50b09c4353528385b60f0a940c92911f949fe3b985970c3617da93ec46b099a122293dc77303260eca93cc7af127512d623684b4a4ef18d427284990a89) (ReplayFast.packedGroup 6 0x16a49ddc8ab11894ece19493370f362fd46018621167a30443888b9127221e2c22c865b0ca20f245ff8c0d0efa13a4492932124fd4e461f7841717d64df61e9877d267624629b2c02f02a54d5632d865117fe303427486f70f5e49fa9a9c12102a520fe3db834f907e0d3a99bd3d518314cc623e86a2a64b1c443be530f85a20eda950d2a118354c1e39d878686534bcc19452ff913a4d1c2e252f3a7a64ba616386dca5cf26744cc873b27a619543c482c7181a0fbc04586170f362fd420b835317d623a457352cd81fe0382958c2cd11f1159e37f85668653267419452a3922a23142fc52a18f0e1cec5ff413fa502239209dc13b027e4a4e3d087aa9073139c41c45c98c7a1722943c037272149de3ba9352972f1dc497449338eea4ac2494c76f254523a616788e8924f013c9e648b5880222d2370c6e12541248e34c930692431d7c998491f8eea4a4a48ec72d24ed246e1ed8b9692331dd4943491780924df2488c77526a924363b99336921705dc1d349058e524bfa481c05125cd23fe38e930e91eb0ffc97948398ee620e2479c4db25990ece3ba83b28d471a5c351412b807204aa35ac6990d6909d601d827484ef00ec13b4273807609ca242c03d0909120601e848088ff00f423f4483807a120a058c037016102ce01b80b2815b00dc05640af806e02ba05ac0370169051e0248146828b01240a24149809205220a1c049028504be01c812e819b011c06640d1808e0342067c047019d035602380d481a7011c069429180960a42149c04b05250a3e025828e826300e40984279807609e214ac04b052904b601c812c893b013424e449f809a127a24dc04d0935128e02684a28943013425046b78d321ada413c929104d22a649488a891b324a446c480d92662032404c93310111ef649987bc916324cc45847a7920a1e9a43fc90510fd207e482881e902b241440a47c7920a1f1a46ac90511e920f6482883c8fa724143e9488b920a222a3d2c91d0f49222648e88f290fb247443e481d923a20723f4c91d0fd11f7648e87dc90e72474444484d90e62132416c87310591ffe43987fe9173235445c48af91aa22ba44bc8d5112d1ff646a87fc91f324344934469921a11a2130c90d04c1236e486890a8f7f247c3df4843923e210a455c91f1155220e48f88da90db21b444148f790da23e245fc86d117d223e436888e919b233447b486b919a21aa434c8cd10d120fe466883e904323344104817919a205a3d1c9230f4521ee491887a8f4324843d04819924220623acc91b0eb121de48c875890eb245c3ac480d92221d6237bc9030ded202e47f86f688d321dc234480990ea11a2130c80d04c11efe40582608f7b2024130406d8f7e01b23dbc7bd00d91ed63db806c8f571ed403640158f5600523d3c7a700291ea63d480148f4b1e9400a47a38f460052431c86310e64c7649e8782875f1dd41d743b78eea0eda1d8c77507610ed63ba83b48efb1dbc3be47838ee21e0a2fdc7730bf517fe3b985fe8bef1dcc2fb45f98ee617e22fec7730bf91a9634b86a48d4f1a5c353446d80aa11b2972c04f27814b5e02892d6a58b1c7499252c180824b9293ec051263912d602a84b49d370af49604bf9820e4b1214dc05305350a7e029829e8963015425844af80aa12ba256c055095912ce02a84b2853b014c14e40df809e037a071c04f01c50556028815482af01440ab415b80a2056a0acc05102b1038602780e081b7013c06d40dd809e037205fc03f017d04d6020813482a701440a9427b808609ea140c043050109f6021827c84ff010c13f4487808a121a244c0450911122e022848a92271dbc9df49018ede4eea47ec04327652326022927c86533064464832891d30f5447148c9a7ae2322473c8fd0ded238e0c992af24f523269ea8c1518122cf453786fb0df21d7c39786990f0e1e241f788c926621ad45ff848d0ad20304461879b05a22fd420b8bea91931c1c34c88e31266235c6088c0317221a94351827108fa2b9c38e8bf88653306419493d5182a30243af8b3d0e5e1a6453781590e762ffc065864b09324f4c363933111ce247c44e854b0dc6304436e808105423a6c9ec432998324f5c60a8c090ebe2cf439786990ede0ca435b88e311ca24cc49488d7122630446018b910e221a8c2ca847d0d4a1d645fc827106c62b9c9928bea86530ca404086dd27a5230e315876f0caa30343cd85990c2e2fd420b8beb032617e446488c311aa24a443087f726ca49ea460c3e708410ca69ea93db27b23054604875f167a1cbc34c876f14de1e1c3c4862b0caa0fbc608879b181a1c445fa85990c2e230420b80c106522fac0c985f9118e243447489010d6a1bdc24684e30ad14f6e60a8b3d050e056418f832118221c4474d93d511831e1c46087889d373054604875f167a1cbc34c8a6f1336265c2598bff1d36038424c9331087a3b1471588e301f204ec49992e111ae130435148c18c561dbc6048a6f0caa30343cd85990c2e2fd420b8beb032617e446088c3126624a449287f70efa4d9610783c926c94f6659e8c09182a29bc2598bff01c2032c24c8e8a8f431e8400a4e9b967a302460a8a6f09662ffc07080cb09323a6a9ebc6c727a54f563c88c1aa7a717a43b653d1a72a0cda9e7cb710282292a9e6c0db01424f2e0518704a79301b409587db0f6d)) (q (ReplayFast.packedGroup 6 0x23143d78329115624bc2b8877d0d1a50eaa13c611255e509c3089428a79f105c1f78611018e4f3c0c4818d0322064c61b8597285e30f40a087630bc24c9c459930d115249fc2d586ef13520dac5d0542f8b2e105c5a1865b186213a49e680cb0e6a231c46288cb0f5e0ca444f88ab268e1ffc2a5942f287150eea1b871915e550e62b889ab135e0fbc10881390d1a16ac2d494370ef2119457983dd059a04ac37b87d90d3a1e82a1bc71d017a16ac2d4812508e20764299844f28631c0c18b53cf8c22031ca1483d3279e1844a1b53cfa86a17e445a88c505a24d1c5b493cf28622dc2a1bc65b1666507616888f5116a21842cb87af283a32d2a1ac5990b2e333aa14cc371686165c2fc88c7118a232c44f93470ffe50bca145433828250c63b185e1264d50be3488693285630c432d8c3d285b05043b19326a85713a406587350a8d50a6a0f820d1862050432d8c3ca84f0d941d85425a55e0ec2a11c17902b1508620584011685507e27480cb0bf6083c3ff88caa83b13a499a541b89de1992a0cc2bb0539505e3c48701077d50561469170a82701fc2c953e987d24fa2a08d02103de3b5a186c30d0e09503e0ba8152a81b167c48a540b89e65002a04c2db077d501e27986270c19501605080e2a8071ce425586bf0eca175259ec7370f0d031e0638c190f22306c59e934aa8031c7405e8534a7ff16542d488ad114e4e3c45886a30b8a1b1c24686bea7fb1ebc2fc53fb83564ca29fcc1ab07ce4ca29c8c8af125d300e2e28283091a1b1259ecc031722306460886210e221e6c5fa939116794fde23584aca7eb1c4c2f085950c3e4fce23e85a90a1e225445653f1917221da9f6c73709a2137c35f525f895a00c414c4e7d8db21afa24bc2bd05310c9e2e687650d7d031e063832724bd031e9f68c0d018e125c6044a6f8bc2499a24bca6f092e39f2063c327018e021c2f285d702a604843078c190dfe1e443c38c1aa7df11fc436806ca7db2ffc537849727da39f460453ed89d230543968a6f092e0c9c06385e518061754309848d279a231c44f854b01962cf29f0c9270ad10c9e1939336a7b726a449a4ec587921df2747c7af10ed0c9e60a832718121d7c34c8a6f1d1e3b1460c53d788fa4f5a9aac09f01b53b1632a8c0d0b321cec3c4862b1d8a300a747cc090c5639f660c8c1517fe1264396875f0d3229bc59e80cb1722300c3b785e10b2a18842e288b71166227c45487ad1352152c9f085aa864f306406385e50cb62ffc3288c0d182a1cb43158089010e020c34c8a6f0f362fd459e80e1053a032c1938e7d0652300a73ec6930d1a398c73e8457089a3a3c18f8eb4864f196c5ff8b3d0196194460686170c5626643b68c03257630449ed83290bb21c4446586930d1a04dc9aa87ff1cfa0c9c10853eb824243e60bb8152818f43e4063933714de125c983878b17fe2cf40658c19133a26643cd8bf525521114226841717222fac1e98ead21b60404349921aa7d30b6c1e253e7858a0e9a9f2c5c5268e23129f0c36b25331b8c3be510da4b217ea87cd0f9182a4434604875f18321e443cd8c1b17ea2cf432a873b181a1e245c885990c2e0fbc20b8beb27220d8c1e986e0a21b196c99b50f98c56443460c8c1517fe302424c875f09661cb4063899d133229bc3cd8bf5167a4aa4065876927c243e42a4889d268e4a6460150f98d261a3487c53e3813e038a886cc19182a2ffc396862b018e26744cc8a6f0f221e6c60d8bf5167a194495483a30196303414e84e90c2e1da49f093e318064f3419488c70d26227c2a5868d214a1acc88653e38f362fd41d186dca7c31e6c12c8bf4a6631c4c99853d78c324efc41c5259a5d61df272fc7190ef9031e9eb8a6f092e031c72f925924bf4c1c99b5259981201fc60a8bff0966164424c92590d261a3487e818324bd4f7e3d187ce9cbf397c99b4ec78f22306272fc0c727ae397c60a8c090ebe29bc24b86990caa1cec60687891806166460c8ec58c261dcc3cd8bf5082e2fac0c985f9118a24541b18b909cbf2cf4604807f182a29bc5ff84b30b22038424c80cb1d8a1a4c3468e5f03063b1a9eec7e50f554f5e06393d3810a179c973c6dd0ed94b8604f80dca5431854273890c9337185409d499786c60eda48ec6a3118716a445788de8d6b15cc48e40c794de031c24bc62b0c7e18f4950449182020382194c4e927ba49fa145c89f118d031e0638c18850f166430e813b89ce17da063cc15167a1cbc4cb899b14de1e443cd8c1b17ea0ca439d87870f12196c32a83ef082e30249e992e7181a2fac3af86c70b32185c0c982d10bf2230c46388cb018e030c99f87ff26821ad435b927b0922125c1458287079204ec230824904190ca61948571182a2cf4397869914de16445ff858901ca042c086810101964b8460484990a924f5c44e930312414b863cd8bf50f22306c22f841717d60b4453780cb0ae2265c4cd8c030c424f7c7338e931db23a7c12582b10a3e4b84760847b18214f7e9aa93db0dc64f76463889f0a8d0ca65379337065218ac3c3873b0c7a2ffa9edc65b0ca22ffc9e68c0ca7b30ac49704329865230629eac2bf05014f362cb93b389d217da194c329266e305459e872f0d3226744cc93b318061e6c3108bf518221c449e08ae7059a4d543c5939117214d563b79354a7830d4c1a8808aa77f) (q (ReplayFast.packedGroup 6 0x22dc9a3883511a20cc41998695051a0a240618d110f462294685858308f64ffa221c2d30f2a110aa3ec39306c20e32a3dc3fd28f30b34a245477986215cc615444385a6110c9e7c79b1a2d110e22193cea8730b4493d541d8f36314a9edc41d0f114f3e0f280c70c224f3c438c79b05a5110e2f588c5268e079422180c7283a3384a198cf2888717ac169842303ca196c063941d27b650e40c4824f119621c421193e917ca4f14592839307ae110a9edc2d30bd618440f280c7283a33249ed8b86a8c71a3428742d385a63214a318791190d2e5e3998b96a8eb1ce425586bea8e71d443c1547187a62462169c1e50bd60b4aa04c3e52811518ea399475184a064c308946328e217e2a31d46328e651d461281930ee6232c9a088f5169d51d6a39877f0bd60794a0e8c84a8e717ac0f29298a8e3165c637546f880a0b4448f546d81de02d2a35c193076951a65a1946787a62ccaa32c71915fd50be1388376a85350bca1485f8a8c7079406354578e2e515aa30c7110e322c72a2ac5970bf1514e23e86a6a83b0b4ca0e879b190d2ef65de8573178950763cd941ca89b1eb43be541f89d21cd42a5541d818e0b4ca0f8c750ede1844637941d288b0d845da541fa872196c6348b4f01961cd427486110c5231bc9e688c7106a227c2a5848d283e0a0c1468c810e6e1b12a0fc337066a0b34a0f543988160fec5a7543798d23184a218b4ea85f17e42fd859709d232d2a0fd44515fd4f6e127941e9a271e6c5a742d385a62b046808d13018e18449e7531f89ce4cd2689c2d32532340406383671a2e1dcc9ed8ac085a70b4ca26929905a60da40638aaf1a26310a6aec28d2665344e5bc82d1167a33f4146872f06ca10049838cbd01960cdc4189289287e0eba1b4c2d325320f9ca268aaf018e105c5bc840b0f1a2de455787010e760f0c9f1931f19790b4e3c89299018e0b4c561876f0c222a741b38a791296253c59e8abb14960ffca1742d38c22031c169836918aa338c2cb945486d30b4c6718be7018e0d843b792990c2218a4a0e8cf51a26332c9e688c709d20f9c3b78b8908160da406587352416357475c877911f24f8c16583c2a83b165c0a087630bc24c9c459930d13524a8e37785f686d32e241f385971996032c39a93cd065223143d78571115624bc1b48189092a2c9c3469436892b1c64a2943698d26507a169d29906d2108c3c58b3d260e1e1c1f787210c22031c9518c4f186e1d842cb82d286d34a641b3c4170f150d3e1e381c3077d0b4e3b79439135e26ac6278c37168630c414684e9279a032c46388c5065220d444f933f289e0cdc19a854b275a0d9c1b482d3059a03e424a82b3069e1ea2951c76f06ca064ca0e92a2a8bf1c5c658545ba54e516c3998b60a8bb0d84a27545b8e624a9aa1dc3652875514638b9258a5334a64a288ac10f222b0aa2cc17302a5514694c890128a234040638d1727b733843088be50b2e1d741b0945927b617daa28d29928a251363c88d029a27031c689944ca7b71bac37793db254d51663ae88c50f5e245449d86e7254d515e38c8b06a8a3514494c86670cd2240406386290f2251363088ce30b2e513462a9455916a0b445c4544d99c6165c30883e7289a17e40c483c0a8a34a643338669120218a43c88d1387de031c671859728a206240c98c5507ce51345c48be724fe0d8437a86eb0dde5154689873909561afc36286db078a0b7c14c54558ec20a34a2787591066213419b81fb071d514e1ee877ca8a3338c2cb8611018e17e4210944d918e4e3c46284ef17ce0d84a278d130e7212ac965944d0d7d513e34c87611229513659386c71a1a1c64a25c2710d494ac639a92b0a83f102ca0f544981961cd4199543983260d94a1c544783ce07ac804544586724b1294cc0c7253251149a58abb0ec21a64560876f155e184454e85970f121cec54993cd118a24541b08a62a6574cac1285445818e4a6420b8a7906ca0fbc5608aaf0c222a742cb9445154a1d8ca208928a88b031c1f7841714f2292c16883650cb62a4c9e688cb26820ebca20c3d314c550be2cb82d106ca1a643b0872f051a24544d4883310ba231442388e5066e0cc447a93cd071e0e2c9d686b9012a03ac0678163056212fca13c7b90fa14a6694c94271a02031c9a58cfd0f122de438087210e76102c1468cbd019650bc62182d1066e50fc4189289267950be1f383bea84f4a649a58611018e509ca17819306ca4a8e3b98b691702165c34c8761254550be3b9942ea84f4a64a13944118a5509ea138b4328830f9ca0b54278ee61844063840b28820f9ca135441a696184406387890e021cec1df8773186e313c6188597279a1a643b088c52876245294cc0c725325102a21c0cb0e6a13e2a20cd010c2251022e3d3f10b8d510620b8c4316f20b44a1f933d268224c43be871119f150fe1e98bd6a87b05043b1835b8b2a0d6aa1dc36117414a6620b891307de18440638629279e509c94c5439916a17e43788e8ea85f064c168941d116a50a632d9434a84f0f241f5942706ca064ca125427986e2e84579859706c21c643be8925264249fc9e686ef1862203432d876318794f3e5c38c5319c20b442cb88b4a533105c1f78611018e4f3ca138189032630dc5a194291862196c61e81410ec6178499388b3261a1eb494c927ea853165c9e680cb0e6a) (ReplayFast.packedGroup 6 0x1edc4108292ab67021404495b1891200bc09a55af806200b42448087026956b609092d6ab5700ac06f55a98ac212b294ec0832539569e01480daab4b0a8c12f8276ab47158497054b782be044c0ff94b68143028406f52a5821a4a92ad0c03d09861eeaacfc4d52b3b147c243559b812a0332accc6a511b32364472559781d25252acac37102d204aaac9c15f2b23044c0a1558f8f8e219aac6c4db29dd562e1ba8794ab131f7c096558781f6561604b80daab0703bcac0c09101594d7612f935c90cb1f74432557daafa1ed2abfc7b90f6a1f14a61c7db298555f63ed8130aaf7025c06f55798fd60512abbc8010fca050aabac58f108155ce2ab84aeaae305840a2483f81ea20faab7c6f50bf92476389847d123955b62ad949caad718b4ab4c5990bf1559e46687b6aacb4dbc056556389aa1222ab0c4d52abf041c2918592a9db041ca76555d820e162aaadc2c104f955663508376aaaf021c04286dcaaab1374aa9c10d0b2155460d481a7006552fe0bc94beaa9f11ac24452c182e64b02aa6c26304f5552e15c82c70d85552613e92dd05861b0216fc2df077d551e36284970d7d2d4e2be857916a5551638e8318aa87042c086845ca65306ac3139328835b06b41e395418e06183aa9fc5990bfd549623e9524aa7b13cc303553b85820a02a28c2330cd10a1e143861d28a1248634c8920aa73105c3c4553786c21d8c4065535805a0a62407c2af101d54ce85b90e3084a4322a98c1411f7154be0bb8158aa5b12ac2ea552b89ca151241dc0f1069602b49b7883aaa5323e443a5527a71e231aa92c6a30a1e548e44b88deaa430b0c140551f89b2122aa8ec89f0a89546e16783aeaa33050424c8ff8aa2f060ca8ac10b04b5544e9d6828d11da21341c74b0faa262c3c30b8b12aa27184c3108b1aaa230cac147427386e609caa87c49b0faf223c3eb550d8b4a044c09745398df21bfc29945318d8a1b72296c5390df614c228ec52d0a3a1c12a85c2df07890e6609583992a13215c3f055078972119409694df08fd54162ab858aaa0700140575501870e1acc14954ff83ca036aa7ec03701e61eaaa7dc521090d53e6a5987b4a9ef1bf43818534a9eb060407e932ea9e713742c9535f911e1fba2b6c5a508ca11fa2b3c5670ad9203e025803b04be4d7c1488819101e1eac3668274a99b533440754f188fe21b43e554ef821a164aa76c5270b2553ae0838590a9d3145c2c948b1810a22c2007c143001e0a3aa73d4df025953961ae82c5058e1db2a71c4d30965538637c86ff0a69537e43687e2a73f1bfc37c81cb273d4d7e01d86cb0d924d7aa6ec08901021642a6dc6c90901536615f8318a9af12fc3dc43138df61c0c18945178a2e14a438254d5855a00ec02481630f75534e0b581130b7a051aa68c55701bd533e99f8874a99b2064148548d81f65232a65c7dd0fa15326089812ca98f0b0ca62c02d04f9530e095800901595306a568272a97f17440ab54bd8b6217a2a5dc115025952e62a985d3095952de48b94b58fce52ce3ed812ca96317c4a5154af801202baa56c8170fc152ae1c1825f0525528604794a0a9534dbc3e754a7825650dc0a254a5811e0342a50c0cf29421f3aa51c119033605143f487f2a9434dbc057549f812202b40cd87f10f81527604b80fb01b9526e27b86570c1d526615f827ca92f0d841c98376a92b07bc0b0948302321f443f48144a65f01149975493976e2c041e88c26a9232e8c1e68ae0a91f0f5c1e58af4a91b025c05f4cd38c42185c669548b8b32165466b5489a53e2462a43c1190285521607580e9216d520e04a80cea8b703dc0768e54a70f00e401e803b1e594cd60c0825aa533168c0964ad38f6e233436b491b85a20cca3cac25f04e5160e9c3891b079e0f645694369880a0b44956885b07650d6e3ca87911909030e0f280c706d2030c3c8875d19c22e1c6798411028224dc9a3835a8187079406180c706d2189c327945b1272227c94c436983ca030c06386270b06184468b8ce319622e2438b840b17ce0d841b48cf5266a16542f081410ec622cc45d88a90f5a21342d5877d06e20e321b4c7171712193c665836908fa3432452c8a519094f3e9e78c86a5331e4494c8cc8a90316542d5547f82ea0562a3ec0fd01c1514e09594378fb61f9a208c41127ff1ccc3c14ec583f6396a1b4c57309ca510c1b4850e88870fec22145838186189c76286510caa18440f280c70f3633246798ce1195e093c0a087630bc215cc1ad85830d294a666579443170d3b1606186270caa180c30894292532321463088b711661c5c44f87ad1d8a4ffa1b4c8991121030e0618d010f36030c0f28368a66b338ca1e8cf4a533030c0f280c725320da430193352853105c1f383c2a533194494c8c78a7ff0f0c20b943686d334041b48c78a66b31bca1e8c7487870f0c380878891a31c4ca2948cf86c60f2c1d848b180fe0d72438c4e70a25110e0a0876328f90b4e090815481870b4c308844310e2030c629819307ea4cd42fc86f50dd613a43a787570b320edc6648cf32682196c49e87831a2d030e1698871018622963ca8d168b0722c446740c383ca031c43882d3170e0fec1278a13142e110c21185eb0c2218a467094290a02165c9e6818d032217dc66486f50dc6138c37584eb0cb61cec67992cb0bc205043b193c5264e)))) (q (q (ReplayFast.packedGroup 6 0x58cc08894d729f21f142d391ad039a06dc6e5904701225872b3dc1e5043608948238e8501da025429f94d70fa2033aa83c1cd2a0e169c8d65621acf2469c9c08fd900921fcc8d89655235213240c196731e7a58cc2e1853d2cf6135c8d284650936221444794fd0fde372c48b81ff2c4159ee29e85c3009258cc01080192b8e022c6e580e501fa53f49598e850f9a0824ae85679a7023f6402487f3236259548d484c9030659ccb19802100321344ae3808b1b96039407e94fd1d0a1f340479677235e08242a080ceacef13440c185cd0bd14e060c19381234e59d62689658a703048482387f3236259548d481832ce63cf401c9633004200640179381234a135cae3808b1b96039404894d70f8a02bc2808486a70301340909047099200e4b1996751b96024407993812c3959d609090472cde56fcb3256739e7a05ac0b49671a3561da48cc565589b65952b37c5052cc953d629d853d0a7e46bc742823701b91fce79e802129ea1fcc0b3816b215e59a48d5566b82ea060493c4681839a1a023f9d4f5298a448c79e802f0fe659ac8d5966d8b4a168c8d291ad09b2578ab35d63302220084b34876b114246641b9812b2a1354241d0565f86e60e823f9cf3d298a448c088812d0fc2215cb1987f2a9eb53148918f3d2c6604446e594f50eca46ac0b5812d0fc2215c3f9c76723320dcc1d0879b179911e628084b708f21fcaa7ad65f298a448c79e80392c660444010802f0eca46ac0b585a50b4646948d684d9090e140428f91a901e6131c3dd87b50fbe4dbc09580af06e6023c8cc8e8529ea58a2b34c4df2c910c6e2d295c30a564692188c3110dfa0c6ab28d5b90a7614fcb2856678a0a372cb32c1cd2359597e016965eacc70134a7c566181b63a12b2fc04d0096469cb229158ac733a14b1c91aeacbb1a3c8d5565b8eca46aab2cc5d10bd1595e047847780ca4dbc3ed80af08ee04b2b2ac183021657c2b29c0f3235159460f2962cac9f04dc0108019005a03940458185053249e2b26d5d72349592e010801901f604cc04556498306571a45fc1111179178e3f188bf0bc5591e14c9158ac8b1af414d56438d1e19e48d491af099e154c25656418d1e46a2b1fc52b2c7b585c6e5563b89a612c2b1cc56101b955deabb8250ac6f09f489154b38042006426a9366917b178ca5988bcac6b16c42db8159044246bab19c2a1005a58cc8cc8767236209f41579122ac670a9c156915925ba448a96cc12b25b20942b17c42304b558b606e8e84ac531a3c857560985364562ae2c1ef03d23f640909046ab8716943f9c487234909ae23584cd090d02ce0c180b31fb208842e78158816746940c180b31e7a1fcc2d3815f022617a426d84d1235258248d340b3a34a060c0e281b11b96411c2858119012202cc2f484b709b613448d491a72c3211943e287c110fa1fc4b16847e816707146e581b1208e024408c91a50a16010401e85b10b9a57148d384b908ca09ac74280b309b646a430995c2816746942328dcb030602ca135c04901ce033405787c510e61fa43d2849f0292097414486a9053e4562059c049007a013c07e82250116096c95482a1084646640b181450fda1f9c42b936f0f460e84059825d04d60b8c13f91228fe758a43f987c50226057c09b85b1122e1fb43f388570fb604b409585a30b4e46ac8d28183008a135cb178e85009e03f4112808b04b60a841d1842323320e7c1b99279056e448ab17c5cd234e588cb1790470366372c07380af2ba2033c28091a92c6314ecaf5562fac4658b6309819aac57148c2c556298226057c3ee87e9025a05142d185a70b6246ac8d296278306589626b85e8ac47023c04a8dcb2c4306cc823561f8206372c07e8e85011e042c8d481b12c32411c3e0811903f61fc40cd5619839258648d6561d81e6141c057561b84420562b0cc1c50362372c82380f30a12585e04880ae8d031a048d655c38976119428295c308fe14ec29f853d10fa3a148d787c501fa089406e949d011a372c07980aeab871414ae156158cb65612b09c4bb09355846164808aac1f1a4c857560d82c60ad40a19591873e215c3f654b582be52d4ac8560b8aae3a12b04c5052a0d581e07385070a825282b02c4d70115580e29d855b1d0a580604780e7019d57fe26d855b02021642afec689235957ee26884acabf314ec2ab91a708ca57de2e1849aabeb0b0c95d55f3823a055aa6bc04d29ad57c600c80210115576e00b801f011553c611695daa9874dbca6140118022002428594f1015d57be28580aeabdb01240f3932aabd7136c085858aabd326a447286b8abcf136c2c855e589b6154c2e684acabc714ac24355e183e655c2aefc7390d8157760b394ba8137026c04e8704abb7173c16955d989b605e42e785e8abaf136424455d586560332aa6c2b72a99574e4028250aba314fc06755cf83f6520aa7cc03929f1573623286b30939572e1179354ab93023c28380b085a705e416955c7807e040c04545518aa2157438255c58232142c04894a3033601843fa87c7015d570e25c8465093611fcae0c87b110d561639d878c8acb159c27785652b0a538248cc3cb07e624629bdc65b260d3256ae0937b0c42188c64a55c18c2e4deaadfc1152b7b169ca8355bb8b4a1f6409655b98b7a0512adbc11506e604aa9a7c07f269d56d602584bf0d66) (ReplayFast.packedGroup 6 0x52c01684b70d0246ac26f84d109ae46c48d391a508ca07240e29619235a372c3e2850910fa509c2404681896e020c18d91a9029604747ec8049023e411cb198027005e059434091a7099a469401e87f329a616c42dd91af27022fe43da54d3823a3f640b28111296705143f38bf9a6de58623f9c1e503fe07ecb1c4681829604747ec8165096e020c18d91a9023e411c0888027005a16f43f991a509b246c434088850fca56e40f281fb1d0a535c06e853b09411fce08e8fd90b7a059425b80830222009c2328681110a1f94b28849a8d031f04b0c431b829605ec08e8fd900420064b2a810b296646ac04591a5096e137426791b1234e16f4232831b10f205342d081c923590c6e01688852c69053601694270905052eb1981110042006479e87f3236259cc5fc91ab0996534c0a6814b02ea0c6c8d4810b2966022c8d284cf0b4a598c8d3431ba9a6052c0ba8bf923563cf418d85a5234a1a040268047234e3a1426680fd2be11a0679e94d30242411c0a58bf923560c6c0a687f32362132cb3980392c6600bc3da936f0d02020c08195c31b96582e28096168d033cf4088802729a60484823814b17f246ac18d85a5234a168c8d696730fe646c42659633029a00e43dd87df02561ed49b787ab0f9a05d40108019005a022c0e684cd1b96469c04880ad05c609ec891837323321a0469f8e852b77087406d4d3f84025742340d2b712150c6ea69814b02ea05343f991b117f246ac26596731e7a58cc0888021003253e4096804d008e001400387df234e3a143e3887f01fa022c26691a52c3a599c23f414b97f246ac857964129a604840ec8f3d29a605343f991b117f246ac26596732c66044401380210032041c18d91a50b4a53e40268047234e3a1426785570116052c06e431b9e7a58cc088802f09aa148cae194f9009a011caae960b234d0536a698bf923563cf4017814d0b4a168c8d291ad0d0242bc07b80ef2352372c26a831a8d0305d4a5981cd2ca5129607b80e901de46a47428d3f1b9505360a691a701ca534c3f991b117f246ac26596731e7a04440108019094a022c0ba90af01ee03a407788bd23523a146e585b71a7e46ba252cbf9235612948d480f701e642bc3408dca894b021c0a691a70fe646c45fc91ab099659cc79e8111005a13548d284652b7622142529635a9ae127a252c0271e7a59cc5fc91ab0fe646c426594d30242411c0a691a708ca12946e585b7235e34fc74280e92adb58d48574d3f846e55b2252c0e501de039ca5d90af1d0a1f6410e80dd110a14ec2ad849b0b6e46ba0a6c0e529a6009cb35814d02a257c426784a52352037469f566f8b4a168c8d291ad099a09ac18d851f2ca7594c6e5566b97f246ac017966b215e1a3c07491a91d0a133c2ab84acacd700bca699637235e03945fc91ab02ea57c42678675235158de2e99380a9a71fcc8d88bf92356132cb398f3d2c6604440178fd90092534c8d285a529f258dc2d885bb0b7a46bc8d39381a702133c8d480f701e603b48578dcb1d0a593e2b08225293958de26588bca9a73f643f991b117f246ac26596731e7a0444b1b94d3215e593c096868f0fb246a43f29621122d593eb2784d52c81593e2d191ad005e570c28f9640ac6f0124b198111005e16c42dd85bd235e469c26693810bc253e2a69d4d3234e13340178488ac13147c8d654d39fb201243f991b117f246ac26596731e7a58cc088802f2c12534c3f387e50fb604b42d191ad039a372ca7e91a909aa147cae1560f911e01b2b04c02d05323f648ac92792cd60e1c95b83a6a9af1aa43599608a84f1a84b1b5381895a154cad491a91a7f03b47424bf98fe646c4a6b91a909924e0485780f717f2469c26885df2ce63cf401c9633005e583c256853b1a7e3f6409090472c9e3a1402395c5284e520a69fc0f7234e00e4b198111005e34fc69e80490f561eeca7c87e50fbe04ac33e91af2b523a14ae28145028616543b185c506c24fc2b07c5cd2c1d593e85785612c1f19f48d754d797f2469c01394d729a30404a6854d79e7a4e048578bf9234e00bc26896730fe646c401c96330222008400c8e85008e571407494d7011605e40c28fd92332179c256853b2a0e4694262932b0f561eec3f287df02860e4c0955507890e140429194a11b95535ea6b8fd9020e372c04780e92b8a00bcaf291af09a20444a83853b095a16c4af087e726de02bc2808588aa0f033c3e887e9253a16c448b54d780fe59d25fcd381215e59cc3f991b11e7a00e4b19960f2352136c5fc8fd9024205e482395f101ca0404a6b8e850fa25714a4185432bb246ba5fcc0271e7a4e04857960f2352136cb3981110042006401696212a0e0394077964f01d2022c6e581431d0a06143f391990fb604ac1b9912317f209ec17e85512af5541e9c090af2c1e46a4b108f3d0fe646c425f804d2ce600e4b199506ac43079401381f32b8a46bc742855b02020372b07d3812c1d541e3d587e50222050c02696330fe646c425f96731e7a00e43dd87df270242bc088812b2656108c1c993b923314e06b3987f323623cf401c9633004200640c19655235213249c08fd9009259e48d39621235e59eca8395c70116372c07280fd29fa3a143e6853f011e573c0679047040e468c12c81a50839541e08884d7234a59f40798dcb2cde541ab3ec4c90072)) (q (ReplayFast.packedGroup 6 0x6742f481e5208e05143f387eb26de1f4c3f68247044a17742ab95e6848f411c0f28e85048e025432e95eb0a02535c6e581cd0a4602cc8d654d781ce02ba3f6c1e50446089c74291af012a528c2f891ad039a372c07380af019e1404b18414980060aec8ac82c12246097c16491b102460224b19802f070e05243f6882105265404a8886a9234e55cc74241498222051c0a4815f03fa534e79e811f208d048e8d481232967058c0b296709337000c040802703ca07ecb16412382463cf409990af0222266ca5942fd85fa1c124cdc11f1336411aa58c01304e9525629e96128d131f7c095412380720124b19802f02461a240a587bb234a1324aeb91b08d1303b474280f31b9604cc8578689044a46bc33796648247000c04080270fd6245c0f2812301da59824cdc1e50006020401381fb2cc1048e48b8125007204cc8578049026e58cc01781230fe61ee43e2899b1d0a2fe60db91ad0366372c284808f015d266e0f28689800602040a6c02701b504ce0248003010258cc01781610266411c08f8f3d007205348d480f70fe61eec3f5891703e257148d195cb1d0905360999047023e3cf408896212ae20534a6e80028d0313143dd414d82c21fac44596210072012400180892c6600bc29d814d1d0a03a4a8387bb234a130c262831ba3561d948d8414d8ab6155c8d791a7029a469425c899a829b000c044802f090e147c33991ac8267058408881e72ae21fac44581331d0a05348d4868100ca1a2429d855b0aae266c8d791a7234a126c18d800d296246b2344c0ef0d12372a4cdc55b2bf246ba344c003010202242c585270d1646b2340c14d235201240b0811103ce55c43f581331d0a1f9c9b780032c661a048d2803d0f7612e48d3855729b91a06001808101120c6c8d68673235e156c2c585010a4658f218dc003011200bcace414d8092058408881e72ae21fac3f3936f00060224b19802f01ee1a248d6814b234a578c6e5960b090d052e01e84c10f7504ce07494950a76025408881e72ae21fac3e987e710f64dbc0b08049000602040449633005e528c5fc91af0266469c25685cd23561a3cad08685235246948d6851f0b1504ce04a808101124ce48d4858b0a0202bc6e585230a4e46948d684650972184c23f4003ac660444017814b023e04748238fd900920c6c85781e702c2000c8d4814d1d0a03a404a813323561a040838dcb006e266c8d394d32ae2528c3f387eb26de1eec05784b90c2a4694acf91aca9a716c494e499b863642bc0a5811f208e000c8d48133235605fc4cd814d1d0a04747ec802f2bca46bca5e8bf9812a03a40b081e7292a18bca51413393360c6c857814d1d0a03a400191a9029604747ec8161023e411c0f380492c6604440178133234e1a148d6959f234a00f426195a10f561fac3e68bf882670c6c857814d1d0a03a400191a9029604747ec8161023e411c0f380492c660444adc84bd0fd61eecad08037234a372c083813293370c6c857814d1d0a03a400191a9029604747ec8161023e411c0f380492c66044426784db09aa469c8d591a52b7256843f5414d800646a40a581010266469434091ab0986266c6e594d30fce21eca6b91a708ca592c26e81d3236246b42d0814ca9af133cb2554d38296000c8d481010d0246ac08e8fd9063642bc0b0811f208e079c088802f028a56e42d885bb234e46bc26795a89337052c00191a90d0246ac09991a5023a3f6418d90af02c2047c82381e7009258cc088802f01de56843f581452b7216c4b2191a68d03008400c817f09b6022a099c0032352052c26a81332be1000e18d90af029604747ec811f208e58cc088802f0fe61a046e594d3007a469400180fb2cba008400c817f2c09000ea698003133646c4017814b0fe60c6c85780f7023a3f6408f904703ce00b474295c7234e4ce429f87d110e6535c24e55c7a9a600f48d2802f099a121ca69803d234a0444b19814b023e411c08e8fd9063642bc01787f30d02372c29595fca9a700bc0a587f3063642bc07b811d1fb2058408f904703ce0124b1981110f561f343f281450b62534c8d395c71d0a520c29d84ad09a25972ae3c14b023a3f6418d90af02c2012401787f301ee58cc3d594d3234e044408f90470d02372c010801901f6571c8d5817f2ba3134404555c7863658a2a69c14b023a3f64088831b215e058408f904703ce1f940a281430f9a22144cd91b12c6600bc3f986811b9603dc0108019005a56e4a6b85c3235646bc0bf93391d0a03ec04584d7234a119424e853b293a08ec8d183872c8d4ce604a95d0933700bc0a587f3063642bc07b811d1fb2058408f904703ce0124b19811126721eac3f2899b234e56e4b2d5339805e00f4b26499b89a60444b19814b023e411c08e8fd9063642bc01787f30d02372c07b816103ce008401687cd0fca050c0a285b12c8a12b493c853b259e573c07d8e848fe712dca694681812200dc07b816103ce01243d587b5265619f43f287f126de050c0a2819b0332560c057859926721fe44cd431b82960084017817b063646a434095f12b8e372c3f994d38982509e24491a48fe7047c8238091006e1fca5fcd483028a14ec2d884ac8fe7047c823811d1fb203f474281fb01ca0124b1981c92c32587c8d687c50f8217c43dc87cd235e0594ae891ab2cee469a340c31b2352) (q (ReplayFast.packedGroup 6 0xa4406886a90a7612ba9b3c54103ee52829adc4b72a9d46b610180cea34f042c0f151a588d6567a8d1c1010b154566021851f02163fdc26284b9200657d47fc4dcb8e2e139c30e850e97f305d49b34bd186ca0e3c9ad83ae917f03fc493484f89ca143a3f9c4cf095d178e3948332896303f497044a58ca2181a18dc6530c0d04be32c878a81ab044ca5a40b38982119429e95f68027057ca644003816646ac00985b11336000a059c01301aa178405940d5897a03548d340b380262fe40598fd9023a3cf400180852c66044409791a7009a16dc8d794f9094a55b2097cbf901663f6408e8f3d2c660444097831b1d0a011ca7c431b805e000c04480130b6212b42ab95a9235219d48d7412f805e02cc7ec96370cee46ba009cbf901663f6408e8f3d0006044400991a701aa0c6c8d882c305921d94891919923560dcc25885e3025d12c6001831b23620af48ac804b0026469c3b291ab01aa2fe40598fd9023a3cf401c8121208e0224b19802f2cde59b4ae187b51b96140423cd36f2c2d0c6e00991a701aa2fe40598fd9023a3cf401c8121208e000c0449633022200bc18d91ab08f2469425882b722b2012c45e966f2b86168c3da8501235a4dbcb1f44b188f2469418d91ab0026469c06a8bf901663f6408e8f3d007204848238003011258cc0179123096259bcae185a30a0246b42958dcb2c2e1f143ee87b92b6e012c8cc82bb22b112c618d91ab0026469c06a8bf901663f6408e88bf1e7911e60598fd9063646ac08e8f3d0b4a004c8d380d517f222fa18dc6c70026469c0598fd9023a3cf40018089005e1da42e89199095a12c439c86c111920adc8d291230d420dcc5e840d581663f640018085011203548d884cb2cb246aa06ac02f01663f643f991a900ca2fe408e8f3d0242411c00180812c66044401382bd05860b248ac912323320dcc3b291ab29a604bc3ef87c7102a1e54ad282e308f2585c2618dcb234a148c05f4013802612f425f831a802702cc7ec811d1e7a000c00991590576466415b912317f204848238089005e56dc3ec8885109e46bc06a849b08ca509a06ac0030102009c29d85431d0a035406e484f81663f6408e8f3d17f2000c0099159056e448c15d91990242411cadb80b31fb2047479e80392c6601345fc87df0f76129485782210fc2215c001801322b20aec8cc82b722460dcc0428081109d004e0098e85004e000c04080db01ab02cc7ec823702a208748d790af0006021404485e90cf246aa009c0b31fb20484823809529660794a6080e9215e088410f91af2346150c195938101aa004ca8754c183ca02cc7ec8121208e02540268bf9023a3cf401c96330f721f44a4195d50a86468c11c91aea96702cc7ec80030102009ca59853b29ea150c8d491af17f202cc7ec811d1e7a04840018081011204442c594070cca173c8d594d3117952ce0598fd90242411c04a804d17f2047479e803900060214040963302224e04009825f0936448c443888d110a21cc16087db10ae1eac3e8919901d203b485791a9025a534c8d595d904b646bc2118203073e0a2406a5381809a2fe40598fd9023a3cf401c8121208e000cb1993810942126c35984652362469416182c9224646641b994b30f761f7cadb54b397f202cc7ec811d1e7a000c04096330222009c07680e72352372c29180bf02560b8ca60538181663f640909047012a01345fc811d1e7a00e400180892c6604440178887110a1e8c3d5846501da039c8d291a91b964ade291848697f302cc7ec811d2ce502cea5980b29337021404485e88247559c36940b3816616c40018089010a048c2f491aa848f12b4aef84b0824702cc2d8804900060224b19802f0bbe16f42dd91a7235e12b49c095a90a76154c74291a9098e048c823811f1e7a00e43dc87c50fa2091c067808f1b9606cc9e14247ab8a2fe485741498a1204ce04794d6824702cc2dd91af0b7a469c0178003011216c425685532352131cad48e850a764e0402481372c6604440fd94830fa21fa43dc81430076448c16082b724f102ce0018133215e02cc8d58247233205248d192b70246266c79e533581ce372a4cdc081266a089c0e491af0cda46b2091c247233202cc8d581650246534c00182c92362132c45f4247816646ac0b28123026642bc00180810112044401382471e7a047c0e481c5208e46b46e5809113360514a5187e70fd617c49b787d3235e580c2c5850129ae3a1411280dc933707ec0ff899b1d0a156c8d74247816646ac0b281230222534c09687d90fca091aa69c003011200bc2d285a32b8658248d24247848e0e4405991ab02ca04cc8578137000602140409633022205140a381e524f20adc8918373109f58bc1d04247872202cc8d58165026642bc09b80030222213c42887e50fb6051c93c82b722461a0c8d681c9036e3cf4adb9046816758cc08887692332058c12384232a023a1405983a1109e21443f287db028a04ac0fd94d28167000c09b87692a0e49e415b9123026642bca808e852c4646640b1811106e63cf408f81c9208e46b40fd94a3028a17c4ad987eb235e1f4c0595507848e108c3b4919902c658cc0889591028d54061238133215e048c09b8003010a0204044802704aa17a406e87ed8ab6155c2ee42478ed246640b18133215e048c09b8003010a0204044811104b6) (ReplayFast.packedGroup 6 0xff4a245697822a04aaa29d45302855a5601c803d0b595a4e2ba8b9aad0b1a64b42569190421ea2467c1932c8e1fe4467568f8aea213ab46c5a5221153de05e94f7264521de2d488af10ed5a2e3fc83b290e3186443856898dea0ed2b14c4890a59209e4139628a6b74d6cb2356878dde2452b42c75f12294c1619893050d6d5a0e40b87a8ad031cdc360567f823e04d2b3ed395289159ee3ba88c5119624549a086f1076d59e626b8486ac8f1864b23567789d217f2b3ad1131cd208247dd56738df61c0c18c566facde29ec1f98a4cace300bc0d743cd94f60f3451e566f87ea0ff45a256438c32590ab36d0bb1d2207bc7f0566b820a02fab33d667279959a685e902b03fe3ea2b33d30d1061599638d88f8acc73ed41048e62acc339647d6820921b55976560834514993fc67328fb70412443a756cead200207dc7124ead83e607bc7564e9f9d3e433c7d582091cad3a7e74f8ff103ee388ab2dcee11e3e082470456599b6635941048d8aacaf165c32384e90bfd59563238838aca707dc7105651a3b207cc7f05541aa820f12b26cabd14e20a34526564b8d321d841468846ac8711f4b2196478b2e139c2fe5645901a235ab21d5270d4d590637c86ff0a5d58fe26b8488ac7b3aac86c81ef1ffd58e60f390ba8247132409156378dfe183ab1ac6c91a294f86380870327c105560bc8154ac673a542a191ccac63165c2fe562f80a2013c122562da5ae17721fdd62d07f20fec526562d94e20ff459f56298e1e0bc2b11c7730b2e26a2b10d33f0d71587e8eb8f450b4a4702b0ec2d106ca0a341c583312c3320d44255613823a0552b05c4fb2aa2182227dc4fb0c0d582627980bd2c0b1c7429b52cb89e64b2a9d5c28d275657b2b01c3d7067a57f616693bcabf3134c25654998e3a5514a4c8316a21b139c30e910cabef068c30755998e121b24acc95ed8d924eb2a8dc36307a2546aaf4c39108b1578e34c95e8abab0584af654e9820e53a2ae6c1672cad572611d80e0917b05ac45e55b5855256d2ae3c4cf0b210e660b4839881a3039c068536781de4d9a69fc0ed1a7d544e3b09512ab8b13542c553d3810e4f4aa80c3652a01570e39b9546a2b312f48ac551189aa54425fcc05117f156de0b495b6a67303b499c55b9898a5732ad9c1652b7156a607695c8ab170a8cac555a382ce04b2a50c0e7294115b625e856caa1b0594a864273855a09ca1adc79306b5030e31580c2a88718f4a2148098d3620223dfc69d0f7d098634e82608f7b1a743de44698d3611a2a7dc4dd29f54e062699380ab430b0c13e559d89b2121aac8c2bd2c891e561518794aaf708c4ad1557382fa04d2490c72d124152e626794b8a94b039ca52548581da5212a2dc0f928b5515e3859456a8c31c2ca30491782be245a47ac77511e9028607f80a0aa0f03ecabd53f7899a4fda236c4cf08d954061678403075d3a7e0f781f31d3d50ae323942aa99313cc313860aa6b71fe41da5357858a4d5a94cc2bf04f5211e4d48847071546b62678553096545662db853d09353fe60448087053200b40ab4d8f81121aee041835c8d1303fc06f80a12795176e32e85da88ff04042ad823125c111de08a816b2531001e01e887d0f72001c23f446381fe4d5202cc46326b63fdc262900309863ff402c8f9509723fe425b8477036e3eb4a8085cd0c0612cc33286630d7608cc3c44477a6b63fdc2608ffb08c612dc7ff85910216541a231d35b1fee12e47fc84c11ff6154c80084630cfe3eb2231d35b1fee13047fd84b91ff2154c80080591f2a19c40db8ffe81a3142ca504059a6b63fdc25c8ff909823fec25b80591dd6034495e900108c60724a6444639f5a12dc9ad8ff709823fec25c8ff901a24af4a8040d1a6b63fdc2618ffd09723fe406885cd253903469ad8ff709823fec08595011f59016602c811526b63fdc2608ffb00d20194086810b020e04047ec8fad1b1e38940f496571006017e220825080b34d6c7fb84c11ff6019425b80591f5a017c3ec87df0f9a1f1c068858b0a02585c3458d8f0a4e3ffa068d35b1fee12e47fc84c11ff601942ab91ad012a389202fc0591f5a4d6c7fb84c11ff612dcaee85a71ffe017ca768d8e80bf4d6c7fb811500d212e47fc84c11ff6019425b809108ee1f3cac84059a6b63fdc2618ffd09723fe42608ffb096e060cace8fff00b238942ab95730b161f7c8ac805f1f7d01669ad8ff709863ff40c184b91ff20154262900309823fec03284b7012a016404596690086363c7df805f0fb21f7c3e687c7235a02bc280858a80bf4d6c7fb84c31ffa131480180692b6e1dac7f34059822a4d6c7fb84b91ff21314801806905860b2415e82c71f7e3f9c7e48fd906e6097c344809500be016440f87d30f4e118c068559da6b63fdc08a84b91ff213047fd806900ca12dc2d3812d0fb21f7c3e695731c4a0254ac8d1ad0b2155ce3e3935b1fee12e47fc84c11ff6019425b85570b161404b0b957b1b1d4d6e9ad8ff9097e400c25e87651ff955b62ad8490aa9f07a4acd5511808a041c291808b004a121aa83c68b1f59540633f9000a9eb078ca6bc17f0269534e21f83a0a99319c47ff54c18a4609aa8d6c53b0aa6155c80091ad1c494a9616392a4a96b029c0528704a96704341638358a84f042c2c953818d76155425740d180ca01ac25b8321012a))))) (q (q (q (ReplayFast.packedGroup 6 0xcdca158709054a15dc41f47f7832613a495687f7261a4a24bcdc5ff0eae4c3a109c8cb0ffe084ab4ec0cb2d3a191cbcd44d389a612ba958c6972561213e38993310c3e213abdcc52f03ae14cabdbc835260112c610b84b0af6b18f466057b385e603c41765741ae823262958c7152561548e91d81f51db1213ea91884ea9031784a40431b89e6189c18d57b18c8e5eba94dc47d25355a9616896a4af5f21bc30d9258acf759ec2ff57218ec65c82bd6c75d0f055eae43087af0c265152a39c59528e55ea60d19406af4f165c23e86190b5951ce2f085a891f31dc439884e511f2217c49c9473075d58b640a8854ac4358b42ea45cbac42172abd2c77106ca4a7c97b57a383124a52a19c63328655e5e2ca85e10b8d248e364892292431b2449045c78eea0d940a087630b8d24ce0a08932acab5e5cb2a57a1821a163296cc16725b112a62549546af3f11f499887431b955e761ac845e825f106409757578e52032ca3c85792ead5e6e463889f283d16be01c803d0b5d5e662bc96b72f2f0a2ca15579589b6554abc9c0fd01b55e46526834114794b9e043808525cd5e3e2b984e527e9518e41c88c7112a139c23e871328c64f5aab3d5670da95e3641c952711a15e2e3139290af13048404f81aeac231374b0857878cc24c1aa4dc5730c6a14ec28085e10c3e49c4935929d2ed131460d1949a989f31443cb8c4eaf0b0d844d457838cbe1e1abc0c7390d824b1cbbfc2b92efb099c14c454b913e152a9aec2a326b9003e3f4881d001d5dee04780cca4731a4491c5779820a0d7a09fc13f27595dde3b992a10b323a3a3fac7a70fea0662b97c49507ba09c4b97892aaeeb06ac94753b38b3219049d95773822653e2bb8c4e711f1533615194ccad5b1314b564d3f812a34faa05c62728155aee20a96baa8971c54a25539d8e2a512c138939caedf2dcc5c1849916c55b6eb6d80ff04895db6389884eae470d94b9193a0aed7038c768532da68a21820cdc1150122059c0cd932d25a95da626d858a8dbf165c30d92a30efa1b7c3718915118a49fabb3c2d12cfa4e82bb2c3d116510ede20083b6aec70d9420081e7076d5d863108c62aebf0ffc525484f88fa213a94dc4e52535213e2b9884eaebb187c6594b3787fe2cdabadc4e511cd5d6639b86c12d7e0a0c24683372eaf15249a28836aeab1ec419b575388325b4a9d0c3652741529e08994a6aea30b441d7574f8c623402b41c579195d54ae2b9952aab4b00ecb4195a4ae9b012c024838eae970d045bf57498dfe14daba3c775059e1c3c47c4c8d8af215f46464bb98afa2ee2ba2c141162d5d0e558814119d15d062ba8cb6a99b097ca66827685eb0bd41828704ae7f4b6c230573d823e535aa67c699299e4eb2b9dd33f275921de34b847d10ed05460ce8151048151e61a09478ae7302e427a8534adcf5b9cb67573786ca0edab95c0212e555cd61d7933b0ef95c863219720ae6749f4a03573185b25682b97c84306ed5b6631396d8ae5b1be4a70853709aa1642b95c07102695ca60d59428ae4f01fc1ac572580a2013c11e5723851a2174424838aa54724ac492891526424a8ab10d621116d4dce47a937327595bb60d196ecaa5b068ca96556faade0edab32c4e52cc954b6255952d2b5a1772b90c40106ca1dd42cb81932e3a17fcb8fc6f50dde4a7c48f571d88020d940c9967aae371c241a0944b27334e649de571986c60dea46ec271289623741bd557586c60b3c13883b52aea0deab8bc915118a17da9ddc5ab277617dab89c58f11ad5a1e0c9877528de59ec42e96870bfd24461ea89111cbd49ee0c9861b24f621849a087af12625c4ab52c4e92d495c563c4878b0e761992b89c77d0dc658c2b88d291036e4a3ab87c701062d5c36313953c89fb541c12141a9835213f430756bb87ce5aeab85c36305a20ed2252c4f309495c2696081d8ac13189cb045707880a032c75a570583264abca1c57038e1223e2b80c58f28d55bfe07e80dcadfb0424b7dc2b906b15be6167840506825122a1cc40528715bde0d593e8adeb068cb7556efadde5bceb6781a32dcd5bc6b6b96cf07765b9e37f96e6addf1074b6b56ed89ee195c30556eb8ca61822488d33b12214c4634c872d26215ba630381c30c1d0ff641a83fcadcf194430756e5894a1bfcb67561382e6584ab71c4ab0e72551ab70d0b11fb607bc743547b867a51ea989c6990e5e0a3498948cf87ea233ab6fc7af10711ae614686b88c8b19149e656dda61a4a8ab6dc2450482027c06f40b1811e039c05856d9817a077ab6bc6510f155b5632a9306ada7197c3c556d183421992b67c6510f0d5b3632c96cb83465322b64c7f928a9439e75b900b03de439ab63c4ef0a655b16274819307ea191c93b54538226057ca2953dda7ba0512ac2c6612b095b0eb398536ad83060c12d56b78c265adab5fc7370d7d5af626b848aa5374a6c42753618f46057c9b056bb83420f02b5cc41b25055ade31793ccad6b1b1ca3a53d78b2e4f5ab59c4992bc55ac6312861b194d5a8e1b296a2ad5f1654b4256a38b2a5a8a2dcc5b912295ab63508480ad57186ca2a56318c3658c2b54c0bd06ad5a9e0658336ad4b1cd447c56a38ec624a2b50c05300aa1b1240fc70306290a3e147881f0fd55a7e30d969d8c8e4f32b4dca3b067a292ab4cc0cb1d3159de2cb967687fb) (ReplayFast.packedGroup 6 0x286a4b6c79912d9618e4c5986330ca61a41f7986b137e106420b894d133226b4a1d83d3302a5b544fb586b8f2e6192c34c73b0f11619e0fa82071f516196c31873b138a1e24ac2895312fe262c1f78417133e26cc1b093072daa4dec31589fb13e216643b19686b0c71e6c3ce8a14931f0dcc844498b93161e5c4c74011802253e2c30d8610d1a1a4478c58619eee1a4c78d585f85325a02198c2d10661261e4b689b9130e2564b8d89bea5df01dc021807b05c60d04138835922554906b6292ef2d6d3b0614692fc9d7b490475f8ec10a7a3af2c2ec7910f26285297cc4e925f25ada6edc37506e6376aaa2c077007e010c03d871d05b60c54aa283e506b9140e1ee871711ae238444188fb105a24ac17985030929616e1b09854b0b311f431297a4b0af3c7c7bd868f1f01604e20183d530255e9624a938d25092e6e0248b9aaab31d74bd24a23aab24a1250dca1b1445615634b8914a7e316649f8942ca21b1c5c8865853840607ec7dc58519cce07fc70d584f8a0e04ca845d08b06ea4302762d0311d8a3ebaa98c6392a6161360e1928ead1b43ccb468f1c94371e5c50d4ef586fe3bd206cc0d92221612e2c88538b09305b47aa5847a06e169477e58458c2622d24aec7110e322572c08c7193021610e04780e729525deac20c69711f620949de583f83464c2a9ccd44b07a24e62a5ec46500da223ca5e849aa9631a84a5896acadf703fcb7d55058202133ca8255ab8202133c2ab95ab095d60f613994ada95a56daabbc32106955496100959a829703b40a554cf83ce0584abb52478ec2533a921c7132a49490692092470a7e490a920c5430a824902b06c3832c1960ee2279348b073019403188cd0da560d60308065306a0512c1bc46509350a3e1478142b06b1fac445849ab06703fcae5447988f21ed2c18c11529f160be3e180b485930b24997582d85924b3ac15c22501b520ee15282e9064220eac14c4d502161642a53c15f294d5dce1138788abe7087c87c54a382ea048410a81529737057cbb947d590421f522f8c5f10b86528a56bcb9b178e0f5456b54a9a95202b2669ccd319ba184c67f55bb82e657ca04bc0972b75609e04880f10159609626e86dcb0472014429982182d2597e156965eb03f1e445c3581b822a606ac0ec04b05521ed29e4c1132791606e0b3812ab0331e5c60e58178e161c446865815832618cc30b9424b0270d94c08c2cf2e69603e074980d819a1f344008250aecb4e1462b976517d1602e62b879718a958763b0872f07fe5872c04cb892fd71e5c5c5562d810e02241d353cfa79e5facb1657fd9a1a5ff45f34b37966e2e92c03cc1d172a0f4c5f757eb8f365faab89d44b2e26546aa36d36f28d94e169c283dd07aa2e92c02c081010a096a2fdc4e90bf55fee08497fab00718843118c9ab00318546825635ac6a343abffc34117150e661b98398994f185c3118ca6aff30d8c1e98376ac5b1e5c644479581065fe21cec39d2c5a1e52bfec271164d5fee10f825aaff3020436e57f786e20dcc89d571b859a5c6abfad7f50d261a4493257f5a2121a3488157f181de4d660b38250a12b136c9ac4b4da12a42ec1738db095fb2d341a08afcafd71e7468b576d867a0d244bd55e989ee57a2b50c9b50f2e26c245cc7372d4117162cc88e511d64c3445c93b30d061712afac0432be9371e6e38ddf2c6f0aec14c5319ac6e5facbb693191a2e18dc67953199a2e5fc427b93192fe718fc56057f18c763322bf7c05100aa1772bf6c9d713aa00cabb6d6372fd61e44315879b2eda321a9efd3df019d5faeb1b8c552fcf1e446295637afce58dc20d8c532fce58dc20d84190f363092b1bd63714f218e431e8c3d26f630c2bf4ca7f0f362b02b1bc1ab0c5658dc3c357e78c561e2abf2c5090a825282bf1c65d04815f861c18292a8b30474a2c55d180aa5742984c73506ca0fc43b1828d25fa239447692890f6221349d0930926015f7e1f39328afbb1a34918576d83560f9caa056c58c3e5db2b42c61f10ed586629d86350ae616249335603a666586419b493386ca24ca97bc22b2b591fde9f18ed08f67484c7b285a5243d0fde49a9289126e210c49c882b271e1c54167836307a2546c138944b25ee0bb41bb97b306f60fdc35384c5056621622ffc9190f66580a19ac5992d090cbe19a86ed065d0ff61c9884687eb0fd432387f709d20b440c996c50bfe10d41fe88c686631cbc19857db858a0d62becd47f08bd57a639d856e87170ffc1b2930127420e2c19c83c92bd15f5e1b19734a5fb1d7c97e475b8eb61e0ab91c7612e455f562cb89148bf7191c2fd57038d2e5c0a494c7530e9a1d54494558588325612be9c92d271e512a9cac7130c3a1df2198c3ff27420a349ca8330afa31944b8657cf83d23a5abe6ceeb03de383abe5cfd903de3a12be4ce9703de3f9abe3c28d1b854bf639692fcaf8b0684a144e81851a3a0299dd33b076948467b185a724215f0e9a58d10af8318b431a8cbeaf7f197c59e531b8cbe4c6a9aec04b26b95eee3ba97baad871c74b6157bd8b32064c2ff4213842617fabddc647032613a4b52885f118e5e6ebdd946e8aef101431e8577049e1fdabadc6970e265d6c27c4577880a064c27487f70aee217c463979aaf771d5c2ff45778496032c39a84e9080a0b443ba8697106a227cb5292b12892)) (q (ReplayFast.packedGroup 6 0x5fea4eac64f2a59272e321942c93930ffcb9149c587a255d24dfc7132c850f6e0af83da93770454aca483d830220f2214c101085126e625c9836936f19442eb49b381d2553a4d6c6552bd1269e073977a934b1944bf749a3880a5a1a4cfc25f2b49266637f972c93171dcc95149878dfa4f824bdc723275525c626e92bc92db1c34b474961802e137c163936c87b7044c09540cf8412057c08985c3019e55e21e6c3db079a2a021edc961079e0f6c516496194e60f54517495f83d238c24aec95d0c2e184c4f2495d93be18844fe49598f2e289a4a9c1f5040e3eca4a6c68b0d0e44124a0c8392a4e4cc2470c25f307923762e79422907b115c9a44563a59a158c45f482d8c7618bc5594703802e584235ac04b2d220a4223cc03708f11a060f38144893705a4c1192d4819f1f4c44580cf001a126a2c6c4650972120a286c03701e61eda281c2c1298a55ca27ac03701ce1eaa214c55701b90f969148eb70a7e48c21a6c0ef2c2d0c9601c80371af10a2e191832122f90a1e7488e7f063e3ada03dc70f059a0d04176401199b609c438a86970eea0d8c16783d10022512c9cc88dd273a5c4c03d88d711c205a4158858f105a0ed4bd982f329761f7c41e87c72c2e339428183250e7e0d3203ed497180d00461e882cf06c6336c138871513d23394143849505165fe41bd807d056a05a41da885f271e20ac94297b305e61314008428b8e2a0f441678271108a20ac176874519c501f638a8ce513d20f44167836304e2279cbfc837b056a05a408a812d0fbe1f8442b807d10be4e3c41592852f661a0203ec3d12a3610a403e839e850f0f44167836304e21c54496892b124a4e3c41588430b1e4a1417697b32ff20dec1da84c5056205a4c18407da7422db203dc3d1059e4e649ce84252e2501de11593ea808b05940a2404386220c5c132827c8083005c028938a807f03b429f80d2806b186c92c9630803b50ac1459656803700ac27a97392ac614da00cc6f90e020c6200bc01b00f6286c02286c7002e285450286c930be283a00bc0350082005c4db87991391005e01a803f002e257c3cc8958802f00d4143898b07ba00fc02286c712ba1dbc03d80351436006c00b801913721b24c2f89ba80331dbc01f895d13160f743cc8017859a01dc03d803506ba286c00b986301be262c00c801b003a010cbf689bf14021cd4bb68271308239ac27480cb13ee5b344a64045806a01044c583e5008a27244df803f12be4e6c5004045806a01044c58045138a26dc01f895907ba261a022c3e50082262c3cc89cb007e25849cd8a04807f01dc03d803506ba618c01f8043008a01f438e83150e061644299428792da25ea03cce9523760cac8b24035808201e401a897080f301e41434035806a286cc31858c850f618c03e801d143600d49a584af003601ec14d850d0082005c03b80df131627644e58a0f140a1b7436492ef12c255144d9828712a65b4c4f88499230e3b2c195922c850f032c2028eba80f31e5c28640358a1a0a1c2868041006a1e5c4e5403580f201dc03e98630b22286c20b84190a1a00fc01a80450a725b3c3cb894113b2254c4d989fb0aee281203cc07d30c6286c35a8079003210640a9841707de143400d801d095a570cc31807d003a12bc4c583611332313c4f08a0f13d61dd4a3885950ec62174c2a89fe9333005c03b986301be26644ec895313e2032c24c81411c55266614687610e52262c1b098630ede25fc4d189a5134e1654b59497f87a651c4198885f0e8a5cea35ac50d0f2e267a2c6c077007e011403e984b0f11143650a8a010e22262cc31897b0082272450d8077007e011403e85910a5a14e430887892a720fbc9be89ac80830104c3189d50f2e2762020c04107cb25ec143c79712fd010614386b507ca01dc03d828706b201f4c3185010b1a286c00b80df1316007402282cd167a12bc75e850d13da032c020899923a6150c8e349ed807e010c6b88e7105ce3a32286c71b09ca262c2ba8505142a28243b783dd26221df21f2c5730c5601dc03d828706b21cd4272807d30c614042c6898b008601141f280cb00821ad416689991a8644946a09665125a46fc175807700fa618c280858d1316350c286850b30821df450249999436010c1918341067a0b9c4a689bf083244f235ac95f0f2e2582020c041007e006c0218d851b7a37441b983211b8d0f9603b807b050e0d6439a84e500fa618c280858d002e037c4c58041007e010c0228ebf1ae239c4709985d1d1a151c28682e706ea226ca268960850f1cd4272807700fa618c280858d002e037c4c58041007e010c022807b0ae60a1c68f8ebf1ae239c47098d1d30ba14341ba83731d4e3a7435a862b0a8e226c3d692810efa0b444d983e506ba2714746834514291ad650d807900f60e9c222878a850f15cc03b807d30c614042c68a1b0036007403d80cb050e1ad459e829b095e1e5c5079185133d1ad635a879712a51ad650d865f0cb21e5c4f889fb0f3a4a844e288c70832227c9a586b5141d0a1e065857300ee01f4c3185010b1a286c4c58a15129a2664315865f0cb227b44fb828707a65ae44d649999436618c00d801d00f601f459e8299133212bc5049185851a46142a1918cb0bb00fc0228ebf0a1635c250dd85d143561ae3818532b0cb1b1c3a555fd868257f2c31d85d30c6) (q (ReplayFast.packedGroup 6 0x55ababc1070b255d1e115927caa13174c0ad4dfd8e9237f27bec7491ef904c60b4950902615cee02480390f561f942f485b1122d50de48b943700255ce6280826aa2df2b143cb8ac2952f18ccbda482d905a2a5a8b2c3032cd5455e8b2915705660a948b75157a2ca455c15491a0a2cb0a9c15a82b122c95cde15482b521395cb685582a721a15c9e13192da9b4b36841538da4a25f0dc41ba912e87bf10c41b883deae47145c05f571982f248a2b8bc525016d5b7e2de95b326be1282b5cc46530695ace43483dead57165c14756a58e8a3e8ab48c7451c9d5a3e72c902f03f63eb2b45cf97206207bc7205687ad0e08040f581fd1c355a1e76281e903ce389a004c3210011558eb3b956303ce07b471940cf8a86033ab3bd6772ac66142b3bce371f16082481d56658cfe3dea6cfcda11af2362c6d28d9f02be0e0c15383730739328e111947c991f323c64b96b7194553e60b494f8acaf39c484a8ea6ac8b5dcc3c35643898211f494356318b4e2e6ab15c7d12c0151ae309946aa63f185498f454b851a192c24c854aa7cb16649f293b2ac4b0414bed41818302042c38156198b32190c2fc52eb8c365aac9758e5e8a97032c39a93332c06212c37a854a802f013c00b561188ca21cc43e94db0939582e26a94eeabd3099413d55e182d605bc0b88f10aba314fc69f87d7093955fe01c957eab4b041cac5c4d52c551f2e25c84650a7e56a424e888f0f9555e608995e0aaef16f408988bcaaeb060c2f44acd959a2bcaab1c1e930a555460429726aa9f38ec81581ef1f215516016802705c12c868a091ef06e63db2566cacd15ce272459052f1893226a445992f0aa5b04dc81c81e703de392a8a5d14b06e647ea7bdc6931ef5549e1b183651729534e2b98b0aa99f0b9c47054bda0ee1a4c81b4df99bf252ee3498daea96303fc045549b8cce61a433251f7a3ee432c34690c8a3ef1a4c34891f6a92f03f407f845ea8d718cc0c996c928d551de02982bd0115491e1b09246a8c70a04a9083a30ed95136333823308b550b611986669a3f0b3cb9b4ceb9a3e33aa511c3d11445504e349869124cd4ffe3b19776a0fb020c04483589bcf51dc614c57d0af230a26f2cde50e921d1483e4de5a0961d0c8284ceba26e0b9c6f24ab385ce379a554c74523a500465e78b15002230ea551caa30c7e18e43198cea95472a8c559862d15512a8e31b863115454ff63c980c69b7700f401d80371b754f869f0921b0cfe43529f0c67b0d26436a9e8c6c92e254e5e33f867721c93dce3638f7294470d8cb89951b0d8e217c42e876d271e210c1c88a22a1bf43ac35090de9ecf3dc43508f669e2b430c84783731e2948be9cb86910d2648ba8bdd17b0d224282546c63b0c6218fc54653c19f4207bc72653ab8d4213145694bef97de0d845d253a5a26a477c1b98f5ca73b283c462539b851a1cbc20582d106ca4f4448f52fd8ec60a3424c85c525f92c7e07180e10052020414c4b1d963e1e5c58e53998d92512a79bcd8d03de35aa35cc72f0d71237e7ae8f4b06fa3cda461c59709ce11f4468978d1186237c33a88970a1d230e23e88c311a14e4630986330bf10b761f581d8816f021ca0940a9816e0b74054538d8f2e2f9a5cfc3ff26f92b6e56d83d5173d31761b198548c4b1894636861d18b5189630d862518b92cde11c9458965b2cdc201840d16590e6608a839893ab044caca46eb93aa4a3a373c6eb0dce5c5a9c5c2cf2e8e217c1d9536da6da0d241a08b48a6db318419e8b56851f24ec31893fc801f24ec31896de801700e40b380f50f550026152800f0fa20334004800b051d4d760bf9624a6af173c1109612a687089cc1d5311823216ec34045418a82034a97fc40727fd3b1e3ae893b0f5e18c43b886130b2e17dc37586ef0f065e1449a493b92761e4c763493b8c6224ec3c9875d0f061cccc0f475b8eba305a395c72b0eb50dae34b837506d6591435352ef84d65af42ea52c9ad1659da961c34113bd4a5e94b96008137026c05f40a9833e02a295ec7732ee14aee05e9673280114ae01b803b007a00e47988d7b0a563cb24e1c9c30f2e26f2951c2c1074d484e38892a326493a3e30d92a92722397a6fbc03d1bee484a437c76f0b2e3a3c4374f7387221db2506c03b00720f4cb8c4a07940e28326fbc037007a00e46fb81d11ee54aa62cb9694a54b0dec9d282f2a5474e3492c4a078f2e281a92cc03b007a1a9a5ccd25907b20f3c5cc5259983e0f4c5d34199823207f40cc522d8706514a84ad58b06ea20543ef83da8e5b0a7414f8089006212ba2a2c75f09321cb432084e90b324bfc2a24017802e4252914c0172ba1461e00b960a97f3005c5fc5185802e4d5a75fc0172aa13af600b92a49cff005c9e04dc7802e4db26dec0172585357600b92c89a87005c95d4033802e00ca045c0170115350600b92a88427032c1094d1f85d20b946de44ff897252f2053c0a709fd347614e9419057a1db266dc6972f090a6e39b829a980f005c26d93428287058c0a14933880224ca513c5012c31286e31c9796942b18f4bab46df8ede1b7a507c7732fa928262058d5c940b0ad4a694a0181d655da4ffc119299d27ee15794b093ef1c64c0949f187a65f5a4f6c03b26b927ae2d8949a93cb1dccb5249e18c26518a4cfc04b133d052e023814a93bf0b3c9cc49d9889e) (ReplayFast.packedGroup 6 0xe648d0589ba0da48cc1018eb2ac6728b41e98a3c81a346fc8e891c71d1a474c6e8854301a14ed601c913782ce4caa6bdcd7b216d44c69da8c6aa11758cc8ee4f0ba1163c2c788836f1e253cbe79791311ec20dcc89b588d86e647e2c28c1db060e0772b49d0911e31263e787898f215943de8828e610a8643da797d13106e20dbc7974b9997320f3cb49574bae962c72848d0c906e64242c11c57d18c55a1eb438f18ae6f2f1c5f18bd90a8a2f52b38cb6316e62e0c2a28b7aa2db313c61f8c330a8a3112898d1311ea60dd48f04e79809a012c0238e789b0700a4c524c5f807200f401b8d829843317c6104007a1ea44446da8fbb21a243b40b180069c57013471550df81ca626c8d94ee1ae6e3b840b18f10977315e45dc5085aeee3b6a813c42b087647ca7f9d7971dba07e40f9900e9b5b0a8414e91569af746a4892989d2339319ec4f816102da3f5c3a38ff298bf03d4c114c21b04603e40788dac983f00e401d80371af52be60159670947f0d1457c4a2f947e0d045174bf397e6079c0f6902697e73e8c0f99084974f437c8564b49969215d45f98c6718d62ea44bf8c2096932d246318bf1183e2e9c4bf8c5e98b315e42be8c58a2d73eccc288e1a94d739a45358fba94db13bc2b44a6b840e43aa533c5cd0d89293ec4682ad056a454a4efca4f14da299c5158a6b0d92277a883c0f501d239ac74a86a11d11404680891eb200e0e0c8bc5011a0223fac1be8fcea0230dfc1c3916a9f8b404481286a11f8943561bf838722d9428e1bf83872139267e8778e611f66432481a90d5220e424487b90a3012a04641b786a108ca267ab45d5870cc2541a71bd68b1c6d629e17098a5805a06bac25d85f3096628e0f781f72035617ec2f8e60b14318543118ab0b13f05840b68feab137156c2c85899af2e393ac20cbb706922b82adac3832b693e6602498989c87390c0f78f98ad0f428c864903511c2424270cc1f71c3110c621891e1086a4672af7d0bb0cde42f2217d0b7219210bc86a4fcd80923f32a2dc0f528b53b1640182509c6f3b14b438e37040e3e2aab2c37d1f4d2bee57d945aaa073e440f68fe2a7df079c0f881f320e547160b3984095f703e457d400d9f663c6486a9091212a428a003c007238a00328e6c08f03de4b54c06880306825592006c03d0f721f1428595ef001a4fba86fcda321663ea485f90bb21be395401b8163098a626a8e2c7c52a0546f68de91c5097247328dec4c5097e46f25d9c0e50b26608a098c2ad06e604c2218c431087646a25d8cbb10d922eca1cec2ad243a463c1b7839cb13b10c41b78583176d0e761c1839cb1371ee404787c52bdd2f6e3598bda9f9b01340258fccb133012c0238e1eb11b44cc1579204a1bf0124c46508fa1be423a846ce5106de39627dfc0530572022a7decfbf1f7a0dd47f3508ba1160dc41b9908cb12f625c7ad82af1e4d625e15682b51e650c0618083569f7f0dc41b98fbeb12b42dc82581e71fb9624ec489049040e3e42c48c20103f63f6ac47d6012906365ac31c06330f6618aa09c6930d22473a702c67f28252d2e7028b4ab11b011c70d511b855e0aa488d511d855e0aa488e557d807255f2a65d4cb13656126af09848b1173e740f8906eb11307bc7ee588783f63f92c42c78b0f121be42b1573782d2059c0af8faaae5b5cdcb964f379e6e368aa6ace211d2a3a0c7358e89098a5352bb9c4c109055dc67a191d5237e4674bb88fdc9c233dd47778f5f1c22132415a9772a963013ca58588380a6022a6c2cd850e8636226bfd8411afe360c6bb8d891b02358415a803d098a5dce02484312ee55dc615a97709c0b620c0f481e71c09620e770988183f63822b45d6872d1607d40f88e18b0ff136c2c9587d83fe17c2c3dc0e701e63a32c3cc7431fc961de0fd8fdcb0c7618c6be58759d1a1d0c74a58719bb21d0c6e858639ad637646e88d8d01da618ac11d82301de03dc6e858239b4603cc85b51b3b04639540738da29acb46cc6b29870b0e715f42bc8a82b0bb61747304d6581e603b46b258719b5a039c73051b381de03dc0748d70884f467421391b2b0df46741bf91b2b0db40f43a190349dfb1e7477e586389922e6ac2fcfb304124412c2ec95321c53a4e0f781f31d25614e8d08427237514267a28f431afa3c3c7058f470a124d9ac28cd8b1f6e5f947dc584b9d9e19cc768584182da0584774583daac6553aa42cf451e8619bc7a3545ba90a516c7465837a16e1d0c85f58359e921d0c7a14f419e8e382c2a18f40b06339547d4820921795dee787977b1c15608e07780e91ad5539608494e4ab3b140409953db8c2e23a257ec79d184d171e2cc85c695972bf41a483451595271e3ce89c692df1cecbc393da92b73c6477981ef1c25255e4ab896f0682256a9b6cee91e2207bc7064efd8f2e2a0276fc461030609640454e078f2e4f125a5ce071dfa07bc76f4afb81d6398257ccb4b15f215d457d4b4b86824db42ba8b4a8a47148cace526189764982c0fce47302707bc7cd57fb85ce02d24e3c797138d38ae0238e2aafb703ac0788d64a95352a4b0041478226051abebc1ef1acd5f561919842ae771314b9d57b586b64f3abcbc1f703de409a77cc1f703de3be2bc6c1ef1b255dee0f781f51dd95dde0f781f5201d255e1a4834512ad5dce0f7932aaee313145cd576d8242)))) (q (q (ReplayFast.packedGroup 6 0x49247be82a52c6147568d491bf306a1dec2d38a9ea38f0254073883b1fba47548d491c722be0464359949f157a0f54627483b8e8a4f1c41d921cb10f61cc3a18749310e3a5204dc99b253a0d7404d58798e861a4cc3bce69207a07ec7dd520d83ba0764314830b0c021c1204dd29d30fe4834b60809b02fe584c2f484df087a3bf204dc079241a026c32a929d30fe5b04c21949d30e3508c864409ba53a61fcb608629192a0774b09809aa41b5e1c32c858913364a741ae987102fe48342f458718cb25e1c2c4899b253a0d74c3680790c520772c36d575241b137c14dc629053547ce8f9920d06e23dc2823ce85208e07ec7ec581f88ba116c0829184b01b1d140fd901c8137026c77e57918f0a1c12830cffb1d4e07ec8305639ac0e1d2483c901903f63b3ab03ce911fc207ec8265503ac0e474221ed0c71bca079c21e91db8e9261e221ed0c7312a1d1421e518fa93a432604e8efc9f473e8c8758fbb03fa61b26fed8710e8a37f2825c74520391c7e38f9102a0731124b604e43b06a1d147be4a7d95121e6453e43fb8f320fea03cc07903aa390c0bf899b253a17a47fcc19b1b1d390e03c817f1c863f5e26d85e89e871e5cbc84ed38f2e2a22312c62518e2318c30c8c7a9cbb05840b68fd69c8701e40bf85e909be071c714c2271ba31a2c8634a3f85624caa14dcc95044f089c14d471f8e9242ea18ace5d1c8607a40f38e28813b553c86498ad315e607a04dd6390e9261dc881407980f2266c94e809d2daa5c5404d844706b9026e04e96d50c524a7403c809d2daa5c5439d831508920fac0ed871f01350c5604e96d5192a4a74c3f80792d82076cac383151d9e440c7699078862b1d94113c7490629027694e899b044e02720cdc3eb06b1027603c809d039e162494e81d7147e03840cd443daa0637920cdd423087a19942f5899b1ff2108c81c819b0eca379474680950ed23a342118c211dc260346ee874506420a748c7419b9ba23d0c0cd904aa0731d948634ff98eca431cc508de4947f01e4c39809d039e4a74a1180e1219110f6a968ff9303d027603c8665253a266c51f809d30a20d6204ec0790cca28fc94e843d03b60fac05f809d0c1910f603c8665147e16248ed876b2846076ca4e98b3087a62d42208c5b207162d6c4a8efcb16761cc864c7492a9d10f685b9103219210f462d51db80f2199451f8589218e37940ed949d23b662867468ed383d23bf2746ce8d0e8a3b4a8edd49d0b1261cca118ff9b15e62825a4c7491d0d28fe94e96c108921e2437f860c80f3266c94e8079044f0d641f5835c80f301e432c82272d16270e31481da844f01e4bc38659044e106420d862907de1d944cd8ddd0b12325414d8b490629089ebc3823d02f217a426f8629047a162464a829b16a63fe41434079aaea01e422a8d8e80f355d4b228659192a18a426f929d1336060c9148227044a589cbc3858903ca09540e5807905362d4c51f83158e86476a14dd1d10e8a49b203cc7010df216241718315053601e44e1588da29262347bc58b1888e0d5ac57c1e903ce1d2471658ad8e9254b2aa7d54f314362b40f481e71c412a16c508a890c2e2a12c56ce5503f63ea2c55c0fd2d8158e67f09639209928be3ce8a2eaa5b3ecc73081fb2069540e0f3901ca0733bf44afd5032a5a257c81c583783fa3acaadcce371df945863cb982285171b6c045428785160a1c8b091b6a18f4ae4c1b509da1da01b43db888f10ae0e8484e90d1218e56e486258a98c42184c55858a59f6e081c7325877a0f2079c80c500f8c42184c63d4fa39f4641d40f3900eb0d74f1430b8acaaedb5e5cbb68e34ac0f40648fc918b1d9e00260b18008a3833a446ea91c12c0e4762169c22b05a5610604c80be8dfb1bf4c3556d18a5a576e0158488aa670fb46bd8f2f0f2e61028cdc6030c51456e0d596d0884f54ccaed84269fb7466c7ed838322b5488e3cb8a70a443488c33792209fe73fcc535516186564582c29cfbb222607fc81e57619e7a0dd41b89120819f3a9c90d92151ff6033c7b05605a4d607cc80c4c5bac0a5d8462d56058c3e188c63851c980ea01c42f449c3a3164744b0283211d9d00261c180088f9727546c84079991a2d4c143828b00f237548e491c10d921f2a2bfc57f1385610ec1786030cb25b040ec582f83c6078412dc1830436096a715c0491c555db60f98edc9f9b455c7e687b8aa0754b47cf525f89f62be26f1c1792ed937769f696bf24be5a0214dc2630535270e4e1932a9b6f540c0f981e7209d27ee6ee8db713f6378ab87d5e70a650bde18482f6ac0b37ecc218eceabe30b1ca5852d5b05e4b527d1c1eb03e23e8a145c28b050d10c62779604885f10c42174bf187fe2fc296fc16d25bd50c617c830b0e091bee37d9430a38b1be4b874ee1a38a3b82259cefb06fe3d6a186c4d109650bee17d830ca04f409cc2955db887610ac8f552358e3a14d2132c26504fd4666af895db035d448ec3b92349e7b448c8cc83731e7961de8fe837f203961be2be8bbeb0c7412cc3b8e8c97e315f45f8538b83264e2aa42c57918014676c378fdca2cf3f9c8ef838722cd0c3e2bc899485fb0c3c17e481f8df6207a2f8d04b1d1a0254a4291d12096471c7ee919d23a605a42f85771b0c65dc25a4cb53068a2d22c4ec57917514146385870918fd3d268958f4920a2) (ReplayFast.packedGroup 6 0x607c1719387096e0364006880f24d903662c08c8d17723f1406c816126561b3c137915294bb291c32c899b25f60a6a523c65904b6266c94e829b06ba0d643148a3387d6078a41dc3d122d9096e03c81b304b606dcb13852c8dfb5c543c4860329c1096e03c8183036653c437e81b72686089c6fe81b513364a742f4962730da096c9f6865508461134651829d0d0e3a34047883b306a5dc42d391be8dfb01e410d97150caa4d2ca78899b253a096c8ad81b5053a1bf441e91c72022263e3cb8bfb18023014609978f18151bf63b48458878714b41afc489005e535a17fc98f0e925a4a178ca3714ba29dc55593d11559055671b8447013901e603c862b0bbe266c94e815509b65764af392bf0bd255d4bc396d50e7613bc2ad815d030a05fcb8a83ef078602acab0835f2a7228b423082ff29d21d94165977d2bd25afc88d96bf08c20f2421183ef0dfa41d43878f43270e455c71591bd171e0bc49958825220e03a49c98333148d28b61ac82f929d10d7eab08527017a0d7c77e8b4b2a9e257c18a8b0f0b4e0d24515cc710c2e31b237eca33147a28d45168a2b161e5a8a1e1d29d02aa579cbc396d52e2a0fbc26d85e902fe05742ad807909de1cec29d9575257e57644cd85010c56177c0ec81db0a4a1c141dc83c308460b742238f7d2efa1b1488d8f430dfa2b766d194a11ca91bf6128880110061f349b7988f1c760d346b543c3a53a0554af397872daa5c5426d85e902fe55d40ec807909de1cec0ed85250e0a0ee44b741558ed2055494e899b0dfa01e405e83590786248cb45942308462b7422f84610f0a07447708c670a7615a43b28afb013a431c6f288c904a20a0440088070f9a520c7a194d498cf01e41e194070cc92e3e4c7909a95bb248c94e899b0306589c0e692292c8215a494a8664924713cca0d42ff8e3a0bfc38246fd82aa0f0c94e899b00f2501c332971509de248c3b486fc9247113c1ac871d05ba4d7429946fd80f20f0ca0386650e7605544cd942308464a7428086fd229a11840ea8ee112461d943e14923813a10f42b080db09be00a4aa386dc8f8730848638de51bfa09443e1834c8dfb0f0c03c94072e2a0fbc33284ef0e760554a14899b28464a7431585df030655d4b13903924524fb426f86fd0a5a4c8c2b4829d1bfa072414080c118ce171c6f298352ec22b744918b8f03262e32491d27905d6248a56ed12b0e864492491cac7163a248c56e4c679e8660d44ef976124f228a65328a2907aa29420aad29d13360d741e196c102aa5a2cc38415587864a74b608079229a189c03c899b253a0d741e196c10cca1cec63380db004e055477e87650879319e277929d13360d74b6085692e3243221e1c07918ce0f0c3b48419253a266c05e82552f390f0e3b4807918ce02f494e899b06ba5a2c8a283c3083645740bf81d30bd2137c714515d817a1d9494e899b06ba457486343c3a53a266c1ae8789047a1be437f81790bd2137c26b90c72f724b041e1915d85021a4ca995145ac4e59140e6964098cf4a744cd91c900f2451463384190f1214e49ae84d705ba3504bce4c678ed201e433091d1047608e494e899b06ba4514610850122ba05fc2f49229096e4fb426f8e2b053a37948ab8dfd218e319c23c515d80f219848ae91d1083645141f681d8a1373ea4856909b245a3c3a8aec0790cc245744cd929d06ba45140f291d1047249249dc91fca4931c749ae81d50df614ca906c4df0db947f6770899b253a0d742808765184237946fe90c71d8b0d349b7879d1d8947468a2929d0f1214e426b85e902f208f4aed80dea2bb45148a6c52d26ba076a8a2d6270a72591288dd54f0b8f1d142e350df97be2e4c59a897b17c53c96bb08f3b06de3c922e3c7971a12171cba58341168a5c4c59a50758e461ca45245043990631fc9e88bb68b8f2ba457a8b1b0b8e2c5a80ec79714993df686f8e7381ea5f6a727c73b262a0d5a723ce4f20ea0cac8214e2d8df25d2257dd45b15f5384e3cb8c26873b4744a8180eb1d9d026e739853f22b901e603c809b13364a747be924906b20e7426f876b0bd2116c0bf878524190e7694e807901363df4a4f92491336508c769865501c261fcb068ddd073a267ea96899f03d2604a4cfce4703ce38b21cec0790136266c7be9249293e508c7698655253a0384b5e83592c1a0b8cc3f8423061a38ac911829d278e1e14225920d02fe04d42f4802d096e09f44cf989f1c263f04074932b223640748fe839d22993f067168e9d070639ea709c03d00764512407d11b101e058499580e91c26595c73d480fa00e3f3c7798e2d1f820cac0b380e9101d5836c3c9872a2eb0a9c8ba520d83b20be49064ed3a53a266cc3f84232e2a18a464a844b03ba077c0bf95870bd2257c9f684df053a04d476981110afa47e493690192c1a462aa4fc419278f1da422d52499efa01e404d91f38ed211827bed29d30fe266c03c809b285255d412a93ed09be508c14e8f7d089e115ca4d8789310a195437f860d0392471c808922320db47547cd8e47040e41b28ead1d5306e38b28eac20103f6401a8e3d8730e862d4c6148bb9080a47ca7bec09b2aea4fb44cd825528460a7426f84b7253a060c914962730fe01e4a14842330da37942f5865501c2621c7468f7d301a618a7bed1c71bfa07340e2822723aa1d1407593c7203a)) (q (ReplayFast.packedGroup 6 0x35ac12888030fb64dbc4cd929d30e6488c1ac80cf1f820b8c3b2901d019202b46bf87cb1bbd35aec3990f69ad3319c0684d6789ce00d26b1c00d0f1603446b0c41918cd152e006878b138603443c387010df231b42a58c6698db0424227835d06ae06d4a6c4c679b1e203e45885e881a3270c633880f01a2070c8f940d1801a1e2c4e182d3167a4c1c186880f08324f8c20b8c6724be59e40f183eb01a231b47f896510e921624b024c6d93860034983878b101e10649f18c67167a0c34169841703c6497cb3c83eb18da0342675ce932ca63f8a636c5890d1660c43a4985e81a34c1c2c498731e860342407c76518ce00344e187870e021be463681c3062e33ac006930727c61e2c169899b0b1218a414081ab101e1da4a994ceba60e068c60f4c6d801a4c1c2c482270f3a316a633cc6709be55d2633c00d260e57ac4e187870dfe06dc303829a971f07b40f48edc93872e3c00687870dfe183c4e14c1f8b120a6a5c7c00d0f0e1bfc307878b171e04242278bf193360d7248cc91920f249ac1018ece923318943cc96712e6e45b448c82d110be20d4a248cbf196e18646484a7d950a2a0c53e925724d6150c7674b8f801a4c1caf5986c94fb15d453e4a839506290452b8a75152a1c349be4aebaac659dcc1e87453131033e90a80cf0972483a56acdb72cd12aae9ae929d2bce14b2516d7cb215d27ee85f8fe503de3a5203ccb1d0d922c8a006c00d2e7a01e24a9cea703de3fea43fc79d22c1214e7928f3c900b36440f78d708dfb412c7ee45c7a2221d0c8814439a462254c767439f8e861d248d84059887e10e4be4400d8ed201e400680590366136ca75873b037e041c1cf8461133628b21cfc059001a1d9403c84db29d6195439d878907de5d5c2a996bf29d20b2c1de80bd0f3a41441cf87972086384a1cfcb0f15aa2bac4f88b0080b301e4006847f09b653c44cd929d2aea17a4c3f95e7257e05740c2850109de14ecbc3873b0caa1e241f786fd084654e42e397170386147ca5a870508c21d94bc081af05965dfc19c835905ea0444171880500b20e7c07480ef1ac635846b38d69212a35b21cfcd9f01ce39647298e091c364254728405998be38ac5558059312e0e7c09587df0f8e205443f80b513f60ad41568dc0873f3ef40f7885306e20e7a429ce9706ea39b21cfc2ad054e445a02cc0590f2e437a02cc0591afe376cbeb8fbc80b302d494387c510a61f7402c839f26da3ef41ba81ef1cd90e7e1b795951e6613147964059af9201641cf81ef070639d2402c805155a3c2c07480ef1ac2376c6b34aad8f2e2992402cc5f1c562aac1288803100a4dbc3ed881110f6214c05a89fb1afe597caca8db89557421c785909c8b8f01e4006929d2bce1954bc3873b0dfa54e457c842309b617a40c2878907de53c423f92bf1c5661fc280815d2aea266c31585df03c60fac2238f7d0eca0a04b1f96bf183e0a748ab89ed0b8e46f479b8ba71f9a1f1434581331d2127b68ab8f43171e46f499546fd801a4a74af3873b0f125e1cc3f84ef09b617a403c841d0f120eec1de86fd2e2e1c1237ed1a7305d16063a28a6b2eee1a2c76d44b58f2e304a17cc45f036a116212dc10d058e0d72006c765001908c61f5955083371a1c349871e81b347e40989148806730a45a983f317e1003603c858103820364006823103364a744cd91c90b02096c019940b0df900ce49187852d1601e43328569037e50043b484d106b23b7a006c19b0f0a4a744cd91c90b0201e404c825b23365af4c20800d0caa18140d38ddd061a11bc01982d90e0a0c2c714400d8b024a7403c984105c606fcb5e82312336066c20b87852d16026406c825b29e206bc14d8c95005a112c8b2830b05f25cfc77087052d0212d453b8f2f001a491476792572292462c25c80e913d929de3a1869322212976c398c29191a2d4c2028743211e5ddc75d4a47817a5892450c79712a9203e86388a130e51bf61ac8e288b0308c42c080790c06096c0cd81e3088e38a20cdc23113364a7412d876908b6066c22f458181b208c403c929d26aa266c12d86652e2a1cec20b876915f258fc2c089230a5a15a429981c324521c74aa884608b03466c14d854b888e078a217c40b0a9508c603c82310382266c217823104b602f4bbc8e28885f01e4118825b037e266c94e81c10ed20d7486382270b02316a118c0d904b601e4a78823112461bf43c2929d101e078c301866514ba2be49aa8769253a266c2b484d11192091c299835d25ba1c745238d7b1e5e10bc6758ad494bb4c547279355218e291c7468efd1c0e6222523d0c71dfa22863a498750e8607bc7f2480f83860eec91a83ec84634a7411898430462096c213c62903c508c611880d900f20eec20e423181b2096c03c97150c06266c94e835d218e089c62d8769084e1d0c81340d984b601e4119878901b208c440781bf017a116cb12845c901f538429c84d723924a746a081c308b508c606c807904b608c40e080bd06ae38a22bfc081074d08c606c807929e208c4330823326960c3471587890e02079412d8d6529c214e426b85e9133605740c288b1218e0a740d081c322ae4c8c14095330afe160621c88a081b301e452381c114ba108c03c8a47013253c4118866104664d2c1868e2b0cb2079412d91c913364a74b5e829b192a06fcc209165053a) (q (ReplayFast.packedGroup 6 0x3460809354819f160ca49409b85a631aa04ccedb247a080484140798132026c0e9800d0f1602640bf80d12c260a7c04d8b3d0f0e06e41e684171076071496683390dfe0fbc2ef860b0eca535c017963f0a5e02f4b208571019e59dc4af8c8d1d5a1dec03c40cf92260bc44ef8343019e17c4166870f06c21894989897b09d22a3a312cc4f157a18941e897348c4b2a6c30d8abc8a5f003404c829f01361e1c06881c50f1605fcb0981b9079a1bfc305883b1da50f366c785e88137003404c87870dfe0f340de862501350f3614f80d1001a1e2c04c83cd0a5e111cb9e81de8a5f319c14f43cd8f1605fcc1d429f81320a7c0e881c523e6026414f80d1038a541c3e5429f81a200343c387010df2026429781d5062e0724312858923e6026400681c902fe07540de9613053e1e1c380843d145e535c00183c5079914be04c817f2cfe14ba3e5c0992c2605fc0068efd0bd2137c675452f81322aac006878701321bfc3058c1f02fe0a7a068c00d01a235843c540d1813200343c380d10a5e18960e9935d140914be04c80d1037a00343c386ff0135034604c800d2b760344a8381c5037208fa068c00d0f0e0264068935d1c5903462c4800d0f0e1d94a7080d129c21bfc3058c1e89fb042caf3429f89be17a204cc00d260e0262064c79d2655026604c9423001a032404c852f09fa106414f810517e10b4e61983cb178d0a7e00680990192541c59e830d02f214bc0ab802d053e39e40f287690eca0b4c6b58e4315f6431c8ab803902ce1e742f484b7265514be06481cd05a513f6a118de309f90b4e3e580c90a5e0ce404c8179001a2cf42ef878b260e1e1ca8383ef02ae0b4c41d830d17e61c0437f802d004e182c1e2876525b659ac8b2876905c66144227821f14fa24646b487430c4a488421988cf23ea14fc75048cf919e0f645cc48cfae8230cc65f8c91119e2f1a297c52f0f9702640bc800d260e1e1c0ab802f2c7e1f2cb20452f813200343c593070f0e0b4c37f860b0eca307a04cc0c90a5e026241dc3073161026600687870dfe032404c81c10137183c3144099813600349839795013101e6b9b883b00f117c65308a5b0a8a295a04cc099019214be04d8105133602f41ac4099801a4c1c0649507013614bc52280990eca00343c386ff0c0e32547f88a772c090266983878b1dfa61cc225844703ba02648b28f2f15590d0e5218a40819f28d451c8a310a8a28da04dc0c9001a4c1c524800d260e0324a83852f013602740e089c30e92612a04dc52f0192291404d81bf23e63bf204dc52f001a4c1c064950715f62cf4186878b07de29146b884170be2075c230876b218e390c6f280cf013629045488a9514ea25fc534409b9ae2108c297800d260e0324a838afb167a29143c5830d0be2075c230876b1c86431c0b380392832061471585e92446407425b932b06860a1404d915e8be3077422283eb1e86066c2f84d71948a3bf26b5c5270b1114be0068d6b0a5e113c3c5452f81920034983878714921be437f8d71039a589c2974d71801a1e1c37f80c9260e29240d981cd0c1661b26b5ca450192040cb604a45948a0034064878b08325aa400680c9260e29240068d6b09be2cf44cd86dc9ad703246b5800d260e541c11f81c11c5235ae00680c9148a4c1c52491449ad31d0c90291531f0e465447090829493136ca754a4581922914bc39506948b0034522929d047e068c00682450832319c0068b3d133661fc906829a948b03240e6800d01920954081878b260e1e1c10c95eb0dfe182c4cd835d30d9290e5228a490a8a290a6b1d1131cd2150c87f4ceb93861d14646d76d2ce92fce26d97a090a72fccc29480fad4a3e423e1c0f130f503460d1829a819f04543ce92d8819300343c393070f1603240678a0501a21f0c20b8419088e07640f1862715f258fa3e1c0d1001a4c1c3c380c9140a135c407454b998e13a467f40d1801a4c1c3c380c9140a135c06780d10a9611840c285e88a9700343c580d108324c1c541800d260e1f2c00693070f0e032406780d1167a28143c5854b088a3b8421184d70a0253840e1809d13361b743e140d1801a4c1c3c380c9019e1e2c068885303b231b611793e290a700343c380d101924c1c50280cf10a630a628f81e290a700343c387010df2034418b80c9260e281426b80cf1852266c2f481850f3a0a04a99989d1c0e214a614c0c9001a1e1c38086f901a20c5c3c59307140a152c067841b1dfa381c4e140d1801a4c1c3c380c9140a034494e930701be00acb1f4a83a53a0382502c6ff0df21f2c29940d1801a4c1c3e580d0938733acc1840d1801a152c98387870192033ca7080d103860272402ce7323651f2e94e95e681a300342a580c90f0e53840e180d08a9705e40ab839b805e58fa068c00d260e03243c380cf047e3bf2067c6ff0df24a74b13970e819300343c589c305a60344c198d69088e032459e9307061a16243c386f90e0231b4211841708964ad4b5e8e2b019e3ab474f8ee11aca266c94e835905c61d942a5895b100a0dc4a61885107362814bcb8fc08a97317c6148bb9191a0f4c1b89741290a38446c283952c85033e74f96612cb6617c1b88bb8819300343c587870df21c044e180d11ac631b41698d6908963b84c1993070a9616246b28423167a0fbc1868417088e4ad4b5e86111506) (ReplayFast.packedGroup 6 0x108c2f2800708be105c1f5849b13da06ec3b2895f06be5afc6d68f43050127b60cd83eb0b9e173471588050846001c0ed8ee115f2360c13d82990eca14acb1f89ed103f59b43a28edb1c0244448e690248937066c2e783eb0b9a108c2f2878f103e06ec3b2954f06be5afc6d68281850236ec24d481f8336001c2e7845f082e0fac3c7880503b62be43b2963f0d162aaa3c7cb0f0682094a297c0070cd22a4427e852f037651643b28aeb138514be3b280070bca53ac27e81db2b5a13f40038669152233ac4e143fbaa46443a1f6ca3107861d14c338e9087874214535419b8ed2066a0e8d8a91532185c54f419b87f6066c0e885e503360fb43b283c305350fb62f2878f2f6a4dec54894dd0b12066c1f68007038e06ec2f2835f29ae00b413e881f1dfa257cc35954e87db4b040cdca3707da072c0cd8765044e14bc8634a3787da06fc003819b07da173c0e597b526f6463a1f6c3fb07d9142632897b487db0fb40cd850893f71a4c9194919905a2a3454b482d951a20b21f6c3ed094a5ed21f6c19b29c20fb42e788cf8f0e5ed21f6c19b000e0fb40da98ab1dfa233cb1c43ed83361d94714419b8bca1e3c0cd814907da0feeb7297b487db537400385e72a2a076c1f683e90776537414087651522179ca8a97b50f164d2c2e78efd1c0e27ecbbd96e107f6619c5208bb087db360c57c83ed04fa58fc40f48cf8f3a1e5c8078c708f1f0524a75471f8aba249a312ce771d763adc75886b319a514be3398a04883f5e0c20f40078ed2001a143c2870689094e5218b6b0c2e2d9a119d2912a7a16220cdc58902934decbda4007800e074400381cb0bca001c0a496eb0336197cba9978729d6094ca758a3930d61a2caf790b6833708cc0cd8765044d066e0a482332dd6001c51c8b0f0a5e0d04345819b216d08ce2f2800729d6197411985572f6a117c11a85dc8467179400394eb0cba14ecbab85012ac2041c2f381492dd60f2411f80510ba2022c15080bd0e3e18946fb839d04651896587852f0682189485681691e1d1c7e34587650cfe28d21cec04d008e3b22119cf1d219a399485d90f321f605a407584fe800f001c11981492dd61422119c007046614b426b835e800f08cc0a484db000e509cc3f858902021974960823e800f08cc0e3839d08be4b040038a910aae08ec2ee4007846616c40f281492dd6136c1ce94d7022200b40e392c107d6108c11f865d0b9a537414c827b0eca001a297ca4316da1e3c5b54007838e2014280915706be36ec24d8745000e409476d91111c022924ab84007800e2c3a24dce2b100a46f45d38e5d2655001e3a2834114861a2c003439d84664b041ce8a910aae19742ee439d829208cc0e3823f0697197cbda423384664dec0a4834b03b5094e38f867f123108ce119814903b6088c12a8218846708cc0a496eb03ca17942f3849b183e32540ed825504a651dcbda865f2da6087c10a839d0e92470224dc233029253840ed9645069508ce0a4823303b64dec1a5c2552f690d163c997ea846713f40ed422fb11a3de4a5390188457126c8714217847a173c12141498292085c117845f04335b4cbda4149837e052432f96d304560864b7297872ea607942f285e70466162460f8c95021e51dc1ce83450cf64762119c65f0f0e5b4c11582151c5905260d181b50291034e07580d326fe0d2a0a4c1bf2f6a052432e853b037607942d8845f045608cc64a88cf084619fc29748cf9cca3c747db8db1252e245a119c501084614ec2d88233119e14bc33f8a36919f1a2c3388a748467140429d85b115522b7210ac8c90bb90526bda8149042a08ac22f4149836a29842f385e5037607942d8845f046606fc08789590116052428085098eca0a6a0a4cee1084605243a48a330a124ae48b58f1905864244a5345098e922bec1288a6910060d049b78b0f016a37ea0a4cafb14fa142446782511002200c3f2936f122e3f746c681491c4129863b28a6095531a2c53e4a9b8d7a1cb2534c68b14ee14ba530c1bb15365ed42c485012bce042c07294dd0bca53ac2f381e50b62108c22f8a3304560a042ee88c914c22aa433f867114d12aa67708aa915574b4c5d34aa984a2200440188070fca4dbca6a81331b1a55e46be4a619dc214bc530868b14e92a6e11982f92f692a4608095e689373da46f691eb093644f2547c4d1095d29a678e8db11cca29a47db481f8e3a207c29b4a7d9baa3f847488f4502664d8c48b4a7794ee18ec3188b5e94ef2df43178b6494eb36cc7338f1f1f7229a6524891694c3467c7f191dd1e8e470c15a973a94931f9c3f5936f0fa602c41a089a6868b31641a28b52948b0dfc1be8fd29487184c3108b7a94833a0c1b98e6a8c4b3c3c31290b52b7a42ca51cc0bd192928de73294a11b6128d68ec874524e928c691e8745236d25663c98958940b4bb4554926e93871e5c4bfc793158924668ec874924d5238607480f51d21233e85e90b71b4642ecbf28e5490b340ec8678f1f212e238485447cba076433c8748f1f2152425c1ccc37d073118967878115205517c68e5919f209e47647a391c302d256fa297c8051db247646ff9203221e408c0b691cc879b03a40778d6c86873d947ab836f1e610bc675b94a11be10b4e01c8858853f1c243878b1c81b33d248dd91a106fe3f9203cc0d91ef10036006930700f1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x179c2f285b10e8a036444587eb124e27644ae8a01054a0aac31e915525ba465a500c9d90972013407a87b90f8a04cc31e8edc92bb03d44ae49d99c0607dc6ba4927a4a607dc76147eb9522157408081e5124d03660f2926303ee0fec76540c98a021794003834929da017c2e885cf03aa03643f580c91bb203bc407908b29423a52064c00703aa017c2e785d10bca0d24a76850101b21fac28f91bd0b62032440289d902ce35f479f8f411c165844b1549d993b215944008803110a4dbc43d8133087a3a22064c5d1237a317c2e785e7002e0a844ec80c902ce05b43b48f3a93b319fc6eb40c9809a03bc06447eb8cfe472a06cc51f0a021794a7685d10b9e179c2d880f50e8a1f4c40780d900d2059c6c48f751c2e3e2423285432a1e580206cc74518be03641a3c67f1c050366026874508821fac4ec84b901b2385c2a18f8881b35fc406c83471005276692985431d851fae3a280f50fd625764dc84ff110e0d1e1a3946c901f147c2f294ed0b9e179c54880170a760a84407888b82ce05b43b48f5a901f317c3f584ff809a13fa3f5c67f24a51f4e33f92628dfb613431443fb87f62a4206cc0f501b1182640197f0887b1194a6d849e8693017c2e7867f140903669958349250d017e00381c3000e07542f285b100be431c06c843d0c121d14aa795ff15a9182642995ff30ed10f686394ed087a368c8158f0f122e1f9c3f5936f0fa6222c30480e5100a2eccaf3851f0a76155c85989b921691826b0b850130fe1624080853b2b9e395221ec43d0e8a40f221ec5f101e210f22f8c7451b6910f63a28db51e42245c3f387eb26de1f4cb0b95810a020d04c3f89a7020239a206ccfbb0e8a3ea202fc00703aa179421e805f03ca17c406c81e703de5a4454881010aba164c292892681b317c440781e90e8a03622f8d54f2bfe36da06cc8532bfe38d202fc5e5000e075421e94ed0b62017c07280ef01ea2014af385930c12365c29d85570a3e04646e796b91b99017e00381d50bca10f4a7685b101b2017c28086fc80bf017c2f881610aca200440187e526de52bc0a246fdb0fe1624080865d047d10f60038e43087a075c610443d8dfa16c421e89170fca20040b0856481b316c406c805e8be3203c5008ec480bf18240b0805f12ba365a02fc05f0e8a367202fc161023217c43f2880100bd18266c687451b2903662d88a3102c203644ec8f010c12245a06cc1610b6228d422091cd13860364b484a3582c204642f887e70fca4dbc400958306920942518c007101e280476285010b124a3c3144a0182ce3b9c3a28efa8dfb476c37e49d982c2257608c81450c131f9440085658f3a09421a6c80110061f949b78565069a3e6c48b8f068acb36646c8829b823217c2002c04b000a4dbc0578dc4844f4e242b3419b86822bda06cd37b1521001e3b2800681331e4c3cb8cb2800f27640cd80990bca001c113895d01b2173c2e88a050ed2117c0e581b504b2379430481d10536080c10296d10aca03745a4989a92bb066c4ec81c70ed2117a06cc19b0132089c4ec80d908a6374206cc19b07d6108c04c85e70bca001c22f81cb036a09646f280d92dae4a4494a860d25ca621c8ea89c281b3089c14d895d29c214b404587892c7e0a84018827f0a5e28043a1874901b128068918745233927663b2819b08920264714443da18e379421e81ed0b9e281205cc1bf15f258a200dc0b90035253675696609183059cc2447ed81e25fea38fc6132d551a060c495628c83549c5f7454181da15020b7c16f262117c60b0868089eb011c27a45c58ce22532290c2a514010a8e15194aa88f308a4bc4414782be051a1f6c4d5256d0e6e0ba89d887331cd4bac42f98816580a143c0ef08f1085632085c48133066c2f385e5000e0854948937b013201442e782f90202005cc3f8d4107ce0fac960978913860a1c0e5844907320e6ca3b82c307da41348db820523b10fb61f68521040a3c246cd905b20820b9c1b992e28a4337c4590914105ce4b8a1f6d0811f0a480c6ff9193299e45421cdca31146a0814841874520990e662f28051020235042f3801725225e2496082a10b9e108c1cd947705861e3c338904f1e8e467c8b191b9073244a21cdd2912f124b04080987f0a0217442e7839b07da0fec29086710be10fee080871e87db2c3c3a2867122aa0b9c701439bab4e09fa143c55d050d0be604c85d10b9e08542f2800705f2509c277856f07364e7a17cc007033608549bd876905f1026610a87ed01310a1e08081db0a52249a04cc19b07d608549bd85e70bca001c4e183ed08a6042c0da844907f6581c3a2809928ee0a1a1fdd37b0a5e0fec40f9891208a3e441bf9048903f3a1c71081fd1c75160601b87b90f8a02bc0998091256639121fdd2910f1d0fb6003819b042a4dec4e1842307f6257c0dd81bf100a0fb47708765103d0fb63b5844507d90fee10a9291192a161c0cd85e52522001c9bd895d1a820be6460845e84670fec7f881f903e6402a10ac19b0b122a4427e8215094a08cc94a82f90b9e066c0038a390ed611144e18581050128e6210845e946f1e5c61949ed8f2e315a297c79330310be61dd876905f10a06b7098671c4207c472a42158b1213f4a6e85e529d62a44003852f05021e1c716839b0429126e0f981f71c610e6e1cd92d685031da42e785cd0336) (ReplayFast.packedGroup 6 0x5b5c1f5907d07ce111c22a84510c5232541af81bb1b062be494c967925d2297421c822e86bf108c0aa9873220640649188ecf23f241e41bf80e913fd0d2605c83470b9a173c003844708aa270c71b919b07c902e61a385cd07ce001c22384552ea6085c0d180b905e10d1e003844708aa1e2c04c82f10aea0d141a389c301963b4475981f91cc10d1e00384470f160f9c22a9389042e068c05cc1c3192a0d1a050c007088e1154228800501720d3405094970bca037c1a4809f078d0d36ba998848693525c21182f10bce52c4070950701be0afc0f2802704ca535c2bc822a81731794003844706921e2400280b904a31bfc37c81bf038614d205cc00701720d241f584470f121bfc37c80052f724f54b6b97530b9e140422a85b11c6e2ab40e8834d06be111c22a8e3708a2108c12881d70af208ba1a6c797152909466b28ee104a215e4b49425184a21a4c1a64349817217342e78007088e115400283490cd2189c1f2c9c305e20d1406583e50d1615e4c2e43e587ca38c40f88e6486930f9c05c85cd0b9e001c2238455000a08f40e182f1068e1a2c13293b0868f09941f242f18f2e1e4c66640b9800e111c3c5800505e202e417dc4f32dd102e60038455088e09141f3800708aa270c0aa81c301710bc600380050ba25c3417884470f1605e402883e708aa0f2417d810503ae022c7df87652a96270c1a2879304ca190431280cb068d0bee1e482fb0242070cb6881ae85f7270c1a2879305f628dc5e48363068d0bee06582fb21ee19ec73342fb8cfe0bea1a3ca37199a3304202981485f7032c91581eb1c990bc600384470f165c340bc80510ba20f9c1f5850108aa114421181e5048606fc0e181bb05f6022c7df954b058e0afc17842fba9c214b4b86850127aa02043c585d12c7e00c414c95470eca0bc6132852f045618943a182fb247e4d9c6fa401b9fe2126c81181ef1db10016002800709b60524aa940058bce006c002834707ce0fac00384db2aa64a44223810d1f7e4c5c9bd845506720f244ac852f1d7a0d1413282f10c561734aff865d0c4a270c1a48b0f19a60b343b0828d066225ec5cb8c4c8693402c0f7934c85e30a7c9488901262e17742ab824513863fcc1198b0f19a60b34146833126261b248bf85ef1881006e0028347000e136ca7785cf2a7a05e402881210ba206fc223955309de0f9c23c856f0df2301caa584db021a3efc75e955326f614eca778501068a006c0d782650a5e079431282f129425f1c6694347838600160028007088e11542f384db2aa604347df931709b6554c9bd856504820d22002c00702f2014460382bf0ba2552c75e84db021a3efc2e780052aa6111c22a845108460f9c1fd92c105424dec0ed87cb2ac20d1a1fdc3e7000e05e402884db1cfe0014223845508a20f24960817900a217442e781db180e0afcab0938709b653bc29480ab2a960a8475e810d1f7e554c947937b0a760ce41a2843d04ca1544ac389c30c4a0fec07481e909fe41aa2a8d28f042e03042a882cb0bc610344188827161d099629782650689103633f923a800b001c26d955326f6111c22a83eb000a1594120840d2df615722b2d5ff0cba157671b89c2881b090426d9553262e0d2626d955326f6270c00b95ab0bb9001600384db29de0f9c0ea851f2aa64dec223845508a2108c08680510b9e05e42e88ebd180e3efca3a82a1057e00143e583478a5e0bec1a390e121423c548478bda868f14bc1a2878107fe27b217dd0d121560df48754005800e136ca7785252aa60f2419c85710a0213bc2288455088e1844a76851f03aa0fac1f385cf0ba205e40288ebd021a3efc60382a105f6157445f81e528ea4dec211853b068e0d142978349087a001407782650cfe37ca002cc5f000a103221ec16702da19fc7ac400589fe1594995800510051036206932b02ce05b47a7440d809a012c8c143498d960d241ff8c4e868f17442e784db29da1f4c40780ef068d0bee14f937b0a7616c410b856f0e42270c1a2852f08160bec81890e90406396a17dc52f068a102c73c8c5f05f60d241fd843d081a03bc0748d6e887b059c0b68f4c881b10f42c08dea87f7489c0f690688693131425f922485f71d2c48387ad0efa25fc5c78e4706890b06bdc862884cb0ffc20689ec849712ecae840d9b126207a064c4650972127a003c765000d02c60c9871e80bf221424f40178d0259dc9e081f31c31001e00381cf0bce179400385b100be173c2e880c9218e03640ea90c729da140429285150a3e43b400b80b11b4642fc85e90b5216639542a196110f8a04ca058c5f10e8a43fc87a8e691ac626e4443887326de1f4405883412949005e8638a91002e157429d824b217e42d4859855108ca26e4443887b2d5a422417d826484970a8419285f101e21d1479090ff21ea26e427f888702d24dbc86887ed05824262064c0070692032406cc6fd0b1103262f28007069253b402f85d10b9e07542d885010a4a147c62f80c901b246f41fd824b100a1da444589270fd647740fb8e948fd71fac21e492782ce05b479d443d809a1ed4036887b111e10f2445d1c303ee3a223f5c2af056a455c96e9120849717448de85e7002e0a84548853b0b9e17441fd85e50b62092c126804d18be4acc3da84ff26de02bc6e643fb83ca472c0fb83fb1d15036662f85d10b9e)) (q (ReplayFast.packedGroup 6 0x332449d87af0c8900ce007844708aa184c19c85e70bca00141e4962f1cfe00cc050819f28c21df4496892510564c8493f87910dea2c9cbfe82ec833f0f2468b8c53170e500c0cf40a18c2602843188d17042f2e245938e5f124a163c9d08c1a8067003c2f285e7088e1154b178e7f0c2600141e482f72db617441178189042e52c4019954b0e0e4a3434c82330447088cbd78c308467345c0aa823318a508be17b86130b2e0a3c3c882f1044608ba147cd1702aa0a3a007c34d0602003c00296f106be0d34180800f000a4dec98d83b32fd20f941e1879b19922e1cb5b88c7106a0fa4a3d8b2487cb0f246428c7918d25ebc1f4946487871e6c68043b3876618cc31e8cbc87672abc3178a92869b003c00283b3069a0d7a1d9c27306010d361a68301001e00141e4822787661e6c1e4800526f6089a1d9cc2514fe403c6428c79032618cc9579439169d0d360078005069a0d7e670879b18dd0d361a696f306010d36180800f000a0f241a383c90f365efc1a4cc53170e2f9460c8d11072627221a3cc25169e31e41a396b726f631a21a3c8cb26824e845fa43098e222e7a183c597277e5ada180c00f2f690bde318862f19950bc63a687550dbd088e2cb82232f5e332c58589f717fd088e372871915ce556459340a181423152007c00f044608aa160c0cb273508ae00283c907d60f9c1158273adca070cb73422baea64dec64a822728ae08ac1398b69196a2a7461b97bb080a24a2139d4572ea64dec3be8273124a1e2c990862b1072323a115cc43155e2f5c5bc840526f9089e1138ce0844708ac007975326f600141f583e704460b0461b8b69196a2a745888cd5080a18f49ed42c1801e088c1f383eb04565d4c9bd8005079209cc3b4878908be1be437f81cf039613f429a42738c420fbc063943b04e60bc4c0882c117410bc6579981516310b0624a9811124a30c462193212d3d09ce53c9811147508ae0028ce1001e5d4c9bd800507920f9c1118227970e2b046298cc91a020b44202861303264b22111c65105f5067e9ba84072ea24d0449e872b0eb64bfa050c6311885003e050819f000a1e4400741c7950e15cc549400f87ce0fac1e48c5317ca33845928caf02aa003c680825f199218ec132419f81420fac0028be71a2e338c5938cb130b2343206bc79119c1028606b879101ae0f9c00280a12f16071a050c00501ae0f9c1f583c9199218ec05083e7038d028618d82fb280e067c2e68189044e1b1c05040d787ce0fac2f2800507922f9c68b8c55143e338c593822306c6188472f8189302224941f79321280e340c11596b704aa085c665845f01ae3502132c7310e360b3ca8d88f926821d3498e425f8dfa4a420e3c155038d08ce49d88af0f5e184c2cb96b72d2a330c5868bc7198e276c1fb872a845f311c61a8c3b15ee18bc38c97ae8457340c62a8ac30326088a113cc53164a067c5608cc9059e0ecc398885f268220d449e872b251a1b0c14196a7170d088e5f38d1718aa338c59382cf06c6188499d8e5e838f2f946708d011d8e30620cfcc5308122b020aacc53080e2e1a0a8cc55158610145c441499a2e31546718b270c42244205cca1f0f222862053c6131a01028e30b8cd48143314c6858be52e262c92019d4b10d12552c39e400782aa14d2002c0a102920014050850901420014b7486ff2d9e5ed2002c0a3000e028401980050172173c64a862902a23bf43348357259a0fa44af8af9014e0bdc3c2887f087102e600280a10066001c0a880a30c523254bda92cd0f160c041ab883b05c63bf400d94590eca1da4b5e887f044d028e05180b882a3060c9a440b981420014003835728020c1c278963f0a59028e0e18007039e00cc0508357259a0fa4bda80a30f16173cadc40a381421074019c0b9014200140a8800701fe013c0f285b10602363c1ab80df230a0c241f4802b004e067c051967929ae4c2c1608c9530a20874111822f177200cc590415181720284002800702a25bd464a81c6844f293c8fc8ecf1bf6452493692451ef2011c07384c502d20dccabf41c786ae0c1c171830111625ed432f8b3d256a4f9c43f91f924d63b3c6fd918b2292023c073825f015a1f1440982730cfe3de40e3910282a3001c1ab83e9039e070c31482170ca65ba437f841e817302840028007017205420aac4f12c510546bda97832da620eca7040b98142001400381cf03860754bda85e72f7e197c1808357256a0b8c9f380b92d0e19ec42c40b98f3a1e5c349867f2cca452c5db40a18142001405c83eb000e5bec9bd844708aa11440a89497138617942f395f126aa036c01381530a5e40443a18fa282a30fac0038451088e525c1f3937b08aa108c0f2865d02a241f4aa8835929ae57c415f826502aa171420685c682ab075c11587430d2643aa05cc155000a001c22a844701424dec37e82270b9e4a4464a80b9138610e43a187650785089e05c937b0ace17444e18e3703864a4464a823282ab001c050800509de115422380b926f6089c2e785cd0ad209440aa89c2844f001c050800509de115422380b926f6159c2b585d104a2005c4e140b98cba089a050c0a1000e111c22a8451000a0fac1f380b9291a0d34a4b842301320bc42f285e70aea52c407080df057e0794013826529ae08aa05cc0a1000e111c00285b1068e173c05c83492696) (q (ReplayFast.packedGroup 6 0x179404548af8092011c712428b8db20a2a452d5651f55222e8978f2b06de3d32431c86323c521fe161827a90c73d8c1b9913890b32ee45de483b82d63baa021c71d008516e6875908f21c242843598d068b6716cc2dc482784e21c54179481fa90a3062407d39d27991fb62b996828fd713a49d993e5118e1a34a8e47d3959631e23e5c7930f671e4467947ad8f222f920d6c41503591e065658b788eb71d8cc2d473d8d2e14ca395c69725351c7e9b5822e8e371ce42538e7c8e0f0caca0f45338eea0d8ca4442fd8e3a0bf42994703926e24d4b6e8a0e8dfb108cbda46f99ee6592a36fc76306ca2452203d2ff2516101a365c75d0e66218c9d0400981d600222c0d02f03fe3eb2069c0d30b0243a2105c2052062082c7c540a7ac6e5cfa051c0a30c42029a344c039006e36022bfd62d016e15fc2c94223814a629a051c0a319c107f60fe8eb7201607ec83841fd8446392c0fe8e308a6b31dc61183d317590c0629a8301079e0f6452841c7b0e6071a2b2c565206e43940fe8fb4840f081c344900903f63ad2344c1fd040238ba312c6250d11171e34885c68c4b381431246899c0a442c33d91008abb1574872855d206e080473142079c9241bc1038f9c8a13142451440d38b02034a338ceb920e607ec80646458d065f72320c4d928ed13fe27f92368a2f007c01180bd05c2145a2c0c58127de3e840fc8f968c630434a7946258d1a19dc882420583fe08147d745f18d1a3eca2f7c68d1cc1171e34690348b8b459418180292531161e5e685e117a916060f581e7201915be0f481e71c49050e1bf81428acb511cc45455d8aba41bc0f48eb48abb07ac0fa8e488a6b294c54083d314e51426b1983d107ba29ea270c08f295110f677c8e14887336ccbc68d7285cb0b943d941498292629487343c3aa3e1db21a3d57b09c10b9690885a10b463d7a11dc30327a906761729139156646aa05fc0bf033a56ec0ee40bf817e0bc2069d03b03fa3ee205fc19d068e199c33180bf047a156c17b40bf85ee0d1cbda8663033a077c05f80bd01a6112c21c40d3af6a100c23040bfaf6a02fc2258534817f5ed41a3819d0cce198c64a81df020e08ec29d81e503ba11840be97572ac2022425b80d3017e009c09a40d383ba11840be81df020e1c0c21182e3026a140c01682990786399485d90a70642034a1e1c3c30d2200f4925419d85e20d1c0ce82f70cc650b4bda840308b506761788509068e0bdc333819d2f6a10f40f195730ab9142617b83470a1215922b5c0ef25a911e66d084791b69142605e97b50a1215722b2c2f10aca02dc2c483470cce153c2ac819d026a50c40f14565868e5ed4178942d08b9034e11580d28a13078c08f8508880f101c987455da89a0bc2201c5870b0a3502139c28f04e5054620181508a6b02dc29a4439aaa214d21a3c34705ed100e06384030871154634b8a1a8a535d14574441f897e495203cd265248a01e42d28f78868f0d1c94a81a3068e107c0868529058a0bc43358585259e291c0f145359d7a1db2294c1a32f6a4fe4210845a8873103c53c42e9a9661db2172c2e51ba60bac89342e585d20b946df441f83465ed49fc842108b90d1e2c496ed0b1213dc306858909ee02dcbda81a7083e0bc422e85592c160d1c21c845d05b21c14185813503c50d1e27b9187068e3afa284d57303c513fe76a81f5221113c65968b948937600cbae8ce488f31acc6d5446f98161784602443d820e610221cd07d29dd107ebda93f90841103680f81ef1da910263ba8c5c87f71e54a79430194f60f2c53242f786025fd2178c2f105ed0fde31f976487cb0acc56942f785ee19dc33f910887871a4483f8ed5203e49cc88e80e92ba90d3615793aa86931a2c34190e4868f154c23743018d0e1a2c341910085e319c417842fb91624f9a17bd2710d22443a178c6830d16442a147c6830d16435a139d21f0d22436212fcf6f23e20dcc8a1425182025da2119c2330c42188c64b4233995e187c670422f97164dc462b422b85660aac152911e844f041cb9142238402081c7cf4217a01e28aa0cfcf931c7a07bc8164149829207c40f78eb68293402c0fa8e308163062497540a1809e01542b340338b2e4eea007c03307d2003c1ab83e7006700cc13980b1014200cc00283c9044e0d7a058c0a10066003c2f280050bbe1154223822b26f662143c4878b2dae554c37c86ff0b9e5ee412884711c6e2a745498aaf03a20c1a050c00f0066028400283eb07925efcb7780b10f360d22058c34718dd0286ba9835680675ed400280d7079200142f285e7001e00cc22a8447016202842e6864f2aa64b340a486210f22287c73f82168293345c5608155170e332406593b10d263aca050c3c9000a17942f3800f006602c4bf78e7f0446111c22a80a105f6097a058c0b10f22287c62a8ac31a06054473f8193029102c668b8c531a022b040aa80b08067001401980d781ae338a019c00f0066067c00288a50f22003c01993cf033f194cbf785e70bca00141e48455088e39fc0cf80a1044718843c88217842e3152050cd1702aa02820cfc6532d96097a050d553199218ec4fd90e8806700140198d030f223402019d7b5001e00141e48455088e00cc315865d0142184c2f385e505e2067c0c497251cfe5184111419fa5d61e4450f8e7f164d02863098d1702aa) (ReplayFast.packedGroup 6 0x50941e9858092ef18cc0c9836505a251bc42f8861106a1ebca24897728aa58644c28797199e4dec65a4985ac3251542fd937b19a125de1b286330c2e184c65b937b19a21d8ca4589a291d30b3c47488b50b2e2daa4bad42325ee5b9a4b3c4192daa4b32499c3d307aa259c56b893315b125ce7ca856f1f59259e1e983d5158d16063cb8b3287332bc438c841906720fbc0638b3f14e20b441cc8c0f032618cc9ba8c052f564c3a1ccc7292daa30040659449106e1ec49a2890f103e18f42a386e30e961b1c1cc8581182d25160c9864709d25e6a38cc4170e322fb43cb8bea916f555417b47578c225b9238cc44b088e106420b844f128a22dc83e8719259a554c3cb8a7916862bcc5d08c3107ba032c75386931cb11c669bd93070caa18ac4b38af3187a2e84a1d8c4307ba1c643b185990c2e1d5a4b3c33912cd22de2258419082e113c19c8a7b18a625cc9bd8c3f001a1db436388b7187125ce20b8419128a314c5a28ba314f641f42258447259a554c61980cb0af23a74753836f27aa39c24a2c38f0896111c20c8417089e0d441a98945117e4dec3b6955512e629e45a18c53174230dc618862523ee4f0c39a863d019619441b88c4300661a341944973a6f655544b9897526f61894328897712f31e5c5a249778f2e30ccbcc8c44928b0ce44a28967801a1db4363897312ce25d63cb8a7a92e71e5c61c4967801a22dc3cb8c3e916f16543b18ad30bc222dc45988db0f2e2d146258ba30e521c2466d874b0d2634da4a2ca7918a630f45d0876f0ec630dc6248ad30b2a336c4594943967a1cdc533451da4fa056c0ec81dd005a009cb3582e10a39006e00d877b12991fce2a987f290a7214c5568c8c871f105cb50844b088e106420b844f07de250c1c789a107a626121c7c33906ca22e4029804f128a28444aa89810ec20a3439782d1132e20cc418884925120e3c987976303f6394a4a2c3d312ce0f4c1b2804f08460b444b987612c3a0a343978997106620c4424930325120e3c35b930f02c60ad41d088510fb62514b95969703ce62024b9c8b91311250e45c804f00a2111c20c844f06720fbc5ca836514ea250c16883312742252442f894d106a51244e98655302a27d24a1c365117201540278051128625e4c0a8977134a26b44ba951912e52e5645c833915e229d25c7d0dd1d5e07bc8014af188321e5c0634adb971e2b6c1ee83d315e12e3e6228b1b07a22f6252ec1130b4e04b24cbc45b08c20fbc9d1403389d2186c01946e18ebe1b8242dd4c90c4e2972381c2d1080a4ab442d89968dcf1b9c3814b7d882e526c1b34b6d993e1e5c64e49a9a80a4f2c071489b83be0774ac3945912bd1c1e167836307a251aa370c4990d321dd42cc84e91352578ca94889b0e0e1b823eac7d5134d2cae1b28b2a96cf338c62a878117cd2ab622d983308c1081638b87111951034e0698aad04092d962ca86f896a75c24120426587a209925a4c0cb1da10f3e1e783d917412d1e2ea87f326ca175a596c08925d12b2e0658835113e50ac3a485e28fa70fac8e246f986c21be4923478183260d8c1e9877d006a249437a970085d30ba4230433d8fa62b2c19e878096430b44a37875525792c760a08bf6963304849a990f927a52c4608092e09617112c22883be827f1a64168813e95ef0b444cb493381960b4449945fb8bf6515465b498b88ca127a4b6c34106651c0e38192a68eaf262c3be457589ca25b42ba88911132151a2e5c7570b952baec23903295bb33dc3218d048b031b2460941f78b02598c0fb81f31c5d1606a08910a84174b344cf41ed8b0207b40f98f94840b034c102820b27de3e5a556c1f904151c7e1d4871e860f184c18348c38c26230a102c1ed04090ede1b283b689c3039c270408981122ab256ac5e50bad2b4e31c943c95671d8c9f846e98c6a4bf21a6c03b06991b9e37486e68b971d7c2e54aad81063fe2555c4bd2dbd2aa625e957680bf017c3d54a99821a136c8c24a978ab65722548c3d530212a362d28b9a950f2f345df847d17bd29f63cd8a1894eb260450883311341276e34889da8cc7199420d866294e7174c0ac4583847254ba067c0cf0b06523ca484a6ba6d21c7c9bc459380ea01bc2c94a69a59a38da2b6d50d29be15b2517ca2f2d3629fa530ca612842031a530c0c72ebe29e252ed2950cd10ef61de979094a704241ac4a4f8706429a0cfc19f149e395c0fd8faa949f07a40f38e2294930dcc8a34a4782164afa522d14f06e63dfa520ca412185171e2e394bc94830e0c8504a31899e28c251cd7c9218128de7ca81ef1c7d28d6c39840516a528c6293955c94570af4bbe4a298992131c9304a1f85620aac8964005800a003206cc0d90e9241b2502ca4b1576272453c431786225cc418b4a01895617621cfc39f243a1d148d449ffa1721a3485b49c39a8617624acc9c322ce3fd41c191708173256405c49fb8baa350c3b6419b83362d1a4fbd141236e0b9c6f849db9bde46d4173913e93b30ad48ba49c3a2ce0dfc1be8fc893730224257497fa1aa29147f7495d9dd23cd41c38f4c927b0aac15882a52229249e07580f91d4d24467c392730b4a4942483c101120d24064809101098643ba480c4c7098243c2460c8c12bc2240247cc4c711f1241e2ab95c69203432c0b4816d1e3523e6261920e867b0cf458c48bf8bce)))) (q (q (ReplayFast.packedGroup 6 0x5f416f92c5017a029c003c1e3000e113c0439348814f01641f484e12a16068496282db11fe098c99482f5262a05f416f81b704264c541748669105a3c7c86793e11f72029c1b8945280b30b6c962814b00b1084e96282db02972c2c17d405987d24ca427082f5262a0b6ca8581a10e3a1c140be8249017a078c28c92c508c6145447f826309c6062416f82e30752052c33484170c560fbc21882e900b210e41ef821306e21a4c7f5421397522ebc5d58b2f0b2e084a21cc6931ff510c617183a905d207bc1ef843908621a4c74e44398d263a9a1efc2490d26256a0a5c67f04923b847bd93e1087210c41ef8fd51c66406c8098867054e052a21cc69323f510c61ef886513a905f61f4950b258a02f40d281bd026a05f4ad794d70a5a55543b6435d9b621a0c6d742f587d21384a8581a1258a118c16f82db11fe098c12e8031017a0bd429c95d7091258fc6c78b0b0ed90bd696283e905b623fc15f810d06ba2c2c20b844f05ea5554af3876c85eb4b141f482db11fe0afc05e871d258e16142ac85550dba0bd4244843085eb0fa416d88ff258a0afc086835d03424ca405e850105c606f428f82f5163249f217acc5f021a022c0ae84230752061c21c82f50bce2a8a21cce9f129a214c45f8aa3087210f473390a91f7243f407395b489c30fa405e82db293110f6077843d016a563c1ef42f585ea37a46e48d931b0e37841b8922c85eb0bd42b58e66834b06949f443bb92be0eecb1e44ad8e2e1df2147c761051d0e66131829883330eac0cc432783ea10ac191980e85eb5634aa985010a765282174c01b04173bf4bf4401b86720fbc2278419088e112c1c7871907320d9400d820b06a60d4417482f5117e1db436383272aaa1e5c5268a9514ca2adc3948579278647dc384874b06de242444186a483a31d5c0e84327953a2b045258a63156a0b441e987112e6a184430d96e5155d0bd61f784190e320e6400d82f5153a292c55287630b2a2b04531873d15690bd6225800d0eda1b1c1f7844f08321c641cc801b04160ba417183650eea108caaa8797153e293454a8a65156e2a9c16887290c4a15e48fb86970e12213c3b185e10b2a54a43c29101072e138ca18856b1bf10ba629d937b0e765b54174800d05ea1e5c54f42f58eda1b1c17183650eea0ce43cb8a4d1562299455b8aa705a21ca42cc86970e121d6c3b185e12a5220cc48484e30bc61d2ca1884e129750ba6b6a81d126f62a745608aa528825a8a147c72f051a4c12105c20b0036112c2238419082e113c147899b253a0d62147c2e905e9082e9bd907d2aa6006c38c8399088e106420b844f06720fbc10587850ca20a3c19382f58a124f0a147c2f5051e1e5c525833115750bd63ba8ac1147a293454a8ab1157a0b3c38784e926250a3e1ea87971475082e9bd907d2aa6006c2238419082e113c28493e0814f029c34990cf1f720e0c85440a7a03647ec1c1918c8037006c37196d512ce0e6438c838f0896111c20c844f06720fbc0538b3d0f0e1c8410589750d0225341478b35170e0f440068acf0bca179c73f428f85ea23d4663885f051a5eda105c76d2aaa1892053c6e32daa112c2238419089e1e14328820b12ea056c0ac876d005e00b40438085095a029c298420b8dc6194400d96d512ce0e6438c844b0832113c19c83ef051e1db4aaa851d0c0a2dcc17a80cb0416079c2f78e628c0b5b543b695550282082e17b860304161a34300c6931f69147665b8cbb0aa2330a147c6e30ca2006cb6a83990e320ce41f7800d051e06245c388f505ea217465b8cbb268e2b4a17ac2d12cfa23d2147c6e30ca24a74006878500365b544b383990896111c20c844f08461dfc3cf893f051e0bd4a0386e285eb067cbb4820b2d7a0c545438395072e052c349908d05ea4f52147d29d12461804479895f0d0e082a00dc6e30036113c1c789670e32112c22384190a3a189c147451dad9e5b9c328873716324f4c56a894d1cfe0f4c1ea879715bd0a3e00d844f082e1b8c14786112daa259c1cc8719088e10641f786050f0a180c30594590a3a50c40ec460b8672182c4b9814116da1c5c3118b9f16ba16242b9820a8c472cc4bb38bc28c170f4c2c488590415181622796d512ce0e6438c844b088e106459e92b50b12183c93e894d07a621647e098a330bd0a3e37f86010f0d006e22786e32daa259c1cc8719088e106419c83ef2dca006c14789230c0a182c31086231776322c3768b548c17113c223841911350a3e2278419088e1b8c4b3801b0f0a18acb7284172daa0e6438c844b051e182c4ba895f2c7a062449981a7286253d2305d6d5116e1db2147c44f088e1dec14786e32daa5b94006899b253a579c1ac94010465006eb7287870dfe182c93e801a8dc71c641cc838f0896105c1f786e28e7b0f4c39e46ed87a65d9a371c6ed11b623a43ba8d0119ae1b8c674876329162b4c4598bd919b633ea371c72905a20ce49bd8cbf2ece032ca24863d0af220dc3d89345121e151c371874b0d8e1db42f285e71cfe2b6a474c6ed11b623a44bbc79719a923a6474879719ce286c34b8cf891d30ce49bd8797197a50fcbb348db96f61e5c5bc46ed8672064c319897704a623a44c48b6b130a2e1c5678597118e23141a98351116a236c9a386e50dda50cc5b9937b117e2d8c3b6857930c92626319819306ca) (ReplayFast.packedGroup 6 0x2fe00f80be8593007c16442e1803e301a165c01f2c9108f600f89608343007cc1640b9803e461a050c01f2309022e00f8ebc80eb007c9974073803e39fa038c01f1b8d01be00f808a80ab007c6a0405380a6428c5204053914a3eba027c04f0d2217c2027c601202d00967c781ef1c71008e72981fb205100863898518803f00942c9801f01720094038806f00aa0084027807300ea1644bc3873b26f626b4b8a81a12a72008c8cc813500a3076c22481e080470094a9c8516803f02e4012806f00ea01442f586290a2a149c2928591117201cc03a873b26f64c1cbc387890e0a47241f782cb0dba1db447e8053003e271c0508a18803f007c0119539071e0c4417040a18c222544501898d01861c444f889b080a70b2c1f783c9088a0ee44e389b113c6254493d8a1880a301540278051135a27f43cb89f880a3009403780750b21009605c8055009e08f405080250ace0142012c0a1004a1e5c028866112a90096050802500a31e5c4ee40258e76195432d80250f2e15ac02889a1028227ca028c07300e201d40f2806f233227f445c805300a23e6c7e781930b09028601288b900aa013c50589b113ae028439d86550cb619842b4862b13f227bc4a884e3133a064c2cc875f2e3a54fa11ec23d0c0a009445c80cb061e282c4d8899d06ca4e6c21784fa861f032c45c8053009e15e43cb8e7b0bce284211ec23d138e188c11ec30f0bde22e402a804f06aa282c4a884192ea608f49d889ef13f21a4c348854486ab1e5c45c8955142226044d08419051a15fa187c1a104aa22844a841a1938e188a012c60b061e17bc01281a10cae17e20d0c07100a6014403981a125060d541d389571fb5195e012860b0bde22e40278657129261a44e980cb0af23aca32bc0250c160c3c2f788b900a601cc03a828d22f21d0c36e9180804b182c18785ef1172008400f8023004a282c4be828d0afe61a4bf6460b882e182c311ca7d1381182e20b89c6861f267418784170f3a264a187c99d0bde1e244b4804f0e76182c4ca894701960c3c75945ef8bde1814311899d07f2102c4e081a112a1188e30285ef0c46102c3cb89a08c472284305c1a1138d18164be85f98f2e26022f7c5ef136225f41ff899c8bdf1e5c4da898107fe26821aac06f00e6068494183548aff0154029804f0afd179e14689a08b0b313c4c8828d12d508f612a81a32e490686027805104aa10540d0823c8aff39dc8bb853f22f115ae02a804f0af215f44ee8a6d139914d61f594f689f727bc4d289f889ef1d8435c44ab83be5cf40f143cf86c62caa1e5c71d05b21c1214bd6e3262e12ac38d82973106053c9db4301a63218b462140a798a62f941e88b248137033c1e4809b00865ed432a84fa81375ed404d84f70caa183c1e785850ad6026c63885e3176e0f2c9bd85350bc2003432a80b70346069c18081350c7215fc05343cb81365ed49bd83cf0ad6026cbda86550b0a31c42f183cb0a6a17bc31c8c510601026e1e7856b0bc60f2c2c285892f6a179c04d8651001a14d46388c5b0bc2499204dc3cf0b0a31c42f38589079e026c2b585e307961614631861f13d649ac29a863d2dea0c022f7c00d14de14d22f3c3cf0b0a15ac63886110bc6026c3938c630e1a0f2c3ba8b5105a21cac63f4585879e15ac3ce85e289f7189cb04940b0086161427d84888797608c1e5986e8bc72f941e58c848ad70f3c57e8c528abf195cb6543cf8f360f3c1e98c25079e0f4c70943cf976e1e5c1e74559a8b207821e7cbe5079e2ed22aac2d10dc114e652f8a5714aa2964bc78a5a87eb165c1fa452d95a20f545c9451d8c2617e228cc59709ce4fca021d40b2c12135405e94dd2aa6010a203c3650eba101a270cd0515ba20e2257c7f9263d11e68588e8703d24122231d0551fd207ec74c443d8b2e1d741b086e6887340040f390da88671944006413f8e5e04fa218c7171acd0f7e26e807f275e4d3cb8b85590e090e6e08e9572864b543ca4142fba6be0a6a0c2c1852c5a17a217ac38302c2521a174c09130f9084e26e9476813f027ca68417d8aa64fda02cd45903c5001e27082db07d2542c0d081a50e3a0bd438288ff04c6001c87c80591246174c36293d302a5052e1b0951280b3138416d83e92a161c7417a8705017a4c540be82df258a001c1cd81e30a2a0162053d20106e23e0202cd2c507360684ad68624800f0fa499484e105ea4c5416d950b03421c74382817d258a0b7c05e8059014e052c00381b705d2105c334821285d34b1445882e8842702f41f484e12a16068496284631aca140417183a92cb22534b2d8213016a3a7c3e4837108665aca174c3e92652138401882db11fe098c16f950b03421c74962846305ea1c1498a817d029602f400381b700b2146415f82e305d20bec7708d65064a3e6428088cf0cd2248c2d883df0dba250c4808431016a4a1c3e287dd0fd210f421c8f11054e3c3221cc4390226434caca90c4887b3eac1538fa688730f6c0a38013072a169486544319af236a46c58daf1b4a2a321efd72d0abe5a040369287095e223c6d48479131636aa17dd3e725890ba61f492c505b623fc15f86ba82974c5496280bd07d2052a053c3e909c20bd498a82db2a16068438e870502fa0b7c96280bd014e052e28a955503c620f422795170ed9029e1f484e105ea4c54a8581a10e3a)) (q (ReplayFast.packedGroup 6 0x27949be81252582332c1f794812fc633d201ad6890069024e1d4807d012601f468b87110c362d9a049c1930b2e1e5c5f48b8b06c651bc43087af272101f63008ce2804300846718601004304ec92082d50042165c09d861908fa17c403e8261065a16b409392a90e26139c04986c70d2e1dcc2f582d704de33345128c1d0e7251d41b086bf19ee1234a9b875b0ec6235c44888c510ea2344438964709c211a413680910fe909be03e8261027600842cb861904dd0b5e010813b0c32165c03e82611a2a09be13782d685ab165c09d8619004211f42f8807d04c20cb42d687130d2e1dcc36482d506d60ddc9c788d106da345c507892b27290dde34b892d10ea12b41b08c1c85ab0b542f8432d914e4c8416bc6232c8d0b5636487611835098609d809318ae0984456938f112a5e7c62a4261827600842cb86190126315c137883908fa16b42d482d511262254441892d04c2234216ac61908fa1c4c27386750a1d09be23e88c7118a1ebc9c788ab125e23442d6826186ea12b209dc099196102b627584ed0f41024e2f880210bd6098434f813b124a024c64d8cb32d620f4c3be40938276249445388910be20984350802104de1a7c01d836300fa0b8c27383d919ca165c30c88712f4e17bc2d4850f01e60dd42658a250f6a4dbcac080ad01264d6a09dc5f104c21a84010826d0d3e00ec03e82e326420b54273832d13d20b5c672861d07a60f64886813b125a06540cb859b08610b5e19689e9004217c403e826105aa163c350826d0d3e00ec1b182e30d2e1dcc1c48377101a166c2ce85f30bda3394273836307a60f641da892d05ae10c644a87a50a1e144c3e280f301590dde4f484e726421d3c672861d07b217f44968195032e22542878513099203cc1bb958087130cb44f480210be201f413082d509ce4c84350826d0d3e00ec1b182e30d2e1dcc2cc8ce5101a18741ec85c10bfa24b44048195032e22543d2850f0a261f14079958086ef1f1443987a5101214f435784a0865b00842f8826105aa186421842d586c61a5c64d85970b1e1a8434f85eb19665ac41e987810efa2a2c49588ab0b520b5437a84e9076a324c2fa9473193632ccb588ca10cba4bbc314924e85ab0d8c3b985970bd65ac41e9877d12564c84363927f0b6632843b98bfd28ba32b4a3a862f1925098613082d116b60e24990826105aa0b5c37a86e500420d8c46189e913ce339430e83d307b224b4495938f10861a9c1bd837708e605a414a8117022a17f214ac7a72b11098601082610b2e145c14a892508e90a5613085970a2e1c4c27389e713d216742cd802106c617c434b87730b1e23ec672861d07a627c43be83b51256065c42197f906f60ad40b4812d0fb220643d087bd0d5a0df4196829484c300841b186970ee60e24130880c8713008446b89250712234423acce507b318741e984ac8713326c65982f386c60f4c9d4426180420d8c2f5858f04c2326c65983d30e225ac41d7877d17fa24ac1c088432ff109862f886970ee6139c38988fb0d5609844618ce484c31c4c3b9869709ce23ec390802126420d8c2f886c70c3a0f4c25685fd242624b44958195032e4e3c42188d10d4e0dec1bb89e919be11cc0b4812d0d821f6414182610f4101f62f880210d2e1dcc03e80110b2e0f644e889cf161230bc38a827106c60f4416785690bce4ef4bd982f30566102428c80af02521f141bd89c5103a21144208195271e163c40686a72a3611d43d287bd07120c7c32b45e787a20d8c1388715105220ac4418843125a1a9c1bd85a7092a32ca204c2cf07a20d8c13887150b2e1ee43d587c51032179c093860505e620a44128883108610242c78377076a546c0cb838105a617fc32b86a70f7e11d43d046578d620a52302c519015d179e16783d106c609c438a89c5254a065c05745698d9a32c228cc3d1012213b42f343d980fa004401086050a3101f601085eb07b201f41f386150c521464138860519ca0f7489d827f2a165aec0c485692219181613887131185146630a8b150863146433d89e087b3008464d8b0904e210c46328cb307ba186c1f385eb0c5244ec13f950b2d760f62218c79d19610f660c4856925d501f601083d9162a31cc672827107ba187424a892b108601f21ecc71300420f643028b0287b3195c01085f112c62594594861908fa1c4c27383d90efa10c4496892b271e225445588d10a26372c2f7826f0122132407993828caf1c4c010860584e2230a2f8c605013217c2311c18927d1182e32197bc8c0b17c427386050c3215f492146058be218063cb8ce48be3338c2f88cb08bf35f4c24a45f18b2e139c30c8941123a19d492145ef8b2e186423e97a702d616a2010cbcf0bde2f0430c93d70cf600822f7c677179e27845e045e78b2e0b3c1b189c5076a217c430938f0f5e4a142d385fc887b192421e4301860230f22c9c5930f3a50722c9ce131849161638b97b08aff25e45a1456b8b2a1a643af92f089531ce425445698c662a8454589bf1571159e31e8b488a33278433b80208633175c2a985d883ef1a440fb4297a3da0eac82c40bba62e51d414b92dd145602ec18c4517992e1e5c64c44fb92ee335a201c4c70996496a1dcc17905c10e9e21d8a3e803f58540064007803e001a1c7c01f1531060600f81808517007c1454355803e22fa187c01f0805) (q (ReplayFast.packedGroup 6 0x533419080db1a3508fe6908d3109aa09b447887db08ee355428f848a82e3528c69882a102ea010469e869d0d32087c10e8d491a3603ac19195250fa2207444482911a760aec3208d4704da3562020c69d0d32010426a810d012e351c0b88d3302ea2fe40458fbf05420afc6ac8d3b1a7208fc6a9826d11de23c440c8811052609bc1be8d211a92087ca2c423f847e55d20b8c041012e351c13f95bb1a421a446a983b91bc60a8415f8d3102e234e213fc041047e1a446a9423f82f20ee404582a1057e356411f8d38812f0b1413f4041812e34cc6a8804102af1a3c6a94041812e34cc0208d471aa2135c0ab87651ab1055e0bc80f700ae1a7434d82b509920b4c69c82bf00de52c40828d1b1a32011c01b94fd011e05b43d0811102ad0b4e15a803b02da378cadd8d311a4205c6a56826e812f01046a386990d2e025c6a984d7047a01c40b88d5913b20afc69d8d39047e508cadd821f043a34846a48d1b06e60caca66423f80761a6434b812702da60e44464097821205d40208d471aa2015c263823f1f7e01bc69d82a1058e0afc0258d591a7209b401d88f7119a01b428680ed1a32025c68d423f898e05d434d869909b213346ac8d4f04da23bc442849f22b216c4b0d8d5680830b1411f804109ae0b4c699845712150b4e1698d52847f1da411f8d5285a71a3c6a8427f89aa0434020427789860982137c69d0d2e0dcc13b4075858e01d2136c6990d2e0ad426586d284c31a6c34b85a5090508fe6a8810903371a3c6994171857201c20b6c5d11a9e013402b8127097e583a0b5c0f701ea354469e82b905c105763498d50824f1a6c34c85b10ba2353c25f849e80d30a941548d3d047a3562033c69b0d2e120c2429773096e1404a138d5080c319f46ab405780ae34cc0b08d2702ce34840b6839b1a8d015e02b94a31a4e057c0d88d2080af0184034869b1a62015c6a3817102d2058c6a98d211a4e4d5ca2c95bb1aae079410e85b10ba2346c6a7805b8a860c9202bcd3102ba34840af8d2702d6354c08a805b00ae1a7434d819b1a32040c03388ef0f42025468d821d024d019e3b58d5900d2019c34c86970da5066e698815d1a4205ac6a9876b1ab2045402d805700d2019c34e869b0d321a5c04887a311e21b4a0aec15d0336349c0b287691aa5066e0e28d1928b20474af981e5043a09546a48d1b27ce4a8c69e8d3905ce5f5209dc1c51a3104a60d88d30824f036c01392d6818319c4060820303fe389a060ce4104123e5a05dc7250e4e3332058c42f0282192c24c85ca815b168c0094093858a242a03ecee906de3b8a03dc40509d2191c0c997bb0ea61d343aa967a806b1cec98a402180f600d40108007301501eebda80bb015a01ecbff8d1680f700d4056819b07ce02ec04983dd006a02b40cd813b092a24b4415938f125601f4bd2847b0bf20acc3638e8f04e2165c01085010ee602c489d8127036e07240e6903f1e5236e40608129012203c405787c511121ee436a807b130502c61ee85970ee609fca8596bb018202c40c48abf0c664baa0cdc19b18a902c62f592dd04fe577ca8596bb123202c2093c5f9067211841c8972f06c21d1460d40ad8276024c05d807d0b2e1dcc2f580ad07ba17e424a86c7125a24ac492882b26424ef437a82cd0bee2e243648b8516821d6c5ba947514ed02b609d8093017609c401a807d0042140462b8d17171602b468a9599183902b634b87151a2e1ca4166818d199a049c0568c1c824f165c3b98127183906363b992f8815b0b3468b8729144a288413887150d2e1dcc4148833118a202c17796bb158a18cc2059455120a25b40c68289026602b43e0413b8c2601f205dc0bb164d049e441875b28965ad467b40c1a732517460d40a98f2e2c9a049cbe70f2e2fa201ac07d006a024c5f38ae30e120ea42cb86970ee65d945f4861b0efa24ac0549527122902a630d83a90ea213c45484093812600d403e85970d2e1dcc1b180a9164e5ff450e871507a20b3c68b861b0efa17e4bd2972f15220bcc496892b08f60ad4406882b10860e04bd982d306f502a60498035075201f401085012eca02a405dc797165102a630983630b2e1a5c3b987070152163c406951b017620a44158843125a50bc72f8381183902ee054858f2a36165c34b83630ee6203416782710e12209cafe97b30c0a1f24435841307025cbc5c540a9859e09c4384836311ae209442093a924b2512cbd9837b144a1b3436781290811024e03e80350f3a345c1d487110c364e143be892d10561e645f38b272ffa0d8c167972f1522109417640358dfa008438e807d0b2e1a5c3b9809322de00d45f48d1719120d8c38483eb17160b4430980a9106a4cfc4f28ccd01820624093885d10c2283c3d794552ad618ac67b937701763452093cb8b17d20ea4b8588f5300d030668b825507d62fa405e869703b20494060865d19ee520445395371839030605e825507d607649608b8b0e522d4c11f83ef0182307419995ed0672345499183110fa60b64aa440a980fa184c12a83eb00422fa41b180bd0e3a165c42f88ad118e5adc66680a9024e076409292c1290216b42d58cf708e2177c32e96c70bb6534411f412783121c7cab74035a71a01f430d87110042024c8b780bd0d2e0d8c1e9877d125a24ac49288ab0b1e00d40c48797190e0fac12a8b8903b2) (ReplayFast.packedGroup 6 0x3dc69e8d191aa20e3c52e8d471aaa09bc29385c51a7102ce0008d2700d2245c2d895930fc6012402b806d010234f40598d49306634c4c0d9359072a108c0c28d46816703fc0008d272b26044c0a183871a8e34ec6ae92dd1ab20abc69c408185620acc6a3876b1ab101a60008d270092015c0f381ef03e234c468d8d49306634f407a806d054a0acc1558d3b04c6356200ac0131a6621b43f180011a4e005469081130b4a568a033c5bd0191016e07781b91a31005601e8879002634cc00a8d31002634cc0de86851aa900563f280011a4e012434e869b053604640b785bd0f42355c6a7808d012a024468d8d190ac203ec06f401390f200f400980151aa6169401d8d20802b2204410805f10fa1f14436803d0002349c024805700b6354400a80e5021203f4081806d1a7a346c68c8069055656a469d8d3905c6553200ac05b1aa2060c440882100be21e4442803d0002349c34d869900c2353c059849d1aae14ec29f801528fa346a030c86d11020004693804900ae1a6434b84d124520a8403680ed01f2346c69e95f13072356202dc1831102208402f8879110a23340008d270d321a5c08584db00de55d415085b10da603246ac8d4f030251dc02d405f8002349c34c84c30982131425c8d531aa235646a781830216084c0c0805babea00fe69d8d47054634e2009c86d0fc60004693803f0026348201fc879007a00ee0008d2700921a7434d81c503623464698809102321e8200ac0011a4e012434e869b043608946988d1b023209fa000c03b007e355c00a8d21023a00046a794bf1aa619b4020c1c91aa9000601d80151a42516410e8d1b2b7616c40f2803f1aae528c69880011a9a1a6c25c805b01ce04ea00ac03b294634c40ba80011a9a00f434e869b022a01040f2821d1a36011c04a87a10f4621e43e782771aa60054aba8fd709a2354499c8d4e802b00046a6869b007a00eca518d31022a010410e8d1b008e1a7404a87a110f209dc6a98015111e1a642d885d10192353a020c03b294634c408a80011a9a015c34c947f0b62010444380c91a9e17446a985a529ce09da020c03b294634c408a80011a9a00f434e869b10f609dc6a985d100ce353c2d3804d1aaa1e8c04881cd1a3100fe01d81750002353434c822114e65164a3f88dd1a9e34842d88d53097a262cae08260807700046a6803d0d3a1a6c699803b03ca4b04690803f1aae08dc11c822d1a363524698804701d2025408a87f50f421e8c40087cf26b20fccacd403f8cfe34ca01dcd3328b234840008d4d0d3200ec6a984c30cf216941308d5710f221b444287e32bba568c698811124fa54242d8898b1a9d00ee46e800a800300046a8803b007e34cc347867d1aa623746ab403f807e34c401d94591a42010469e940f005a02046ac876700c2351c40a95a10fbe017a040c03b28fe16c40ba94591a4200e40208d3d0002354407c869b0d321a5c15984c90e8e05b43688d5311de19d44428d57093e29cc6a74061805a34843b38d47056209bcad08d3880bf56dc69c403f807600046a894a32b5a055c699403b8076354c0008d51007e355c110819a807f00046a8803b0cea354a01dc03f007634c201fc1e5000235440208d3d0d3653c409092f71bc608a46ab94bf1a9216c468d8d4f064652543eb803e807700ec69980011aa2017c04a806080bf00ec69980011aa2017c030cd1b046e018202fc0011aa2010469e80570cfa0c9c6ab82391a9100ee0f280011aa2010469e869d0d361a64a51821f044208746988d491aae346c1258323008e02546a78541297e1f3c088811d0f4600e46904001808234f426a80011aa600ec6998bf929460a84698805f03ca087c10e8d491a360c8c0758095019a1f444398813103a020469d82bb056e0af46a38d391ab209bc09395bb1a41017ea5184d525ae516401783ed090e147c0f0403b8002354c0bc84d50bd200046a985cf001719fc6ab400189aa010469e805702e234cc005803b00025164690823502ee351c11f82b101ea013425e805f0f7616c43ef85e102b60444ad1405f8d361a6425e805e846b51640379353020e076201dc039006e348468c8173020e01ba000c0011ab2132c0208d3d056605c469982c9047d00060b88d33008234f413380011a7608d46a7803b05920aac131cd3904c6568201dc03b04da34e401895a0859301340f280f500ae1a6c34c87bb0f56201c442849f0b6216dcadd8d571a4208e46a4842b26b109b601b85231a3108d6235938129f608d2000c2a50001099e0b882c91a6508d6ac886bd04ce11b438240818d3a1a6411a400b808234f40b88d3301020214150800b04da35641098d3b00020b2625e823f9a9e11aca5c823e846b0a4418f83211a9208d468d426d83ca0a8407a80570996000469d82bb1a8e10ec13688892ba500060f280f500ae000468d8237047f19e46ab400180961a7434c83210522206440e87ab0fa20004066400b8542021404081711a6613540208d3d0d3a1a6c9a9815328b234c401381111a4208fc01c8d47059236f46ac8d3b0996012c06d800b1a3609fe04a87a082e313540208d3d00ae1a7434d817517f2528c08582a11a6205c4a079459004e04446908039047e351c1648dbd1ab234ec265804b01b6346c0758095252508fe69080270d321a5c11f8d590586084c69c8d3b06e6))))) (q (q (q (ReplayFast.packedGroup 6 0xb8469e82b10556351c2818d38802b017c0098d4d0002349c6a98067019a34640368d55234a353c25e80150392223c69987ef05360282066c06700be004c6a680011a4e53040e281b91a9e34cc69884bd05f60052036c6851a6604a4033803700be000469380490d3a1a6c08c80910f461f9c02281e503fe07ec6ab956d1a35019e2d8805f002635340008d270b7616f46ab817d1a9d00de0098d4d00be00dcab08d1880c316c49ae405f80be0574699405f802635340308d5309ae35440008d270092015c34e869b0306019c698811900da346401b80f301221e8c3d087c100be346c07e806f05421ed425d96172e72353a02fc0011a4e04640fd805e80db01b40e28d2081930004693804900ae1a7408c80390d360a5404a8d1b025a1f64442808d0d3250dca5b81e51aae5bfcb2780b38a76128c6a7406d802635340308d532d7a00e40098d4d00c2354c0e68d5509ae0b2c150810300ce34c40c18d510002349c02480570d321a5c28d806d016655d494a85cd19a65004145954b161e290c6ac8d3d067e048a059cd510cde355a036c0131a9a040c26b806d0002349c02480570d3a046401c869b052a025468d808d29fe50da036c5b12ae9019e0db8d510d0e3552030c68d1aa1017e07680131a9a0004693804900ae1a7434d87a300821f9c29d853f028a353c2d893f680831a7434d93de802b1a6c34c85bd093d004e34d8697002600546a984c304ee1204690804100c1016e32985d6808300546a986970d36004c26184830b42355413b8d210002349c34c81bd1a6204640e48d330016016c0208d4e80b756cc9af80668083010400980151aa609dc690869b0d2e130c2408501090616846aa81c91a66002c0008d27037a34c408c803d0092015c34e9505099e28c468d858b1a320f3404a810d0f461e8469e87cf0f6a1f04c13833b134d010600980151aa609dc690869b0d2e130c2408501090616846aa81c91a66002c0008d27037a34c408c86990a762aac6a795050aa6346c6ab85bb2b2d0056009869b0d2e01046a884db00b634cc00a84810a02509a00ac0411aa2136c02d8d330306042c03782a1002a348426284b900be35646a7881b030257d44088d4704de34e202dc0411aa2016c005c0010016349a02dc0411aa200f40008d270092015c34b805b1a8e0e3c69e876b01ea35643a284c507c9016e00a8d2100260004693869b0d2e016c6aa85a70906163406a9437098a353c1c185b11ab23a6c69d405b80823544009869b0d2e01b468c805b0a0212042628d590166108c21d825b1a7902ce34d8697002601b468c805b0a02120425c8d4f0082354400a8d210002349c08997f1100657344838d1a80b703bc0208d510002349c00a8d21022600f402d84c5097235646a786312a0a34f468d843b2b9a1822036c0411aa2136ca76405b8002349c0248057074e016c69e82b50c62356202dc0011a4e012421f91368083005469080130d361a5c26097730902169c2838d551a3207343498d32802b004c01e869b0d2e00546ac84c509020104699805b1a8e01840008d270092015c34c8697071e34f415980f500da23dc034c7450da1016e0208d330d361a5c00980151ab21314240848302fe00f40008d270d320ad40598d3d00b6354426d810d05c23efc15f8d3b1a720a8c36988f71045010634b869b002600546ac84c50902071468c850b008100560bf8013007a1a6c34b84df002a1204241850100d235440458d3d0ed6351c05994271a6502ce15880011a4e03d421d861f2baa3554050c1bd1a6101a634b869b0026005402d848080c3354402dc5070a0a34640e98d54802b05fc34e869700d6130425c8d511a9e022c69e80091a66017c085881b2bea204469c827505ce04ea004c0011a4e0024005c1e703de07cc6988d1b08fe355a004c0091a3604044b8800a801305fc0458d3d09be00046938015034251dc6a380091a75005634e8699020e346400a8d3b06421f5414840159536154c0054013807a0004693888110f221ec43688210f9a200c3f180131a66005425b806b00ca130c26084c50972354c6a88d591a9e016c69e80611a42018c08081071a3634640f789a72c020c8429d8a9b1a7501863f280011a4e012434e869b022601843d081e503de02342148d1a80c70004693869d0d3205fc0d094771a8e5f8469d40618002349cac983db26b20e4c3b58d4680b7005425c8d4f098a35642608d510986354c25b801310da1f8c43c87cd0002349c02b810d011605fc6908a5d1aaa5554a768907257e14ec68c8d1b129a580200ac0131a6621e43f2886d007a000469380151aa601a40318d2102fe018407a80f702d6016c69e8d511a7634c41c782f51a8d018601e886d002a354c0008d270092015c0368061010234f2030c0011a4e012402b886d007a01b415080151aa6018c690817f10f60b846a880611a3652c426f8d59303a0abc69d92dd1a71018600a8d5300c634840bf887d0f8a21e4442803d0142353c0308105309e3462050c69b0d320332031c03d10da004c69980151aa621ec40188790fca22140008d270092015c34e869b0d32044c3d0806300da02cc0408d1b1a7a023c68c81050192351c1c780a11aa213446a780cd8a7e1272064c2ad054e34e4b938d3a80c7004c699886d0fc6220440b80011a4e015c03180f501de) (ReplayFast.packedGroup 6 0x30202ec045007e0dc40b480610212113c211833900ca0e0c4ea87df0fc21f1c42b83a130420a8488c8067260220c494488f506b20b8c181805d1b85019e39087330e521e245f3406586ca1dd41b881691a523f2c1538385074221443ed89bb02564c3c08b929e808b00fc032806706e20112033c06108aa115c227804500760afc96e8959298a503a032c57f00ca019c0308457089e3fa422a91df0212011401d83d3036e0afc52691ef02821a0c5b9835523d9019e0308457089e115402290551fd2477c01d83d107a62b3c526830503fe118c2b191f080cb018422a844f08ae15fc01f810902ea528ca3f940f0222019422b844f08aa477c2bf834516660f4c5c340658b62477c3c585cf14e60a5c8f484bd0eda22f403a85a523cd0186227845500c20194207840b282e6022032c44f08aa018402f80650f2e505c562406588aa113c02f941715850186031806114c1018e20584010afd01863cb8a7b07fe293202fc7910f262b0202bc79313d901162c08b3480831e5c530403f88aa115c227803f2946010446f804504aa0f0402b8eff1e6a017c1d582bf1e4615fc1b7840b14a1015e227803f2946115412a940f0782009c02284570082237c084837d1e060eac06d80570afd017e227803f2946115412a940f078200b422b80450082237c77f8f35075615fc2058a5106de09f4791405786fa0cac706404588ae113c020845511be00fc12a844f294611541e0947f08ae05d40228f6b0eda022c3468f68808b042422785cf06aa3dbc3c5835107ee1422020c03f04aa503c01692da807f115c227803f008a115402092dd00be015c77a8f5480af00fc15c807103060b8411e84d709a212dc02b989709661d0c0308ee300fa3bbc77886a108ca1b5c478881110f609e424082eb0a0a35dc0e68ef680c31d0c084837f1e4e3d3c7a886a10cf61b5c7ac88ef00c21f343f88f031a7e0664706808d3055018634381b71ead017e22b844f007e01142ef868d00ae1db412b808a80af3d4c1bf8ef2808b5dfc15c845508ae113c2118f4d1dda058c96e803b1e560ab41d0885511aa01147b5876d0d1a1a0c33b8f691eda3dbc1ef808a808b01c40c182e1047a135c25b8f691ee23d9c3a186d680833d2c7ae837f1dd500fe4ae803f1e720e0c776403f86fe0df4772401592fe005201dc88b274900de05e831125765b0c26a8072802b45f44bf900b070647ba009cfb50b4a3ec2005d4cb2bb9002615d953521f1000602f80091a4200ec6a98067002a002c69980131aaa168c0008d190366032469840018076354c0048d21002635542d1805f002a002c699810b007e019c0008d27022600dc02480570d3a1a6c34c80ad052a1f64046808f110a346c21480b301b9004e02f80131a9a135400a800b1a66147c085858b0a7600ec6a980670002349c0048d21022600dc024869d0d361a640e68d190082353c25188870f4602440db8d308083017c2a980611aad00fe0f280158002349c0048d21022600ec6a98067008a1f9c0098d4d00be135434c803f0a762aac6a785531aae018400a403f8d361a740008d2700123484089803700921e8c3ed803b1aa6004c6a6805f09aa569468c80ad011e355468d851f234500ee004805f00c6010401f8d1b0076004c6a68c2904a1018e020803f1a36018c6a7803b1a32004c6a6805f0002349c02b95eb0962124428f8d31044a35541748d568083017c01f8d1b00c6353c01d8d190002349c0048d21022600dc024869d0d361a6429d855b1aae170c2518887111e1e8c3f78091122e34c40f280d0807f018c6a7803b1a32000469380091a42044c01b805f00263534024869d0d361a64073808f0f521e8c410888700ca14ec02084a3007e127400581411ab201ac69982930306042c3208d3a80cb1a6c34e80011a4e00246908113006e012401d8d19011e1e8c3f387cf0f42018c6a7805f00ae019403489172b26269c24784f5050a34ec96e8d3901020ab469e838f1a8d01a602f80011a4e00dc0048d21022600ec68c80490d361a7404787a50f8a002c699959d2bd501960008d27001234840898037009200ec68c808f01ce017c020800b00c9018e01d8d190002349c0048d21022600dc02f80131a9a012434e869b08d657946ab80612bf616c40318d1b011e08249b0406380d2004c6a6846b0076346402f95e51aae0184afd85b1234a35540008d2702025714280806303ca07fc5888d3080d300ec68c805f0026353423595e51aae0184077806589fa34ca031c0091a42000469389170fce19cc9b78d332c2e12c469840618002349c0048d21022600dc02f80490a76155c68d80e7011e0824020403f8d361a6425f849c8077017c00995611a9900260098d4d00be13540048015aabe3462004c00900ca004c6a68015006e017c01f8d59097e353c8d2846b04d63554af285011aae01843e0803b0ce634ca030c05f015e04cc0488d1b013e34c201fc765002900260368015006e004c6a6805f09aa0004693804900ae1a6c34c80a1110a206401f8d3d01e21edc46680691ab2018c0858d330012353c030849e80d301b434c869700d100fe00a817f0026353402f84d50002349c34c838f021a0b847df82bf007d02860368015006e0004693804900ae1a6434b88ef0f5603bc0788d331a7a08f43698d5880db00540bf805f0542)) (q (ReplayFast.packedGroup 6 0x6643c5801b00f906663cb81e5018e0b4431581a10c2e22d40cc937b286906863cb81e5018e06841e98bd717962f74328869714362f4a0d0c62b0f2e079406382d1267a21749a09347126207340d0932519f233643288ad319d906863cb86110c421a2c05182332daa32d4bd1870280fb1e5c0f280c70f0e4c1c37f8199034201f43088607014501f6168933d268224c41b284052e6a4c9403e970d19f107365e58bdd0c424c920d0c6ff07a60f545eb8adf0fa6183c0e08606833310143cb82d10c6606643bc83d300f62f120cdc6210f2e1e440978ce28333185c47141859242047200ec579003905163b9814482bb0574b4690f10b463c5a0c1cd01190a314c5608ce1170e0fd4664418191ea1fe4a9f417188161c8c0b8417d8af205ea0b8c36502e105ee3af806d0d061512021c3eb008505c650480ad051a05c442541799a5a286a0bac92111b24e620b8c7452f6d05be90d8749235d05b6167938b0ea649da066c15902b60214017802d053203320b5c7630ede05120b4c16910be231c4a2416985a22b2a03ac71d017a0fac0ef81e104ae01d429a86fb0a6e1354ad8405980b215620aed68d0b42169c78d41579222055c92685a71f05055e2d185a11ee9042e26e810b00dd04b6096868f0cfa3b5a0a2c36508021664b8f860b0b325c720a1c1f503d638ea09dc1b724bd04b676886791d9904260dd81088257503c87c8460825329e40658c30824f15f4a69412395aa015208ec4b5182104662b898570cfa19d478d411782be040a089cb1d18ed04260de80be8207012401c93c882032a043cb8a7e81fb165c37c40fb9a06008468640f9805e503a07bcb3d0f2903ce74287491d4d03c6bfb913306ea4792077c1ab0c510166a51805881db1ecc67a40e9994e600465940e781ce32f43168cb881cf18d43178ce681cb0c8421a89b326fe148206fcf65243e3ffc90b82e51551037634b836107f903567fd87491fb1034626e94ea819b1b14afc86c081935c6c2bf40c183860bc2059c0b301d64cd2059ce8501e235b2057d17b28fa39da056c36505a21cbc14693ad26e6544c47681fb2ea9029e272877505a2510c39a88e6814329ac117409f83ce1a3473140958eea1b7a049c7270ae902460808a96811f00c4254408d897a100a040c44b012501f6385820480eb00049a4407188b2000422d406d8c5e1faa035c7731565019e1aa89fa80bf43047d68383213d01060ec919b03c500ee68780211a09006600c805e8003019c0008455089e505c01d8255006f010401b403b800200ec5c88797172500ee033845700da1db41638a530212113c9a5806b1a86022c22a87890e76000412a80c700761764b8a940b131d00ee0a99459005a09f401d406d889e115c22a806726961e2439d878b282e0004084833909fa095496680c7001a5b5c1aa8351057e277c01d81c5039206c4a708c9511ba07f2035c18325cd019e000825500ce031a034c7ad17cd019e000852e80c314bc063401980320f741e98ae480bf2ba45f683d1172500de5388bed080a2cfa00cc52d1719000600c800108aa113c0d883c1006d011602f916e806f113c22b8255000251640e4817b006e011400a403784aa113c22b800128b211540308959007e0d4401b4061800205ec022d2db005a04d201bc00104aa51640bd8457089e00da00cc44f08ae00040e4825528b2011400a8019057e113c000945908ae05ec01bc6872022007e04582e10ed9006622784570002072412a9459036250a4022801508aa25640e2817b00321424b3980370c1a2a1200cc44f04aa00040d88455039250a422b9459008a00540e2817b003e0d4400c878d0d061a1c80882e12ada081a00fc44f08aa115c4ac877b000205ec343901101161db417094dd003e029a022c44f26964ad2000c255089e115c22a8001282e011416f806107820efca04977f2532256401d81b7002a1dec5f280658f262fa2022d4a3078100febb287910f26029a000c04500c2115c2278001007e4d2c95a9169051a313c227934b08ae11548ef8065157a1e2439d92cd2d32331a032c3d30f2e2f8201fc06108ae113c0008045007e4ad48b4828d251a01763c987971a2900fe0308001007e115c227845523be042412b828b0eda01742848a532eca266caa5863f0b9a47c202ec45702120a2c3b6844f06a201cc91483550e361b0c1cc947f28fa5dfc897806480030114030803f08aa115c22784230672017403383652ea20cc442f885d106a01a4000828325ba4c0401d87330e522f9a000c10912b245c40ba94a328fe503c1c2905d0b62009c08880db1d460004904823d0b9e174490582030d862af43c88abe8003352c000940d026222f489a84b7057e01ba034cd4b000205a401c934b256a25648b88175294651fca07804b070a0a2482e96150f16009c08896ff0b9e29cc48a8ea32412481c2cf809508ce0a52033c06726964ad4a0a8c4e80cf0424033803b057e4b744ac917102ea51fc1468c4f06aa0a2c3b6406797461e445d2405d807e01741b88ba30f2e2e8202ec03f06e205a4030844f08460174a07802d02224b6c09587e110ae05a41d0982105420a9c13e911880bb00fc1b8806102120174bbf92dd25b64ad401480db00cb113c9a582b908aa042422b96fd04ae23fc145806f0eda1794268871b0d7e19ac29c80190366) (q (ReplayFast.packedGroup 6 0x1b6c36c825704b201ba0abcac1011e5974080802514ca00345538a4d14e2055c1f7841714f61dd45b28a9e82af2b040478745149a597408080250d5229c49d688ed109a1ec447292892c9a2a9c3af87292e2a0e2cb948a7a804b055c55e937b004a2b04047965d02021d145268a71275a2394986817506ce29ec54f93732d6e0624b738ab082eb23ac9a288e502ae2af434c937b004a2b0404787490e822934394862b0ca22ac43b984e9063a4a020abd37b004a2b04047965d02021d0452687290e6e54e4b678a7b15622adc168869702e9023e55b8ac102ae4dec0128579149a023c51e870f0e521a5c0c68abd0d921d2c4849303275a29c20c6c15726f600945608a4d011e28f4166870f0e521cdcb678ab102eb063454f415795823bf4560800d154e023c51e8a6502ae009455b8175157a1cdc9a5953907de288c53d415794ca023c51e873b0f1254e41f78a7b14462ada047cac1149a086c080815714ca2a7c55b8a7b0d2e1c241688363043a087c55385950442009439d93072daa1e245388ab107de006c4bd876327fe2af42998a890792023a110ca4d05a21dd456087090d2e1ca4538811b10ba202c47a84e909ca062455894071511087e5608a4d0e524dec012818d156208644db421d949a086c080815714f60b445608ab70e121a5c54f8729001a00143b4937b00e200941f7818d14e22ac44bd96cf0e6e2af210dcac108463bf2047c08f09de02f41e583112b864b742a984a7048e575c17e42198ca25b9c59e8b188427127cae1888704ba1e8a012ca950f2e2a4a011c2130046079c01242139f4e3e3c0f48e1e841b3e347d281e91c39081eb47856f146d08168668a4f1f6d01a600d806580d21e5c0324203800229a208dc6970235080629d970712064f8ca3e856483ef21843fe87af10ba4d1c4e5956b0d0a07da0ffc5970c6661120fec4af123d07e6065863d25e907de0a0863904190056029868b0029077e22f876d09ba4ba2046ca2903be0234934414388f2050c81584790286080472a41a1945e4f1419e86170341074e0e98c7483eb33cc0638ac1170e33240588d1082c3320c5fb816118d507ae190976e83a7031c5a78c81016231a20bbccc90dd234020b0c0b116a1055e20b9408826f50149f183c681630a3439780b0820f30ac3cb8c2c81eb384c3cc8afc80ab0154038409796f201f468040818f221e5c0738c54809b0d145c38791171100f634880118eda49cc884803d249623242ec925d026e4b0402684bf00223dfc004803902ce4644359808123ae025cbfa408181ea1d140e9403da21249cc3b68471020e004480f94591efe059c04091d708821d1401e804d24ba174c178403d81ea131401e815703e902063b68177221202041629237085a058408084ff03d607e4a5880ff20fe49c423f834682c31db422893eb03b9041e93991090eda04dc2ec816123ae0bdc18c810682c3058402484c5007a055c07a84410e8a07d61a6883f229e0b8ca9d4157855e0aa48a792dd2321041e2679552802307dc12a82f103ea4b040fa82370ba6197411c822d03ee0954ba9814f00220bdc04584dd08be015408381da80231db41ce842303ca07740ed96bb07d6114417b8011020e1644ac584b702ba055cb0f88e10d220acc9da8f7e802300443c8879319c107de0fb834b05e107de0fa821f043107d680f81f50d223eda0fac2550696175a0f9cc5306ca30620f6c1ed0872419a0f8cc6b16a22fdc7608c7683c31dbca2e416596a21e5c5a7415f82ca3ff40af8f6282cb059441d41df8992132c20f41d38566559a0e6cb7916c22da45c38a4b0b0a2d5a0bcc5e1028205e2078c0f1068506861dd814883372ba43cb8ae683331a1c346921e82c718fc31c8cf6824f049c5828579160d04be9cb923921d1046e2ca809481d707dca9840e78f2e1e4403e8c1b07fe0d941d4806907a651c442f889f01ce0794c0a84211a0603ac665863d0196510c658885b0c4e06249f183690d163ada075c7970f2201f4075862119c503ae3cb879100fa306c1ff806907a60d9407398151a062e7c49487171962338c50d978b19e9039e3cb879100fa306c0348ac301ce332c0758d030c2e605c5cf40eb8f221e5c3cd807d190e306c0cd855f28be2e7a073c07d0f221e5c5618c1b07fe01a41b2879b190e14ec0738d0303362e7c5488717164e010c65840e78f2e1e4403e8c1b07fe51c443087af0c2e18bc9e68ce280fb1e5c3cd83a90ede01f45fa89bd12de0ffc63480e72fd22ed41e9947110be21744308835267e1ebc0758c81167a5efc32c8c7518f2185c9d940e780fa1e5c3cd83a912de31a45fa836503ca032c20e934b190210bc9cd8c752dde31e203ec07d0f2e039c9a58419153a031c531862106122ad2073c07d0f2e0664397811b025e5d4cac280e703420d8c1e9816307fe3024606855517fd06865c88bd317ae1ba45e241638ede0d8c1e9947110be217441a933f108628340758c09066a3032075c84906c61cbc168828d0ec22724198944f275a13dc5e883372e9a0ac41cb80ea82371cbc16883a90ede031c530894b129e298c1b2828d0ec20f4ca388bd1140a0cc442f885d02c60ac441a933f289e0cdc9d684f701d7046c07585bf097e4f720ccc07d0f2e305455d8be107fe04bcba9958528e233f46778cc510c2185c3d793b280fb) (ReplayFast.packedGroup 6 0x24be2971480c31e6c3cb80090f121cec3c5934b0cb20184b94807383a65fa2030c79700121e2439d934b0afe313c6188c3d14f202c4063400980c24d2c0398009189e1a64b6b878b0cbe1e2439d862b0f2e310c61880c728761d844378c3680c34d2c0398009189e15fcb6b878b0cbe1e2439d87210efe00946298c33188a15e4065807928562fb444e88a3051a1d8498187b1065e1d1435b40098f16197c3bf800900c2009403e8a4a80c35b5c004809700e61e2c32f87890e764d2c0638a61287600f45c38d110582332201ec0e728ce6052004d6d726960024030879716f601e401e40618f16197c3bf808c80131e2c32f877f011a1e2c3c4873b0cbe5b5c030800900f202b403880c128fa00043b480f501b21e2c004876901ea5b5c3c481b703661914a708c95246d03d652385d8818301c400480732dae1e2c32f87890e764d2c22e820315f21da491787f30bb102b63cb878b0c561e2439d865f2dae01849ba807903260f2400783b110c21ebc0568453069217ea056c015001e00243c5865f0f121cec22f85d928fa06d452380d880f301cc3c5865f006d018677e8011080a0182008c7970f3a2d42004c0090f2e00243c5865f2dae1e2439d877f004a004405682d100f232fc65b81ff180102b6008877f0f16197c01285cf2dae01cc489934b189e2e8c61c8c450b2e2fb401b86f880f34d2c2028169007b33fc67d86c9015a303a008c78b2696342403996d70f121cec315857f04a62dac59a8b8316c62dec1b1880f0ec22cfa004c78b0cbe01ccb6b877f001200945c38c5305a205d2004c78b0cbe1e2439d96d700e6173c0c1800900e20e940a9802701c6031ca1d8011269600f4a34891300fa313c6218c3701fa2e8201ecea3007a01f409440118f16197c0398a6080131e2c32f80732dae1e2439d8009030600243c5865f00e65b5c3c4873b002203d477e80618f3a1e5c5a88c6b02d231ea008c0090f16197c03040098f16197c2e780730f121cec3bf80150022073c0e1845f21f21d9c01380e3001201e401b808d8f2e009203cc797004a15740a186910e8a43aa004c78b0cbe004400a81cf08be43e401780792b3e00b41f583a304f61d9c004839103ae0f242e985cf00e64d2c5308acd13b616e203cc78b0ba6197c00a8011039e117c00487890e7643e401380e31cf200b41f583a304f61d9cb6b86290a02075c03981c30846173ca2c808d00f229849174079900a37946fe90c71c86585c0b3936f050e200c115814326b100f62bf8b8714c2292cc0a8b7880230fac00a842307921e2c32f85cf28b201ccb6b87890e764d2c00881cb08a609643b6946313320fec1e18c9500f2071c6f3812713ee28d420281cc80231e2c32f845f21f2055c1d283a30ece04443c5865f0b9e51640ed80730f121cec17b94eb2a2212dc0088349006e0742008c5b1007a00440ae88bd1e3901ce3c580730cbe1e24380934b16320f1a039d4172dae1e2c32f87890e761c041e483e707d20d5c10583c7026e0d3c0da81a10501018ea9797d880c30184080806316a2102c5fb406380c2040410f840b0f2e2fd201bc063006d01863cd805707f21e7460c405788461e7411040538f7655f43ef969715d5005603980c103ca0f9c02b80730002111c22883eb002a0304117955120fa014c086922f001e17a2029d07d2aa207941ac8fbf058e1db403088dd00a638dc0e1868b029108be1f583e701820794039801508a2111c00096fb00ae08bc007876d058e48bc00f855b269d08be0f2806100ae19ac2ad822f20221a4c029422f91ba48ba0b1c7932fcd05461f58b24825f1e4c59240ed8afa15e464840c181821e4c03983eb0f222c9419c83c900ca0f9c6298229059e540442f882b01a74ef468540c1818201cc069879707d62ca40398d0f06720f24032827107ce315c16793bd1052220c672803b11a25ea465940d380e6345c1f3808181020132060c0730089022e007876c80e701cc223934b002a114400087890e76022400288dd256a031c02986932f2a4042044cb2d0ed901ceba983eb088e4d2c228955120fa4bca00ac4470f1600540458073088e0004a11812f07ce015a039c0150116111c000804501a60114030822f00e63ee4a9881630f2e03b2039c68b0cfe070c811401588a2111c00083eb00e6091412096fb002a14bc99b4073811600040398de3018101ce1f595510002111c121808b08a256ec03994b1057e0f9c02680650102028478a867f047d01ce83e808900e5022e00780010c4a1144118808b0ed900560e18014816f4d4cad680b70c49015e0a8804500c2100402b423f84be019211ec57f16e22da4525972116f108e658b8aef07a62b6211bcc3f162e0f445ea4235989e2f8c1e88b228467266c14e422f808a01840a0822d81da1f2c3cb8cf6845314bc60c4183843a060a112cd15183a2e2cb0e8c568443344c5c3421f8f36059210ec5930f36039c5a7417582ea338210dcc750f3633ca0c6cc8501ce05920bac0c718a607fc6804157845a4faa012c0251589023e0228025811e59740808025154e055c55e87372a7229c453d8ab702ea217408d8a9e82eb2b04047965d020200945328157157a1cdc55b86972a7229ec3ba8a7106c22a9c3b1934b07de003419c8a4d27420f2403783910ece5a041418a9f0b2a211a037c76d08c2)))) (q (q (ReplayFast.packedGroup 6 0x17620c802480b733cc642805b00ba1784670405d99e634042cc8be5006a2b04bc38cc90c6a314c1f887750ec6017439b8d0b19b603744598c0280bb00d45609787199233cc6298d1126122e1a02dc035158233cc629877503e61d8cb668ce1195e16542f096851a1500d667981e500ba345c31c814100b62e1c205805f082e32141278035199207d40658737167a084433287fb106a227ca3d9443164a4b2c657403583ca017468b8cf30c72016c02f8417190a093c0a08763260e5b540618d0100c6019401a85df264e22ec426844317c900d6642806929ca00d47f093c5086e0fa47ff4035adaa340430a8caf006a4f143418fde80d33edc3418fb480cb23740ad947f005a0bdc2a995c280c7017468b81e519e6016cb6a8d0100be105c98380c30e7632141278b8702823444146806500c6160c46e92e702b1018e0318fd3262a1854657406584663472031c357278a3ea47e398050539017e9a587890e7607d202eccf317ca33842ca8b870c9a1dc43b18411126e1d6c685405b99e62b0462980c7080207cc02d96d51a02064c0fb930f170d016e0fa8b3d0cca031c6298ac1170e5b5466480cb00b65b9c328821927c62cf42ee8d110c7a1cb4740405b99c2031c5608cf30aa2342a026c24d049e4b7a01fd85702323ddc33c8f18806f01f453c401f87a230e200dc01b088e112c1f780010672007c20a8037007e0d441a98229009a016c06b879319c9016e02c82d100ca017c11683550eda1b1c147805b00ba0a2c0a785d70ca61e4c01d405b9a2e3444763828b1a02053c02d405f80b21d8c02f8d170e6618dc3c1893700c3046c685405f80be1e4c687405f8b2a1d8c03280590eea0d8408d885d15ee06243c9803b0bc25a14b6c8098807f006c00f8415006e0ce4032822900b200fc02693a105a2217c415805f16524ef4687405f825e1e4c069405982c6602a01bc01b003e1054040401f80c2111c000806903b2007c09081e30036054c2109551000e03ba00fc061088e000403481d93066078c02c80370036112c4a6860328a2019433380630b620afc96e8041262e14049e9801f00be1a4c4a9405f9e26369c72c8fad00be04cc9b1814680d3516402c80370036111c00080692cfe06f40bf827280d3081c0f680ff259a1084ab68561130e0f12030c059006e111c000958700c206e4a2c820680c3018400d806500b200dc11d9587088e112c0008f0b00c64bdc034807906e6383c0f48f0480f339bc0f4903e80c73c2c51c97cd06e63ef40f78e6e80c3006c0329587020a016401b8447089600043b682c700c2018c0b9823b1e161a444314069af9e414a031c0010896111c02c876d058e007c9e140618eda081c0dc81c1030e270c05f40598036111c225806100c60164181830b000e019416d83c52dee4aac0dc8c9501e10166030844b0002111c00d806300d201e416d83c50eda069400396f70cce51440778041026a555c02c8a0080f30184031844700d2006c00082db078a001cb7b842728b2175c084406980c2018c2238001034a001c25594d701de0b72031c01b0841018600d803f00c6018401b801b00d201949fe87930146338421e8d0080d3111c01b806900db4fe40d580c32a8101a63c9806380c200dc00d8447089600045f497651a2e554483e806303565f7ca8594ef01324a642be8f2f28b204d44cf802701fe036a031c01b0075018600d879100d20f74054403780360112012c0090f121cec3c5862b269601843ba80250f2e01f45b88b8116c22da42f0856b06c62cca012c03700121e2439d8057004a31dc3ce821a80af3324025c79d18d500969a58037015a1d7c02b8061075200243c4873b0e421e2c3bf849900961a1c34985790d1a01b404b8c850cb259bc012820101960c34870947d1d61012e9a58037015a015c3c487210f161dfc044804b0cb20094058808c809731ec3ce8d00806f00243c4873b0e424d2c01b806300f2012c6078c0b1802207c60b8089893205ea03ccb732ede2dec5c1817d16c5012e03083ff001200dcb8a934b0f121cec0319375001a347412a87210f1618ac8bd8349245e012c1468289050a15c40ef8a0719fe331c2a58cf1072206049d98763032a065c46388c500da227c424848f0926151c1c687a1018a04f43d5406398322e1c0608d10806f1dfc3c58659004a01841d480090f121cec9a581f5006e003468e8079015e2dccbb78b63028215e406c952f00c6022403840d9a00a46b480340af815e05c466382010bc2337203ccc01167e11bc100406180121e2439d87210f1618ac9a5877f00c201e432c802501b203d40638c0b1802207c60b8b3f019612642a4889d2606061207ac0f52e5215fa07ad34b00121e2439d878b0cb207d40068d1d0efe009420580f5015f33c465d828d019602ba07ac40b028203d45e38cc702961b2466140f581625ca462740d98efe01843c580790cb2009400487890e764d2c0fa879d02c231da03cc06100121e2439d934b00f2015c04680ad0ec203043ce8c7b226231ac63b821503e103060bb8cf2815b320c3ce8d10811b30643ce8bf680af015c5a8407980125c5403087890e761c849a597c5187e313c6298c33188a12640be406180c21e6c3cb80090f121cec9a5808d00f231e410f8bf518d2086c3748c80811b15fc6278c43186230f43748bea80f3) (q (ReplayFast.packedGroup 6 0x22ccbc28bb680b7040402d800680af0024012841b006a0404003805700b74dec3cb8c7b18d65e6463840578012009401a87850cc64c5400e8bb717ee31dc63d8c630ec616649508773118a616c63f401d8f2e001a004c025083600d400e878507de001cb7386550866018c02d8101000e0d5c3cb808d0012015c5db8c7702c22c04a3c8a1506c21d8c06687b11a4634947ef85b50eb1018e0038e07000e016e9658033000e016c030c79718d5016e0038c590b12040439480cb0f2e00245db8c7702c2318c1b08763019a510c2e48c7f202e34ac44e85b530a901663ce800680671e5c5fb401d800e1e740d580250836001c01a8efd031200cc9bd80070f2e015c63d801d18e100ce0d58035042e00d4012841b000e3bf40049747031218ac3cb808d176e31dc63d876306c216643b99569118a245469780252e8e198c003800d036e013c2a783bd0a4a18a2004c0070f2e044a003c0330012016c0308071000e4dec03580630c8e016403c807b0ef21ddcb82405980b200d4019407180b200cc02d81e500c217ac00485b1018e05ac5be807880db1dd409f4007800e333a035c00719690196321806a807b00f4038406180da018402d806500b1016e02d807d000e2a7203ec06d000e5aec6374079800e30da036c00700da30da039c7370d8a12342e4406d8012039c031c00716d1018600487910f36340c63c8035012e310a02cc00706bd00de1e580b88067035c003c0070066017400487910066001c01b96bb18a901165698a1b11661bc494483b6806f0ea404080088067018c0198009006e039c5c44037806600dc022403d8036118201bc033006e018c07d4037806e0194003403780b200ce00380090ede00dc0128417018e00cc007803d187a165456987631166312466d8ba0801f009420b96d500360864b7286512dce26dc59e85dd27c6003c547813b0c4e07042308589021e048a01ec009004a0fbc01e807d16e100f61b286210bc22b4c3b18a1b028222cc45d86f10d321a6c34e9289115221341db85af26660e340c5818f00fa0a9c35a4033800e00940638417006e0024019823d00fa00243108c3d0602310c2f08ad311664c3448686ef287601aa019c007004a031c20b83ef006e002431085b126f60ecc01e857f135e26ac6218c310252165cb4f87352d3a0ca446388c51196123425d857b106a4cfc3ff86930d1a083c1088033060e04540c8813908ca01841098c4e80c30a349d681e1065e0acc081403d804a0fbc1b28009007a025a01bc0070012292c0128417006d016e3cd8008800f00243cd818d000e5fa42c980612f69001e03980090f365ed410d8079000e31e40d596e6800f0794bda800900f2031c3cd83a9000e016c3b0869900e6086c9bd8c690c7a51144374007af6a002403c82210f3601cc10d937b18d218f43b787372d9e31f463c89e12d6e13a463088c72562001c0364079843a0022039c1e5001218843cd97b5004a0fbc03c8c7900e63094063809b2d4501ce004879b2f6a01e463c96d518d217842d881e50c42088403980c701961cdc59e80cd0282030c80f8a831c6101e6004879b0c7216540f286210ede031c569876311664c342fb86ef2f0a2ed2036c0090f362bfa032c3e700d90156279940107d6582426a954300a9018e3c8800880bf1c7491a98290a6d016e9468c4f190200d620b80248013342c03c8ac100ca314c02d8d01006a284c50b80091a2e2e1c2bb805e8013018c0044079801201e420c8d1700c7306403183ef170e1cccbd6893500ca016c680893b0f5e1d740f98ce10146165c2fb86ef2c4501e60328c530bc60194629805b1a0201e4bc38cc9170e30649d088610f5e5adc6704079af6a00241f7806518a6018c20c8d17170e1b2c60c4009806a2f940048d1700ca016c6808c1902aa0222032cbe500ca306404c8c85072602a45c383ef00f22b04127803526f633240568007164a4f141eb882f28f502b6032803526f633245c380791582016c6808caf0fda595467040a981325ed400480348133019460c8035082e2f941b096151992016c680877319c2165cb5b88c5289e5f0a032cc1900f22b0468b805b1a0201945f280899d8e338203cd6bb006a4c6cbda4065881e3062031c05b1a02018c560974f0c5e345cbc38cc880c7016c68080350c8e192402f8d1680b7019468b806300b62b0401a863d00bd0196031805b2fe5018e032818900c6345c02d80c700f2314c2038b8680f306ac032c0631a2e00d4032864f19921cc402d8ac1018e4a9c49c889f170e510c42d8cae80cb018c68b805b158201946648731018e4a9c49c889f00f2183c2798caf28862e1a03cc0631a2e0194664873100b62b0406392a71272227c01a970d034e32bca95848d2c4101965c38035251e062403281ab18a501960318d17080e3062031c03526f6016c01a8651170e2b0466480cb2e1a06a42c487ed2ed5017e9bd8cc880b700d40d196e7034600d4329805b18a2332418d8caf0ae6162483d95f71a2e2f94bda81ad18a6095488284e318321d740aa826524661534592815100360c4c90d91d325ba03948c6405b806a5bcc68b863b18a2332201acc1900b600d4560805f1a2e018620d802480bf016c01a8ac12d760d6a02dccf300b6314c02f893700c2338202fcd170c6e314c3b192ff170d016e01a8ac100b6) (ReplayFast.packedGroup 6 0x1b480b8fb5061e1a2c3328627203d01b600f83c9007a004200fc01104aa016c0048001008200341e4947f00320504012844d00de030ca31823500da17842c3801f162501b67f68fd11f860a341b78b348083010411b404b95b6185c3098b0f18720f445e6404184720f741ea8b9c80231e740084033961a5adc58d40118f2e00443c98c8880232edc004803300225e1c20e9614802300246138c71002231ec3ba8c6b0e4e13a4b5b88c716a20b4405440338012309c1b18c71002231ec10b807300665e1c02d8b5103265b24a37403398d631dc0048c2718e2004463d96b7118a31fc08d803280231dfc00480350c4e1294008800d2d9a016c06396d52e66044c053901f26a21a2c034403f8ed200f201ac0410016007401a803f19c9010600597b500960f24036803d0ed2231c00e8ce50082341431488390c560bc2020c00b006a5ed40368be90936012c1e4803d2eca1da462b836307222114050804100f64a442c497f48143002cbda804b079200d4036803d0ed20e4419c801b0142089491786eb0b1101ee00e857d0eea1c3405581c1251e333405d858909ca144431285c71122225c3158653075a226402d86f709f207a469a404186221bec134983f06f204940ec8041016e175a036c03511a6231c00597b5003a15f462b824904aa016c98f8d052e22333431e806d0bbe126c34a406d803a002c01a8c57118e5ed412a805b263e3414b888ccd09ca16242be870d00f611340368b8a80f700743b6849b19ca343c36392428097217c0058c57183a4e845c5403f912a4e3c68793312d8a1b1cb1a9475199900d60058cf7183a1d8c62b83650eea007424d8ce50bc2165443b8d0e801700fc5f68035187e0074006800b0096016c0a080c72daa162405385e11871012ebc38659186630e42f08a26807f002c01a800d007e5e1c32c805d00961e74008404b80f60074513804a814f016c80b927d28fe240c83b910103d23b3201fc05b0016031c01a800d003a1c34012879d2daa162401f862505ee1e148cd85c7014e013c0f391011a6a02b2053d6d5001a54bc0ac876d019a555a01fc05b28fe00fc00d8449089a030ca3e876d00de3424a7180b1017e02b4053976f202902c68c491cf24aa07ac76640ad88de02fc0a080a716e500fe0899017002331dc2f08c70801700d40068011188a33a405680b100b602e4607974300b600742be8ce90e1a162465f866524ce357c80d85e1014e584c93e947f120600fc83d9105001604b2058c0110f3a017463d40ad8c720304be040738c5a18bc31980c11975004601a801d0022302c61f836500e60ffc16881fd00b6017403dc79d18ed01ce01a8b7300230074386801117da4a8446388cb2682009459f87290f3a2c845fb841900b5004600e807300b601ec02e801080f70074039805b00f6244c39482d100ba139c950879d118e02a6b818c7e80f7017457e407380e64a84462934715a630e2039c763028901666078059180100d69bd858900e619440d480c7006a016c3ce80e300f631ac2b38b5080f701cc01a800e80e74dec01a805b00e6300465f8b6318660b440ff8cb680e7007401a805b12261c9c31e8073188a2dec16880cb2eb633ea039c03500b6007407680730afe595461c4073803a016c386807b16d649045bf406d880a356c053405997da01ec59f40358f3a00d40129787003a1c3420c8c2718d61394bc1841916a20b443ba83ef0e6e320c989874500d900d63ce96d308322fda00ec01d006a01646314035800e036400e8cb301b6036400e8cb3006a041c5fd8365080202b45b68763028202a46528b5905a21ca4b6a8c91019602c417c8cab050601ca054c0d9003a32cc01a8107080202a41688b58815b036400e8cb3006a041c5fd836503ca036400e8cb3006a041c9bd8b59192203b42c480cb0c7a02b465296e70ca21fda06dc05d00b503663c9800681af0fac01e40d3a9ba042a067c7850049031e06397d1000e00342b880c72daa0024a058627280e034c0da80d7019e066206bc1b1036a15e4006800903320094a31844d15ae1a1c07840d3818e189c003800d0ae20bda063d6d5000e15f42bc8797192103167828eeb03f6383a061c06f1a390306bc3805a817f32dc2f08cba808b01146688b7318160b440ff4045832602fc5b58045167d02fe2cc81930c5651bc4d188610ec61ebc28e8c0481731cec3c3865526f602be67d8ce9181e1a5c50d84fa815b50ac996946e8153064c0fb83b6814b064c0b640a39ffe41940fd8eaa813f415c74e81fb1fd5026e05281af023e28cc1114099a0c63ff40fd8ea8812f013c4cf85c703f6027a047c8c10d221a34848803880a7504c4ff403980722404029408d92be1a2c4af868300d2398c0fd903681130224865868321990226345869123fd020630893fb01d101f65ec8cfb28962c6a03cce63214a0c8485c40719c86001a035c76d1192575c07c85d880c73f9c82981fb1d2d0186823874920c1016e0038797011d002601a80590012059202bc15902b601fc0a64009804a106c01a80590202002498383ef000e016c030828d00ae57b4003879718fd0186019800680b72cf43cb8c8280af1ca447588ed268a1ec40fc80608013001c3ce8025083600d4003800900ae016c006879706ae04045fb8c7718f64f143b185990ee631c42f08ad31a8a))) (q (ReplayFast.packedGroup 6 0x360008ccc80170004594400980023412002c00117d1000e000862708420152000c0070022036c0088003001a4dec002800b001207941f58001004a4c1c22295872ada158402b876d1842014c17b91f7009e54840ea81c3056261842e381e725a20bfc08b400d80060014005800903ca00441f58001293a00942228c6d09220384071876d163e308402985c7010601fc0158029004e04d443f893d02a661844608489009e01240f382ff0071002e001801500210026012800300221114004808b001200440018445001a1db2004c011000611140f283eb000200243b29463053e002c9bd800f0026070c0dd8d8305ee125c9a79353002e0064b3640178f1e1e5c0448059003608143488a4480270024008800307d60fbc222876500164dec0f2800f28c6000400b80130c4a0bdc04b8afb23ee033c0ea81d70ba60ac4c30810f003e054c145802f1a3a575c73c87970e92023c524801a803f47dc3638087010a14c41418797053e0164ba5801b06e6007c27d806d1871007e35288d726424e4c2c78033120a546c2bf401b966a0d0457040138022079400184450eca002c00783eb002e1e3c004937b053e518c0008423269e1624a6e80d1304a007c39b81d50a2a149428f852b0e0a5514bbe81531f32008c49e819f16960c543cb80592e960e0c106813106e6004c23d804c802f1d94005937b03ca0004aa78053269e1374a6e81530b226094017802d01ee52e4ae1400b8022000c3b283eb03ca0004004801b037e075c020800b0e76005c0ad9545004e089c17b4017aa9e1e3c4af400b8006006c0df81d7007e01041f781e50002002c0048037002e553c315803c807f00fc020c76503ca0004b6a8037011900f639f83410afe0f3c16783af10ba010405284e9007a2d8a020c4fb16762dbc08d8b76807b2d745af816b1671006e00d80110eca1b1c000801f007a4c1cb6a803f008204743cb8009167e2e4c9618bec8083002c00487970082312c0648ba28083004400183eb001601a49ba933d008a217c9c7807c807f000c00883eb0012066c3cb8b1b16262bd4b908b16807b07940008037002e027433286270b1100de0ac95570e6e033200fc0512582023200dc01100061d941f5946300020024ba381c30036007c0cd803715da2b240738b12806f188457a8179162d007e345868306ba424c17390b880371e5c00d86910819006e7db8b4d0a510066345868300f2094a001c0010016004401e802500ba006c02d801f006e002c00c80250002000c04893c2806f28b43a28767171d007e00c80110016009400d8001007a2cdc2c180770ece5c2432d81dd1ad60e7a00cc0110016017402d80250036000401e83a500064c1c59e80192a5e1d9c5a3839e8033253463681ec8007000401f80108003002c00882590002007c0128449000600342f2865b0b221d941cf40038022009400194a3036e06c40d9844d003e002c224800104aa00243b6806f0032195432d8af91b0658ecaeb95a101be0c4458786830339006600880250006528c0d884490016057c000801f089a01bc3b680c304b2572c45781b301661a2412a84230012006406a803700821994a7180c723c248548d49173097a0e0c9ec40418ca2176457c84d280070044012844d003e002c224825500b6000412b804119460064079839f00c2011c3b28b3702b204ac01b802d0222000c035868d2b42287c493920f11f23d848f085a529f101060088025089a007c005844904aa016c00082570caa196c006947f0eda01040e481c5026a009c00194c72f260c443c780a2808300442248001089a01bc3b680c304aa51fc02d825700820314030810b07f60b0c04c8063008616942d1804b0a3e028a025d05f1fee07ec75240438022108c0988797274e11ba020c011089211343b6800104aa156c2b095872f260354028802b005218a4aeb95a10a0200dc3468f611e5e48542b6920e806f46ac3a49218803f004400f84490049007e008825500b600040058025089a2cf49838ca3003203cc1cf801f01aa08240b7401f8002096412b8255025651fc3b2802f00ce26e42ea40198022096412b95e701a61db2005c00b00320104008804309e6189c39d8655006d002e00487970016006400f8ba31872002461f8c45079217840048c3f0efe00d405e800d0022017402d8bed02820d840328d2d28fe49f4b84401f803e012c057805a80970174008401f8022036c00893750efe002401a80bd008a00943c3801b0fa5002e00c8009003e02f4005401fa6f61e5c00c80410e3a140400883c92ea6016c1718423004a006c3e983110df64c8c3c389a90796007c02583171bfa1f0c05a87c910d20f8c1f0805f089a07240db876d00e237942e783710326027c2bc8cbe80bf556c06b404b8796537413e40418012002e3cb800a803f0024008807500be026a00cc01f00121dfc3cb803500325f4456d401980121e5c00f85eb0082016c319802526f60fbc00c804b00da2bd461c8c330afe599ca3c406da6ea01a448f81ff10be2dac5898cb7106a1ca40658341123501a616782d1159d010600f97530021007e0048041001a0f24008877f00ba006402d81410f2e00d400f803d2a5e01b4027830f092203ac33286270d2201a2036c00900820034008877f004a017400d801900b6050431c90211fbe1e5c3a48035003e) (q (ReplayFast.packedGroup 3 0xfacb04940b2f5202f403a801b08e2232426a805b002e06242448405261e00c442f885d29324e3cb5787010d46003c36386be80431e4c010801e801b025400c4003905257f400b40018f2e1e4c000801f0f2e1e4c0088003003a00d41f396bb03565504bba8017004a016c00d862b001a032c23e809280071e5c3c980112fbe0c6c01380030015009e18d805b0f2e1e4c00897df00260064200978b001a501c0c48d1f10be20d4b7c8016803f1e5c3c9801e8003000401d402580020202010c0010041008e0009764803f0004687401b8002339200cc0011839005e0008b8a802b000467b40138002315a007c0011a29) (ReplayFast.packedGroup 2 0x70f2e1e4c0008015003e004400280210012000c9fc97df0032184400e801b0ec60d842be85950bc24fd4379887680071e4c3cb801b0f2e1e4c007800b0046007c00280030f261e5c0008015003e004c2ca86970019003e3cb8793000a004c1b187750042002401a8627003e000400a87090022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36897 : (runProg 6 (evenMask 217) (s36897,get4 s36897 0) p36897).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2733 := (m.upC 52 0 [60, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6079 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6187 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6211 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6535 := (m.poolC false [29, 30] [60] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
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
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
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
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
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
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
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
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h78 h87 h91 h112 h120 h122 h123 h124
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36897 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3469,Z7254,(R u1 Z4 1)⟩,⟨Z719,(R (R Z4678 u114 114) u120 120),Z7724,Z719⟩,⟨Z1565,(R (R Z5462 u91 91) u126 126),Z1565,Z1565⟩,⟨Z2323,Z6879,Z2323,Z2323⟩⟩,⟨⟨(R u68 Z169 68),Z3639,Z7392,(R u68 Z169 68)⟩,⟨(R (R Z916 u90 90) u114 114),(R Z4989 u126 126),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨Z1735,(R Z5643 u120 120),Z1735,Z1735⟩,⟨(R u48 Z2465 48),Z6968,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R u68 Z367 68),Z3806,Z7474,(R u68 Z367 68)⟩,⟨Z1113,(R Z5125 u126 126),Z1113,Z1113⟩,⟨Z1924,(R (R Z5833 u120 120) u126 126),Z1924,Z1924⟩,⟨(R u117 Z2745 117),Z7056,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4248 u87 87) u126 126),Z7603,(R u68 Z589 68)⟩,⟨Z1348,(R (R Z5303 u87 87) u120 120),Z1348,Z1348⟩,⟨(R u48 Z2050 48),Z6738,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u64 Z3221 64),Z7164,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3505,Z7284,(R u65 Z25 65)⟩,⟨Z738,(R Z4729 u126 126),Z7764,Z738⟩,⟨(R (R Z1605 u87 87) u91 91),Z5510,(R (R Z1605 u87 87) u91 91),(R (R Z1605 u87 87) u91 91)⟩,⟨(R u48 Z2360 48),Z6905,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨(R u65 Z213 65),Z3686,Z7414,(R u65 Z213 65)⟩,⟨Z970,(R Z5020 u106 106),Z970,Z970⟩,⟨Z1790,Z5679,Z1790,Z1790⟩,⟨Z2576,Z6990,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z424 65),Z3866,Z7501,(R u65 Z424 65)⟩,⟨Z1135,(R Z5183 u120 120),Z1135,Z1135⟩,⟨Z1962,Z6129,Z1962,Z1962⟩,⟨Z2806,Z7080,Z2806,Z2806⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4364 u91 91) u126 126),Z7641,(R u78 Z628 78)⟩,⟨(R Z1420 u60 60),(R (R Z5336 u90 90) u120 120),(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨Z2147,Z6780,Z2147,Z2147⟩,⟨Z3317,Z7185,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3563,Z7316,(R u68 (R u65 Z63 65) 68)⟩,⟨Z754,(R Z4926 u87 87),Z7797,Z754⟩,⟨(R u64 Z1626 64),(R Z5560 u114 114),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2412,Z6923,Z2412,Z2412⟩⟩,⟨⟨Z281,Z3733,Z7434,Z281⟩,⟨(R u68 Z1010 68),(R (R Z5052 u120 120) u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1831 4),Z5731,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R Z2661 u113 113) u123 123),Z7013,(R (R Z2661 u113 113) u123 123),(R (R Z2661 u113 113) u123 123)⟩⟩,⟨⟨Z512,(R Z3967 u126 126),Z7535,Z512⟩,⟨Z1186,(R (R Z5221 u87 87) u91 91),Z1186,Z1186⟩,⟨Z1986,Z6469,Z1986,Z1986⟩,⟨(R u64 Z2874 64),Z7111,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4456 u120 120),Z7663,(R u78 Z687 78)⟩,⟨(R (R Z1496 u89 89) u125 125),(R Z5362 u90 90),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨Z2206,Z6804,Z2206,Z2206⟩,⟨Z3372,Z7209,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3595,Z7356,(R u4 Z152 4)⟩,⟨Z833,(R Z4947 u90 90),Z7825,Z833⟩,⟨(R Z1658 u128 128),(R Z5594 u120 120),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2447,Z6940,Z2447,Z2447⟩⟩,⟨⟨(R Z332 u87 87),Z3783,Z7454,(R Z332 u87 87)⟩,⟨(R Z1070 u87 87),(R (R Z5086 u90 90) u126 126),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1865,(R (R (R Z5784 u106 106) u120 120) u126 126),Z1865,Z1865⟩,⟨(R u53 Z2723 53),Z7038,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4182 u126 126),Z7574,(R u4 Z551 4)⟩,⟨(R u57 Z1239 57),(R (R Z5264 u87 87) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2021,Z6713,Z2021,Z2021⟩,⟨(R u57 Z3014 57),Z7131,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4570 u106 106),Z7691,(R u78 Z703 78)⟩,⟨(R Z1524 u14 14),(R (R Z5408 u90 90) u120 120),(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨(R u48 Z2243 48),Z6836,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3418,Z7234,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3477,Z7260,(R u1 Z12 1)⟩,⟨Z723,(R Z4694 u120 120),Z7736,Z723⟩,⟨Z1569,(R (R Z5477 u91 91) u120 120),Z1569,Z1569⟩,⟨(R (R Z2344 u105 105) u125 125),Z6886,(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩⟩,⟨⟨(R u68 Z173 68),Z3645,Z7399,(R u68 Z173 68)⟩,⟨Z928,(R Z5000 u126 126),Z928,Z928⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5652 u126 126),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u48 Z2469 48),Z6974,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R u68 Z377 68),Z3828,Z7479,(R u68 Z377 68)⟩,⟨Z1117,Z5137,Z1117,Z1117⟩,⟨Z1939,(R (R Z5855 u114 114) u126 126),Z1939,Z1939⟩,⟨(R u53 Z2754 53),Z7064,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z599,(R Z4296 u90 90),Z7618,Z599⟩,⟨Z1359,(R (R Z5309 u87 87) u120 120),Z1359,Z1359⟩,⟨(R (R Z2077 u112 112) u120 120),Z6746,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),Z7170,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3530,Z7294,(R u65 Z29 65)⟩,⟨Z742,(R Z4905 u90 90),Z7778,Z742⟩,⟨(R u64 Z1613 64),Z5521,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R (R (R Z2395 u106 106) u112 112) u126 126),Z6909,(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R (R Z2395 u106 106) u112 112) u126 126)⟩⟩,⟨⟨Z225,Z3708,Z7420,Z225⟩,⟨(R u4 Z980 4),Z5028,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1803,(R (R Z5694 u114 114) u120 120),Z1803,Z1803⟩,⟨Z2613,Z6996,Z2613,Z2613⟩⟩,⟨⟨Z456,Z3875,Z7509,Z456⟩,⟨Z1141,(R Z5192 u126 126),Z1141,Z1141⟩,⟨Z1966,Z6197,Z1966,Z1966⟩,⟨(R u53 Z2810 53),Z7085,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u78 Z634 78),Z4404,Z7646,(R u78 Z634 78)⟩,⟨Z1447,(R Z5341 u90 90),Z1447,Z1447⟩,⟨(R Z2157 u58 58),Z6785,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3325,Z7190,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3575,Z7334,(R u4 (R u1 Z90 1) 4)⟩,⟨Z758,(R Z4932 u87 87),Z7806,Z758⟩,⟨Z1635,(R (R Z5573 u114 114) u120 120),Z1635,Z1635⟩,⟨Z2417,Z6927,Z2417,Z2417⟩⟩,⟨⟨Z297,Z3739,Z7438,Z297⟩,⟨(R u68 Z1016 68),(R (R Z5063 u87 87) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1837 4),(R (R Z5748 u120 120) u126 126),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2667,Z7018,Z2667,Z2667⟩⟩,⟨⟨Z519,Z4104,Z7553,Z519⟩,⟨Z1197,(R Z5235 u87 87),Z1197,Z1197⟩,⟨Z2002,Z6533,Z2002,Z2002⟩,⟨(R u64 Z2879 64),Z7116,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4498 u120 120),Z7669,(R u78 Z691 78)⟩,⟨Z1500,(R Z5372 u90 90),Z1500,Z1500⟩,⟨Z2214,Z6815,Z2214,Z2214⟩,⟨Z3378,Z7217,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3603,Z7362,(R u4 Z156 4)⟩,⟨Z864,(R Z4955 u91 91),Z7835,Z864⟩,⟨Z1680,(R Z5604 u120 120),Z1680,Z1680⟩,⟨(R Z2451 u112 112),Z6944,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R u4 Z339 4),Z3789,Z7458,(R u4 Z339 4)⟩,⟨Z1090,(R (R Z5100 u91 91) u126 126),Z1090,Z1090⟩,⟨(R u53 Z1885 53),(R Z5794 u126 126),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2727 53),Z7042,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4196 u87 87) u91 91),Z7579,(R u4 Z560 4)⟩,⟨(R u57 Z1251 57),(R (R (R Z5273 u87 87) u106 106) u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2026,Z6718,Z2026,Z2026⟩,⟨(R u124 (R u122 Z3094 122) 124),Z7139,(R u124 (R u122 Z3094 122) 124),(R u124 (R u122 Z3094 122) 124)⟩⟩,⟨⟨Z707,(R Z4587 u106 106),Z7698,Z707⟩,⟨(R u78 Z1534 78),(R (R Z5417 u90 90) u126 126),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R (R Z2290 u106 106) u112 112),Z6845,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3425,Z7239,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3489,Z7268,(R u1 Z16 1)⟩,⟨Z730,(R Z4704 u126 126),Z7743,Z730⟩,⟨Z1573,(R (R (R Z5495 u91 91) u114 114) u120 120),Z1573,Z1573⟩,⟨Z2348,Z6893,Z2348,Z2348⟩⟩,⟨⟨(R u1 Z180 1),Z3671,Z7405,(R u1 Z180 1)⟩,⟨Z940,Z5007,Z940,Z940⟩,⟨Z1773,(R Z5661 u126 126),Z1773,Z1773⟩,⟨(R u64 (R u48 Z2473 48) 64),Z6978,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩⟩,⟨⟨Z387,Z3833,Z7484,Z387⟩,⟨Z1123,(R (R Z5153 u106 106) u120 120),Z1123,Z1123⟩,⟨Z1948,(R (R Z5864 u120 120) u126 126),Z1948,Z1948⟩,⟨(R u53 Z2758 53),Z7071,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z614,(R Z4316 u91 91),Z7623,Z614⟩,⟨Z1394,(R (R (R Z5323 u90 90) u91 91) u120 120),Z1394,Z1394⟩,⟨(R (R Z2081 u112 112) u120 120),Z6758,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u64 (R u48 Z3267 48) 64),Z7176,(R u64 (R u48 Z3267 48) 64),(R u64 (R u48 Z3267 48) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3538,Z7298,(R u65 Z33 65)⟩,⟨Z746,Z4910,Z7783,Z746⟩,⟨Z1618,(R Z5538 u120 120),Z1618,Z1618⟩,⟨(R u48 Z2404 48),Z6913,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z251,Z3716,Z7425,Z251⟩,⟨(R u4 Z987 4),(R Z5034 u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1815,(R Z5704 u120 120),Z1815,Z1815⟩,⟨Z2622,Z7002,Z2622,Z2622⟩⟩,⟨⟨(R Z466 u14 14),Z3879,Z7516,(R Z466 u14 14)⟩,⟨Z1151,(R (R Z5199 u87 87) u90 90),Z1151,Z1151⟩,⟨Z1972,Z6253,Z1972,Z1972⟩,⟨(R u53 Z2820 53),Z7091,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4408 u120 120),Z7650,(R u78 Z679 78)⟩,⟨Z1470,(R (R Z5346 u90 90) u114 114),Z1470,Z1470⟩,⟨Z2189,Z6789,Z2189,Z2189⟩,⟨Z3339,Z7194,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3582,Z7341,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z779 u14 14),(R Z4938 u90 90),Z7813,(R Z779 u14 14)⟩,⟨Z1643,(R Z5579 u126 126),Z1643,Z1643⟩,⟨Z2439,Z6932,Z2439,Z2439⟩⟩,⟨⟨Z304,Z3760,Z7442,Z304⟩,⟨(R u53 Z1038 53),(R (R Z5073 u90 90) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1853 68),(R (R Z5759 u106 106) u126 126),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2689,Z7024,Z2689,Z2689⟩⟩,⟨⟨Z532,(R Z4108 u120 120),Z7561,Z532⟩,⟨Z1219,(R (R Z5245 u87 87) u126 126),Z1219,Z1219⟩,⟨Z2007,Z6545,Z2007,Z2007⟩,⟨(R u57 Z2922 57),Z7121,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4511,Z7674,(R u78 Z695 78)⟩,⟨Z1505,(R (R Z5384 u90 90) u114 114),Z1505,Z1505⟩,⟨Z2224,Z6823,Z2224,Z2224⟩,⟨Z3385,Z7222,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3619,Z7366,(R u68 Z161 68)⟩,⟨Z882,(R (R Z4964 u91 91) u126 126),Z7843,Z882⟩,⟨Z1712,(R (R Z5615 u106 106) u126 126),Z1712,Z1712⟩,⟨(R u64 (R u48 Z2457 48) 64),Z6953,(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩⟩,⟨⟨(R u4 Z346 4),Z3794,Z7463,(R u4 Z346 4)⟩,⟨Z1100,Z5107,Z1100,Z1100⟩,⟨(R u117 Z1903 117),(R Z5809 u126 126),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2732 53),Z7046,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4206 u87 87),Z7588,(R u4 Z566 4)⟩,⟨Z1300,(R (R Z5281 u87 87) u120 120),Z1300,Z1300⟩,⟨Z2030,Z6725,Z2030,Z2030⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7143,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z711,(R Z4614 u126 126),Z7702,Z711⟩,⟨Z1554,(R Z5431 u91 91),Z1554,Z1554⟩,⟨Z2299,Z6852,Z2299,Z2299⟩,⟨Z3441,Z7245,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,Z7279,(R u65 Z21 65)⟩,⟨Z734,(R (R Z4716 u120 120) u126 126),Z7754,Z734⟩,⟨Z1589,(R (R (R Z5504 u91 91) u120 120) u126 126),Z1589,Z1589⟩,⟨Z2353,Z6901,Z2353,Z2353⟩⟩,⟨⟨(R u65 Z206 65),Z3680,Z7409,(R u65 Z206 65)⟩,⟨(R (R Z964 u87 87) u91 91),(R Z5013 u106 106),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1782,(R (R Z5670 u106 106) u126 126),Z1782,Z1782⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6983,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u1 Z398 1),Z3840,Z7492,(R u1 Z398 1)⟩,⟨Z1127,(R Z5168 u120 120),Z1127,Z1127⟩,⟨Z1955,Z5989,Z1955,Z1955⟩,⟨(R u53 Z2762 53),Z7076,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4354 u91 91) u120 120),Z7633,(R Z620 u14 14)⟩,⟨Z1415,(R Z5328 u90 90),Z1415,Z1415⟩,⟨(R u57 Z2095 57),Z6773,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 Z3279 64),Z7180,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3543,Z7303,(R u4 (R u1 Z37 1) 4)⟩,⟨Z750,Z4916,Z7788,Z750⟩,⟨(R u64 Z1622 64),(R (R Z5549 u106 106) u126 126),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R u48 Z2408 48),Z6919,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R u78 Z263 78),Z3722,Z7429,(R u78 Z263 78)⟩,⟨(R u68 Z1002 68),(R Z5046 u114 114),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1822 4),(R Z5721 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2639,Z7006,Z2639,Z2639⟩⟩,⟨⟨Z499,Z3884,Z7526,Z499⟩,⟨Z1182,(R (R Z5211 u87 87) u91 91),Z1182,Z1182⟩,⟨Z1976,Z6361,Z1976,Z1976⟩,⟨(R u117 Z2844 117),Z7098,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4446 u114 114),Z7657,(R u78 Z683 78)⟩,⟨Z1475,(R Z5352 u90 90),Z1475,Z1475⟩,⟨Z2195,Z6796,Z2195,Z2195⟩,⟨Z3353,Z7199,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3589,Z7348,(R u4 Z147 4)⟩,⟨(R u78 Z798 78),(R (R Z4942 u90 90) u106 106),Z7820,(R u78 Z798 78)⟩,⟨(R Z1654 u128 128),Z5587,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2443,Z6936,Z2443,Z2443⟩⟩,⟨⟨Z322,Z3776,Z7449,Z322⟩,⟨(R u117 Z1056 117),(R Z5079 u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1860 68),(R (R (R Z5775 u106 106) u114 114) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u124 Z2700 124),Z7031,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R Z544 u91 91),Z4138,Z7568,(R Z544 u91 91)⟩,⟨(R (R Z1231 u87 87) u120 120),(R (R Z5256 u87 87) u126 126),(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z2011,Z6561,Z2011,Z2011⟩,⟨(R (R u57 Z2929 57) u58 58),Z7125,(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4546 u126 126),Z7682,(R u78 Z699 78)⟩,⟨Z1513,(R (R Z5395 u90 90) u126 126),Z1513,Z1513⟩,⟨(R (R Z2239 u105 105) u123 123),Z6827,(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,⟨Z3412,Z7228,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3632,Z7384,(R u68 Z165 68)⟩,⟨Z890,(R Z4975 u120 120),Z890,Z890⟩,⟨Z1724,(R Z5628 u120 120),Z1724,Z1724⟩,⟨(R u48 Z2461 48),Z6964,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u4 Z353 4),Z3800,Z7469,(R u4 Z353 4)⟩,⟨Z1105,Z5115,Z1105,Z1105⟩,⟨(R u117 Z1913 117),(R (R Z5824 u114 114) u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2737 117),Z7050,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4236 u87 87),Z7599,(R u68 Z581 68)⟩,⟨(R Z1312 u58 58),(R (R Z5288 u87 87) u120 120),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u48 Z2038 48),Z6733,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u64 Z3173 64),Z7159,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z715,(R Z4636 u120 120),Z7719,Z715⟩,⟨Z1558,(R (R Z5450 u91 91) u120 120),Z1558,Z1558⟩,⟨Z2318,Z6869,Z2318,Z2318⟩,⟨Z3463,Z7250,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3470,Z7255,(R u1 Z7 1)⟩,⟨Z720,(R (R Z4680 u114 114) u120 120),Z7727,Z720⟩,⟨Z1566,(R (R (R Z5469 u91 91) u106 106) u120 120),Z1566,Z1566⟩,⟨Z2325,Z6881,Z2325,Z2325⟩⟩,⟨⟨(R u68 Z170 68),Z3641,Z7393,(R u68 Z170 68)⟩,⟨Z917,Z4991,Z917,Z917⟩,⟨Z1736,(R Z5645 u126 126),Z1736,Z1736⟩,⟨(R u64 (R u48 Z2466 48) 64),Z6971,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩⟩,⟨⟨(R u68 Z371 68),Z3808,Z7475,(R u68 Z371 68)⟩,⟨Z1114,Z5126,Z1114,Z1114⟩,⟨Z1933,(R Z5834 u120 120),Z1933,Z1933⟩,⟨(R u117 Z2751 117),Z7057,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4251 u87 87),Z7605,(R u68 Z590 68)⟩,⟨Z1349,(R (R Z5305 u87 87) u126 126),Z1349,Z1349⟩,⟨Z2053,Z6740,Z2053,Z2053⟩,⟨Z3237,Z7165,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3506,Z7287,(R u65 Z26 65)⟩,⟨Z739,(R Z4730 u126 126),Z7766,Z739⟩,⟨Z1606,Z5512,Z1606,Z1606⟩,⟨(R u48 Z2362 48),Z6906,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨(R u65 Z214 65),Z3688,Z7417,(R u65 Z214 65)⟩,⟨(R u4 Z973 4),Z5021,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1791,(R Z5683 u120 120),Z1791,Z1791⟩,⟨(R Z2581 u58 58),Z6992,(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3868,Z7502,(R (R Z436 u89 89) u105 105)⟩,⟨Z1137,(R Z5185 u126 126),Z1137,Z1137⟩,⟨Z1963,Z6185,Z1963,Z1963⟩,⟨(R u53 Z2807 53),Z7082,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z629 78),Z4378,Z7643,(R u78 Z629 78)⟩,⟨(R u124 Z1438 124),(R (R Z5338 u90 90) u126 126),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2149,Z6781,Z2149,Z2149⟩,⟨Z3319,Z7186,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3566,Z7330,(R u68 (R u65 Z64 65) 68)⟩,⟨Z755,(R Z4928 u87 87),Z7800,Z755⟩,⟨Z1627,(R Z5562 u120 120),Z1627,Z1627⟩,⟨Z2414,Z6924,Z2414,Z2414⟩⟩,⟨⟨Z289,Z3735,Z7435,Z289⟩,⟨(R u68 Z1012 68),(R Z5053 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1833 4),(R (R Z5741 u114 114) u126 126),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R Z2663 u113 113) u123 123),Z7014,(R (R Z2663 u113 113) u123 123),(R (R Z2663 u113 113) u123 123)⟩⟩,⟨⟨Z514,(R Z4056 u87 87),Z7536,Z514⟩,⟨Z1189,(R (R Z5231 u87 87) u120 120),Z1189,Z1189⟩,⟨Z1995,Z6471,Z1995,Z1995⟩,⟨(R u64 Z2876 64),Z7112,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4461 u126 126),Z7664,(R u78 Z688 78)⟩,⟨(R Z1497 u125 125),(R Z5364 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2207,Z6809,Z2207,Z2207⟩,⟨Z3373,Z7210,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3596,Z7357,(R u4 Z153 4)⟩,⟨(R u65 Z840 65),(R (R Z4948 u90 90) u120 120),Z7830,(R u65 Z840 65)⟩,⟨Z1659,(R Z5596 u126 126),Z1659,Z1659⟩,⟨(R Z2448 u112 112),Z6941,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R Z333 u87 87),Z3784,Z7455,(R Z333 u87 87)⟩,⟨Z1076,(R Z5087 u90 90),Z1076,Z1076⟩,⟨Z1871,(R (R Z5785 u106 106) u120 120),Z1871,Z1871⟩,⟨(R u53 Z2724 53),Z7039,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z554 4),Z4185,Z7575,(R u4 Z554 4)⟩,⟨(R u57 Z1242 57),(R (R Z5266 u87 87) u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2023,Z6714,Z2023,Z2023⟩,⟨(R u57 Z3015 57),Z7132,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z4576 u106 106) u120 120),Z7692,(R u78 Z704 78)⟩,⟨(R Z1526 u14 14),(R (R Z5410 u90 90) u126 126),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R Z2266 u60 60),Z6837,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3420,Z7235,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3481,Z7261,(R u1 Z13 1)⟩,⟨Z724,(R Z4696 u120 120),Z7738,Z724⟩,⟨Z1570,(R (R Z5479 u91 91) u126 126),Z1570,Z1570⟩,⟨(R Z2345 u125 125),Z6889,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u68 Z174 68),Z3647,Z7400,(R u68 Z174 68)⟩,⟨Z930,Z5001,Z930,Z930⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5653 u106 106),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u64 (R u48 Z2470 48) 64),Z6975,(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩⟩,⟨⟨(R u68 Z378 68),Z3829,Z7480,(R u68 Z378 68)⟩,⟨Z1118,(R Z5144 u120 120),Z1118,Z1118⟩,⟨Z1942,(R (R (R Z5858 u114 114) u120 120) u126 126),Z1942,Z1942⟩,⟨(R u53 Z2755 53),Z7068,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z611,(R (R Z4298 u90 90) u120 120),Z7619,Z611⟩,⟨Z1363,(R (R Z5312 u87 87) u126 126),Z1363,Z1363⟩,⟨(R Z2078 u112 112),Z6749,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R (R (R Z3260 u123 123) u125 125) u128 128),Z7173,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3531,Z7295,(R u65 Z30 65)⟩,⟨Z743,(R Z4906 u91 91),Z7779,Z743⟩,⟨Z1614,(R Z5528 u120 120),Z1614,Z1614⟩,⟨Z2401,Z6910,Z2401,Z2401⟩⟩,⟨⟨Z228,Z3710,Z7421,Z228⟩,⟨(R u4 Z982 4),(R Z5030 u114 114),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1808,(R Z5700 u126 126),Z1808,Z1808⟩,⟨Z2618,Z6997,Z2618,Z2618⟩⟩,⟨⟨(R Z461 u14 14),Z3876,Z7510,(R Z461 u14 14)⟩,⟨Z1146,(R (R (R Z5193 u87 87) u90 90) u91 91),Z1146,Z1146⟩,⟨Z1968,Z6211,Z1968,Z1968⟩,⟨(R u53 Z2817 53),Z7086,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4405 u120 120),Z7647,(R u78 Z635 78)⟩,⟨Z1450,(R (R Z5342 u90 90) u106 106),Z1450,Z1450⟩,⟨(R Z2159 u58 58),Z6786,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3327,Z7191,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3577,Z7337,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u48 Z765 48),(R (R Z4933 u87 87) u120 120),Z7808,(R u48 Z765 48)⟩,⟨Z1637,(R (R Z5575 u114 114) u126 126),Z1637,Z1637⟩,⟨Z2419,Z6928,Z2419,Z2419⟩⟩,⟨⟨Z301,Z3741,Z7439,Z301⟩,⟨Z1023,(R Z5065 u87 87),Z1023,Z1023⟩,⟨(R u4 Z1838 4),(R Z5749 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2672,Z7020,Z2672,Z2672⟩⟩,⟨⟨Z520,(R Z4105 u120 120),Z7554,Z520⟩,⟨Z1203,(R Z5236 u87 87),Z1203,Z1203⟩,⟨Z2003,Z6535,Z2003,Z2003⟩,⟨Z2882,Z7118,Z2882,Z2882⟩⟩,⟨⟨(R u78 Z692 78),(R Z4506 u126 126),Z7670,(R u78 Z692 78)⟩,⟨Z1501,(R (R (R Z5378 u90 90) u106 106) u120 120),Z1501,Z1501⟩,⟨Z2215,Z6819,Z2215,Z2215⟩,⟨Z3380,Z7218,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3611,Z7363,(R u4 Z157 4)⟩,⟨Z869,(R (R Z4960 u91 91) u114 114),Z7837,Z869⟩,⟨(R u65 Z1689 65),(R Z5606 u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2452 u112 112),Z6947,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨(R u4 Z340 4),Z3791,Z7459,(R u4 Z340 4)⟩,⟨Z1093,Z5102,Z1093,Z1093⟩,⟨(R u53 Z1888 53),Z5795,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2728 53),Z7043,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4200 u87 87),Z7582,(R u4 Z561 4)⟩,⟨Z1294,(R (R (R Z5275 u87 87) u106 106) u126 126),Z1294,Z1294⟩,⟨Z2027,Z6719,Z2027,Z2027⟩,⟨(R u124 Z3098 124),Z7140,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z708,Z4602,Z7699,Z708⟩,⟨(R u78 Z1540 78),(R (R Z5427 u91 91) u120 120),(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2295,Z6849,Z2295,Z2295⟩,⟨Z3427,Z7242,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3491,Z7269,(R u1 Z17 1)⟩,⟨Z731,(R (R Z4713 u120 120) u126 126),Z7744,Z731⟩,⟨Z1578,(R (R (R Z5497 u91 91) u114 114) u126 126),Z1578,Z1578⟩,⟨(R u48 Z2349 48),Z6895,(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨(R u1 Z181 1),Z3674,Z7406,(R u1 Z181 1)⟩,⟨Z941,(R Z5008 u120 120),Z941,Z941⟩,⟨Z1776,Z5662,Z1776,Z1776⟩,⟨(R u64 (R u48 Z2474 48) 64),Z6979,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩⟩,⟨⟨(R u1 Z389 1),Z3835,Z7486,(R u1 Z389 1)⟩,⟨Z1124,(R (R Z5155 u106 106) u126 126),Z1124,Z1124⟩,⟨Z1949,(R Z5865 u120 120),Z1949,Z1949⟩,⟨(R u53 Z2759 53),Z7072,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z615,(R Z4320 u91 91),Z7627,Z615⟩,⟨Z1395,(R (R (R Z5325 u90 90) u91 91) u126 126),Z1395,Z1395⟩,⟨(R (R Z2082 u112 112) u120 120),Z6761,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u64 (R u48 Z3272 48) 64),Z7177,(R u64 (R u48 Z3272 48) 64),(R u64 (R u48 Z3272 48) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3539,Z7299,(R u65 Z34 65)⟩,⟨Z747,(R Z4911 u106 106),Z7784,Z747⟩,⟨(R u64 Z1619 64),(R Z5540 u126 126),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u48 Z2405 48),Z6914,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R Z253 u14 14),Z3718,Z7426,(R Z253 u14 14)⟩,⟨(R u4 Z989 4),Z5035,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1816,(R Z5707 u126 126),Z1816,Z1816⟩,⟨Z2623,Z7003,Z2623,Z2623⟩⟩,⟨⟨(R u78 Z467 78),Z3881,Z7518,(R u78 Z467 78)⟩,⟨Z1153,(R (R (R Z5204 u87 87) u90 90) u120 120),Z1153,Z1153⟩,⟨Z1973,Z6309,Z1973,Z1973⟩,⟨(R u53 Z2821 53),Z7093,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4414 u126 126),Z7654,(R u78 Z680 78)⟩,⟨Z1471,(R Z5347 u90 90),Z1471,Z1471⟩,⟨Z2190,Z6790,Z2190,Z2190⟩,⟨Z3341,Z7196,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3583,Z7343,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u78 Z786 78),(R Z4939 u90 90),Z7815,(R u78 Z786 78)⟩,⟨Z1644,(R (R Z5582 u120 120) u126 126),Z1644,Z1644⟩,⟨Z2440,Z6933,Z2440,Z2440⟩⟩,⟨⟨Z306,Z3761,Z7445,Z306⟩,⟨(R u53 Z1039 53),(R Z5074 u90 90),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u68 Z1854 68),(R Z5763 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2690 u60 60),Z7025,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4114 u126 126),Z7562,(R Z540 u91 91)⟩,⟨Z1222,(R Z5247 u87 87),Z1222,Z1222⟩,⟨Z2008,Z6549,Z2008,Z2008⟩,⟨(R u57 Z2926 57),Z7122,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z696 78),Z4536,Z7675,(R u78 Z696 78)⟩,⟨Z1507,(R (R Z5386 u90 90) u120 120),Z1507,Z1507⟩,⟨Z2233,Z6824,Z2233,Z2233⟩,⟨Z3386,Z7223,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3620,Z7367,(R u68 Z162 68)⟩,⟨Z885,Z4966,Z7844,Z885⟩,⟨Z1718,(R Z5616 u106 106),Z1718,Z1718⟩,⟨(R u48 Z2458 48),Z6959,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R u4 Z347 4),Z3795,Z7464,(R u4 Z347 4)⟩,⟨Z1101,(R Z5111 u120 120),Z1101,Z1101⟩,⟨(R u117 Z1905 117),(R (R Z5812 u120 120) u126 126),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2733 53),Z7047,(R u53 Z2733 53),(R u53 Z2733 53)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4212 u87 87),Z7591,(R u68 Z574 68)⟩,⟨Z1302,(R (R Z5283 u87 87) u126 126),Z1302,Z1302⟩,⟨(R u48 Z2032 48),Z6728,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7148,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z712,(R Z4616 u126 126),Z7703,Z712⟩,⟨Z1555,(R Z5432 u91 91),Z1555,Z1555⟩,⟨Z2308,Z6853,Z2308,Z2308⟩,⟨Z3445,Z7246,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,Z7280,(R u65 Z22 65)⟩,⟨Z735,(R Z4718 u120 120),Z7756,Z735⟩,⟨Z1595,(R (R Z5505 u91 91) u120 120),Z1595,Z1595⟩,⟨Z2354,Z6902,Z2354,Z2354⟩⟩,⟨⟨(R u65 Z207 65),Z3682,Z7411,(R u65 Z207 65)⟩,⟨(R Z967 u91 91),(R Z5016 u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1787,(R Z5671 u106 106),Z1787,Z1787⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6985,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u1 Z402 1),Z3841,Z7495,(R u1 Z402 1)⟩,⟨Z1128,(R Z5170 u126 126),Z1128,Z1128⟩,⟨Z1957,Z6061,Z1957,Z1957⟩,⟨(R u53 Z2763 53),Z7077,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4355 u91 91) u120 120),Z7634,(R Z621 u14 14)⟩,⟨(R Z1417 u60 60),(R Z5329 u90 90),(R Z1417 u60 60),(R Z1417 u60 60)⟩,⟨(R u57 Z2100 57),Z6775,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u64 (R u48 Z3280 48) 64),Z7182,(R u64 (R u48 Z3280 48) 64),(R u64 (R u48 Z3280 48) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3546,Z7304,(R u4 (R u1 Z38 1) 4)⟩,⟨Z751,(R Z4917 u120 120),Z7791,Z751⟩,⟨Z1623,(R Z5550 u106 106),Z1623,Z1623⟩,⟨(R u48 Z2409 48),Z6920,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R u78 Z268 78),Z3724,Z7430,(R u78 Z268 78)⟩,⟨(R u68 Z1004 68),(R Z5047 u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1825 4),(R Z5723 u126 126),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2645,Z7007,Z2645,Z2645⟩⟩,⟨⟨Z500,Z3885,Z7527,Z500⟩,⟨Z1183,(R (R Z5214 u87 87) u91 91),Z1183,Z1183⟩,⟨Z1977,Z6409,Z1977,Z1977⟩,⟨(R u117 Z2846 117),Z7107,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z684 78),Z4450,Z7658,(R u78 Z684 78)⟩,⟨Z1476,(R (R Z5353 u90 90) u106 106),Z1476,Z1476⟩,⟨Z2196,Z6798,Z2196,Z2196⟩,⟨Z3355,Z7200,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3591,Z7349,(R u4 Z149 4)⟩,⟨(R Z809 u112 112),(R Z4943 u90 90),Z7821,(R Z809 u112 112)⟩,⟨(R Z1655 u128 128),(R Z5588 u106 106),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2444,Z6937,Z2444,Z2444⟩⟩,⟨⟨(R Z328 u87 87),Z3778,Z7450,(R Z328 u87 87)⟩,⟨(R u117 Z1058 117),(R Z5080 u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1862 68),(R (R Z5778 u106 106) u114 114),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u124 Z2701 124),Z7032,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R Z545 u91 91),Z4140,Z7569,(R Z545 u91 91)⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5257 u87 87),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨Z2012,Z6577,Z2012,Z2012⟩,⟨(R u57 Z3010 57),Z7126,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4547 u126 126),Z7683,(R u78 Z700 78)⟩,⟨Z1515,(R (R Z5403 u90 90) u114 114),Z1515,Z1515⟩,⟨(R Z2240 u123 123),Z6829,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3413,Z7229,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3633,Z7385,(R u68 Z166 68)⟩,⟨(R Z911 u90 90),(R Z4977 u126 126),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1726,(R Z5630 u126 126),Z1726,Z1726⟩,⟨(R u64 (R u48 Z2462 48) 64),Z6965,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩⟩,⟨⟨(R u68 Z361 68),Z3801,Z7470,(R u68 Z361 68)⟩,⟨Z1107,Z5116,Z1107,Z1107⟩,⟨(R u117 Z1914 117),(R (R Z5826 u114 114) u126 126),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2740 117),Z7051,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4238 u87 87) u120 120),Z7600,(R u68 Z583 68)⟩,⟨(R Z1313 u58 58),(R (R Z5290 u87 87) u126 126),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R u48 Z2039 48),Z6734,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u64 Z3174 64),Z7160,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z716,(R Z4642 u126 126),Z7720,Z716⟩,⟨Z1559,(R (R Z5452 u91 91) u126 126),Z1559,Z1559⟩,⟨Z2319,Z6870,Z2319,Z2319⟩,⟨Z3464,Z7251,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3471,Z7258,(R u1 Z8 1)⟩,⟨Z721,(R (R Z4686 u114 114) u126 126),Z7728,Z721⟩,⟨Z1567,(R (R (R Z5471 u91 91) u106 106) u126 126),Z1567,Z1567⟩,⟨Z2336,Z6884,Z2336,Z2336⟩⟩,⟨⟨(R u68 Z171 68),Z3642,Z7395,(R u68 Z171 68)⟩,⟨Z922,Z4994,Z922,Z922⟩,⟨Z1737,(R (R Z5648 u120 120) u126 126),Z1737,Z1737⟩,⟨(R u48 Z2467 48),Z6972,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R u68 Z372 68),Z3823,Z7476,(R u68 Z372 68)⟩,⟨Z1115,Z5127,Z1115,Z1115⟩,⟨Z1935,(R Z5837 u126 126),Z1935,Z1935⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),Z7058,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4256 u90 90) u91 91),Z7612,(R u68 Z592 68)⟩,⟨Z1350,(R Z5306 u87 87),Z1350,Z1350⟩,⟨Z2057,Z6742,Z2057,Z2057⟩,⟨Z3257,Z7167,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3527,Z7288,(R u65 Z27 65)⟩,⟨Z740,(R Z4731 u126 126),Z7769,Z740⟩,⟨Z1611,(R Z5517 u120 120),Z1611,Z1611⟩,⟨Z2365,Z6907,Z2365,Z2365⟩⟩,⟨⟨(R u65 Z218 65),Z3690,Z7418,(R u65 Z218 65)⟩,⟨(R u4 Z976 4),(R Z5025 u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1796,(R Z5685 u126 126),Z1796,Z1796⟩,⟨(R Z2582 u58 58),Z6993,(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨Z440,Z3873,Z7506,Z440⟩,⟨Z1138,(R (R Z5188 u120 120) u126 126),Z1138,Z1138⟩,⟨Z1964,Z6187,Z1964,Z1964⟩,⟨(R u53 Z2808 53),Z7083,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4382 u106 106),Z7644,(R u78 Z631 78)⟩,⟨(R u124 Z1439 124),(R Z5339 u90 90),(R u124 Z1439 124),(R u124 Z1439 124)⟩,⟨Z2151,Z6782,Z2151,Z2151⟩,⟨Z3321,Z7188,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3568,Z7332,(R u68 (R u65 Z65 65) 68)⟩,⟨Z756,(R Z4929 u87 87),Z7804,Z756⟩,⟨Z1633,(R Z5564 u126 126),Z1633,Z1633⟩,⟨Z2415,Z6925,Z2415,Z2415⟩⟩,⟨⟨Z291,Z3737,Z7436,Z291⟩,⟨(R u68 Z1013 68),(R Z5056 u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1834 4),(R Z5743 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R Z2665 u113 113) u123 123),Z7016,(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩⟩,⟨⟨Z515,(R Z4060 u90 90),Z7540,Z515⟩,⟨Z1191,(R (R Z5233 u87 87) u126 126),Z1191,Z1191⟩,⟨Z1998,Z6473,Z1998,Z1998⟩,⟨(R u64 Z2877 64),Z7114,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4462 u126 126),Z7665,(R u78 Z689 78)⟩,⟨(R (R Z1498 u89 89) u125 125),(R (R Z5369 u90 90) u120 120),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨Z2210,Z6811,Z2210,Z2210⟩,⟨Z3375,Z7211,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3601,Z7358,(R u4 Z154 4)⟩,⟨(R u65 Z843 65),(R (R Z4950 u90 90) u126 126),Z7833,(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),Z5597,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2449 u112 112),Z6942,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨Z334,Z3786,Z7456,Z334⟩,⟨Z1087,(R Z5088 u91 91),Z1087,Z1087⟩,⟨(R u53 Z1874 53),(R (R Z5788 u106 106) u126 126),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2725 53),Z7040,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4187,Z7576,(R u4 Z555 4)⟩,⟨(R u57 Z1248 57),(R Z5267 u87 87),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2024,Z6716,Z2024,Z2024⟩,⟨(R u124 (R u122 Z3092 122) 124),Z7133,(R u124 (R u122 Z3092 122) 124),(R u124 (R u122 Z3092 122) 124)⟩⟩,⟨⟨Z705,(R (R Z4584 u106 106) u126 126),Z7693,Z705⟩,⟨Z1528,(R (R (R Z5413 u90 90) u120 120) u126 126),Z1528,Z1528⟩,⟨(R u124 Z2276 124),Z6842,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3422,Z7236,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3483,Z7262,(R u1 Z14 1)⟩,⟨Z728,(R Z4701 u126 126),Z7739,Z728⟩,⟨Z1571,(R (R Z5484 u91 91) u120 120),Z1571,Z1571⟩,⟨(R (R Z2346 u105 105) u125 125),Z6890,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩⟩,⟨⟨Z175,Z3649,Z7401,Z175⟩,⟨Z935,Z5004,Z935,Z935⟩,⟨Z1765,(R Z5657 u114 114),Z1765,Z1765⟩,⟨(R u64 (R u48 Z2471 48) 64),Z6976,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩⟩,⟨⟨(R u68 Z379 68),Z3830,Z7481,(R u68 Z379 68)⟩,⟨Z1120,(R Z5146 u126 126),Z1120,Z1120⟩,⟨Z1943,(R (R Z5859 u114 114) u120 120),Z1943,Z1943⟩,⟨(R u53 Z2756 53),Z7069,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z612,(R (R Z4300 u90 90) u120 120),Z7620,Z612⟩,⟨Z1364,(R (R Z5313 u90 90) u91 91),Z1364,Z1364⟩,⟨(R Z2079 u120 120),Z6752,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3263 u123 123) u125 125),Z7174,(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3534,Z7296,(R u65 Z31 65)⟩,⟨Z744,Z4907,Z7780,Z744⟩,⟨(R u64 Z1616 64),(R Z5530 u126 126),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u48 Z2402 48),Z6911,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R Z249 u14 14),Z3712,Z7423,(R Z249 u14 14)⟩,⟨(R u4 Z984 4),Z5031,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1813,Z5701,Z1813,Z1813⟩,⟨Z2620,Z6998,Z2620,Z2620⟩⟩,⟨⟨(R Z462 u14 14),Z3877,Z7512,(R Z462 u14 14)⟩,⟨Z1147,(R (R Z5194 u87 87) u90 90),Z1147,Z1147⟩,⟨Z1970,Z6213,Z1970,Z1970⟩,⟨(R u53 Z2818 53),Z7087,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z641,(R Z4406 u120 120),Z7648,Z641⟩,⟨Z1455,(R Z5343 u90 90),Z1455,Z1455⟩,⟨(R Z2161 u58 58),Z6787,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3331,Z7192,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3579,Z7339,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u48 Z767 48),(R (R Z4935 u87 87) u126 126),Z7810,(R u48 Z767 48)⟩,⟨Z1638,(R Z5576 u114 114),Z1638,Z1638⟩,⟨Z2420,Z6929,Z2420,Z2420⟩⟩,⟨⟨Z302,Z3756,Z7440,Z302⟩,⟨(R u53 Z1027 53),(R (R Z5069 u87 87) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1848 68),(R Z5752 u126 126),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2678,Z7022,Z2678,Z2678⟩⟩,⟨⟨Z523,(R Z4106 u120 120),Z7555,Z523⟩,⟨Z1207,(R Z5239 u87 87),Z1207,Z1207⟩,⟨Z2004,Z6537,Z2004,Z2004⟩,⟨(R u57 Z2920 57),Z7119,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4508 u126 126),Z7671,(R u78 Z693 78)⟩,⟨Z1502,(R (R (R Z5380 u90 90) u106 106) u126 126),Z1502,Z1502⟩,⟨Z2220,Z6821,Z2220,Z2220⟩,⟨Z3382,Z7220,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3613,Z7364,(R u4 Z158 4)⟩,⟨Z873,(R Z4961 u91 91),Z7838,Z873⟩,⟨(R u65 Z1698 65),(R Z5609 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u48 Z2455 48),Z6948,(R u48 Z2455 48),(R u48 Z2455 48)⟩⟩,⟨⟨(R u4 Z341 4),Z3792,Z7461,(R u4 Z341 4)⟩,⟨Z1098,(R Z5105 u106 106),Z1098,Z1098⟩,⟨(R u53 Z1891 53),(R (R Z5803 u114 114) u120 120),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2729 53),Z7044,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4202 u87 87),Z7584,(R u4 Z563 4)⟩,⟨Z1296,(R (R Z5276 u87 87) u106 106),Z1296,Z1296⟩,⟨Z2028,Z6721,Z2028,Z2028⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),Z7141,(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨Z709,(R Z4606 u120 120),Z7700,Z709⟩,⟨(R (R Z1548 u90 90) u126 126),(R (R Z5429 u91 91) u126 126),(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨Z2296,Z6850,Z2296,Z2296⟩,⟨Z3428,Z7243,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3493,Z7272,(R u1 Z18 1)⟩,⟨Z732,(R (R Z4714 u120 120) u126 126),Z7748,Z732⟩,⟨Z1582,(R (R Z5499 u91 91) u120 120),Z1582,Z1582⟩,⟨(R u48 Z2350 48),Z6898,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨(R u1 Z186 1),Z3675,Z7407,(R u1 Z186 1)⟩,⟨Z942,(R Z5010 u126 126),Z942,Z942⟩,⟨Z1777,(R Z5664 u106 106),Z1777,Z1777⟩,⟨(R u48 Z2476 48),Z6980,(R u48 Z2476 48),(R u48 Z2476 48)⟩⟩,⟨⟨(R u1 Z392 1),Z3837,Z7490,(R u1 Z392 1)⟩,⟨Z1125,(R Z5156 u106 106),Z1125,Z1125⟩,⟨Z1952,(R Z5868 u126 126),Z1952,Z1952⟩,⟨(R u53 Z2760 53),Z7073,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z618,(R Z4328 u91 91),Z7628,Z618⟩,⟨Z1396,(R (R Z5326 u90 90) u91 91),Z1396,Z1396⟩,⟨(R u57 Z2086 57),Z6762,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 (R u48 Z3274 48) 64),Z7178,(R u64 (R u48 Z3274 48) 64),(R u64 (R u48 Z3274 48) 64)⟩⟩⟩,⟨⟨⟨Z35,Z3540,Z7301,Z35⟩,⟨Z748,Z4912,Z7785,Z748⟩,⟨Z1620,Z5541,Z1620,Z1620⟩,⟨(R u48 Z2406 48),Z6915,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R Z254 u14 14),Z3719,Z7427,(R Z254 u14 14)⟩,⟨(R u4 Z990 4),(R (R Z5043 u114 114) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1817,(R (R Z5713 u106 106) u120 120),Z1817,Z1817⟩,⟨Z2634,Z7004,Z2634,Z2634⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z3882,Z7522,(R (R Z490 u90 90) u106 106)⟩,⟨Z1154,(R (R (R Z5206 u87 87) u90 90) u126 126),Z1154,Z1154⟩,⟨Z1974,Z6325,Z1974,Z1974⟩,⟨(R u53 Z2822 53),Z7096,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4416 u126 126),Z7655,(R u78 Z681 78)⟩,⟨Z1472,(R (R Z5348 u90 90) u120 120),Z1472,Z1472⟩,⟨Z2191,Z6791,Z2191,Z2191⟩,⟨Z3351,Z7197,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3585,Z7344,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u78 Z787 78),(R Z4940 u90 90),Z7818,(R u78 Z787 78)⟩,⟨Z1646,(R Z5583 u120 120),Z1646,Z1646⟩,⟨Z2441,Z6934,Z2441,Z2441⟩⟩,⟨⟨Z307,Z3763,Z7447,Z307⟩,⟨(R u53 Z1041 53),(R Z5075 u90 90),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1857 68),(R (R Z5764 u106 106) u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2691 u60 60),Z7027,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z541,(R Z4116 u126 126),Z7564,Z541⟩,⟨(R Z1229 u87 87),(R (R Z5248 u87 87) u106 106),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z2009,Z6553,Z2009,Z2009⟩,⟨(R u57 Z2927 57),Z7123,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4538 u120 120),Z7676,(R u78 Z697 78)⟩,⟨Z1509,(R (R Z5388 u90 90) u126 126),Z1509,Z1509⟩,⟨(R (R Z2236 u105 105) u123 123),Z6825,(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,⟨Z3388,Z7224,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3621,Z7368,(R u68 Z163 68)⟩,⟨Z887,Z4968,Z7849,Z887⟩,⟨Z1720,(R Z5621 u120 120),Z1720,Z1720⟩,⟨(R u48 Z2459 48),Z6961,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R u4 Z351 4),Z3797,Z7466,(R u4 Z351 4)⟩,⟨Z1103,(R Z5113 u126 126),Z1103,Z1103⟩,⟨(R u117 Z1907 117),(R Z5813 u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2735 53),Z7048,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4220 u87 87),Z7595,(R u68 Z577 68)⟩,⟨Z1305,(R Z5284 u87 87),Z1305,Z1305⟩,⟨Z2033,Z6729,Z2033,Z2033⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7150,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z713,Z4632,Z7716,Z713⟩,⟨Z1556,(R (R Z5439 u91 91) u120 120),Z1556,Z1556⟩,⟨Z2310,Z6854,Z2310,Z2310⟩,⟨Z3446,Z7248,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3501,Z7281,(R u65 Z23 65)⟩,⟨Z736,(R Z4719 u120 120),Z7757,Z736⟩,⟨(R (R Z1600 u87 87) u91 91),(R (R Z5508 u91 91) u126 126),(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,⟨Z2356,Z6903,Z2356,Z2356⟩⟩,⟨⟨(R u65 Z208 65),Z3683,Z7412,(R u65 Z208 65)⟩,⟨(R (R Z968 u87 87) u91 91),(R (R Z5017 u106 106) u120 120),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1788,(R Z5676 u120 120),Z1788,Z1788⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6986,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z415 65),Z3854,Z7496,(R u65 Z415 65)⟩,⟨Z1132,(R (R Z5179 u114 114) u120 120),Z1132,Z1132⟩,⟨Z1959,Z6077,Z1959,Z1959⟩,⟨(R u117 Z2789 117),Z7078,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4356 u91 91) u120 120),Z7637,(R u78 Z626 78)⟩,⟨(R Z1418 u60 60),(R Z5331 u90 90),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u57 Z2102 57),Z6777,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u64 (R u48 Z3284 48) 64),Z7183,(R u64 (R u48 Z3284 48) 64),(R u64 (R u48 Z3284 48) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3548,Z7305,(R u4 (R u1 Z39 1) 4)⟩,⟨Z752,(R Z4919 u126 126),Z7792,Z752⟩,⟨(R u64 Z1624 64),(R Z5555 u120 120),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u48 Z2410 48),Z6921,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R u78 Z274 78),Z3726,Z7431,(R u78 Z274 78)⟩,⟨(R u68 Z1006 68),(R Z5049 u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1827 4),(R Z5728 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2649,Z7009,Z2649,Z2649⟩⟩,⟨⟨Z503,Z3886,Z7533,Z503⟩,⟨Z1184,(R (R (R Z5218 u87 87) u91 91) u120 120),Z1184,Z1184⟩,⟨Z1982,Z6453,Z1982,Z1982⟩,⟨(R (R Z2857 u87 87) u120 120),Z7108,(R (R Z2857 u87 87) u120 120),(R (R Z2857 u87 87) u120 120)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4453 u120 120),Z7660,(R u78 Z685 78)⟩,⟨Z1487,(R (R Z5359 u90 90) u120 120),Z1487,Z1487⟩,⟨Z2198,Z6800,Z2198,Z2198⟩,⟨Z3357,Z7204,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3593,Z7353,(R u4 Z150 4)⟩,⟨Z811,(R Z4944 u90 90),Z7823,Z811⟩,⟨(R Z1656 u128 128),Z5590,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2445,Z6938,Z2445,Z2445⟩⟩,⟨⟨Z329,Z3780,Z7451,Z329⟩,⟨(R u117 Z1059 117),(R Z5083 u90 90),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1863 68),(R (R Z5781 u106 106) u126 126),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R Z2715 u114 114) u120 120),Z7034,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩⟩,⟨⟨Z546,(R Z4166 u114 114),Z7571,Z546⟩,⟨(R (R Z1233 u87 87) u120 120),(R Z5259 u87 87),(R (R Z1233 u87 87) u120 120),(R (R Z1233 u87 87) u120 120)⟩,⟨Z2013,Z6589,Z2013,Z2013⟩,⟨(R u57 Z3012 57),Z7128,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z701 78),(R Z4548 u126 126),Z7685,(R u78 Z701 78)⟩,⟨Z1518,(R (R (R Z5404 u90 90) u114 114) u120 120),Z1518,Z1518⟩,⟨(R (R Z2241 u105 105) u123 123),Z6831,(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,⟨Z3415,Z7232,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3635,Z7386,(R u68 Z167 68)⟩,⟨(R (R Z914 u90 90) u114 114),Z4979,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1729,(R (R Z5639 u114 114) u120 120),Z1729,Z1729⟩,⟨(R u48 Z2463 48),Z6966,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R u68 Z365 68),Z3803,Z7471,(R u68 Z365 68)⟩,⟨Z1108,Z5119,Z1108,Z1108⟩,⟨(R u117 Z1917 117),(R Z5828 u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2741 117),Z7053,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4240 u87 87) u120 120),Z7601,(R u68 Z586 68)⟩,⟨Z1346,(R Z5291 u87 87),Z1346,Z1346⟩,⟨(R u48 Z2044 48),Z6736,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3183 u58 58),Z7161,(R Z3183 u58 58),(R Z3183 u58 58)⟩⟩,⟨⟨Z717,(R Z4644 u126 126),Z7721,Z717⟩,⟨Z1561,(R Z5453 u91 91),Z1561,Z1561⟩,⟨Z2320,Z6872,Z2320,Z2320⟩,⟨Z3465,Z7252,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3472,Z7259,(R u1 Z11 1)⟩,⟨Z722,(R Z4693 u120 120),Z7734,Z722⟩,⟨Z1568,(R (R Z5472 u91 91) u106 106),Z1568,Z1568⟩,⟨(R (R Z2342 u105 105) u125 125),Z6885,(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩⟩,⟨⟨(R u68 Z172 68),Z3644,Z7398,(R u68 Z172 68)⟩,⟨Z924,(R Z4998 u120 120),Z924,Z924⟩,⟨(R Z1760 u106 106),(R Z5649 u120 120),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u64 (R u48 Z2468 48) 64),Z6973,(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩⟩,⟨⟨(R u68 Z373 68),Z3827,Z7477,(R u68 Z373 68)⟩,⟨Z1116,(R Z5134 u120 120),Z1116,Z1116⟩,⟨Z1937,(R (R Z5853 u114 114) u120 120),Z1937,Z1937⟩,⟨Z2753,Z7062,Z2753,Z2753⟩⟩,⟨⟨Z595,(R Z4262 u90 90),Z7616,Z595⟩,⟨Z1358,(R (R (R Z5308 u87 87) u120 120) u126 126),Z1358,Z1358⟩,⟨Z2060,Z6745,Z2060,Z2060⟩,⟨(R (R (R Z3258 u123 123) u125 125) u128 128),Z7168,(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3528,Z7290,(R u65 Z28 65)⟩,⟨Z741,(R Z4732 u126 126),Z7773,Z741⟩,⟨Z1612,(R Z5519 u126 126),Z1612,Z1612⟩,⟨(R u78 Z2383 78),Z6908,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨(R u65 Z219 65),Z3707,Z7419,(R u65 Z219 65)⟩,⟨(R u4 Z978 4),(R Z5027 u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1797,Z5686,Z1797,Z1797⟩,⟨(R Z2585 u58 58),Z6995,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨Z450,Z3874,Z7507,Z450⟩,⟨Z1140,(R Z5189 u120 120),Z1140,Z1140⟩,⟨Z1965,Z6193,Z1965,Z1965⟩,⟨(R u53 Z2809 53),Z7084,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z632 78),Z4386,Z7645,(R u78 Z632 78)⟩,⟨(R (R Z1441 u90 90) u91 91),(R Z5340 u90 90),(R (R Z1441 u90 90) u91 91),(R (R Z1441 u90 90) u91 91)⟩,⟨Z2154,Z6783,Z2154,Z2154⟩,⟨Z3323,Z7189,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3574,Z7333,(R u4 (R u1 Z89 1) 4)⟩,⟨Z757,(R (R Z4931 u87 87) u114 114),Z7805,Z757⟩,⟨Z1634,Z5565,Z1634,Z1634⟩,⟨Z2416,Z6926,Z2416,Z2416⟩⟩,⟨⟨Z295,Z3738,Z7437,Z295⟩,⟨(R u68 Z1015 68),(R (R Z5057 u87 87) u90 90),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1836 4),(R Z5745 u126 126),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2666,Z7017,Z2666,Z2666⟩⟩,⟨⟨Z517,(R Z4064 u91 91),Z7552,Z517⟩,⟨Z1195,(R Z5234 u87 87),Z1195,Z1195⟩,⟨Z2001,Z6493,Z2001,Z2001⟩,⟨Z2878,Z7115,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z690 78),(R Z4464 u126 126),Z7667,(R u78 Z690 78)⟩,⟨(R (R Z1499 u89 89) u125 125),(R (R Z5371 u90 90) u126 126),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2212,Z6812,Z2212,Z2212⟩,⟨Z3376,Z7215,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3602,Z7359,(R u4 Z155 4)⟩,⟨(R u65 Z849 65),(R Z4952 u91 91),Z7834,(R u65 Z849 65)⟩,⟨(R u1 Z1674 1),Z5603,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2450 u112 112),Z6943,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R u4 Z335 4),Z3787,Z7457,(R u4 Z335 4)⟩,⟨Z1088,(R (R Z5098 u91 91) u120 120),Z1088,Z1088⟩,⟨(R u53 Z1879 53),(R Z5792 u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2726 53),Z7041,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4192 u87 87) u90 90),Z7578,(R u4 Z557 4)⟩,⟨(R u57 Z1250 57),(R (R Z5269 u87 87) u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2025,Z6717,Z2025,Z2025⟩,⟨(R u124 (R u122 Z3093 122) 124),Z7137,(R u124 (R u122 Z3093 122) 124),(R u124 (R u122 Z3093 122) 124)⟩⟩,⟨⟨Z706,(R Z4585 u106 106),Z7697,Z706⟩,⟨(R u78 Z1529 78),(R (R Z5414 u90 90) u120 120),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u124 Z2278 124),Z6843,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3424,Z7238,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3488,Z7263,(R u1 Z15 1)⟩,⟨Z729,(R Z4702 u126 126),Z7742,Z729⟩,⟨Z1572,(R (R Z5486 u91 91) u126 126),Z1572,Z1572⟩,⟨(R (R Z2347 u105 105) u125 125),Z6891,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩⟩,⟨⟨(R u1 Z176 1),Z3651,Z7402,(R u1 Z176 1)⟩,⟨Z938,(R Z5006 u114 114),Z938,Z938⟩,⟨Z1770,(R Z5659 u120 120),Z1770,Z1770⟩,⟨(R u48 Z2472 48),Z6977,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨Z384,Z3832,Z7483,Z384⟩,⟨Z1121,(R Z5149 u106 106),Z1121,Z1121⟩,⟨Z1945,(R (R Z5862 u114 114) u126 126),Z1945,Z1945⟩,⟨(R u53 Z2757 53),Z7070,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z613,(R (R Z4306 u90 90) u126 126),Z7621,Z613⟩,⟨Z1367,(R (R Z5319 u90 90) u91 91),Z1367,Z1367⟩,⟨(R (R Z2080 u112 112) u120 120),Z6754,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u64 Z3266 64),Z7175,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3536,Z7297,(R u65 Z32 65)⟩,⟨Z745,Z4908,Z7782,Z745⟩,⟨Z1617,Z5531,Z1617,Z1617⟩,⟨(R u48 Z2403 48),Z6912,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R Z250 u14 14),Z3713,Z7424,(R Z250 u14 14)⟩,⟨(R u4 Z986 4),(R Z5032 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1814,(R (R Z5703 u120 120) u126 126),Z1814,Z1814⟩,⟨Z2621,Z6999,Z2621,Z2621⟩⟩,⟨⟨Z464,Z3878,Z7513,Z464⟩,⟨Z1150,(R (R Z5195 u87 87) u90 90),Z1150,Z1150⟩,⟨Z1971,Z6217,Z1971,Z1971⟩,⟨(R u53 Z2819 53),Z7089,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z651,(R Z4407 u120 120),Z7649,Z651⟩,⟨Z1469,(R Z5344 u90 90),Z1469,Z1469⟩,⟨(R Z2162 u58 58),Z6788,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3337,Z7193,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3581,Z7340,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u48 Z768 48),(R (R Z4937 u90 90) u91 91),Z7812,(R u48 Z768 48)⟩,⟨Z1640,(R Z5577 u120 120),Z1640,Z1640⟩,⟨Z2438,Z6930,Z2438,Z2438⟩⟩,⟨⟨Z303,Z3758,Z7441,Z303⟩,⟨(R u53 Z1032 53),(R (R Z5071 u87 87) u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1851 68),(R (R Z5757 u106 106) u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2679,Z7023,Z2679,Z2679⟩⟩,⟨⟨Z526,(R Z4107 u120 120),Z7557,Z526⟩,⟨Z1208,(R (R Z5243 u87 87) u120 120),Z1208,Z1208⟩,⟨Z2005,Z6541,Z2005,Z2005⟩,⟨(R u57 Z2921 57),Z7120,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z694 78),Z4509,Z7673,(R u78 Z694 78)⟩,⟨Z1504,(R (R Z5381 u90 90) u106 106),Z1504,Z1504⟩,⟨Z2222,Z6822,Z2222,Z2222⟩,⟨Z3384,Z7221,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3614,Z7365,(R u68 Z160 68)⟩,⟨Z879,(R (R Z4962 u91 91) u120 120),Z7840,Z879⟩,⟨(R (R Z1706 u105 105) u113 113),(R (R Z5613 u106 106) u120 120),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R u48 Z2456 48),Z6949,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R u4 Z345 4),Z3793,Z7462,(R u4 Z345 4)⟩,⟨Z1099,Z5106,Z1099,Z1099⟩,⟨(R u117 Z1900 117),(R Z5807 u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2731 53),Z7045,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4204 u87 87),Z7586,(R u4 Z564 4)⟩,⟨Z1299,(R Z5277 u87 87),Z1299,Z1299⟩,⟨Z2029,Z6722,Z2029,Z2029⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7142,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z710,(R Z4608 u120 120),Z7701,Z710⟩,⟨Z1553,(R Z5430 u91 91),Z1553,Z1553⟩,⟨Z2297,Z6851,Z2297,Z2297⟩,⟨Z3430,Z7244,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,Z7278,(R u65 Z20 65)⟩,⟨Z733,(R (R Z4715 u120 120) u126 126),Z7750,Z733⟩,⟨Z1583,(R (R Z5501 u91 91) u126 126),Z1583,Z1583⟩,⟨(R u48 Z2351 48),Z6899,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨(R u65 Z202 65),Z3677,Z7408,(R u65 Z202 65)⟩,⟨Z947,Z5011,Z947,Z947⟩,⟨Z1779,(R (R Z5668 u106 106) u120 120),Z1779,Z1779⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6982,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u1 Z396 1),Z3839,Z7491,(R u1 Z396 1)⟩,⟨Z1126,(R Z5163 u126 126),Z1126,Z1126⟩,⟨Z1954,(R (R Z5871 u120 120) u126 126),Z1954,Z1954⟩,⟨(R u53 Z2761 53),Z7074,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z619,(R (R Z4353 u91 91) u120 120),Z7630,Z619⟩,⟨Z1397,(R Z5327 u90 90),Z1397,Z1397⟩,⟨(R u57 Z2089 57),Z6767,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 (R u48 Z3278 48) 64),Z7179,(R u64 (R u48 Z3278 48) 64),(R u64 (R u48 Z3278 48) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3542,Z7302,(R u4 (R u1 Z36 1) 4)⟩,⟨Z749,Z4913,Z7787,Z749⟩,⟨(R u64 Z1621 64),(R (R Z5547 u106 106) u120 120),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u48 Z2407 48),Z6917,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨(R u78 Z262 78),Z3721,Z7428,(R u78 Z262 78)⟩,⟨(R u68 Z999 68),(R (R Z5045 u114 114) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1818,(R (R Z5715 u106 106) u126 126),Z1818,Z1818⟩,⟨Z2635,Z7005,Z2635,Z2635⟩⟩,⟨⟨Z493,Z3883,Z7525,Z493⟩,⟨Z1155,(R (R Z5207 u87 87) u90 90),Z1155,Z1155⟩,⟨Z1975,Z6331,Z1975,Z1975⟩,⟨(R u117 Z2843 117),Z7097,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z682 78),Z4422,Z7656,(R u78 Z682 78)⟩,⟨Z1473,(R (R Z5350 u90 90) u126 126),Z1473,Z1473⟩,⟨Z2194,Z6795,Z2194,Z2194⟩,⟨Z3352,Z7198,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3586,Z7347,(R u4 Z145 4)⟩,⟨(R u78 Z796 78),(R Z4941 u90 90),Z7819,(R u78 Z796 78)⟩,⟨Z1649,(R Z5586 u126 126),Z1649,Z1649⟩,⟨Z2442,Z6935,Z2442,Z2442⟩⟩,⟨⟨Z316,Z3775,Z7448,Z316⟩,⟨(R u53 Z1043 53),(R Z5077 u90 90),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1859 68),(R (R Z5766 u106 106) u126 126),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2692 u60 60),Z7028,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4124 u87 87),Z7567,(R Z543 u91 91)⟩,⟨(R (R Z1230 u87 87) u120 120),(R (R Z5254 u87 87) u120 120),(R (R Z1230 u87 87) u120 120),(R (R Z1230 u87 87) u120 120)⟩,⟨Z2010,Z6557,Z2010,Z2010⟩,⟨(R u57 Z2928 57),Z7124,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4540 u120 120),Z7678,(R u78 Z698 78)⟩,⟨Z1511,(R (R Z5393 u90 90) u120 120),Z1511,Z1511⟩,⟨(R (R Z2238 u105 105) u123 123),Z6826,(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,⟨Z3390,Z7227,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3627,Z7383,(R u68 Z164 68)⟩,⟨Z888,Z4971,Z888,Z888⟩,⟨Z1723,(R Z5623 u126 126),Z1723,Z1723⟩,⟨(R u64 (R u48 Z2460 48) 64),Z6962,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩⟩,⟨⟨(R u4 Z352 4),Z3799,Z7468,(R u4 Z352 4)⟩,⟨Z1104,Z5114,Z1104,Z1104⟩,⟨(R u117 Z1911 117),(R Z5816 u126 126),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2736 53),Z7049,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4224 u87 87),Z7598,(R u68 Z580 68)⟩,⟨(R Z1310 u58 58),(R (R Z5286 u87 87) u114 114),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R u48 Z2035 48),Z6731,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u64 Z3172 64),Z7158,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨Z714,(R Z4634 u120 120),Z7718,Z714⟩,⟨Z1557,(R (R Z5441 u91 91) u126 126),Z1557,Z1557⟩,⟨Z2316,Z6859,Z2316,Z2316⟩,⟨Z3462,Z7249,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3503,Z7283,(R u65 Z24 65)⟩,⟨Z737,(R Z4720 u120 120),Z7759,Z737⟩,⟨(R (R Z1601 u87 87) u91 91),Z5509,(R (R Z1601 u87 87) u91 91),(R (R Z1601 u87 87) u91 91)⟩,⟨(R u48 Z2359 48),Z6904,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨(R u65 Z212 65),Z3684,Z7413,(R u65 Z212 65)⟩,⟨(R (R Z969 u87 87) u91 91),(R (R Z5019 u106 106) u126 126),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1789,(R Z5678 u126 126),Z1789,Z1789⟩,⟨Z2573,Z6989,Z2573,Z2573⟩⟩,⟨⟨(R u65 Z418 65),Z3861,Z7499,(R u65 Z418 65)⟩,⟨Z1134,(R (R Z5181 u114 114) u126 126),Z1134,Z1134⟩,⟨Z1961,Z6079,Z1961,Z1961⟩,⟨(R (R (R Z2805 u114 114) u120 120) u126 126),Z7079,(R (R (R Z2805 u114 114) u120 120) u126 126),(R (R (R Z2805 u114 114) u120 120) u126 126)⟩⟩,⟨⟨(R u78 Z627 78),(R (R Z4362 u91 91) u126 126),Z7640,(R u78 Z627 78)⟩,⟨(R Z1419 u60 60),(R Z5332 u90 90),(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨Z2140,Z6779,Z2140,Z2140⟩,⟨(R u64 (R Z3286 u60 60) 64),Z7184,(R u64 (R Z3286 u60 60) 64),(R u64 (R Z3286 u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3550,Z7310,(R u68 (R u65 Z62 65) 68)⟩,⟨Z753,(R Z4924 u87 87),Z7794,Z753⟩,⟨(R u64 Z1625 64),(R Z5557 u126 126),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u48 Z2411 48),Z6922,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z277,Z3732,Z7432,Z277⟩,⟨(R u68 Z1008 68),Z5050,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1828 4),(R Z5730 u126 126),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2660 u113 113) u123 123),Z7010,(R (R Z2660 u113 113) u123 123),(R (R Z2660 u113 113) u123 123)⟩⟩,⟨⟨Z506,Z3890,Z7534,Z506⟩,⟨Z1185,(R (R (R Z5220 u87 87) u91 91) u126 126),Z1185,Z1185⟩,⟨Z1984,Z6455,Z1984,Z1984⟩,⟨(R u64 Z2868 64),Z7110,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4454 u120 120),Z7661,(R u78 Z686 78)⟩,⟨(R (R Z1495 u89 89) u125 125),(R (R Z5361 u90 90) u126 126),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨Z2204,Z6801,Z2204,Z2204⟩,⟨Z3359,Z7205,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3594,Z7354,(R u4 Z151 4)⟩,⟨(R u1 Z814 1),(R (R Z4946 u90 90) u114 114),Z7824,(R u1 Z814 1)⟩,⟨(R Z1657 u128 128),Z5593,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2446,Z6939,Z2446,Z2446⟩⟩,⟨⟨(R Z330 u87 87),Z3782,Z7453,(R Z330 u87 87)⟩,⟨(R u117 Z1067 117),(R (R Z5084 u90 90) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1864 68),(R Z5782 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2722 53),Z7037,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4174 u120 120),Z7572,(R u4 Z548 4)⟩,⟨(R Z1234 u120 120),(R Z5260 u87 87),(R Z1234 u120 120),(R Z1234 u120 120)⟩,⟨Z2014,Z6661,Z2014,Z2014⟩,⟨(R u57 Z3013 57),Z7129,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4560 u106 106),Z7688,(R u78 Z702 78)⟩,⟨(R Z1521 u14 14),(R (R (R Z5406 u90 90) u114 114) u126 126),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2242,Z6833,Z2242,Z2242⟩,⟨Z3417,Z7233,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3637,Z7388,(R u68 Z168 68)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z4987 u120 120),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1734,(R (R Z5641 u114 114) u126 126),Z1734,Z1734⟩,⟨(R u64 (R u48 Z2464 48) 64),Z6967,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩⟩,⟨⟨(R u68 Z366 68),Z3805,Z7472,(R u68 Z366 68)⟩,⟨Z1110,(R Z5123 u120 120),Z1110,Z1110⟩,⟨Z1919,(R Z5830 u126 126),Z1919,Z1919⟩,⟨(R u117 Z2744 117),Z7055,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4246 u87 87) u126 126),Z7602,(R u68 Z587 68)⟩,⟨Z1347,(R (R (R Z5301 u87 87) u114 114) u126 126),Z1347,Z1347⟩,⟨(R u48 Z2047 48),Z6737,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3211,Z7163,Z3211,Z3211⟩⟩,⟨⟨Z718,(R Z4674 u114 114),Z7723,Z718⟩,⟨Z1564,(R (R Z5460 u91 91) u120 120),Z1564,Z1564⟩,⟨Z2321,Z6878,Z2321,Z2321⟩,⟨Z3467,Z7253,Z3467,Z3467⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36897 ok36897)
