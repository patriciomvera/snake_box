import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s37392 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260675) (lf 7231844334202947633172) (lf 90117)) (node (lf 810742502202318980) (lf 981901275925528660) (lf 846767995585265702) (lf 810742502202318980)) (node (lf 139650796044470) (lf 7896161328929044070458) (lf 139650796044470) (lf 139650796044470)) (node (lf 14967070927) (lf 1022418281489170468) (lf 14967070927) (lf 14967070927))) (node (node (lf 1138699) (lf 3440955) (lf 720658409120333846) (lf 1138699)) (node (lf 103915460059301) (lf 7600869300864496861228) (lf 882808886426894396) (lf 103915460059301)) (node (lf 7047028807) (lf 1035940072535146572) (lf 7047028807) (lf 7047028807)) (node (lf 131957033582792) (lf 1044959922616074328) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 14161240211) (lf 3408231) (lf 6494001596149522546714) (lf 14161240211)) (node (lf 29140480991253) (lf 9372026947921477763116) (lf 29140480991253) (lf 29140480991253)) (node (lf 1071978770998050958) (lf 117655798054998) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 17114718415) (lf 828739303424589836) (lf 17114718415) (lf 17114718415))) (node (node (lf 10403094669) (lf 1144013270325116980) (lf 7969822190140798730272) (lf 10403094669)) (node (lf 101717107974297) (lf 8043618185729653817398) (lf 101717107974297) (lf 101717107974297)) (node (lf 103367511432038389123694614) (lf 1022413881966198798) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523800663) (lf 7231844330904412749838) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1204359) (lf 3162383) (lf 7305703368091958116372) (lf 1204359)) (node (lf 2751782949) (lf 1135024762768031830) (lf 882802290162434096) (lf 2751782949)) (node (lf 466977) (lf 8486484160886587736122) (lf 466977) (lf 466977)) (node (lf 827491) (lf 1022424879364341808) (lf 827491) (lf 827491))) (node (node (lf 9887652990688889487364) (lf 3342663) (lf 7231916392896497319958) (lf 9887652990688889487364)) (node (lf 12819243179) (lf 7822257251347178405932) (lf 999902477678247996) (lf 12819243179)) (node (lf 6107537483) (lf 9298122896727891165262) (lf 6107537483) (lf 6107537483)) (node (lf 614443) (lf 6493920523659648335884) (lf 614443) (lf 614443))) (node (node (lf 3691192343) (lf 3424627) (lf 7010609509406131847194) (lf 3691192343)) (node (lf 134702591025317) (lf 8043618184630142189620) (lf 134702591025317) (lf 134702591025317)) (node (lf 6107586627) (lf 9298239996915272777818) (lf 6107586627) (lf 6107586627)) (node (lf 132506990739632) (lf 8560172032700990390284) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 2214780943) (lf 1144014369836744758) (lf 8560145022098342395936) (lf 2214780943)) (node (lf 105016045559987) (lf 8855364996966898057270) (lf 105016045559987) (lf 105016045559987)) (node (lf 9076798001593970114710) (lf 1022418280415428628) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121032761) (lf 7010591488410552565774) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1351813) (lf 3457315) (lf 846758099980615700) (lf 1351813)) (node (lf 12416589993) (lf 8926462052) (lf 7969840217733447778360) (lf 12416589993)) (node (lf 55531042086981) (lf 9372026955618059157562) (lf 55531042086981) (lf 55531042086981)) (node (lf 65427989127239) (lf 124806918537272) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 13892706443) (lf 3424597) (lf 7969840199041750106134) (lf 13892706443)) (node (lf 1450033) (lf 927836087949836332) (lf 972885277826285636) (lf 1450033)) (node (lf 59928820162629) (lf 8043744303011894837332) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023323630321834) (lf 7231799293808627335180) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5972893719) (lf 3506557) (lf 84668570009626) (lf 5972893719)) (node (lf 93694038668630720082395158) (lf 9371873829932193398836) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51132995624981) (lf 9298240003512342544486) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056439) (lf 7010429358823966933006) (lf 2056439) (lf 2056439))) (node (node (lf 10551960982613844508694) (lf 1144016568860000314) (lf 7231916400593078714404) (lf 10551960982613844508694)) (node (lf 68723570860085) (lf 981884782378696758) (lf 68723570860085) (lf 68723570860085)) (node (lf 51133398278171) (lf 1022424877619511318) (lf 51133398278171) (lf 51133398278171)) (node (lf 8389369917) (lf 882783598464761870) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 79791760605869320014184452) (lf 3375413) (lf 6789095455934860443670) (lf 79791760605869320014184452)) (node (lf 12550758563) (lf 1144046255204073479) (lf 891813887463702584) (lf 12550758563)) (node (lf 98531217821735768226848774) (lf 963882477154910284) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500755045) (lf 107758783955012) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10805715085) (lf 3391835) (lf 8191246163922941165590) (lf 10805715085)) (node (lf 3557187619) (lf 9371909854331165917228) (lf 8560289168072744091736) (lf 3557187619)) (node (lf 129756131000460) (lf 1144030862041186388) (lf 129756131000460) (lf 129756131000460)) (node (lf 15906480301) (lf 720652911562194956) (lf 15906480301) (lf 15906480301))) (node (node (lf 1269787) (lf 1144008871808172037) (lf 7010510433512864399392) (lf 1269787)) (node (lf 7010591510958326464662) (lf 9371927873127721943092) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098997070630109380) (lf 1022420478901846028) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8389566565) (lf 675618015605342222) (lf 8389566565) (lf 8389566565))) (node (node (lf 1351717) (lf 963883578881130574) (lf 8191237164420267802660) (lf 1351717)) (node (lf 1135011022429913260) (lf 9372080996614564446262) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 68725718605901) (lf 137999044804634) (lf 68725718605901) (lf 68725718605901)) (node (lf 1148555360443678910) (lf 7969669061156398088212) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 155655) (lf 3547567) (lf 6493992585651732906004) (lf 155655)) (node (lf 88859811120682653817520134) (lf 1144030862511161428) (lf 7010591507102250238000) (lf 88859811120682653817520134)) (node (lf 4228325409) (lf 8855392020763685584954) (lf 4228325409) (lf 4228325409)) (node (lf 17114587343) (lf 124805576261668) (lf 17114587343) (lf 17114587343))) (node (node (lf 1812062219) (lf 3350935) (lf 6789140491931134230550) (lf 1812062219)) (node (lf 130304812916909) (lf 810742497637990444) (lf 8560172059089269456956) (lf 130304812916909)) (node (lf 5973352521) (lf 9298239989218691383372) (lf 5973352521) (lf 5973352521)) (node (lf 1080992019110232232) (lf 5534662810227242549260) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 46732801155093) (lf 3228009) (lf 792718202181648410) (lf 46732801155093)) (node (lf 33538661720085) (lf 7600878312461798129716) (lf 33538661720085) (lf 33538661720085)) (node (lf 62127843434573) (lf 9298194958719975735382) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913489) (lf 7305757406889440149516) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12684894357) (lf 837769595309211702) (lf 7010609512704666730528) (lf 12684894357)) (node (lf 833265998702641304) (lf 9297996782744185028662) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 122610110881943) (lf 1022425976594284558) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986667575) (lf 6789140487533087719438) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1335435) (lf 3227925) (lf 8560081965106489327636) (lf 1335435)) (node (lf 3825541157) (lf 1144031962157006934) (lf 8560181059691454447664) (lf 3825541157)) (node (lf 97322144410151951708749891) (lf 9371927876426256826426) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1892579) (lf 846777891659677752) (lf 1892579) (lf 1892579))) (node (node (lf 11610988683) (lf 3490125) (lf 8191147084731138834454) (lf 11610988683)) (node (lf 12819243151) (lf 8855274919476792344620) (lf 882809986743828542) (lf 12819243151)) (node (lf 13758980291) (lf 9371927887421373104206) (lf 13758980291) (lf 13758980291)) (node (lf 2056429) (lf 666609716033650700) (lf 2056429) (lf 2056429))) (node (node (lf 84023517546404981246148614) (lf 3252619) (lf 8560136011600552755226) (lf 84023517546404981246148614)) (node (lf 9002857885867424759972) (lf 9297996781644673400884) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916739) (lf 9372081016405773746266) (lf 14295916739) (lf 14295916739)) (node (lf 974947) (lf 76971988615180) (lf 974947) (lf 974947))) (node (node (lf 6375612431) (lf 954865384510095418) (lf 8560172043696106668064) (lf 6375612431)) (node (lf 105015911276699) (lf 954863183272247350) (lf 105015911276699) (lf 105015911276699)) (node (lf 12691760790363645214744) (lf 1022425976996937748) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1024123) (lf 828740402936217614) (lf 1024123) (lf 1024123)))) (node (node (node (lf 319495) (lf 3260709) (lf 7969876226739257507860) (lf 319495)) (node (lf 1400875) (lf 139647037456484) (lf 7231979461982978293816) (lf 1400875)) (node (lf 117111747289283) (lf 8855365009061525962828) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563847118798886) (lf 1022424880169648188) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 2214731791) (lf 3408215) (lf 7305766419586253045782) (lf 2214731791)) (node (lf 7583703085) (lf 9371873825534146887724) (lf 108857825820742) (lf 7583703085)) (node (lf 51132458639373) (lf 963886876543598676) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194605) (lf 675616916093714444) (lf 7584194605) (lf 7584194605))) (node (node (lf 3825475609) (lf 3408255) (lf 8191327230915257237530) (lf 3825475609)) (node (lf 93696104730988573316399126) (lf 8486457135990288580660) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 64327403610181) (lf 9372081023002843512934) (lf 64327403610181) (lf 64327403610181)) (node (lf 2056419) (lf 5682272792713718054926) (lf 2056419) (lf 2056419))) (node (node (lf 270353) (lf 927853682484691020) (lf 7231952429390097743908) (lf 270353)) (node (lf 8389107757) (lf 100063612010550) (lf 8389107757) (lf 8389107757)) (node (lf 104576584825608357357895706) (lf 1044959918186889238) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1139548161054703804) (lf 972855591012335630) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1646727) (lf 3522869) (lf 693636811356061718) (lf 1646727)) (node (lf 24741897609229) (lf 138546787581959) (lf 999900278654894136) (lf 24741897609229)) (node (lf 127007486173379) (lf 9371909871923351961676) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454243913) (lf 1022439174357893188) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1204243) (lf 3539291) (lf 999881586957320214) (lf 1204243)) (node (lf 12550840499) (lf 9298140892434703007788) (lf 12550840499) (lf 12550840499)) (node (lf 61029271347279) (lf 9371981933915436531796) (lf 61029271347279) (lf 61029271347279)) (node (lf 8523751535) (lf 738667310071709708) (lf 8523751535) (lf 8523751535))) (node (node (lf 6107389979) (lf 819754097153851444) (lf 8560036935707285307424) (lf 6107389979)) (node (lf 9076653869361651826838) (lf 1035926878395613236) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098995421161226388) (lf 1022425976460066828) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7852564533) (lf 6789095451536813932558) (lf 7852564533) (lf 7852564533))) (node (node (lf 55528894308389) (lf 1035941173053407310) (lf 999889283538714660) (lf 55528894308389)) (node (lf 8523341883) (lf 8486421110491804434490) (lf 8523341883) (lf 8523341883)) (node (lf 1826911) (lf 1022413883174158368) (lf 1826911) (lf 1826911)) (node (lf 8523849849) (lf 6789095454835348815892) (lf 8523849849) (lf 8523849849))))) (node (node (node (node (lf 286739) (lf 3227913) (lf 738671708118220820) (lf 286739)) (node (lf 12282306727) (lf 981902375571374166) (lf 8560118009296671146032) (lf 12282306727)) (node (lf 4094107697) (lf 8043744288718243676218) (lf 4094107697) (lf 4094107697)) (node (lf 140202699579599) (lf 1022420480646676518) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 13624254603) (lf 3490115) (lf 6789149499130388987926) (lf 13624254603)) (node (lf 130304812884109) (lf 6863008545114027376684) (lf 8191246184813662093372) (lf 130304812884109)) (node (lf 14564270279) (lf 9372081008709192351820) (lf 14564270279) (lf 14564270279)) (node (lf 892971) (lf 6789041407241773760524) (lf 892971) (lf 892971))) (node (node (lf 10182981059645284720644) (lf 3391851) (lf 6936804518712649908250) (lf 10182981059645284720644)) (node (lf 103916265447603) (lf 8855256909476329340980) (lf 103916265447603) (lf 103916265447603)) (node (lf 12396576851988690042896) (lf 1144031961552978006) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7583965233) (lf 8191201122429109239820) (lf 7583965233) (lf 7583965233))) (node (node (lf 103364831690900) (lf 963870384741597238) (lf 846764697050382368) (lf 103364831690900)) (node (lf 34638710399003) (lf 8043699250522946633782) (lf 34638710399003) (lf 34638710399003)) (node (lf 118211661586583) (lf 1022439170734014478) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783927) (lf 7305658328797149446158) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1597603) (lf 3162391) (lf 828743700665794580) (lf 1597603)) (node (lf 7046897705) (lf 1080983766262743130) (lf 1044931877553176624) (lf 7046897705)) (node (lf 13624729795) (lf 1135009369001066554) (lf 13624729795) (lf 13624729795)) (node (lf 59930430971941) (lf 855785090914435128) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 13758734477) (lf 3457359) (lf 828744800177422358) (lf 13758734477)) (node (lf 12819161231) (lf 7600977387255553949740) (lf 891820483728162884) (lf 12819161231)) (node (lf 14698537163) (lf 1035941172046774350) (lf 14698537163) (lf 14698537163)) (node (lf 2056431) (lf 8559955859918876213260) (lf 2056431) (lf 2056431))) (node (node (lf 963853893275631750) (lf 3449251) (lf 8191210137324945391642) (lf 963853893275631750)) (node (lf 9002857885867424645268) (lf 918833288083767348) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134419) (lf 1144040757645852772) (lf 14430134419) (lf 14430134419)) (node (lf 811059) (lf 999876089399181324) (lf 811059) (lf 811059))) (node (node (lf 6375563287) (lf 981886982274367546) (lf 1044923081460154400) (lf 6375563287)) (node (lf 9224227824150619963546) (lf 9371900852629469298742) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564384969) (lf 1022401787874983958) (lf 14564384969) (lf 14564384969)) (node (lf 2072827) (lf 846754800640425998) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1368199) (lf 3227943) (lf 81370035126292) (lf 1368199)) (node (lf 3959775243) (lf 1144040757645852679) (lf 855785090444673080) (lf 3959775243)) (node (lf 954873085387358340) (lf 7896161338824648720460) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 131407277777063) (lf 124807186972732) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 3288473613) (lf 3539287) (lf 8191210135125922136086) (lf 3288473613)) (node (lf 16174686377) (lf 954857687056285740) (lf 999907975236386886) (lf 16174686377)) (node (lf 100344827939107644646129676) (lf 8855419056655101018196) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389501005) (lf 7231817308207136849932) (lf 8389501005) (lf 8389501005))) (node (node (lf 12416393367) (lf 3539327) (lf 6125057710773940551712) (lf 12416393367)) (node (lf 135802505339063) (lf 8043744285419708792884) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726248130400632852) (lf 1144052852273938552) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1859763) (lf 6493929531958414721038) (lf 1859763) (lf 1859763))) (node (node (lf 2617548835) (lf 112159112495180) (lf 7010609514903689986084) (lf 2617548835)) (node (lf 139100906021045) (lf 1035927977907241014) (lf 139100906021045) (lf 139100906021045)) (node (lf 122610245001371) (lf 1022413882771505178) (lf 122610245001371) (lf 122610245001371)) (node (lf 2089087) (lf 5682272796012252938260) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1646725) (lf 3473719) (lf 8559982887014198624278) (lf 1646725)) (node (lf 33538393350157) (lf 139646433427463) (lf 999900278654992440) (lf 33538393350157)) (node (lf 8486430125394151096454) (lf 9298140910026889052236) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454227497) (lf 124807858061382) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10134659219) (lf 3514795) (lf 6936696432321592819738) (lf 10134659219)) (node (lf 12282388643) (lf 94566053871660) (lf 12282388643) (lf 12282388643)) (node (lf 100949364644900102929465358) (lf 1135023662652391508) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523735119) (lf 792710505600253964) (lf 8523735119) (lf 8523735119))) (node (node (lf 14698111123) (lf 954862085975212084) (lf 7231916398394055458848) (lf 14698111123)) (node (lf 66524279136309) (lf 9298239976024551850036) (lf 66524279136309) (lf 66524279136309)) (node (lf 65427317923927) (lf 1022439170599796748) (lf 65427317923927) (lf 65427317923927)) (node (lf 16443416757) (lf 693632413309550606) (lf 16443416757) (lf 16443416757))) (node (node (lf 95119098552483) (lf 113258758340686) (lf 792724799251415078) (lf 95119098552483)) (node (lf 4228341815) (lf 7822347331036307374138) (lf 4228341815) (lf 4228341815)) (node (lf 69825364451407) (lf 1022424878290599968) (lf 69825364451407) (lf 69825364451407)) (node (lf 1040505) (lf 7969687075554907602964) (lf 1040505) (lf 1040505))))) (node (node (node (node (lf 1204357) (lf 3195149) (lf 747678908178284564) (lf 1204357)) (node (lf 127005875298467) (lf 1080981567239487574) (lf 855780691592855600) (lf 127005875298467)) (node (lf 499761) (lf 963872582892437562) (lf 499761) (lf 499761)) (node (lf 14899937440) (lf 1022435873809694758) (lf 14899937440) (lf 14899937440))) (node (node (lf 11476885643) (lf 3342661) (lf 747680007689912342) (lf 11476885643)) (node (lf 8707709976289488486540) (lf 8855256905078282829868) (lf 1044938474622943292) (lf 8707709976289488486540)) (node (lf 15638143177) (lf 9298113889528636407886) (lf 15638143177) (lf 15638143177)) (node (lf 909355) (lf 5534689831825006821388) (lf 909355) (lf 909355))) (node (node (lf 14295441557) (lf 3285391) (lf 7969822186842263846938) (lf 14295441557)) (node (lf 103916265447589) (lf 7527109350565335220276) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728595) (lf 1144034160576069722) (lf 1728595) (lf 1728595)) (node (lf 1085498367919587504) (lf 7305793435686459179020) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2214813719) (lf 100063611633671) (lf 7305766425083811184672) (lf 2214813719)) (node (lf 94905178124558541550665754) (lf 9298077847537477845046) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8191327264458147414166) (lf 1022405086275698708) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147497) (lf 7969786151448175050766) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 303109) (lf 3490079) (lf 7010609506107596963860) (lf 303109)) (node (lf 15637749927) (lf 1144034161046044762) (lf 7010609525898806263864) (lf 15637749927)) (node (lf 1613893) (lf 9298194943326812946490) (lf 1613893) (lf 1613893)) (node (lf 107598678076771388835266596) (lf 1022425979412856888) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5301723147) (lf 3244369) (lf 8560117995003019984918) (lf 5301723147)) (node (lf 1071953479747289230) (lf 8486421102795223040044) (lf 972885277557784644) (lf 1071953479747289230)) (node (lf 8043708269824413548682) (lf 9372026966613175435342) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859755) (lf 6493929530858903093260) (lf 1859755) (lf 1859755))) (node (node (lf 1253401) (lf 3391869) (lf 882790195534528538) (lf 1253401)) (node (lf 65425170178103) (lf 927840485996347444) (lf 65425170178103) (lf 65425170178103)) (node (lf 1744981) (lf 138546787582052) (lf 1744981) (lf 1744981)) (node (lf 2056437) (lf 6124985643284297842702) (lf 2056437) (lf 2056437))) (node (node (lf 4228046863) (lf 102263507845178) (lf 747687703466000420) (lf 4228046863)) (node (lf 4094124085) (lf 963870383869182006) (lf 4094124085) (lf 4094124085)) (node (lf 977398781112287384) (lf 828744801452490774) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 2072701) (lf 855761999895183374) (lf 2072701) (lf 2072701)))) (node (node (node (lf 335889) (lf 3440941) (lf 1044916484390486036) (lf 335889)) (node (lf 11611234443) (lf 131950456012912) (lf 7969876246530466807864) (lf 11611234443)) (node (lf 56630687899719) (lf 8855392030659290234956) (lf 56630687899719) (lf 56630687899719)) (node (lf 8781695141208057757862) (lf 1022435875420307518) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5436219409) (lf 3277145) (lf 882787996511272982) (lf 5436219409)) (node (lf 1080961228892078224) (lf 963864884968865836) (lf 122052099670096) (lf 1080961228892078224)) (node (lf 112713499443340) (lf 1035944469373681748) (lf 112713499443340) (lf 112713499443340)) (node (lf 16175177933) (lf 8191048000041778364428) (lf 16175177933) (lf 16175177933))) (node (node (lf 14563877013) (lf 981879285692973100) (lf 7231862355198526914592) (lf 14563877013)) (node (lf 105015642841239) (lf 9371909858729212428340) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311307530389) (lf 1022401787203895308) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389599349) (lf 7231799294908138962958) (lf 8389599349) (lf 8389599349))) (node (node (lf 11476967587) (lf 1144026464464650316) (lf 855774094523088932) (lf 11476967587)) (node (lf 12685058221) (lf 9298239977124063477814) (lf 12685058221) (lf 12685058221)) (node (lf 1126020317460381850) (lf 1022425977399590938) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 140204310388959) (lf 6936651393026784149524) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1384601) (lf 3277113) (lf 6789122477532624715798) (lf 1384601)) (node (lf 90673421238057828838834188) (lf 1144052852273938439) (lf 855787288662622268) (lf 90673421238057828838834188)) (node (lf 1646665) (lf 112158239916108) (lf 1646665) (lf 1646665)) (node (lf 66528037642281) (lf 15234465872) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403111059) (lf 3457381) (lf 720660608948895770) (lf 10403111059)) (node (lf 6863008549520194945170) (lf 1035922480349102124) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122609439662223) (lf 981902374564741206) (lf 122609439662223) (lf 122609439662223)) (node (lf 1974511) (lf 6936804511016068513804) (lf 1974511) (lf 1974511))) (node (node (lf 981886983751221386) (lf 1080962875676033076) (lf 8560081971703559094304) (lf 981886983751221386)) (node (lf 3825639449) (lf 9372080995515052818484) (lf 3825639449) (lf 3825639449)) (node (lf 52232641372183) (lf 1022401787338113038) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147495) (lf 6493974567954688507918) (lf 8121147495) (lf 8121147495))) (node (node (lf 6641602578041397330052) (lf 1144027563506122759) (lf 828753597075750950) (lf 6641602578041397330052)) (node (lf 12819325111) (lf 8486430117691059191866) (lf 12819325111) (lf 12819325111)) (node (lf 6376054863) (lf 124805307924512) (lf 6376054863) (lf 6376054863)) (node (lf 1024113) (lf 6493974571253223391252) (lf 1024113) (lf 1024113)))))) (node (node (node (node (node (lf 286725) (lf 3293443) (lf 720657309608706068) (lf 286725)) (node (lf 1368103) (lf 116557158842452) (lf 855775194034716710) (lf 1368103)) (node (lf 4228358201) (lf 8043735281518988918842) (lf 4228358201) (lf 4228358201)) (node (lf 17114587355) (lf 1022420480512458788) (lf 17114587355) (lf 17114587355))) (node (node (lf 1006739467) (lf 3473723) (lf 720658409925640214) (lf 1006739467)) (node (lf 103915728511141) (lf 7822230229749414133804) (lf 7969876248729490063420) (lf 103915728511141)) (node (lf 5436416069) (lf 9298194953222417596492) (lf 5436416069) (lf 5436416069)) (node (lf 131957033582760) (lf 127558583386204) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 7748434236364146507923) (lf 3424615) (lf 6789194537325686030362) (lf 7748434236364146507923)) (node (lf 33538930286629) (lf 1135001672419835948) (lf 33538930286629) (lf 33538930286629)) (node (lf 1071978770998018190) (lf 1135024762163855446) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2089199) (lf 8191183108030599725068) (lf 2089199) (lf 2089199))) (node (node (lf 12684845205) (lf 1144013269854748679) (lf 828750298540867616) (lf 12684845205)) (node (lf 833265998702641304) (lf 837769592960401462) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 122610110882003) (lf 1022418280012775438) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800631) (lf 720654011073822734) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1335431) (lf 3211535) (lf 792714903646765076) (lf 1335431)) (node (lf 3288670247) (lf 1135024762902249558) (lf 8560172052492199690288) (lf 3288670247)) (node (lf 401441) (lf 8855419042361449857082) (lf 401441) (lf 401441)) (node (lf 843875) (lf 1022425978875985968) (lf 843875) (lf 843875))) (node (node (lf 9887797105876965343236) (lf 3375437) (lf 792716003158392854) (lf 9887797105876965343236)) (node (lf 11879669903) (lf 7896044227642150830124) (lf 1044938474623041596) (lf 11879669903)) (node (lf 6107553867) (lf 9371909873022863589454) (lf 6107553867) (lf 6107553867)) (node (lf 109412288176133264657432618) (lf 6789068428839538032652) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5838675991) (lf 3473779) (lf 846761397710192666) (lf 5838675991)) (node (lf 134702591025301) (lf 837768493448773684) (lf 134702591025301) (lf 134702591025301)) (node (lf 6107586579) (lf 9372026973210245202010) (lf 6107586579) (lf 6107586579)) (node (lf 958547) (lf 7969885229540465754124) (lf 958547) (lf 958547))) (node (node (lf 4228128791) (lf 1144014369366392839) (lf 7305793446681575456800) (lf 4228128791)) (node (lf 105016045559979) (lf 927841586850152502) (lf 105016045559979) (lf 105016045559979)) (node (lf 1777753) (lf 1022420479438716948) (lf 1777753) (lf 1777753)) (node (lf 8120901689) (lf 7305739393590442262542) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 1613957) (lf 3178789) (lf 8560136008302017871892) (lf 1613957)) (node (lf 15637815465) (lf 9060679780) (lf 846777891189915704) (lf 15637815465)) (node (lf 97926090784102505085681668) (lf 1135009369001230394) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 65427989127207) (lf 999900278990553144) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 927820697673220230) (lf 3473749) (lf 846759199492243478) (lf 927820697673220230)) (node (lf 3288703017) (lf 8486430109994477797420) (lf 999906875724759108) (lf 3288703017)) (node (lf 44535388872717) (lf 963886875201421396) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 7305586270103599759372) (lf 1941613) (lf 1941613))) (node (node (lf 2214797333) (lf 3539325) (lf 999883785980477466) (lf 2214797333)) (node (lf 93696104730989123407855654) (lf 7896161325630509187124) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133264076869) (lf 9372026979807314968678) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023651) (lf 7231790287708884205582) (lf 2023651) (lf 2023651))) (node (node (lf 10551960982613844508686) (lf 1144016568389681159) (lf 792723699739787300) (lf 10551960982613844508686)) (node (lf 68723570860077) (lf 9298140897932261146678) (lf 68723570860077) (lf 68723570860077)) (node (lf 52232909905947) (lf 1022425977131155478) (lf 52232909905947) (lf 52232909905947)) (node (lf 114852565098911132447113276) (lf 891790797719519246) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1187975) (lf 3391797) (lf 6936669408524805292054) (lf 1187975)) (node (lf 12550758539) (lf 1144046255808168048) (lf 8191246182614638837816) (lf 12550758539)) (node (lf 118211393167559) (lf 8855401037858544992332) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731273498697) (lf 124807723745348) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11879456909) (lf 3440987) (lf 82469546754070) (lf 11879456909)) (node (lf 3959873587) (lf 981879283478380588) (lf 1044957166320730204) (lf 3959873587)) (node (lf 1695823) (lf 8855473099850629562452) (lf 1695823) (lf 1695823)) (node (lf 1135039063399170220) (lf 720652912367501324) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 3959644179) (lf 1144008872278605868) (lf 7231871362397781671968) (lf 3959644179)) (node (lf 9076653869361651925158) (lf 1080962874132430900) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 972894631594852500) (lf 1022421578413490188) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8389566549) (lf 8559964868217642598414) (lf 8389566549) (lf 8389566549))) (node (node (lf 29140078338083) (lf 963883579015348302) (lf 90166128148516) (lf 29140078338083)) (node (lf 1564735) (lf 7822338323837052616762) (lf 1564735) (lf 1564735)) (node (lf 68725718556749) (lf 1044959918455324698) (lf 68725718556749) (lf 68725718556749)) (node (lf 1148555360443547838) (lf 675621314140225556) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 548871) (lf 3383707) (lf 6789140490831622602772) (lf 548871)) (node (lf 10847144912192706764806) (lf 1144030862041055239) (lf 828759093828583472) (lf 10847144912192706764806)) (node (lf 516153) (lf 954865383637680186) (lf 516153) (lf 516153)) (node (lf 122610245099727) (lf 124805576359972) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 9597722763) (lf 3522881) (lf 6936714444521079078934) (lf 9597722763)) (node (lf 130304007577741) (lf 810742498980167724) (lf 891816085681651772) (lf 130304007577741)) (node (lf 7047094345) (lf 9372026965513663807564) (lf 7047094345) (lf 7047094345)) (node (lf 131957033337000) (lf 5903597691702104670220) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 10182836929063844724740) (lf 3309929) (lf 7969786158045244817434) (lf 10182836929063844724740)) (node (lf 93091568025198314593337380) (lf 7822239241346715402292) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 44535523155985) (lf 1080981566367072342) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584161873) (lf 846753701128798220) (lf 7584161873) (lf 7584161873))) (node (node (lf 12684894349) (lf 918834388602028086) (lf 7231970441589584003104) (lf 12684894349)) (node (lf 101717040758936) (lf 9371783759039157452854) (lf 101717040758936) (lf 101717040758936)) (node (lf 135804250415303) (lf 124804099866638) (lf 135804250415303) (lf 135804250415303)) (node (lf 113039213253971785714155574) (lf 6936714440123032567822) (lf 113039213253971785714155574) (lf 113039213253971785714155574)))) (node (node (node (lf 1597579) (lf 3277077) (lf 6936804515414115024916) (lf 1597579)) (node (lf 7046766629) (lf 119855693725786) (lf 972874282441506864) (lf 7046766629)) (node (lf 13356277955) (lf 1035930175722520634) (lf 13356277955) (lf 13356277955)) (node (lf 1859779) (lf 1022420481854636088) (lf 1859779) (lf 1859779))) (node (node (lf 13758472331) (lf 3359055) (lf 8560081966206000955414) (lf 13758472331)) (node (lf 16040583345) (lf 837764096744439852) (lf 104459779309630) (lf 16040583345)) (node (lf 14698520779) (lf 113257751543886) (lf 14698520779) (lf 14698520779)) (node (lf 1941707) (lf 7969660049559096819724) (lf 1941707) (lf 1941707))) (node (node (lf 118209782161559) (lf 3309943) (lf 7231979445490303877146) (lf 118209782161559)) (node (lf 9002857885867424759956) (lf 9371783757939645825076) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916691) (lf 1080990361923141732) (lf 14295916691) (lf 14295916691)) (node (lf 974931) (lf 999876089399083020) (lf 974931) (lf 974931))) (node (node (lf 6375858209) (lf 954865384644313146) (lf 891800693324169248) (lf 6375858209)) (node (lf 105015911211163) (lf 8855392018564662329398) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691900403601495359512) (lf 124804502519828) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1040507) (lf 8191183109130111352846) (lf 1040507) (lf 1040507)))) (node (node (node (lf 581639) (lf 3309861) (lf 882786896999645204) (lf 581639)) (node (lf 3020251171) (lf 1080990363466727526) (lf 7305766438277950718008) (lf 3020251171)) (node (lf 117111747322053) (lf 927853681478058060) (lf 117111747322053) (lf 117111747322053)) (node (lf 108202919607636519910162470) (lf 1022425979681292348) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 3288473615) (lf 3424599) (lf 855766397941694486) (lf 3288473615)) (node (lf 11216124826914660876304) (lf 7896161321232462676012) (lf 1044943972181082182) (lf 11216124826914660876304)) (node (lf 59928551661581) (lf 9298122900026426048596) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389501029) (lf 8559964867118130970636) (lf 8389501029) (lf 8389501029))) (node (node (lf 5973155865) (lf 3441023) (lf 999883785980575770) (lf 5973155865)) (node (lf 105015777091763) (lf 954862085102796852) (lf 105015777091763) (lf 105015777091763)) (node (lf 48933972254741) (lf 1135039055815180400) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056403) (lf 5903633721598635327502) (lf 2056403) (lf 2056403))) (node (node (lf 1319065) (lf 963882479503720524) (lf 828752496758816804) (lf 1319065)) (node (lf 68723570810925) (lf 1135007169977810998) (lf 68723570810925) (lf 68723570810925)) (node (lf 104576584816600607743361050) (lf 1022405086678351898) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 139105000128700) (lf 8560262105793049591822) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 1187973) (lf 3359031) (lf 7969687076654419230742) (lf 1187973)) (node (lf 33538124898317) (lf 138547525812344) (lf 1044936275599687736) (lf 33538124898317)) (node (lf 127008023044291) (lf 981896875664425036) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243881) (lf 1044959921273897028) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1543675923) (lf 3277149) (lf 1044917583902113814) (lf 1543675923)) (node (lf 12148170915) (lf 9371927868729675431980) (lf 12148170915) (lf 12148170915)) (node (lf 52232238784527) (lf 1080980466855444564) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584211023) (lf 738667310877016076) (lf 7584211023) (lf 7584211023))) (node (node (lf 50031738707987) (lf 837768495797583924) (lf 6789194540624220913696) (lf 50031738707987)) (node (lf 9076653868811560468630) (lf 9298194940028278063156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098997070629994644) (lf 124803965648908) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 7852433461) (lf 6936669404126758780942) (lf 7852433461) (lf 7852433461))) (node (node (lf 55528894341157) (lf 1080977169192976462) (lf 1044925280483508260) (lf 55528894341157)) (node (lf 516151) (lf 918836586618650682) (lf 516151) (lf 516151)) (node (lf 52232909938767) (lf 1022418281220735008) (lf 52232909938767) (lf 52232909938767)) (node (lf 8523849841) (lf 7010456383720266088468) (lf 8523849841) (lf 8523849841))))) (node (node (node (node (lf 548883) (lf 3260681) (lf 738671708923527188) (lf 548883)) (node (lf 127005875314855) (lf 117656670470230) (lf 7231970450385677025328) (lf 127005875314855)) (node (lf 4094107681) (lf 963872581550260282) (lf 4094107681) (lf 4094107681)) (node (lf 1144036915530088654) (lf 1022421580158320678) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 10403045515) (lf 3195205) (lf 6936723451720333836310) (lf 10403045515)) (node (lf 6936768500368374268044) (lf 7822239236948668891180) (lf 972880879511273532) (lf 6936768500368374268044)) (node (lf 15638012103) (lf 7896161339924160348238) (lf 15638012103) (lf 15638012103)) (node (lf 909411) (lf 639588118269378572) (lf 909411) (lf 909411))) (node (node (lf 12147925139) (lf 3457387) (lf 7010591495007622332442) (lf 12147925139)) (node (lf 101716973740197) (lf 819754096281436212) (lf 101716973740197) (lf 101716973740197)) (node (lf 101553901283135817486237712) (lf 9372081014206750490710) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192074417) (lf 8560136003903971360780) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 103364831690892) (lf 963870384875814966) (lf 8191201133424225517600) (lf 103364831690892)) (node (lf 33539064487963) (lf 918834386253217846) (lf 33539064487963) (lf 33539064487963)) (node (lf 122609976533143) (lf 1044959917650018318) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577781975) (lf 7969741115451901263886) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 7158066364012550996100) (lf 3211543) (lf 7969822183543728963604) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 119855693889626) (lf 972874282710007856) (lf 11342766245)) (node (lf 14161600707) (lf 1144016568390025274) (lf 14161600707) (lf 14161600707)) (node (lf 57731139018789) (lf 1022421581366280248) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7527046280383705464964) (lf 3490127) (lf 7969822184643240591382) (lf 7527046280383705464964)) (node (lf 16040583311) (lf 7822338316140471222316) (lf 7969885260326791331908) (lf 16040583311)) (node (lf 13893197963) (lf 9298194954321929224270) (lf 13893197963) (lf 13893197963)) (node (lf 1958091) (lf 5903633720499123699724) (lf 1958091) (lf 1958091))) (node (node (lf 7896026202252887867526) (lf 3187075) (lf 8560145018799807512602) (lf 7896026202252887867526)) (node (lf 1499191) (lf 9371864822732938641460) (lf 1499191) (lf 1499191)) (node (lf 14698569923) (lf 131949449314404) (lf 14698569923) (lf 14698569923)) (node (lf 679987) (lf 5534689832924518449166) (lf 679987) (lf 679987))) (node (node (lf 4228079631) (lf 981886982408585274) (lf 8191327234213792120864) (lf 4228079631)) (node (lf 9224218816401005428890) (lf 8043744286519220420662) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564384921) (lf 1022405086409916438) (lf 14564384921) (lf 14564384921)) (node (lf 2089211) (lf 846754801445732366) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1630343) (lf 3309863) (lf 1044916484390387732) (lf 1630343)) (node (lf 1417387) (lf 131949449314309) (lf 8191210153817619808312) (lf 1417387)) (node (lf 954875284410613892) (lf 8043735291414593568844) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407143297191) (lf 1044959920737026108) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5435957261) (lf 3178841) (lf 8560145016600784257046) (lf 5435957261)) (node (lf 16174686353) (lf 9298113870836938735660) (lf 8560289158177139441734) (lf 16174686353)) (node (lf 112713566560397) (lf 981901275053113428) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389500973) (lf 693631313797922828) (lf 8389500973) (lf 8389500973))) (node (node (lf 14563877015) (lf 837764097616855084) (lf 6789140497428692369440) (lf 14563877015)) (node (lf 101717107859607) (lf 8855401024664405458996) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974708232082422267924) (lf 1022395190134030348) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1728691) (lf 6789077437138304417806) (lf 1728691) (lf 1728691))) (node (node (lf 2885984291) (lf 112158239719431) (lf 7231970443788607258660) (lf 2885984291)) (node (lf 12685107373) (lf 9298194941127789690934) (lf 12685107373) (lf 12685107373)) (node (lf 1126021967331868874) (lf 1022418280818081818) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8523800687) (lf 5903633724897170210836) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 1253521) (lf 3506487) (lf 6051252714582900473878) (lf 1253521)) (node (lf 33538124849165) (lf 139647037456504) (lf 1044936275599786040) (lf 33538124849165)) (node (lf 8486466154191170060422) (lf 9371927886321861476428) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738633) (lf 1022439174492110918) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10403094675) (lf 3375461) (lf 7010483408616565243930) (lf 10403094675)) (node (lf 12282388627) (lf 1135001672419672108) (lf 12282388627) (lf 12282388627)) (node (lf 100949364644899552838074382) (lf 1144030862041350228) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194343) (lf 7969786150348663422988) (lf 16175194343) (lf 16175194343))) (node (node (lf 12550627467) (lf 954862086109429812) (lf 792721500716531744) (lf 12550627467)) (node (lf 3825655833) (lf 9372026952319524274228) (lf 3825655833) (lf 3825655833)) (node (lf 52232775720983) (lf 1044959917515800588) (lf 52232775720983) (lf 52232775720983)) (node (lf 138554908508340) (lf 7969687072256372719630) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 99517145063587) (lf 1135020364721520718) (lf 8560081975002093977638) (lf 99517145063587)) (node (lf 69823216705591) (lf 7896134307331279798330) (lf 69823216705591) (lf 69823216705591)) (node (lf 6376087631) (lf 1022425977802244128) (lf 6376087631) (lf 6376087631)) (node (lf 1040497) (lf 693635712649740308) (lf 1040497) (lf 1040497))))) (node (node (node (node (lf 1335429) (lf 3244301) (lf 6789194534027151147028) (lf 1335429)) (node (lf 15503646887) (lf 1080981567373705302) (lf 8191210149419573297200) (lf 15503646887)) (node (lf 499745) (lf 9298122885732774887482) (lf 499745) (lf 499745)) (node (lf 14899937440) (lf 1044959919260631078) (lf 14899937440) (lf 14899937440))) (node (node (lf 13624369291) (lf 3162439) (lf 6789194535126662774806) (lf 13624369291)) (node (lf 8707709974640019669132) (lf 819749698234925100) (lf 972880879779774524) (lf 8707709974640019669132)) (node (lf 1044953874296258756) (lf 9371900865823608832078) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 811083) (lf 5682263784414951669772) (lf 811083) (lf 811083))) (node (node (lf 14295670933) (lf 3482023) (lf 828747000005984282) (lf 14295670933)) (node (lf 103916265447573) (lf 7600896326860307644468) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839167571) (lf 1035947769116541018) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367919587504) (lf 882782498147827724) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2214813711) (lf 100064618807350) (lf 855771895499833376) (lf 2214813711)) (node (lf 94905178124558541550600218) (lf 9371864823832450269238) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076798002144061571222) (lf 1022407285298987028) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528440295513) (lf 792711605917188110) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 565253) (lf 3522847) (lf 7231970434992514236436) (lf 565253)) (node (lf 11879653541) (lf 1144034161180262490) (lf 7231970454783723536440) (lf 11879653541)) (node (lf 55530505150531) (lf 9371981919621785370682) (lf 55530505150531) (lf 55530505150531)) (node (lf 1892455) (lf 124806918438968) (lf 1892455) (lf 1892455))) (node (node (lf 9961593089371192508422) (lf 3260753) (lf 7010609507207108591638) (lf 9961593089371192508422)) (node (lf 1071961176731369614) (lf 918828890037256236) (lf 107758314192964) (lf 1071961176731369614)) (node (lf 1679437) (lf 1135020364117508174) (lf 1679437) (lf 1679437)) (node (lf 2056395) (lf 6789077436038792790028) (lf 2056395) (lf 2056395))) (node (node (lf 1677910037) (lf 3416479) (lf 891797393983979546) (lf 1677910037)) (node (lf 31339772698647) (lf 8486430114392524308532) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133264076883) (lf 139646433427556) (lf 51133264076883) (lf 51133264076883)) (node (lf 2007267) (lf 6493920524759159963662) (lf 2007267) (lf 2007267))) (node (node (lf 6375530511) (lf 102263642062906) (lf 8560036937906308562980) (lf 6375530511)) (node (lf 4094124077) (lf 9298122883533751631926) (lf 4094124077) (lf 4094124077)) (node (lf 1794139) (lf 1022420479572934678) (lf 1794139) (lf 1794139)) (node (lf 8389566557) (lf 855762000700489742) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 598033) (lf 3457325) (lf 5903651740395191353366) (lf 598033)) (node (lf 1400995) (lf 1135039056553410672) (lf 882806688208945208) (lf 1400995)) (node (lf 56630687948871) (lf 954875279242330188) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870067985174806694) (lf 138001460723774) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9731956877) (lf 3293529) (lf 891795194960723990) (lf 9731956877)) (node (lf 1466419) (lf 8855401020266358947884) (lf 127550328897616) (lf 1466419)) (node (lf 1062962225558880396) (lf 1080980466318475348) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175177901) (lf 6493974566855176880140) (lf 16175177901) (lf 16175177901))) (node (node (lf 12416458905) (lf 1080958477629521964) (lf 738678305187987488) (lf 12416458905)) (node (lf 105015642742935) (lf 8855419039062914973748) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704738771141) (lf 1022405085738827788) (lf 134704738771141) (lf 134704738771141)) (node (lf 8121131109) (lf 7305586271203111387150) (lf 8121131109) (lf 8121131109))) (node (node (lf 12013838499) (lf 1144026463994478599) (lf 882795692287361060) (lf 12013838499)) (node (lf 139100905971885) (lf 9372026953419035902006) (lf 139100905971885) (lf 139100905971885)) (node (lf 9224371956382669815962) (lf 124804905173018) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140204310257855) (lf 7010438369321756573716) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1646745) (lf 3309881) (lf 6936696430122569564182) (lf 1646745)) (node (lf 97318390292645) (lf 1144052852877934716) (lf 7969849227131725791292) (lf 97318390292645)) (node (lf 4899528773) (lf 1135019264605716556) (lf 4899528773) (lf 4899528773)) (node (lf 108807751488355205487591464) (lf 124809468690512) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 12013723795) (lf 3506533) (lf 8191075029336124031002) (lf 12013723795)) (node (lf 1482805) (lf 9298194935630231552044) (lf 1482805) (lf 1482805)) (node (lf 1071978770998051014) (lf 9298140915524447191126) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17114718439) (lf 7010591487311040937996) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805797013) (lf 98964972961844) (lf 6936804522011184791584) (lf 10805797013)) (node (lf 8120639541) (lf 7527109351664846848054) (lf 8120639541) (lf 8120639541)) (node (lf 103367511432038939215151174) (lf 1022405085873045518) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147479) (lf 6789122473134578204686) (lf 8121147479) (lf 8121147479))) (node (node (lf 774711505958748292) (lf 1144027564110495822) (lf 8560118003799113007142) (lf 774711505958748292)) (node (lf 140200551866551) (lf 927843785873408058) (lf 140200551866551) (lf 140200551866551)) (node (lf 8523604055) (lf 137999447457824) (lf 8523604055) (lf 8523604055)) (node (lf 991345) (lf 6789122476433113088020) (lf 991345) (lf 991345)))))) (node (node (node (node (node (lf 548869) (lf 3416479) (lf 720657310414012436) (lf 548869)) (node (lf 30239321546787) (lf 116557159006292) (lf 855775194840023078) (lf 30239321546787)) (node (lf 4228358177) (lf 954865382295502906) (lf 4228358177) (lf 4228358177)) (node (lf 14967038159) (lf 1022424878559035428) (lf 14967038159) (lf 14967038159))) (node (node (lf 1812045835) (lf 3506491) (lf 8191075027137100775446) (lf 1812045835)) (node (lf 97318390243469) (lf 7896017206044386557996) (lf 882808887232200764) (lf 97318390243469)) (node (lf 5973286981) (lf 9371981929517390020684) (lf 5973286981) (lf 5973286981)) (node (lf 1080992019110232232) (lf 1044959923018727518) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1220629) (lf 3457383) (lf 7010555466210603302938) (lf 1220629)) (node (lf 33538930286613) (lf 1144008871808794668) (lf 33538930286613) (lf 33538930286613)) (node (lf 8781650092016033906830) (lf 1144031961552814166) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1958095) (lf 8560117989505461846028) (lf 1958095) (lf 1958095))) (node (node (lf 12684845197) (lf 1144013270459334708) (lf 8191183119025716002848) (lf 12684845197)) (node (lf 101717040857256) (lf 8855274924974350483510) (lf 101717040857256) (lf 101717040857256)) (node (lf 122610110881991) (lf 1022420479036063758) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798679) (lf 720654011879129102) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1597575) (lf 3178773) (lf 7969786154746709934100) (lf 1597575)) (node (lf 3825541159) (lf 1144031962022789206) (lf 891809488611885104) (lf 3825541159)) (node (lf 11806195463340117327904) (lf 981886981401952314) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 811075) (lf 124806381568048) (lf 811075) (lf 811075))) (node (node (lf 81000834017446539126980612) (lf 3440973) (lf 7969786155846221561878) (lf 81000834017446539126980612)) (node (lf 12819243175) (lf 8043618180232095678508) (lf 8560289152679581302844) (lf 12819243175)) (node (lf 6107521035) (lf 981897976518230094) (lf 6107521035) (lf 6107521035)) (node (lf 1958125) (lf 6936642381429482881036) (lf 1958125) (lf 1958125))) (node (node (lf 5838659603) (lf 3506547) (lf 846761398515499034) (lf 5838659603)) (node (lf 134702859460773) (lf 8855274923874838855732) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430150867) (lf 1135026961187274842) (lf 14430150867) (lf 14430150867)) (node (lf 958515) (lf 891789698207891468) (lf 958515) (lf 958515))) (node (node (lf 6375612439) (lf 918836587625283642) (lf 882793493264105504) (lf 6375612439)) (node (lf 105016045559963) (lf 9298086854736732602422) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526426882133) (lf 1022421578950361108) (lf 66526426882133) (lf 66526426882133)) (node (lf 66527500640313) (lf 828740402130911246) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 122887) (lf 3195173) (lf 7305793440084505690132) (lf 122887)) (node (lf 15637881001) (lf 138547525812324) (lf 8191201146618365050936) (lf 15637881001)) (node (lf 97926681115943860034904068) (lf 1144016568390189114) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57731273252903) (lf 1044959920468590648) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1187857) (lf 3490133) (lf 8191201127926667378710) (lf 1187857)) (node (lf 62125695672361) (lf 927836089292013612) (lf 8560289157077627813956) (lf 62125695672361)) (node (lf 59929625501773) (lf 8486466160781729382484) (lf 59929625501773) (lf 59929625501773)) (node (lf 7584194661) (lf 675616915288408076) (lf 7584194661) (lf 7584194661))) (node (node (lf 3825410069) (lf 3359103) (lf 1044919782925271066) (lf 3825410069)) (node (lf 93696104730989123407855638) (lf 8043735278220454035508) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327672078421) (lf 1135033558257041510) (lf 64327672078421) (lf 64327672078421)) (node (lf 2023635) (lf 666610815545278478) (lf 2023635) (lf 2023635))) (node (node (lf 10551960982613441822734) (lf 1144016568994218042) (lf 8560081973902582349860) (lf 10551960982613441822734)) (node (lf 4094074925) (lf 9371927874227233570870) (lf 4094074925) (lf 4094074925)) (node (lf 104576584825608357357961290) (lf 124804636737558) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139104664527037) (lf 78071500242958) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1253511) (lf 3424565) (lf 7010456384819777716246) (lf 1253511)) (node (lf 1417261) (lf 138546787581957) (lf 8560181064089500958776) (lf 1417261)) (node (lf 127007486189767) (lf 963882478497087564) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731273498665) (lf 1022435875822960708) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11879587985) (lf 3473755) (lf 1044917583902015510) (lf 11879587985)) (node (lf 3959840803) (lf 8855419034664868462636) (lf 3959840803) (lf 3959840803)) (node (lf 52232238784583) (lf 1035944470581657684) (lf 52232238784583) (lf 52232238784583)) (node (lf 1957999) (lf 8560009903114404757516) (lf 1957999) (lf 1957999))) (node (node (lf 3959644171) (lf 1144008871808172039) (lf 747685504442744864) (lf 3959644171)) (node (lf 9076653869361651925142) (lf 98964100382772) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098997070630109332) (lf 882782499422896140) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8389566517) (lf 5903651735997144842254) (lf 8389566517) (lf 8389566517))) (node (node (lf 55528894275619) (lf 981897977390645326) (lf 999889283538616356) (lf 55528894275619)) (node (lf 4228341815) (lf 7896125300132025040954) (lf 4228341815) (lf 4228341815)) (node (lf 1567303803656110156) (lf 1022407286104293408) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 1148555359906676926) (lf 5903651739295679725588) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 155659) (lf 3178761) (lf 6936714443421567451156) (lf 155659)) (node (lf 10847144912192639614982) (lf 1144030862645379156) (lf 828759094633889840) (lf 10847144912192639614982)) (node (lf 516145) (lf 9298113878533520130106) (lf 516145) (lf 516145)) (node (lf 140202699612375) (lf 1044959919126413348) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 10403029131) (lf 3547567) (lf 738672808435154966) (lf 10403029131)) (node (lf 103915460010125) (lf 9297969755648862617644) (lf 7969885255928744820796) (lf 103915460010125)) (node (lf 7047159881) (lf 1135019264605880396) (lf 7047159881) (lf 7047159881)) (node (lf 893027) (lf 6051171644292049518604) (lf 893027) (lf 893027))) (node (node (lf 10182981044251920580612) (lf 3342697) (lf 792718202986954778) (lf 10182981044251920580612)) (node (lf 93091568025198314593337364) (lf 7896026217641687826484) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62127843418185) (lf 9298239994716249522262) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584161841) (lf 7969840193544191967244) (lf 7584161841) (lf 7584161841))) (node (node (lf 12684796045) (lf 927841587722567734) (lf 7305757417884556427296) (lf 12684796045)) (node (lf 101716906541208) (lf 7822338321638029361206) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311441649815) (lf 1022435872199081998) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783975) (lf 8560027918612425900046) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1335443) (lf 3293461) (lf 7010591491709087449108) (lf 1335443)) (node (lf 3825606697) (lf 1035947769988956250) (lf 96763197915184) (lf 3825606697)) (node (lf 13624713411) (lf 1080966172667314234) (lf 13624713411) (lf 13624713411)) (node (lf 1859747) (lf 846777893270290488) (lf 1859747) (lf 1859747))) (node (node (lf 11611021453) (lf 3408207) (lf 6936804516513626652694) (lf 11611021453)) (node (lf 16040468623) (lf 9297996777246626889772) (lf 1044939574134571070) (lf 16040468623)) (node (lf 13758980235) (lf 1135020364117344334) (lf 13758980235) (lf 13758980235)) (node (lf 1941675) (lf 666609716838957068) (lf 1941675) (lf 1941675))) (node (node (lf 118209782145171) (lf 3375481) (lf 855768596964950042) (lf 118209782145171)) (node (lf 9002839869819446395028) (lf 7822338320538517733428) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698602707) (lf 126451891093604) (lf 14698602707) (lf 14698602707)) (node (lf 974899) (lf 1044912086343876620) (lf 974899) (lf 974899))) (node (node (lf 1812127759) (lf 963872583764852794) (lf 8560181050895361425440) (lf 1812127759)) (node (lf 9224227824150620029098) (lf 954863184614424630) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12691900403601361141784) (lf 1022435872601735188) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 1007707) (lf 8560117990604973473806) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1171591) (lf 3162407) (lf 8191237155624174780436) (lf 1171591)) (node (lf 3959791659) (lf 126452897874022) (lf 855785089639366712) (lf 3959791659)) (node (lf 7822338331541218279556) (lf 9298086866831360507980) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108203214782563297027211302) (lf 124807186874428) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5435957263) (lf 3473751) (lf 7969849206241004863510) (lf 5435957263)) (node (lf 11879686313) (lf 8043735273822407524396) (lf 972886377337913414) (lf 11879686313)) (node (lf 59929625468941) (lf 9371909876321398472788) (lf 59929625468941) (lf 59929625468941)) (node (lf 7315693645) (lf 6493947545257412608012) (lf 7315693645) (lf 7315693645))) (node (node (lf 10268893333) (lf 3473791) (lf 1044919782925369370) (lf 10268893333)) (node (lf 105015777091751) (lf 9298113875234985246772) (lf 105015777091751) (lf 105015777091751)) (node (lf 51132995510293) (lf 1144046255204139120) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056371) (lf 6051207674188580175886) (lf 2056371) (lf 2056371))) (node (node (lf 1319057) (lf 981896877879017548) (lf 828752497564123172) (lf 1319057)) (node (lf 103916399665325) (lf 1144014369366769718) (lf 103916399665325) (lf 103916399665325)) (node (lf 104576584825607806998102042) (lf 1022407285701640218) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 139105000063164) (lf 999877188910809102) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 1253509) (lf 3408183) (lf 693636812161368086) (lf 1253509)) (node (lf 33538393350181) (lf 139646433427461) (lf 972878680756518968) (lf 33538393350181)) (node (lf 127008023109831) (lf 8855419052257054507084) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642341) (lf 124807857963078) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1812111379) (lf 3342685) (lf 6493974574551758274586) (lf 1812111379)) (node (lf 12148170899) (lf 1035922479141126188) (lf 12148170899) (lf 12148170899)) (node (lf 52232104501263) (lf 9298239993616737894484) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523735143) (lf 8560027917512914272268) (lf 8523735143) (lf 8523735143))) (node (node (lf 50031738707979) (lf 927840488210939956) (lf 6936768493214165762080) (lf 50031738707979)) (node (lf 1515577) (lf 9371981916323250487348) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 1022435872064864268) (lf 1761367) (lf 1761367)) (node (lf 16980549845) (lf 7010456380421731205134) (lf 16980549845) (lf 16980549845))) (node (node (lf 88253503491431971867082756) (lf 1080977169327194190) (lf 6789194543922755797030) (lf 88253503491431971867082756)) (node (lf 8523341879) (lf 9298077849736501100602) (lf 8523341879) (lf 8523341879)) (node (lf 69825364451415) (lf 1022420480244023328) (lf 69825364451415) (lf 69825364451415)) (node (lf 1040509) (lf 7231817312605183361044) (lf 1040509) (lf 1040509))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 8560027921910960783380) (lf 77978150488493595035746308)) (node (lf 12282290339) (lf 117656804687958) (lf 8191201142220318539824) (lf 12282290339)) (node (lf 499769) (lf 8486466146488078221370) (lf 499769) (lf 499769)) (node (lf 14967054497) (lf 1022424878693253158) (lf 14967054497) (lf 14967054497))) (node (node (lf 11476787339) (lf 3227973) (lf 7305658333195195957270) (lf 11476787339)) (node (lf 8707709976289488486564) (lf 8043600165833586163756) (lf 103360267681852) (lf 8707709976289488486564)) (node (lf 14564270277) (lf 8486457150283939741774) (lf 14564270277) (lf 14564270277)) (node (lf 1007727) (lf 7969633027961332547596) (lf 1007727) (lf 1007727))) (node (node (lf 14295408787) (lf 3506539) (lf 7305739400187512029210) (lf 14295408787)) (node (lf 101716973740181) (lf 9297978767246163886132) (lf 101716973740181) (lf 101716973740181)) (node (lf 12396716465226540187664) (lf 1080983764853358682) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132507057856689) (lf 7231979437793722482700) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 103364428988556) (lf 981884783251111990) (lf 8560136014899087638560) (lf 103364428988556)) (node (lf 33539064422427) (lf 8855355989767643299894) (lf 33539064422427) (lf 33539064422427)) (node (lf 135804116066455) (lf 1022399588717477908) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781943) (lf 8560036925811680657422) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 106501) (lf 3359007) (lf 828743701471100948) (lf 106501)) (node (lf 11879653543) (lf 119855828107354) (lf 1044931877553274928) (lf 11879653543)) (node (lf 14161633475) (lf 8855473085556978401338) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280644) (lf 1022424879901212728) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1171471) (lf 3178833) (lf 828744800982728726) (lf 1171471)) (node (lf 855780697633505422) (lf 7896125292435443646508) (lf 891820484533469252) (lf 855780697633505422)) (node (lf 14698504387) (lf 1080977168320561230) (lf 14698504387) (lf 14698504387)) (node (lf 1958059) (lf 6051207673089068548108) (lf 1958059) (lf 1958059))) (node (node (lf 963870386017198214) (lf 3219847) (lf 882790194729222170) (lf 963870386017198214)) (node (lf 34638441930791) (lf 7896134304032744914996) (lf 34638441930791) (lf 34638441930791)) (node (lf 14698569875) (lf 1135039055815114852) (lf 14698569875) (lf 14698569875)) (node (lf 111830139851395718072385586) (lf 5682263785514463297550) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6375563279) (lf 102263641899066) (lf 999887084515459104) (lf 6375563279)) (node (lf 9224227823600260169882) (lf 963870382527004726) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564368585) (lf 1022407285433204758) (lf 14564368585) (lf 14564368585)) (node (lf 2056411) (lf 8560136005003482988558) (lf 2056411) (lf 2056411)))) (node (node (node (lf 335879) (lf 3326247) (lf 972858889547218964) (lf 335879)) (node (lf 11611234467) (lf 131950321795184) (lf 8560145035292481929272) (lf 11611234467)) (node (lf 954875284611965060) (lf 954875277900152908) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 9076870068535266394310) (lf 1022424880303865918) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 3288604689) (lf 3211609) (lf 882787995705966614) (lf 3288604689)) (node (lf 132503030833321) (lf 9371900847131911159852) (lf 118753430536272) (lf 132503030833321)) (node (lf 130305886822541) (lf 9298140914424935563348) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315497005) (lf 7969687071156861091852) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805780629) (lf 954857687928700972) (lf 6936714450018637217824) (lf 10805780629)) (node (lf 135802102669479) (lf 963869284357554228) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726246480931749908) (lf 1022398488668962828) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9224480056518695862450) (lf 6936651389728249266190) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 87650737709102135901454371) (lf 112159246712908) (lf 846766895268331556) (lf 87650737709102135901454371)) (node (lf 139100906021037) (lf 9371981917422762115126) (lf 139100906021037) (lf 139100906021037)) (node (lf 1126021967331868826) (lf 1022420479841370138) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8523604031) (lf 6493929535256949604372) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 1384593) (lf 3522871) (lf 6125039690877872898070) (lf 1384593)) (node (lf 90673421238059478307651620) (lf 1144052852273938437) (lf 8560289150480558047288) (lf 90673421238059478307651620)) (node (lf 8486466157489772093574) (lf 1035940071327170636) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66527500738601) (lf 1044959921408114758) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 12013707411) (lf 3391845) (lf 7231844337501482516506) (lf 12013707411)) (node (lf 12550824099) (lf 1144008871808630828) (lf 12550824099) (lf 12550824099)) (node (lf 122609439695047) (lf 9372081013107238862932) (lf 122609439695047) (lf 122609439695047)) (node (lf 17114734831) (lf 792710506405560332) (lf 17114734831) (lf 17114734831))) (node (node (lf 14698111115) (lf 981883683739484212) (lf 792721501521838112) (lf 14698111115)) (node (lf 8120639543) (lf 1135006070466347060) (lf 8120639543) (lf 8120639543)) (node (lf 48934106488855) (lf 1022398488803180558) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 693632414114856974) (lf 2023543) (lf 2023543))) (node (node (lf 99517413499043) (lf 1135020364855738446) (lf 6936804525309719674918) (lf 99517413499043)) (node (lf 8523341883) (lf 8043708259921224646714) (lf 8523341883) (lf 8523341883)) (node (lf 8523604059) (lf 124805307826208) (lf 8523604059) (lf 8523604059)) (node (lf 8389599345) (lf 8191048004439824875540) (lf 8389599345) (lf 8389599345))))) (node (node (node (node (lf 1597573) (lf 3260685) (lf 6936768486617095995412) (lf 1597573)) (node (lf 8486322021408760414342) (lf 117656670634070) (lf 8560145030894435418160) (lf 8486322021408760414342)) (node (lf 3825606689) (lf 9371909862027747311674) (lf 3825606689) (lf 3825606689)) (node (lf 1818784) (lf 1022418282294476848) (lf 1818784) (lf 1818784))) (node (node (lf 7453250302387237781643) (lf 3227975) (lf 6936768487716607623190) (lf 7453250302387237781643)) (node (lf 8707709976289488437388) (lf 9297978762848117375020) (lf 8191327249606954909756) (lf 8707709976289488437388)) (node (lf 1663051) (lf 8043744299713359953998) (lf 1663051) (lf 1663051)) (node (lf 811051) (lf 5903624713299868942348) (lf 811051) (lf 811051))) (node (node (lf 7822230218758660702340) (lf 3359091) (lf 8191183115727181119514) (lf 7822230218758660702340)) (node (lf 134702859493557) (lf 7822257255745224917044) (lf 134702859493557) (lf 134702859493557)) (node (lf 6107603027) (lf 9298194960918998990938) (lf 6107603027) (lf 6107603027)) (node (lf 132507124990128) (lf 7969876222341210996748) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 4228128795) (lf 1135007170581987382) (lf 855771896305139744) (lf 4228128795)) (node (lf 94905178115550791936065562) (lf 7896134305132256542774) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9076770979996205891734) (lf 1022408384810631188) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 66528440295481) (lf 8560081961807954444302) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1155205) (lf 3359011) (lf 846758099175309332) (lf 1155205)) (node (lf 12416524453) (lf 126452897726564) (lf 7305757431078695960632) (lf 12416524453)) (node (lf 55531042021443) (lf 1080966173204283450) (lf 55531042021443) (lf 55531042021443)) (node (lf 65428391796839) (lf 1022435875017654328) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 9731956875) (lf 3342673) (lf 7305757412386998288406) (lf 9731956875)) (node (lf 1071961176731336846) (lf 9371864818334892130348) (lf 999906875724660804) (lf 1071961176731336846)) (node (lf 51132727140427) (lf 1144027563506466894) (lf 51132727140427) (lf 51132727140427)) (node (lf 2056363) (lf 6936651388628737638412) (lf 2056363) (lf 2056363))) (node (node (lf 2214797335) (lf 3441021) (lf 7969885237237047148570) (lf 2214797335)) (node (lf 34638307581975) (lf 927840487338524724) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972369477) (lf 1144052852273938532) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007251) (lf 6789068429939049660430) (lf 2007251) (lf 2007251))) (node (node (lf 6375858199) (lf 1135009369739460666) (lf 6789194542823244169252) (lf 6375858199)) (node (lf 8389107771) (lf 981884781036519478) (lf 8389107771) (lf 8389107771)) (node (lf 52233044189267) (lf 855766399216762902) (lf 52233044189267) (lf 52233044189267)) (node (lf 8389566525) (lf 882783597659455502) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 335897) (lf 3522861) (lf 6051225692985136201750) (lf 335897)) (node (lf 1532075) (lf 1144046255204073477) (lf 8191237175415384080440) (lf 1532075)) (node (lf 98530627489893313900199942) (lf 9298113888429124780108) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 1044959920871243838) (lf 1908841) (lf 1908841))) (node (node (lf 10805715087) (lf 3342681) (lf 7969885235038023893014) (lf 10805715087)) (node (lf 3691421747) (lf 963864886311043116) (lf 1044957166320730192) (lf 3691421747)) (node (lf 129756131049612) (lf 116556286427220) (lf 129756131049612) (lf 129756131049612)) (node (lf 16980484301) (lf 6789122472035066576908) (lf 16980484301) (lf 16980484301))) (node (node (lf 14563942553) (lf 94566926450732) (lf 8560027928508030550048) (lf 14563942553)) (node (lf 135802505322647) (lf 981883682867068980) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311307415701) (lf 1022413881831981068) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121131093) (lf 675618014800035854) (lf 8121131093) (lf 8121131093))) (node (node (lf 12013854883) (lf 1144026464598868044) (lf 7969876235535350530084) (lf 12013854883)) (node (lf 16980091061) (lf 1135007169977974838) (lf 16980091061) (lf 16980091061)) (node (lf 51133398294605) (lf 1022435873004388378) (lf 51133398294605) (lf 51133398294605)) (node (lf 140203773386943) (lf 7231799298206673846292) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1646761) (lf 3359035) (lf 7010483406417541988374) (lf 1646761)) (node (lf 103915728511147) (lf 6715425585324827770924) (lf 855787289467928636) (lf 103915728511147)) (node (lf 5436416071) (lf 1144026463994675276) (lf 5436416071) (lf 5436416071)) (node (lf 132506789404873) (lf 127558583386192) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14161207443) (lf 3539301) (lf 8560009910810986151962) (lf 14161207443)) (node (lf 31339638579221) (lf 9371981911925203976236) (lf 31339638579221) (lf 31339638579221)) (node (lf 999912930287337614) (lf 9371927891819419615318) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040911055) (lf 7231952416195958210572) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805797005) (lf 1135006071204577332) (lf 7010591498306157215776) (lf 10805797005)) (node (lf 94300641405253634983526424) (lf 7822257256844736544822) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 103367511432038939215151126) (lf 1022407284896333838) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147447) (lf 6936696425724523053070) (lf 8121147447) (lf 8121147447))) (node (node (lf 810740302977712260) (lf 963886877416013908) (lf 7010609516003201613862) (lf 810740302977712260)) (node (lf 17114325179) (lf 9298086856935755857978) (lf 17114325179) (lf 17114325179)) (node (lf 8523604047) (lf 1044959918857977888) (lf 8523604047) (lf 8523604047)) (node (lf 3162371) (lf 6936696429023057936404) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 8560009907512451268628) (lf 90119)) (node (lf 10846928731713944436742) (lf 1144030862041055237) (lf 6936804530807277813808) (lf 10846928731713944436742)) (node (lf 4228325425) (lf 8486457139288823463994) (lf 4228325425) (lf 4228325425)) (node (lf 17114587351) (lf 1022425978070679588) (lf 17114587351) (lf 17114587351))) (node (node (lf 2885787659) (lf 3522875) (lf 8560009908611962896406) (lf 2885787659)) (node (lf 103915728511117) (lf 8043591158634331406380) (lf 8191237177614407335996) (lf 103915728511117)) (node (lf 7047028805) (lf 1080976068808933452) (lf 7047028805) (lf 7047028805)) (node (lf 128108541313192) (lf 5460875833932270125068) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 46732801122323) (lf 3506535) (lf 7231916395095520575514) (lf 46732801122323)) (node (lf 31339638464533) (lf 9372080991117006307372) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535523156041) (lf 1035945570093285462) (lf 44535523156041) (lf 44535523156041)) (node (lf 1974385) (lf 7231970430594467725324) (lf 1974385) (lf 1974385))) (node (node (lf 10805747853) (lf 837769595174993974) (lf 8560118000500578123808) (lf 10805747853)) (node (lf 101717040857240) (lf 837769594302578742) (lf 101717040857240) (lf 101717040857240)) (node (lf 135804653084887) (lf 1022424877082640398) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986798647) (lf 8560009904213916385294) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1204363) (lf 3195157) (lf 792714904452071444) (lf 1204363)) (node (lf 7046766631) (lf 1144031961552699399) (lf 891809489417191472) (lf 7046766631)) (node (lf 4765294659) (lf 9298140900131284402234) (lf 4765294659) (lf 4765294659)) (node (lf 811043) (lf 1044959919931719728) (lf 811043) (lf 811043))) (node (node (lf 9887797121270329483268) (lf 3457357) (lf 792716003963699222) (lf 9887797121270329483268)) (node (lf 11879637135) (lf 837764095402262572) (lf 882809985938522174) (lf 11879637135)) (node (lf 13893214411) (lf 9298140911126400680014) (lf 13893214411) (lf 13893214411)) (node (lf 1941731) (lf 7231790286609372577804) (lf 1941731) (lf 1941731))) (node (node (lf 5838921751) (lf 3539315) (lf 8191201130125690634266) (lf 5838921751)) (node (lf 6936804533563976614036) (lf 837768494790950964) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14698586323) (lf 1144034160576233562) (lf 14698586323) (lf 14698586323)) (node (lf 1007735) (lf 972854491232206860) (lf 1007735) (lf 1007735))) (node (node (lf 4228128783) (lf 927843786880041018) (lf 882793494069411872) (lf 4228128783)) (node (lf 103916399583387) (lf 9371873831031705026614) (lf 103916399583387) (lf 103916399583387)) (node (lf 48934106603545) (lf 1022424877485293588) (lf 48934106603545) (lf 48934106603545)) (node (lf 113643491687329514818043960) (lf 7969822180245194080270) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 188423) (lf 3227941) (lf 882786896194338836) (lf 188423)) (node (lf 8560118009301034123428) (lf 139646903238756) (lf 8560136028093227171896) (lf 8560118009301034123428)) (node (lf 112713432342723) (lf 9372080998813587701818) (lf 112713432342723) (lf 112713432342723)) (node (lf 108203214782563847118798918) (lf 1022421581634715708) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1140973581) (lf 3359063) (lf 7231979443291280621590) (lf 1140973581)) (node (lf 3288702993) (lf 9298086849239174463532) (lf 972886377069412422) (lf 3288702993)) (node (lf 51132727140365) (lf 8855401042256591503444) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584194637) (lf 7969669056758351577100) (lf 7584194637) (lf 7584194637))) (node (node (lf 5972893717) (lf 3383707) (lf 972862188082102298) (lf 5972893717)) (node (lf 93696104730989123407757334) (lf 954862083760619572) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133264076821) (lf 1144040757646000230) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023603) (lf 666610816350584846) (lf 2023603) (lf 2023603))) (node (node (lf 1318945) (lf 927853682350473292) (lf 7010591500505180471332) (lf 1318945)) (node (lf 8389107765) (lf 1080963973644058678) (lf 8389107765) (lf 8389107765)) (node (lf 104576584825608357357961242) (lf 124804636835862) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105000128748) (lf 1044913185855504398) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 1384583) (lf 3473717) (lf 7231817313704694988822) (lf 1384583)) (node (lf 26941055131661) (lf 138547391594616) (lf 101161244426296) (lf 26941055131661)) (node (lf 118211393151171) (lf 9298122895628379537484) (lf 118211393151171) (lf 118211393151171)) (node (lf 66528037642343) (lf 124807723843652) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 792721505079378060) (lf 3490139) (lf 972859989058846742) (lf 792721505079378060)) (node (lf 12282405043) (lf 981879284820557868) (lf 12282405043) (lf 12282405043)) (node (lf 44535523106831) (lf 9298194957620464107604) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211047) (lf 7231862344203410636812) (lf 7584211047) (lf 7584211047))) (node (node (lf 6107127819) (lf 1144008872412823596) (lf 747685505248051232) (lf 6107127819)) (node (lf 9076626847213796245654) (lf 1144013269855141940) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9002984002601856041108) (lf 1022424876948422668) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852564565) (lf 6493947546356924235790) (lf 7852564565) (lf 7852564565))) (node (node (lf 55528357437477) (lf 981897977524863054) (lf 1044925280483409956) (lf 55528357437477)) (node (lf 516155) (lf 8043699252721969889338) (lf 516155) (lf 516155)) (node (lf 1567320846287667276) (lf 1022408385615937568) (lf 1567320846287667276) (lf 1567320846287667276)) (node (lf 9408965512754617893054) (lf 6493947549655459119124) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 548875) (lf 3211529) (lf 7010501419716539875348) (lf 548875)) (node (lf 11342766243) (lf 981902375437156438) (lf 8191183127821809025072) (lf 11342766243)) (node (lf 516129) (lf 9371900854828492554298) (lf 516129) (lf 516129)) (node (lf 140202699612367) (lf 1022413883576811558) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 11476770955) (lf 3359043) (lf 8560027923010472411158) (lf 11476770955)) (node (lf 130304812884133) (lf 9371756731943835041836) (lf 891816086486958140) (lf 130304812884133)) (node (lf 13490512069) (lf 1144026463994839116) (lf 13490512069) (lf 13490512069)) (node (lf 893003) (lf 6493893502061884063756) (lf 893003) (lf 893003))) (node (node (lf 10182981059645083369476) (lf 3359083) (lf 8560081968405024210970) (lf 10182981059645083369476)) (node (lf 93091568025196665124454420) (lf 8043600170231632674868) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 62127843418129) (lf 1135024762164019286) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129454063665) (lf 846753701934104588) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 87971266199692) (lf 954863185486839862) (lf 846764696245076000) (lf 87971266199692)) (node (lf 1531963) (lf 7896125297933001785398) (lf 1531963) (lf 1531963)) (node (lf 122609976631447) (lf 124804099964942) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114783959) (lf 6789149494732342476814) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1597587) (lf 3326229) (lf 7231952420594004721684) (lf 1597587)) (node (lf 7046832169) (lf 1035947770123173978) (lf 999895880608383024) (lf 7046832169)) (node (lf 14161584323) (lf 102262635266106) (lf 14161584323) (lf 14161584323)) (node (lf 59930430971973) (lf 1130506872911527992) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 13758505101) (lf 3440975) (lf 7010591492808599076886) (lf 13758505101)) (node (lf 12819193999) (lf 9371783753541599313964) (lf 8560262132181328658494) (lf 12819193999)) (node (lf 13893198019) (lf 1144027563506303054) (lf 13893198019) (lf 13893198019)) (node (lf 1958115) (lf 8191020978444014092300) (lf 1958115) (lf 1958115))) (node (node (lf 819738705199775878) (lf 3408249) (lf 855768597770256410) (lf 819738705199775878)) (node (lf 9002857884217955877012) (lf 7896125296833490157620) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134467) (lf 1135033558256894052) (lf 14430134467) (lf 14430134467)) (node (lf 811091) (lf 972854491500707852) (lf 811091) (lf 811091))) (node (node (lf 4228079639) (lf 963872583899070522) (lf 87967104892960) (lf 4228079639)) (node (lf 9224227824150620029082) (lf 9298113876334496874550) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564384981) (lf 124804502618132) (lf 14564384981) (lf 14564384981)) (node (lf 1007675) (lf 7010609502809062080526) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1237127) (lf 3211559) (lf 972858889278717972) (lf 1237127)) (node (lf 3959775267) (lf 1135033558995271782) (lf 7969849224932702535736) (lf 3959775267)) (node (lf 918844288368394372) (lf 9371873843126332932172) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407277777095) (lf 1022435875286089788) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 2214731789) (lf 3490135) (lf 855766398747000854) (lf 2214731789)) (node (lf 16174686381) (lf 954857685714108460) (lf 8560262136579375169606) (lf 16174686381)) (node (lf 100344827939109294114947140) (lf 981901273710936148) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693613) (lf 6789095450437302304780) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805780631) (lf 3506559) (lf 8560289133987883630618) (lf 10805780631)) (node (lf 105015777091735) (lf 9371900851529957670964) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726248130400632900) (lf 9372081028500401651824) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1859795) (lf 6124994650483552600078) (lf 1859795) (lf 1859795))) (node (node (lf 1335331) (lf 1035940073541779532) (lf 8560118002699601379364) (lf 1335331)) (node (lf 12685107381) (lf 8855473083357955145782) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066907) (lf 1022408385213284378) (lf 122610245066907) (lf 122610245066907)) (node (lf 1139548161054703804) (lf 1044913185855602702) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1384581) (lf 3424567) (lf 8191048005539336503318) (lf 1384581)) (node (lf 26941055082509) (lf 139646903238776) (lf 8191327247407931654200) (lf 26941055082509)) (node (lf 7896134315035445444742) (lf 981896877006602316) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454227529) (lf 1022435875957178438) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5570207763) (lf 3318163) (lf 6789122479731647971354) (lf 5570207763)) (node (lf 12550856883) (lf 1080958476085919788) (lf 12550856883) (lf 12550856883)) (node (lf 100949364644900102929465414) (lf 9372026969911710318676) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449927759) (lf 7231916387398939181068) (lf 7449927759) (lf 7449927759))) (node (node (lf 12550627475) (lf 927840488345157684) (lf 7010555469509138186272) (lf 12550627475)) (node (lf 3825655861) (lf 1080962874669400116) (lf 3825655861) (lf 3825655861)) (node (lf 52232775721031) (lf 124803965747212) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980549813) (lf 7231817309306648477710) (lf 16980549813) (lf 16980549813))) (node (node (lf 88255274414891845003001860) (lf 113258624122958) (lf 6936768496512700645414) (lf 88255274414891845003001860)) (node (lf 1040447) (lf 9371864826031473524794) (lf 1040447) (lf 1040447)) (node (lf 6376087639) (lf 1022421579755667488) (lf 6376087639) (lf 6376087639)) (node (lf 8523817073) (lf 693635711844433940) (lf 8523817073) (lf 8523817073))))) (node (node (node (node (lf 1138821) (lf 3326217) (lf 6789149498030877360148) (lf 1138821)) (node (lf 15503515811) (lf 1035945570965700694) (lf 8560136023695180660784) (lf 15503515811)) (node (lf 4094042145) (lf 8855401027962940342330) (lf 4094042145) (lf 4094042145)) (node (lf 1818840) (lf 124805710479398) (lf 1818840) (lf 1818840))) (node (node (lf 13624270987) (lf 3260741) (lf 747680006884605974) (lf 13624270987)) (node (lf 8707655931444491223180) (lf 819749696892747820) (lf 999902477678149692) (lf 8707655931444491223180)) (node (lf 15638012101) (lf 954876378753957966) (lf 15638012101) (lf 15638012101)) (node (lf 909387) (lf 8559928838321111941132) (lf 909387) (lf 909387))) (node (node (lf 12147957909) (lf 3539307) (lf 828746999200677914) (lf 12147957909)) (node (lf 99517816152213) (lf 9371765743541136310324) (lf 99517816152213) (lf 99517816152213)) (node (lf 12396716465226405969936) (lf 119854821310554) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507124990184) (lf 855760901188861964) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 103364831641740) (lf 100064484589622) (lf 7231979448788838760480) (lf 103364831641740)) (node (lf 94905178124558541550665770) (lf 918834387595395126) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076798002144061571270) (lf 1022401787740766228) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577650871) (lf 792711605111881742) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 172037) (lf 3408159) (lf 8560117993903508357140) (lf 172037)) (node (lf 12416524455) (lf 1135026961925505114) (lf 8560289146082511536176) (lf 12416524455)) (node (lf 8338874188302428700867) (lf 1035930176930496570) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280612) (lf 882806690289319992) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5301739535) (lf 3211601) (lf 8191183113528157863958) (lf 5301739535)) (node (lf 1071961176731369638) (lf 8043699245025388494892) (lf 8560181070686570725444) (lf 1071961176731369638)) (node (lf 14698504331) (lf 9298239990318203011150) (lf 14698504331) (lf 14698504331)) (node (lf 1859787) (lf 6124994649384040972300) (lf 1859787) (lf 1859787))) (node (node (lf 963870385950048390) (lf 3375485) (lf 7969876230037792391194) (lf 963870385950048390)) (node (lf 34638441930775) (lf 8043708256622689763380) (lf 34638441930775) (lf 34638441930775)) (node (lf 8043744303020015894674) (lf 1144046255204073572) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023669) (lf 5903624714399380570126) (lf 2023669) (lf 2023669))) (node (node (lf 6375858203) (lf 1080966174210916410) (lf 1044923081460252704) (lf 6375858203)) (node (lf 1548349) (lf 8855401025763917086774) (lf 1548349) (lf 1548349)) (node (lf 14564368537) (lf 1022413882503069718) (lf 14564368537) (lf 14564368537)) (node (lf 2056379) (lf 7231979438893234110478) (lf 2056379) (lf 2056379)))) (node (node (node (lf 204817) (lf 3375405) (lf 999880487445692436) (lf 204817)) (node (lf 12550774955) (lf 131949449314311) (lf 882806687403638840) (lf 12550774955)) (node (lf 1630279) (lf 8486457149184428113996) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 124807321092158) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5436088337) (lf 3227993) (lf 7969876227838769135638) (lf 5436088337)) (node (lf 132503030833297) (lf 8043744281021662281772) (lf 1044953867785797712) (lf 132503030833297)) (node (lf 129756131049668) (lf 9371927890719907987540) (lf 129756131049668) (lf 129756131049668)) (node (lf 16980517101) (lf 693631314603229196) (lf 16980517101) (lf 16980517101))) (node (node (lf 12416393365) (lf 963864887317676076) (lf 7010501426313609642016) (lf 12416393365)) (node (lf 105015642841255) (lf 9298122882434240004148) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311307530437) (lf 1022399588180606988) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007157) (lf 7010438366023221690382) (lf 2007157) (lf 2007157))) (node (node (lf 11208532131) (lf 1144026463994478597) (lf 846766896073637924) (lf 11208532131)) (node (lf 16980091067) (lf 1080963974181027894) (lf 16980091067) (lf 16980091067)) (node (lf 1126021967331803290) (lf 1022424877887946778) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 115457101795695841518534718) (lf 6789077440436839301140) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1646737) (lf 3178809) (lf 6493974572352735019030) (lf 1646737)) (node (lf 90673421238059478307651596) (lf 1144052852743716988) (lf 7231979464182001549372) (lf 90673421238059478307651596)) (node (lf 8486466157489704943750) (lf 1080976068271964236) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642313) (lf 124809065988176) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14161191059) (lf 3424613) (lf 720660608143589402) (lf 14161191059)) (node (lf 12550824083) (lf 8855473077860397006892) (lf 12550824083) (lf 12550824083)) (node (lf 122609439694991) (lf 981902373222563926) (lf 122609439694991) (lf 122609439694991)) (node (lf 16175194319) (lf 8560081960708442816524) (lf 16175194319) (lf 16175194319))) (node (node (lf 14698373275) (lf 98964972798004) (lf 8191147090228696973344) (lf 14698373275)) (node (lf 3825639465) (lf 1144013269855305780) (lf 3825639465) (lf 3825639465)) (node (lf 65427317907527) (lf 1022399588314824718) (lf 65427317907527) (lf 65427317907527)) (node (lf 8523817079) (lf 8559982882616152113166) (lf 8523817079) (lf 8523817079))) (node (node (lf 99517413531813) (lf 1144027563976278094) (lf 828753596270444582) (lf 99517413531813)) (node (lf 8523341879) (lf 927843784531230778) (lf 8523341879) (lf 8523341879)) (node (lf 69825364418639) (lf 1022435873407041568) (lf 69825364418639) (lf 69825364418639)) (node (lf 1024121) (lf 6051252713483388846100) (lf 1024121) (lf 1024121))))) (node (node (node (node (lf 1138823) (lf 3326221) (lf 7231916391796985692180) (lf 1138823)) (node (lf 1384489) (lf 117656804851798) (lf 882802289357127728) (lf 1384489)) (node (lf 466993) (lf 981886980059775034) (lf 466993) (lf 466993)) (node (lf 1769632) (lf 1022420481317765168) (lf 1769632) (lf 1769632))) (node (node (lf 1155085) (lf 3260743) (lf 7010555464011580047382) (lf 1155085)) (node (lf 11879669927) (lf 9371765739143089799212) (lf 8560262131081817030716) (lf 11879669927)) (node (lf 5302231115) (lf 963883578008715342) (lf 5302231115) (lf 5302231115)) (node (lf 1007659) (lf 6051198665889813790732) (lf 1007659) (lf 1007659))) (node (node (lf 1237015) (lf 3391859) (lf 8560117997202043240474) (lf 1237015)) (node (lf 101716973625493) (lf 7896044232040197341236) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107619411) (lf 1080983765390327898) (lf 6107619411) (lf 6107619411)) (node (lf 132507124957360) (lf 8191237151226128269324) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 6375612443) (lf 1135007170716205110) (lf 8191210140623480274976) (lf 6375612443)) (node (lf 94905178124557991190806554) (lf 927841585507975222) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9076798002144061472918) (lf 1022413882368851988) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121032793) (lf 6936804512115580141582) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1220741) (lf 3424547) (lf 7969840197942238478356) (lf 1220741)) (node (lf 15637749925) (lf 131950455947364) (lf 846777890384609336) (lf 15637749925)) (node (lf 55531042054213) (lf 9298239979323086733370) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616103) (lf 101161714286648) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 13892722831) (lf 3375445) (lf 846759198686937110) (lf 13892722831)) (node (lf 1071961176328683662) (lf 7896134299634698403884) (lf 1044942872669454404) (lf 1071961176328683662)) (node (lf 51132727140421) (lf 9372081009808703979598) (lf 51132727140421) (lf 51132727140421)) (node (lf 1663147) (lf 7010438364923710062604) (lf 1663147) (lf 1663147))) (node (node (lf 3825410071) (lf 3473789) (lf 8560181047596826542106) (lf 3825410071)) (node (lf 65425170161703) (lf 9298086853637220974644) (lf 65425170161703) (lf 65425170161703)) (node (lf 51132995625029) (lf 1080990362460094566) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007219) (lf 6936642382528994508814) (lf 2007219) (lf 2007219))) (node (node (lf 6375858191) (lf 1144016568389681157) (lf 6936768495413189017636) (lf 6375858191)) (node (lf 33539064504365) (lf 8855419040162426601526) (lf 33539064504365) (lf 33539064504365)) (node (lf 52233044189211) (lf 1022421579084578838) (lf 52233044189211) (lf 52233044189211)) (node (lf 8389501021) (lf 7969876223440722624526) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 598041) (lf 3309873) (lf 6493947550754970746902) (lf 598041)) (node (lf 1400971) (lf 1144046255673950320) (lf 891813886658396216) (lf 1400971)) (node (lf 98531217785703672605851654) (lf 9371900864724097204300) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243941) (lf 1022425980218163268) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11879456911) (lf 3359067) (lf 891795195766030358) (lf 11879456911)) (node (lf 3959857203) (lf 9298122878036193493036) (lf 1044953867785830488) (lf 3959857203)) (node (lf 1062962225558880396) (lf 1135023662652227668) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16980484269) (lf 7231844329804901122060) (lf 16980484269) (lf 16980484269))) (node (node (lf 14564139161) (lf 1135001673158066220) (lf 6789149504627947126816) (lf 14564139161)) (node (lf 135801968320663) (lf 9298140896832749518900) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704738771093) (lf 1022418279878557708) (lf 134704738771093) (lf 134704738771093)) (node (lf 8121131061) (lf 7969669057857863204878) (lf 8121131061) (lf 8121131061))) (node (node (lf 8338730055520019054755) (lf 954876379626373198) (lf 882795693092667428) (lf 8338730055520019054755)) (node (lf 16980091053) (lf 1144014369366933558) (lf 16980091053) (lf 16980091053)) (node (lf 68725718605909) (lf 124804905271322) (lf 68725718605909) (lf 68725718605909)) (node (lf 1148555360443678942) (lf 675621313334919188) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 7379454317793767374980) (lf 3391803) (lf 7231844335302459260950) (lf 7379454317793767374980)) (node (lf 97318390292621) (lf 6862999537914772619308) (lf 8191210156016643063868) (lf 97318390292621)) (node (lf 5973286983) (lf 8855473095452583051340) (lf 5973286983) (lf 5973286983)) (node (lf 132506789404841) (lf 124809066020952) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12013756563) (lf 3359079) (lf 6789140494130157486106) (lf 12013756563)) (node (lf 33538661834773) (lf 1080958476622889004) (lf 33538661834773) (lf 33538661834773)) (node (lf 1071970524325265550) (lf 1080981565830103126) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1958119) (lf 828739302619283468) (lf 1958119) (lf 1958119))) (node (node (lf 12684894363) (lf 1144013269854748677) (lf 828750297735561248) (lf 12684894363)) (node (lf 101717107974313) (lf 7896044233139708969014) (lf 101717107974313) (lf 101717107974313)) (node (lf 103367511432038939215052822) (lf 1022408384407977998) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8523800679) (lf 7010483402019495477262) (lf 8523800679) (lf 8523800679))) (node (node (lf 810742502000967812) (lf 963886877550231636) (lf 7231970444888118886438) (lf 810742502000967812)) (node (lf 17114325175) (lf 9371873833230728282170) (lf 17114325175) (lf 17114325175)) (node (lf 14967070935) (lf 1022408385884373028) (lf 14967070935) (lf 14967070935)) (node (lf 3227907) (lf 7010483405318030360596) (lf 3227907) (lf 3227907)))))))
set_option maxRecDepth 524288 in
private def p37392 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fac5ba86df151609345b286210dba2cc436b8b6f0f5e1b0c35484a126fa17745a5939b076e1fcc5bb92f90d46245c9b293d3911a221a9bec7eb16ea1b7459884a10bd21b7c545824d16ca188436b8b6f0f5e1b0c9e98b770dd24df29e9c7eb16ea1b7459884a10bd21b7c545824d16ca188436b8b6f0f5e1b0c97c937d8d46244c48d88e502d2172297cc6eb0c122cf23f5c7eb15161b6c97c53618bc225163018b5c920b246c48247eb8f5e0f0c4a28947126e1fac5bb92f525f31fe45b752f58d861aac35486d916622d943b087c30bc617845a58b5d0a4e180c2e947eb87d225144a38937049a0f0c3d786c30d561aa43f58b6f0db22cc45b286210ec21f0c2f085e316ba2d2c29393150bb22cf40b086f1093e0e6c35193611105251612683c30f5e1aac354887d128a4bd45ae937d16ee0fd41cd839702c21cb497c87d70de22cf430085d6a6fb093435486a526be2c4c3c8937ca5eb21f412683c30f5e1aa4352816925e24f4c97a83e316ee2c4c3c887e0a7a70fd4978536da62624da9afc7af07ca4d7a98dc7af07ce05a49b283990d424c6a9b2c3e725e1229e5b286df15161b5c5b786dd16624d744738b770c122cf425187ad270e1edc1eb939b26da2d2c453936526d522ae4a388aaa6cf188c9b353d181be030a9e7c6b70e9e17621a4c12706914f3622d86468893112401953cb87ae1edc3e653c98d064f1e120838ca78b129c26b53c3892e01fa9e0c4ab0a4e17629bbc7b725d60ecc97682f505ee4dda9dfc81300c14bae3db86bf04c2098c9754911847e1a22456c911127622b243dc8ef10f54ece28f857ca6bb4ecc5ba935d27662dd49d593bd8f6e0ff43f2480b9016215a9ddc6d90e2d4ee63a383aca7670f5c9d953b792261a8a9dac6f50fbd4ece3db87cd0f961a9436b873716de1f7c3f98b76a7631b6c258938aa75f1be415b53ad8f961cf42e953ab8fda2dda49cc7b70baa1d4c1da4805900a24e29d4c6db09b94e9e12e86c0a74b1cfc3a98564a7431b849d053a384ae0f4c9d0c0b105314e7e4a388dea73b11b4974539b8eda1f2a9ccc3d70f6e222a9cbc6f50fc94e5605a81c2a72703e409b53918eda15929c6c5290a5600ca9c3d38d16aa4e1c9c98b5d09624e429c9d38d0bde2d529c3d38d16aa4e1c2f78b5ca70f17a43db938702ee176a9c3d393270e2ddc2f487b70e8a1f7a9c9d38d16aa4e1c5bb8701272317e459e538d8bd21edc9c68b5d0a5a4e4435985d2a7234e1c5bb878f0bd24e3e3db87dea71b4e1c5bb878f0bd21edc2f98b3d0e021f7a2cfc3c9151516662cf87450b314e2e37b86c0a71312cc2578032a70f17ec5aa93870bfa2cf29c3c5e90f6e17d45ae935989624d629c2c2430d0d1936311864ca5f317a42fe85f50bf62cf45ae92f916a94e0e31486fd08da1e4c32d53818f1e1f7a9bfc3fd0fc14df61ff87e0921f202c48786a291cf239c3f683d716e9239e3db87f316de1fb45ba86d70f99201e40388e6a6f702c414d5379927623829bbc4b7096a00ca9bac4ad095200ca988d31111c14dce04d8435020200ca9b8c62b0c5a00ca9b7c91b114d4db63db888b1662127c28486c90f961cfc3b683b3169605dc2208b5d0bba133a9b5c51d0bba17129b4c25d05750e1e1c386a2a6cf116c3265365923623929b1c905123623329b0c91b12254d7e1718396a6bb1be45b787eb0e062dda9adc51b0af54d6629685d2a6af1db43e3535591be251c45152378e221c2c91b53538a5a16829a8c8df128e24da9a7c0f10239204e48c8812a69b10ac238534b8086024426980b2a693010411981d703f90cc61a78382864f0c9c39f8330a68f14b42ea534581ee03d43aa534385d20eb2974c79525d1160e2c185870ea94d069a0916b046245e29a0c22d045e461a329c6290ca61b0299fc1d703f54cf6315844ea6774cec8d484832361468e8d191ad08f646a28d1c481090e468a27ac4f5086211ba99dc48b090e4692996c7b704ae1b028b4c2532659000600780010a96110a8a8d15122d208848ae5151844e08ac8a8533980a208dc03f53378e06100299ac181030a3ff2999c5d10d814cc612986e1265f12ac360532d8dfe0ae2995c053092601fa994c70d0e2246c2993c6290f661e343aa532582f605fc1975323830e062c1974845926a211200dc05100354c86119805103ae087298fd31d222205f477c531d831605fc767401b843a006c03f489b9266226a392c7a90e4617241cc88df0e4a202c49b87c28e471ea443e88851016201c49b88e70b8e1724391868f0f854c6e39985caa6331eac3c183f70fad1a3634687c3126e202c43e891d072e1a7439a468d8d1a1a4439a8397262f24844988880a62b149c982c7b50c024c12989c94710f94c464028948a5ff18843b486cf25fd4c3e174832ea61b237c28e8441101622fc2a7530b8f2e1d52445c6dd0f992026404888aa61305a41cf5307824e0702305c7b50a5a182c982c4b10ba54c0e4a4887f927621fa980c62125ff07ac31c52fd892e1a2297dc25707614be6258852d0bb54bde3518949070f24ec4884385870e01e41c252f585c60e72979c7ad0a3a177c2e252f18f5a05a41cd52ef928e25123e7c76d0f9d4bb62ec875307654bae2ec85330a6a00ca974c6290dfe086c32d52e7886211da972c7910fcd1a0e039807905b11a06340807d0d05) (ReplayFast.packedGroup 6 0x21323c5c92b0f151cd649387349123249439a488f92461cd2420c91d0e691a8e48b86a2907f24543514429912210a241ec88f0851075642081d4902f20fc0ea4815907a0752030c81700c1203e40a8060901b203c0304801901a018200ac8010029200e40180148fff1ffc00a546988821b343b384d1013e0a6c0f08638910f221c446946792a21f5aa32c5f507ea05a41cc87330f560e6c350872d0d321f5c470c949127623842e643978f5e0e5a1cfc7af073d0e663d78398873b1ebc1ce47c38f521f0a3ebc7ab0fad17263d685c88b9b1eb42e645c58f5a17122e3c7ad0b8d172e3d685ca8c6f188431b46398c4218e2a25c04d289550ee315943aa7d3013c9f454038f66500a9e8c04d27a150063149400a8c71b64a1053a38dc24e8aa15c6d928554d76029935ca5f71edc97d53598f6a4d629cbc7b3272d4ed63d993b4a77b1c0c9de53818f664e029cdc7b127354d3e01f934ea69b014c9a65393809e4e4a445c7b111154d1e3da9346a6871edc9a144f580a613d299fc233267d0876028821c88e7014c239447780a611da238c05308e111be029846e88eb014c23a52e780a64b9a3f1c7b30fc51f863d987e08fcb1ecc3f247df8f661f7a3f3c7b30fcd4b963d992e483f701040fd45d78f6a175a2eac7b50ba90ed63db83b48bb71ed42ed45d38f6a174a2ecc7b50bb1244e3da89128f971ec43e541df8c5a077a21bc62b086d196e314865a8263013c0984133809e04ca09bc04f026d04d602781348187013406140b3807a02ca08ec03f023904be027812e8cb318a432c46578c52195a32ac6290ca907e602081f88403010410041fd808207f20ffc04103fd113e021844e889b010c22644538086114a228c04308a111560218454875b1edc1d643af8f6e0eba1d8c7b707610ece3db83b28f9b1ec43e647c98f621f223e3c7b10f8d51263d49448a8871ea4a2153c18f6a4f02a19c0412865504636d9410a79f1ed49e7533d80864cf2a30c3c328bf05a439192f0a8bb1ecca2e47fd8ffa0052a2ec6090fbd025e04b86c0a8b701840858827101d516638590a2a8af11cc31584330ea951563aa810323dd514e35c826304c21d54a28c52f0a6200ca8f7c6b923dd4fce0a393f2a3df1adc04e9370a13b47bc903833b213945b6a28917b083e45b2a28c4210846481aa27c02f004e12e2a26c4350972009c29b528f832e064404680b2a4034a3c3229200a897025c06154498f5a1ebc61354478bf63282a22c6cf03d609d2a21c7ad0f5634a2a20c6210c4634baa1fc42122e950f697191e90c664b0aa1dc491092a10daa1cc15f070550de37b9435894e1402a19c067004607f28ccd1991efe139c8cd50f5809e01441b54f819f0241fc0d690f490fb43e484181ad1f09202e405887ca8631d8436586210f5223cc43089370c720c3c2a687c292a70f241de8952a85f1784705542d90ce216e48d885aa85700f402184e0a5e7128c9795429807e01046d18e03060e38aaa13c6f70a05509683c8f7b035a43baa11c27d0d81508637b871ca83f0feca01541d8a3e17b42e348b1923622c2a0dc179031d505e0f59416a8330b7c18554178d9e18843b483c505ba0dbc31b9415861623e647c891b10cd504e12683bb26bd504601e8041059e094c14b540f91ee24c442c540d85ba0dbc1a1540b8d6a1c7298bd3170e6950261108e1aa7df4fbc030540785460aa41da540587a60a6aa01c6f50fc150063798656a7ff1bdc38b4903920624c445753fd923623e205dc04501752046494881100c14fee28a93d5a7aa01829fcc45709fd4f6603093d903d94fde47b8931127920c64998830a7bb056c9ee491f9276247c39a53f38076152c9f9810d27eb2354413c935104d4fce24285aca7e3018405093ef9032203a9f6c04d00a20ae29f5c57909da278a9f4c153025d4f9e16f82e3162921be498886ea7cb1da4490c93112421cd2431c93b10c520864998820a6ff4f949bf8cfaa7cb17b42fb8ca6a7c71e142bd93630c8d4f8645b8819926a20629efc15d27bb039403f53db878e0ef459153d9908a203a409c061102623629ebc0610a2e4f569ea881091af235c9eac92911714ee616b807e908f24a4423538782be01fa9bfc5f119414df612683c307354d9637c82ba8f9f1ec43e75361873625142e6535d8a5a10cc237456b86d60d8c07c81510261158e2b1873d0ad54d5e219842b0ac14bee1e992faa5f30bdc17a9374a5ef1ecc381937e928b221c44688e891bf1ecc3c686fb0fc10d263c48348914f1ed49ab47eb8f624d5a2cfc6ad0fd62c9c4a28b5d0b3e229c5ba459f8ff22dbc36d859f11bd4bd69dc87e091cf238c2c088cb9262232a46fc94516ba1fac59388e716ee4d743038b550a3e182459e84a30f5a4e1c36c92f5166224dc9b0894711be17124a2c7eb164e239c5bb860326b9244e29385d2915b1bac28486a3115a13ba459c8f111651fae3f58b750dbe2a2c1268b650c421b7459886d716de1ebc36186a90d4a251497b8b770fca1f7c1f1878d0f222da458986e705c64be45ae84a10d46244c48d888326114be697b8b770d521a944a287df0e8a1aac2e952f78fd62dd436b87f316dd25163f58b750dbe2a2c1268b650c421b7459886d716de1ebc36185e925f22d744a28b770dd217fc3008b55167a0fd43c0849f25ee1f5a4a2c94525f3)) (q (ReplayFast.packedGroup 6 0x95c9a1493b8956174a231c463127652dca4c54bb88da13eaa5cc9130d56229aa5bc78d0df61f7a49dc93b0c125262a57c6e101621372a4dc76b1241524644688b8a8f34ff431a537d88821b343b3851b0a9e230c45f93fd118e18d42bd865d08ae19525dbc177076524ee49d9498975705dc9bb493b8c0624ea5d0c42b08dd2e560cc857c8893046c17584490ad12c469b788c292772e842f48bbf29222edc5ca8bd729362f5c3bd87570a3e1eb43b7876d12762c445d588e3178e16949be862112420b7ca3c4b9597ae2e54a4dc7f717b152064678890972b2f5c23194910c261bec3c68bb7177e17a45e39481290e507c5ca948f17561f2ca578655091e526aa57c4972937187c0c48562a91f1d6c28f85a52291521e37d878d0922126432a548197ae2f1c3ad8621176e1dec28f8ba10f5a17a4a40947b08de10cc99382db1242238ca439357175552065db8bd70ef617a42d18bc70c421d6ca3d845708de15ec21988c9264e0b6c48f547b8df61e3432d865528d708e43454bcf839a187a49dd48728d5118e23194af29022f5a231cbbf295e2f3c23185ef0bea2edca308bda88c72efc5e78bd708c62edca3d851f127652bc38086170b4612442da84fb1756129ca4d446392762f3ca57807b28c2118c2d88bdb0b321fa439b8bd90f8e1a9435584fa979f2f3c3118ba10dde17cc5eb8779296e2edc22d948ea96f2f5ca3d94af28ed528e221889900c1523ea56948ea93f16942bd5489900a23229bec88b29122e528a4c44126f92a6611e838a927752bc8a48bb7127617e42f785fb29462e8249dcbd728f62a64a579149293e2f6449d92ed0e6e1f2c1ee838492772edca598bd7179e2e8423a845b12764b4a8a4d14917ad52d612b83b2a967091434454b1879e0ecaa57cbcf29222edca4c87850bd2188c3018609177e2e84377845b295a24ac49d8bd6a95b128c28f8901120e4de445988cf0b9a13cc0d68580a957203c4298206a9531cdc3a28564a94f0aec15e825b043952961138810a923181ca4c535984ba0eb2932d48d0b91221e1fa888728c92a66a48926515324d645db85ef0bf6528e5df8bdb09624bb4a4ec7450ba54d66a308bdb0bea4d645df4a99a4ca2a6403c8bd70d124b84a4e926ea943198499ac6cd2669527e3fb8bd6a5c31e8c3cf9274a4df4b84937549d82ba1872a4dcb950eba5226a44937d8bba4df44845499a8f62f5aa4bc949292b4de44845491a4ca52445d085f30bf217f45df8bb717b614b49c094938d66174aa48ca9900f249943448bd717422f3c8a48bb708ea116c93187a125a5523e49d892aa91b4d443e1548b8da61f0aa44c441178d521e251851d121217345ca816928f2222aa42c09327a1520e04980c2953349945eb8a99290351ec38187df0e6e1d143fb8bd928ff174c8d9c6ab0f8d4526a3b947a953349945df8a990bea17bc5ed9477176d2a665eb926528f62efc5eb8703277a51dc3ef87e5170a2edc39b83e302d2147c3fb8bd922921faca0f86df0f962e5454c83b70942093449a5149977e2e140b48bb717ae2eac2dc85a524de452420a8421253a05fc8d9547d894e13ea932cbd724ca51ee3f88bdaa4cb2f5c2f48bcf0c12181c5d086ef178e1a043309264a8f30f5c5c254778e064e02a3ac7030fc951ce31a94718a9e51be46288faa8db12c42e9546b8eda2eaaa30c70127014b863d092e0a8bb090c03f541f8dba1f1aa0ec51f0bc2501e25085c4a7c71c04a2e53dd8d661f7a9e6c23b04014ede28e93ad894617129bec54f26f72304471536b81f204ba2ccc5990b2e14c409753618bfe14b42e95335888218d2984c6cb0f8549965db8bcf0c12180c23a8ba1177e116c28f92650f4624c297ac2430d114bb638087de915f22bc465857a89fb1acc27e4947885611ca49dc661178d049609181250ffa2002484c4a1121124d63d79360915b127c456468d8f521a32499c24d28c124c631193e28ad743d42b5492b8f0a4f32494c7b52759249e3d992f4924b1edc97649238f5e4c2248ec7b3283d246e3db9406923309049ee49178f56507248ac7af26f90cc60a88330921b1b849bd49098f5a4daa000c485000123fe0be93348c97188c325439b8f5e0e6a31ac6210c69042e01b810a8c8f188c32341ef807207ba0f6c03903d9110e01d8442814b00d405240a1806a0282051c0350145029e01a80a68253011c094420980920822103c049040d0836024820c822300dc088444580761112105c0490415043e01b810e821b00dc086445f8096117a22ec04b08b9118602584608c93188c32448f5927623d2420c947108120f64a3883c902b251c40a48f1928e23fa463c947118d21ae4a3886a906b251c41a40159232005244bc919112d212648c8848903b246440e48bb923222ea44fc919113d1ffe49487fe913b24a4484489592522252428c92910a120a64948828911b24a444e4875911a21d2434c88d10d12176446885c9077223441d442991e210a2467c8f1119d231647888c4915323c4454483991e220e247bc91b276d075648d81d4902f24c440b486592622192460c931118123b649888f691132224476489991122262477c8891219237644488dc917b222445e48a1911222823c5c8ef0f15242e477890a90bf23bc42f485391de214a425c8ef1095224e49a88928ffb24cc3fe484d9266) (q (ReplayFast.packedGroup 6 0x35fa165c70f0595386e7078e270446386a707c22f044e383ab21c4912c85598607693f2acbf01d4039838cacbb01ec03e838c9b4b36942a58e54acb718a46758ce599ba197c672565998b6315c3308c54acaf2da45b2865f16dd595646e85acaca711f440656518c520914343807b071958f6316963cac9f4c4c4304dd39ba637341838d96ac9b057c1c6564b8096011c6e14cc58c5233143308cc29c7b592c3cf87a11c79592e72287a31d01592635085caac8f18b411f81fca8e71b342209472ac8b0b5c38e533d8c561144b10933c9217242c40756438c5218ac2c28472ac670b541228718913300fcb19444580c22264222453f924214fc31a5641843a0adab1fce7d0e22389ab1ec23d03f958ee3b48633061558e6b1b8deb083e37a2b1bc42108463872b1ac2cf0e3158ce079808d26e158c639d87c6ac5f23a49e98398ac5b05d40b880329027204c2d4562b8d4a1ab415d5629892216e2b13c42b08a1225e44b88d88b2b16442ca8754ac4b08dc10e534f829a4d3ab11c1d703f158863b6941eac3f0bd413083acac3b1b8414d561b8956175ab0cc51f0b9957d622095f4ac2f1b5c1e8952eaa7b1494a9e54fda83a1784a7e472183d6538a38fc7210d4a1c7a495c623125558560a78130ac271d4c2e792eb0769584616e87891081583e3c787e2ac1b054409a53f9a7f21602b05c46d0f26165a9bbc5cf26ed582621c8634ac0f17fc9a355e1abc218dab02c5ff1275580e1648274a8330deca0c560185de0eb2affc6f5270157f63cf854eabf723dc44755f98c1252daa71d58d05ba538aafbd3fd11c957d631a84cf2be722a447d55f18c061f7aaf7c23f040157b624b8454abd70b7442055e98f661e44af3c2e70ea957961268396abc70fdc98355e191ea24baaefc2ed02260caaaeec52729bd576e08d8562abb303f407d875489c3129c38295ba89b3138435584d8abaf0bd413083b2ab7311ec213810d2b72110aaeac0d7117214442719598aba7001c05155d1909a081aae7c0cf006a011c07595a1ab422032ae6c6ad0d7e1372000c0010145572e18f811cab931264343485f892e1b642274503884e110a27ec4fd0a050b2e407885f0595571e03e95c580f60e2aae1c70305521f92ae0c49308e956fe2558912ab7b1a9435984dcab771b84a9255b9913220baadbc7950dfe086c32b55b58d561afc14a43698dbe54ba1b0c3690e8e0d82ad9c2452a7156c60a380eb0aea04a2104c1d100ae0164429887b109608241be866103dd56be2ab855b0ea956b6482888e87130bac1788388ab13036cac455ab81fe1d52ad4c0eb0219569e085800d0141211e423881b01415696aaa810cab4703b408655a1904e0432acfc8191045567604180baab37156c22855998116036c06155978ea21d0c1b35595847607f2ac9c77102365646195832f2b1f08f40fd558d85ba0dbc18553c380864f0aac5c7b72ace1edc3d8958b151b2ca41dd8a8cab171edc3d88aad878a0ee45565589811602caac3cc15077a3422abac7670ed21d6c5a55573aae655d2ac2c51f0a363352ab5c3bd2ad5560e06580c922e556060ab831b071955fe06b80cd1ef155f6111820aaaf7055c1974e199cde38643228e80aaf30d3c09a5577aae62c0cabac3bd155555ce1e483bb188555c63a387530b35251e2478946aadf07440f6556d850a07eaab5c3bb15bd559e1e483bd078e29faaa4c2572ace5522ab4c7b705de4c2aab3c73f076555461779550aacb053c09a4f7f835a3dfaab1c6ad0765552e1f5954aaac30ed417b8136aabf0974a86555d84564efaa81c7632a05556e1fe825d25ee1d1c1da55598a365402a45c763291554fe17783fb2a7e5502aabc6cd2a25555640e882aaaa70b7c1dc8398aaa30fe4aa7c25d0769553625084d0aa97049c3c49542a9c30ff4a7055498dbe0f543e4554781a6145c9f080a4aa8b03e4098554386de0b741a255418f220fec3f0553f8d6a0ed2a9ec7710ea954ee37e879308da1952a9cc4990d1554de0f587690c6d54d616e8920aa671a841cf55318e5a1f5aa97c76f0f9154b63bc8920aa571a443e1552984a60a62a93c2530575549612986c0aa47118ca90c79107fe547e38187e0aa3b033c053551b82d20e72a8cc1eb0615545e28e85c6a71f1c0c9c755158fee3532a89c4410c7154461e7950f85d24f52a86c3cf2685535608d94d4aa171bec32d54f785c60fc4a7b473590ea1cd2a29d453076552ee25386fd297553d63b286d329e954260458032aa0f1e1c3be8d3ea9e71bb4a79894b263154163789318aa071b443e15501824e15f62d2857ca9ff1e243be8d0aa9fb1b44a4654fb824e116c2c054f9829a04baa7bc8e9100e4f4c4a789230d324c62a7ac3cb0f8553ce31187871241098e13183b0a9e309341e1935ea9df0b8c1a45481a90215f29d9c127276553b60938789276553ae1718398a9d31c8c1cc54e782a604d2a72c1c3107623a2a71c8690e695386381825d124d537e3b8811b0ac95376247844ea9b7113c2b154d98d421732a6bc5250ac953563b8832aa9a7056c1c554d185d20caaa5ac3d329690a3e14786c0a99f053c097549f8a36527aa66c4ab295d532e12682df0739532636f94c787be1f22a62c3bb049a0e6aa61c7050d8153061d28400a97f12ac2ec54bd85d21d529eac25d0765144e9ea8512a933) (ReplayFast.packedGroup 6 0x1c72bbbc7f70fda33cabbac15102615dce0788130aee30b8c0b4851f2edf4c5ca7554778c0e51daabdc6f9059e1b6c38c82950cba0784abd575d84b608540ef535dab6e4ba4249935d09ea1762abdc6cb0ec218da107d76d04aa0bac0fa81df07fe0a9410795b52eba174c39e957aaedb5d9cb1685d50bae14d4bb5c4b700655da610c81deaecf14cc25a85d2aecb55ec194576383ea077abb0c2e929695d7e25a84b72c5a00cc0898190aebb5d743a985d2aebb175c2e9873d0a660ca40fa962caeb71bdc3008500aeb31b5ca0187370f915d5e122868aaeab0ee40f595e52c9e5062405c3b90d8a580c40595e4ae87550435a9742aea70dbc1f29238ac0707ac1269602aea3094c36d86c0ae9f4ba4adb974d892611baba5c4a7295d58162969604ac3b0bbc1d955958dc25874aca8298a4cb12842f0926492531f343558928abcb0b7c1df95e4ae8f1da4441888127fa219431b87a1061533663368cd8824b011c09254538f6e514ab59c6bb2e8d225e2428896864711ecb59415782ae0c8a002c04b000952b62f994acaa031e24a8054f38f5653caa2bc05328ad22b636388ac9127033c44955e38bf6578aae7c13d2b9d55ce12295c8aab31e24aac52e18f7255ca443c5f5110d45263b39148a4df4b8493756a38dae5ceab4dc1452d3559f624396a28ca308e432840a5819a0292b19c2212cf953de36d9632907b050c08648178bea53da312c6251079189e313881683ab189c0ea48158c4e2052214c62508515cc60719730aa5f0f74a975699847e5a62ba4c497089d55be110956ead031a9cb4055cb82ae572a495c6ef1255566e24b959aaa930f54aa4559d818e5672ab6c23b2ad9560e0669582aaff0364abf557982a255e2a82c5fd2a0924763c8891cac4f123cb134ba1891e2e829a6c48f26994cfe020933eae8f56ac04d8178ae8b06840d28faaae870fecb00571585da5c52ba0d37525f205bc1d9573f910a201c2e554198ebe5062b9ec16129694fd60a393f4aa530b3ca94573b87be1f32b9cc94507395cde98887d6ae6b1e5432d538784824e1ab99c44f005602cab98c23b050a0b62b97c7052b315cb603e8077050a55b4b95c02901655ca603e80770df20b62b93c6ab0a015c9638284feae471b6c38d400b80762254408800b08855c86a3d8680ae3f1a9435a8294ae3b0094227571b81360264360571984b600caa6ec52529b95c5e15786c0ae2b0bac019571384861a2a410c82101755c4601881faae1f1bdc25386d90d815376a54856329ba1672b86c6d109421784267570b8906150c25f8897912e110ab84c78f280552f63db94bcae0f52d4996943782e605bc9b84ca98db2129cb4e94369947127c26747278e4e328c2f98cfc8e4f17e42f78ca8857b1b5c3f542b5857a1ad415a46a38e521c9c35157058c461b9c48757038e7e1f22b80c95126315bde0a796f7026214d42e956ffa7fa18e2b7ec2ef26b15bee3158450adf30374a4156f7829e5bd62c795450bb15bce296860d0ba55bc636c82432786135ab77c6f30ca924c622d8661126156a609d95a8addb05441a7812eadd74efc46c85aaada71134b69842d09f55ba640c96ccab570404ad556e7898e5b9604180c701455b8e0e88206adc300ec24193beadbf124403f56dd86a60e2ab6dc79f0b590a7624c969e85270a4c356829cad3f0574b4f46518ca21be43444897912e16a2b2ad655105d5b662498472adaf057cb6ac4990b715b4e215848f08995b4606984c301455b3e06984c72d9b0214051445d88fa1172b65c5270bb15b26aec813086bb057c1c5435986b20d743aa56c7892211bab5ec35106961d52449c81911265af2b62c5270ba95b0e38087e4ad8309141c656bf8fee347ab5ec4c90886003c05156bb8032008403f4321802e007c03f431386420c4c3aa56b988fa139428855a79032569ab5bc4c901455ad6216844ead67012c21394a2ad6309143434323823a0c541918754ad5f1bf432b49f393ea27cc9ef55a38286568a047c08f01221b02b56c5892d415aae408800902195aa624b8450ad4f1f042f356238466588aad0c0372b415a9601b814709125682b51c4270c8a117a052c08309860292b22c6db2c895a860a99544ad3f00f4070807ea8c3129c308c70509f50f6e308946086d30f6c1b4442f885e114ab4ec2a3055a1b02adcc0ed0a9a56e2b4dc0ed060e042ab4cc4970d155a5e0a9858902615a560769693828e151c9fac10d27ea16a22c7c58f01fa04c2b48c4f728954fa607c93e8ad1f13e423741ef844207440f7489f89f2520a002c89f277e001422e568d891e13e45d054c78dbe1ceca63568b8aea3722b44c8f512015a1e0499370ad031ae4b405685809e0144acb5671ace2380471583091b415a0e0648d8aad030a6cb3a829899b3199c66c566d8c8a2ceab2dc6292cda596c2208c872cff197c640566d8cda198463f844119c55026b368e6b090639f26ffcdff28123832b3ec3092add59ee415810cacf3010401e829aacef021405056758c5a5652b39c0d90196362ab38d6711b460c0c6cd5671860a0c1c701557b870a55ec1c54dff8456089c6ff566f807600e4702566d8916121c73153d983a24f62b33d667101959ae06780d71ad559a6408880d1036569e41395a6accf209c0885665806e00ec6d35663863e58f2713c049008a)))) (q (q (ReplayFast.packedGroup 6 0x622a48ac3c3122a522a4a1c1690bbe4bc444293d3100e250c3e1868f2f15636636d8296aed75d9cbb585d2b1af0854bc3580f8c46603ac6ac6612a6d1936376864cb1a7114c24d551ba626546ac68c191032e02340bc58cf81ba030a0edc1db0ea96036178980caaf7094cabd58cd8d7e12d425b96790065183630693373129632e36b87c6922b4db448a58c9808600fc81753dd8baa175c3a293dcb18f0d1443a88d0b18b0b8caac851b0e636244464438790fe1cc41c358c38f961cf439f98c2ade75bcc3599894b18705dc1d998c18d7e1762c5fc041007e0cbac5ec76f2bcd62ee98995e4aee70534bb957adaf5a567a3ccc621110622049fe89210f3218d2c10c3e7304162e636697ab2a2562d637a86d7276a17a448488e527fa62d499a58b7abda1c5ac5ac65d0e2d4ede2f893b6b16724bcc48c7af10fe6242b8cd3cf2e321762c58c79528014cc63da86f926614c4698893acb15f1b3cafd58ad9102554aaddd5bb07c162ae37c93a6aea31be4ba84ca99952518ac54c7b30e064e9a306c78f0c1a1f8ac53c7b30e064cc2c52c60f25d9628e2f492ecb1430f3cba1589f8c426072c4ec6dd2a5d626e39d87c8b1330934c41589782ee4baac4ac60d2701624e0b49124b1231cc448f588f87ce0e5ac46c3e70735622e25594bf279e5c6629985352e321b02c44c6d92fb5621e17483cf30ed62167dd90cf03424672c0bc2cf302d620e251816907ce17cc49a588187b20ba412b9707121a07d4ba0587f82d2567ac3ec02700e602ca57bcaef0cc22bdac3dc3e52ea961e61eb96fcb0ef0ff49ac55eb8efa57aac3ac2e7022e0e0419558738df61952a92c6df298e5492c38c49508a95cfe12683bb07ce5cfabf9c51d2fe561be32e953aa29314748a4586d83764182819d3e9206561ae29a94beb0d3146c2be58678db2619625584dcb0c705dca88586182ee0f3c0c9585f8c461bbc25188f6b0bb04b42988102b0b7080ca00552d8c4654b2c2cc6611909615e12b82cf274161560a893c6b0a7178c2ef8c72b0870b8c3b19842b0a31bf432a584f8ec61ea428d97eea6bb5d3c9ae97668e631a743988396b087146cc2155178bbe545abc5c5df2f1552c617494b0b09b122c408584b8e7a1762c24c4411945611e24f88f6b08b06b47e658438f121a32c20c36f061960fe32e95b6b07b4c4c9cf83bd0bbe4c6ac1dc05100a6196ac1cc5df306d4e3e3c78607271d60de2f993b6b06b4f84288583387a62eaac18d59f033e2422c17c3cf175560b61fd9498b05705dcb03582981da042ac13c03700761552c12c1692f815dee3c28623094617ac22d977b107d5fbe31197ee9007214c401575d85e25d72c11c4b10c02175ac10c1692b3e2514aa9571984be5c62c0fc509194551bea378638b03b1ebc17194130f124c5a384c4410ece188425085dd0d8e4ff49b788f7266a1c24267581b8d9e4ff442d981b04ee10e404f84d8b0371b3c31a58198ef2191ac0bc0b12b9a4e82c0ac3e529d557ceaf9954c9123153c4628890a8331b541dc875d03d61104a0c88f90c71604e31186ef11ed60462968754b01f1bbc487554d8bba5532c06c2f30065602e12683b904ea50b4a0c580987725062c03c79504360d9ac02c34d0575600e96a84c31e5d600677f84bf1df95ce6b9c959eafff08dc15a57fdab12063abfdc8810b965fe634d8920afef1a0cbd057f59c7e4c5abf9d7e52b3d5fc61dc9752afdf1e1449057ed816256f2bb1c2eb2ec55fae37d878d0cad5fa63809434afcf03cc08e57e58f5e238c474892127a61a741cf444d892a1132acfc5dd2b3d5f8e0b48934abab2044aea526d88b652b449552598c065db2817d259205e49b2bb1c2552ec55c5e25397170a015f8612d821703bd5e06bc08178afbf05e40798196a5cb1c0c1ff92e4ae7f14740b485dd09425cfc97857dd8c06586a2bec77b0af95f6e25384dcafb300bc0bc57d7ab5605e2780d26709863c02997c6d9265d5ea62ee97a8aa6b1df4a9a57d58f265002be9c0e301655f4619397cf847607eabe6c5a51a255f2e36a88f6af9307d414d578981f25bb2216c42d0971496693685470a9a4962ba2d789223146d67c29083037646d2819d7452f9140be817854320655f268c2907903763deaba2d745216e06a47a957c78162065abe2d0ef230a06c483c50ffa1fe066c7c45499879a5262be1c199215d5f0628e85f309461732bdfc5f312115ef603a807307155dfebbf8b7506de2f72bbfc3752efd5eee90781a521355ee612e83b0af6f352c69a86611a815ed63368d44af671d142ed44d589a6135436057b187fa553abd7c86d06895ea63b384412f52567e28e959eaf5b2394a34d3fd26de51a2acfc4a10b955676acf959caf57210447957a9abee18e2bd3c6a52f4b1acc26b57a3885a114abd0c241071548ee29c902b0a9a151c91d92412f3f1254228579d8dba4f12bcdc43909ad5e660cb80e3251d5e5e7d991910342430ab7ec3f92df95e5645e8510af1b5e345bb836f17bd5e4e0ac811c88d7014c2358032af23054c098578f8cc2505a936d26d206a152c92d578d86f60dd458b578b8a3a172a21ac4350a6d24e649c86bf0bad5e2688d85471fd15e1e15b93d1057d5e1626c84dd00864dd2bc1c6ef08b652b43265781805614dabbfc37b16295df61c5832caef7233c2c057798db6) (ReplayFast.packedGroup 6 0x2882bb7ce3f0eba1df41c78333283e1cdcc869970a7531e34c394e3f8fee1fc471f976f1a5214fc25582fb071e0ccc1c284010ff60ee4ba98d4f07c202c49d4576f8dba222c3e383df0e7a1fec71f853f07e214e43f8999133260614a5f8d192eaa2baa71fc7f12ede38fcc62576f86660e3c200853f05f60e1428e83710eba1df417187af11160edc1f881691c625dbacc9c4dd09b256f425496a9277566463f88d3730f62c02cc7c61f0b4666263d399858cba660637c93bab18b1fec6a74ca189561b74c524b51892a16e229fc7f70a7d1cc630198c48a7f14fc650875d0efa0b8c1c7833332e665dc3988b5f16a2222c1ba83e50a36049c1db98912f5d1cc6199838f0a7e65dc3ae85390efa1cc4cb6d94f321b17a4c78473186660e3c29f997719421d743be998f3216660229fcca106660e14398875d0fe21df417187af071e2de4200888b07e20dd43fd8e3107be2d9c5b98a8f0d9e504c441888127fa21bc490853f0686146c32e8661040665b45ac56f18db21c5cb78871cb18b4ed43a2893aaa030fc43ae877d318932863fb989d0eba14e43be838f06666434cbb8ca10a361694cbf86f5329e4eec2f4865d2a02231c1ba9902b2ff1feccbf59738956180ccb985d2b2ff65ec28d875d1a420f940938603296e6622cbdc75d0efa1fec2dd85ef32f565de303878f32e16436c4e875d0fe20e3c199840107ca1fec6a78e3f1a525814c3594cd19422c1c28d81271b7b36f4c0e4e3f8db21fc453d875d0a721df4c78990d0bd232fcca7861d0c2e129c9ff94630b660734b7847318fee6614cbf99770a361d743be82e30f5e0ccc1c287310dea4eec32e9991123e0dd471f59918b4a1d743be892f06ea1e9a398d98532fe65dc28d875d0efa0b8c1c78333331e222ca0f83b70e6e65c42f483f10e625402cc7c7fb16e16616cbf99770a361d743f8998533171fdc5bc598591160f7c5b3989f151d65fe3fb998532ee627428d856d0a721df4171997f3316653c2f4860332920dd41f2857db18e15f2ca7c61d0c2e072cca7598bb2fe627428d83f1024e662c37d878d2be266363fd8d20b3171d743fd99898efa0b8c3d78d4106ea188ccc3c73506896616cbb87f7313a15b43f8838f066665fc694986b07e2049c20090ceb30717a4a80597f8efa1d7428d9968b2ef65dccbf99810fee2d5acc0c7f116b21d743be941f0e6e1fec5a986f5276a57c42f498f116a165fea3b838f06660e141ba83e508024942cbec23f064d65eec788d20b2ef6274cbb8a2099436274510c7f70eba1fc43be8d13144628843fd8d0d0dea1b649dd871d048665e430486031942643467d59798c3a185cbd293deb21f1b4cc875977b13a51dc3fb96050eba1fc43be8d290a3a65a2cbac603127565ce3a299718fbe4cdc3f1596f8dea4eea588cb1109a165b6bea8b6cb2d71aac3e4596987e25922ab5c6050c31083e1de83b9076e55ac5118a21041e2d5acb3c6db059e1c72affc6072bfd2b5e36b952f0f8e5a8c39b93b50c0e2d4456b975519ed643628e990cb2cb3454572990716b5658e1679722b20317fc29699010f916586215844eaa6721fc9bc9532ac6b1b6c37c9634b2bf1bdc27f595d8e36582626b865d2c11633614a829903ea00ccc66808d0bb1656e2b285690b6a113aa99d5330b99611e3689846b2b3113c2b459578c02176acaac6b309bd641e3ad82e306e207acaf283bf320e2202ca9c7af049a1b2447b59118f626442ca8c1cb0962180437b860b09f6185c98a9628b29f5e942dc594d892a15a2bd2c6d909321254bd293baa92f525c3eb5311b25217c4988594b8b6a187aca4c12719f5651e302861cb28b091438f5943ab125f4c2598500b28310e42b4593f8b5e64f63028616b27717ec67d593984a61be416782b6b26f14942d794deb26b4f4c4a88885100e147c2f687d70d2e1732c99c2cf284164c637c82b8b25f16bc30d592d8cce24aaa3cc5250b5e582a447c88f0f3e51e2c95c6f7277564a637885f10fad649e2ea85d70e7a46cac92c6f10bee1f5ac91c0d9101964860ac818eb23f180430e591d84a60ae2c8dc31f032d64660799792b22f1bcc32c48918c421104448591588ae13baa5dc60529755fee05584ad09b905360a68132a92b5fec2f794951191644e37c871690eb21d41a259118e0a5492c80c7370b356296c8087c6abfb1d74afe57fb8efa16942f793b2ac930b8c3d6816931de5fecb2457b38c1e12c4bd998a4aab317a4aac536da6da0e5ac87c3c329e24db69b687c28a7f188429f590db1de6092c85c5ef31e1642639e86ab0bb161ae09b939330d5641e432830ab20b11ac32d4447888e135a233c467086d616e3c9985ab20724b43d359018e7a174ac7fc737280553de11e971f29ed63f611c82b4b1f7576409b58f9856a08e4a5358f7ab321372c7ac161297d5926b24839eb1e7218418657cb8f5e093424f97caa9431d74a5058f187e20b8c3d7851d02d263bc2e693178d421a6c98b8922b1df0fc417181692fc963b6367883eb1d7503ca2258518f2a6142b27c2df049a07ac1ce964f061d2e562fd8b94b1870f5cc6145c59242238c2e2537b8aa24dec2e255fd888257f499a58e78f56639ac74c6d72a5d639e31186ed2bf563963b787cab1c71b5c3e658e1816a0afac6fd31311e563763b783dd0f95636e37c87b50db2)) (q (ReplayFast.packedGroup 6 0x13eacc5c4fb33131244239460f8962183c2e9598786ea0d12bebd71b2fad660e07282d8aaab5554ad4597f804e04c2cb6c09302f1615e08c8562aab3112c2b14e379c6e30e2a80c5ef0be630541ed8bf89c6f0af471b54e3a76a4f6639b87c69c6f30d4714c7fb186d30e661c87f7186d31ce11093d894431254021804d01be4e1a1eac3d52a012496492998a925b0bdc1da49258a822d3c15e8a2091a30f5c9cd488f81c60b6243ad335088257ca3ccc127215d150643a87990a8252741eb8b2a90eb1e642a0949d0ff60b741db875d06ea0f5c1ef8c41155e30cca0a866103d6197461d958d0de6219c9dd93fd2aae2fba3ccc7f70a820edc3ae853906660e141ba949d0efa311c53b8a7b16f20f4c16e8b070f3263144478d2932da05dc64888750a6634f42298621088207ac71b94e290eb581c68983750efa249446883eb024e21d2492d6071a2655642ea488f988e0f4c5838799111e1e7ca0b8d3c911f1eb43ae888f192224943108d3c924b0dd43be95eb125a6622447c7ad05ba1df444747998a3a146c694982b1a2515063cc87f716f20b7453d8a77293a311cc628333070a1df45d58d29288614742a08c91111f17744478d3c8a8329dca4e8c4714f62eac694851d28860b743ae83750efa615c58383c51c52490caf5854110c20c342a399888f331e643e686d714411e6663982dd293a1df43cc87cd0d5a1b5c4928e2d8ff631023ccc7990f9a1b5cbb7479989761eb43e686d70f3131ce3ae949d0efa660c4458bef13b2277463e8bab1c7e18846398abd0f5a1474497c3c50e4115064978863125a0b743ae8e2d061a1504cbf5983a93a2cac9cc8b32b2ff38a4af5597b87a26392c4bd897124965ce2d9861eb2db05dcc6d59338db664cacb5c1612961659606996a4b2930f3c08d877129a1530e12e94c2b21b147c2f593acafeb17aca7e57538db21c72a4ec7f1071e0ccc3fb97f5321a0e14a4e8b7907c20ee42009752b21b5fd41ba83e50fee1fc4171820f0efa6434c928b07326e504c689888110de049c1a2592587ba4e6ac86d8dd19e95fd610787f12fe61fec3fb8d4f2e765fd2c6ac0eb2b41633625088f6a9ef0b54a7b44478952111ac5ec6cf31a962ae3db98aab1671ec4c5e55138ece544a997c7b5265d51e63029478b0e71e04c9255578ece555a326c77f0c9954963d89524a66b1d9c99a576985e25da2a9bc6cf2a6d616e24c94b2924b0f5c0bb83b30e7e65ac49244498e7e1122bf9c6f932cd527610787f12fe61b5c3f5952f169e0f9471f949d15a95fd63fd8cee8cab197433086551a915056367953703d65052bf8c6d90e315cee1ef95018dbe1f3aa4ed75519c151feb4882b8a833050cad053818c0634743e398a50e6e1accaf84d1d8c061a943558d09a93a57c256bc6a52701224630393808f335dbcb9d851d0bba223c3fd8d368c1b178cc21453f8bbe178c636420f8fee0dd43cc860d2bfe224456b8d1d0c064e5c1f194b70eba1df410794412831083e4488ad70f321834aff8d1d0c061bd4af887450baa05849cb94b70a7e319c684820f302a220c9fe94a11a05347667d837532920fc428d875d0efa0b8ca0c83450c4621cc68e88cf330652da306cad711226634199838f0f321834cbf92778ff63432924c5ff0c3938c60bf861c8f331fc456b83e506ea631429f8c910a720e3c1998d3d08821e64a098b070db638c41ec83850df262dc20092489c631fc456b838f066638c42008b79070a5fc23ccc7f10a7e3244366844107ca0dd4c62875d0efa0b8c3d7888311021e649fe886f0a364cd4a5083431a261974c2d8d489c632b5c3f8853f192234f42208621112234a41f2837514f629dc3ae85390efa0e3c19984012832344c9b086ab2f4638c493b83bb160d506617187af0a36049ccc34e31a6c2581c29686bf096a5e8c0b898cd249249dc120841b29a6465a56bc8911c7e6374718838f06665064c3986d731961f3439b83b7276a500c2f483e32a022b5aa0cc60332e21cdc3a2947e9c631fc4bf986d72a5e0dd419983850a7e1d741c78e3f0f9a62cc1db97f508020fc4718990d32ca146c6828ae128322d62cb2c3f10fe21df417187af312224844368881068a4d7c093824d15c16436928853926c2581cbd181832492153481657f596c23464a0c8aeaafe71fc4c6e8a211c7e1feccc8576f8ff6348a447c75d111d2246bb788912fe614743ae877d2bfe5fd42ee9968afeb14fc3ae877d3216319abf9c75d0efa632c39b990d2769224629f875d0fe21df417183f102d25fcc648851d0a7e1d743be82e30f5e0cccc6e8e3f070a62cc2ee97f5111f188444884410d9a223abfac7f10efa0b8c3d78af506ea5fd4a0958b38fe22ccc63e987b15795dbe29f875d0fe21df4171838f06660fc40b4990b2fe65ceccbb87fb18c55cee3fd8c8a9c7f1b7cb9d4a218ff62dca29fc7f70a7d15f628e85df32d114fec598a211c7e14fc1b885390efa0b8caff994f0bd2180cbb78cfb32920fc42be576f8a7257fcca786030eba507cbb787370a36500c1f18ad68afb146c2be58b3944238fc1c78333316665cccc658b391160f7c71f853f05f60e3c199997330e70fc43fd9964944338fc510875d0a721df41c7833332ee65b2bb7c6d91116507ccc983b70e6e062ca01998f07c662ca510ce3f071e0ccccbb976f32f6) (q (ReplayFast.packedGroup 6 0xef461b86cb0eae647c32e9331049a658c58253318eae30dc3b8893319e6111c36583bd323e178c3e1893f126e4c4c32e87a90c421cf49af8bdf2b6e351c9828cbd0dde611a615d2f30bbe5232499c73725ee1cdc45586f52be2111c61b87710eae24cc612933115ce0f64615533199a653c463785e3321e4cc2a78c3c3049a1bd436c93bb0e3a1974160981b110653c4998d521178130ae66986db2af623b449e8c2b18de02c4cc94c2b8d96178cc784933aa4222ac39b93b50bd2500c1f193e32bfe30dc22386cb0ee21d5c61584a32662332460c92f30bbe05a447289330e4a4ff456e83b72af54cc63ab8771115657fc39b93e31856128c9da85e928060f8c28f933118162eb40b482e30f125f942e653318eae1dc445595ff0e6e4f8c61593b50bd230dc22386cb25e6177c472880727fa25043e183b72af64b82615cc97193e2fec9d08ba2888f1dbc2238d510ee233c445587571856310c9988d252bfe54846878bdd27431e24c85533191561dbc2238d510e6e4ed43b784470c063542615c76f088e354439b92f6976f1a1c38f48f78a3a11042ee8554888f1cf43b793a1188630ac61b88ab0ee233c45db86d92c1232ec47b8d2531ea1cec9988b030d9e1be4997825b09560fd45338a6b0eae636cb1684dd088e02bc0c08185298a220c9e993fd12a26574a8282d12fa22f741c0807e91ef1bc437c87ab0c42128cc1288e50e3a23dc16786cf160558264558c2b0db21dbc9d08c43186e1d5c39d873909c2129c58186cf2cd23494b0483bb28c959a63b787390e7630ac2708b0311564e846218a6714d60fd4b3498db02c25312b34c76f115630ac61b87390e76138458186cf094e1b643ab960991064ff4b049912a9df5e6c31a4c2b8ede2edc3b88cf1186e3234b349737197630ac2fa85fb1a4a182c6874c2b8ede30dc3b88cf1176e3234b34973719764e8462188ab14d2299438387570e7a1cec39c95f31a4a12c4ba88b03185635143bf86ed0fae252443f97ed298930ae3b78c370ee233c45db8c8d2cd25cdc65d93a118861eac45586210eae1cdcc3793fd266a1974adb953b29de2f746878c2b10d961be3b787390e7622ac61b877119e22edc64696692e6e32ec258975116064e84621873d11060eecc4697ed82c2655aa77d5b72a7650045ee8d0f040653bab9bc6cd0f561884378849f0bfa243c47b88f3129a4cd4a8287d70cba2f743bf95b71a8954c63d586f1093e23dc441894d2a620e5ab34c76f27420fa462153a18ede2edc3b888ab186e1d5c9d0966930c63492b34ccf1191a29a453287070bea57ce25085dd0a3a1b3422087ab0c425404484914911ca238c9fe936f11ee230499a84d1099e1bb42aa822b0916034c0a3890aa743097445586f90ede1dc4678873b0e725c3c9978cbb1a4a1bc4251851d2be52ede3b7877119e2092434c86a1176e349428e93a11606093462195f3879e557ca5896fd07c605845ee85f50b9a1e0cb9b53a187b222ac3b782cf0db61dc46788bb71a4a1a441248c37052a0a640f0809f19464e846464ca3888257ccaab4bb78ede328c62183cf0ede328c621873f04922eda651c76f11560934bf98b0294af1cf498246e98dda1ba46438d3f30de4cd2455c8ab0fda22ac3b787f31a9522aeb3488ab14ae1fe465a48abafda1cdc45598a325ee30f2455cc372cd21b2c3ab8ca31156177cc1c8807128263c61de87c2915722acbf6873d314665d468f58a38ff259a2651cca32cd1607e32f892aa9031ebc17181270f125202936c78524d959a63b796691a4a5fb43b7877119e21d5c39b870325ee54843ef8c4317ba17a4c7887890c0e343a455d7ed186e1dbc3b88737115633c46a58c8d0d8a110438193e3197657c469285dd2f7e4d54c0f55138cbe4afaa0ed8df2a2522ae4558ca38ee21fe46754a57afda1cdc9f14a538bde5072455ca532fda22ac2f18cdb18dd22aebf6873727c6295c5298c370d9659a46528c6f0dd6142424f84411946229445188ed11564cd432e865f1a3652dc9d485e9322959a666d97ec94af294cbf68cdb1a3d294e61b86cb2fda0bec3ab87370a3a177c3fc8a5314ae321c22098a311ca238c40393fd26de23044a09557266a5c34aa685550a9e1f0c246822b01a6051c1399668b14760e448498a319695fb63b797ecb23f178c99a93f70f855fb66a687f91aa1336622093350e165c3261bcc3719b21cdcbf68d170fda1fe469d8cdf1a655fb666c8c372fda62063f68d3aafdb30dc3b88cd919ba177c28e87570e6e1fe4699940307c657fc68083ff25ee2f2461787892c91524e37c932e9a6b1b8469a4e37892608fc3454e298e2a1b0269ad7ed310133961078c1e99c702c4370999299bf1bd4af84cdb8e7a1cdc30194932be133663fb8c3698771b64c554c398fde34d248bc5ed2e6e245a61bc76f186e34f461c9521179530e63b7877119be34e461b8d3d0e6e083c97b8c30986f1dbc3f88d38986b6544c8f4c2b8a361e04171891e9843336c675866119c5305666c8ce4980f63bc2e64bf98cce197c69c4be9987230ac5fc8e37180e38a461a86d70f9a30dc3f88c3b27021bd4aff8c21182a523c5f499932776062c38e861f04865e94343426984d21342485c90b0cf5540648495f72aad2fe6a808c3b0bf617f42fa8c1517f2182c6105501a7025404610598d8e02) (ReplayFast.packedGroup 6 0x23a420993d329d54b9e3c09934994350746a592e71a9a32843008cb50bfe342c52c8a55312e30f41fa98dd16de4c0c71f8afeb1831fb46a54ca19942352ca0ed2e70fda3532650d2e71a9a52e4c938ca119d634cc0b08c870d9a38fc0bb98dd15fe30f45b781eb07ea5074aa952e7b18212c465a86b30c0657c4b7994b70e8a1e446858d3f25ce17545eb845b272663c62fc98ed824e4382c60c6030ba61d14c51c7032be11f8e30387e2873f17b428f99352a660e7c4a486990fad61be16f876526d931ce3c28c72b08f1dfc3eb582f88420d12c0dc7450b9e1f7a981d5e5260661caa4dc51d293560462f985c8afcb1a8cc94577d8c521a1ab04c93f2b0b4ff4a9b557b8d9a1d84a77c5e10f8553b631087af049a63b2a40c65b0cae10c4ba65367847e07ea8ffc2f504c20ed279fcfd903423cfa8c4c4a9187545a67d79189034242ea71bc0bd065e0cac11e94d29a6b3e7c0d090ac98e71bbc9b34c37811a00ca603c7b5302124c61fa85fd0fad231e05e8041007e0cb241fc0bd00de010401f806d2ef91dbe99f865b1c6e195a324d03f0a9a4a0a223c7fb187d0c963778930817b192422387f7017a1cdc97b84470ff602f439b93e3064a20fc28d85a5186e18843b7875714ae65c437a8cdf280617a41f188c7184e52045e148c78ff6295cb3488c7174a2e245cc98252ea605a447482cf27a6531454e48c78ef61694107837517da53b49dd88c70cba640a41fc649064a02f4223876f0e6e51dc3fb883e9007200c5dd4a5797b2083c61f483f97764bdc401c20f18351dc60248c728c93548405e46378cc224aa192d7e506490e5e28f81690b990c7618e85cc864b02f439b87032be21dbc3b880bd064a111c3ab863719320e5c3be833319aa128c60681690be665dc6659585180d18de39b93e301790e5ea908bae864b621c05e431d91d220ec0e240bd8ee234d43b780bd053f5ddc67a40bd888e1fdc05e41658bd2168c30b412b892611c205ecd350ede02f465f812b14ae34a2095cd350ede04ac61b829f19224cd4479939f2b3e61fcc178164853f1dbc69a80bd197e111c3b8873b0e72129cc6294630db25a7426b96272e4905960b081692962311a05ec76f1a6a611c6a78c37088e02f469485f32cd2324436c84a32886138c53b8a7b025618843ab873f0e7a1cec39c87370df253bc9dd975330361b0416788e5100e2c1c9fe89050d9e18dc0f081650cfa12642498d490ef21bbc324883f2af6080c126859d03be311c9ba80f92961059637c975305a60b4453b8a7b00fe072ccbc861f02c716cc30940bd8ede34d4c238d4f017a1dc432a96270e761cdc37c932f27765d4c24b82d1053e53c205ec76f1a6a611c6a7812b088e30dc64886cd266a110424f88f311f65824623820f0df202f41269967160d02f63b78d3517c21ebc98984e314ee29ec3b8873f0e6e603c6a492e92c4e058c1db831d064a6234c03975d02c202f49ae416397c235249748457043629d453c8163160e0b3ca94959922d1058e1f383bb298a0e5c8ff816502c61ccc172842910060832a94c6db2a51611e3fd8446a9df34d43b78cbf1a6a1dbc61b877129de1b3c6718b06a9df1dbc69a86bf29de2394c12982f84ba311aa77c6d9025630dc3ab93fd29dd606e69498252f8265ac623557b997e3524abd8d12afdb12ac26b549f8d7e135a095c4470fee04aaa1ecf850c2a3f22998c77b293d195625586d909ad04b6623820f17c104ae3b887370ede30dc2238d350cda353c32e86611a9250043798cf50e7a4eec64887170e3e1aac09682a7266232fc09586550bf2344a32ac12b0e6e1dbc61b84471a6a1dc467a86611a9219b46a786f30cba4eec648873d280204b438f82a70e2e1aac9988cbf0caa4df62f98d288cab34d43b78447186e19b46a786611a921bcc32e87170d564d82095c7370ede30dc2238d350ee233d43308d49025619b46a786f32c4e19749dd8c910e7a5004cb1812d0caa4cfca1e46558bd2195468985ff2cd234a2998d53b0a02344c2f486558b4a1dec9be412d8bba34a49988c47041e086c5f0412b8cc219b46a78d490de6195205ed5b70cfe4ba4249821b0de604ac096807f320a0b4c05e825f05715f963fb8446afa302fc27e57ad8bea17ec660579b8dee13eabadc27901a209d2b9bc21b327159a6484914911ca1e7c9fe9334ac131cf4998557b8b4a146c498533182ee6304a58532d89625d6a69ac7f1088d24ce2f98c2a91571be4167975284d31a841344447888e1fb4998893314de29cc62288ab305e349a455d331126631145398a6f0ee233cc61b84470d9622ac3ab85df265a1f0c1db83c9160a1b6c12b97611a6a058464784a12f594cb64999331188a111c3b88cf30bbe14745388a6d186e1b2c45587070eae1cec49f893d126e4ff49b788c1273e60e465e86f7265a2c141e4957b191e1284220991f2aae23dc26784d10a9e08ac0a3848b01a64feaabdc9330e7622ac223877119e660e465e86f7265a2c1461b87570e726604a31970f0cba0b04124981aa65b1b6cbb0932d02c21274bc55331926630dc22386cb0ee21d5c1de93312af633cc69385df0f8660f449b557b8fda111a998c4470fda22ac37c89330ee21cec39b9331191e1b6425593bb2ea64cbc26b8243053e589c24b94f18cb61a1a998c771126633cc45586f9088e))))) (q (q (q (ReplayFast.packedGroup 6 0x2bfe07c968694b3163427d4a5589321a124f6c305060e475a4f5c9eb0fee35224f5c6610fee34f24dac5250b5e4e424d9cb7716ce19845b649ab8ff233ba4d3c9a7318a35424d3c7f92a2926264438a76929733bc679866d19c1248e3529726910f1fdc53747d78fe21fb453346a3892e5b4a32cc525272117dec06930a8be3013402987d7110e26ec2f889a7284e26dc3f789c50e024f8c2828737236517c644387d70bee245c2f886a3136517c644387d70bee245ca0f85af135626ec2f88658922f1cdc39e87be8be317c44e295ff0ff626da32cc9a50b4645244da45f7910e1f5c0328069135e16e42fb94b90cb226ca2fbc5f70bd627149c089b291cf4b647e684e725a1221e4de87f7137521fe37b8053009a4c0a3ebc7d71366180c2ff89c5110e26ec3f489bd057a21fa443c06500d216e23ebc7d7134e17a44dd86590c0e1fc44e2465993760194029805100ce01a42d189af0a3e16e444389bd057a1fac4da868b0d4a0c9432c8be8910f147c3f489c50df62fa419289b48df71bec3c6983a8faf1f5c30286010c1226cc4e2806500d226ec2dc88870dee21fa443c053009a13fc98186ab134a1fac2f089bc8faf18540328053009a01a42d18887134e18143008609135e26cc4e2851f0fae2fa437e84ff0d5626ec2dc87eb0fd226f2443c8e70c2a014c0288021003e01342d189171f8650f40cc8f7502f2180c2ff89c5135e049c22d898917d25cd444389ba922f06848d584e7235d239e029804d009e437c87184e71ec1221e379887f8fde26da3ebc7850bd2008400f804d009e180430481791366271443e86ed10fe1f5c48b894b11962e5243fc1a3033a41b241dc6f70d561c5a41cc49109f51f4e30494748f7f013c02985a08dd327b44f580328d4746cc9b0464d8e025eccc0d93048b931fdc0e143f781e253e21eac0532dbd0c7610198e0838b4a14820854b2535070e0e183d51879070e18e8d4b31ba2dbc47383ef1942347c0e28ceb0a3a17d40b482df2aa622149e988070b9a1a8434781c2838b239c6508d1f038a2dbc1fb8c3d02d20fd4c9b8d0b0f0264d4a3294c5077a2bfcb9d8d4a87ef07145b7831d32f6352a0e2c1c511ce0f5461e83f505be0fdc6a5973b15fe0934af293d303861b0c3f543f785be239c1fa8ca11a3e17d41e094e928ca22149e987bf100e070c34c86a1110e1cac2e641c392a2239c1fa81c317ae328468f85f507ee1f5c1cf99290dda342c65a939d1a7d0fde0e18bd711ce328468f87d30efe1e043518d3f1a16128c9ce8cb487ab070c5eb96fd1076239a0e2cca11a3e239c0b48c3d1076328468f8169187a05840e18bd705de239c1d986ad0f9e63020e1cca11a3e239c2fa83f70f06070c65a95050946252c4a4886f26f2071461e85c907aa342c28f81270b9a0584a88954316dd17260e28c3d11ce070c65a950512924de4378878307ee328468f85f530725f04a4b8d4b02c2321c36e83d72e064f521eac1c5187a239c0e18cb52a0a25349fe8ceb0a4a16bc18e8d4b0eda15841ea843915fe17245b783d70f9e1b0c69987692601172618e8d4b038a65ec61e431d8fda239a0e2c8e7038632d4a82894910fe4de4378878307ee328468f816905c66094443839f124633ac685824d0c99070e473878307ee328468f85f5038a342c18e81c3187a205c17185c91a7e1bb498c8887129221fca9989230a3a0934675864d95fe64dcb9d8b6f0782352a2e4cca11a3e52eca3c8c8730fe33aa0e1c1c51a16239c3c183f71942347c2fa81c311ca201c9fe894f0fae1bb469f94bb28f233ac3748d32838707146858ca11a3e239c2fa81c31a7e52eca3c8c87121233aa0e1c705038a342c3028ca11a3e239c2fa86ed2632253448281c30c9a115c2e4947d190d070e0e28d0b0c0a070c0e3861c8b93239c1fb81c51a16181418e8ca11a3e17d43c183330942525c2e48ceb0bc264dc6a58b6f070a0f5c1ea836f248a0f1457f41c38406328468f88e70bea4c644a88809129e20e412e8705063a071468586050f060fdc0e081c3067602d415c94350582321c2129497076e1fb4675939b1a950c766508d1f02d230f40e28d0b0c0a0ccc473825d32d62dbc1b7831d10770f5cc60431d9942347c0b48c3d04ba65ac5b78161070a1c1447385f514b229549ea95d7248a0bdc1e283c727122bfca928d4a838b239c3c183f71942347c2fa87ad0a3e049c0e2816102d230f412e94b116de0b741b7834510da21bc4a587d70fda1a4c6a5891f07ae1d5c3e541c5824e328468f851f11ce0fdc2fa8d4d038a0c7441d86972e0135366508d1f0a3e239c3c185f5016a35342e688e311d2232c41d93b32bc6168c9c7c1c70c3d4c0e25384fe9a9b1c140938ca11a3e147c47387830bea127434b93191296232c9fc48e79a9a4c0c61e938f1a1654845eb94ff1942347c2f7952117ae049c1fe8ca11a3e147c9de955b11be18240b08d3f196a128c22d88e70b994e3e9818c3d271e3532981cd4d260654845eb530387ce328468f81691a9a0b8ca0e85e90c0e182468594ff196a147c09384a32a664c0aa0ec3e71a9a50746a583bd1942347c199838f0f5a52dccbb8d3f2a0e342c31197710ec234caa0ec2e306660f9c6508d1f02d20e3ca5b997132ee541c39b8d0b283e147c2f78127190e54cc2509303906e21b42e681c1068a) (ReplayFast.packedGroup 6 0x27ae20587cf8f9e254c4f58d4d17c127ae4a987cf124b1fdc5ef47cf924a35346af89a70f9e321c9c882cf21be4c6487a84990c3d24966a68d5f134e1f3c64393911c6638e44f582cf160a387c49249eba72218a44f583751c8938e669e87f71a7538ce4a987cf1c660f3cbc64e339abe43d42498d4d27221adc7198e3b1c720aa46c1972509ce32f43fb8cbe9c5718a431682350439357e4a9941d1c5610043e78d5f124b0f3c4928b769c4f231c4c04e119b6606b46bd4d5f9a9a1f3c9c8862d05f6389c6af8d3d188e0f4c0ff8e1f160d357e6a68d5f0d5e1a9c38c89a69abf0bec3e7939112a6591c70883d32f1a53e4b1c818b1abd38461b78e109c8f00fc316862b012603cc0194e2b8d5e1ae415b8dbf1cb9389e1c782fb1c4d38469c889531c21389e9c889532f1a38462008e329c1b09349b64dbf8c5218b411c821c8f9f1f3c72393911c5636fc7068e1128523872708c953272238447158dbf13023872708c7511c5618a439d832906564c847294e0d92a610026dfc04f00a238423e7d3910d4e36fc706802100ca50cc4c29671023a1f3c53d83cb078254544e24e0d9b7e3834a638e2713022a3c1dd8e1d1655389e1e283b912c638745574e0d9c1a29dc5bc83b91c3a311a706c3c707920ef44c08e0c9b7f254c314873b27221d4419493210d5e1ae43168dbf00ce01340fd82b9298e0b3c4d34dbfa7221d4439d832b0d7250dc1d98dbf077a46cc71395291c271fe46204dbf8ea21ae4a1b83b312a618a439d939106524c843578dbf188e531c6d28401056d36fea1b873b0d4e0eec3e493910ea2231c39d95df26e2254c314832926420cac35c86a7160e02a48f7829905520fdc7198e13067636faa1bd3910ea2231c39d832b01e64dc44a9862906524c8404989530d5e1ae4a1b95c49ca70fdc7084e1f86de07ac7004e119b760cec708412d825a33d2701c7f519e535867298e511c06387c6b08e4d098e09bc3879546adbf1a9c315873b0fd6507c22956d3ada639b2b43d6871be55b4e73e86451c2d5a1e6f386451bf95a16243848d1cc907be70281ef1c295896314862d2c4958c66b38d6d0a963552ab9cc0f176252746795391aae64e42af1c419083637a2ae2c401057d545635c87510d4e0ecc0c095149cb31d9c72c5597935633d25ebcd3717ae2dca70ec6b90ea23872ab9c629048a254cae28686a85f54dcc6f95e4a767126487ac2432ef9369631697ce9a3f359c2638e6292a735349c88da512a6347c314862d048a59443438499287a55b43a8873b2646187a713c03d0d721d4444c83b3236602a408993709c1b1abc35b87510d4e2cac4c29707151d3696316895321ea389c1bf8da503f60c64a948d1e9b4b254c87a8e2706fe4ecc35b86a70c5250bc6d295811c1a1a1c24b84db2ae62c1c6238c910776358472484c31c9955ce35b86a709b646cc6b08e491c9a130ca2ac7f7191d46ce1de83c9155d38366b98e0d1ca609cc58383bd155d36964a990f51c4e347c3a8873b065e369435786a70c5255cc38b4da5a1ea389c6d2874f29be20f4b7d4da5a1ea389c4a9837f1a3e1abc35386290e3a1c5c34391b300d201c4acb9455069e0f9c6d254558e861d3c3a887490e76515415382a906d5565e0bf861ea85f43d471386b90d4e0f6414d4e598d96647a6d2c74f0e76159c72c8da5053d46ce62387f71889389e4a993b31a3e1ae4353963d2ca246cc1f08e272ace394a87acd1f0e861d441fc955121ea50bca1b9525a822258aa17c7430ea20fe487a955112a6347c35c950d02ee50dca15963d130229dc5238a3913b207aca1755158536259c4b19436a9f31fdc582495392a658e44a994f929d237ac20a8deca9d3106ca7454f99a3e0b3ca7c96850ea21ceca8a83e1118e0cb40c18113031a32848f75515876e5a149d98d1f0e9e1ae439d83f92aa254340c194372856010c53b8981148e27642b487650d96647c5044953a9f2347ca5c82cf12a6437c968c17f2aa1437e3a8873b07c2062419649539a3e52e44a982cf054a53e435c87510e760ca4b008e272ace38ac2058e469c4f2c1c5bc8c470776437c70149538e7653e43a88d1f29721d0c1b193b32d0a4c0c0a782d125a20ca40728333059e3284b7e895300fe389ca83d56729ff2c1c1dd8c469c4f11e47138e531c0638ac7088d851c9a126401c822903a2081c0668e4f109a052c40052d18ea21cec0c58189065a0fe496883e092a729dc4c0895328513876a1b83b29abf3874700826f1abd18d6c6f8634a9f3347c31694b904760b3c0fd54eb89466042a74c4211c5552e668f943d8d5e1a9c38e53b98c5a010411d93b903f51636314862b0b1a11caa13c55d19d5507632e8d1f27f31abc3538718a79f616464753b38cba4e4668f93198d5e1a9c38b530b99d2198467953038e861d441b282a52b2d4c060c3817b23dd4b4635c86a723670b3c14b51ab8d4e626a86fcd3d03d62c1a685c62d0c56342a6a6c6a72c61352e06d807e9a7f0b7c1e0830a9a671a9c39d818b0f9104ae314862b0255347e353873b0f8e269a685d62d279d33ae24a96fa996b060c08a818d23dd32863a1875105520a9c1b14c878c5a0a0cbe74c3d8a3e5dea5ebc1eb16012e5616f8769049a07aca22942d061520f635b874f0d4e18ac39d849509ba1594229400d801a20f25b7c5ef29f9)) (q (ReplayFast.packedGroup 6 0xa9c70a43739cc60d3c0538e35028a00dc35786a7277e012c02480451cbe38546c383730922124c7328e6b054e1e94710871b0e1e070a1b9c0371cc60d3c0538e35028a4efc0258e5f001218a431584730b1a15b473293f50a8e399a1a7c479091211f41b98e648663210c20f8e2083df021406880a0817f056c9e340a78662388405384231be1029e1988e21017e21140f78e1506da20640538d6703161162053c09f069e21dc053434f8c5a0994137958f1c090cc605f884503de38541b68819069e361c1988d67010621e46f880a104ca36943228e0490f30d3c6c381a71caa4c040cd8dc12f12375a198c34f1b0e0cc40c28dd7031620ce0cd8df0866318b4ab68e05069e09040f78e15017e211441381050d5e1ae43a8873b1c920cbc184963304ca20cc0468dd701da042c09d8dc106620afa419c6b70d4e135cbe947e78612042a238c6b70d4e0a1c729434f83de385405f884506da1f9c238834f1be2050c41948779a3e399a419ce0504420aa472a887906660cf46e081512f411f9e0268241017e206431680412c7a07ecab682fb04ca359cad396770276375c57f8dc0869f02fc42281ef1c2a38141a78d670c8b191472482732c6519166b380bf108a07bc70a836d103205fc6eb8e671a3e5b321a7c18b1cba0d3c724436d9cc618b406c80cd01a6035c7108d871ace37c40c5956d1cba3924702834f84ca58ca0f7d625069a39548d9840d1c4102fe08280370d5e1d3c35c873b106602fcb128353069a46cc199836d1b8211c472a8e21057604ec07581bd034606bc0948e691be2375c2b680dd113e398c72f856901b256c44068e65045e5b5c73540bf9c2a02fc6e0813b03de00dc0248471101a0d3c73180d901ae38846f8824129a511c623c86290c89116620c8e48817f02fc22c8e20817f385402480370d5e1ae4314862b0582088c15c87e710ee01dc05f80dd08e237c47318e5f0286594a43bc151069e1ae435782c1057204bc01380c3026a1f9c70a8223009200dc43b8e65028e20342448e6290ef181435786b714b11f9e06c8e628c8b5ac4a044459848205441c5834f9c2a1d0c3578459069e39543f386450286051c6f886151cc919161a78e550666213c01b862d03de437c73588771c72081c0e88e05008258f411e81fb0632526472486451b0e032c0638c868c8b013c314862b15fe375c1c88be90c8a397c27c859308ed437e98c8151009e0ccc024884f21be0914316804100fe11e4731880d01a60364643cd672ada38820f7c2210446089c7028e211cd6321c0f7531982a2013c31480772632088411182271c0a388473593b929654c660628077009218a440688772d6239aa86fd6e31c0911661998e150092213c41980370e861d443a486290e7637041b5813b01d604a42b693011c42088c9908e6921be01dc0629457101a397c22c957ca1bf437c98c8d87034237c286fd3191be203540cc880d1bae398c44f90dea64315b4314862b0ae615e473299891cbd4c6630a8e651cc61224c915301a602041435b874f0d4e18ac39d81a1037606b46f88e691bae05fc0be8d4d0c2a392426d8e6732b639942a38d1f0f8231728d9c2410c5218b410e82a506a60a9c72a8dc10372361a71cc049044e20321b6c049008e38541a98dc083df0414724841b1be2056c9e387510c521cec1978681059e3692001c1ef06da38e48d984211be203940aa8002a36705240a5813f1be239946e080f1009e1d0c35786151cd21f7c3e787d51caa0aa470f487980923814b3781d129550db60f7833306760fdc6e040039cc60db43a8862d0e7621e417d800301ae034c6f88d672ada062c19450df88fa397a0f7c1ef084237c243bc4792d0a12041b9c58d1cbd07be1b6884303de0cec6e08da71c0a0c1c0a2814f06e5210e3a8873b190e0cacb3a41ef9b4e0514b3282250406012470281d1060e081c427884d108a21dc0f7837d108646cc40086731cd521e611296751c0a0744103884d2cde012486f8da7028a210c43c8800a1bf59d470284211be2437c11281d1040e213443b93191b8204fc71c837ca6331d3c39d9773269e16bc2b043739c720dca8f7c0eb28b5437e17d96751c0a0c1c86f437381ca210c1b980029c7338e48d9d0f509321e8c732487988f243d4a0440039cc60894024837d10ee21e44268207000607449df8e05281211f4020823b2656397a1b9c0e5044a012419d83732632370400c802101d203c46d39665021620ac9df847928ba5022421c225236638140e8841f1c42210c4268207066a39541548d87019a398a421c4211be2210c6c380c71ace10548f7531986660ceca678dc0a1bf0c0c6d381891c91210e2108df11086437c43b91b31c0a015c11282a91caa0cd4201837d1c920c1c0c48da6a1bf46cc86f53018552361a8d9d1b31c42035406884111be2359c8f7c18b1c9146ce64384151c91437e1bd8e052ade099473180d31ace39740668d869cbb1adc3538e5389ae562271cc7a11cd538ce15f8e2b05751f9e73487e70faa1f3a70fc03f2601384623c86a70fd6070cb1f8e0117f24f6c6b04c398fda30e469c4e018cc2197c0e14d5f834235e24f5ce1112a706640cd8d76924b013402882be8f9f24941f587ce924b254c4f5892517c127ae4a994b9179a4e44353873b298e2a7c6d287c913d638040f583dd162d) (q (ReplayFast.packedGroup 6 0x559c6a240bb8d4e1abc38b8d8d06da362a053c0030d5e1adc3a886a70c5218b4315873b016a02ec271934d0a26029cb7d84532d5233ac03e866509ba4eec1a994af031607ec197965d1c7a59c4b2b40a7800602d41a9874f0e76159431484e3269a029c30a88328ccb39f42738e748a2718a4271934d1be6139c6fa40bb800602ec2898df30c56123c22796270c524d3402980b50d5e1adc3a7873b0a02590c3328565113230dc6e546658d6e1a9c26e4513816a000c35786b70e9e18a4315873b0a265aa43328821269919960018513016a1adc35784ff0c56125c22786b90ea218b439d8353295e32d46d4936702fa062c6998e072646392c1d98a808a2702d41a98843016a1abc35b86b90ea218a44f484ff1cea36a46b38d1f097605f4058818b1a66376472583b30cca144c6598be907862b0a332ccad15820f0c5fb4513806e122c06680450cbe199428981471cde06d430a8e7293d31abc35b874f0c521cec9a696270a02590c2b24843816a1abc35b874f0c521cec736934d2c4e2086280964306a6159205dc0b5000620846fa80bb06a7061c65a40bb817639f424084570d5e02d435c89e91cae210c59b82bf1c560d4c0dc8dc4966f02d435786b90575210e35b84570d5e02d427f86b9057638ec6d58e7d0ea218a439d88431c120cb41838b3b1672198459e49e99b561adc35780b509fe1d44314873b166e0a94b6989e91c76210c704832d060e2cea4f4c62913d236ac0218919092a39dc6d28da7192936963a7873b0ac92cde73e8045016a3894b39822f166e369473b81471b4e208cad08dc501d25bb26d3c5471cf136966758539104637142d79578966f107c71d48238276635205dc4570176031c3158497089e02d459b40bb88ae02d405d80831b4902ee05a84570c56125c22784bb0176208c40c80a31b4b18ac24b844f166f1abc35b84ff1ad61adc35c87510c5a1ceca57817d1a66062c0c3936707660cbc7268dab15023822410c8211bf2208459b80029b0f39fc2ba8dc6966f1adc22b86af016a13fc59b8cb49acf02d465a4b378d6e1ae43a8862d0e7605f4699818b030e0ecc7288daf1a3e52bcac8862d03fe2a0470548218d6e115c35780b509fe11f4066804500061ae43a886a70c5a208459b8cb502fa34cc0c58187076637546cb8d1f2ff652bc6b396fb2b2607fc6e68a8186122c6c59f83c31501359e021862d0c5601a403e8497092a00cc0fd8de31bba03a46e681470a8e08acad04d1f8e9e18ac39d8453089e12542b24cb58d6e1a9c31584dd08a6113c034883d022a387a59bcdcb166e03346ad8083098e60d40514b378d6e1abc05a84ff019a011402186a70c561cec0c08459030a36646d987c9027603ac59b89f50c3e1254675844f0a7216dc05795a1043e01fa59bc185116b1f046f648218d6e115c35780b509fe20843a7862b0976114c39d844f092a15940348043116a32d408a8e1f1bd922d63a786b702c2176435c87510d4e1cec1db83b30f9222d45fe8169194d22d62f08bf502360f0459b482188fa03340448511104222d2643c71d0d0130de05a86af0d6e18a49a689470a02164c4f54aff8fda4dfa52cc6af0d4e18a434090f50e3921de05388339cf6139c7394831829e551222cc04f01f211621b9cdfd1bee37d435786a706e5029e27584ed1cd9000e0018da71062375c053817b1be1029e4198e69014e06a46c348339062375c0538d8710ee1854b568df103423702418c0a71b0e21dc4188615106520c6418861c814f029c6e0804d0006369c7238dd7033220c46f840a79cc601340018da710ee399c01f80f1014e4dc473480810116359c68f80d30146207c45e96b91cbe21e6248858c90ef187c418ce670006369c35b874f0d721d44353818702f606242ec84df1bae39248d583b31a3e1f04322cc7102d22fb21b9c71706db1e7c38581c2869f1d0c3a7804f00a61672198c04d2a110b2e5f48c1908b62fea094c6b70d4e135a053c0f12d2d00460268e4680132064b3b40038006029c71a8105045a08a471088431c09000e73180a71c6a05140018dc101d600446b38129021620ac004884901b20db47108e15260638aa094c0a71c6a18b417d8307060a3814724828d03fd00460018dc101d6398c0538e35028a0414069800902160c1c1988e04801303ac0238e63014e38d40a280370c5218ac412882b10624efc23c940908fa397c239856d02520ccc19d8dbf1c29000e73180a71c6a051401b804f069e0dcc41580030012361c022880d1032004470283072d36042c6eb80e905961166316862b007a30da008ce63000600dc1a780a71c6a05140048d87008a203440c83731056013c316862b0082004417d810b01d203b40198dd7011a0b2e6b388772dc900460538105108638840228e35028a00dc316964703fe39ac13282ca8013398c001837310560d3c02780a71c6a051401b862d08b238840048e0500822bfc6eb80ed02160bec18293492c8e07fc7248e151cd609941468e391ace20640f7400986e620ac22c8e211cc6000c1a7804f014e38d40a28037060e5a6c0858dd70012004457f880d007a21146b3826f03d9116602780a71c6a051408288431c0a0c1cb4d810b1bae03a457f806d194204ba001c0a71c6a03640668e211b0e000c22c43739cc621241b980d9019a0db47108d8708b3) (ReplayFast.packedGroup 6 0x2bda008c20901a6000c21c87430d5e1adc3a786a70e7600442ce859b0c0e18143e7812b09b639f43e387170ac21632008c0110412034c00184390d6e1a9c26d8dc51cda39dc2ba8e77000610e43a7873b1cf21584264854318a1004610480c701a6000c21c874f0c5218ac39d96d908ee37146c58e771cfa13e473d85730362376c00885671b56152c44c42099ad603346a98d57041235a422c800308721d0c35786b70d4e18a4315873b09b635ac06c8d5d08e2124423987df0f8e16bc3e790f51ae61c5c2c6d65b187111c600184391ae2355c3a1874f0c5218ac39d8d6d0b3615ccb6c8d730362356400896310ace226222cc0c51ad603346a9889f1ab206bc0d68d631aa635ac06c82a91ab908263a1874f08ae082422c85e90b4217a46aa800308721d0c35786b70e9e1cec3ef85d30ad235bc3e7854d2f5911661048003084e355c05d8d5b00ae10e46b88d6b0c2a35bcb188d6d097e15d444b42099aae02ec6ad84590af215d41048d7088b3000c2138d571ad603346a980111ab211640d88d7088b302ec6ad8057000635bcb8582098c2a35b205dd66b01ae254c0018821087211c472682a9080a395a053c78305c60e7a006c819104e003405140038006082442140038d4e28844b78003107a509c68f86b709ba20b405d8a810b1a012c23e80a68177082441e80030d5e1ae4314862d043e386c05d98050439029e05387e70286000c41e8ceb0a72235c4118de308b23722540c82d158611f4025883d02be1a9c1048a2112de000ca138d1f0d6e137405387e7028612ec6758539092a010c057933914b2235c4118a811ba211646db4ac3905a20f40af86a7041228844b78003284e347c35b84dd014e1f9c0a184bb19d614e424a80430c52163405793391c1e2a042d789471c451636001883d092a029c73a96430b1a0882540c03709161c3c28b88b910525aaa416c83d02be1a9c1048a210006509c68f86b709ba33ac24a80430c52389473e822f015e4ce470b8049150212044168e6c9503029c001883d284e25bc3538d1f0d6e13743f3814319d614e446b88231bb611646e24a218c521a04104943c92df0824053895381ae0354712482d8b5e251a3f3c003107a509c05382090846367a104c003107a509c68f86b70d4e082426e42219d0a06946e4420992de0614071862d2ada000c41e94271a3e12ec6758539092a029c021874f0ea2088406b88211cf236ac7048ddb009a022c1538a212b464dc470b8e3b105a20bc08183071112054c2f2807f0b7e090c73d8e7d0b1208241998134844325bc0c28003107a509c05389531b2e08840cd8d74844318b4ab68003107a509c4a98d9b1b5625bc0c287e71a3e12ec24a80a700861d3c3a8804d01160a9c51093711b3a36840818049044205242c68da908fa57524a9c96f030a038c001883d092a509c02186af0d6e1d3c3a88953009a022c51093710206054c2c680c309f632842c4813492a725bc0c280e30c5a55b4001883d092a029c0218a81270e254c561819b1b6218b4ab68003107a509c0718043092a4e1c4b781851ba6376c3a8873b065a1abc35b862902a6163403f84ff048608d46e78dd91bc6139cb364ac3814e050c001883d19d614e424a8d831af2362c6be8d77045216346c4804b08fa235a4a9c0a7023e254a540c0a7009e2a044a9c9531abd2a060538d77033636c24b7c0e30c5a55b4001883d092a509c02186af0d6e1d4439d832f15022b0c5109387009e014402984ff16722cec6e18d771b6a36ec273830912dd2cee0538003107a509c68f84bb19d614e4ad4882b105e068442488891b1e35f46bf8d852c660f242f34b39814e2cde6c581a11b892bfe24093be95ef0aa472b4ac3a9d2029a540c003107a509c0718495014e010c6d18a81009e4e1c5614a81814e000c41e94271b4636545408ac388263682540c0a7000620f4a138a21034235d252cc62d1c3655b46ff4a3dadd220324f4c4bb0a21235e07695a09133331466445a98c5219b43338a3c8a23122428888d70b51210eb1b80a6902715d4409483da71e029a419cd871ce1208606b96828fcf00dc01c8d9a86e73a04b458e7483a3022c0498194827337bc6f282a71bce07440748d990e9e1d446d98103067a0614ae88ded104a1f9a05dc04d00861adc353862b092a057c2278d4b09b9029e0538003017635ec09c849714b104e66fa804d00861abc35b86a70c5a18ac6fe83730e2e1c2ca13849519d6366468f84dd0a72036c045803301d204e46f48a211bd61e840e14139897637d46fe848b0d6e18a406c822f0a2e22e4414889d021e0434ad48139028a36cc03f8deb0b1a08dc11e96871bca34ac33d81eb295e2bda1b6c70b2c7d02ee00180bb092a4cf4a138d1f19d61abc35b86a70c52137430a85af1226251c27d959906a71d0c35787df0f9e2bfc6c840bb800602ec24b83528177000c30b86a70d5e1c5c05d83530c121f3c1b6965d1c7a144e3f981c286db0d4c03e86b70e9e1d44353862d0c561ceca6f845309ba52bc0fd932286a71adc3a786a70c561cec1a940bb8d6e1d3c353862b0e7602ec1a9d6fb089e15940c384dc8177125c1a980bb1b250d4e0e695990186020435386af092e1c5c23c807d00d20734b6f80430d6e18a4316862b09ba20f4229818902363874b4081fd2cba0b6471e8d611c22)))) (q (q (ReplayFast.packedGroup 6 0x29bc4c487fb3196297a00dc57d076e006c09989c114de26041bd87fb14be291ca929755081a2e522bec06f00da01ac038801b0266245423889c10efe26041dc803f007a065c50480430afa1f5494292a10a96185494d47d58086151c2a692870c2a4a0a2bec03f007a010c81d8ea5208213243ea4133803615f4099483f9e4e132495c457d8e06006400b95210afa20fc4dc899702f20fc4c4a981b143a4e04cba896d14cd20fe2be95210e06006400b8179312a22d4038806d0e06006400b8179312a16e4c0d857d2a421c0c036803f008601bc03886032be24c14a5b8747071620fc817868712b217e4937457daa421c0c0368019002e01bc502898f025e05e4c4a981b13fa049c301930512a504ce00d857d135254844c782e3140a1df4036801900e251dc09985b913fa0fc409389631402147c0b485ef20d654cc3d197ae92df147c1f8877d0f5e1d64b2487c12ee1258ea3b89fd2a42263c093806d003204cc502806f0c065ecc4a9c9df071617e41ba90b68afb54844a989b9132e51dc50e878907e2258c53387630afa28ccbee896d93a20ef43064963a702290451987672741254ea90806d007e010c03894770b72254c10789910b4a1fdc4ce9381132a05a489b8ff10a9a451a4a9c06d003204cc01f8043130e26b42d281271fc2435c2a690e6916b264410789ac803722d41fe89530e060974036806b002e01bc03888df0fca006c304978692b326344f7837112d9254e3819540916b22d4c3c8988916b28244d08a6f116a150248ac9a1141229bc10789c0918f1b4c70648b594de268441f949d05d2270244fc621121e225e42b9444907b1d9ca3945a1aa6e0efcc7544db942e284c4f080430d0a2864284951288e3136c238807f0bd24b942d0883d113e581444b89c70bfa276244fc89f0bfa17e4512489f93ee17ec4f04897912e17f43f889ee912f17a497287cf108626043b5982b13824d1c16f8161112e29dc2f186d107821f0c49b931307ce0e6244bca4707ce38fc537975512c5210e3cb80bd05ce301a41ec4db09624d8426d96bb08e201fc2d081310bd212c42e987530e0a14e400e84fb08e656dcc0396d70c2d20b62f189149043110497f45a188e201fc2f492e50b42208450489f70bf220f451248218bf617f44f0883d13bd16862f492e508e201fc26d84b1262a28242fd936113f9136e238807f0bd24b9419096bb09b6168441688210bea210c41e8a08908717d42f492e514ee177c4219551138205a444b4899b07a250c49b952a912f0f9c897484382f209747189600907b00fc02185af0ac520862f492e508e201fc2d08821105b17d42f78a24904311c403f96bb064261e40bc84db0b4200fc02185e925ca26d42fa89c1141205a41f3912b1fd6153489747e787ba1dfa2c8c3df0fcd136e238807f0bd24b9426d85908eff02f417398be89b7136c238807f0bea1dfa3f3c2530dbe59e23bfc03f0bd24b942f78a250f2e1dfc50489b513111dfe97283f9138200f4021877f130260843eac4d913b11dfe3e798b31311136e1fc847100fe17a4972873d09b616843bf89c10bde17cc51289f70a4a28244c49911283e258cb9f89d88eff11c403f85f50b4317a4972859194721fc451944db8ea614641fc847100fe17a497283212d76127435f86b309b65bb41ad8131118e164429292e90efe0ae43ea8a390b420b3c3f98a308fab1d4c2fa85e91382389c50485f3304227dca1a89d88eff1afc24e86ab007a010415480c3052e129c2d085f51382258c4ec973f141116864d88a3914562564516897514021b3c126877f05be1dacc7344db88e201fc35586b307f217a4972832109b60aa406185a114721fcc38e8a308b43129c01e86bf0d56010414b85f50bde27044b189d9144a5cfc2928a0889b711c403f96bb06420fe40bc85e925ca16842fa8043145617ec2fe8a0f13ca14942538a01139a110426d81b503623d622d0c6b3008617a45238a39138217bc0b485f3144a27dc29294351412276422084db9ede06ec83344718bd24b94026805309b611c427e89fa88e317a497284db08e11636028804d0a5b1afc35982be89b7136c29685fb0bfa278a296c053009e17a43cb85a10a5a17d42fe89e689b7014c02685e909f911c6029804f0bd217cc2fc8a3b14521e5c9a9445993e21fc44fd4391adca139cc1a4331891e6582148c18f03220a4405942098f224f8a095c3072085016636695f4802302ec3a78751002201646d9818702fa040c0958d7700b203346e241398fda1fc45ba4059802202ec00184390d6e1ae43a886a70e7601640c38181031a372c6fc87c91bda0ecc09c8df509ae033425f8d7b116a2fb41c882a91bdd04e600880590176061c0c695e31bd9016600880bb041205f419880bb00b204e2104c01101761d3c3a88103025604e43a787510206004422c87510d72062c1d9874f0d6e176400184390e7615a4095862d1aea11c4ab6820888e3000c0958d8f0a9a062c6c28d33007a1d44316862b0e764c8c6be830912e62c745a28b4d00660f0c2f080a901562aca22cc0cd035a376a09ccd7b019a37d202cc62d002255b405d805700b21d3c3a8812b020605f41548138866337a406c8df4841359cc6c0412b807a18b431583308023082400880d1018e034c05d87430d5e37d46c58e250c2a39ec3ef87cf0faa) (q (ReplayFast.packedGroup 6 0x5cc19446b802e11aa6acc0172f31355e00b976c9aab005cbaf4d53802e5d026a5c0172e2934fe00b93869757005c5d54d2b802e58b268fc0172c25331600b9376996b005ca294cb3802e5142224c017089132b600b928e9947005c9b94ca1802e4f7a48cc0171231325600b92ea987b005c9c44c39802e4dd261bc017271930ae00b93388067005c019407f802e01fa409c141102501be615806f245a130c910406f899201ba615cef51de212fc7774ab794622ada5fbc4c31d912e5651b8a2313ea28c4527426d84e209b47744323827e0c8a59dc09b09712ce63a7994100052bde3b0930886c718843b482dd123d0d463a787450e961cf4c7d406d802e0f3470e949905d21edc05e811b06c6652403685650eaa08f41a8835c8a2305042ba84e70a212b0e3b398b495031bbc61e4a778f5a526a006c0cf001929be1e0986e873f1e041cf477180721dc2533c6cd309124ce3b1893284d31a441344a5f8efa661a523c763185528163678a049343012c4d0494b8a12252a520c7b7298528f61df8b9494731d9469f4a338d665202498c6f1126123de3b388f694631bbc93648758d9a21d2516c6cd194527f61df89fc94571b34bd444b3817a4c92085c13b0215030625980c080370fe400d47e38f1e1f8a297c62b2311119e297846694530bccc2e4a25817a61d2510c0bd29a1287605e94bc943302f4aef4a17817a57a2194c0bd06510cbe05e832e865702f41954773817a1dca509c7af2ee1283e382971694131b64cc949438ec6250a502c3b92c05280e05e932294031da4a0a49fd8ed2593a4fdc75f2bd527de3af95348e131eb438449ef8d6e5aca191c03b06452796b2d80029047005c24c824327bd042e075810a800f130c005881b0146001c007882286c7005cbb083cd017a046c0b9930f03ea4e3207ec36b06c603f4bba494dab0a25324f1d1471f9206b487349e183363d824efc6a50d5613fa4ecc1a703724202285cee3235e130c8d344f188b6438205bc49f0a1602dc27849d19d82131c86a49cd9382187a4e3c4970d0d27060c3856293732424afb9334936b000c21c812893631b6425384d70872000cc55432d817a0cb24d6c58929cd26a617389a883df09c40f749a98f2e54f24d0c48112e5267601a8a3c932f18cc2a58b46901f00d4069880e932b120c01d80d7029220324c8c55d02b22d42481c07700ea1a22323c77b0dd6116c3338647120613ba4c7c48309164ada4c6c037006a3a721ffc3ff2e6d252e24f86eb09dd09d667082df0b4226346708cf312964c2c3798cf50cba07ac3b4898f077e09340f586cf10ce21949fe885b127a4bfc13a827929ea0b0426497f118bd263e3d08d3e931b19741df8ce119e6252c98586d70de61c6416087a1172916863b483bf049a1684a0a8407285d262600b874d25f24e9a4bdc24d0776623a4bac2dd06e215aa4b9c0392ab925c605e82ed065d04be0bf814f01f204bc418809301ba5bf4061860b02f1030612f80c10139258e9cf9313263525769558f1709864aa24aac7630bbe5234bc54953802e046c05e832b2bbe1d4c224489f8db2221e379867d0e2d208e01d84c30906528a3f3c6a50d6a0a6a3ebc1a7037241da2c8c2ef06d515ae3b4951880d701ac9238309206d11c636b86f50e3104ae367889e80e30c1480a406f898e487a036c0bd261d01ae181812a8087177c3b186d1291a242201fc4410bc600fa020c51d262100fea7a93f725fd00763b395f28033011c4114017802e15ac4a9801c802f005c00c87d6807b1bc4afd4019803200f44a9804103d6221c00b89d1078a00fc02183d71371010e1f4880b2856070a020c95313a262744bd403d807a005a01fca05007e010402191d3201a15348eb40198ad6005c00c803d8fe2290200cc01712a600644ae94110a2500664a98019007a1104037806d07160104021806b12c625ec0f591c880d700fc02083dd064d00f644380170fe2281200cc8870032281450180170b2261e43f38955135225c41f49754803301bc036806b00e211c400b80190fce1fc4520897b146654040f5801d8b22257200cc7e70b22630c037806d00d601c42388887002e006400e89730c0217fc09885b92e9e1a1c1c68975007a1be436b87190f8e261e39b873f13030d94152836692eb01c40378687110e01b42dc801712ea1be44bbc6d70e2d25d6037806d071a6324038868709b629044dc895d12f6070c1fa880a89b71e8c3d092de807b00fc01e897509b613242a18eaa89b701c400e846f007e010c0379049208a3f742ba84da92eb00f4021854d0a8e3c7426392b892e701b4020804300de0e344ba89730fe21534520895d12f607ac8f04975807e010402191e920ae4b0c9388441060e25da4b9c03f007a010c82684c91d5d221e44389538fe2005a443c0170ad60af4289456b8fae005a00dd55105de4e7410d87950ad5005e00d801714de221c3fd8a5e910f006c00b8887057a29da443c01b002e221a48ac62127c9005e381803f0086254c48a856312e657c401f803d0032005ca0d49738c2a4b94cb8496d8da249924b4d153061245ea4b1c96312f60dbc4cb496386ea0dec4b449598ea615a24a9d2f7122b00fc02188b58e6e1d142b447d5a1e63dfc83e477f8456121cae745c7a2b646c431991a48afb05a4099d62f0b8d006e099801b017a) (ReplayFast.packedGroup 6 0x2f42b48f7f00560aec99b80ab0dc65c6c829818e8157046c055868b031e08e40ba8e728577046c15d818f0d16022cc7e42bb81260aec32882b49fa307bc08d87071fa20cb2342c68508913dfeb4c8f7f0659414e6c7808f00c6352a826ce670d0b019c7f286849eff1a0437f8f7ea09307bc08d87071fa20c9a822c41922d9410e7eb8ffb03423cf27f2c6ff30753f4608d80bd1f935a642b44f6d8e0e3db40f74f7f8e8e125cc1d8d4b085651ac32d4f6d8236537c2b187532d320cb279acf351fca06847e8409784be025c15c40cb81963e0a796c11b29be158c3a99699065d399e176875301561122137c6890df601fa0f7c2c1023614e47338fc915de3db438682fb1cd6399406880ed021e20ac40e967703de09bc79683190e224a627b6c70d0e223db40c58f7ea01b6274b9d80b3005207ea7f5c47d259d3f86029848f00fd3f267b6817f0e1a1c447bfc41925313db621193289eb73dc47abc1a120d13d0611e832e9e5b1c448f34ee980a23ba2792c6ad056d3c8ea9094e69e3301147ad4f0b804e02ca782cba108de3bd621985689027011c4094eef8e061f7a774cd4b0066075c1974ee38342069c7ed4eaf8342069c8694eabaec602a461b4aff80962bfa752c4870031399e3868e669d13068c7a04e6f830a49cc7828e6f2a3939eec9b835186a2539ca6f4e7382f2024c04c82b89ce3164c09b4e6f898e49aa735c7111e5939a608d80bd1b525a7ca6f4e67883e1c449354e658e22414a0a7c14f326e04d2731d0070032421a72fc6d92789394e729881a9cbb12fcadc422d850a5f4a111c22d1cba08bc11191fa9cbb08b48f68227242108b61128231045a47ca72bc3050612471a4cac0451d7e431c86990cb010608c4b6888191329395636085d12fad394e118984c9c9719b4a174e4989425f8a723cf7d21e206b483d4e3da0ca43cc0d08f6c9c6b38d40d9819d035e3d2a71ac7d5033606647ab4e2b9d86139c7444e27898e130c7e04d799c4e35e495a4e27898e12fc78c4e239e464b3426492b29c4355540504e1f828a568270ed0db21623f7c86a8ec520d2438c0a284c92b71386e35286ad0571385e0c487ca9c2b153400c4e1182d24e7c98994d925e1029e0b480a693131d444c44e0f8bbe545c9a8948a9a131afc35a86031a110f361e696fc91431adc35784fe8577024c04c82ba88bf5c44ba440a588f6109c27380a508be228440f456788de2e8429485669c1b5764b0a41c18a3e05a4a99883710da60bc0e04e079ece43b40d0905e9c0b07aca22940f2aad37de31081eb317137c628d878929f5247e22d891f11924d6a6e7c0291b9d37be0ee821c823f047c43e819903423dd26f6d1a509923b826f5cf03098649a26f4d1e5060e49a26f3d2ad23b218cc95348a7914e1aacb654ad985be2b626f2c4890b59376606f807e9baf375c75480d12045375e06980d91d41374e93884c724d13746027805106c1373e01382f89b9b014411c807e9b730cc427d4aed8ece4c34acf426d84da2bb2654c51f0a3a2b2a57ac7670ed62d9a579d7250c2523e62b588f925fd2bc6139863306892bbe57787110e1a4512577d1090e16443a576d1d504de3c2a13acb4f15aa09d460749978612265a492c6ad0d4a2492571d1a10c66465a56cc2dd15212b3e4da8ca89583474491c830720712a9e0bb8c9507690d161a28af50fe22bc254bc4b5096e00ca544c2eb03f517361db8042868b2a243038a8915b22a9ca908a970f122a243e88609068a17345608aed15e61bbc22d8a31295a1974578992d115a2bba553c60315c52a2657893bd154e2a2454b820f159e1fec3fb8dcc95132bc43c893b50ff62bba1a2caf50f1a52dc46f85e90c0e0f8c56c9521152e1e24093851f25ee2bc4553837502d20b8c1a2953310d9173628f856d1582128c2f98af10ef61d646e785cd02c205a455398872aa25ec45448385152e0bdc1b78dc7024e04dc6dc4dcf95e21d646e788e311962bc43bd851f0be6049cc778581154e116c1fe88df15d9373ea908a969b9b2bbc15e8af29b971d542b084390005371e1f582dd0f5a147c093891f10da550a2d0c2df0b41370e32f95369b7f05846df4dc1888251c4aab4dbf8f961f3439f95629b7718046ab4db78dfe09741fc821b2aa2006cbc38093057d36d611f8245065936c616f89149b5365342b24da7aaea2d943b58cdc9b4b1e5c3ca894681ef5b2c2ec80f70239368e120823d052522b636b86f50e2d1a5e06996cc8d27188c22d88ac8b8b1a5c34985c487370934ca988830735368669f97fe934f269c289c7f10a25367e11d83289b3b1ccc1cc4d9b985e2c9ca9b8aaa8ddb1bb4c234d998c420c2417f97ab0c71365ebce962728c136563f58d918d4a1f7a6c7c08f0165084e109867f31611e9e3ad95e10f4d36363d698cc9b1712a421b4d89a4024a8a6bec6cb1afa2bda6c3c65d146136163fc81c2962300d401d85dd09421b1c5888d809b07116cc784d818a3a609a6bfc30f285a09e26bed3f7007200ec3b08638915f0f1c1de8b18909358cc18488491056042a277c78508b61bbc2f584a30a3e22bc2774d79a592130c7924d778282051c7f14017802e3872685c0171a1535d600b925887ab005c1ea45f7802e17da6b8c01732f135a600b980c9acf005cbb54d63802e5c626b0c01731b5357e00b988a9abb))) (q (ReplayFast.packedGroup 6 0xbec055811b012e3f94852882f11ba20ac40e94df0ea6087c7a0817f15de159c02bc05b01a6015c918879f2455015e02b80d30b5a48aa247c2fb214a20ac40e832d267e088c76680192d9a428c24784c7214d0df608794df0ea6046c2b180db00ba03740c595891cce112c76d414f81a60df4884410f81b6017406e804d02ba043c2da807e821f07bc02e804d01b6025c055811b043e399c30a900d021e07440ca8f411a960bb4174976702f1043e08d80ab012e07bc7f2992501b664dc05e82fb0a720f3c0bf8aef01da043c41582bb296e5484cb887450ad2251c0a7881d06fa159eb66848f0a235164855448f806e04ec00c850d15fd0df606990a3036248ba156c33b06f907be06d805d01ba046c38382d905520ab47478f7f07ba1d1c3f082ba80bb1c1c06d81ef330639a404b80ab023602f417d85390d2e065489594df0ac61d4c29294d51062056c73d910d091e4294415882f103a23746f281cd1fc243848809231245601746eb448fa21a158c29c90252046409c79d85110912131cb73848f0ace207c27197949bcb3e647cb8f9d1ea212240a380190cf2379273dcea11dee3bc47798e7b214a122c0a386792ca944ae08d8e690d2e065438380db03de660c04b80ab0a7264dc30a88311fca40347cdd1031f36428c0dd922ea21b031c0698f969f37438440d88292b521c2c8554f67891608c400c46978e0e036c0f799831cd2025c05e811b167202ac17d853902fe64dc0e581cd2256537c2b194a90e963f847068511214a20ac40e900d221a3d9c7cb8f9b098e1a5a886d10d21b64422895c5390b6a0f5403f8aef1fca4034027805101da043c881882b221a4404918822723e14296ad48111028e4292886c82b103a5b9c85381ad2219436e0d690a283df036c05e811b167207bc7a087470ea60ba4a6f8615324a436c15d4e8f8476090419341ef843e01f473480db012e02f408d8b3901560bec29c83dd02fe07bca6f94a90e961d4c2928f7f1c1a39ec5778fe501da043c41582bb22064f8c2b391009cf73a3c75041ef81b605fc1e783dd043e39a404b80bd02362ce405582fb0a7264dc30a81ef15de3f94076810f10562074806869700de155c15d94b7142e251c8818e7b2201440e7cb870b1f39440640e8037018e4384851813b15fd438638596e72469436e50b9970a01b3bdc3858ef083df3dfc3a381ee8d2f5b9434b8f969d1f3a3c77b8ef11d72033486d4e6981b603840c5811b1cce4384c4e900d01660cbc00f87531cd1438673380db01c2062c08d81cb2202537c2b1875321c1440606d81cb01c2062c30a85b51db61d1c17481ef85ce07ba870cedb08965cacac94edb80fe008cac94e6781b603840c5811b017a01f40338e671e812a0654080cf01ae3bc2540cedb01a645ca06dc11b01b62a02745d0e11d164402835d06b1f053a2e06980cd1d15440677080c71f05438606780d701923a4a7b6c1f30659036e06d8f6d011643841ee80750c3a0aec30480c2a1eb482c20492189edb036c870861f1eda0f7403c80bd02362ce4c9b861d0576539c2c78a169edb43d406d90e1030a025c055811b0a72087c57790491fca437c0cc8f6ca1eb036c03e80bd00ea019c08d8f7f1ccf399c3a997330ad143c6840870b210d43b687e870b21ed439e7c1870b1f0d438603a806702363d047338cac95ff48c457f9224a1bf45cc8bc907721b7122c00c4e53808a00dc7599087210641e4b7381451ca541ae4ec919aa0af5b9c2458047027e08c49f75053a422102490e40db8236036c540c197079e0f7430f8097326e16d405e861d0576548430186091e0a4ea4a2487fb0ff2310c5818d451a1e32ec6928bdd0d9209340938a80a09b400c38590069dc7052409e8fd681b71c1c447861f012e02ac2da85b701b6413430f8ee3324a16dc1c580bd02362ce430e82bb3142285c301852b31a13b8e30f85b50b6e036c383888f012e02ac771904d830a3cb43858aef22e6066c7cb40db809a036c03f5049ab0655fc7cb5021a2e61c2c8bc4fe5a0521c2c8114fd5819a2682771c11b064e2a24a6a4e899dc63a247994511a04e408c75084c70a213dfe11d824106593d0608d8f4129a9375e24696da934304444d0882a8faf1f5c0d0909e8a2340948118dd71faa3cec28890209edb41dc0cd8f509e5b45e47ce819b221d284e3c48a129d9b440c88591011fce442482f8ecd0092089407599648d0b072c0e6807e812f1c1c04b83d91e5a56cc7f241efb2e20aea04bc11b0e0e3db424c80970ea607ba04bc7071eda1264bab8707023602f42b496991eda6524193832d07ba1d1c17386850e0e046c05e85692d320cb419383dd1efe3db424c904900f208e412180970e060aee38389a6812f1d1c3a683dd023602f459c809705761b8a824d5391ed93f9608d8fc9817a535419387531f913db608d94df0ac61d4c24b81ef9b6a1a2a055cf6d20921d140f780ab048a046c383856325fa187c0ad8fe5039a4f0a824d4df1edb1c1c0f795b30157046c055875303de1c1c6da95391ed93f463fd8b02815702ac383811b03de02f42b49699065a0b9c3a38f6d32926494342c61532e2269a328c8df0d010b068018fdf03423d1215dc2ed02364134342818f04be024c15c80e71b9902ae82481ef1eda126416087071fa20b9c17687510e9a0f64ca499250236) (q (ReplayFast.packedGroup 6 0x42fc94b81bb1f6101ae03590150032423a7dcc033186e10da772c48709024ac2202cee5249a101491f4f4d831e064405683e092d325a47fb8ffb06063ff2697cd2f1e9a40f418391d49f230c1c9334287831e0a1c0c84d2f9e9a0c14181901080e334bc0358071239d34be1e38bf997f25ed46974b5f967e2dac5af84ef16ad235e0a188d69e9b472c8188309247d012e0258049008a3e42737c0291e99244624c891081b300dc01d80351d4d001e7588007083a39ba06ac0d501b119a6334866f259611ec95f4ee58812104c93c4ee1834606847dc4e7ba34a46bc770917f210239ec8bf822922b5052609e81492171002e8d491b71dca421c8c391a3027e002a78cc04b1e31123e2478fd3027e3fea7cdcf9b033a066484f4f9ba20a068c82f4aff95fe13d274ed023244a470c74e920a9f33157c2ac96bc85770b3415d4f7d9e9604f40a4909b0e1e42e273dc13f0992002a540d5ab32d9035606a8a8081b32a0406c80d11dc12bce7b784b8931b3a2c4c68af3236245fc1188e7a931b26348014e9f806e00e401a8e9e9edf00acbec4d2d8cbe19b45e8435787521d5217cd7eb264e07760ee835705f111ce27e849108e519de7c38677210d263e87281a3255919de0dc91a08cdf11f44c746698cde19dc3348d2c9ccf399c114823123d53d9e7578fc696731cec59c4f659eca4934865833b24053d967b290b1066a425a7b2c337067a47da7a7c337067a47e23eac337067a457a02ec05d0fa9256639f89589e9b00b40bc4e538d5a527a1bec7070d02394c1be91869e9704f40a490b09c1b06140c08e0c9e93488c9149029246a56e48874f3ba2ea1c3c8db4f3780ea1a2a75ad5a91d69398e7318eaa9cd3011c7344f359ede06848334e63a6764d047318e7a9dff3d744ec90ca88e71c0428084fd095e11ca739c0471ce53bde276925e9de706648a24e3581aa41223eac7d51c6a3d940dc905a9d573aac80148ff91fe463c8ca8f7d22aa463424789691fa93bc619a90748197032c8244e0d92d23832064c0d701923e92771c199034606948984edb86960e12766d0b7033e418275cd061060e417275ac99502213ac60a18ee29d4b56acc684ea182be5b02065c0d901952126121826e812f4204801918f22b621248b2400b8016025c007c03b1022206c26496b7001e528a04bc81b2ba5001e758809700323ae400c8007214139be750870f1d4a42e4aaa8e6e9d63120c24592229d573fe438790069cc7398c38790de9d4b406c38790369d4345ac3879186819f42c4935925723963bfc9339117008e04f4243822b019e13244ce477fa16240c4935925723961dfc77f4431886211ba6e7cdcf02f111160018e79099200e4319848708893a7618389a09cf74cec00c90809ce7012c02490949cd301240228f4e9ccf473411592729ca708a4118915c83b759d411d81db03f92b8e57191569c7b014411a807e9c43035c01b90b91d76424485a8e39098e00324cac99521120c24856496992d20c1418391549bb3376481b822b201537661148231202926366ec9005131a3cdc7e98e9d1ff6415c8034e0d91fe3fec1818ff69bb3033406b8f3680ab01542458dd9060e25ce85c81a11f59015657f80551bca25cc85c822b211125cead4882b03423eb44b98f889bcb08a41188dd9a11e06847c64aff806e006457f8307216a3d4c75d96e7008a4fba650c23b050607e41f0962304b61c0c1d282be95ff006401b8eb51e9a42342638045001a2032579ce8b15e656a4415881d15fe3d9c8c18edd2dce3dea57fd1b71f0e5b9c7724af39d16394c7a54995860a0c1c84546979f42068c7a94679808a3d82335c287111e0f84381823504ba0ff415f452b8a3e65a2054c0a91e6914461158227237113d601b9666891f05140a1813b20f10f360d081a7132a42ba055d0232462487c90580ab21450df633c86710cd634b2041c15b209a439c0418e2121e10aee0268dd883ef0c840594097a04640a4750901b012e407a0f7cea90e163ac20adcee10e163b92087c7032fad02ae1188ea4815302a40cd81991e6502a67e981ad1e6d025e0a48231090e001a036c4f52751017671a8e3d034e068c7a440578236015c1ec805d29be1d4c19781f5012e3d042b1806d29aa056c05481cd1fc2065429294a92bba02f430b94d3079a54844f78af2812f01340e88c3680bb01b404b80570156046c29c85b50c2a01747f2810f0d0a013c0268f9b201a05f45779103035a144202ec06d0c2a16d40e6815d00ae0f64b9d811b1d1e017465096bb0642065401281ef2f424b9415d41ef87b2046c05e994929aa05e43a994cd32b501761ec811b01620a1402e406d80ae0f6408d819700da02a2087c3d92e76046c0fb8f411d1e5c7c3a387df057502a605480b107b2046ca6f85630a5214ac774844f00d23aaa036c05707b2046c0cb80ad2e7616dc2da806d00fe036e3fd87f914d501b608d805707b20644b9d806703ee3d04747806d12e25c7c1938747046e0aecaf88e7280bb02f419783270ea6057c02dc5691b525c7403f405781b6017406e804d012e02f408d8b39015614e438381ef021e5774a6f856329521d2c3a9852b0a4a64940e5861706fa3834b48968d201a016c03f847908961b8c02b96f9148265b202bc2fb1fca429441788dd201a0aec02b848f0acf5484a69405b8a72) (ReplayFast.packedGroup 6 0x2bc43e811f1c4a3cd46f38e3d05b239a410f824102921fe42f34de78e16379a0a4c1490e163d2a75cd0e7235a139c8d84e7ba28a3ddc273913e8cd7182473995990c2a002c38380b10cd6415c4478f231c4939ae46f95211ff919ae0c887072c42015c735866b1c4939ce30a818e88a3136436e84dd09521142735d77329ce54fc4f54e359e32406c181900893d727ac0c84d5b8e86356a4f5c18f01620f824f0c6a532a9032e71a80ca8017002c4f590670c1218540c8819302b25dcc73585b92b32125479a811f13c221f2735d8dd1c7e3c2c08e487d90fa39ac0cd8f569cd73dc40cc8f5c85130a247fc4de79f0e43f40d690869bc71c2c3889223245241dc7ce4d2d9e8a3f7c0d68fee93d7002c30a81912ee6064c30495990aba4e6c08f8f3513c221f420d80ce93c312fc4cec7f911d71fec646437d81c6212217cc159278e0db44f042898e1a06b4872427d8836077620a916a83931f7436040cfa17e3ec40d6912280171c1c0ee800b20ae07240ac85b920ce180c3048615290e126438197730f660b64144827d1c7e0f64bc98027289e193c9e886c113d6378a005c1dd0e0e16d4b8981c90236157c00588df07fa3f52005c1c902b2077408d93c7031a185430497730aba14e414782f92e760f5c9e69521001619a4696837d05523a2c3858e7b0842033a1bec05d054e1c2c3fd8de71eca2f2217cc35b0506193c005c2f905523a2c00591452362066c7e3400b9e6a047c7f084bf08420df4005464f8ff22fe21add55b07c10be681291a1210e06bc87641dd839218240ac870711d6077424c95392e421a042dc80750472193c23787eb00561ab406182b883bb23ac0e497730c2a18240ee906731ba5e4c71280270185077630a902115de3d441b688eb03925dcc30487b30a7215742af85591c4a0d6c0cc95990fb60a3406a93450eaa63741eb81dd1db60be41118f7d051e19a4739899d001e27424f0c7b3070a1e447cc87e091d7182438388eb093227843458075018600acb63972093c318540e497731c4923ae0e497730c2a18240ac8aef20423d444759599051a035401a808513c2415cb1485b92b0211e424a835b03323df4158905f044639cc40d899d2d6e27424f0c1c90236278472ed521070927860e48115023615642af855d0c1218544759599051a00d406a8aef20420db4bb987b31efa0d6c3ed8755074207741f082f904ca0a3cb3b866920be206a475caef20425dcc4f048d7884601ba146d00d0e1a39aa0fbc70d21c90726383828d0392415c30a818f050e223a0e4c28d0e0e14e459c86150c1216dc2da8f4d0f721db43f590151e0a5c8435286df28f63e0c7318057031e4f349e480e32e6607dc2478669043e02a408f8f350392235c2f38ef321c9179e06b96e1097e23ac2f348d7891e43b443e8e5d23590726054848f1f22072400c88d71d7213d27c8c70b10f93e0e9e882a900563e063f08f5b8e8a656a7a6c707051a185402b818f050e56243354f2d89ee5a72146c28d0c12185483390570e0e063cacc8f2d093209bc0a98e24851b0a343b686150e0e18242da8f052e42063cacc8f2c851b0a343ec87db0c2a182402b818f2b32556ca9383e086b73d6c810428d8c2a063c2da85b70c12015c383951f1f02013cb4b94e72af20d6c017953f2d8e0f847a69721051a091c03f4f81831e56647124f2d95de4084796870d20a13cb681084231e5939967f2870d1cc93d6e7cd870d20493d66388806e9ea33e447c14f359f023cd40cd81991eb1389670390491c4a3d447ad507789860e42828c19b22053e463888f9094ab1c1c3148a5506d941263888e069f2f3e5c3868fc693c33d444f04f918e1648d27c1d22d0e1a4b6a7bcd1e31f2241427a8c19b03321c447ae4e258e2221f2703ce0713c327840cd81991ea127867bc81ad20ed21f68408f83035a43da2bec51f0af9047e824811f13c221f21b6d63f06da1c347125083881e10849045021a6524082805cb3920153e1684181b91f09409681291330332434a845d19b210206bc87b5075898e3af2838c08d016533ae67581289f6b136401584509e774a9489481b51f69176ea2585da812b02540614e33974251ea544c32b15120c9a35cc6b91c6505366a5832a81e303c40a64f19a0060c2418291bc8ca709fc14586529d570a945194e63808e3c62387ceab1e76398c2a691a922e21c3c8d2505780fa415a833c07700e616e282fc2231ce6204282ec4990d12415e03c85b8a093047c836503daece3dba81bc289284501b6a43806c9e773cec8d7501582a64052818c0e9283140a61a697bc9a5b0fac1f38d2d1705409e841919d035e43e2812c19d034641c2201c40522fe466c201918ea04748bc7cb81bb214537be11a8deea03f1a9c35c829a9c13149cbb395bf32b1111673e80111ad638247a58444a03b09fc14586c0a02b1ecc09894e70f225762808d65f142e5ef2758c66d0cce31d2218d4870861123e758848e851f124423a428185020a3a805d5af09b137ce24a844e9af70dbc5d14d5b89aa22d2052c0032d0e35ec6fa8df3014a356a218c7b32fd64ea4218865286435aec1908178a00f1c0c15c5003a37e481c183901c812b00a404a96409ffb1c0ca534ff9a212436c7cb4ff782d20e6a19ed0ad24720cf48fa4fe19f5a42e40d6911e9fab156408a82f89fa7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x157c0ac87551f320c541c14007800e01b43049598811b38d4801406d8e0e01b404690572a710236383800b00da126430a80072d5a02340c280af0b6e56cc42481dc811b1c1c03684992e261c1c005806d0932001c04680971e6e02ca04bc70700da126430a800b000e5ab40c280ad0b6e09bc12281dc8127352c197406d8016180c30a809720ae01b400380930e0e223cb5689030fb6061467587b30196057cb26838b017a5d0c75240cb830a37e204bc09300da12ec30a86090016001cb5685390b6e16d404b818501c638f402b97eb279a0a3c0658db3091e413471988ff1d6a5a9c444882e81970904a909438812f01b42da85b70a72024c25d8615000e002cb56870720423d44732814312061f6c3ee8185015e025cbf5876f18563ad441788892d4e45b204bc00b000e180cb568615120606143ed8609051e032a049c06d0162001a036c6150016001c04696ad030a01b4be980b320ce015cb2f81dc80db002c0038603012606143ed86150c12023403690571c7e025c116827f051610c4c388773051e19a400580070c0606143ed86152d5a1ecc152952129c263440878971002229641c28db3158d025e3d98a552042025c05e95ab31a20fec1ae8a20812f59340a4406d8016001c3018093030a185430496ad0f6616d404b806d27525fac2378f050ca63dbc05e83fb070a077204bc7b30016001c301860901261f740c2939b167216d42db82650fb6185404696ad051e032c071822d04fe0a2c71e86c100ae2cec0128d3f1b66025a065d0211cca032c7318b390a721ecc02b8df91db60e14b2695af2e86087c334903131a1024e00596ad0c06182430a8093000e419c0c29071011a19dc4c787d704fe0a2ca9087030d720e9a049c5b70c2a002c00396ad030a19dc4c787d700ae4f1c04984058e1610121d3c7b3124e2bcc36040ab86625ad427f40078e0e001c1d3800b0156001cb5687b309b210e40018615032e180c3049483290a01d4833952100ae156ca1c840f2042263c87a870b20a5103e3ed83a5150102ae003870701560e9e26c8e250c122e82055c00b000e18540cb84d90c0602ac3ed83a51ede5e7cb10855b00ae27bca5783e08157001c26c95bd0fc21e44055815f16a2015c1c240ab80165ab430a86770156103a15bc49509b107de76281a11d2502ae3858093884225ca02ad5210439001e0058707074e180c3048f6f2d8e39bc0038e2500aa0134a41809320ce30dc3b6995a80ab002cb5687070c06182430a83a71ede001c0cb83df01565b1c74593a900aa415c833844d05b219a4810828d1bc63e5c0d081f7214501567b796c71cc63a2cc6e819707be39bc0ff85390b6e16d43f5844f0cd20adc9e382a5091e26343878dd90ff610842cf80550efd1c3e4c6848f1d163a7c9df84211056410c3bf95a91c410ade74580e720420a34190821f1cca378c21195cf214502ae3838e1520ae419c16c8e6a8107068487240078c12002c1d386031ede5b1c3838083000e415ca9c80aa81ab343c0938bdc8157002c3048707074e180c7b796c70106001c8339483089a415c3ed8615032e5ab43d980d5017a0f6416c8a55015656ac0af838b1b9e285a06ac60900160e9c3018f6f2d8e4ea4b568083000e419ca418615089a415c3ee819716761ecc1f0964d04ca02ac1529037014a1fe42108bf91c8902ae745870f001f1fec3fc842300de3232003c7dd0c12180c7b78b3b0c2a065cb5687b30e0e14e42db85b500ae2ce41f0903704ca0354b90844f2042003ca4182b12cbe088c00384230155003e7b780e7001e087c190400f9cc6035429c93a91ea24084146844f0cd239946f181432b9e003c86a40838c2a065c304870700165ab446f808320ae419c82e9483056e0f6416c8903a042108c3eb42b780160e9c3018f6f01061134304906729061c1c46f905d20ae1854b56964d0cee0f3421086968107237c30a81970c12180c1d3800b00ae0f840419483290a65b412980752a421c0c15b802d0439020e1d38615032e015c2da85b711be182400586031ede5b1c38396ad01064bd44818dcd0569020e7318e8b07c2099429c88df1ede020c2278669131e3a243eb814319424f1c1e6840f0d2e379457f4e33a36e1c2c8d74e158eda1f1c3528f80874f1854304870700165ab40cb83d7074a0e9c1e983cf11be0a3c7128e152906521406290672cbe408438182b70a72123cb11898f20a61c2c74e498f8e221c344c74e158c2a38540cb4e2589325c8270ac00b2d5a182446f828f1cc618543838e8b0cee3a240a18e150fae4f246508703057e08d416c90670a72103c4ce850d15fe3894733440f881e10849264e258e16267475784c71d2d3856388870d1ecd1f5e33b87d72205276695589d91f890d5e3ed83569c1b1c2c38892169bf3052481041dda2da36cc20c81dc9b67108420d8d34812f383404b870b0ff23ae459f4ac7800641346fc8e151b652ae625f84c70e163c8233bc6770e1641aa55bcadf15f62b1c5188ae895632ae45588ab71569379e1148eec9b9f173cbc045e781fe179a335c36f172650bc5bd45e780ae373a0a4c41b22d9002e383800b0c12185433581592ee6052424c86811c661364acc837d1c490526bb981590e0e052482b90670b72125426c80b12b320b647124149aee6056438385390b6a157426c95990162) (ReplayFast.packedGroup 6 0x179421385bf25a5003e00792c880333c8c00c405b89324bd200cc0070c3a006400387b30e0e016c058806b33064ef4a9094750e060a8482b8d5b32e101ae02d801902ba05f400394b70e0e1a040359599015901aea5b92ed019e518202dc05b00d609042b3406b8032001c0ae818b00b601acacc94b70e0e616c0be828880d74bb4104874704fa0e1202dc01902fa062c00394b70e0e016cb988327011a570c035905720ba223c71f864f05023cec0a481db00e21f0459f406b8e0e001c00c805b011a52dc0ae818b02fa5cc419385a30a724e6cb6285b506fa01ac69787f916bd0236a5b81ee80b70064070815d02fa062c00394b70e0e023497696c30e0211cc39b87470e8a0abc9f695890f96040c06784fb1c4a12bc61e95b51cca3d440f8805b08a6193c13f87fb0ff2153467840cf928e22d4b14408d803205f40c58007296e1c1cacc80ad20ba24447e4939b011a408c20c80ce815b001c144404ba08a02b200cc0070f660064025815329ce5e443c880fb0fbe056c2dc849513c1056e35795af13c101b60ae80a4809709bc00394b700320574ade87df0fca1364ae687370e8a0f8c24a8947283e24ec2dc947d0096015c9de864f00da065473795950ff21fec55b8b751a72202c621406d87c20b3434287f91729012e00c8707000e52dc340815d09b212542dc95bd128e51f43ef8737283e1d0c3d981cd00ae012cb7c944b277a56ec0ca404b8c9e01b496e90e503763e5a00cc0070c3a001ca5b870702ba012c82b905d0b72125400c99832a4251d41548e3f29ce193c0ad8fc721ca06ec96e415b933a2ae40ad401982ba012c2dc84950e0e001ca5b905d051a3d4400c92ed0e0220e439b86ab0f8e053e32787fb0ff209fc2648c8c80331c1c00394b7009641747a88e65051a057483385b9092a11e4b14905705065be406195210052539c1ae805504460a2c70e80d10032153413f870d243d0346068814e85f3193c15dc1b125b90a2e732870b0e223d647a4814524210a0e3838007296e012c82e8283032a5a840368fd30832408a141c707000e52dc025905d02fe0a24a90956483df5b0c15484728097001c0258195277a548481e99710e6e3d6a035c15d278e0524385899d0a1e1434141821f047601ac0f742838ff227ca123c3851c1a1c2c38887c12efe4842046c1490e2202340f7c7fb1679012e0ae8007296e1c1c59c805702fe5b1412393c70b6a4bd402587eb0eda0f7c1eb8d950d4a40549e687910fca0aa41f1847303de0a047f082830a121fec6bd859e85072ac43fd866b0b3d07be3858d2d0ff6167c6f481ef1956197c65841ef8bf217cc67c404b82ba091c07285b51c7a001ca5b870725ea015c9e3817f167214e41ad8283057611cc147804b03de013cb0a90150d0a03a42ad821f0cd2193c1458fc725ba06d48a2428b933a2ae428792731c3e41620f7d4b70c9e0a044ce81db1fc207bc2638de685033f1c87281ad228907be4ce81db098e143c28681ef00323b2a123c00702fe2ce4a5b8707048e1fac3b686810d4a1aac80a87df0e8a22d46d48947089e13ec01581cd01860a22123c007296e1c1c3408007296e091c97687010e6e1d1445a8da9128e5ad427d424782fe015c59c80070f664ef4a9094750e0665c41f094e7070a1cdc3a282531b524fb434281cd05120ac4a258281048d0a26577806d05123e5a13fd2230e224afa13ec32b15320cba137c0070c3907765cb87f51731076e385815ba5c63f3c0dd90ea829314244ce410fa512130c78940cb89422552056c27d22d901b63858711246e42ac0dd8f9c80171c2c55c800a801f13b47e2400b8ff20772003c00b000e0604007800702b201b4052c2b70b7101b62ae84d8801f002c00381810e0e002c00381592d5a003c82b906702f6060c2dc96290c12520ca43849900da18b452a805505b2099480f80a52cc636ca036c707000e002c007817b0c12419ca418e8b01e6056408e82fb0b72125424c948708f2060cc7286032c52415cb5687b300da1f643ed80cb2b9619dcc4381791cde5c6c02a86e304ca043c3858bf9015a1f044ec410f9d5e0522065c10f080501b600596ad000e056400796290c12419ca41817b01e604742dc84950932060cc72806d021e056c04bc41b015901b6007800b000e0564079811d017a1ecc18b8755310e373a007c6090016001c079800f0c0665b40c194e0801f180c003870700165ab400796431c4a1854036811b0aba1d0c35787e10e0e38941b682a51bfe157c35387c72c9614e417c810f088a37d2036c36d023659d2007c707001e1e34340800f0f1a0a3c3ed87d9000e002cb5680cb0c2a046c33b939b0aba0be40878405079a3f1a007c0070ab2157c383800b0f661d540078651075254842f3400f8016001c2ac87b30abe1d540c1939b0e0e003c036951f0dc61f7404b406d800e157400596ad0c2a4e6c3d987e70fc20ea40368f6f2d8e043c6d9815a821f2674385810f157243ac0d08fce801f002c003855f0ab215743d98755030618549cd831703b6003c810422d898e12fc76f41dd989a319c6388a311905056e0ad8e330b8e46948c784c90f8231ea0a4cf631f2a3e3409e8770821f1c2c3378e8b02b638cc87391ad15720e42065c00b0306001a056cfb1034242fa04bc75507525f5a036c06d2cc6407a036cda30ab2)) (q (ReplayFast.packedGroup 6 0x3f0a44cc89917fd29f653f8a831516083c53e4bf99de241e2181ce57201e0c0c8164a5794ae33b25e2c4890b552c2e1ba8b0a96a32d44205841f24352ece2938564975b4a742ba90c4961b2c341ba8b54974f0f3459e4b8f828e3f625afc4d50ac52d46929840d241d2c3e1b7837b17592bfe1b7837b17712bce0f586cf04f11c863b4872095db019c032838d1ba12b5e5a28b21041e2c3a569c24d0f5e603a54bc28f152d2b1e1838eac8adf15bc2bc90c095731fc462d4ab799de2ac63fd8cf29533144cbb78d26886710cc23b498f917a145a1b5c4e724c10d961b583652cba30aa234c98f161e0dd45ae436d8f2a6144b57846906d92a5e9ab847695031fe4b5f4a5599121fbc64644dd8db2137218ec6ef08b622c448284f3063a31ca4c7c37b131d27ce3ac8b770eca35424f0cc230ff630924eccbb31982083c67c499d8ff631624c7cb5d06de2f024c6c7f31a4d25c63f88bea928f1fec58249278ff62dda401cd0f1006332a488c2e70659212e4258c9092072fe4bdb48ff98a2083c5c748ebaf4636e2232c67d08c923863fb8d2690971fc4646480f8fe232ea2d3c7630da21f0c49e88c1127e4dbc9fe851b093e110472c8a672aae153c2688507045607b42d3884b101d226665e8c9b041e2e9a447c7ed0fee32f2444d2771a1d15ce948928d0ae642f2424c21914651bfe37f82170cb520ee28d85c68fcf1d944b647e58cda54da209c51b08250e7e16f839e8fc31e7c3d0924e8edf1d0c3b745e58a3656b2232c46530a111be237871c88271dac2f240cf8826033a3eec41f287d098613082f503bd1f6635586b30e2d043e08792988cd320eccaf4651b312251c77a441d8ca219a48cf44138826491420e92148faf1ae487981bd20b51dfe68f85d88ee304046e7476f8e761d443a78dca8cd719ac845443188623eec86781ad225d10c62188f75035e3d82394c31f07191c460ec97ce8cef19dc7bd46518cd21942387c4971b991c360a0814702963f5a380c48d09124b6a371c2e70655104e20b8413241d19a63348ee320de06ac83246b9836206dc83e4677a1de06cc8be466b8cd606740cc90ca8cd744b40d190688cd306740cc90d08c93066c0cc8f5486c30a9c1b041c58c920712204c4091f0a6212324c6490a86151c81d4653805a0472328d0fb035e4212240c481258d193e05e95e68bcf1d8c3b08765168d07be37c81ee83e707cc194412d825a35422f2c2df077262422e3c7af1b6116461dc83bb151d156e56983bb1819143e12d9492819f033c8bb450d8f6a4ec2285c4a311c264a2276c3c5160d12be36d938a87e70fccaa943918dee0e44a314487978a5274614447b85d63db2237c6f308cf100c5db445f8006132425f8d6a888b0bbc222836488a31bd4bbc444982be4f1a222c15f070a597cb2e8c2b0b21110e8749845229510c60d981b920d9109e36c97fb0445104637c98f90e31103e8308f69034243ba202c405204d102620481a303423eea204d0cf034e3d82202c405034606648974405a0da0674867440389321c7a1fdc003090e11ec73a43f391022194c0443cd86ea0dec58443a79aa2311ca4e8be087235a7427f437d809a014c27e436d843200ca1adc51d26f50b5e16882d300fd0b5616a82d700fd0c5e703841f0846509218ac6ab0d661c7217cc7630bbe0f9c44c42cd8de21b5412695e52a624f4c394946685772b5c3e342b3a8965a72157c2872ff90aae15582a50cb50a3615082ab0d81056e8da815b21d206847e6428b987a1842144c4a7289505260a484d881fb1d4c07e41f188fa07c2053c3f3014d0a0e3d6985e84ff1774576427d8f0a5e0a137c6092fd109b62458ee4848f08fc22f422d895e119a111c753089107c6069839083df1ed46b141dd8f6a357a0edc6bf1aa5056e0d281a91ec1053e19b83352131052624a845130e1038605292d91e62130c96140d1955e527454f40cfa30a10448c9406b9d6201aa063c43900060acc15784d480e301c428540adb002131c2649256814b029478f84bf1e55029626384c9257902363528f2480e308b46f6406d819a031c795405ba08240d4181901280332a5cb65400b897e131c76f8efd08123c52003c707000e52dc00c815900164bb4b6187010e6e016c82e85b92c5211cc24a883928fa1aac154861d0f8e3d440c3814f0519016e003805b0c3901aeb3f8c7880b7002c00c855d000e4bb43c887372d865dcca5b870708e60ac49de82a902f6061c26c811b0312385c02d8911052601ac4ce806f04da1fe47e8406b870a13647ac871103ba4274ab388ea80b72bbc7a8864f048e0aec872400b800e187400c818700d601b4003800b0e0e570c00c817b20ae52dc02d9773330638fc32787f90ff60a040a48cba80d7001c30e8071000e187400c855f0aba1c1c00394b70016016c26c817b1c2e5dccae1864f0502267455c8fcf21d606b48a6400b800e187400c8187001600640ac806b0149002e00c80070016061c30e400b800e187400c815900d616e424a8707000e52dc82e817b03125dcc04693dd001502363e587cd0e6e3642005caef1ea252dc327800b05f24392035c0070c3a01ac038c187003101ae003861d000e52dc3838681003205ec2af8e172ee6157429c8007296e0a3c7a8828d15de0344334864f010a09fc26496b71036207c44a88890886) (q (ReplayFast.packedGroup 6 0x17bc68842b38002037c159462b87d64c1a314c5f53275171643e82a90cd516a61ba81c28a0717f4a23448586ea2a4a19ec41d067a1f5c771906488bf06ac3eb442d9aa25f3467a43fb8906140a1a9caff16190d3e3bf893885170df414540bb80fa02ea19ec19f0d710ab62119082802f04fc00b40fd8e8a03f213dc77706790246048842c844b09ec38842238ed23662110c7891b8d04a634a85c48177019c6d0406b87e2284a01dc2ed0445005e11282ac802317e46f840038ece3702000c0011ba2014c026803b0e861abc35b874f0d4e18a44da80030c2a0d3c2e987bf06fa02ec6a6871706a6240c03588770bc2279a001c011000300ec3a186af0d4e000430a8c870fbe353438b89a6800300044da8d0b0076000c3a486a70e761dbc094822107f6150c4ff8d6d031205ec26487c9002e16a21fdc9b508be339a110c65d0e921dbc01d81cb136a1d44314862d1a66061c0c58aad13fe4fe4ab68a03278e59c45a48b470cc22d2a094c7490ede000400181291d02150c1108d7309920fec4da8c5b0e76632c4ce42218002000c0948e810a861d243b7803b1a660fec25f8e7c82531d243b78001136a342c01d80030c521cec34098cb0442117c242818902f6005c09485430b5337747278645077a177c5f3448580021d243b7873b0c521a04c65822108be27fc1fdc9b518b61fdc62e42218e921dbc00089b50076342c39d86290d02632c001818702fa062c4ff8017025212fc01d817d030e18a434080030d5e1d44353862d1cee36ac6ed80ed27e61c74ab687a31406594471d412997c6317462983bd02d23752000c001190e0d3a000c9b50076000c3a4876f1cfe12140008e8302521c1c9fc83fb1ade08840bd8ddf010a39e4281c4c301a65b44277d3e10a2d0fee01d818b132e3942094c0011d0639fc3a4876f007626d435386290e76290c4f281890f92394400b8903077a1e7c6174001800639fc242803b0c521a043838e79025235bc26180d30a2e22e445b889510320002094c6290d02000c73f803b0d5e1d44353862d030e05f46d78ddf01da4fcc38e81292ada280cb2843738fd231721a7c03b0e861abc35386150fbe353438b8a1b0f9d088673f87490ede000c6d7854b19ce130c73c400180025b446d7808502f6377a094ce7f0f46390205dc6af00a61adc02685050e9e1d0c3df8dd1009e37246c98e7527d63a1201dc0bb1ba21abc35387170441004600184390252374402983fb009e0044028803b0e920d3c3b789cb10660dcc22f84bf14b239dc73688131b890dce029804f1ba21d243b7834f13960dcc028862913aa273c67385a51c3108866a680bb000610e40948221009e01346d684ef00d612fc59b8df489df013402988a1000610e40948dd11cfa364c25f8665139108863a4876f0b5102ee6a6861f000610e435786a70c5218ac0948de31bca02ecb219989092221e460a85af0b6608842778dfc8443000c21c81290d5e1a9c11084ef955a0b5c38d40bb9bca378c001843902521abc35380bb1bfa37d425f871700d718a40358c771c0231fa05dc61d017637946f18003087204a430f86af0e9e1a9c314862b0e761c5c6f385390b5e656c68584ef08be12fc0c68e7d14963932277c6af0d4e1c5c0018439281204a42d187430c5229543e793e3000e31242818c6d18fe13bc6314de79bca1abc353861f0e2e378c00184390252342c5568e7d097e14fc52a87cf0c0e001a281c0030c5212fc6358c7718fe22e470088950a0639d26f2cc870c3d378e30f8dad990e3a0c73c86af0d4e18a438b89030e161722643c6af0d4e18a49d98c8699cf18a4b2c4c6b897e145a60ac6b70e9e18a43159361260a11da556c62912062ab44f285e30bbe31aa525c7c11205290e31486810e921dbc0018e7f1d0636bc2a58aac943718a43408c151d0516a602780531ba20d3c4e58373143616a44f28a4294370d3c6e88053009e18a450d8a3f149638041b94c21848a560260ac7ed120529563f68a54955b18a460a86291841231e1e188c6932f000c3a8862d2ada061c5018e0b132e36ba409c543102527fe4ff80028a7f316429f8c8893ff150c2a68dac9397000c4e589ff08822852546d567155a2a3264cccd51932339c5188cca9bb308fc194429786320a5a6e8c06900ce5df26e7c23906cd03460688b04882358ac2084db98dea36e26e5c31532bd13de27b86f71b735a7438e47138e2638a26d8c85f0e3d08a61188225045246ea6cac7b5266507263db83ab039136466c881af034643ba6c8d079033a4182207c40f1b223dec0d690789b23066c0cc8f529af763fcc65497392e6461a6b5d4910a29358e8be833b22c1357e1f383f29ab7047c79a84bf10f9354e69a87a3248d352e38987152e3534d63d0879f248134b669a917a9a3f612c3e34ceda0c606847b54ceb8f3e1e8c92a4cc19f5e42ec0d6912099631c7c37986869943536c24b856298e7122c2448fea98e3015415f4b5f8f2e0d9a59ccb3916bd30deb58871e961f1b74bed433d8efa2c3a19bc337067a42ec19d91fc98571ab4a05459d8dee248c38e44d38b3a0cc42b04337867a0cdc19a9092885b134c216414f9e9e053c85a4bd5806e00d47514ba78a4a1672587c77917a92c2e1bd8b8694ff2c3c5858b4a801f29fc00743cd974e0f346bd4ad795ae2d7253fc4e509d6) (ReplayFast.packedGroup 6 0x17f45aa860b167904e609c8b5d0c065bcc3269767296e2d5423b8b3d16d217e422d87f90386337c3a287910baa2c4c9c998ec827314ac5aa87b902721fe45bb95ff038514ae3dc8dd1123a2c9c2cf87b302d237543fc83bd0386376c4428723100e1784b0c8b31093a128c50d826f167904ce0b4851f05c60fc429587bd0265376e48e8b27302a54845894dd58be617bc59e83db16a924762cf93cb16ea24746e84d9d8c064ef248ed4e10ff2070c48e95ff16260e145aa83eb024e556c1fe817f1b39374609c8b769b9316dcc2b4dc7836e06c485d4dc5a22206c48564dc187de0f9c5f74db9a0d63b8477f4daf86f6318cc794dad849a12840b483e707763924397839a9b571db4c65851289a714942694da1a22642bc0d68fa09b3b4e4c6a64d9980e6520a065c6d1019503e607c94ce9b2b11fcb494d938fb25e6a6c7c049294935ce2ac8754921b5694b7341f1898e07c211dc23b1f5649a42739262847708ec7d184e51f4908ee2758ef683b70f4c0ed823b2c3e0ff46718e3f134d08ee1e98257121a4e8c11d80b11ae61a1422584d89ae70f4c05897c709b2157430f4d6f85ee05bca5a41db87a6076ca574d6d962e2d3c2a08b769abf1d2c3b6860927c6186c70b94a88d331b4c34c4d538df20b5c38e4d4da0fa10848574d4b8396187a69ac9f1143e28c451a4d338bc6540a1d2c11f074a5e5a145c789051525b666b8b4f078e25b251dd729057d283636885e70f8527764ee8a0d147626e45244bf197d230046018a3117e1342e24c807f048a65f2675d0bf20ea430a295c7890a55339e1ed860919bb001c30d4c878c12187263bcb2316422c745618b1898d3457c7c781a12121319e2d78cf298cb1f3c09b4c63a62605a41f38d9d1c21299e9aa8a6682570ee43d7824d059204aa630c3bd25e6291c474869127a64d7a5f2c161272920ee3f9883a86db6144029836c907720ec59787d1190d20ee4b898dd10761fc4598483b87de2ad43f887f317ca38fc41d88812bca2aea41dc78118b620ec63c4be5857a070a597c3d731c52ad663288ff0fe231a247fccdd18ce23fc63b8be491ff548466e8c6711fe637459748ff98ca0f9c66e8c6711fe5cec15e8ab518c2392c6314cdd8fee319260ac13701f6305263bc3d707fa31943fd8c632eb21fdc63345e58c461e142f2892a8ccf199c518440d8bf213c2156c2ad18ee102c206916a98ef0ab48be841f22dd20e6ba78d308e971db4a6482bd0b5e64943e587c707ae1aac3a596cb2702058466e8ceb18ee0f9c289883910161fec2cf4cdd99ba070c2898b7317ae357a3a5c76d0f8e1f2c1eb83b7324a5884a6482bd0b5e1d2a63bc7fb0fe634ea3a5c74b18ee339c3fd85131a75339e6738ceb8ff6144c6224ce78ff60f9c2cf880b0a262c1263bcc7719ba070c1f38ce70a262dca673c7f12eaa2c0266ec51318811d2e00381c318ee1d2ca914c779a2a30b41a28cff02d217bc1f3824d0a3e24d42508c768e97001c310875b0e962d4c5ad806b16491d2e3ad8621000e3374c3d80070fa21d2c1108ada99bb308c1108c16993b1f5c1c245a98b52118a643c513191520e600389468e972b940038aea8e731ce43a585648e4f17cc2fa8cbc8ae730ac15c450189321f6441c445f8dee140220ec3e50ae50cf620e845f06791ade39386b70bea1c9a5e1c6ef2bf52cde59b8bc298ff02f4bb24c6d9876010a629c28d0e3931263fb8aba98771fdc9704c1587ee58341954a87878e0f245434c078fee334a5f3d4fd12da05a46004bbf8c421da411047358c420882145c7352a95085e298821705152eb61de83c716551a661e48a46803b1a6400e4b4999a2308c0e1820f177d0b361df82cc966f309c1078d2494430f3c5104b0d877a0f1c5924aff8fee316a55bc60927792ab62f785f319251dae0b4876305be0f043e18955126e1a84a8d43ed87962c12094c76b07da0b7428e8129292d2a4e16e8df68d8f1b1c36a8b0094b3144c55b4a578ff6316a52ac7f11849292e3f881c294872b9c1b48b5c8ae70ef4c21456f8ae615bc5d64a41986652745e64a1d8ec61d8466e46b78bfa1ada392c1690e4900060008d94943700046dc41c980020722389c0010e25285e0008d4a86b300041ac450f8002143a1c8c0010721284e000901c8a1b000428644af800212ba327c0010c9d0a36000828c941f0004b6449ff800240da4f3c0011e592796000901093b3000472a49cb8002363a4d4c0011351135600084d49393000452049b5800230ea421c001108517de00085f6933b0004603499780025f5a49cc0013155240e000971a91430004c5448958002629a43ec001141d138600084e090f30004997487780025d42419c0012e1d204e0008a1c811f000404747e1800256aa189c00106251f5e00096bc82af00040ab4595800216523e7c0012bb11f260008a168f7f0004ab445838002160a360c0010d811d5600087548c5b1fdc316477f93b230423b7c7f717811d46008936312551d3e3ac876319e513de00086f70d5a1afc27b47498d5a1ad438b474380e6030a39dc1bd20f11c6e6a2845b1a1d121e2438d2689ef13dc27f46b994ae070a314c6290d711c460d390ae86af00043d983568d73344c2f78d288d6f17ec64e46af8fe23492353cceb0fc24aba34acd351aa64a7a335c3eb14bd19963fd8d248c5b)))) (q (q (ReplayFast.packedGroup 6 0x7c6aa437d803e34fa14ec01f05390c8600f8baa8577007c69542b5803e331206dc01f278501fe00f8cb480d3007c659403b803e00ea033c01f1945019600f891880c7007c64a4053803e30f2028c01f187100ce00f8032809f007c03f404d809a1f546b1404d97f241f2012c6f52ea5008e0c18bb280435dfc53f85df08d1007e027801f00421fcc3fd8a728043144c531401f809e008c01280510c2e180c30380650df6007c0268169004226ba026c7fb146900860b480da803f008c01280510c2e007c03280210c0605e430380670df601a4344806300a6013473d8aef0e160b643fd87f9227638fc38d40db97d2199c4dd405180ca01444db80db038500960328025038617c402880db8fee296cc6e8e3f147e25e4baa895a804b001c30389170576036a011c37d004a008c00f80210dd21fec4f8406587fa163449288a080a30f8c3d9806300a2013403382b50b1a249438186c104a60b62027c321009e1164029804d09620194029804d0dae2c3443f89f10cd21bdc545406593ea1634caf404f88b20c84258804f10f2267ca90857a809f12c402788ff0df25fcc2c6892512721c5c4af89bd0cba504c441890512561f02027c33300ca014402780670dae54bc1c18f650a5625aa47fca4f0df615ea43cc6d72a5e2c3443f8aed13351f0651197090af512c62c68925127212c41f389bc8963249437c87170df22a2a190c459120e01a437d806706421a1ccb743218962500c3c89709064209744be43218df60194031804d009e019c0348321130a10c44e785e10c46275447f898b12de2692258c603272d1166029804d009e116425889670dea57fc4ab860319be342432388790c3a003c3c8817f02fa1f043fb8a1f13aa266c0938cea92af1becaff84e312ae65bc32e87f71a6a29324abc3fd2fe657fc4c2801f004a138c25c84a30dea1ecc1f18c530d86255c2f587f71876275439289ba930b1fdc51a47258bc21c924abca15156a28441fe97f32a421d842f089af12ae643c4c949678962241e3dc87ed162512c622c806500a2013c03384b10af61b5ca97838d27961f1c39b873f06ce100243fd52f0fe24f2c52489851c7e2714baa89668af729ac3f88a7a89631bec5868a6b149e12c43308a4489631bec5868a4f2bfe288c22d8a6b0ef2138c03280671256241c46784b10b4615ec51b860319be191c30e87470f2205dc0bd817f07160cac14a457b8bd6147c2bd44b18df6286c30b437d8c120df222cca2f00a6013422c866910fe657c32e84b113be2c9c15e8b0d13b92c9e4ef837d0c122c4e53987f714f5277e02680530dee277c3348a8b0fda1fc45354a8b80a6014403380690d0e4f6432d4459951627d422c8b0d80ce01a437d868711592a2e3fb89f0945f014c02685e909fa27c451787f713e928be15e806500d2185cc6589170b71286e3018b948ae71be42b949cf945e17844e7497d80a2013437c82be92d7014c026924b09ce3e824a8c6f32e69239e0bb96c48b2f52a42b183310b2d003e00788e6912b064cc8c81968f7b1fb4a2a47238bfa4df20ccd7c51d9a06940cc911c8adf54ec24c938304721e4c37e983b0b665f4403f452b86ea0dbc09c450d8fee2aaa14ac52b052a191c30194b70c9a5d9cb79847703ae22242b78eef2de6001c3c8838517b20f94286456f8ade186a323c60327b915be418817f0add14ae14a96f30c0634240eb87b519be4e5c39b87470e8a1dd43c883e30baa32749f3816107322204437850d16ae288c6878bbb281a0fcc10181e103be35d2286c16103ae4f9c1cc888110de5dfca5b864d2ece5bcc23b850d167e552c5d2450d82c2075c9f38399110221bc286845b16d6552c5e942958c0652dc32697672de611dc3da8b2917fa2fa460d845b052a30fc66f939718861cdc3a2837b193a14362fc9262852b1fec62141d78a56191c286829503ae1ef400386030c2d1436b79829483af2a342958647112a0a546ba82550a1a075a14ac52b0c8e1c8c3de86f905291c8e29587f30e4522561dc897c8f7b0ee45b84723923a2de2323c52b0e4626f454687bd03ae22545fe8bed093e30fc28486032de652dc60d8be90bf2191c62147bd8a56254459447238a562ca4982874527c62542295c7bd078e0ef4391896b03ae14aa391c3c70e4614ae3fc852a8e470ef41e3896b0e45075e54683b703ae35d24a8c91d07720f1c54687f32fe630fa48ecbad0772311a3f5cbad16f1075e12a95290df256640eb4295b2ce2a320ebc6db059e64740eb82948f7b1fb45d64723951a143412a8dba8b3f0fdc0ca452b961a2dc209cc52b16ee04e45ba859f0fd62d2c48e8b270f9a1f1c71f83b70e6e2a2c126872316ba1474c4193e316791c8e09c8b750b3e1f1c2958cdb16ed14ae39185f50a562d72391cb650f7a2cc43668723123a2c9c1fa862102722dd42cf87cd0f8e38fc1db873d151651941268b5d2a624c1459e47bd8e46247459383f502722dd4445941f1c7e0edc39e8a8b28ca5314c7a8b5c89ef1ec472f8833159e589c27b472396ca04e45ba872316ba38fc54586cf123a2c9c126859f0f8e1cf43e683b70a564f4c4a883f50c424c1459e98732a622d54b028b308e474f4c4a88885100e247459383f502722dd42cf87eb169605a42fa987f304a4b9c3768b31167a2d54a5d8b68827304e49d5452b8bf6) (ReplayFast.packedGroup 6 0x4e7c462959f11ee051c0429829105622ec40e93bf0142087c13281e7040209a4bdf851484d3099410f8707058a1864cc191c52bda47020e9cb330d9a12845a785dd088209cc26788a511da14740e988c304d109ce5a78b3303a62394acf88c311ee2bd40a39829105e237441588bb104e110428e85dd0a9e12344bf898304e6203433886750a2a64345e24273969e2ccc220851d0bba074c46186cd01a6553445288ed04d357f409c41d38cba2d3c36685dd088212849fe936f2aae133caa6822b01a6122c139808704d2211c0e94273969e1104366936f2a9a12842ee84cf01a64ff4aab81ed15ea25fc4c186211b1a1c2437284e916e614549fd8977116e2de440c8147117e23049cf893d2f161f0c1399676828f14742ee844111ee051c2a741ed8d9a2d3c2ee8441094225fc4c1890913724524a8088e511c608ac246936f1182133caa688f701a6051c4068061108a23bc0e9870927f60a0cb34867a83a7074c13481ec8e6b38b46224721849a0b7c22088211c0a23e447984073175166e28e824d05be27f41ce8883110a4ff440392ff0a9a172a15cd75d042a4f3415c459798ca539c1fb94a889e3113c2238b2f149633ba227c7f31562111e1eb94e0881b129c4e443638eba1d7c3ad8b4686a309143424347b1a21f840c842cb86a20b2c1a383630442111ca908b8906ea049c2b6840d2aca180c14a8cdf0e8e1d1422790b70bf2183c5fe444fa9a608f42598646881b2e24093856d0c06337c30d94b70e8a539c5f4930517fa0a3c2064363a7026374a908e3f06a20d1c22784f1057a0d8c3fd8c2c86c7165c1b187fb1845165e3fd8b2486c70d8c3fd8b8486c7147c3d6877b06c621b4aa544f18bd212ec3fd859731c635ecc6583b70fb61d5c63b84f107be2df439a8c0489e31694278837105ba166ca4a8c1e8b37523c22088f91549165e6118c09291e30b2278cb8116fa45245c1444f86a25484cb88737296e38fcc6e98cb0ff62fa45548c2d164a5e3c231435185960d1ca908b8718861e241a88bfb0c1252dccb88be90e6e188c71f8aab0c9a30943d6851f31ba1f2c6178139076e1c821a8c3472a422e1c3c482cb18864e0461285ef024e0d445f488df07c6113c22b93a90cba13c4436954331ba04e2278d381184a4de447a890918166374b9d8d9a889f147c2c088cd119222c49bc894b1212070c15e8c0a86a3147c2f78a3108b619742c088cd1162252c45681c285970d1c38187b904421fdc3268bfb2be2180c3fc87450f1a070c5f482cb119a2414495865d0fb2174a165c3470fee1ee4110864d0e0657c43c68be917f654845c380110596302a110c221184a0d1c62185ef0596302c3fc8c6d2fe6070a110c3472a420d443fb8b89292a08821a8c7f7184d08861108c0c868f0d1ca3b8c1b18320d4460082bd0ff6305a1a8d4772a422dfc3be875d2702304428e87ad31ba38fc58f8c1315262a8a1a3d4770fee3062165c967044212ec1a89521005e1fdca908703170e30942f781270f12294c2f0851f21d2238c304886f1196160422b82cb0f1a237c32d83e30556080c853841f068d00bebb994e7026e04d42b1802f00f6113a1a8c5250b5e1e3c303859706a2166a110d47704410d4697283f68443259c62184bb0ff630fc60d95211712049c613896b17fa17ac6218375044202f41a8896f296e2fa454b84f092df5fcc08d952112de571c4bc94df0ac614a42274979af7a571c1ae837d328925be4b785b50b6e185416b90790846426a4b7d0b3274a158c3cf832d048e42e2110cc431712306c594875f04421884618496b9836310c30492e5171217bc093837512d630fc02b8b29070a1d7c721822092d7182497294b72d86321c30b84732aca16d41548c37216d259e4b5938112ce0a524b5c703312a180c68e88ff0b6a001c2db88a10b91259e08d80bd0c0657742da8e08923f146c3118785123d257e12a97c892b71d9ca37854e92af5f7c0c9400980122352492c0690f2e193a3f7c1612a910ffe52b837387fe2bfc62e87ef07fe31444ab83df0a3e1eb44928b2d06e6315c3119521171a316c16e875f0515255e57f8c5d12ae4e0462f495795fe31741ff883a92a705dcaa847ef9076317a1ffcab918be57fc62c437398b224941b98ab918bd0dceaff8c5506e6317c3c683ff165a316c5c6862118a21d7c66f822107bd0ffe3f7837307fe317a3f7cb2d1566254c62a8c5b1b6e1fbc2d08be292a72acc6288b2d171a316c1e2954b10da218c4ba8c5486e7316c41d8372924b316457f98e918b91fbe32e86612b6e315a1efc92519a60f764a983df159a0f745a287ef18060f9cbaa8cce92a7301c66a8cd30ff6255a3f7ccd312a61fdc66a98e319a21fbca708cd692af638c668495387ae24966038cd492330f3cb7e45f780d217da48bc6050adf11b42b749078912123496548ff8c8e336c30d817b1765007e00f8d0a83b7007c0ed48a1803e354a1a7c01f069d07be00f81ee85af007c16b4427803e109a16ac01f05a9006600f801890ff007cbc2414d803e0532049c01f012521e600f8fb88d0b007c3424823803e2a9a3eac01f1b751f0600f89888e17007c4a946fb803e208a374c01f1ae917de00f85f68d13007c6b84667803e5bc22f8c01f1ad1163600f8d668af7007c6b041dd803e0772258c01f1ab9116600f8d568707)) (q (ReplayFast.packedGroup 6 0x52d497d881b05b61d1c177889d10820a9432b827b01de197c3c38bda81df1b3425085dd0882133c2458d4919b219ea076ce011a8d021e0018e3f00720024132800503a626fc4e18059188d00e60048003000a074c5f780ed007218cc31780ed0ed238fc64880ef100e250404340ef9c7e32446b780ed04ae1edc32e8769078e1f0c49e88652b1a2e6c17794b502c205ccc1b8955189e12741b684af190a197c64540ed8bbe081a01cc00917de1474001800503a61da401c88bf11824e7c49e80ed1c7e021c64840ed8d1e1b2c2e587ef192100e63b48e3f19221b2c01c863911da24f4043c3c70f8500e671f8c910d9614743b485550a9e188418483010f8624f40768a768013000c00281d30ed216ec004863101de24dc01c8c5f1c7e3244c2983c10f8500e60778937117e228c00280090c66074c0f4863100720b7c00182650ed2128411182050a3a1774aa688f7028e153c26780d306121234086880d103259dc05080872e71043671f8a7881df0014004863303a607943188039000609949cf80ef094204345058165040a17841e082230fce501c49f816b02da14840f64165821a282c0e980050006002407793130c660794318803905be09943b486210f5a07540b288410a42148c2e185bd040a128416f83c104460e7449f825103db4dbc3ff84cf09a2206c06980a082cb282c250939f0e5608142f082230b9624fc0b5816d26de133c268848b01a60594b3b41d5821a282c0e980050006002407784a1273e18cc0f2863100720b7c13287690c421eb428f82051082178411185770b9624fc312816b02da4dbc3ff84cf09a2206c069967682cb206c44687ff0c4a13943208460821b074c0028009000603bc9cf987e81df38fc3b4862118be147431986310b763244c2983c10f8624f4460854f05be1eb428e884101db1e6c647400983a60b7c00180050ed218843d685bb021a1a440ea800918be14744208e3f1922614c1e087c3127a21940f6400983aa4e7c086824f04a21a8434881d305be000c13280050ed200245058a07040a17841e08223127e24f49fe88650c720c3c185843b028a005407780ed0b95005600a967a801318843d6851d088217745159557145a5404420895b11f615c43cd88a9118a133c0a380d300122f12086c1d302ca14741ff810d126e08ba086c1650a3a0ffc36684a1140e282c291852103a60b7c00287690c421eb4989890f040a17841e08a6f0f860e7449e816d10ca28e41878231028a0434412884d0ffa205431f8335041505960e982df0ed218843d681d502ca21020eac00303a623cc49b81d52aae08be10282238bc20f0450641d598be0754103ce3f1921075616f83c1286105960e9800302ca4e7c3ba80050c421eb425086cd121e18f40ea987f040b09cc67a41d58d9a1eb431084a1121e1b940e9939f05be001432e87690bc20f0450685cb1afa24fc49e816b02da4ff443295570c720c3c1858a0b19d210ec0a2810d0cae209410181d50ff905962dd8c5f1c7e324436598530ed500fe1028814800700140e987690c421eb401f82750a3a000c4ed89d7157a2fbc36781eb05be0efc1268165040e5114bad8279045e041c03080a30212206c18789fd10a2219c430816b27fa4c4c42086392bca10f43ff8815067e0812103c3bf05be07ac28e876910b221942e381ed86161e746474107849a0efc16f81eb0d9e14743b488111002206c42681b7020e07b413c885910ae23b443285c726260c2c1ce95e502da0ce410286390c4e10f43fe42058c86082a0f6c061014506de12683bf05be07ac367876913fa35fc0b680a282cb19cc6474061877e0214252859a800700fc13a851d03a6177403081eb2a0205940014061807e2abc0028275160a1974330820f15fa56dc54f403f807e00140308c9107ae638c647866d1915018655e81d3078a07ac62f80050cba1da42ef94f5127a2194ac68b9b2b6e4f3a01fc0050cba074c3b4803f15aa13c467a81eb07961784a7a893d10ca56345d895b7261500fe00281d3007e25844b28059160e0f5c6df86212b3e28ac13f88e3118223dc1808a770f362c1202cc5dd08821b342508769078e1f0c065893f127a4ff49b788c12aae1344b86814703d2021424580d327e100fe0e98769007e07ac41083c5145628b447d88fd02c2027c462886911ee563408280592aa22f8202cc3d70329001600281ed0ff6323a024c5ef072d001616289b90bde0b140e981ed0ff61eb428e88751372177441e8769094201640698489266a23cc9cf959f11f6231447b81470882041c0428509162218842d588db11a6235446e889b10320284c1881b703620124002884105ba0b8417e806108c210a43fe89f9144e29449ce89a280c34cd447e880911e61b14b8282670849001699a85ab11b6214c46c88f311e21b143968a01282e1e2c373970504960ddc00282070c95012644d886b0d8a09ac11182ff060a5c143c58461068210a402487fd040a0182162c1ed04e6380c67a42838c0a245cb0541ed83a607b41ff828319ea17841348cef2fe62b52141c1ed04e713c471f827483db07b40e9827328aa3242139cc8b0dae5a8c9e58abd0b422fba134d60929e907b62ee851d1372059441e41d39666260c4bf8b4f094211042ee8af50a3a07b42f481d310ea4cd441e805901a623cc47d85a30912) (q (ReplayFast.packedGroup 6 0x16d435588a089db092c803421588b200a412d98d7042a1acc9b080fd0ba513a636e84ab31c6619c0c28d1e8143651405044e59a4603bc69b429f853e238469444e19eea06ec83641458296051482a44d19fce442c2a59106899f27b48e68309248512b623484fd047632943fb8ca6894b177c2f083fe89132ab41ef40eb81d62432241c5e30bc20f7a23fd7930abe35ca232d245215a06ec7cf420781f2081a230cdc524891146193832f05ce0d72226d07b1d6641fc8438af120e510febd38666887b1ef4425443b91d24f4ca328970884f1fc463c4003800631f20f2c1e5215d109623b98d2880f28ec03241c982ee184ca0181c9289a0d5a1f6c0470cf10e5e78b81af1dad0de68a081af25550a6e36d829a86ef3af478485751e190db6310862318e907a602e836d030615340f4436fa4f6151c81c436da18e3edc0d0919686c7113430b434185aa5c8a19fc71f134d0ceeb108d96867311941098684866b33f43f88cf8861f0f3c17499491e820d74a69861886171e5c03f412582f6176205cc0b902490c163fb813886075394b0c43018cb65d3432b42ff8db65084228861285fb00acc6742edabda1c7a170c0bd0fae1b8a163c533086d0b1636884a10e4900e629c8038852b4e0414a42c3890631aa14fc7ed0d5d0a4e17684268417162c10541478ece051a05dc075017509fe23f890684f70d8c6d34279a70611b437e82b10a0909ce2f185a684d71ce459c424f9a7a03bc694414f829e093a133c6fb0c2d09961818ac084af095c8629127035e49fa12bcdc7224206f483142518c2a662a127d205029e433c19d9250849712646e6423f81163ed2105c49104166622117cc6f0bbe3232111c23f2e225aa2105c7930b71081e1fb8196840b090c06d41eda4fe42ec0dd8fae83d33a247ff41e5a4a606ec7d041d58cee06740d38f688013002467041d3ae1a4d5452941b79026193c200416b8bba299c9db41658f8e1b7c1a241098bfe185a077c00300b21b6407793c52c4e1b64253995f0dee5084c958391054e0b4424b874129e103be0b2800300b200242dd816b01de1b6426b97a702121dcc35d83150fb2090c34481b703a6187c0e581872d82071481795072dfa5e320e9c6d902c75e940b188a0836f1b641f0818b0f82187c2c18612821312a436c97fb283e222c4bb83150e7a1cfc0c5818d030a090caf7861f2f4a572416b97e102a6040c01940ef80b2000c004816502d602bc21c9627269603bc445818b0c3e5e9436c93cb013e04240b68d6c8213222c1db86d9021203440b6c6f925d24eec9c2975282131ec497f88fd10ba2bcc12486f90d8103be36c8af5097604242ef8b7914ea29e45838d5101de24e4623410982122de43fb8b768213147457a81090a9e168c30f81cb0df2199a0b5c003141201620b2c00319c60162084c8c311824ff449e92ff02122bdc583410d859e094cc6c4109820e076c1e384ec820f24743f540ef83d61b3c01f980a814332c4ba94059814201649cc800280b3016439a40a180b202847098c468143000c0ed81070d9603bc0308009014205840b58b0115920594251810d021105ae0b085df0d960f2ca7a8955127e1a84251885b288a0b2465c40a180c20024083816b03d62bd436585df078e1f0c49e8865127e4ff4aa8851d0c421eb405081c313ee2f6a050d55115ea5634050416baaa22c040848b0482cb128c1f68954821b5544b7e8161076e2552083c0ef00c200240018d4f197e041c0ed8b072aa205846db97c11a9223949fe8dc2820f00245f085411aa103be3db800309c201840048af501de043400d87fb160a35440768106821b147431087ad02122c146a88bdf03d60f2c2ef82dd286209a4b08865d01da54ec68841098a3a18843d6866d021227ec47987f52a6e2c1a084ca9f17c2041e2ef826881df147431087ad1602353c0e185df29ea09a4330893d1a8627dc00d8bda81432a7c3f28bde80c3249c5b9405980b20024001806101420b244a340a18006002402c8061124e000c004805900c2251c001800900b20184405840b1479018657a84bb16e62c045eb8a6114ba1b3c01f980b038500fe2d0824d07720b7c28e86210f5a0b0c16380a111f215ac21f843d10ce2184083885b262621040848af328260e740db806102d6206c428803f0ffd028616382c30b421b3c20383792bca041c441843f2dfd01660048af500b21b2c2ef83bd0f86258c49b40599c7e00240018b7902d20f9caa98885100e609402c40878bbe1daa02cd74b197d0026102800904ea2d3c00189ab0162303c0b48253059e63640f083e707e633ca004c4f1053d00164da852f04ba554437c83f9095a05bcc6b8032800700e41ff8009181e13c467a81d3000601641e3957b126e4e7c17780050cba1da45298ccd010e17cc64d953b2615021e2dd84f119ea5cf44b640598072000c0048c0f03a600141ff8bb105ba13c467a85e10d9a12843b483c706de55ec49f893d26de2194185963b03c21344acb809f04ae1b6ca02403983a61da401c85dd0a3a11040028003010e02842a7879f000638fc6a881d30ed200e42ee80050006021c0508d8104ca29c402c40a187a6095c71f85dd08821b34250851d04ca19743b486210f5a230c45f93fd26de51a49cf95572a9a133c35286db2b3e07840f4809f010a034c0b082930142) (ReplayFast.packedGroup 6 0x4e40298b05068a4e04310876915ce01642238aaa80b30ee4a909477153601ac56e405381aa637409c8053078a01649c08165088e09dc310869d0e5e620c617427789460f14375952128ee07cc1f38ff683e72e1c6178bbf1831059609c8d170256111c612405981aa637409c87f300a634ec02c898d31863114095c3e71015016669d98dd02721bac25180ef02564e6c1eb8c4480a7014c02c898d03e618040b241f38fe632f20b2c0d5324e38c449440ed8ea60bc407f858c80b3014c06a9381194a18249de9381194a1824b6183e327c61dd41ed8cf904122f04612805914862b9caa5973b10da104c1ef4059a702309465283db19f208245e094131106220442d886f31ba09e4aa58ad680a7014c2f785f50bd203540b28cbd1a220cec6478059188a234422798dd03e5016606a870707ce05a40768885100e567c52c8c6700b10596a5b93bd02ca0f9c0b4827707b60cec6838ab50c461b9c250827d15ba0eec1cd427d86d25cec09c9821199109dea3b8c9e82cb2fec1ed8c1880a7035402987f302ca2fec6228609067608361658bea82cb0354106827702ca5cec6af8ac482cb059471f8ac482cb05a41f3820907b64f8c67387370eea071c0b2813906d22a6c2b88adc82cb1eb416f955311021f1c0b286df1952245213bc3bb18c6215c13c82770c120f6c003861684ef0eec6318857192e5cfc625989d04ee04e213cd8dd0272357c13bca05195508360b483e70fe61c1c65e80ed1106221442d88071c7e2c1416483bb049a1b2413b809f161e323c250987f1b5a012452c86e71a2251e46a340eda98a554c1068b0480b31db432c8e17325d014e02980d50e0e1fccc6e813901da34ec468805881db18243038cab193e2efca908ba280a74ef406a8e3f0fe603b43838d47197a2c141648db717be0fac02997f70d0609e43c9846d0ade166213ccbdf1a2204d409390b72f1a10541e890c480a72f7c90d827d0f260a0c23682790a621bfc02940ed81da1fcc9de8cbc81db18ec9de870501aa0cec3f983d7191e1c1c9cd86811a7623ac227844101da4b1213ecd11024e42a4ab294e70c3503563fc80d48383080c13e41338bde1e243d481330f760fc206ac7fb0e0e269ca3b95210e06001c68780d517ba1e242bb8cbb0bf207049de92f707fa0974301878d0ab61c6c6a2851f0946160418e88cc83832f743c483eb0e0e269c62182e3052a07042ad42958c0657c432382950c361d1c0bd817f1c6d15de38389a72a422f74a3b8d0f27c618246738745277a071c621857128da19922b8c2e307d6147c2f781692a6620dc31540d58ff603522adc70715021992103c2070b3d155e91f84e7247914a60e187f70d71024e29480932de660ac200447b81ba5be42ed409381260fbc2ff960f07ce0facc158b8a83db2f7c3f68bdc812749242ff93610c16581cbb3809b2df205ec049847b02fe17fc35f86ab029a07b42ab957132020eb40eb45578b621a1223dd6070bfe182c0bd96f926c21aacc15845902fe11ec0f687cd03ad024ea698385047a05fc04941a5a15e45f40d292528a6f581c38393610d66625435585ff0c3a05fc3e689a68a5317fcb0384f181f24fa430d443f8f2e267220dc55b077a0f2455043f185c60fc428f93170092147cc7740b187b21b84058895f10fd0f761e7817b06ad075633b81d52226066c7d043a59b22444cbe1917c83531a5c0d08710833f067c7b4911d035243ba0cfc3a51ef6067c7d543a5833606d48c241b1836206d47b0435785d238da195d11d1f5606b485b42a39f5249c40dd90b485330a8cacc82cf1066562214bc6b50d4a0a5c14c4311817a0c443aa42e1abde4f3438c42c3868a03bc575415781e6055a15acce507b908361b4813883e700e469d41c985d607ca085c1c9178e08345da810b2bfe2f32106c1c9178e042c5e6820d17961b5ca7181c9178e042c5e6820d17964e045de82bd1752146cc7183b70dae18245cf8e3f27960d14c4c8b82841b1fdc5e4420b877a0b120e7c60309e107263fd8bc882171fc45e440c5876a06141d640978c3e025c08d81c8812f0ba4033871f1b6a100c195815f009e0314615934307665e2419781c90a72585c38382fb0f6e16bc10583332e860b841a685570a52149c30e82ff0c26138c37b8e5f176e18ecb9a81fb2d1e073c0858097087a106c21183a5097e484a085c43d041a215408588bd200a0b041619000841b08348b39165097e458a085c84f10aa209c45e81110216017c28a9080806f04ec01b420b85d20cac033871f1b6a0d720e4c06708060ba438f80bd0f6e07241958db50ae107260ac85b90b061872033d50f02e60ba430f87b7017a18742c185772a1e03cc03380310392156415a8536839315dc30f82e90f6e02f430e85832a1e019c018825d26860aa40ac875506ae072408d820b0642657c30941c982b21f6408d96d480cf0ba412e93430f6e02f42c180f30066072425a806700a60d5c30941c985d2142412e934305521edc05e858313220564169804f07aa10fca1d85b532be0b1c3a286133142072436d85248aef0ba419585090c3e15c6b7e835c8aab1f5c1ae452583f631fa194c2451bb108ce11b8233065114261208d9e87030cac197823d06b9011e1bf8381009d00de023803723dd141616a977889fb1494a6b87bf07ed13c648988ff0b6e))))) (q (q (q (ReplayFast.packedGroup 6 0x58c209883b0c0a05220b1d8dd007e187c03c812b1c7e002400085bb087e1ec436b82e12fa61be40474079807e187c004812b30e218741eb83b71c7e000cc6e800100fa01d482b860500f20614100813907de05240388421084602b41be806e82932fac13e8c7880f30024c6e80010b7601e4c65843e80f3637401f861d0012187c82b86050b12161c03a812b07ae38fc00085bb0f621cfc3e2814908fe009ca2780c300f20a3402e40798e7e187430f90570b12161c03c80750b76092420082110ae610fa0a4c0750b76063c4e586f9087d04ae01f861d0c3e0f5c00498dd00021b74a0f97fb02920614057812b20ae181406185890c3a187c82b858500f201f439f87370b76058c124840102da10fa124c2ad06ca0e120b1c449046a2d7c200805c8257002401f861f029202bc36e861d1c7e00042dd812b05b213dc0b1412b807e002430f98dd000216ec170843e807f0024c6e80010b76062c01f8a09087d00fe0c5800900060004095861730e200fc2fa80e0807f062c0c480090256185cc3880d907ae0edc71f98dd04f6000c00083ff084e080409c8beb1576274c0f5824d0bea318c01f889684031fc4001412b87ae0edc0048003000204ac1ff883b0c0a10ec3f88beb304a312a095c6150312062c0bf81cb1c7e002400198dd0002113c36b83d10fe204e4095820100ca5b0438f4201815a107c16b806e825701f4b2e8201059100266d58003b1ba00042dd812b08de0004c6e812b1c7e16ec16180ef186609345b383c500121474c419821049232bc27b8002825738fcc6e939b057a0f5c02981c318820f9c095446f87ae11aec71843e88af188c3bc8bc284fb2aec62586cf0de209f2227c5bb087f144c02984e4849303bc124412b96e62c0469b975518810006000812b07ae638c54c412bb1ba38fc00082b5087e29540008e3f31ba04acc7183b7057a0f7c15a844f02722b9c13b99850b41113e0008e3f31ba0ad43f8843f96c22bac6148d2707ce5d52095c2b50a2604aa170c6d708dd09de13b8c6e82572d845758c290256348a13bc13915ce345c3908c24800309dc36b8001314a018630e831504ce1f62000c27700c2000213ad18308464832030c5ff00c220ec36b82bd04ea38fcc6e87b105c2187cc38905720ce593437c89cb082701c421080ac85c3638c15e86d731ba072c0bf81890316185468f86b32f460c5417093c7059302b41648f7907ea130c825830723bd0fd65638eea85930b2425f84c71d4e0c1c77342c9859213248ed8307208d0b267698f271d523c6c3d1966084ef144c00040ad815a3c0492d4275b1ba05d63f8813880c313a42894023a0ce187a000c00102ea0edcc9385e92c0e608c03084bb31ba38fcc61802304ea2bd43d882771a3e1acc25a97a305920b841fa8c3316ce32bc6828d3b0f5e0b7c52085a5123e20e21fac5e907ea2a3c5578ac915c2034458287af05be169448f974f15f90fd622085e909760fd4aab88fb118a10fc2098c450e4204e221fcc1d0e422d62209c51b0b4a47742a990670c2a04144e5818e87eb07ac5a08b59027235b428d85a5064a5d3c5b642c9ac0e608c363841300a60fd213bc00102ea0edcc9385e92c0e608c03098dd1c7e630c011827515ea1aac36186d70bb21464209862107ea09dc5478aaf15922b8416f87af05162a7c164935d15f90b2632f85e484ef1884b039823059210fc5958bff183a2084702827711e61a7c5f4961126ba2e2a21fc6210f5e1c841268b4116b21a4cc0e8b6d26ba2c5a209cc3316ce0d1469b8caf1a0a1ebc12683e7093e1bac34983871a6221b49ae954b02150fd65808c410e422dca124c0531a6d05d63e599090f9900060308e3f31ba630c011827502c205d40b8800131c60fd439a8591087d00060308e3f31ba630c0118275076e104c220817f02c212ec21f8aaf188a2cac3fd854103d631045c586d70df20b84c5b975d22b2116421180010492381221fc275089e2a3c0688b0507ce554c44193fd266a528421f444f8e4209346b6988d11064ff499a865d2b6e26ca21fd83f15f9104e0b8817502c2018471f98dd3186008c13a83f5868a34ec61998dd16ce0b7c4bd88811196220c1f387af15ea29041f981e107ea1cf428c85330f8e54b401986ad2ed234c21fac6d5049a1ebc9828caf093e604c698975d25d2163422b846b0bd24cc468240619c7e6374c61802300c230cc5b38c7d07ce222c36e84ab1a76347c0b0818507e628240298bd680c338fcc6e98c3004609d41fa8b3311161b742558d1f030a282403040238e964e6c3b68023114d0fd629c83f53186104c6478dc12eaa2fba209d8c311161b742558d1f030a282426f843925fe23f44348413188a04ac0e1441383d61fecc048c4087eb630c71f8abd155e1b74b0284ab07ce2c145708d1f0ef6146c0b085c731590f46c5b84552e520bb21ddc3ef0bea525a076d6070bfe03b421f43358bf617d419a43b99c7e2a421cfc75b0ebe2d8a15ac2b5057a014c68a42b59a2e0ad43f8810b2a4234621b4d77706d10e6e122835c810b02141fd436999e21fc467a433b8e46329c2fa8cbe85e3014c2944295ab821c7a13ec24d09461eacaf2838727a62524bf2427987ea05a41cf4277b03e5a246e141658ef6147cbfc804881ab14dc3018cdc80b306242b240538ff61fcc06a8e3f31ba) (ReplayFast.packedGroup 6 0x2fac36c887d2776361c5fd4011801217a43048011184a2fec1658beb11561a6455540118dea0ff4aad94e104ba237cbf98161076e09cc6528d1b15ce0044a44948a84e7383ca8b8ac515f22394251831c801357fc67c80091832556ca7093bd2fe605841db85e91c1e2b72004c51d2bfe0ccc3b18539071e65a43ba93b527c617a4630800884670b8caff87630e62337c30187450f1a4e5c1f18233118e09ccbf98adc84e757fc3988cdf0e8a1e3420e82338c060ccc2f1860f0c8e5d9c55a8c8118964e4c23b8d82846308c402981c3077a08cc2f785f9178230d45d1423380a60b4c3d981c304662e8c1648acf0c3a2e5c0e382c51a662f0449b97b3265a20d45f2423380a6070c1198bc10592337ca5b87450eea09cc5e842d38386178c2ef8b970e622f02139c9990ec6146c34682df05ca08cc5e09975172e1b44699849f126e2b4c139810a859317a4301860917822e8c2ef8233a8be1a4452342318ec608c400081ed27420a7a118c0010ada06a420081ed024e08cca668231087a075c3064233800207b4093840103521d8c28d856d083a178c3f6843d160a61ac6de4231800253341ec843d182a178c8674227800204e41138231041e1fdc58a4231800204e43fb8b28844f000409c87f71699016e267805a839308c41138c68824b0b9c421807d06fe08cc0e486e30faa5dcc1b387450f2a11d40e484590a1208cc03a82c9024a1afc359947e859307243748f4100fa0e0c2ec818105760b1c22a986704f90ae637a9753048665ba141c79119bd055e0c981970ee2055a10bc00115361fdc54e40d185064e0c2368605042d0316000841a80cf000472f86f90db222acba984d909ae5fec72982d305a21a2435d84a906820ad4aff828900ce00142f88369018a000415c87730bed0316aff80bd0b06187c0c58187038a0004abb87f10fee53fa033c6f92ea60b4c36c84d705a21a2415a82892bfe0d0472993bb09b219544558e5f01a21f0406282a500ce00041c28e5306d20b24bc682e107990b26164816f00a257bc0ef4067879e52c4033818106ad0b261d9818d03160b2481742e180020da414f851d000203141f185e90fda1fc40f687830a1605841d9951103160e14bbf861f0593162420740d180021be4ba982d10d120ad4aff83410bd219544558e5f01a20b0c14f80010fda1fc440781ed1886205cc1242c380020da215ac2c31cbe195436c84d7056a0d0425486bb0df25d4c168868905a6394cbfd93bb09b222ac309828905c20b221a0c4d90db22734bd285b711410b8637c86d90f820ff406242c98002184cba686f90012200c3bf82e10c3e539c1ae82c90fb60d0405e89d9023e1fdc2ef8cc8868300041f08a8d06a634b2170c0010316061ca69814d151a0d4c17042c38002397c32a86d909ae0ad425486f927765d34ba982d11ca65fec26c88ab05860d0430f818b2aca061ca6994e1029a09ac54681c514fe490491e857521590d0637c97530db2135c1618e5f05a21a249dd82c9054a1f6c51995c885c3155c7cf42c991be5722161ce5f0caa1be4ba982d10c261a22068c00101a22264ab983a70d32121a15ec0010fe2310a15ac6f92ea60b4434495210c2504262d7810884fb00044d3427b8002203a13bc7cf2f210926000812717c108463b4892e84030f9c1f582cb16f507ce1f5846283530fac1f783e7171505b6379804f0cfe0d020b1d8811a7105261f783e7188904aeb6586ab0e3901ae27e84d2807f06a483c8f7b037245f2000c001270238fc01f82bd00d60f7c095814915ce083ca908a94829304ac0009381007e0af403583df1af60f8c37a98e3076e1b5c9e598dd1c7e0ad40a4952115ad05262d097550cba4eec13b412b80024e0401f82bd00d60f7cc658737276a17a49f186d7279635ecaff98dd1c7e309460f8b2117ea2a94608837b0ef61b3c0f5851b0b4a1e9c192865d17d211c4152940080d701ac095803f0002632c39b93b50bd21b5c9e582bd31ba052413d87ad0dea57fca9082cb03e6058c6008b7f182614743be8621125d058e1bd81632a962efc0938873180a233cc3441638ef6042c5be8b7b0d9e07ac2d293bb0cba1e9a0a4c06b007e0004c658737276a17a49f186d7279635ec37a95ff057a63743d8813916362c745918b1f02922b0c2d28b19064a5d4c5f48eab18a501ae095803f0002632c39b93b50bd24f8c6bd83e331c60edcc6e82bd04f657fc126952102d2058c0a49883126a2cd4584869b00d5058e12692f1110221bc432888310b60b7c0b1810b288a107c2b5416385be14acaa5856b1a02083c66141498a3a147c5a1412b800200fc36b93cb057a637471f812b2a4229f2095c0011c7e0d14310803f31961cdc9f18d7b07c6638c1db98dd057a09ec36b93cb2bfe548456c814902562a8c5df83b8825704ac0b4839882932b7454d806b155504ae6548881110a171c403877b1596609455f403f80021c0c01f80011122014cc6e81c3073e38fc9c0952108c61df41f5812b02922c9460b89e1177e30b20a4c77d073e1ebc0a483f11a2a5d545ad414996a6641c67f412b95ca2aa456d87ad07e101e6b588dcf0d0d00fe22380008013327c6498bf3041e2e72001c7911691000600498dd000216ec23580030fe2637401f861f00f25934004812b30e218741eb83b71c7e000c000813907de)) (q (ReplayFast.packedGroup 6 0x70ca8f87370f661f8c2cb800311be07cc307804d024e52cc86687a3215d002e001951f2a421d1439b85610f661f8c2cb805311be002c01f92f5009b014c23181c303e6183c0938252807f070c03e84970c3e534c0f986a68017000ca8f952128ea52a43a287370ac21f8c3e988df152e1ecc2cb82350e8e180cbf9800b0896571c24b861f031205eca6a859f0d2a00fc153833717a22f045cb84cf0bc2362201fd5212a3e1cdc3f187b30b2e547c11a952104023302005c11905ad000ea9088df00060134208800b0b6a0eba005c7030006548446f804d08220b441ae97f30fc6539ca3a861500a6547c11a87470c0601746dc8409007e39bc0108055057e097c3a4817902262864196818504465734205800b03d20dca026c003011a548420195c70fa601dc06180292fe651d4be782a72906125424c97a52b321f8ca7386152a3e08d42e28405074a0804210800b009a2b8c5c9408d8fa65664a3a8615001a5214c9082d6801b1c0c46f871d176e1c7c11c808c8007237c3e987e3051e5484a7394750c2a014c23180030a7202ecacc81f30c1e049c86790c920fa3afc865847d01ae131c28b88b7001a224c7ed8991218d02ee00185b72a421f8ca73823f01760e2a11fc05308c6070c0f982570c1d000ea90805308c61f8ca7394750c2a547c11a86030fa6174c8338003047e10242ef8c090266331a11fd5990186520c20285e10a7e0adc11f4473848a534a15ac75305ee362c019427f98e60ad413f92d6886b489c853857524650f5e97b83cd87fa08d21dcc0070c2d0ab6239861684af0dd43cc42358fa61d143a397b1046a520c4f28256846b1e443c787472f624e4cc3b87d30f1a08d40188477310e05fc15643af8b6e0b5a156c385007e102c21091990799095eb7c9485055908d612e87030f1a4da415f823500a9025e1e7809684a7434c3cf90cc84931edc3028ace81db2fac3fb83b8812703b4049423b91c210ea0aac2dd3081043e124848681eb438c5fb90d881e3207c245898e800f061c0c4817b01e25dcc003899102aa044c08d85b92c52415c24c82530c8e1ecc05e84d90c2a03d4cc681fd276a1bd49cb84030e2e1d143c882a90db6155408783ff0476118479d87a10a6200245cb423b882a09cc11d87f707e1043e07080ad0596122420a80e119d6043c3d082570af233e428581690195095e6bc928a84a7575c17497612e8614920fed52105e103d632386bf00c210d4a5887c905e103c600389910c2a05540bd811b0b7258a424c862704fa01842eb4007831205ec4c8861502aa03c412b80f5023a157c2ac85b50d0a001c12981fd02f6556a129c7b7070a327417783ae83fb136421e84150159001e26c86150b3e368c0038107066a038421e40078b3e136400381fd04a602b4a9085a884a722bc1eb41fd8dea141207ac991005a045407a90570b7258a424c93d50b3e094c313800725ca07f414d81c30fee174a078c0f102f6264426c861502aa095ca90843d053e03842dd83350c59189e26c827d087a364c30680e084af5b14329845881e3014c0bd89910c2a03c412b86270642191c2004627870a11841a984690bde4a1c8938f11252e059c1fd4625898e1324940461b897e3c1a307c0530386176e3fb85da8c1b0a7c19d85f3111d182e98a969129065b2a303c49902be013a300cde11bf6067472d42e3887e0b8c23845fb936a10022fbc3193235179602e818522d1058e3da986102ae0c6c18885cf031d0006000816285e30004178429f80020a7a2edc001111107b600081ec8677000419d443d800210f2256c001095900860008020867f000419f424f8002093a2e9c0010d7108be000822e8443000411041078002041a0ebc00103ad172e000977e8b8f000459b45c3800227ca281c0010a0516f6000871a8b770004314442d800210b21d3c001074d14fe000853e8b57000464c45a78002200a096c0010259167e0008a8c8b3700044f54599800253fa2c8c0012a0d163600086448b170004ac34587800251022c2c0012891160e00094428aef00049bf4573800229922b7c00114d115ae0008d3c8ab7000453a455380022eea2a0c0011a7114de0008b028a6300046464529800232ea285c0011a1d13f60008c4289ef000460d44e980023492272c00119f5137e0008cf489af00045f044d380023512267c00117b912360008d50890f000468944818002311a23fc0011a9111d60008d0c88e300045ec446f800232da236c001197d11ae0008c90889f00046a7444780022c1a21fc001187d10ee0008d28884f00046904423800235021f0c00107c110760008b78883700045ab43f1800231321ebc00119110f460008b98877300045f643b58002320a1cfc00115d10e0e0008ade86ff000457d436f800231ea1b4c0011a050d960008cf086af00045d7434f8002332a1a0c00118190c76000877280c7018c8ff834f076a12d425b82e185ee00ca169d2932536131c78641418282430409d903e828305045c742c986de49f215ac48b091a1202139c0012aed092e00087f7187d08ce0308912841b125430b401182ba092a004c0090e62180c11993bd0419002600095ff0dea14e400485e30bbe08bc67c994f2ea64eec15a86090cba2e8465287511a361e3415588de8013002420e80090dea1ecc00893bd296e4e5c61282cb17d2) (q (ReplayFast.packedGroup 6 0x36dcbf996fd02c211fc0a8955f104605fc20e81e904be10f44d8800483d31e5c30e81e90c3d097e001829f0942123424385bb2c3223949fe98bd0ad5005600187f7002a5bf212bc1ed0fee135a129c4812aa2135a125c88f04f611b211ec56b088e07ac20e42398ef61e245cb42378bc209a211ac7f103d908563f8800c83fb279c159415d89aa5f4a07ac6250c3503be0b380f481cb0e0c55183c11509019627b8383077e106a02bc2f5056900de6f5925c803f015c01b801f00ca039434294f704f90396201827c80cb073402b8037003e18540ae86fb06fa09042d884950922001c9e3845103ea0a1411b4057803e057402b83d9278d015e02b8037067d015e00f84990df60914750829d0c0e0a5cb22868a806f00dc0019477000e1ecc00f861500ae090411e971f0fbe1cdc3a38745065e327202bc01f0c2a1a142da965d2b8e60b43c893b503f900de00f83d91cb9007e01b823d02ba03bc1c68319039a007c02b8685092a16d42d8815d039a0f5430a82c304fa0cfc3448d932f9e10f4b96802901c24f44007888f0a0611b2007c00f0bfa17e42f1848680af00dc11e8566806f00dc2d880650d0a091438f947704f900de072838505f6534c10f815d2b8e16e4bd08235073608540038615061e015cab28401038665c43a38745140612cc2ea824b006e1fdc213403782d200dc2f785da806f450c8a7906f1fea3b64069848b006d0396a90827d042a0d2c072833f08060d42072c61502ba039437d837d04824f1c1ea84952eba280c11bc4590c4d085630a815d000608e411b80e50df60df412082d92e524f1c1ea84950a020b9c50182150c4d08de0018237048a0cfa11bc23708061a1211cc15d2f4208d411bc00304f908d61cd871e83c70dbc1f883b50c6e14c20b3c9d1099212fc7624155824e1e24c63857e82a3035c2234095812a0af4240412182a208dcb6e40ef847a1ca200ac02f1a4e123400a85df046a33ca00ac3cf005e349c00a80ef1a7500561e7813907a62c1424694f5127e4ff400a86d3024255441fc816f030634ec0f58238824314e449e886f02722f7caa5800d18ce64f200ac48d07a62c1436983cf0272170c02a802f1a4e29c45368cbd0e4e24cc679823529ea24f449b886510de4e7c9d694eb0e561484291816102ce55445ef83eb02aa5634aa181e30242005211ac02f1a4e12342f08c8f047e09f2017c4b102ee09f4017857b191d00bec31982b02ee0c841db8953001a04e424685c309762f7c1c2978d05ba552c436880510c634cc1868cf3020a00bc11a818f2b12103a128d94b05ad08fe37c80672ea64eec11f80e50396081211fc6f900ce5d4c30f844b075d08e624685c31a7618e421c88b50ac616bcbc88444846b323c2468055046a2dbc11d42358a4e239c19081770bb218540c484b519421fe43ec81c2846705fc0bd82c8845b577430a8232844b5974a1080650443112430f421dab92271c30f89c109b108263ee8274840305dc03141f39c8e19246764103883e40ba06bc10301ae07ca0d8cad1090a0dec3278a82820707cc0d8810307ae07f2081c1b102061eccaff8ca9040218249f18209159e1dd41e68217189208842f083450ec265a2100c2010fee2b12100c1b100060f8c1eb82010fee2b42100c10300aa24cc34889430a1907ce3fb87ed160907a62c48444836351dc0d8800307c6040c02a83d70fee003455d8aab0bde0b120d8c1e907b6129c30495f927c606c430e998d0e6e001c32841e98006040c3fc85c90dea57fc15c93bb2ea619743fb800d158a28c457c878d113e1a1430f85b7009e038c75584dc8363182430b41038176035e38186e90c06191c448803125ca52dc326939308ee4b9410b87f7001a2b146c18af881771fdc573407b812e0f74a8840558fda015403d83c90fee0f5c58240b38c0a23ac116405580f60edcb7e807b01660154bb083dd012e09f2059c3d700f701ec1de80958fee1fb4622408d82360a4c1978f410db21bdcc4493c52b2602bc22581d9009e16dc135407b877a01ec16580ec80f730ec3fc83b7302e172202ac3c7060901369b3871e807f65fc0614021888606c4270400d801a54845dc8703007e008460c850b00060f8c0268c9f00aa002466481cf19f23dbc2f9820b156a5d4c15c806727760a9434489c70fb60c0202acd850a150136010850b007e4f8c3a293051ede361430495f9190e185c0308250807f142c02981c32a422ee40048cc9007e57e49f18609190e185c030873707721944bcd403f8a16014c0e1864719f2000c1f186f50042306464f85f304162ad4ba982b900ce4eec3448ba1138e1f6c155402187ae003668887ed0a15002e2e383de8007547c11a952100160bc4005800311be1f8c3e987b3001a0134010959927a20acc504802b0e2a1092010c00d00fa5484381804d0006187ca69807b00ee1f8c09a87b32fe6002ca8f82350e8a1d1ca3a860311be1f4c02a803f0d7e096c3a482250cce570406d8437006600840bf817b0966089c10082648043547c11a87450e8e5484a3a86030862040c08982010042368201fc07700fa0afc10e8031007e282425c8713084900fe05984d500cd0036001800d05a200fa02ac70311be00a412f8c70807f1a1430f400b80160134006803e809b548438188df0fa601dc03e80951cd500fea90805308c6) (ReplayFast.packedGroup 6 0x1f6c04d84491302021c69683c70b3d026e141818507720c141e982ff20e2279402540998c3a0a0c73781810006060c4ab809b096a3dbc3d98305120637cc17c80f332da0ee4b5086092d8e02640ac87db08f61214be782a5064604743b881570f92104c55a8db3089a049c5cb83d18fee0f42191ce8b0a72046c2ac855f193a167c0e48d2d084241ec8c6918b00e20c8a23dc15905b2039c27642838c06187418295f10e8a1d1c39b828307725594323817b02fe38dc6ce860300061ecc04381d7193a42b49829245037611ec7cf452b8a5614bc2a390d9227206b47e0452fa1ae3efc0d691368a573d0c7ee81ad1fd9144e4f1854b1fc63d1c0d68ff28a1742cc7d381ad2231132602a85a687fb1b3c31a438986ba0f846ac435d93fe284c0cb4229831e0a1cbe941fd8d5607f418a41c9839208a44b940839f8e020c8d843558eb2287201ac03501a6131cb6688191c710ae63c88336837f554412e81be851361b47b4426f851212d20efc35d278e17dc1c4864f06aa077a10ec471004b009415c8003055209bc285865d07c6144c3d982f107fa0a3424e84a92e9a0aac10e846987be03145568bf10b56103406b42ab8f1a0aaa206c169049a24d428f834f08171fdc00643539f56494c0d9911c83cb52a42b18ba7085653720dfc0f9125a533a0dec5e903ca06fc0de8f52835717a40d281ab0e750c7e26a8313a78a5fb430942bd9cce4fec7bc424780a60f1a118c7b5046216dc2da96cb0d66014c28242318ba2014c1c142278a4e1ed4189831f048e22d202ed599030201720b6c2f90a0205b20fbd0ad222206b47cf416783ee059c0d08fbd09923f120b3c16721c5085e3f88536839f0bc42068004821713e443c40878b9614bc085846900a6073c04341ed8da253ba085c0530b96102c29587ed0fee095c09c82bd172e142c32e810b07ae07b4a178471042d021e29883d70a7e014c298830514fe172c1c78227010e11a4c4a83530fee000c1f18009046114fe0f682268a63172c297c7ed2f1907b62958b0a82ab07b40aa40c381860552112c22502a908b6116815484a309440aa40a18142055211fc23f02a901460288154849309240aa404d809a0552046c08d02a9073e0e781548a4b17ec0aa4097812e0552291d93302a901ee03d815485070a0c0aa412b82560552004c00902a9001600281548a4325440aa416d82da0552289c73102a9019e033815485730ae40aa42998532055214ac29502a9018603081548a1f64c40aa429b8536055219cc33902a91416282815485db0bb40aa4025804a0552286c74902a90bfe17f81548a1765bc0aa4503b0ce0552280c88702a90436086815489ef364c0aa44e1ac8a055226ed3af02a9119e233815489735e6c0aa445f88be0552149c29302a912d626e8154896336c40aa44af8e260552242ca1702a911de2ce815488eb30ac0aa447191560552237d6ef02a9118e3ec8154889f657c0aa444b8a1e05520f7c1ef02a90c5618a8154851f0a3c0aa4445a6ca0552221c4af02a910feb91815485af0b5c0aa42d585aa0552201c40302a910debbc81548863397c0aa421384260552213c9b102a9108ec588154883714bc0aa4411ac6a05521f8d92b02a90f7632a815487b7338c0aa43d5afe205521e9d75302a90f3661a815487931a240aa43c7afe605521e0d91702a90efecc08154877b199c0aa43b9abfe05521dad94f02a90ebe5048154874b5f540aa439daf4a05521cdd8b702a90e462bd8154871b62240aa438390ee05521bad3bb02a90dce419815486df217c0aa4351a7fe05521a5d42102a90cfea318154866f4ed40aa43358cfe055218cc67d02a90c3e38a8154861b1be40aa43078dee0552182c6f502a90c06379815485f31b6c0aa42f18db20552167c2cf02a90b46168815485c71c740aa42e18e2e055216cc71f02a90b261db832103ad0af61eb82d9057a57fc164835285b301542e542c980060f8c2e585ef058a0b2a0f6c1cb039a07b41988dca83db08141988668821f0a2c28f80550b96161c087817503da1d7c3b4800083db1fc40f6428b870a00341a987f10fee043e087823d211107b609c828b03d9030e9d28563047e2f3c06194db092e58d430f86170e3e633cb7c860b0552246c0e8800307c264dc30940c3979e00ac06142c785ea0b8202bc4f900ad098e0b98262857b014c0aac5c902a9082e1f3820a856f0efc39042938dee140212dc25b05250a3e253828e856b1f4419a4245848a181a159c4b5058d0a760218be6852f1b44392428b85ba0a2a094c5dd02510a4e01498d6851f1b641c842118c420842142c05505f109f6299974e810f05a404383c105be1a44347839d128a5e2a13dc16100fd055613e947702aa11c42899521089d070e31098ae82ab0ccc289844f08c611d4093800307c6055455b843f05c6070c2e99315084e147c2f781692a6621b4335415580060f8c2318475024e11bc2fc827b0f1a0f340e1842305c6116c377837514be0554438879f120a606213dc46f08ea118c13d98a3084d09ee2fc800307c60f5c28f8127087e0b8c0b4953310da19ac0e142758eee1e04006426b8fd20032132cfa5216206848bf425f8f02154a0f4c9691a5a3cfc183899503423e2a01ccccd19fa00e4682405180a226d200ac00307ce0fbc1f5827d012a095c177801504a6)))) (q (q (ReplayFast.packedGroup 6 0x17c1d78017016a633c154802501020bb41fd9138802f14e44f18017001500961dc8003078e00d429c83af00be021401282ed2bda0aa4bd08fcf13c6002c7d487a504e5017e29c92d5002e4a5201ac5391e1e005c79740258a724a149608017899216941394011811206b48718ec907f64362005d0c3224a06b47d94009aa42008c0e581cd00be000c0088609055218543ed85e9038e0ee4bd09565078e0b4415282d708f2026c05283b703160f8417d80bd006a278c6bb8009004a002c2d688db11aa21ec4138111206a406400b8fe280171e7c3d19273040a0362004c9e300060f8c1dc8283060a1ecc29c808f075e2e841cd842f05561b0c3aa82db00161d8c3e1893d0fee0ee40068009309e2f42005c5390b4e002c2d2857d09f900d600183c705525e8416880a507c202f41db82830b0a0f8c1dc87b3006a14e41d78077174210bc155875505b602a4117809901fd02a629c8483018501de29c852b00ee15342a1800b01523fc201ac003078e0aa4bd082d1014a0f8405e82fb076e0b5c23c82a1054a0f8c1dc82830f66009407380350cba020c10284af0ac612742344035878e0ee4012847905065fac01a82810f420034079849b087203ac2b28519017613a4267857109f902ee1dc800d05061eec05d80ed172e04cc63740bb8596074c05d8bc1313e345a079ca9701d701dc1b24035afd60ee4012800307c60a0c3d9803508662a5c1ff83df03620b2c25e840c806b03ac07981011f963e4c74a8f5f027e00d2080c1ad1d8e07c486e40f39ee644f40f88ed481d7052c3d185ad11b6235443d8819104e044407996e701d63a6a079cf39002e3cca075c8d91176235440c80cd035a5b9c715851481cf142c06c820501ce445c7d281ad2161039e3868fe11bae235441381111d46405c01a8fe881b3158c05683fe814b2a24043859f03ed026e011805f00060f1c1dc95650c2a072c00897a105520a0c7b7817d1cde05fcbe78327010e167c9218ef9247640ac8568141247e03ac7cf405f8022008c0e583b900060a0c1828337296e0ae413387370e8e1d14bd0837508220aa416b82ad1b52185c0309629092a50ec02f817f1c6e021c2cf84ad248648ec556924480bf072c00182a92aca5e84010805f0316026c05284830912030e2ee800a8137026c076405f9c6e167c04384608023008c0e681cb060a004402f94a90ac64f8c17184b105b200ac38798cf1c35017e02f82d8815305a4165858c80ef120c1ff87f7045d017e01181cd03960044001805f0fb6185a02fc30507a6008c0e681cb2bda0044041865d0506017c1dc93e300ee5484239902f083e10540e2817f03161344037822f01331fdc2c6405faa42017a047c5130a55017e01181cb039a0c14008861705b2020c17186ad0c12017c2b180c30e1e401a041c3350632013a02fc30507a6185c17182d92bda11cc1dc95650cba0be430485e9052a017c55a808307fd017e1dc828305960a54ab2805f0b4e16ac041c1030869017e06b83550416643c3b74011860a0f4c1dc861500c20b8c16c8337296e5b5400887370e8a1944cad998d05fa386a011c61d0c12017c041818f2b32064400187db07720c143d9802306ea0b6414380e307c208a405e802b00525f3c30f82771be6047c0548f351ab615341ff85b512b20df4196402380be020c00183050f66023c21b802280ef0f7c25285aa80471ecc18280030c3a017c041808f0c12063cacc81910fb60ee41f080bd013201dc03a8073179e283c01184671e0a542c8148316813302f430f8277048a0c5a047c18f050e0c3c07189cb011e0a840ae80668107017c1dc977301060364073861f02b2126404c85b881cf017c1dc977301b2020c7038317083230840f940d98c3a000c1dc805f0c120a0cacc82a90326187c17f83e102b2100c08d85b88107000c04180a385520b62041c30506ea0ee4bb9805f0506047c041861f1322356c076809b013316d404c409b87fe08bc107952107a1026608c811b05aa167c1f081f2810710fc7038083083207ca041c3e106360c5a02fc61f05063dbc001861d0fb6182418287b30132026c0cb805f01b213640518b3b00e2020c46b40d99ede566c1b789968147017c04c861d0136065c1dc82831ede182473780030fb60c143d984d916762ad404182ff05c601341f080ed032e0edc0b0858507c602f43f0996d01ce0914488832d05b6256470d839907fe080c4408885041221bc403822f06921d740b28b90810727fc1f0830f017a265a02fc0990c3a026c0cb83b905063dbc30496c72d4239bc0b080030fb60c143d9837508c60b641c4835d05520a9417d80bd1d1637ccbe787e102f2020407987710a72040455a808300be048c06c8517117222dc4468819014638ac7608ecb1d8659f475b40d98582050c84040839d16398c06c82c1010609b428884f481b30364731866f0a2e22e445b882910222064088915101463a1c0d08e9882033a2c03880ef027a059c0d08d791c4e3a3474389a11d2d03ce06c80bd060a4ea41ba83b70506161400183e307721ecc3e483110eaa15a424781c905b603cc07f842100e103fe07683ff156a0db41cc851b0472220c440890512421d8c0f140f39d16398c13280ad0cde4f5a04dc0990c3a000c3ed82830f660614c68834701fe040405e86092b32000c0c283b92d42) (q (ReplayFast.packedGroup 6 0x88c4c88153012e24441f0859b31a23dbc1799807331226043a0828e812f025401285a7014e04b2038c6a90d620b8202ec05302be017420185b880bb014c0af801f2dae168c120850d08c6017425a807d0b721124003861d092a025c2fb82c30bd201c404a80b1053e128448491490bba23a400093d30eba0d6c0828451031e0f640b0803f068a03bc0d194c48163057c2dc8495089258a4120801f0f6a0acc0b1874503be0aec2ec405d80a609040af80e3009e0e7403e8495003e5b5c224805d031a06141578229004e02c202ec24101c6013cb96838b05ce118c1978181022602ec17c835105c21ac4098828d00b902ee03e9589016304c46ad40a980a6106cb548066814b0c1cac4994308ed026e27e83650a5260942744099898e01f2047c79700c202f40ed94af016227bc0898a2880b3185402c408b8aee11b424385eb0475021620e875f09020b7c0838dae810717a400785ba80fb020c03e803508d5020e21e87f9000d01f63e8843c80d7021402a805700be0f140ba405780aa10741e28446809b562c2cf96fd070a021c026805700d64fa49c982072ad65662035c59f04ba01ac1d682b10552014c03e808304c10226acc83732b11020eaf782d880fb167c12e806b075a562c04296fd070a021c0268057055205bc0b982c900a2562403e82c9010e0e1404280cf010645ac76e827102a217d4543839e8107105cbdd406b8b3e562cb7e8385010e013402b81730ea60ea417a82c70356014c0359185034a068c85b406b8b3e562c04296fd070a021c026805702de05cc164825d00d601f60cb861f03fa22542d7855d0216184a035d72f2b32562427c84d51b15015eb7e93d52f7206440c983f72b325624063808b00ae0662026c59f00fa5ee4154806b01ba0132035c59f2b3256240298426809b167cb7e808527aa0bdc3a3873f2bae065402981cb023a533c1648583010e0e142cf8051009a0b64041829f087a02b42ae806b021d01f6b7c812f02f605f40e582c901ba071c2cf96fd010e0e1412e80b5010a014c012829f04de10f4056807d0d0a036c24a82d905520a9c9ac814f274a1774161407d80a60cc421e84a102c201f416896b508aa0b64308993f2bde37342f4828b09ba0f8c181408587ae167a037d18324a2068c85a4063800e0bc418f403f8c3a5ab430f403dad960042018c6bd04b20954492402ba7265582014c5b704a1008e116801180620044190818930c6072c00780630c2a17fc30187b5058610f401186ab0d6607f41cd808907f204d2011c06303121ed42ec873d0e8a55440438385004500460078603058600a40c3800f0bfe5dcc018802b00ee18543018189007e00ac04a824b087a1ebc24f80110bc601bc25f84c7098a35947688f1d072a0e4c29d8545085a09d401e406f907e178c24f87af0a7615142a1842d226a398478d82750de20e541c984cd2bf50046077824b093e02543d7801125aa3ca495d914106f2132c2a484410a7a0212008c0ef0022023cc01401181de44e400881af1f822574154841900dd023e125849f012a1ebc26084c30a92110429e8ed7072e02160008395072610042d2845726ba162a01fc43d05a600fc89292951e1e0214942403f81ea150c9404029801e00c401586150052075c0e283c707c100a60e581cd001e00c40158077063a17fc3da80290b1e5bd45078135007e0d7c1ac852c80575e8c21785d8805300c403b800f0c2a180c04a843d0112633c0158028811314ac04784bf0a8615348274029801e180c03b8615087a092c01885ff0f6a07f4c679599078e07bc2ec802903a21b0c3a983b701261a140fd832d29a65d3c21984250cba02640448d791c464b242a192b08133127c6998e59126e0d143f68ad31a61022612585bd0fe2121c22d847e806305dc007817b0c2a180c044803102fe026416181c5078e075c0078603012a09cca4e802505ce04940fd832e8133003c044817b00ee18542ff860317420f1c22a817f006205f4418807d092e07ec04c81d72cba1a5421e800d02720ddc69784c700b502660bf8a8909660b9ca69408988a6003c0bd860305860aec00785cf00ee5be430a87b5005200b40bf81c503ae02f41758099029a0cbc7748e370fae07642038444801f003c030c1090111003e30b9767013602941b18053006a187403b84590052633cb6380610bae05f4125843d001e0b0a052c05300c2244a04dc0530c3a140c0be961a81330bac1ec82f903ea280c4af40939efe36d416c400f801e0382044c31d0125020620080d5000d01de02983cc80bf085c223403580a6001a012c23504ad001e1eb80068047062c1d08755085e005e81780d8801342d47d481ad2235001e0118009031205ec00b8007004a0a0ca9083c7006a046c1ef83ff018a624c1654035810e0e142cf9242804b0ee410e4007802e0ee410e80090046071c0c38017004a046c1dc8189000e2ad4a908087070a0f1c2cf8ef9098e48fa003c0090046071c0e581cd030e005c012811b0772001c0bd81892ee6000ca908087070a0f1c2cf846103ee42b49208609055215d416c923d01065702012c3b905060f7c1d783ff09060d3c1a085712a420d5a00bc0230012061c1418539002e0ebca9080a901da08bc10783d0802f14e401183b90012001c0bd8189030e5dcc0e580032a420f1c01a86170c12) (ReplayFast.packedGroup 6 0x25d4430886b2a95006600c80d5076e0c840894019802a03ac3c480cf01b21eb428f8210802b039c00d80e50032035428f801501c6022c06782df0f5e1d7c01880e12fde238c01980dd09460122019c08b019e1d7c00d80e50ef6006406a851f002a038c3d782df00620384311884111e65fbc471807f00fa1284024403180a6022c067875f003603943bd801901aa147c00a80e305be1ebc01880ed0602084c10d84230cba0c640848621108223cca9b80d90d0a13840b685b70c3d006600c807701b90066029801501c6022c06782df003600c407684e301ce0244070830100325b2c0b0821b0846148418c8ba102120f746e4807d0d9a141408981652e8e00ca00cc053013e1e5410983010d5612dc25585d11466086400c8501022a1a14114812a813f1e5422c884912250246029808b019e042400d80e50c6e240447a98bd078e0362045c01b01ca0054071803101da024406e80e701720384045811901b2027c399897b014e220a04fc01b0106024406e80e50172038404f85a3020a039a045c09101ba006c07280b901c2027c2d180e701aa022c28f8105864a042205cc03101da046c04880bd0036027c2da8f0525d1027e01880ed0122006caed8ba1013e4ba4070409f8122037401880ed017a046c5d980d50036039c072801501c6027c053c9050c6e042204fc4a311ca0122048c0150122091c053409180a6006c072807701aa147c041803101da005407183e7010a01f4724824d078e0542042c053047d01fe02984312e96042421c92ff01b1006e01880ed0b5e64f400d4033819e038c06c81132995006e029801501c600c407680e700c216bcc9b80d50296033c0b483e7010a0fcc08281e10e72158c0b283830122043200ac053006203b4199838f0f6e006c4d480e7048e033c0b2837b006616bc0b396fd039e0c341fc825d02e6060c12d978703ca07fc0908015238d00ce01880ed0036091c06c81090d9e039c3db89a9019e0dec0b280570066280439687a70b4664f2019c65d0cc254ec070401b80a6006c06e895301aa03941c7833302ce0c346db83f904ba05ccbc381c101c1006e00d8919019d006e029810901ce254c12380d901ca03541c78333027a059c0e7801b02c201f407084a1317a57dcb0c4031806201dc123812501c200c403f808301b2039406e803300fa041c08480b901c6618c04f40b988821d9c377845b0f0a188c36a851b093e1ebc1268ad32f9653b40e188f3119a22cc21482e50c724cd42c084f3016e079c33180b8824b00c403f87b50f2a049413e864e824b042406c809f819e00cc03e8031056e254c071407f80c200c2019c03100c2014c01884ab006624ec17894bf0a7201dcc7b8171299a140c0c0818502fa187c02e96970dc6068416480cf2bde07a2019c05300620bc429a85332ff6112c019403181ce049407280d50a3a14e4084831d026601fc03e809f00622464071403180a65cfc0b4815114560f6401881e10535027e084853901aa147409280e5063a04cc03f807d013e21d432e86612b6e038203fc05305ce1e5c1ed83af01b202bc0c6993d0c3e03740be818b00fe038c0539898831b014c17385b30b62011c0278093031a061c284804a8333014c17882130a021a14cb9804e824b014c29c856d0332025c09241a180a60efa0ccc0530ada035429c80e701060664092c12501e60ed2092c56d0a72049404180d500fa4524084419980a60c1c30f81cb039a0424a47807d094e0ef20cac78304bd06462f485f5001e13a20bcc14d0bba050208cd5dd0462003a053c055023100d601a80a6811700d40454085806a0212041c0350105015e01a805680bf00d402f4025806a00920a8c03502a105de01a8312805f00d40174167806a094a01cc0350071059601a823c82c700d412b415d806a183204ac0350129056e01a852482af00d411d4149806a0522000c0350001053e01a81a8829b00d414f414b806a0cea0a0c035058504fe01a824a827b00d42dd4133806a093a098c035036d04be01a8d6c825b00d43a74125806a10b2091c035074d047601a94c0823300d42cc4113806a1642088c0352939043e01a9776821700d435b4109806a15aa083c0350ab5040e01a8400820300d462240ff806a349a07ac0351a8d03ce01a861281df00d467e40ed806a137a075c03509ad039e01a848c81cb00d424340e3806a1202070c03508fd037601a846c81b300d422340d5806a10ea067c0350839031e01a8b04818700d457040bb806a3412058c03519e501961a6850e8043056c0bf8020800f019407283cb07862c7a001c00300ba014c05885b9000e054c06140b1860e1264248840308c60aa427f400780fa031405d85e900a6001c058807720ce16e40ac829f058632b42e68096818b014c29140c380a6001c18382f1094e0f4c29280670552113c14682a51b4a1d341b340bb8c3a02c682b86150d0a014c1494003a0ae014c001861505261a12001c61d0bd202c4029800300ee419c2d1829f0586147404b87630bbe10140b095170a46238c460854f0aa210e4082843100fa32b41db80ca8163419c0a996a102625dcc2dc8027092a1264029843105220d4204bc0530b46001c03b829f012e01f405380832291029e2a087f10ad5025e03b8053000e0a7c82b830700ba5d2c1ce83f107a6109c21885b90d0a))) (q (ReplayFast.packedGroup 6 0x493403c84bb098e00e477d402b80a6005c12e830d048e004c17d8087070a00141db83b126b2587c131804d02de1d1c1638445057e0144be98def00fa02b4215846e804f014c00b830d0026091c01382fb010e0e140028375005a097403e8039008a012402b8fa900b201bc1fb802b031e18146cc936a80b305fc0df911b035e42d202bc1b3034e446c0bf91828093131c0248fa50366069c88b817f22fd012602b917f033a068c88b80492161015e100817f2a9e062430a93a502f101160228e9100ae3b740bf81bf263e06bc75d4057833a068c7678ebb009305cc9c9936b0c0a1d0a022c1b3034e4c7476e4039ab1206140c581d4805b014c12e83b12c3e098c921923f02de014403e84c71df25624be98444802f014c00982fb010e0e1400284110115004e02980050822004c17d806a8027014c00280a300a6001417d8385010e009c01c830d0bd201cc02b83a30f6e004c0e581890c2a062c1ba82d908c6027403e8017054a0b5c01e93cd066210e40aa83c108f20984012814d027e03cc2b68069008a01c40248179005a1d5c02c404986d6499a016c2dd0bc2170400a803529e623e41bf4013804e0bec0438385000a103c1fb89ad031e00b42b6859304fe0114009918321de3fecb4a9180808b3ea40368f68805b014c09a813700c661f2009c2fb070a021c0648027135a0fdc00280450336446c88b911f1fd25d1488c8013005a03a4b52821f045607e487f4013935a44641fb8fe91ce204dc88a856d09ce3654009804880e73e7c888810327aa07dc0cd82f7299e45ea01cc053061a04740819243247e0eac0b780391f3e0334042818102fa40ac696917b2d5a4e4c9b58e71028649042b680730aae151c4f49070810b014c9218ef9098e01e61ba807c8073014c717830d055202241ea80991df1009e0298039004e0014051405780a6001417d841107c100e601382fb010e0e140028039001e040c12e80571f563ea47b485bf029901b679e96951f4d015e029819f00ae533c07d83b3031601c40da926924e249d4781806d0916374c27796ce80e3014c88d8ecf222e447c06984c701e25b9a02bc32b036a0a2201cc053004e0bec0438385000a0474123805702fa05ec07c82a308ca01c401c926924ea3c0c036848b1ba613bcb73407180a62f5400282fb1f4a3eb47488f531e7a122c06984c702760c2428b8f891172588c6c78f8e807303e40dd90b109d600e202bd0330c3100e60be80f905463aecace96e6804f014c00282d900ae0bec01c80272df21872013c2fb00ae00e4043838500a6037cacc944b27a212d401382d100fa02b4038833d041a1a12038c3f7299e063a01cc087070a00e4043838500e213c40de40719f56494c0dc81a7216e03e48c2405785f6021c1c2800500a60c1c1ba850d08c601c427b807d08be110c1988089015900e6007815d06a500be0028410800f014c05784b4800b001400a87f1000e197401a824700be1684a9b9417012a23cc0128db725de254c0a584d307de1bb2002c007027e014c3fb80010fda1974002807d08e208fc06380a90b420252002c7f7000200143f680550eca1974bfa8157005e02542d08038800b014c3fb87ed000e1974000800d00c203fc12380c70b4209a4a0b80950bc2058c002807c8073091c06b403781e6185a003c0070ada00dc03e800380a6015c05784a7060e02141de80031a9500de03b814d000e00dc3b285ef00aa53f201bc053000e005401b85ed0cba01e41f787f10072091c30f85370672134c2a0894d0dd900e60298007006e005432e856d0bda09e43f884fd07de01e41838499000616dc28285370a8254dc47992ef1b6e00e203cc0150fe2001c01b84cf177e150201cc6ed09a500de03b814c800f0bec0038079002a024403e8037032a154c03b84e5002a00e41a78083025100de029860505f6001c03c809100fa00541838385010e00e4351809f006e0314052409f802a1fc40c8409180a60bc42138085044a021c04885a680f3001c17d807900fa0e14043840b0123014c253974b02b60924045c59f029e0f8491c4079800e1b4403b814d0bc2102c068802505ba01dc0a687650fda01543fb87c301ea24f4311878714ee022c0a04007800e01e4302861d0c0a099a045d93f00f300343fb8078807364fc10a400780a60c1c32e808b000e0f4cc9f800d007201e63f88014807364fc006807d00ee00e43f480ef046e030a01cc3690fd202ea003c2fb000e014c1778077060e1974213834b062a01f401c80910c0a034418e807909f5024609e809e8073014c2138077012264f413580388123014c17783070122185419c84fb063a01e40014091b28e000a003c05301160c1c1e9834b062a01f403b865d05f602440038039056a027c2f3829d07be396467b409f869e0da44dc84e48123014c03b83070c0a0344059831d014a248c27d807905e617c4cb680c080f3124c3cb86a90b2a01e2045c053060e10da03fc0530806576c24b82d880af014c1c6404980a6117423e8d6a806702bc02984b509b212a4b54403180a60bc4c32817d03b9006e08b832c8033014c03d4015848e014c00a801900f6048a00cc01901ca042402b8053002a03ac073877d019e0dc416e80d912ea2804430865d0cc221ac07083a504060d0c00a83eb01d5006600a80eb019e0364084801901ce) (q (ReplayFast.packedGroup 6 0x185caac81c70bd201f4079814d02aa128405a82a70552543407e80950716053c0b486a706060032004c0530006001c08d93a5179e004403f8093009d001e0298003023616d400480070016003c00f8247032e32b4ac497bd08ea0082007c053000600042da8009000e002c08d993729aa012c3a687470ea6256430a833102625ad425c810b16a1002e02982f12ff60284385400780a6002400185b50236000400882d500263a3c046800707162a22004c053000608fc02980030b6a004416b805300120c34171400980a601f40008003029a12841e7809507b20edc2da811b001214643a980930d0a18742f483e71c920a5c126805e8013014c0018315023602f42b4995b0662014c352807d07b20f3c00185b5023600047b78009015612e4ac48e7280130f3c001809507ce00040a683d9076e64dc085813f058a009a000c0530006004403b80610a4e005c00280bd023604642b48da90872002403e813f012a002c1db802701ae1fdc126830d05ae0b64095865d02c20004c46876107f9002e0298009001e000c00295dd0c2a046408d8cad1ab201d416c804b044e1142004c05300060014aee80bd0a4e046c6d482f12ff6140c01d8009015e002c1c040038006005400bd86300090056029800300c201dc00a8005028204fc04a87af07ce006408183c70036005c03e849f004e035c3f687f70da200a200dc053061a00c4011401980a6000c04a83e70282001400a800f00c201dc00880190046185417897fb0a0612ac11998cf03165bd4660401980a6000c04a83e700ee04fc0a08015001e01840088019048e006c03e850309565664b7a85e48037178c0134019800601848ce842124a2017430f401580aa00543f8824704e5005e02998630a0602bc1ee84ab05e21ed40088081051a0b9c186839107aa061419480da8007006c3f68019000a0b9c05e80170036000c03e8797090601540ab812d03da24dc4b187f70162040406583cf04f5006600c801a8007006c0018019800a05040a687ed0fee00640154003800a000c00b801b00aa023c06b86d302820534499813e8037006c03e80030296014c0018015002e00140a0814d0fe204fc05e801d12924de404d97c100f60ba41e78161061500760298003027e00543f883ef0dda541426980250602066401983748037014c00a83ef002e05040a687f10bea24242b9856f11ca238c40393fd116223044a786ed09a6034409f80350de205ac99a9501028e02dc283822b1215005e00b810f002e1fb40ab87f700aa006c03e80430bde003200bc01b00fa050400b814c8037014c0088003006e0e742dc401780a600543f8808304ea15bc2b983bb003a0002008cd4b0b66057c2db81590036005413a802d002201f40028a21028205343f8809502f2025c29483e90081004612380531a96057c00b8159000a24440d085b7002100b60298d4b02b216dc0af85b3002e003c01682f1034205dca66822312220012016c0770036352c0ac815f0b66005c03e8005027e28945108095076e0f64013401b9a9605642db815f02a616cc00b81cb005a003c3f6800502821fdc1738a251442006c080814907b2035c017807d0bc620b41048161055e047a017c05305e206841118176805b1fb40028d4b02be056451085b702ae1fdc058802b850a0402014cd33049a20b449f981302c24d7407a4027893e0f9c3d7801500be09d437889310daa09341c38948802f072c00b861e800b001409c81750fee005200bc0050b6e005c0ba812e802f072c2d9815302b2057c5108095004a0f94088800d0206049c6a640139d1e1a146ac400380a60bc419f83510006090c30283c88023088c033400b808e1b8a004c0530a0606149e0400780a60b9cc9b811b006e024c2db85b5009e001c05786bb08c613648058795138d00160298009000a0bec00584110b3d002e00483b72dfa004a004c053005e014c0048013000a0c341ba807d0022254c0058179002e0b62008c053000a0c341ba807d00120bec1f08011004e3564231861f002e05640bc97e701ed004602981cb000a0c341ba801305f60b6423180bf05ae00a4030800f007a0044b7b861502f6261c5d9402980a6002404a82fb07c200a409f8005061a0dd403e8179029a05742da85e10d2a00541f782cd0a6d00a60298005061a0dd403e800900260bec03b82d902f20534168993f0bc2005400b80bf0d0a002c2da83e1012a1a5413c800c802f014c014861e8013014c00b802d00260024005d2d12df9002600280090056002c17d83e10b3e4a8c92187a1279a475c00081eb02a21fb429b402d80260bec01680392aa2014c16783e10b3e3ecc892819b232100e601f8008805b002401f805305520b3c00982fb2aa218041f08299032500ae17d985480130bec0048027017e0882010c05300ca1112004c053000a0b64009800905520d82004c009004e0bec005802107c2167cbcb402188120fe4009400b80a60b3a004c053004e0014286802b00120084005400980a6009c015800508c6143430a83ed1cce002c0bf8189031600244f18f791d3e12d40a283f509b61c0401e80d3057a5bac271856d01e5002e029801305f6016c0bd818700160a6cb0e859e8057014c00282fb08224f32013c053002f001416c401380a6004c00b824705f6021c1c28005061a00ac016802724a2) (ReplayFast.packedGroup 1 0x500a600040018011326e046c0038bcf29be576c9d280091efe0814027850d0c3e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37392 : (runProg 6 (evenMask 217) (s37392,get4 s37392 0) p37392).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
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
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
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
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6605 := (m.poolC false [33, 39] [48] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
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
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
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
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h87 h96 h104 h110 h112 h114 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37392 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3323,Z7074,(R u1 Z4 1)⟩,⟨(R Z916 u114 114),Z4558,(R Z7593 u110 110),(R Z916 u114 114)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5542,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u112 Z2429 112),Z6358,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z175,Z3593,(R Z7196 u104 104),Z175⟩,⟨Z1107,Z5077,(R Z7742 u104 104),Z1107⟩,⟨(R u4 Z1828 4),(R Z5699 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2713 u114 114) u124 124),Z6682,(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩⟩,⟨⟨(R u65 Z431 65),Z3786,Z7320,(R u65 Z431 65)⟩,⟨Z1296,Z5189,Z1296,Z1296⟩,⟨(R Z2027 u104 104),(R (R Z5804 u114 114) u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u117 Z2846 117),(R Z6835 u110 110),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z683 78),Z4310,Z7439,(R u78 Z683 78)⟩,⟨Z1423,Z5423,Z1423,Z1423⟩,⟨Z2215,Z6054,Z2215,Z2215⟩,⟨(R u57 Z3011 57),Z6938,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3382,Z7111,(R u65 Z25 65)⟩,⟨(R u4 Z973 4),Z4614,(R Z7663 u110 110),(R u4 Z973 4)⟩,⟨(R u64 (R u32 Z1625 32) 64),Z5561,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6462,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z249 u14 14),Z3651,Z7230,(R Z249 u14 14)⟩,⟨(R u87 Z1157 87),Z5105,(R Z7763 u110 110),(R u87 Z1157 87)⟩,⟨(R u53 Z1879 53),Z5723,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2735 53),Z6736,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u15 Z499 15),Z3837,Z7353,(R u15 Z499 15)⟩,⟨Z1329,Z5332,Z1329,Z1329⟩,⟨(R u57 Z2100 57),Z5833,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z2911 u104 104) u128 128),Z6861,(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨(R u15 Z710 15),Z4366,Z7459,(R u15 Z710 15)⟩,⟨Z1474,Z5460,Z1474,Z1474⟩,⟨Z2241,Z6126,Z2241,Z2241⟩,⟨(R u64 Z3070 64),Z6983,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3483,(R Z7133 u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z4682 u114 114) u124 124),Z7692,(R u68 Z1013 68)⟩,⟨Z1729,Z5583,Z1729,Z1729⟩,⟨Z2621,(R Z6518 u110 110),Z2621,Z2621⟩⟩,⟨⟨(R u87 Z323 87),Z3710,Z7252,(R u87 Z323 87)⟩,⟨Z1182,(R Z5142 u114 114),(R Z7808 u110 110),Z1182⟩,⟨Z1936,Z5753,Z1936,Z1936⟩,⟨(R u117 Z2752 117),Z6756,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3878,(R (R Z7384 u104 104) u110 110),(R u4 Z555 4)⟩,⟨Z1362,Z5372,Z1362,Z1362⟩,⟨Z2143,Z5864,Z2143,Z2143⟩,⟨(R u121 Z2935 121),Z6892,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u15 Z728 15),Z4418,Z7504,(R u15 Z728 15)⟩,⟨Z1507,(R Z5485 u124 124),Z1507,Z1507⟩,⟨Z2302,Z6202,Z2302,Z2302⟩,⟨(R u64 Z3174 64),(R Z7012 u110 110),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3563,Z7177,(R u4 Z158 4)⟩,⟨(R u117 Z1067 117),Z4719,(R Z7714 u110 110),(R u117 Z1067 117)⟩,⟨Z1790,(R Z5674 u114 114),Z1790,Z1790⟩,⟨Z2668,(R Z6605 u104 104),Z2668,Z2668⟩⟩,⟨⟨(R u68 Z371 68),Z3735,Z7275,(R u68 Z371 68)⟩,⟨(R u57 Z1244 57),Z5164,Z7846,(R u57 Z1244 57)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z5778 u114 114),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u117 Z2789 117),(R Z6787 u104 104),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z599,Z4185,Z7414,Z599⟩,⟨Z1388,Z5396,Z1388,Z1388⟩,⟨(R Z2183 u110 110),Z5990,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z2951 57),(R Z6913 u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z864,Z4518,Z7543,Z864⟩,⟨(R Z1548 u96 96),Z5508,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2356,(R Z6280 u110 110),Z2356,Z2356⟩,⟨(R Z3259 u128 128),Z7048,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3339,Z7083,(R u1 Z9 1)⟩,⟨Z941,Z4586,Z7634,Z941⟩,⟨(R u32 Z1612 32),Z5547,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u112 Z2435 112),(R Z6378 u104 104),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R u1 Z186 1),Z3613,Z7204,(R u1 Z186 1)⟩,⟨Z1117,(R Z5082 u114 114),Z7746,Z1117⟩,⟨(R u4 Z1836 4),Z5703,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2717 u124 124),Z6714,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨Z456,Z3795,(R Z7337 u104 104),Z456⟩,⟨Z1305,Z5316,Z1305,Z1305⟩,⟨Z2033,Z5809,Z2033,Z2033⟩,⟨Z2865,Z6841,Z2865,Z2865⟩⟩,⟨⟨(R u78 Z690 78),Z4316,Z7444,(R u78 Z690 78)⟩,⟨(R Z1444 u124 124),Z5429,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2222,Z6074,Z2222,Z2222⟩,⟨(R u57 Z3015 57),Z6948,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3415,Z7116,(R u65 Z29 65)⟩,⟨(R u4 Z984 4),Z4620,Z7671,(R u4 Z984 4)⟩,⟨Z1680,Z5565,Z1680,Z1680⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6493,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u78 Z262 78),Z3677,Z7235,(R u78 Z262 78)⟩,⟨(R u87 Z1163 87),Z5111,(R Z7772 u110 110),(R u87 Z1163 87)⟩,⟨(R u117 Z1903 117),Z5731,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2739 117),(R Z6742 u104 104),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z517,Z3854,Z7360,Z517⟩,⟨Z1336,Z5338,Z1336,Z1336⟩,⟨(R u121 Z2117 121),Z5837,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2920 57),(R (R Z6870 u104 104) u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u15 Z714 15),Z4382,Z7466,(R u15 Z714 15)⟩,⟨Z1485,(R Z5467 u114 114),Z1485,Z1485⟩,⟨(R Z2264 u48 48),Z6142,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6988 u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3493,Z7147,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1023,(R Z4692 u114 114),Z7697,Z1023⟩,⟨Z1743,Z5659,Z1743,Z1743⟩,⟨Z2635,Z6538,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z339 4),Z3718,Z7258,(R u4 Z339 4)⟩,⟨(R u32 Z1197 32),Z5147,(R (R Z7819 u104 104) u110 110),(R u32 Z1197 32)⟩,⟨Z1942,(R Z5758 u124 124),Z1942,Z1942⟩,⟨(R u53 Z2757 53),(R Z6760 u110 110),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3882,Z7389,(R u4 Z563 4)⟩,⟨Z1367,Z5377,Z1367,Z1367⟩,⟨Z2150,Z5868,Z2150,Z2150⟩,⟨(R u121 Z2939 121),Z6901,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4472,Z7514,(R u32 (R u15 Z766 15) 32)⟩,⟨(R u32 Z1515 32),(R (R Z5496 u114 114) u124 124),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2319,Z6226,Z2319,Z2319⟩,⟨(R Z3206 u128 128),(R Z7027 u110 110),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3570,(R Z7182 u104 104),(R u68 Z163 68)⟩,⟨Z1082,(R Z4723 u124 124),(R Z7720 u104 104),Z1082⟩,⟨Z1803,Z5679,Z1803,Z1803⟩,⟨Z2672,Z6618,Z2672,Z2672⟩⟩,⟨⟨Z387,Z3741,(R Z7287 u110 110),Z387⟩,⟨(R u121 Z1268 121),Z5170,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1985,Z5782,Z1985,Z1985⟩,⟨(R u53 Z2808 53),(R Z6800 u104 104),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u15 Z615 15),Z4254,Z7421,(R u15 Z615 15)⟩,⟨Z1392,(R Z5409 u124 124),Z1392,Z1392⟩,⟨(R Z2187 u110 110),Z6002,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u57 Z2955 57),Z6921,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z879,Z4536,(R Z7561 u110 110),Z879⟩,⟨(R u32 Z1557 32),Z5527,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2401,Z6302,Z2401,Z2401⟩,⟨(R u64 Z3265 64),Z7057,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3353,(R Z7089 u104 104),(R u1 Z15 1)⟩,⟨(R u87 Z948 87),Z4592,Z7641,(R u87 Z948 87)⟩,⟨(R u32 Z1617 32),Z5551,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2444,Z6410,Z2444,Z2444⟩⟩,⟨⟨(R u65 Z208 65),Z3629,Z7216,(R u65 Z208 65)⟩,⟨Z1122,Z5088,Z7751,Z1122⟩,⟨(R u68 Z1853 68),Z5707,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2725 53),Z6720,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z466 u14 14),Z3803,Z7343,(R Z466 u14 14)⟩,⟨Z1315,Z5323,Z1315,Z1315⟩,⟨(R Z2052 u48 48),(R Z5815 u124 124),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u64 Z2879 64),Z6845,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4334,(R Z7449 u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1450,Z5446,Z1450,Z1450⟩,⟨Z2230,Z6090,Z2230,Z2230⟩,⟨(R u121 Z3038 121),Z6964,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3422,(R Z7122 u104 104),(R u65 Z33 65)⟩,⟨(R u4 Z990 4),Z4634,(R Z7676 u104 104),(R u4 Z990 4)⟩,⟨(R u65 Z1698 65),(R Z5575 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2573,Z6497,Z2573,Z2573⟩⟩,⟨⟨(R u78 Z274 78),Z3684,(R Z7242 u104 104),(R u78 Z274 78)⟩,⟨(R u87 Z1172 87),Z5127,(R Z7797 u104 104),(R u87 Z1172 87)⟩,⟨(R u117 Z1911 117),(R Z5744 u124 124),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2743 117),Z6746,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z541 u79 79),Z3861,Z7367,(R Z541 u79 79)⟩,⟨Z1340,(R Z5360 u124 124),Z1340,Z1340⟩,⟨(R u121 Z2125 121),(R Z5856 u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2927 57),(R Z6878 u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z718 15),Z4390,(R Z7477 u104 104),(R u15 Z718 15)⟩,⟨Z1497,Z5472,Z1497,Z1497⟩,⟨(R u112 Z2273 112),Z6170,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6995 u104 104),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3501,(R (R Z7159 u104 104) u110 110),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1043 53),Z4707,(R Z7701 u110 110),(R u53 Z1043 53)⟩,⟨(R Z1762 u114 114),Z5663,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2646,(R Z6554 u110 110),Z2646,Z2646⟩⟩,⟨⟨(R u4 Z346 4),Z3724,Z7262,(R u4 Z346 4)⟩,⟨(R u87 Z1215 87),(R Z5154 u124 124),(R Z7827 u110 110),(R u87 Z1215 87)⟩,⟨Z1949,Z5764,Z1949,Z1949⟩,⟨(R u53 Z2761 53),Z6771,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3886,Z7398,(R u68 Z580 68)⟩,⟨Z1374,Z5382,Z1374,Z1374⟩,⟨Z2159,(R Z5872 u124 124),Z2159,Z2159⟩,⟨(R u121 Z2943 121),Z6905,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4502 u124 124),Z7522,(R u1 Z814 1)⟩,⟨Z1533,(R Z5500 u124 124),Z1533,Z1533⟩,⟨Z2336,Z6246,Z2336,Z2336⟩,⟨Z3211,Z7037,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3577,Z7186,(R u68 Z167 68)⟩,⟨Z1090,(R Z4727 u124 124),(R Z7727 u110 110),Z1090⟩,⟨Z1814,Z5685,Z1814,Z1814⟩,⟨Z2679,(R Z6638 u110 110),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z415 65),Z3763,Z7297,(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),(R (R Z5180 u114 114) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2001,(R Z5786 u124 124),Z2001,Z2001⟩,⟨(R u53 Z2820 53),(R Z6823 u104 104),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 Z632 78),Z4274,Z7426,(R u78 Z632 78)⟩,⟨Z1398,Z5413,Z1398,Z1398⟩,⟨Z2195,Z6018,Z2195,Z2195⟩,⟨(R u121 Z2982 121),(R Z6926 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z891,(R Z4544 u124 124),(R Z7572 u104 104),Z891⟩,⟨(R u15 Z1565 15),Z5532,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2415,Z6318,Z2415,Z2415⟩,⟨(R u64 (R u32 Z3271 32) 64),Z7063,(R u64 (R u32 Z3271 32) 64),(R u64 (R u32 Z3271 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3373,(R Z7103 u110 110),(R u65 Z21 65)⟩,⟨Z958,Z4606,(R Z7654 u104 104),Z958⟩,⟨(R u64 (R u32 Z1621 32) 64),(R Z5556 u124 124),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R u112 (R (R Z2502 u104 104) u110 110) 112),Z6430,(R u112 (R (R Z2502 u104 104) u110 110) 112),(R u112 (R (R Z2502 u104 104) u110 110) 112)⟩⟩,⟨⟨(R u65 Z218 65),Z3641,(R Z7223 u110 110),(R u65 Z218 65)⟩,⟨Z1126,Z5098,(R Z7757 u104 104),Z1126⟩,⟨(R u68 Z1864 68),Z5715,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2729 53),Z6731,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z479 78),Z3823,Z7348,(R u78 Z479 78)⟩,⟨Z1325,Z5328,Z1325,Z1325⟩,⟨Z2083,(R Z5827 u114 114),Z2083,Z2083⟩,⟨(R Z2907 u128 128),Z6856,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4359 u124 124),Z7454,(R u15 Z706 15)⟩,⟨Z1470,Z5452,Z1470,Z1470⟩,⟨Z2237,Z6110,Z2237,Z2237⟩,⟨(R u64 Z3057 64),Z6977,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3465,Z7128,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1006 68),Z4646,Z7688,(R u68 Z1006 68)⟩,⟨Z1712,Z5579,Z1712,Z1712⟩,⟨Z2585,Z6506,Z2585,Z2585⟩⟩,⟨⟨(R u15 Z296 15),Z3691,Z7246,(R u15 Z296 15)⟩,⟨(R u87 Z1178 87),Z5133,(R Z7803 u104 104),(R u87 Z1178 87)⟩,⟨Z1919,Z5749,Z1919,Z1919⟩,⟨(R u117 Z2748 117),Z6752,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z546,Z3874,(R Z7373 u110 110),Z546⟩,⟨Z1348,(R Z5367 u114 114),Z1348,Z1348⟩,⟨Z2136,(R (R Z5860 u114 114) u124 124),Z2136,Z2136⟩,⟨(R u121 Z2931 121),Z6888,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4410 u124 124),(R Z7495 u104 104),(R u15 Z722 15)⟩,⟨(R u32 Z1501 32),(R Z5478 u124 124),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2292 u124 124),Z6189,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3158,(R Z7003 u104 104),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3530,(R Z7168 u110 110),(R u4 Z153 4)⟩,⟨(R u117 Z1059 117),(R Z4712 u124 124),Z7707,(R u117 Z1059 117)⟩,⟨Z1773,Z5668,Z1773,Z1773⟩,⟨Z2662,Z6582,Z2662,Z2662⟩⟩,⟨⟨(R u4 Z353 4),Z3729,(R Z7268 u110 110),(R u4 Z353 4)⟩,⟨(R Z1234 u96 96),(R Z5159 u114 114),(R (R Z7837 u104 104) u110 110),(R Z1234 u96 96)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z5774 u114 114),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u117 Z2782 117),Z6776,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4158,Z7403,(R u68 Z587 68)⟩,⟨Z1379,Z5389,Z1379,Z1379⟩,⟨Z2166,Z5966,Z2166,Z2166⟩,⟨(R u57 Z2947 57),Z6909,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4510,(R Z7533 u104 104),(R u65 Z843 65)⟩,⟨(R u78 Z1543 78),Z5504,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R Z2346 u110 110),Z6266,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3254,Z7043,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3585,Z7191,(R u68 Z171 68)⟩,⟨Z1101,Z4731,(R Z7735 u104 104),Z1101⟩,⟨Z1818,(R (R Z5695 u114 114) u124 124),Z1818,Z1818⟩,⟨Z2684,(R (R Z6658 u104 104) u110 110),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z424 65),Z3780,(R Z7303 u110 110),(R u65 Z424 65)⟩,⟨Z1282,(R Z5184 u124 124),Z1282,Z1282⟩,⟨Z2021,(R Z5793 u124 124),Z2021,Z2021⟩,⟨(R u117 (R u87 Z2836 87) 117),Z6829,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R Z651 u79 79),Z4300,Z7432,(R Z651 u79 79)⟩,⟨(R u32 Z1406 32),Z5417,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2207,Z6038,Z2207,Z2207⟩,⟨(R u57 Z3001 57),Z6934,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z911,Z4551,(R Z7584 u110 110),Z911⟩,⟨(R u87 Z1590 87),Z5537,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u15 Z2419 15),(R Z6334 u110 110),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R u64 (R u32 Z3279 32) 64),Z7070,(R u64 (R u32 Z3279 32) 64),(R u64 (R u32 Z3279 32) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3325,(R Z7076 u104 104),(R u1 Z6 1)⟩,⟨Z917,(R Z4566 u114 114),(R Z7599 u104 104),Z917⟩,⟨(R u32 Z1607 32),Z5543,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u112 Z2430 112),Z6362,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R u1 Z176 1),Z3594,(R Z7198 u110 110),(R u1 Z176 1)⟩,⟨Z1113,Z5078,Z7743,Z1113⟩,⟨(R u4 Z1831 4),Z5700,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R Z2714 u114 114) u124 124),(R Z6694 u110 110),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩⟩,⟨⟨Z436,Z3787,Z7332,Z436⟩,⟨Z1299,(R Z5190 u124 124),Z1299,Z1299⟩,⟨(R Z2028 u104 104),(R Z5805 u114 114),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u117 (R u87 Z2847 87) 117),Z6836,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u78 Z684 78),Z4311,(R Z7440 u110 110),(R u78 Z684 78)⟩,⟨(R Z1441 u96 96),(R Z5425 u114 114),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2216,Z6058,Z2216,Z2216⟩,⟨(R u57 Z3012 57),(R Z6940 u104 104),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3384,(R Z7112 u104 104),(R u65 Z26 65)⟩,⟨(R u4 Z976 4),Z4616,Z7665,(R u4 Z976 4)⟩,⟨(R u64 (R u32 Z1626 32) 64),Z5562,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6466,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z250 u14 14),Z3671,(R Z7232 u104 104),(R Z250 u14 14)⟩,⟨(R u87 Z1158 87),Z5106,(R Z7764 u110 110),(R u87 Z1158 87)⟩,⟨(R u53 Z1885 53),Z5724,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2736 53),Z6737,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u15 Z500 15),Z3839,(R Z7356 u104 104),(R u15 Z500 15)⟩,⟨Z1330,(R Z5334 u114 114),Z1330,Z1330⟩,⟨(R u57 Z2102 57),Z5834,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2917 57),Z6864,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z711 15),Z4367,Z7461,(R u15 Z711 15)⟩,⟨Z1475,(R Z5461 u124 124),Z1475,Z1475⟩,⟨Z2242,Z6130,Z2242,Z2242⟩,⟨(R u64 Z3071 64),Z6985,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3488,Z7135,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z4684 u114 114) u124 124),(R Z7693 u110 110),(R u68 Z1015 68)⟩,⟨Z1734,(R Z5584 u124 124),Z1734,Z1734⟩,⟨Z2622,Z6521,Z2622,Z2622⟩⟩,⟨⟨(R Z329 u79 79),Z3712,(R Z7253 u110 110),(R Z329 u79 79)⟩,⟨(R u32 Z1193 32),Z5143,(R Z7812 u110 110),(R u32 Z1193 32)⟩,⟨Z1937,(R Z5755 u114 114),Z1937,Z1937⟩,⟨Z2753,Z6757,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z557 4),Z3879,(R Z7385 u104 104),(R u4 Z557 4)⟩,⟨Z1363,Z5373,Z1363,Z1363⟩,⟨Z2147,Z5865,Z2147,Z2147⟩,⟨(R u121 Z2936 121),Z6893,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z729 15),Z4419,(R Z7506 u104 104),(R u15 Z729 15)⟩,⟨Z1509,Z5486,Z1509,Z1509⟩,⟨Z2308,Z6206,Z2308,Z2308⟩,⟨Z3183,(R Z7018 u110 110),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3564,Z7178,(R u68 Z160 68)⟩,⟨(R u117 Z1069 117),Z4720,Z7715,(R u117 Z1069 117)⟩,⟨Z1796,Z5676,Z1796,Z1796⟩,⟨Z2669,(R Z6606 u104 104),Z2669,Z2669⟩⟩,⟨⟨(R u68 Z372 68),Z3737,(R (R Z7279 u104 104) u110 110),(R u68 Z372 68)⟩,⟨(R u57 Z1248 57),(R Z5166 u114 114),(R Z7849 u110 110),(R u57 Z1248 57)⟩,⟨Z1977,Z5779,Z1977,Z1977⟩,⟨(R Z2805 u114 114),(R Z6789 u110 110),(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨(R u15 Z611 15),Z4186,Z7415,(R u15 Z611 15)⟩,⟨Z1389,(R Z5404 u114 114),Z1389,Z1389⟩,⟨(R Z2184 u110 110),Z5994,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u57 Z2952 57),Z6915,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z869,Z4520,(R (R Z7553 u104 104) u110 110),Z869⟩,⟨Z1553,Z5522,Z1553,Z1553⟩,⟨Z2365,Z6286,Z2365,Z2365⟩,⟨(R Z3260 u128 128),(R Z7049 u110 110),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3341,Z7084,(R u1 Z11 1)⟩,⟨(R Z942 u23 23),Z4587,(R Z7637 u104 104),(R Z942 u23 23)⟩,⟨(R u64 (R u32 Z1613 32) 64),(R Z5548 u124 124),(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨Z2438,(R Z6386 u110 110),Z2438,Z2438⟩⟩,⟨⟨(R u65 Z202 65),Z3619,Z7205,(R u65 Z202 65)⟩,⟨Z1118,(R Z5085 u124 124),(R Z7748 u104 104),Z1118⟩,⟨(R u4 Z1837 4),Z5704,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R Z2718 u114 114) u124 124),Z6716,(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩⟩,⟨⟨(R Z461 u14 14),Z3799,Z7338,(R Z461 u14 14)⟩,⟨Z1310,Z5317,Z1310,Z1310⟩,⟨Z2034,(R Z5811 u124 124),Z2034,Z2034⟩,⟨(R u64 Z2876 64),(R Z6842 u104 104),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u78 Z692 78),Z4324,Z7445,(R u78 Z692 78)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5430,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2223,(R Z6078 u104 104),Z2223,Z2223⟩,⟨Z3024,Z6949,Z3024,Z3024⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3417,Z7118,(R u65 Z30 65)⟩,⟨(R u4 Z986 4),(R Z4626 u114 114),(R Z7673 u104 104),(R u4 Z986 4)⟩,⟨(R u65 Z1689 65),(R Z5572 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6494,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u78 Z263 78),Z3680,Z7236,(R u78 Z263 78)⟩,⟨(R u87 Z1164 87),(R Z5112 u124 124),(R (R Z7783 u104 104) u110 110),(R u87 Z1164 87)⟩,⟨(R u117 Z1905 117),(R (R Z5740 u114 114) u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2740 117),Z6743,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z529,Z3856,Z7362,Z529⟩,⟨Z1337,Z5339,Z1337,Z1337⟩,⟨(R u121 Z2119 121),(R Z5853 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2921 57),(R Z6871 u104 104),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z715 15),Z4384,(R Z7470 u110 110),(R u15 Z715 15)⟩,⟨Z1487,Z5469,Z1487,Z1487⟩,⟨(R Z2267 u48 48),(R Z6146 u104 104),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6989,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3495,(R Z7148 u110 110),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1030 53),Z4696,Z7698,(R u53 Z1030 53)⟩,⟨Z1749,(R Z5660 u124 124),Z1749,Z1749⟩,⟨Z2636,Z6542,Z2636,Z2636⟩⟩,⟨⟨(R u4 Z340 4),Z3719,(R Z7259 u104 104),(R u4 Z340 4)⟩,⟨(R Z1205 u23 23),Z5148,(R Z7821 u104 104),(R Z1205 u23 23)⟩,⟨Z1943,Z5759,Z1943,Z1943⟩,⟨(R u53 Z2758 53),Z6762,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3883,(R Z7392 u110 110),(R u4 Z566 4)⟩,⟨Z1368,(R Z5379 u124 124),Z1368,Z1368⟩,⟨Z2151,(R Z5869 u124 124),Z2151,Z2151⟩,⟨(R u121 Z2940 121),Z6902,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z4480,(R Z7516 u104 104),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1518,(R Z5497 u114 114),Z1518,Z1518⟩,⟨Z2320,Z6234,Z2320,Z2320⟩,⟨(R (R Z3207 u110 110) u128 128),Z7029,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3572,Z7183,(R u68 Z164 68)⟩,⟨Z1084,(R Z4724 u124 124),(R Z7721 u104 104),Z1084⟩,⟨Z1805,(R Z5681 u114 114),Z1805,Z1805⟩,⟨Z2673,Z6622,Z2673,Z2673⟩⟩,⟨⟨(R u1 Z389 1),Z3746,(R Z7288 u110 110),(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),Z5171,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1986,(R Z5783 u124 124),Z1986,Z1986⟩,⟨(R u53 Z2809 53),(R Z6802 u110 110),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z618,Z4260,Z7423,Z618⟩,⟨Z1393,Z5410,Z1393,Z1393⟩,⟨(R Z2188 u110 110),(R Z6006 u104 104),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u57 Z2956 57),Z6922,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z882,Z4538,(R Z7562 u110 110),Z882⟩,⟨(R u32 (R u15 Z1559 15) 32),(R Z5529 u124 124),(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨Z2412,Z6306,Z2412,Z2412⟩,⟨(R u64 Z3266 64),Z7059,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3355,(R Z7091 u110 110),(R u1 Z16 1)⟩,⟨Z952,(R Z4598 u114 114),Z7644,Z952⟩,⟨(R u32 Z1618 32),(R Z5553 u114 114),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R Z2453 u79 79),Z6414,(R Z2453 u79 79),(R Z2453 u79 79)⟩⟩,⟨⟨(R u65 Z212 65),Z3633,Z7217,(R u65 Z212 65)⟩,⟨Z1123,Z5092,(R Z7754 u104 104),Z1123⟩,⟨(R u68 Z1854 68),Z5708,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2726 53),(R Z6725 u104 104),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z472 78),Z3806,Z7344,(R u78 Z472 78)⟩,⟨Z1316,(R Z5324 u124 124),Z1316,Z1316⟩,⟨Z2053,Z5816,Z2053,Z2053⟩,⟨Z2892,Z6846,Z2892,Z2892⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4336,Z7450,(R (R u78 Z702 78) u110 110)⟩,⟨Z1453,(R Z5448 u114 114),Z1453,Z1453⟩,⟨Z2233,Z6094,Z2233,Z2233⟩,⟨(R u121 Z3039 121),Z6966,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3424,Z7123,(R u65 Z34 65)⟩,⟨(R u68 Z999 68),(R Z4638 u124 124),(R Z7678 u110 110),(R u68 Z999 68)⟩,⟨(R u65 Z1700 65),(R Z5576 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2576,Z6498,Z2576,Z2576⟩⟩,⟨⟨Z277,Z3686,Z7243,Z277⟩,⟨(R u87 Z1175 87),Z5128,Z7798,(R u87 Z1175 87)⟩,⟨(R u117 Z1913 117),Z5745,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2744 117),Z6749,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z543,Z3866,Z7368,Z543⟩,⟨Z1341,Z5362,Z1341,Z1341⟩,⟨(R u121 Z2126 121),(R (R Z5857 u114 114) u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2928 57),Z6884,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z719 15),Z4392,Z7480,(R u15 Z719 15)⟩,⟨Z1498,Z5473,Z1498,Z1498⟩,⟨(R u112 Z2275 112),Z6174,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6997 u110 110),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3505,(R Z7161 u104 104),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z4709 u124 124),Z7702,(R u117 (R u87 Z1053 87) 117)⟩,⟨(R Z1763 u114 114),Z5664,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2658,Z6562,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z347 4),Z3725,Z7263,(R u4 Z347 4)⟩,⟨(R u87 Z1218 87),Z5155,Z7830,(R u87 Z1218 87)⟩,⟨Z1957,(R Z5765 u124 124),Z1957,Z1957⟩,⟨(R u53 Z2762 53),(R Z6773 u104 104),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z581 68),Z4134,Z7400,(R u68 Z581 68)⟩,⟨Z1375,Z5386,Z1375,Z1375⟩,⟨Z2160,Z5954,Z2160,Z2160⟩,⟨(R u121 Z2944 121),Z6906,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4503 u124 124),Z7523,(R u1 Z817 1)⟩,⟨(R u78 Z1534 78),Z5501,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2342 u110 110),Z6250,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u64 Z3216 64),Z7038,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3578,Z7188,(R u68 Z168 68)⟩,⟨Z1093,(R Z4728 u124 124),(R Z7728 u110 110),Z1093⟩,⟨Z1815,Z5686,Z1815,Z1815⟩,⟨Z2680,Z6642,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z418 65),Z3775,Z7298,(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),(R Z5181 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2003,(R Z5787 u124 124),Z2003,Z2003⟩,⟨(R u117 Z2833 117),Z6824,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z633 78),Z4276,(R Z7428 u104 104),(R u78 Z633 78)⟩,⟨(R u32 Z1400 32),Z5414,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2196,Z6022,Z2196,Z2196⟩,⟨(R (R Z2998 u114 114) u124 124),Z6927,(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩⟩,⟨⟨Z892,Z4546,Z7576,Z892⟩,⟨Z1566,Z5533,Z1566,Z1566⟩,⟨(R u15 Z2416 15),Z6322,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R u64 (R u32 Z3273 32) 64),(R Z7064 u110 110),(R u64 (R u32 Z3273 32) 64),(R u64 (R u32 Z3273 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3375,Z7107,(R u65 Z22 65)⟩,⟨(R u87 Z961 87),Z4608,Z7657,(R u87 Z961 87)⟩,⟨(R u64 (R u32 Z1622 32) 64),Z5557,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨(R (R u112 (R Z2503 u110 110) 112) u128 128),Z6442,(R (R u112 (R Z2503 u110 110) 112) u128 128),(R (R u112 (R Z2503 u110 110) 112) u128 128)⟩⟩,⟨⟨(R u65 Z219 65),Z3642,Z7227,(R u65 Z219 65)⟩,⟨Z1127,(R Z5099 u124 124),(R Z7759 u110 110),Z1127⟩,⟨(R Z1865 u104 104),Z5716,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u53 Z2731 53),Z6732,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z485 78),Z3830,(R Z7349 u110 110),(R u78 Z485 78)⟩,⟨Z1326,Z5329,Z1326,Z1326⟩,⟨(R u57 Z2086 57),(R Z5829 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2908 u104 104),(R Z6857 u104 104),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4360 u124 124),(R Z7455 u104 104),(R u15 Z707 15)⟩,⟨Z1471,Z5453,Z1471,Z1471⟩,⟨Z2238,Z6114,Z2238,Z2238⟩,⟨Z3060,(R Z6978 u110 110),Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3467,Z7129,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1008 68),Z4648,Z7689,(R u68 Z1008 68)⟩,⟨Z1718,Z5580,Z1718,Z1718⟩,⟨Z2613,(R Z6510 u104 104),Z2613,Z2613⟩⟩,⟨⟨(R Z304 u23 23),Z3692,Z7248,(R Z304 u23 23)⟩,⟨(R u87 Z1179 87),(R Z5135 u124 124),(R (R Z7804 u104 104) u110 110),(R u87 Z1179 87)⟩,⟨Z1924,(R Z5750 u124 124),Z1924,Z1924⟩,⟨(R u117 Z2749 117),Z6753,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3875,(R Z7377 u104 104),(R u4 Z548 4)⟩,⟨Z1349,Z5368,Z1349,Z1349⟩,⟨Z2137,(R (R Z5861 u114 114) u124 124),Z2137,Z2137⟩,⟨(R u121 Z2932 121),Z6889,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4412 u124 124),Z7499,(R u15 Z723 15)⟩,⟨(R u32 Z1502 32),Z5479,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2295,Z6194,Z2295,Z2295⟩,⟨(R u64 Z3170 64),(R Z7005 u110 110),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3531,Z7173,(R u4 Z154 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z4716,(R Z7708 u110 110),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1782,(R Z5669 u124 124),Z1782,Z1782⟩,⟨Z2665,(R Z6588 u110 110),Z2665,Z2665⟩⟩,⟨⟨(R u68 Z361 68),Z3730,(R Z7272 u104 104),(R u68 Z361 68)⟩,⟨Z1235,Z5161,(R (R Z7838 u104 104) u110 110),Z1235⟩,⟨(R Z1973 u104 104),(R Z5775 u114 114),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2783 117),Z6781,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z589 68),Z4176,(R Z7405 u104 104),(R u68 Z589 68)⟩,⟨Z1384,Z5393,Z1384,Z1384⟩,⟨Z2176,Z5970,Z2176,Z2176⟩,⟨(R u57 Z2948 57),Z6910,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4511,(R Z7540 u104 104),(R u65 Z845 65)⟩,⟨Z1544,Z5505,Z1544,Z1544⟩,⟨Z2347,(R Z6270 u104 104),Z2347,Z2347⟩,⟨Z3256,Z7044,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3586,Z7192,(R u68 Z172 68)⟩,⟨Z1103,Z4732,Z7736,Z1103⟩,⟨(R u4 Z1822 4),(R Z5696 u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2691,(R Z6662 u104 104),Z2691,Z2691⟩⟩,⟨⟨(R u65 Z427 65),Z3782,Z7304,(R u65 Z427 65)⟩,⟨Z1288,Z5185,Z1288,Z1288⟩,⟨(R Z2024 u104 104),Z5794,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u117 Z2843 117),Z6830,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4302 u124 124),Z7434,(R u78 Z679 78)⟩,⟨(R u32 Z1407 32),Z5419,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2210,Z6042,Z2210,Z2210⟩,⟨(R u57 Z3002 57),Z6935,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z913 u114 114),Z4552,Z7586,(R Z913 u114 114)⟩,⟨Z1592,(R Z5539 u124 124),Z1592,Z1592⟩,⟨(R u15 Z2420 15),(R Z6336 u110 110),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u64 (R u32 Z3282 32) 64),Z7071,(R u64 (R u32 Z3282 32) 64),(R u64 (R u32 Z3282 32) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3331,(R Z7078 u110 110),(R u1 Z7 1)⟩,⟨Z919,(R Z4578 u124 124),(R Z7601 u110 110),Z919⟩,⟨(R u32 Z1609 32),(R Z5545 u114 114),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u112 Z2432 112),Z6370,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R u1 Z180 1),Z3595,Z7199,(R u1 Z180 1)⟩,⟨Z1114,Z5079,(R Z7744 u110 110),Z1114⟩,⟨(R u4 Z1833 4),Z5701,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2715 u114 114),Z6702,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨Z440,Z3789,Z7334,Z440⟩,⟨Z1300,(R Z5191 u124 124),Z1300,Z1300⟩,⟨Z2029,(R Z5806 u114 114),Z2029,Z2029⟩,⟨(R u117 (R u87 Z2848 87) 117),Z6837,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u78 Z686 78),Z4312,Z7441,(R u78 Z686 78)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5427,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2220,Z6062,Z2220,Z2220⟩,⟨(R u57 Z3013 57),(R Z6942 u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3412,Z7113,(R u65 Z27 65)⟩,⟨(R u4 Z978 4),Z4618,(R Z7667 u104 104),(R u4 Z978 4)⟩,⟨(R u32 Z1627 32),(R Z5563 u124 124),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6470 u104 104),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z251,Z3674,Z7233,Z251⟩,⟨(R u87 Z1160 87),Z5107,Z7766,(R u87 Z1160 87)⟩,⟨(R u53 Z1891 53),(R Z5729 u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2737 117),Z6738,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u15 Z506 15),Z3840,(R Z7358 u110 110),(R u15 Z506 15)⟩,⟨Z1332,Z5336,Z1332,Z1332⟩,⟨(R u121 Z2112 121),(R Z5835 u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2918 57),(R Z6865 u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u15 Z712 15),Z4376,(R Z7462 u104 104),(R u15 Z712 15)⟩,⟨Z1476,Z5462,Z1476,Z1476⟩,⟨Z2245,Z6134,Z2245,Z2245⟩,⟨Z3072,(R Z6986 u104 104),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3489,Z7145,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4688 u114 114),Z7694,(R u68 Z1016 68)⟩,⟨Z1738,(R Z5585 u124 124),Z1738,Z1738⟩,⟨Z2623,Z6526,Z2623,Z2623⟩⟩,⟨⟨Z334,Z3713,Z7254,Z334⟩,⟨Z1195,(R Z5145 u124 124),Z7815,Z1195⟩,⟨Z1938,Z5756,Z1938,Z1938⟩,⟨(R u53 Z2754 53),(R Z6758 u104 104),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3880,(R Z7386 u104 104),(R u4 Z560 4)⟩,⟨Z1364,Z5374,Z1364,Z1364⟩,⟨Z2148,(R Z5866 u124 124),Z2148,Z2148⟩,⟨(R u121 Z2937 121),(R Z6895 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z731 15),Z4420,Z7510,(R u15 Z731 15)⟩,⟨(R u32 Z1511 32),Z5487,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2316,(R Z6210 u104 104),Z2316,Z2316⟩,⟨Z3202,(R (R Z7023 u104 104) u110 110),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3566,Z7179,(R u68 Z161 68)⟩,⟨Z1076,(R Z4721 u124 124),Z7716,Z1076⟩,⟨Z1797,(R Z5677 u124 124),Z1797,Z1797⟩,⟨Z2670,Z6610,Z2670,Z2670⟩⟩,⟨⟨(R u68 Z377 68),Z3738,(R Z7281 u104 104),(R u68 Z377 68)⟩,⟨(R u57 Z1253 57),Z5168,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z1982,(R Z5780 u124 124),Z1982,Z1982⟩,⟨Z2806,Z6791,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z613 15),Z4187,(R Z7417 u104 104),(R u15 Z613 15)⟩,⟨Z1390,(R (R Z5405 u114 114) u124 124),Z1390,Z1390⟩,⟨(R Z2185 u110 110),Z5997,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z2953 57),Z6917,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z873,Z4522,(R Z7554 u104 104),Z873⟩,⟨(R u32 Z1554 32),Z5523,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R Z2370 u14 14) u48 48),Z6294,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨(R Z3261 u128 128),Z7053,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3351,Z7085,(R u1 Z12 1)⟩,⟨(R Z943 u23 23),Z4588,(R Z7639 u110 110),(R Z943 u23 23)⟩,⟨(R u64 (R u32 Z1615 32) 64),Z5549,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2439,Z6394,Z2439,Z2439⟩⟩,⟨⟨(R u65 Z206 65),Z3620,(R Z7211 u110 110),(R u65 Z206 65)⟩,⟨Z1119,Z5086,Z7749,Z1119⟩,⟨(R u4 Z1838 4),(R Z5705 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2722 53),Z6717,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z462 u14 14),Z3800,(R Z7339 u110 110),(R Z462 u14 14)⟩,⟨Z1311,Z5318,Z1311,Z1311⟩,⟨Z2042,Z5812,Z2042,Z2042⟩,⟨(R u64 Z2877 64),Z6843,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u78 Z695 78),Z4326,Z7446,(R u78 Z695 78)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5444,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2224,Z6082,Z2224,Z2224⟩,⟨(R u121 Z3036 121),Z6957,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3418,Z7119,(R u65 Z31 65)⟩,⟨(R u4 Z987 4),Z4630,(R (R Z7674 u104 104) u110 110),(R u4 Z987 4)⟩,⟨(R u65 Z1692 65),(R Z5573 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6495,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u78 Z268 78),Z3682,Z7238,(R u78 Z268 78)⟩,⟨(R u87 Z1165 87),Z5113,(R Z7785 u104 104),(R u87 Z1165 87)⟩,⟨(R u117 Z1907 117),(R Z5741 u114 114),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2741 117),(R Z6744 u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z535,Z3858,(R Z7364 u104 104),Z535⟩,⟨Z1338,Z5353,Z1338,Z1338⟩,⟨(R u121 Z2121 121),(R (R Z5854 u114 114) u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2922 57),(R Z6872 u104 104),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z716 15),Z4386,Z7472,(R u15 Z716 15)⟩,⟨Z1495,(R Z5470 u124 124),Z1495,Z1495⟩,⟨(R Z2268 u48 48),Z6150,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6990,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3498,Z7149,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4700 u124 124),(R Z7699 u104 104),(R u53 Z1032 53)⟩,⟨Z1760,Z5661,Z1760,Z1760⟩,⟨Z2639,(R Z6546 u104 104),Z2639,Z2639⟩⟩,⟨⟨(R u4 Z341 4),Z3721,Z7260,(R u4 Z341 4)⟩,⟨(R u87 Z1209 87),Z5149,(R Z7823 u110 110),(R u87 Z1209 87)⟩,⟨Z1944,Z5760,Z1944,Z1944⟩,⟨(R u53 Z2759 53),Z6767,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3884,(R Z7393 u110 110),(R u68 Z574 68)⟩,⟨Z1372,Z5380,Z1372,Z1372⟩,⟨Z2154,(R Z5870 u124 124),Z2154,Z2154⟩,⟨(R u121 Z2941 121),Z6903,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z4482,(R Z7518 u110 110),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1531,(R Z5498 u114 114),Z1531,Z1531⟩,⟨Z2321,Z6238,Z2321,Z2321⟩,⟨(R (R Z3208 u110 110) u128 128),(R Z7031 u110 110),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3574,(R Z7184 u110 110),(R u68 Z165 68)⟩,⟨Z1087,(R Z4725 u124 124),(R Z7723 u110 110),Z1087⟩,⟨Z1808,Z5683,Z1808,Z1808⟩,⟨Z2677,(R Z6630 u104 104),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z392 1),Z3749,Z7295,(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),(R Z5178 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1995,Z5784,Z1995,Z1995⟩,⟨(R u53 Z2817 53),Z6804,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z619,Z4270,Z7424,Z619⟩,⟨Z1394,Z5411,Z1394,Z1394⟩,⟨Z2189,Z6010,Z2189,Z2189⟩,⟨(R u121 Z2978 121),Z6923,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z885,Z4540,Z7567,Z885⟩,⟨(R u32 Z1560 32),Z5530,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2413,Z6310,Z2413,Z2413⟩,⟨(R u64 (R u32 Z3268 32) 64),Z7060,(R u64 (R u32 Z3268 32) 64),(R u64 (R u32 Z3268 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3357,Z7093,(R u1 Z18 1)⟩,⟨(R u87 Z954 87),(R Z4600 u114 114),Z7649,(R u87 Z954 87)⟩,⟨(R u64 (R u32 Z1619 32) 64),Z5554,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R u112 Z2487 112),Z6418,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u65 Z213 65),Z3635,Z7220,(R u65 Z213 65)⟩,⟨Z1124,Z5094,(R (R Z7755 u104 104) u110 110),Z1124⟩,⟨(R u68 Z1859 68),Z5712,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2727 53),Z6726,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u78 Z473 78),Z3808,Z7346,(R u78 Z473 78)⟩,⟨Z1317,Z5325,Z1317,Z1317⟩,⟨(R Z2055 u48 48),(R Z5824 u114 114),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2898,Z6848,Z2898,Z2898⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4338,Z7451,(R (R u78 Z703 78) u110 110)⟩,⟨Z1455,Z5450,Z1455,Z1455⟩,⟨Z2235,Z6102,Z2235,Z2235⟩,⟨(R u121 Z3040 121),Z6969,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3460,(R Z7124 u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4640 u124 124),(R Z7683 u110 110),(R u68 Z1002 68)⟩,⟨(R u65 Z1703 65),Z5577,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2581,Z6502,Z2581,Z2581⟩⟩,⟨⟨Z281,Z3689,(R Z7244 u110 110),Z281⟩,⟨(R u87 Z1176 87),Z5129,(R Z7799 u110 110),(R u87 Z1176 87)⟩,⟨(R u117 Z1914 117),(R Z5747 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2745 117),Z6750,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z544 u79 79),Z3868,(R Z7371 u104 104),(R Z544 u79 79)⟩,⟨Z1346,Z5364,Z1346,Z1346⟩,⟨(R u121 Z2128 121),(R Z5858 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2929 57),Z6885,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4400 u114 114),(R Z7483 u110 110),(R u15 Z720 15)⟩,⟨Z1499,(R Z5475 u114 114),Z1499,Z1499⟩,⟨(R u112 Z2279 112),Z6178,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6999,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3506,(R Z7163 u110 110),(R u4 Z146 4)⟩,⟨(R u117 Z1056 117),(R Z4710 u124 124),Z7703,(R u117 Z1056 117)⟩,⟨(R Z1764 u114 114),(R Z5666 u114 114),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2660,Z6570,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z351 4),Z3726,(R Z7266 u104 104),(R u4 Z351 4)⟩,⟨Z1221,Z5156,(R (R Z7833 u104 104) u110 110),Z1221⟩,⟨Z1969,Z5766,Z1969,Z1969⟩,⟨(R u53 Z2763 53),Z6774,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z583 68),Z4150,Z7401,(R u68 Z583 68)⟩,⟨Z1376,(R Z5387 u124 124),Z1376,Z1376⟩,⟨Z2161,Z5958,Z2161,Z2161⟩,⟨(R u121 Z2945 121),Z6907,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z833,(R Z4504 u124 124),(R Z7525 u104 104),Z833⟩,⟨Z1535,Z5502,Z1535,Z1535⟩,⟨(R Z2344 u110 110),Z6254,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u64 Z3221 64),Z7041,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3579,Z7189,(R u68 Z169 68)⟩,⟨Z1098,Z4729,Z7730,Z1098⟩,⟨Z1816,(R Z5693 u114 114),Z1816,Z1816⟩,⟨Z2681,Z6646,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z421 65),Z3776,Z7299,(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),(R Z5182 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2014,Z5788,Z2014,Z2014⟩,⟨(R u117 Z2834 117),(R Z6825 u110 110),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 Z634 78),Z4282,(R Z7430 u110 110),(R u78 Z634 78)⟩,⟨(R u32 Z1401 32),(R Z5415 u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2198,Z6030,Z2198,Z2198⟩,⟨Z2999,(R Z6928 u110 110),Z2999,Z2999⟩⟩,⟨⟨Z895,Z4548,Z7578,Z895⟩,⟨(R u15 Z1569 15),Z5534,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u15 Z2417 15),(R Z6326 u104 104),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u64 Z3275 64),Z7065,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3376,Z7108,(R u65 Z23 65)⟩,⟨Z967,(R Z4610 u124 124),Z7658,Z967⟩,⟨(R u32 Z1623 32),Z5558,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R (R u112 (R (R Z2504 u104 104) u110 110) 112) u128 128),Z6450,(R (R u112 (R (R Z2504 u104 104) u110 110) 112) u128 128),(R (R u112 (R (R Z2504 u104 104) u110 110) 112) u128 128)⟩⟩,⟨⟨Z225,Z3645,Z7228,Z225⟩,⟨Z1128,Z5100,Z7760,Z1128⟩,⟨Z1871,Z5717,Z1871,Z1871⟩,⟨(R u53 Z2732 53),Z6733,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z490,Z3833,Z7350,Z490⟩,⟨Z1327,Z5330,Z1327,Z1327⟩,⟨(R u57 Z2089 57),Z5830,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2909 u104 104) u128 128),Z6858,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u15 Z708 15),Z4362,(R Z7457 u110 110),(R u15 Z708 15)⟩,⟨Z1472,Z5455,Z1472,Z1472⟩,⟨Z2239,Z6118,Z2239,Z2239⟩,⟨Z3061,Z6980,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3477,(R Z7131 u104 104),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4676 u114 114),Z7690,(R u68 Z1010 68)⟩,⟨Z1720,(R Z5581 u124 124),Z1720,Z1720⟩,⟨Z2618,Z6514,Z2618,Z2618⟩⟩,⟨⟨(R u87 Z310 87),Z3696,Z7250,(R u87 Z310 87)⟩,⟨(R u87 Z1180 87),Z5137,(R Z7805 u104 104),(R u87 Z1180 87)⟩,⟨Z1926,(R Z5751 u124 124),Z1926,Z1926⟩,⟨(R u117 Z2750 117),Z6754,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3876,Z7378,(R u4 Z551 4)⟩,⟨Z1358,(R Z5370 u124 124),Z1358,Z1358⟩,⟨Z2138,(R Z5862 u114 114),Z2138,Z2138⟩,⟨(R u121 Z2933 121),Z6890,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z724 15),Z4416,Z7501,(R u15 Z724 15)⟩,⟨(R u32 Z1504 32),(R Z5482 u114 114),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2296,Z6197,Z2296,Z2296⟩,⟨(R u64 Z3171 64),(R Z7010 u104 104),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3534,Z7174,(R u4 Z155 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z4717,Z7709,(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1787,Z5670,Z1787,Z1787⟩,⟨Z2666,Z6594,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z365 68),Z3732,Z7273,(R u68 Z365 68)⟩,⟨(R u57 Z1239 57),(R Z5162 u124 124),(R Z7840 u104 104),(R u57 Z1239 57)⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z5776 u114 114) u124 124),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u117 Z2787 117),Z6782,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4178 u124 124),Z7409,(R u68 Z590 68)⟩,⟨Z1386,(R Z5394 u124 124),Z1386,Z1386⟩,⟨Z2177,Z5982,Z2177,Z2177⟩,⟨(R u57 Z2949 57),(R Z6911 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4512,Z7541,(R u65 Z851 65)⟩,⟨(R u78 Z1545 78),(R Z5506 u124 124),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2353,Z6274,Z2353,Z2353⟩,⟨Z3257,Z7045,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3589,Z7193,(R u68 Z173 68)⟩,⟨Z1104,Z5073,(R Z7737 u110 110),Z1104⟩,⟨(R u4 Z1825 4),(R Z5697 u114 114),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2698,(R Z6666 u104 104),Z2698,Z2698⟩⟩,⟨⟨(R u65 Z428 65),Z3783,Z7305,(R u65 Z428 65)⟩,⟨Z1291,Z5186,Z1291,Z1291⟩,⟨(R Z2025 u104 104),Z5795,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u117 Z2844 117),Z6831,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z680 78),Z4308,Z7435,(R u78 Z680 78)⟩,⟨Z1418,Z5421,Z1418,Z1418⟩,⟨Z2212,Z6046,Z2212,Z2212⟩,⟨(R u57 Z3003 57),Z6936,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z914 u114 114),Z4554,Z7588,(R Z914 u114 114)⟩,⟨(R u87 Z1594 87),Z5540,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u15 Z2421 15),Z6342,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3317,Z7072,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3337,Z7080,(R u1 Z8 1)⟩,⟨(R Z938 u23 23),Z4585,Z7633,(R Z938 u23 23)⟩,⟨(R u32 Z1611 32),Z5546,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u112 Z2433 112),Z6374,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R u1 Z181 1),Z3596,Z7200,(R u1 Z181 1)⟩,⟨Z1116,Z5080,Z7745,Z1116⟩,⟨(R u4 Z1834 4),(R Z5702 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R Z2716 u114 114) u124 124),Z6713,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩⟩,⟨⟨Z450,Z3791,Z7335,Z450⟩,⟨Z1302,Z5192,Z1302,Z1302⟩,⟨Z2031,(R Z5808 u124 124),Z2031,Z2031⟩,⟨Z2859,Z6840,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z689 78),Z4314,Z7442,(R u78 Z689 78)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5428 u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2221,Z6070,Z2221,Z2221⟩,⟨(R u57 Z3014 57),Z6944,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3413,(R Z7114 u110 110),(R u65 Z28 65)⟩,⟨(R u4 Z980 4),Z4619,(R Z7669 u110 110),(R u4 Z980 4)⟩,⟨(R u1 Z1663 1),Z5564,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6486,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R Z254 u14 14),Z3675,(R Z7234 u110 110),(R Z254 u14 14)⟩,⟨(R u87 Z1161 87),(R Z5109 u114 114),(R Z7770 u104 104),(R u87 Z1161 87)⟩,⟨(R u117 Z1900 117),Z5730,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2738 117),Z6740,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u15 Z512 15),Z3841,Z7359,(R u15 Z512 15)⟩,⟨Z1335,(R Z5337 u124 124),Z1335,Z1335⟩,⟨(R u121 Z2115 121),(R Z5836 u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2919 57),(R Z6869 u104 104),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u15 Z713 15),Z4380,(R Z7464 u110 110),(R u15 Z713 15)⟩,⟨Z1481,Z5463,Z1481,Z1481⟩,⟨Z2246,Z6138,Z2246,Z2246⟩,⟨Z3076,Z6987,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3491,(R Z7146 u104 104),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1018,(R Z4690 u114 114),Z7695,Z1018⟩,⟨Z1739,Z5586,Z1739,Z1739⟩,⟨Z2634,Z6534,Z2634,Z2634⟩⟩,⟨⟨(R u4 Z335 4),Z3716,Z7257,(R u4 Z335 4)⟩,⟨(R u32 Z1196 32),Z5146,(R Z7818 u104 104),(R u32 Z1196 32)⟩,⟨Z1939,Z5757,Z1939,Z1939⟩,⟨(R u53 Z2756 53),Z6759,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3881,(R Z7388 u110 110),(R u4 Z561 4)⟩,⟨Z1366,(R Z5376 u114 114),Z1366,Z1366⟩,⟨Z2149,(R Z5867 u124 124),Z2149,Z2149⟩,⟨(R u121 Z2938 121),(R Z6897 u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z758,Z4470,Z7513,Z758⟩,⟨(R u32 Z1513 32),(R Z5495 u114 114),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2318,(R Z6218 u110 110),Z2318,Z2318⟩,⟨(R (R Z3205 u110 110) u128 128),(R Z7025 u104 104),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3568,Z7180,(R u68 Z162 68)⟩,⟨Z1079,(R Z4722 u124 124),(R (R Z7719 u104 104) u110 110),Z1079⟩,⟨Z1802,Z5678,Z1802,Z1802⟩,⟨Z2671,(R Z6614 u110 110),Z2671,Z2671⟩⟩,⟨⟨(R Z384 u104 104),Z3739,(R Z7283 u110 110),(R Z384 u104 104)⟩,⟨(R u121 Z1265 121),(R Z5169 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1984,Z5781,Z1984,Z1984⟩,⟨(R u53 Z2807 53),Z6798,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u15 Z614 15),Z4188,(R Z7419 u110 110),(R u15 Z614 15)⟩,⟨Z1391,(R Z5407 u114 114),Z1391,Z1391⟩,⟨Z2186,Z5998,Z2186,Z2186⟩,⟨(R u57 Z2954 57),Z6920,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z877,Z4524,(R Z7555 u104 104),Z877⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5524,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R (R Z2374 u14 14) u48 48),Z6298,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,⟨Z3263,Z7056,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3352,Z7086,(R u1 Z14 1)⟩,⟨(R u87 Z944 87),Z4590,Z7640,(R u87 Z944 87)⟩,⟨(R u64 (R u32 Z1616 32) 64),Z5550,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨Z2441,Z6402,Z2441,Z2441⟩⟩,⟨⟨(R u65 Z207 65),Z3621,Z7213,(R u65 Z207 65)⟩,⟨Z1120,Z5087,(R Z7750 u110 110),Z1120⟩,⟨(R u68 Z1848 68),(R Z5706 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2724 53),Z6719,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z465 u14 14),Z3801,Z7341,(R Z465 u14 14)⟩,⟨Z1313,Z5319,Z1313,Z1313⟩,⟨Z2046,(R Z5814 u124 124),Z2046,Z2046⟩,⟨Z2878,(R Z6844 u110 110),Z2878,Z2878⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4330,(R Z7447 u104 104),(R (R u78 Z700 78) u110 110)⟩,⟨Z1447,Z5445,Z1447,Z1447⟩,⟨Z2228,(R Z6086 u110 110),Z2228,Z2228⟩,⟨(R u121 Z3037 121),Z6960,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3420,Z7120,(R u65 Z32 65)⟩,⟨(R u4 Z989 4),Z4632,(R Z7675 u104 104),(R u4 Z989 4)⟩,⟨(R u65 Z1694 65),(R (R Z5574 u114 114) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2572,Z6496,Z2572,Z2572⟩⟩,⟨⟨(R u78 Z269 78),Z3683,Z7239,(R u78 Z269 78)⟩,⟨(R u87 Z1169 87),Z5114,Z7789,(R u87 Z1169 87)⟩,⟨(R u117 Z1909 117),(R Z5742 u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2742 117),Z6745,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z540 u79 79),Z3859,(R Z7366 u110 110),(R Z540 u79 79)⟩,⟨Z1339,Z5354,Z1339,Z1339⟩,⟨(R u121 Z2123 121),(R Z5855 u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2926 57),(R Z6874 u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 Z717 15),Z4388,(R (R Z7475 u104 104) u110 110),(R u15 Z717 15)⟩,⟨Z1496,Z5471,Z1496,Z1496⟩,⟨(R u112 Z2269 112),(R Z6154 u110 110),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6992,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3500,(R Z7158 u104 104),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1041 53),Z4704,Z7700,(R u53 Z1041 53)⟩,⟨(R Z1761 u114 114),Z5662,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2645,Z6550,Z2645,Z2645⟩⟩,⟨⟨(R u4 Z345 4),Z3722,(R Z7261 u110 110),(R u4 Z345 4)⟩,⟨(R u87 Z1212 87),(R Z5151 u114 114),Z7825,(R u87 Z1212 87)⟩,⟨Z1945,(R Z5762 u114 114),Z1945,Z1945⟩,⟨(R u53 Z2760 53),Z6768,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3885,Z7395,(R u68 Z577 68)⟩,⟨Z1373,Z5381,Z1373,Z1373⟩,⟨Z2157,Z5871,Z2157,Z2157⟩,⟨(R u121 Z2942 121),Z6904,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z811,Z4496,Z7520,Z811⟩,⟨(R u78 Z1532 78),Z5499,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2334,Z6242,Z2334,Z2334⟩,⟨(R Z3209 u110 110),(R Z7032 u110 110),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3575,Z7185,(R u68 Z166 68)⟩,⟨Z1088,(R Z4726 u124 124),Z7724,Z1088⟩,⟨Z1813,(R Z5684 u124 124),Z1813,Z1813⟩,⟨Z2678,Z6634,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z396 1),Z3756,Z7296,(R u1 Z396 1)⟩,⟨(R u121 Z1274 121),(R Z5179 u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1998,Z5785,Z1998,Z1998⟩,⟨(R u53 Z2818 53),Z6821,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z631 78),Z4272,Z7425,(R u78 Z631 78)⟩,⟨(R u32 Z1395 32),(R Z5412 u124 124),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2194,(R Z6014 u110 110),Z2194,Z2194⟩,⟨(R u121 Z2979 121),Z6924,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z888,(R Z4542 u124 124),Z7568,Z888⟩,⟨(R u32 (R u15 Z1563 15) 32),Z5531,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u15 Z2414 15),Z6314,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u64 Z3269 64),(R Z7062 u104 104),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3359,Z7096,(R u65 Z20 65)⟩,⟨(R u87 Z956 87),Z4602,Z7650,(R u87 Z956 87)⟩,⟨(R u32 Z1620 32),Z5555,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R (R u112 (R (R Z2501 u104 104) u110 110) 112) u128 128),(R Z6426 u104 104),(R (R u112 (R (R Z2501 u104 104) u110 110) 112) u128 128),(R (R u112 (R (R Z2501 u104 104) u110 110) 112) u128 128)⟩⟩,⟨⟨(R u65 Z214 65),Z3637,(R Z7221 u104 104),(R u65 Z214 65)⟩,⟨Z1125,(R Z5096 u114 114),(R Z7756 u104 104),Z1125⟩,⟨(R u68 Z1860 68),(R Z5714 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2728 53),Z6729,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z478 78),Z3809,(R Z7347 u104 104),(R u78 Z478 78)⟩,⟨Z1322,Z5326,Z1322,Z1322⟩,⟨(R Z2056 u48 48),(R (R Z5825 u114 114) u124 124),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R (R Z2906 u104 104) u128 128),(R Z6852 u110 110),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4358 u124 124),Z7453,(R (R u78 Z704 78) u110 110)⟩,⟨Z1469,(R Z5451 u124 124),Z1469,Z1469⟩,⟨Z2236,Z6106,Z2236,Z2236⟩,⟨(R u121 Z3041 121),(R Z6976 u104 104),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3462,Z7126,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1004 68),Z4644,Z7685,(R u68 Z1004 68)⟩,⟨Z1706,(R Z5578 u124 124),Z1706,Z1706⟩,⟨Z2582,Z6503,Z2582,Z2582⟩⟩,⟨⟨(R u15 Z290 15),Z3690,Z7245,(R u15 Z290 15)⟩,⟨(R u87 Z1177 87),Z5130,Z7801,(R u87 Z1177 87)⟩,⟨(R u117 Z1917 117),Z5748,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2747 117),Z6751,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z545 u79 79),Z3873,Z7372,(R Z545 u79 79)⟩,⟨Z1347,Z5365,Z1347,Z1347⟩,⟨Z2131,(R Z5859 u114 114),Z2131,Z2131⟩,⟨(R u121 Z2930 121),Z6886,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z721 15),Z4408,(R Z7484 u110 110),(R u15 Z721 15)⟩,⟨Z1500,Z5477,Z1500,Z1500⟩,⟨(R u112 Z2281 112),Z6186,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7001,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3527,(R Z7167 u110 110),(R u4 Z152 4)⟩,⟨(R u117 Z1058 117),(R Z4711 u124 124),(R Z7706 u104 104),(R u117 Z1058 117)⟩,⟨Z1765,Z5667,Z1765,Z1765⟩,⟨Z2661,(R Z6578 u104 104),Z2661,Z2661⟩⟩,⟨⟨(R u4 Z352 4),Z3727,Z7267,(R u4 Z352 4)⟩,⟨Z1224,Z5157,(R Z7835 u104 104),Z1224⟩,⟨(R (R Z1971 u104 104) u110 110),Z5767,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u117 Z2781 117),(R Z6775 u110 110),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z586 68),Z4156,Z7402,(R u68 Z586 68)⟩,⟨Z1378,Z5388,Z1378,Z1378⟩,⟨Z2164,Z5962,Z2164,Z2164⟩,⟨Z2946,Z6908,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z840 65),Z4509,(R Z7527 u110 110),(R u65 Z840 65)⟩,⟨(R u78 Z1536 78),(R Z5503 u124 124),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R Z2345 u110 110),Z6262,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3237,Z7042,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3581,Z7190,(R u68 Z170 68)⟩,⟨Z1100,Z4730,Z7733,Z1100⟩,⟨Z1817,(R Z5694 u114 114),Z1817,Z1817⟩,⟨Z2683,(R Z6654 u104 104),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z422 65),Z3778,(R Z7301 u104 104),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),Z5183,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2018,(R Z5790 u114 114),Z2018,Z2018⟩,⟨(R u117 Z2835 117),Z6827,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4290 u114 114),Z7431,(R u78 Z635 78)⟩,⟨(R u32 Z1405 32),(R Z5416 u124 124),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2206,Z6034,Z2206,Z2206⟩,⟨(R u57 Z3000 57),Z6930,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z901,Z4550,(R Z7582 u104 104),Z901⟩,⟨(R u15 Z1572 15),(R Z5536 u114 114),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2418,Z6330,Z2418,Z2418⟩,⟨(R u64 (R u32 Z3277 32) 64),Z7068,(R u64 (R u32 Z3277 32) 64),(R u64 (R u32 Z3277 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3380,Z7110,(R u65 Z24 65)⟩,⟨Z970,(R Z4612 u124 124),(R Z7661 u104 104),Z970⟩,⟨(R u64 (R u32 Z1624 32) 64),(R Z5560 u114 114),(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R (R u112 (R (R Z2506 u104 104) u110 110) 112) u128 128),Z6454,(R (R u112 (R (R Z2506 u104 104) u110 110) 112) u128 128),(R (R u112 (R (R Z2506 u104 104) u110 110) 112) u128 128)⟩⟩,⟨⟨Z228,Z3647,Z7229,Z228⟩,⟨(R u87 Z1156 87),Z5101,Z7761,(R u87 Z1156 87)⟩,⟨(R u53 Z1874 53),(R Z5722 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2734 53),Z6734,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨Z493,Z3835,Z7351,Z493⟩,⟨Z1328,Z5331,Z1328,Z1328⟩,⟨(R u57 Z2095 57),(R Z5832 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2910 u104 104) u128 128),Z6860,(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨(R u15 Z709 15),Z4364,Z7458,(R u15 Z709 15)⟩,⟨Z1473,(R Z5458 u114 114),Z1473,Z1473⟩,⟨Z2240,Z6122,Z2240,Z2240⟩,⟨(R u64 Z3069 64),Z6982,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3481,Z7132,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4680 u114 114),(R Z7691 u104 104),(R u68 Z1012 68)⟩,⟨Z1726,Z5582,Z1726,Z1726⟩,⟨Z2620,(R Z6517 u110 110),Z2620,Z2620⟩⟩,⟨⟨(R u87 Z317 87),Z3707,(R Z7251 u104 104),(R u87 Z317 87)⟩,⟨(R u87 Z1181 87),Z5139,(R Z7806 u104 104),(R u87 Z1181 87)⟩,⟨Z1935,Z5752,Z1935,Z1935⟩,⟨(R u117 Z2751 117),Z6755,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3877,Z7381,(R u4 Z554 4)⟩,⟨Z1359,Z5371,Z1359,Z1359⟩,⟨Z2141,(R Z5863 u124 124),Z2141,Z2141⟩,⟨(R u121 Z2934 121),Z6891,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z725 15),Z4417,Z7502,(R u15 Z725 15)⟩,⟨Z1505,Z5484,Z1505,Z1505⟩,⟨Z2299,Z6198,Z2299,Z2299⟩,⟨(R u64 Z3172 64),Z7011,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3550,Z7176,(R u4 Z156 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z4718,(R Z7712 u104 104),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1788,Z5671,Z1788,Z1788⟩,⟨Z2667,Z6602,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z366 68),Z3733,(R Z7274 u110 110),(R u68 Z366 68)⟩,⟨(R u57 Z1242 57),Z5163,(R Z7844 u110 110),(R u57 Z1242 57)⟩,⟨(R Z1975 u110 110),(R Z5777 u114 114),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2788 117),Z6785,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z592 68),Z4184,Z7412,(R u68 Z592 68)⟩,⟨Z1387,Z5395,Z1387,Z1387⟩,⟨Z2178,Z5986,Z2178,Z2178⟩,⟨(R u57 Z2950 57),Z6912,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z859,Z4514,(R Z7542 u110 110),Z859⟩,⟨(R u78 Z1546 78),(R Z5507 u124 124),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2354,(R Z6278 u110 110),Z2354,Z2354⟩,⟨(R Z3258 u128 128),(R Z7047 u104 104),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3591,Z7194,(R u68 Z174 68)⟩,⟨Z1105,Z5074,Z7738,Z1105⟩,⟨(R u4 Z1827 4),Z5698,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2699,(R Z6674 u110 110),Z2699,Z2699⟩⟩,⟨⟨(R u65 Z430 65),Z3784,Z7309,(R u65 Z430 65)⟩,⟨Z1294,(R Z5187 u124 124),Z1294,Z1294⟩,⟨(R Z2026 u104 104),(R Z5803 u114 114),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z6833 u104 104),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u78 Z681 78),Z4309,(R Z7438 u104 104),(R u78 Z681 78)⟩,⟨Z1422,Z5422,Z1422,Z1422⟩,⟨Z2214,Z6050,Z2214,Z2214⟩,⟨(R u57 Z3010 57),Z6937,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z915 u114 114),Z4556,Z7589,(R Z915 u114 114)⟩,⟨(R u87 Z1597 87),Z5541,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u112 Z2428 112),Z6350,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3321,Z7073,Z3321,Z3321⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37392 ok37392)
