import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s36958 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3195173) (lf 1022431477776384068) (lf 155659)) (node (lf 7046832169) (lf 1026932871938015239) (lf 7305631311597431685142) (lf 7046832169)) (node (lf 8707800064226900869260) (lf 1080990361923141678) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 57731273498665) (lf 1117010363385823316) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10403029131) (lf 3473755) (lf 7305631306099873546252) (lf 10403029131)) (node (lf 3691421747) (lf 125353386082394) (lf 7674701303260138422298) (lf 3691421747)) (node (lf 8855446076609906966672) (lf 9298276004821570879540) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16980517101) (lf 1117024657037197402) (lf 16980517101) (lf 16980517101))) (node (node (lf 98966046916740) (lf 963864887183458348) (lf 7231817309306648477710) (lf 98966046916740)) (node (lf 1531963) (lf 9297969755648862617644) (lf 8560118003799113007142) (lf 1531963)) (node (lf 136904298930329) (lf 918836584605384762) (lf 136904298930329) (lf 136904298930329)) (node (lf 2056403) (lf 1130525561790906382) (lf 2056403) (lf 2056403))) (node (node (lf 6375612431) (lf 837769595309211702) (lf 7969687075554907602964) (lf 6375612431)) (node (lf 1630279) (lf 1144013269854748718) (lf 1630279) (lf 1630279)) (node (lf 53332690018385) (lf 8855401037858544992332) (lf 53332690018385) (lf 53332690018385)) (node (lf 9187586568371679461560) (lf 1022421579755667488) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1597579) (lf 3244337) (lf 1130525566756962392) (lf 1597579)) (node (lf 11611234467) (lf 113258758094926) (lf 8191147084731138834454) (lf 11611234467)) (node (lf 122609573945547) (lf 837768492777685044) (lf 122609573945547) (lf 122609573945547)) (node (lf 136904835899561) (lf 1035953265466703956) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 918828891648401540) (lf 3359083) (lf 7674674273965792755724) (lf 918828891648401540)) (node (lf 11363716796102272647188) (lf 1080987064797626464) (lf 6494001599448057430048) (lf 11363716796102272647188)) (node (lf 5973385237) (lf 918834385582129206) (lf 5973385237) (lf 5973385237)) (node (lf 8523735119) (lf 9371981942711529554020) (lf 8523735119) (lf 8523735119))) (node (node (lf 3825410071) (lf 98965106622510) (lf 8560009904213916385294) (lf 3825410071)) (node (lf 1482925) (lf 9297996777246626889772) (lf 7674728341350577111096) (lf 1482925)) (node (lf 8389353549) (lf 1080966172667183162) (lf 8389353549) (lf 8389353549)) (node (lf 7852433461) (lf 1044959918052671508) (lf 7852433461) (lf 7852433461))) (node (node (lf 1318945) (lf 1035927978779656246) (lf 7305649324896429572116) (lf 1318945)) (node (lf 1646665) (lf 102260621656110) (lf 1646665) (lf 1646665)) (node (lf 123710025113761) (lf 9298185946023162839116) (lf 123710025113761) (lf 123710025113761)) (node (lf 2089087) (lf 1022424878559035428) (lf 2089087) (lf 2089087)))) (node (node (node (lf 319495) (lf 3359035) (lf 6124985642184786214924) (lf 319495)) (node (lf 97318390243469) (lf 123154228576340) (lf 8191291199919214952470) (lf 97318390243469)) (node (lf 8781650092566125297806) (lf 8855364995867386429492) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 909355) (lf 1080981565830021206) (lf 909355) (lf 909355))) (node (node (lf 3288604689) (lf 3252619) (lf 8560289126291302236172) (lf 3288604689)) (node (lf 101717107957911) (lf 1080990363466727526) (lf 8560145022098342395936) (lf 101717107957911)) (node (lf 122610110881943) (lf 1080963973643927606) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507192074417) (lf 666609717308719116) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14563942553) (lf 123154362794030) (lf 8191183109130111352846) (lf 14563942553)) (node (lf 17114325179) (lf 1080958476085788716) (lf 8560289163674697580624) (lf 17114325179)) (node (lf 69825498701915) (lf 8486511182484352008250) (lf 69825498701915) (lf 69825498701915)) (node (lf 7986798679) (lf 1022435872735952918) (lf 7986798679) (lf 7986798679))) (node (node (lf 1351717) (lf 963872583764852794) (lf 7231979442191768993812) (lf 1351717)) (node (lf 14564270277) (lf 1144026463994478638) (lf 14564270277) (lf 14564270277)) (node (lf 107598678076773038304280612) (lf 1135020364117213262) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 8523751521) (lf 1130525563401519142) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 1646727) (lf 3490127) (lf 7674521151578461880332) (lf 1646727)) (node (lf 91277957943850287122137102) (lf 139647037456468) (lf 6789140494130157486106) (lf 91277957943850287122137102)) (node (lf 132505178595533) (lf 1116991671688183860) (lf 132505178595533) (lf 132505178595533)) (node (lf 2056395) (lf 9298276023513268551766) (lf 2056395) (lf 2056395))) (node (node (lf 10134659219) (lf 100064484048903) (lf 6051207674188580175886) (lf 10134659219)) (node (lf 66524279136309) (lf 1135043454599921784) (lf 7010555471708161441828) (lf 66524279136309)) (node (lf 53332287348821) (lf 1144014369366687798) (lf 53332287348821) (lf 53332287348821)) (node (lf 974947) (lf 1130488178395004942) (lf 974947) (lf 974947))) (node (node (lf 270363) (lf 918833288956182580) (lf 5682272796012252938260) (lf 270363)) (node (lf 4765294659) (lf 8855446056262632734764) (lf 4765294659) (lf 4765294659)) (node (lf 8523604055) (lf 8412643151291691417676) (lf 8523604055) (lf 8523604055)) (node (lf 8121147449) (lf 1022425977399590938) (lf 8121147449) (lf 8121147449))) (node (node (lf 88859811084653856798556166) (lf 1135009369739460666) (lf 6125012669280108625942) (lf 88859811084653856798556166)) (node (lf 44535388921869) (lf 1008923970718318638) (lf 44535388921869) (lf 44535388921869)) (node (lf 108203214782563847118798886) (lf 9298167932724164952142) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227913) (lf 1022425979412856888) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548899) (lf 3211559) (lf 1044959921273897028) (lf 548899)) (node (lf 12416524455) (lf 1080976068271767559) (lf 8560009908611962896406) (lf 12416524455)) (node (lf 1695823) (lf 1144046255204073518) (lf 1695823) (lf 1695823)) (node (lf 66527500738601) (lf 125351037190228) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11476787339) (lf 3514795) (lf 8560009903114404757516) (lf 11476787339)) (node (lf 12550840499) (lf 131950455947354) (lf 7969885237237047148570) (lf 12550840499)) (node (lf 5839167571) (lf 7600896327959819272246) (lf 5839167571) (lf 5839167571)) (node (lf 15906676941) (lf 1144050653250650202) (lf 15906676941) (lf 15906676941))) (node (node (lf 84023517546404981246148614) (lf 1026915281966759980) (lf 8191048001141289992206) (lf 84023517546404981246148614)) (node (lf 11585104751532957843482) (lf 819749695819005996) (lf 8560145025396877279270) (lf 11585104751532957843482)) (node (lf 1117012018962432152) (lf 9298077849736501100602) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1728691) (lf 1130488178797658132) (lf 1728691) (lf 1728691))) (node (node (lf 6375563287) (lf 927841587856785462) (lf 6493974571253223391252) (lf 6375563287)) (node (lf 98531217821732469624815622) (lf 100061195714606) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332689952801) (lf 1008918473160212556) (lf 53332689952801) (lf 53332689952801)) (node (lf 1024123) (lf 1022431475360464928) (lf 1024123) (lf 1024123)))) (node (node (node (lf 7158066364012550996100) (lf 3424565) (lf 5682236762817187397644) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 1080977169192976462) (lf 7674674279463350894614) (lf 12550758539)) (node (lf 131406606508239) (lf 9371783757939645825076) (lf 131406606508239) (lf 131406606508239)) (node (lf 9150666052579048063144) (lf 1144039658134208596) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 79174434898054) (lf 3506539) (lf 7674701295563557027852) (lf 79174434898054)) (node (lf 12148056213) (lf 1135030260460388448) (lf 7010555469509138186272) (lf 12148056213)) (node (lf 52232775721031) (lf 8855355989767643299894) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114734831) (lf 9372063007504822370404) (lf 17114734831) (lf 17114734831))) (node (node (lf 5972893717) (lf 102263641554990) (lf 7231862345302922264590) (lf 5972893717)) (node (lf 1564735) (lf 7896125292435443646508) (lf 8191246185913173721150) (lf 1564735)) (node (lf 8389402709) (lf 963872580879171642) (lf 8389402709) (lf 8389402709)) (node (lf 16980549861) (lf 1022408384944848918) (lf 16980549861) (lf 16980549861))) (node (node (lf 6509830169) (lf 1135007169977434117) (lf 8560036929110215540756) (lf 6509830169)) (node (lf 7047028807) (lf 1135009369000722478) (lf 7047028807) (lf 7047028807)) (node (lf 123709957996704) (lf 9371981929517390020684) (lf 123709957996704) (lf 123709957996704)) (node (lf 140204310257855) (lf 1044959919126413348) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1368199) (lf 3506491) (lf 7231790286609372577804) (lf 1368199)) (node (lf 11611185293) (lf 125353386082388) (lf 8560289131788860375062) (lf 11611185293)) (node (lf 53331750412365) (lf 1008905279020630068) (lf 53331750412365) (lf 53331750412365)) (node (lf 109412288176133264657432618) (lf 8412724221582542372950) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10805715087) (lf 3187075) (lf 6051198666989325418510) (lf 10805715087)) (node (lf 135802102669463) (lf 1135033558995271782) (lf 7674737335355692335136) (lf 135802102669463)) (node (lf 122609976631447) (lf 963870381855916086) (lf 122609976631447) (lf 122609976631447)) (node (lf 132507057660081) (lf 1022405085738827788) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 483355) (lf 126452897726510) (lf 7674701296663068655630) (lf 483355)) (node (lf 1564857) (lf 963864884297777196) (lf 1564857) (lf 1564857)) (node (lf 6510338135) (lf 8855464078357723643962) (lf 6510338135) (lf 6510338135)) (node (lf 16712130791) (lf 1022405086678351898) (lf 16712130791) (lf 16712130791))) (node (node (lf 88255274414891845003001860) (lf 1008908580038639674) (lf 8560145015501272629268) (lf 88255274414891845003001860)) (node (lf 15638143177) (lf 1080977167783411758) (lf 15638143177) (lf 15638143177)) (node (lf 134705812644037) (lf 8855401038958056620110) (lf 134705812644037) (lf 134705812644037)) (node (lf 8121098337) (lf 1022424879364341808) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 1646725) (lf 3342673) (lf 6125012663782550487052) (lf 1646725)) (node (lf 62125695688749) (lf 1008923973335646294) (lf 8191102050933888303130) (lf 62125695688749)) (node (lf 123709085573265) (lf 8855446060660679245876) (lf 123709085573265) (lf 123709085573265)) (node (lf 1941613) (lf 1080987063388209242) (lf 1941613) (lf 1941613))) (node (node (lf 10403111059) (lf 810742499986800684) (lf 7231799294908138962958) (lf 10403111059)) (node (lf 11511308765289616048152) (lf 918828887084220460) (lf 8191210142822503530532) (lf 11511308765289616048152)) (node (lf 66526963769429) (lf 9371954895824997842998) (lf 66526963769429) (lf 66526963769429)) (node (lf 811059) (lf 1130494775464869902) (lf 811059) (lf 811059))) (node (node (lf 2214764557) (lf 98964972716084) (lf 7010438369321756573716) (lf 2214764557)) (node (lf 13624729795) (lf 9298194935630231552044) (lf 13624729795) (lf 13624729795)) (node (lf 140202833862863) (lf 963882476215369804) (lf 140202833862863) (lf 140202833862863)) (node (lf 8120901689) (lf 1130522264061280282) (lf 8120901689) (lf 8120901689))) (node (node (lf 819747502366670982) (lf 927853682484691020) (lf 7231817313704694988822) (lf 819747502366670982)) (node (lf 44535388872717) (lf 1144031961552699438) (lf 44535388872717) (lf 44535388872717)) (node (lf 135805324288199) (lf 9150621001731984375886) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178765) (lf 1130525564609478712) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335429) (lf 3457325) (lf 1022439174492110918) (lf 1335429)) (node (lf 15637749925) (lf 1135019265209892940) (lf 8191093041535610290198) (lf 15637749925)) (node (lf 52232238784527) (lf 7527091336166825705524) (lf 52232238784527) (lf 52232238784527)) (node (lf 132506789404873) (lf 138546787336276) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1155085) (lf 3457381) (lf 7010510422517748121612) (lf 1155085)) (node (lf 12550824099) (lf 138547391594586) (lf 8191327230915257237530) (lf 12550824099)) (node (lf 14430134467) (lf 8264979114614571089974) (lf 14430134467) (lf 14430134467)) (node (lf 1957999) (lf 8855473106447699329120) (lf 1957999) (lf 1957999))) (node (node (lf 819738705199775878) (lf 1080958476085460999) (lf 6493974567954688507918) (lf 819738705199775878)) (node (lf 12819325083) (lf 8855256905078282829868) (lf 7969849220534656024624) (lf 12819325083)) (node (lf 104576584825607806998102042) (lf 8855364999165921312826) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8121131109) (lf 1022418280415428628) (lf 8121131109) (lf 8121131109))) (node (node (lf 4228046863) (lf 963870384875814966) (lf 7305631310497920057364) (lf 4228046863)) (node (lf 118211393151171) (lf 1035927976698888238) (lf 118211393151171) (lf 118211393151171)) (node (lf 6510223393) (lf 1144026463994593356) (lf 6510223393) (lf 6510223393)) (node (lf 2072827) (lf 1130525562998865952) (lf 2072827) (lf 2072827)))) (node (node (node (lf 303109) (lf 3424567) (lf 6493893502061884063756) (lf 303109)) (node (lf 11068532859376786292772) (lf 1135020364721520718) (lf 7674701301061115166742) (lf 11068532859376786292772)) (node (lf 122609439694991) (lf 8265060178308352278580) (lf 122609439694991) (lf 122609439694991)) (node (lf 9150666052578913616040) (lf 1144040757645852756) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 113259295359110) (lf 3482023) (lf 8191237151226128269324) (lf 113259295359110)) (node (lf 31339772796967) (lf 1080989263820882020) (lf 7010591498306157215776) (lf 31339772796967)) (node (lf 103367511432038939215151174) (lf 927841584836886582) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114718415) (lf 9298276032309361573990) (lf 17114718415) (lf 17114718415))) (node (node (lf 10268893333) (lf 113258757996590) (lf 7010510423617259749390) (lf 10268893333)) (node (lf 4228341807) (lf 9371864818334892130348) (lf 8191327250706466537534) (lf 4228341807)) (node (lf 1024097) (lf 1008908577555562554) (lf 1024097) (lf 1024097)) (node (lf 2023543) (lf 1130504671606538262) (lf 2023543) (lf 2023543))) (node (node (lf 1335331) (lf 1144014369836744758) (lf 7969786154746709934100) (lf 1335331)) (node (lf 5973352521) (lf 963882476215304238) (lf 5973352521) (lf 5973352521)) (node (lf 843875) (lf 9298276018015710412876) (lf 843875) (lf 843875)) (node (lf 1148555360443547838) (lf 1022421580158320678) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 598033) (lf 3195205) (lf 8191020978444014092300) (lf 598033)) (node (lf 34637904994343) (lf 131950455947348) (lf 6789122479731647971354) (lf 34637904994343)) (node (lf 62128917192781) (lf 1144013269855010868) (lf 62128917192781) (lf 62128917192781)) (node (lf 1941707) (lf 9371954913417183887446) (lf 1941707) (lf 1941707))) (node (node (lf 11879456909) (lf 3383707) (lf 7010429358823966933006) (lf 11879456909)) (node (lf 135802505322647) (lf 1135039056419192944) (lf 8560226086891635212320) (lf 135802505322647)) (node (lf 135804116066455) (lf 9298122883533751631926) (lf 135804116066455) (lf 135804116066455)) (node (lf 8892402629997261095088) (lf 1130500272888872972) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 102264984453258) (lf 136348368306222) (lf 7305793436785970806798) (lf 102264984453258)) (node (lf 12819308705) (lf 9150548925446248644652) (lf 12819308705) (lf 12819308705)) (node (lf 52232909938767) (lf 9298239979323086733370) (lf 52232909938767) (lf 52232909938767)) (node (lf 17114783959) (lf 1022413882771505178) (lf 17114783959) (lf 17114783959))) (node (node (lf 8412490009117514285188) (lf 1035930177802911802) (lf 8191246162823429537812) (lf 8412490009117514285188)) (node (lf 6107553867) (lf 117653516222510) (lf 6107553867) (lf 6107553867)) (node (lf 9003074085041039229124) (lf 1008919572671840334) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162371) (lf 1022431476434206768) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1384601) (lf 3490135) (lf 7674539165976971395084) (lf 1384601)) (node (lf 132503030833321) (lf 1080981567373705302) (lf 8191147086930162090010) (lf 132503030833321)) (node (lf 132506252353741) (lf 8855464075059188760628) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584194605) (lf 1080989262411497562) (lf 7584194605) (lf 7584194605))) (node (node (lf 14161240211) (lf 837764097751072812) (lf 8191029986742780477454) (lf 14161240211)) (node (lf 12416639129) (lf 1008900880973807660) (lf 8560226089090658467876) (lf 12416639129)) (node (lf 103972048137830297584074776) (lf 9298239977124063477814) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056437) (lf 1022424877082640398) (lf 2056437) (lf 2056437))) (node (node (lf 2214813719) (lf 1035926879268028468) (lf 5903651739295679725588) (lf 2214813719)) (node (lf 55530505183301) (lf 9372062976718496792620) (lf 55530505183301) (lf 55530505183301)) (node (lf 139653010940118) (lf 1035940071327039564) (lf 139653010940118) (lf 139653010940118)) (node (lf 136905775456441) (lf 1130531060154433562) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1035927981061849222) (lf 112159246417996) (lf 8191048005539336503318) (lf 1035927981061849222)) (node (lf 114912724082829) (lf 138546787336238) (lf 114912724082829) (lf 114912724082829)) (node (lf 9076870068535266394310) (lf 9298276019115222040654) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162383) (lf 1022431477373730878) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335431) (lf 3457327) (lf 1022439175163199568) (lf 1335431)) (node (lf 1400875) (lf 113258623828046) (lf 8560036930209727168534) (lf 1400875)) (node (lf 100949364644900102929465358) (lf 9297978767246163886132) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136905372803301) (lf 1080987063388209236) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 774698310208405636) (lf 3424615) (lf 7969786150348663422988) (lf 774698310208405636)) (node (lf 31339638579221) (lf 1026943869269082208) (lf 6493992592248802672672) (lf 31339638579221)) (node (lf 48933972369477) (lf 9371783759039157452854) (lf 48933972369477) (lf 48933972369477)) (node (lf 7584210991) (lf 9298240000213807661152) (lf 7584210991) (lf 7584210991))) (node (node (lf 963870385950048390) (lf 1135001673158066220) (lf 7305631307199385174030) (lf 963870385950048390)) (node (lf 1532085) (lf 837764094328520748) (lf 7674701319752812838968) (lf 1532085)) (node (lf 794715) (lf 102260621869114) (lf 794715) (lf 794715)) (node (lf 8389566549) (lf 1022431474555158548) (lf 8389566549) (lf 8389566549))) (node (node (lf 10551960982613844508694) (lf 1008906381015384118) (lf 8560009907512451268628) (lf 10551960982613844508694)) (node (lf 8486430125394151096454) (lf 1144014369366392878) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6510288929) (lf 9298167931624653324364) (lf 6510288929) (lf 6510288929)) (node (lf 1024117) (lf 1022413883442593828) (lf 1024117) (lf 1024117)))) (node (node (node (lf 1351813) (lf 3211577) (lf 8190993956846249820172) (lf 1351813)) (node (lf 97318390292621) (lf 117656804573268) (lf 7305793441184017317910) (lf 97318390292621)) (node (lf 131406606491791) (lf 9371864822732938641460) (lf 131406606491791) (lf 131406606491791)) (node (lf 893003) (lf 1135043453861691476) (lf 893003) (lf 893003))) (node (node (lf 5435957263) (lf 3424627) (lf 8560181039900245147660) (lf 5435957263)) (node (lf 34638307581975) (lf 1135032459483644004) (lf 7305766425083811184672) (lf 34638307581975)) (node (lf 119311441748167) (lf 100061598613558) (lf 119311441748167) (lf 119311441748167)) (node (lf 62129454063665) (lf 9372063014101892137072) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805780629) (lf 117656804573230) (lf 8191147080333092323342) (lf 10805780629)) (node (lf 69823216672815) (lf 963864884029325356) (lf 8560226106682844512324) (lf 69823216672815)) (node (lf 1024077) (lf 1116994970223067194) (lf 1024077) (lf 1024077)) (node (lf 8121147447) (lf 1022424877619511318) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013838499) (lf 927843786745823290) (lf 7674674278363839266836) (lf 12013838499)) (node (lf 14027399367) (lf 1035940071326973998) (lf 14027399367) (lf 14027399367)) (node (lf 1859747) (lf 1026933971449708622) (lf 1859747) (lf 1859747)) (node (lf 8523849841) (lf 1130512369261789222) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 1106053) (lf 3227975) (lf 6051207673089068548108) (lf 1106053)) (node (lf 25841409253391) (lf 138547391594580) (lf 7674566195271317061658) (lf 25841409253391)) (node (lf 101553901350691461298487312) (lf 1008905279020679220) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1958091) (lf 9150621006130030886998) (lf 1958091) (lf 1958091))) (node (node (lf 14027202705) (lf 3506559) (lf 8191020979543525720078) (lf 14027202705)) (node (lf 9076626847213796245654) (lf 1144046255673950320) (lf 7010510435711887654948) (lf 9076626847213796245654)) (node (lf 9076770979996205891734) (lf 1035927976699183158) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 974965) (lf 1130484879860072462) (lf 974965) (lf 974965))) (node (node (lf 102264984453258) (lf 139646903238702) (lf 8560181040999756775438) (lf 102264984453258)) (node (lf 1450145) (lf 1080958476085837868) (lf 1450145) (lf 1450145)) (node (lf 6376087631) (lf 9372080998813587701818) (lf 6376087631) (lf 6376087631)) (node (lf 16577650871) (lf 1130504671874973722) (lf 16577650871) (lf 16577650871))) (node (node (lf 1368103) (lf 1080966174210916410) (lf 8560226080294565445652) (lf 1368103)) (node (lf 13893198019) (lf 131948912214062) (lf 13893198019) (lf 13893198019)) (node (lf 9003074083391570215076) (lf 1117005965339344974) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3514795) (lf 855785090914435128) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1138699) (lf 3277145) (lf 6125039685380314759180) (lf 1138699)) (node (lf 16174686377) (lf 1144031962157006934) (lf 7969822186842263846938) (lf 16174686377)) (node (lf 132506252353681) (lf 9298194940028278063156) (lf 132506252353681) (lf 132506252353681)) (node (lf 8389501005) (lf 1080990361923141722) (lf 8389501005) (lf 8389501005))) (node (node (lf 99516071190675) (lf 927836090164428844) (lf 6125012664882062114830) (lf 99516071190675)) (node (lf 16711622837) (lf 810742496564248620) (lf 7010591501604692099110) (lf 16711622837)) (node (lf 123709622509721) (lf 9372080996614564446262) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056439) (lf 1022431474152505358) (lf 2056439) (lf 2056439))) (node (node (lf 2214780943) (lf 1135006071204577332) (lf 6789095454835348815892) (lf 2214780943)) (node (lf 8412634141899923931268) (lf 98962086723630) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843297) (lf 1144026463994544204) (lf 1843297) (lf 1843297)) (node (lf 136904835801273) (lf 1130494776672829472) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 7046766631) (lf 112159246467148) (lf 6493974572352735019030) (lf 7046766631)) (node (lf 130306155323533) (lf 1117015860944044078) (lf 130306155323533) (lf 130306155323533)) (node (lf 9076870067985174806694) (lf 1008923970718318676) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408159) (lf 999903577525436478) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 286731) (lf 3227941) (lf 1022435875822960708) (lf 286731)) (node (lf 7046897705) (lf 1035940073407561804) (lf 7674566193072293806102) (lf 7046897705)) (node (lf 1062963875027697804) (lf 1135033558256893998) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 66528037642343) (lf 1135024762163740756) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11476770955) (lf 3490139) (lf 7674566187574735667212) (lf 11476770955)) (node (lf 3959857203) (lf 126452763508826) (lf 7969849208440028119066) (lf 3959857203)) (node (lf 8855446076609906933904) (lf 9372062981116543303732) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16175177933) (lf 1135039055815114842) (lf 16175177933) (lf 16175177933))) (node (node (lf 98966248267908) (lf 94566926204972) (lf 7305604285601620901902) (lf 98966248267908)) (node (lf 34638576115755) (lf 9371756731943835041836) (lf 7231979452087373643814) (lf 34638576115755)) (node (lf 1117015867454570696) (lf 8265060181606887161914) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2056371) (lf 1044959917650018318) (lf 2056371) (lf 2056371))) (node (node (lf 6375858209) (lf 918834388467810358) (lf 8191048004439824875540) (lf 6375858209)) (node (lf 56630687899719) (lf 837769590141796398) (lf 56630687899719) (lf 56630687899719)) (node (lf 6510338137) (lf 9150548943038434689100) (lf 6510338137) (lf 6510338137)) (node (lf 1121531562716496056) (lf 1130507970812559392) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1335443) (lf 3260721) (lf 1044959922616074328) (lf 1335443)) (node (lf 12550774955) (lf 1008919575289135182) (lf 8560081966206000955414) (lf 12550774955)) (node (lf 122609573945543) (lf 8264979113515059462196) (lf 122609573945543) (lf 122609573945543)) (node (lf 136905372803273) (lf 1080989262411497556) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1171471) (lf 3391851) (lf 7969822179145682452492) (lf 1171471)) (node (lf 12416622771) (lf 1080987064931844192) (lf 6789149504627947126816) (lf 12416622771)) (node (lf 48933972254741) (lf 8265060179407863906358) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523735087) (lf 9298240002412830916708) (lf 8523735087) (lf 8523735087))) (node (node (lf 5972893719) (lf 100064484048942) (lf 6125057700878335901710) (lf 5972893719)) (node (lf 2072757) (lf 9371783753541599313964) (lf 8191327247407931654200) (lf 2072757)) (node (lf 745549) (lf 1116994970223018042) (lf 745549) (lf 745549)) (node (lf 16980582645) (lf 1022401787874983958) (lf 16980582645) (lf 16980582645))) (node (node (lf 270361) (lf 1035927978913873974) (lf 7969732111551181389844) (lf 270361)) (node (lf 4899528773) (lf 1008908577555300398) (lf 4899528773) (lf 4899528773)) (node (lf 123709622460577) (lf 9371972922318135263308) (lf 123709622460577) (lf 123709622460577)) (node (lf 8523604031) (lf 1022435873675477028) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 581639) (lf 3391803) (lf 6493920523659648335884) (lf 581639)) (node (lf 11879686285) (lf 123151745449991) (lf 8560226081394077073430) (lf 11879686285)) (node (lf 8781650092566125265038) (lf 9298086853637220974644) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 811083) (lf 1117010363385856086) (lf 811083) (lf 811083))) (node (node (lf 5436088337) (lf 3408249) (lf 5534689832924518449166) (lf 5436088337)) (node (lf 105015777091751) (lf 1117019160351539302) (lf 7305793446681575456800) (lf 105015777091751)) (node (lf 135804250415303) (lf 1116992771199762486) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507191877809) (lf 1022398488668962828) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14564139161) (lf 125353251864622) (lf 8560117990604973473806) (lf 14564139161)) (node (lf 17114325175) (lf 1116987273641623596) (lf 8560289168072744091736) (lf 17114325175)) (node (lf 6510338139) (lf 8855446063959214129210) (lf 6510338139) (lf 6510338139)) (node (lf 7986798647) (lf 1022439171270885398) (lf 7986798647) (lf 7986798647))) (node (node (lf 55528894341157) (lf 963872583899070522) (lf 7674701299961603538964) (lf 55528894341157)) (node (lf 15638012101) (lf 113255335444526) (lf 15638012101) (lf 15638012101)) (node (lf 107598678076771388835266596) (lf 963883575995449422) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 8389599345) (lf 1044959919260631078) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 1187973) (lf 3178833) (lf 7969669056758351577100) (lf 1187973)) (node (lf 91277957943849737030778894) (lf 117656670388310) (lf 8191093043734633545754) (lf 91277957943849737030778894)) (node (lf 114912858316945) (lf 1135006070466101300) (lf 114912858316945) (lf 114912858316945)) (node (lf 2056363) (lf 9372081014206750490710) (lf 2056363) (lf 2056363))) (node (node (lf 10403094675) (lf 94566925844524) (lf 6493929531958414721038) (lf 10403094675)) (node (lf 66524279119897) (lf 1144050653854679160) (lf 8560081973902582349860) (lf 66524279119897)) (node (lf 66526426882133) (lf 8412724203990356328502) (lf 66526426882133) (lf 66526426882133)) (node (lf 974931) (lf 1022405085873045518) (lf 974931) (lf 974931))) (node (node (lf 1812111373) (lf 927840488210939956) (lf 5903633724897170210836) (lf 1812111373)) (node (lf 13356277955) (lf 9298167914032467279916) (lf 13356277955) (lf 13356277955)) (node (lf 8523604047) (lf 8486430127586663841868) (lf 8523604047) (lf 8523604047)) (node (lf 8121131097) (lf 1022431474957811738) (lf 8121131097) (lf 8121131097))) (node (node (lf 88859811120682653817520134) (lf 1144016568860000314) (lf 6493947550754970746902) (lf 88859811120682653817520134)) (node (lf 5167996997) (lf 1080981565829988398) (lf 5167996997) (lf 5167996997)) (node (lf 108203214782563297027211302) (lf 9371954909019137376334) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260681) (lf 1130512370469748792) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260711) (lf 1044942873944719428) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 1080976069815566412) (lf 6125057705276382412822) (lf 15637749927)) (node (lf 44535523139655) (lf 1135043453861691438) (lf 44535523139655) (lf 44535523139655)) (node (lf 132506789404901) (lf 126450683035732) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 13624270987) (lf 3375461) (lf 6125057699778824273932) (lf 13624270987)) (node (lf 12550856883) (lf 136348368306266) (lf 8191246166121964421146) (lf 12550856883)) (node (lf 6107603027) (lf 837769591886659638) (lf 6107603027) (lf 6107603027)) (node (lf 15906676909) (lf 1144052852273938522) (lf 15906676909) (lf 15906676909))) (node (node (lf 118207768879251) (lf 1026915279751708679) (lf 8559982882616152113166) (lf 118207768879251)) (node (lf 11585104749883086422042) (lf 7896026213243641315372) (lf 7674728331454972461094) (lf 11585104749883086422042)) (node (lf 9150593986187843141784) (lf 9371864826031473524794) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 9224480056518695862450) (lf 1022405086275698708) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 4228079631) (lf 100064484294710) (lf 6789122476433113088020) (lf 4228079631)) (node (lf 98531217821735768226848774) (lf 963870381587218478) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6510338081) (lf 1026932871938129996) (lf 6510338081) (lf 6510338081)) (node (lf 1040507) (lf 1130517866417356832) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1089541) (lf 3473717) (lf 5903597691702104670220) (lf 1089541)) (node (lf 837764100167843978) (lf 1080977169327194190) (lf 7969822184643240591382) (lf 837764100167843978)) (node (lf 122609573945487) (lf 918833285667848244) (lf 122609573945487) (lf 122609573945487)) (node (lf 8855486620552901755048) (lf 1080990361923141716) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 927820697673220230) (lf 3539307) (lf 7969849200743446724620) (lf 927820697673220230)) (node (lf 134702322458773) (lf 1144037459580928096) (lf 7674638256163890004000) (lf 134702322458773)) (node (lf 52232775720983) (lf 9298077847537477845046) (lf 52232775720983) (lf 52232775720983)) (node (lf 16175194319) (lf 9372081021903331885156) (lf 16175194319) (lf 16175194319))) (node (node (lf 3825475609) (lf 112159112134702) (lf 7305649321597894688782) (lf 3825475609)) (node (lf 34638576148527) (lf 918828888023990316) (lf 8560181067388035842110) (lf 34638576148527)) (node (lf 794709) (lf 8855401027962940342330) (lf 794709) (lf 794709)) (node (lf 16980549813) (lf 1130494776001740822) (lf 16980549813) (lf 16980549813))) (node (node (lf 15100813465) (lf 1135007170581987382) (lf 7010555462912068419604) (lf 15100813465)) (node (lf 5436416069) (lf 1144016568389681198) (lf 5436416069) (lf 5436416069)) (node (lf 1013431976446263456) (lf 9150666036628746534988) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 140203773386943) (lf 1022413883576811558) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1630343) (lf 3522875) (lf 7305577262904345001996) (lf 1630343)) (node (lf 130303739076749) (lf 126452763508820) (lf 6051252716781923729434) (lf 130303739076749)) (node (lf 62127843434573) (lf 1026919677798547508) (lf 62127843434573) (lf 62127843434573)) (node (lf 1958125) (lf 8486511197877514797142) (lf 1958125) (lf 1958125))) (node (node (lf 11879456911) (lf 3219847) (lf 6124985643284297842702) (lf 11879456911)) (node (lf 105015642841255) (lf 1144040758115811430) (lf 8191246169420499304480) (lf 105015642841255)) (node (lf 118211661586583) (lf 8265105215404137693238) (lf 118211661586583) (lf 118211661586583)) (node (lf 132506789224625) (lf 1130491476795719692) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 745499) (lf 131950321729582) (lf 7969849201842958352398) (lf 745499)) (node (lf 1564849) (lf 8265105209906579554348) (lf 1564849) (lf 1564849)) (node (lf 69825498701903) (lf 9371972912422530613306) (lf 69825498701903) (lf 69825498701903)) (node (lf 16712130775) (lf 1130491477735243802) (lf 16712130775) (lf 16712130775))) (node (node (lf 88255274414894044227608580) (lf 1008908580172857402) (lf 7674728321559367811092) (lf 88255274414894044227608580)) (node (lf 1663051) (lf 1117005965339246638) (lf 1663051) (lf 1663051)) (node (lf 134705812644005) (lf 9150548944137946316878) (lf 134705812644005) (lf 134705812644005)) (node (lf 1729451534465302640) (lf 1130511270421233712) (lf 1729451534465302640) (lf 1729451534465302640)))) (node (node (node (lf 1253521) (lf 3408215) (lf 6493947545257412608012) (lf 1253521)) (node (lf 11215841098488869093392) (lf 1035945570965700694) (lf 8560036932408750424090) (lf 11215841098488869093392)) (node (lf 132505178595473) (lf 9298167918430513791028) (lf 132505178595473) (lf 132505178595473)) (node (lf 7584194661) (lf 1117015860944044122) (lf 7584194661) (lf 7584194661))) (node (node (lf 12013723795) (lf 819749699107340332) (lf 7305586271203111387150) (lf 12013723795)) (node (lf 12416639157) (lf 94563637510188) (lf 7674728330355460833316) (lf 12416639157)) (node (lf 103972048137830297584173128) (lf 9371972910223507357750) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 679987) (lf 1130500273023090702) (lf 679987) (lf 679987))) (node (node (lf 270357) (lf 98965106933812) (lf 7674521155976508391444) (lf 270357)) (node (lf 1613893) (lf 9371981911925203976236) (lf 1613893) (lf 1613893)) (node (lf 140202699579599) (lf 112156226519116) (lf 140202699579599) (lf 140202699579599)) (node (lf 66527500640313) (lf 1022439171539320858) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1035920284480454790) (lf 112155823800325) (lf 7305604289999667413014) (lf 1035920284480454790)) (node (lf 5436448781) (lf 123151745499182) (lf 5436448781) (lf 5436448781)) (node (lf 128108608413863) (lf 9298194954321929224270) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195149) (lf 1044959920468590648) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597573) (lf 3522861) (lf 1130525565549002822) (lf 1597573)) (node (lf 12416589993) (lf 1135019265344110668) (lf 7010510428015306260502) (lf 12416589993)) (node (lf 43435743043599) (lf 819754093865517108) (lf 43435743043599) (lf 43435743043599)) (node (lf 132506789404841) (lf 139646433181780) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5167751181) (lf 3539301) (lf 7010555458514021908492) (lf 5167751181)) (node (lf 12550824083) (lf 138547525812314) (lf 8560262112390119358490) (lf 12550824083)) (node (lf 14430134419) (lf 8855274924974350483510) (lf 14430134419) (lf 14430134419)) (node (lf 7584211047) (lf 9298194964217533874272) (lf 7584211047) (lf 7584211047))) (node (node (lf 963853893275631750) (lf 1116987274514333740) (lf 6789122473134578204686) (lf 963853893275631750)) (node (lf 12550824091) (lf 9297978762848117375020) (lf 7674737344151785357360) (lf 12550824091)) (node (lf 6510305365) (lf 9150512904345811009594) (lf 6510305365) (lf 6510305365)) (node (lf 8121131093) (lf 1022421578950361108) (lf 8121131093) (lf 8121131093))) (node (node (lf 6375530511) (lf 100064484343862) (lf 7674566191972782178324) (lf 6375530511)) (node (lf 127007486173379) (lf 1080963973643681838) (lf 127007486173379) (lf 127007486173379)) (node (lf 794657) (lf 8412724216084984234060) (lf 794657) (lf 794657)) (node (lf 2089211) (lf 1044959918857977888) (lf 2089211) (lf 2089211)))) (node (node (node (lf 565253) (lf 3473719) (lf 7010402336126691033100) (lf 565253)) (node (lf 11068532859376786292748) (lf 1135020364855738446) (lf 7969849206241004863510) (lf 11068532859376786292748)) (node (lf 131406606491847) (lf 8412634130898297126964) (lf 131406606491847) (lf 131406606491847)) (node (lf 909421) (lf 1117024657037197396) (lf 909421) (lf 909421))) (node (node (lf 1140973581) (lf 3539313) (lf 8560172032700990390284) (lf 1140973581)) (node (lf 34638441930791) (lf 1080989262411497479) (lf 7969822190140798730272) (lf 34638441930791)) (node (lf 103367511432038939215151126) (lf 9150512902146787754038) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1974385) (lf 9372063008604333998182) (lf 1974385) (lf 1974385))) (node (node (lf 10805780631) (lf 8926167086) (lf 8560036925811680657422) (lf 10805780631)) (node (lf 69823216705583) (lf 927836086876094508) (lf 8560262132181328658494) (lf 69823216705583)) (node (lf 8389304397) (lf 1026922976333479994) (lf 8389304397) (lf 8389304397)) (node (lf 8523817079) (lf 855766399216762902) (lf 8523817079) (lf 8523817079))) (node (node (lf 2617548835) (lf 1144014369970962486) (lf 8191147083631627206676) (lf 2617548835)) (node (lf 7047094345) (lf 112156226453550) (lf 7047094345) (lf 7047094345)) (node (lf 1876195) (lf 963883575726997582) (lf 1876195) (lf 1876195)) (node (lf 1148555359906676926) (lf 1130507971215212582) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 598041) (lf 3342661) (lf 8559955859918876213260) (lf 598041)) (node (lf 26941189316623) (lf 136348368306260) (lf 7010483408616565243930) (lf 26941189316623)) (node (lf 101553901350691461298487368) (lf 963869282344288308) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1941675) (lf 8855464093750886432854) (lf 1941675) (lf 1941675))) (node (node (lf 14026940557) (lf 3408255) (lf 7305577264003856629774) (lf 14026940557)) (node (lf 7010591510958326464662) (lf 1135039055815114759) (lf 8191327234213792120864) (lf 7010591510958326464662)) (node (lf 9076798002144061571270) (lf 9371909859828724056118) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1085498367919390896) (lf 1022424876948422668) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10403070090) (lf 136348502523950) (lf 7674728318260832927758) (lf 10403070090)) (node (lf 12819243169) (lf 9298122878036193493036) (lf 12819243169) (lf 12819243169)) (node (lf 69825364451415) (lf 9372026955618059157562) (lf 69825364451415) (lf 69825364451415)) (node (lf 17114783927) (lf 1130500273828397082) (lf 17114783927) (lf 17114783927))) (node (node (lf 8412526037914533249156) (lf 1035930177937129530) (lf 8560181044298291658772) (lf 8412526037914533249156)) (node (lf 13893214411) (lf 6040485934) (lf 13893214411) (lf 13893214411)) (node (lf 9003074085041039229092) (lf 1026933971449757774) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293443) (lf 1022435874480783408) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1646745) (lf 3539287) (lf 7969687071156861091852) (lf 1646745)) (node (lf 11879686289) (lf 1135024762163740677) (lf 8560081968405024210970) (lf 11879686289)) (node (lf 123709085556881) (lf 9150611980239078457396) (lf 123709085556881) (lf 123709085556881)) (node (lf 8389501029) (lf 1117018059967332442) (lf 8389501029) (lf 8389501029))) (node (node (lf 7748434236364146507923) (lf 918828890909671468) (lf 8559964868217642598414) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 1135001672419229740) (lf 8560289139485441769508) (lf 16711622839)) (node (lf 103972048137830297449857048) (lf 9372026953419035902006) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2007267) (lf 1130511268139532302) (lf 2007267) (lf 2007267))) (node (node (lf 2214813711) (lf 1080962875541815348) (lf 6051225691885624573972) (lf 2214813711)) (node (lf 55531042086981) (lf 9372080991117006307372) (lf 55531042086981) (lf 55531042086981)) (node (lf 139653010940110) (lf 1080976068271833164) (lf 139653010940110) (lf 139653010940110)) (node (lf 136905775325369) (lf 1022407286104293408) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2751782949) (lf 963882476215304197) (lf 8559982887014198624278) (lf 2751782949)) (node (lf 112713566560397) (lf 139646433181742) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076870068535266394278) (lf 9372062995410194464846) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211535) (lf 972881979761164350) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1597575) (lf 3506479) (lf 1130525566220091472) (lf 1597575)) (node (lf 3154485291) (lf 113258758045774) (lf 7010555464011580047382) (lf 3154485291)) (node (lf 100949364644900102929432590) (lf 9371765743541136310324) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132506789388489) (lf 1117015860944044116) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 918813498284261508) (lf 3457383) (lf 8191147079233580695564) (lf 918813498284261508)) (node (lf 31339638464533) (lf 1026943869403299936) (lf 7010501426313609642016) (lf 31339638464533)) (node (lf 5704933445) (lf 7600977392753112088630) (lf 5704933445) (lf 5704933445)) (node (lf 8523735143) (lf 9372026976508780085344) (lf 8523735143) (lf 8523735143))) (node (node (lf 1253401) (lf 1144008872278605868) (lf 7674566188674247294990) (lf 1253401)) (node (lf 1532077) (lf 837764094731173932) (lf 7969849224932702535736) (lf 1532077)) (node (lf 6107603021) (lf 1008908577555513402) (lf 6107603021) (lf 6107603021)) (node (lf 8389566517) (lf 1022435872601735188) (lf 8389566517) (lf 8389566517))) (node (node (lf 10551960982613844508686) (lf 1008906378532012039) (lf 6125057704176870785044) (lf 10551960982613844508686)) (node (lf 8486466154191170060422) (lf 918836583665713198) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6510223393) (lf 9371954907919625748556) (lf 6510223393) (lf 6510223393)) (node (lf 1024109) (lf 1022418281489170468) (lf 1024109) (lf 1024109)))) (node (node (node (lf 1613957) (lf 3227961) (lf 5682263784414951669772) (lf 1613957)) (node (lf 11611234469) (lf 8926216276) (lf 8191237156723686408214) (lf 11611234469)) (node (lf 8781650092566125297862) (lf 927840484922605620) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 892971) (lf 1144050653250650196) (lf 892971) (lf 892971))) (node (node (lf 2214731789) (lf 3473779) (lf 7969930265536739541004) (lf 2214731789)) (node (lf 93696104730989123407855654) (lf 1144039658604183652) (lf 7674701306558673305632) (lf 93696104730989123407855654)) (node (lf 119311441748119) (lf 1008906378532257846) (lf 119311441748119) (lf 119311441748119)) (node (lf 7583965233) (lf 9372081028500401651824) (lf 7583965233) (lf 7583965233))) (node (node (lf 12416393365) (lf 8926216238) (lf 8560081961807954444302) (lf 12416393365)) (node (lf 8523341879) (lf 94564040474668) (lf 8191327254005001420868) (lf 8523341879)) (node (lf 1826911) (lf 1135009369000984634) (lf 1826911) (lf 1826911)) (node (lf 8523800679) (lf 1022425977131155478) (lf 8523800679) (lf 8523800679))) (node (node (lf 11476983971) (lf 927843786880041018) (lf 7969822183543728963604) (lf 11476983971)) (node (lf 14564270279) (lf 1080976068271767598) (lf 14564270279) (lf 14564270279)) (node (lf 1876069) (lf 1035941170838667342) (lf 1876069) (lf 1876069)) (node (lf 8523849825) (lf 1130517866820010022) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 1187975) (lf 3408207) (lf 6124994649384040972300) (lf 1187975)) (node (lf 34637770711055) (lf 138546787287047) (lf 7969714100451206758426) (lf 34637770711055)) (node (lf 101553901350691461298454544) (lf 1026919677798596660) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1958059) (lf 9298194958719975735382) (lf 1958059) (lf 1958059))) (node (node (lf 7674638256168252850316) (lf 3539327) (lf 8559955861018387841038) (lf 7674638256168252850316)) (node (lf 9076653869361651826838) (lf 1144046255204073479) (lf 7231871364596804927524) (lf 9076653869361651826838)) (node (lf 9076798002144061472918) (lf 1080963973643976758) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 958563) (lf 1022399588314824718) (lf 958563) (lf 958563))) (node (node (lf 102264984453258) (lf 139647037456430) (lf 8560226076996030562318) (lf 102264984453258)) (node (lf 12416589985) (lf 1116987273641672748) (lf 12416589985) (lf 12416589985)) (node (lf 8523604059) (lf 927853679062138956) (lf 8523604059) (lf 8523604059)) (node (lf 9372063017957162926262) (lf 1022421579353014298) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 56628003282983) (lf 1116994971095728186) (lf 8560262109091584475156) (lf 56628003282983)) (node (lf 13893197963) (lf 136347495596078) (lf 13893197963) (lf 13893197963)) (node (lf 1892455) (lf 1135020364117262414) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 1022421581366280248) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006739467) (lf 3293529) (lf 6493974566855176880140) (lf 1006739467)) (node (lf 16174686353) (lf 123154228576346) (lf 8191183115727181119514) (lf 16174686353)) (node (lf 8855446076609906966728) (lf 9371981916323250487348) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8389500973) (lf 1117019159478976602) (lf 8389500973) (lf 8389500973))) (node (node (lf 810731505810817156) (lf 94563637493765) (lf 6493947546356924235790) (lf 810731505810817156)) (node (lf 16711622825) (lf 810742496966901804) (lf 7231952430489609371686) (lf 16711622825)) (node (lf 136903762043081) (lf 7600977394952135344186) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023651) (lf 1022435872199081998) (lf 2023651) (lf 2023651))) (node (node (lf 4228128791) (lf 1144013270325116980) (lf 7010456383720266088468) (lf 4228128791)) (node (lf 1026930679425286276) (lf 1008905279020367918) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6510338137) (lf 963882476483821644) (lf 6510338137) (lf 6510338137)) (node (lf 1121531563521933528) (lf 1022413883174158368) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3288670245) (lf 1008918475643289676) (lf 6789122477532624715798) (lf 3288670245)) (node (lf 130305886822541) (lf 1135030259721961518) (lf 130305886822541) (lf 130305886822541)) (node (lf 1908841) (lf 1026938369496236116) (lf 1908841) (lf 1908841)) (node (lf 3490079) (lf 1130525565012131902) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 548875) (lf 3309861) (lf 1022439174357893188) (lf 548875)) (node (lf 11342766245) (lf 1035940073541779532) (lf 7969714098252183502870) (lf 11342766245)) (node (lf 1062962225558880396) (lf 1144040757645852718) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 66528037642341) (lf 1144031961552699476) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624254603) (lf 3539291) (lf 7969714092754625363980) (lf 13624254603)) (node (lf 3959873587) (lf 126452897726554) (lf 8191210137324945391642) (lf 3959873587)) (node (lf 8855446076609772716176) (lf 9372080995515052818484) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175177901) (lf 1144046255204073562) (lf 16175177901) (lf 16175177901))) (node (node (lf 1237015) (lf 94567060422700) (lf 7674539167076483022862) (lf 1237015)) (node (lf 11585104751532957909034) (lf 6863008545114027376684) (lf 7674701309857208188966) (lf 11585104751532957909034)) (node (lf 1008925627905540248) (lf 8412634134196832010298) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1859795) (lf 1022399588717477908) (lf 1859795) (lf 1859795))) (node (node (lf 1812127759) (lf 918834388602028086) (lf 8559982885914686996500) (lf 1812127759)) (node (lf 56630687948871) (lf 918834384642424878) (lf 56630687948871) (lf 56630687948871)) (node (lf 53332690018337) (lf 9298122895628379537484) (lf 53332690018337) (lf 53332690018337)) (node (lf 1121530463204868280) (lf 1022424878290599968) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1597587) (lf 3309873) (lf 1044959923018727518) (lf 1597587)) (node (lf 11611234443) (lf 1026933973664432206) (lf 7010591492808599076886) (lf 11611234443)) (node (lf 131405666967751) (lf 8855274923874838855732) (lf 131405666967751) (lf 131405666967751)) (node (lf 136905372803241) (lf 1117018059967332436) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5301985295) (lf 3441003) (lf 8191183108030599725068) (lf 5301985295)) (node (lf 12148170917) (lf 1117015861816655968) (lf 7010510433512864399392) (lf 12148170917)) (node (lf 5704818709) (lf 8412634131997808754742) (lf 5704818709) (lf 5704818709)) (node (lf 7449731119) (lf 9372026978707803340900) (lf 7449731119) (lf 7449731119))) (node (node (lf 2214797333) (lf 100064618266670) (lf 6789140487533087719438) (lf 2214797333)) (node (lf 2072749) (lf 7600977387255553949740) (lf 8560289150480558047288) (lf 2072749)) (node (lf 1024091) (lf 1135009369000935482) (lf 1024091) (lf 1024091)) (node (lf 16712114405) (lf 1130488178931875862) (lf 16712114405) (lf 16712114405))) (node (node (lf 270353) (lf 1080963975053443126) (lf 8560027921910960783380) (lf 270353)) (node (lf 5436416071) (lf 1080966172666970158) (lf 5436416071) (lf 5436416071)) (node (lf 123709958062288) (lf 8855473095452583051340) (lf 123709958062288) (lf 123709958062288)) (node (lf 115457101795695841518534718) (lf 1130522264732368932) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1171591) (lf 3440955) (lf 6789068428839538032652) (lf 1171591)) (node (lf 15906250925) (lf 123154362794068) (lf 8191327228716233981974) (lf 15906250925)) (node (lf 8781650092016033906830) (lf 963869282075836468) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 811051) (lf 1135024762163773526) (lf 811051) (lf 811051))) (node (node (lf 5436219409) (lf 3424633) (lf 5682263785514463297550) (lf 5436219409)) (node (lf 105015777091735) (lf 1117019160485757030) (lf 7674728328156437577760) (lf 105015777091735)) (node (lf 119311441649815) (lf 1135007169977679926) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507057856721) (lf 1022401787203895308) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7969822190145161576596) (lf 125353386082350) (lf 7231979438893234110478) (lf 7969822190145161576596)) (node (lf 140200551866551) (lf 1135001672419541036) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332690001999) (lf 9298167921729048674362) (lf 53332690001999) (lf 53332690001999)) (node (lf 7986667575) (lf 1130525562327777302) (lf 7986667575) (lf 7986667575))) (node (node (lf 88253503491431971867082756) (lf 102263507599418) (lf 7969849205141493235732) (lf 88253503491431971867082756)) (node (lf 14564335817) (lf 113255738097710) (lf 14564335817) (lf 14564335817)) (node (lf 130307766132933) (lf 8265105228598277226574) (lf 130307766132933) (lf 130307766132933)) (node (lf 8389599329) (lf 1130504673351368752) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 1253509) (lf 3211601) (lf 8191029985643268849676) (lf 1253509)) (node (lf 1450033) (lf 117656804606038) (lf 6494001596149522546714) (lf 1450033)) (node (lf 123709085573321) (lf 1144013269855060020) (lf 123709085573321) (lf 123709085573321)) (node (lf 1663147) (lf 1026943867054456922) (lf 1663147) (lf 1663147))) (node (node (lf 12013707411) (lf 94567060062252) (lf 6789077437138304417806) (lf 12013707411)) (node (lf 11511025036863824265240) (lf 1144052852743716988) (lf 7010591500505180471332) (lf 11511025036863824265240)) (node (lf 66526963769431) (lf 8855446061760190873654) (lf 66526963769431) (lf 66526963769431)) (node (lf 974899) (lf 1130491476929937422) (lf 974899) (lf 974899))) (node (node (lf 221205) (lf 98964972666932) (lf 6051207677487115059220) (lf 221205)) (node (lf 13624713411) (lf 9371954890327439704108) (lf 13624713411) (lf 13624713411)) (node (lf 123710025162959) (lf 8855365009061525962828) (lf 123710025162959) (lf 123710025162959)) (node (lf 8121032793) (lf 1130517866014703642) (lf 8121032793) (lf 8121032793))) (node (node (lf 127005875314855) (lf 1144016568994218042) (lf 6789095455934860443670) (lf 127005875314855)) (node (lf 5167996941) (lf 1117010363385823278) (lf 5167996941) (lf 5167996941)) (node (lf 131407277777095) (lf 8855464089352839921742) (lf 131407277777095) (lf 131407277777095)) (node (lf 3293449) (lf 1130517868027969592) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138821) (lf 3375405) (lf 1022431477910601798) (lf 1138821)) (node (lf 11879653541) (lf 1117004866700378188) (lf 6493992586751244533782) (lf 11879653541)) (node (lf 52232238784583) (lf 1144050653250650158) (lf 52232238784583) (lf 52232238784583)) (node (lf 136904835916005) (lf 131948912263252) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11476885643) (lf 3391845) (lf 6493992581253686394892) (lf 11476885643)) (node (lf 12282388643) (lf 136348502523994) (lf 8191291202118238208026) (lf 12282388643)) (node (lf 6107619411) (lf 7896044233139708969014) (lf 6107619411) (lf 6107619411)) (node (lf 16980484301) (lf 9298185957018279116896) (lf 16980484301) (lf 16980484301))) (node (node (lf 118209782161559) (lf 1035922481221517356) (lf 6051252710184853962766) (lf 118209782161559)) (node (lf 94905178124557991190806554) (lf 819749696221659180) (lf 8560172046994641551398) (lf 94905178124557991190806554)) (node (lf 1117015867454455960) (lf 927843783457488954) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2007157) (lf 1022408384810631188) (lf 2007157) (lf 2007157))) (node (node (lf 6375563279) (lf 100064618512438) (lf 7010483405318030360596) (lf 6375563279)) (node (lf 98531217821735768159698950) (lf 100061598367790) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 794713) (lf 1080976068271882316) (lf 794713) (lf 794713)) (node (lf 1007707) (lf 1022435873407041568) (lf 1007707) (lf 1007707)))) (node (node (node (lf 106501) (lf 3522869) (lf 6051171644292049518604) (lf 106501)) (node (lf 1417261) (lf 1117005966212005966) (lf 8191183113528157863958) (lf 1417261)) (node (lf 122609439695047) (lf 7896125296833490157620) (lf 122609439695047) (lf 122609439695047)) (node (lf 9150634525732254580904) (lf 1117019159478976596) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 927820697673220230) (lf 3285391) (lf 8191210129628363997196) (lf 927820697673220230)) (node (lf 9002839869819446395028) (lf 1144037459715145824) (lf 8191147090228696973344) (lf 9002839869819446395028)) (node (lf 48934106488855) (lf 9371864823832450269238) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114718439) (lf 9298240003512342544486) (lf 17114718439) (lf 17114718439))) (node (node (lf 5972959257) (lf 112159246352430) (lf 8191093037137563779086) (lf 5972959257)) (node (lf 4228341815) (lf 8265060173910305767468) (lf 7969930293024530235454) (lf 4228341815)) (node (lf 8389402701) (lf 9150548933142830039098) (lf 8389402701) (lf 8389402701)) (node (lf 16443547829) (lf 1130500273559961622) (lf 16443547829) (lf 16443547829))) (node (node (lf 15100813457) (lf 1135007169977434119) (lf 7231916391796985692180) (lf 15100813457)) (node (lf 5973286981) (lf 927853678659469358) (lf 5973286981) (lf 5973286981)) (node (lf 123709555343520) (lf 9298239989218691383372) (lf 123709555343520) (lf 123709555343520)) (node (lf 1148555360443678942) (lf 1130500274633703462) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 598023) (lf 3350935) (lf 7674512144379207122956) (lf 598023)) (node (lf 15906218125) (lf 126452897726548) (lf 6125039693076896153626) (lf 15906218125)) (node (lf 53331750412361) (lf 1080962874132299828) (lf 53331750412361) (lf 53331750412361)) (node (lf 1941731) (lf 8855446079352376918102) (lf 1941731) (lf 1941731))) (node (node (lf 14026940559) (lf 3416479) (lf 6493920524759159963662) (lf 14026940559)) (node (lf 100617327796375) (lf 1144040758250029158) (lf 7969930276531855818784) (lf 100617327796375)) (node (lf 122609976533143) (lf 8486466144289054965814) (lf 122609976533143) (lf 122609976533143)) (node (lf 1085498367919587536) (lf 1022407284762116108) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 6107389979) (lf 131948911902727) (lf 8191210130727875624974) (lf 6107389979)) (node (lf 1564833) (lf 8486466138791496826924) (lf 1564833) (lf 1564833)) (node (lf 6510338127) (lf 9298194943326812946490) (lf 6510338127) (lf 6510338127)) (node (lf 16712130743) (lf 1022407285701640218) (lf 16712130743) (lf 16712130743))) (node (node (lf 125906229436579) (lf 1026922978548154426) (lf 7969876226739257507860) (lf 125906229436579)) (node (lf 5302231115) (lf 1135020364117164078) (lf 5302231115) (lf 5302231115)) (node (lf 128108474179749) (lf 9298122896727891165262) (lf 128108474179749) (lf 128108474179749)) (node (lf 1729451534465302624) (lf 1022425978875985968) (lf 1729451534465302624) (lf 1729451534465302624)))) (node (node (node (lf 1384593) (lf 3424599) (lf 6789095450437302304780) (lf 1384593)) (node (lf 11216124826914795094032) (lf 1080981567239487574) (lf 7010555466210603302938) (lf 11216124826914795094032)) (node (lf 123709085556937) (lf 9371954894725486215220) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389533805) (lf 1135030259721961562) (lf 8389533805) (lf 8389533805))) (node (node (lf 14161207443) (lf 819749699241558060) (lf 7674521152677973508110) (lf 14161207443)) (node (lf 136901614297269) (lf 963864884029014060) (lf 8560172045895129923620) (lf 136901614297269)) (node (lf 103972048137830297584173080) (lf 9298194941127789690934) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 111830139851395718072385586) (lf 1130504671069667342) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 270349) (lf 1008905281503756340) (lf 7969669061156398088212) (lf 270349)) (node (lf 42336097181763) (lf 9372026947921477763116) (lf 42336097181763) (lf 42336097181763)) (node (lf 1144037465621446862) (lf 1008918473160163404) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 113643491687329514818043960) (lf 1130525562596212762) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 8486322021408760414342) (lf 112159112200268) (lf 7674539171474529533974) (lf 8486322021408760414342)) (node (lf 5167947789) (lf 131948912263214) (lf 5167947789) (lf 5167947789)) (node (lf 131407143297191) (lf 9298239990318203011150) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244301) (lf 1022424880303865918) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138823) (lf 3408175) (lf 1044959921408114758) (lf 1138823)) (node (lf 15637815465) (lf 1144026464464650316) (lf 7674593214670058078230) (lf 15637815465)) (node (lf 52232104501263) (lf 819754094268170292) (lf 52232104501263) (lf 52232104501263)) (node (lf 136904835915977) (lf 1026943867054456916) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81000834017446539126980612) (lf 3359079) (lf 7231916387398939181068) (lf 81000834017446539126980612)) (node (lf 6863008549520194945170) (lf 139646903238746) (lf 8560289133987883630618) (lf 6863008549520194945170)) (node (lf 117661905731730) (lf 9150422830154240180278) (lf 117661905731730) (lf 117661905731730)) (node (lf 8523751535) (lf 9371981940512506298464) (lf 8523751535) (lf 8523751535))) (node (node (lf 7896026202252887867526) (lf 1116987274648551468) (lf 7010483402019495477262) (lf 7896026202252887867526)) (node (lf 12550758555) (lf 9371765739143089799212) (lf 8191291214212866113584) (lf 12550758555)) (node (lf 6510305357) (lf 9298086856935755857978) (lf 6510305357) (lf 6510305357)) (node (lf 8121131061) (lf 1022424877485293588) (lf 8121131061) (lf 8121131061))) (node (node (lf 6375858199) (lf 100064618561590) (lf 7969714097152671875092) (lf 6375858199)) (node (lf 127008023109831) (lf 1116992771199516718) (lf 127008023109831) (lf 127008023109831)) (node (lf 6510288977) (lf 8486511192379956658252) (lf 6510288977) (lf 6510288977)) (node (lf 2056379) (lf 1022408385884373028) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1155205) (lf 3522871) (lf 7674485122781442850828) (lf 1155205)) (node (lf 11068532857727317475340) (lf 1144027564110495822) (lf 8191210135125922136086) (lf 11068532857727317475340)) (node (lf 122609439662223) (lf 8855355988668131672116) (lf 122609439662223) (lf 122609439662223)) (node (lf 893027) (lf 1135039055815114836) (lf 893027) (lf 893027))) (node (node (lf 2214731791) (lf 3359091) (lf 7674737324360576057356) (lf 2214731791)) (node (lf 34638441930775) (lf 1117018060839911524) (lf 8191183119025716002848) (lf 34638441930775)) (node (lf 103367511432038389123694614) (lf 9298086854736732602422) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7584161873) (lf 9372081023002843512934) (lf 7584161873) (lf 7584161873))) (node (node (lf 12416393367) (lf 9060384814) (lf 7010555459613533536270) (lf 12416393367)) (node (lf 8523341883) (lf 7896134299634698403884) (lf 7674737355146901635140) (lf 8523341883)) (node (lf 696397) (lf 1035930175722438714) (lf 696397) (lf 696397)) (node (lf 8121147495) (lf 1022421579084578838) (lf 8121147495) (lf 8121147495))) (node (node (lf 11208532131) (lf 918836587491065914) (lf 8560081965106489327636) (lf 11208532131)) (node (lf 7047159881) (lf 1008918473160097838) (lf 7047159881) (lf 7047159881)) (node (lf 1892579) (lf 113255738146894) (lf 1892579) (lf 1892579)) (node (lf 9408965512754617893054) (lf 1022424878693253158) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 598057) (lf 3162439) (lf 5682272791614206427148) (lf 598057)) (node (lf 34637904994319) (lf 136348502523988) (lf 7231844337501482516506) (lf 34637904994319)) (node (lf 101553310987325458780586000) (lf 8265105214304626065460) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1958115) (lf 9298185951520720978006) (lf 1958115) (lf 1958115))) (node (node (lf 11879587985) (lf 3441023) (lf 7674512145478718750734) (lf 11879587985)) (node (lf 9076653869361651925158) (lf 1135039056553410672) (lf 8560289137286418513952) (lf 9076653869361651925158)) (node (lf 8191327264458147414166) (lf 1008906378532306998) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1085498367650955440) (lf 1130525561656688652) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12483518610) (lf 138547391594542) (lf 8560172033800502018062) (lf 12483518610)) (node (lf 1515697) (lf 1008900880974168108) (lf 1515697) (lf 1515697)) (node (lf 6376087639) (lf 9298276008120105762874) (lf 6376087639) (lf 6376087639)) (node (lf 16577781975) (lf 828747000475746330) (lf 16577781975) (lf 16577781975))) (node (node (lf 8412526040113556504708) (lf 1080966174076698682) (lf 7969930269934786052116) (lf 8412526040113556504708)) (node (lf 13758980291) (lf 123151745450030) (lf 13758980291) (lf 13758980291)) (node (lf 8707908163813707907236) (lf 1035941170838716494) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3416479) (lf 1130525564072607792) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1646761) (lf 3211609) (lf 8191048000041778364428) (lf 1646761)) (node (lf 16174686381) (lf 1135024762768031830) (lf 7010591495007622332442) (lf 16174686381)) (node (lf 132505178579089) (lf 9371972909123995729972) (lf 132505178579089) (lf 132505178579089)) (node (lf 7315693645) (lf 1135032458745249882) (lf 7315693645) (lf 7315693645))) (node (node (lf 1220629) (lf 918828887084204039) (lf 5903651735997144842254) (lf 1220629)) (node (lf 136901614297257) (lf 1144008871808188460) (lf 7010555472807673069606) (lf 136901614297257)) (node (lf 123709622509769) (lf 9298276005921082507318) (lf 123709622509769) (lf 123709622509769)) (node (lf 2007251) (lf 1022425976594284558) (lf 2007251) (lf 2007251))) (node (node (lf 4228128795) (lf 1116991672560844852) (lf 6125012668180596998164) (lf 4228128795)) (node (lf 97926090784102505085681668) (lf 819754091852234798) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1144037465621446862) (lf 1117004865827668044) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 136905641238745) (lf 1130493677161185312) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3288670247) (lf 963882479369502796) (lf 6051252714582900473878) (lf 3288670247)) (node (lf 130306155323589) (lf 1026943867054456878) (lf 130306155323589) (lf 130306155323589)) (node (lf 8781695141208057757862) (lf 9372081009808703979598) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162391) (lf 1022435875420307518) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1204363) (lf 3522863) (lf 1044959922079203408) (lf 1204363)) (node (lf 3959791659) (lf 963883579015348302) (lf 7674638250666331865110) (lf 3959791659)) (node (lf 100949364644899552838074382) (lf 7527109350565335220276) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132506789388457) (lf 1135030259721961556) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7527046280383705464964) (lf 3506535) (lf 8560081960708442816524) (lf 7527046280383705464964)) (node (lf 11363716797751741530148) (lf 1035951068523839584) (lf 7231862355198526914592) (lf 11363716797751741530148)) (node (lf 46734814781461) (lf 918834385179476022) (lf 46734814781461) (lf 46734814781461)) (node (lf 7449927759) (lf 9372081019704308629600) (lf 7449927759) (lf 7449927759))) (node (node (lf 1677910037) (lf 1144008872412823596) (lf 7969714093854136991758) (lf 1677910037)) (node (lf 2072763) (lf 8264979109117012951084) (lf 8191210153817619808312) (lf 2072763)) (node (lf 8389353557) (lf 1026922976333430842) (lf 8389353557) (lf 8389353557)) (node (lf 7852564565) (lf 1022439171136667668) (lf 7852564565) (lf 7852564565))) (node (node (lf 10551960982613844475918) (lf 1008906381149601846) (lf 6493992585651732906004) (lf 10551960982613844475918)) (node (lf 8486466157489772093574) (lf 102260219002926) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 123710025179345) (lf 8486529206778466173004) (lf 123710025179345) (lf 123710025179345)) (node (lf 16980549869) (lf 1022421580024102948) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 122887) (lf 3277113) (lf 5903624713299868942348) (lf 122887)) (node (lf 11611234445) (lf 9060434004) (lf 8191246163922941165590) (lf 11611234445)) (node (lf 8191291231262545068174) (lf 927840485325258804) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 909411) (lf 1144052852273938516) (lf 909411) (lf 909411))) (node (node (lf 3288473613) (lf 3506547) (lf 8191291194421656813580) (lf 3288473613)) (node (lf 93696104730989123407855638) (lf 1144039658738401380) (lf 7969849211738563002400) (lf 93696104730989123407855638)) (node (lf 122610110881991) (lf 1026920777310175286) (lf 122610110881991) (lf 122610110881991)) (node (lf 111225344864161882050265136) (lf 9372081032898448162936) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14563877013) (lf 9060433966) (lf 7010591488410552565774) (lf 14563877013)) (node (lf 8523341871) (lf 1008900880974118956) (lf 8560262135479863541828) (lf 8523341871)) (node (lf 53332690034775) (lf 1144016568389943354) (lf 53332690034775) (lf 53332690034775)) (node (lf 8523800663) (lf 1130512368188047382) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013854883) (lf 102263507550266) (lf 8191183112428646236180) (lf 12013854883)) (node (lf 15638012103) (lf 1117004865827602478) (lf 15638012103) (lf 15638012103)) (node (lf 57731139018789) (lf 1080977167783460942) (lf 57731139018789) (lf 57731139018789)) (node (lf 8523817073) (lf 1022435873809694758) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 1253511) (lf 3440975) (lf 6789077436038792790028) (lf 1253511)) (node (lf 91277957943850287122169894) (lf 138547525812308) (lf 8191075029336124031002) (lf 91277957943850287122169894)) (node (lf 101553901350691461164236816) (lf 1035926877187555380) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1859787) (lf 9298239994716249522262) (lf 1859787) (lf 1859787))) (node (node (lf 1204243) (lf 3244417) (lf 5682272792713718054926) (lf 1204243)) (node (lf 9076653868811560468630) (lf 1144046255808168048) (lf 7305658340891777351716) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 1116992771199811638) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 958547) (lf 1130485979371716622) (lf 958547) (lf 958547))) (node (node (lf 2214813717) (lf 819754097153851444) (lf 8191327224318187470862) (lf 2214813717)) (node (lf 104465954111648) (lf 1135001672419590188) (lf 104465954111648) (lf 104465954111648)) (node (lf 69825364418639) (lf 7896134317226884448332) (lf 69825364418639) (lf 69825364418639)) (node (lf 2039929) (lf 1130507970409906202) (lf 2039929) (lf 2039929))) (node (node (lf 56628540203047) (lf 1116994971229945914) (lf 8560289130689348747284) (lf 56628540203047)) (node (lf 1679437) (lf 138546787287086) (lf 1679437) (lf 1679437)) (node (lf 57731273252903) (lf 1144027563506221134) (lf 57731273252903) (lf 57731273252903)) (node (lf 3383707) (lf 1130507972423172152) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1812045835) (lf 3391835) (lf 6789122472035066576908) (lf 1812045835)) (node (lf 1080961228892078224) (lf 123154362794074) (lf 8560117997202043240474) (lf 1080961228892078224)) (node (lf 8265082710607389065360) (lf 9298239976024551850036) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7315497005) (lf 1135033558256894042) (lf 7315497005) (lf 7315497005))) (node (node (lf 83572884127876) (lf 94566926155820) (lf 6789095451536813932558) (lf 83572884127876)) (node (lf 16711622809) (lf 8264952087519248678956) (lf 7674674288259443916838) (lf 16711622809)) (node (lf 136903762043033) (lf 918836584202731578) (lf 136903762043033) (lf 136903762043033)) (node (lf 2023635) (lf 1130522263255973902) (lf 2023635) (lf 2023635))) (node (node (lf 6375612439) (lf 1144013270459334708) (lf 7231817312605183361044) (lf 6375612439)) (node (lf 1026932878448541828) (lf 1080962874132037678) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6510338129) (lf 8265105227498765598796) (lf 6510338129) (lf 6510338129)) (node (lf 1121531563521933496) (lf 1130500274231050272) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3825541157) (lf 1008918475777507404) (lf 7010483406417541988374) (lf 3825541157)) (node (lf 1062963875027697860) (lf 1144037459110920238) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 62129454243941) (lf 1035945568885194836) (lf 62129454243941) (lf 62129454243941)) (node (lf 3522847) (lf 1044939574134726718) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 286739) (lf 3162407) (lf 1130525565414785092) (lf 286739)) (node (lf 11879653543) (lf 1080976069681348684) (lf 8191075027137100775446) (lf 11879653543)) (node (lf 1062963875027648652) (lf 1135039055815114798) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 66527500738633) (lf 123151745499220) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10403045515) (lf 3318163) (lf 8191075021639542636556) (lf 10403045515)) (node (lf 12282405043) (lf 131950321729626) (lf 8560145018799807512602) (lf 12282405043)) (node (lf 1728595) (lf 7527109351664846848054) (lf 1728595) (lf 1728595)) (node (lf 16980484325) (lf 1135043453861691482) (lf 16980484325) (lf 16980484325))) (node (node (lf 5838921751) (lf 1008900883457245228) (lf 7969687072256372719630) (lf 5838921751)) (node (lf 11585104751532957909018) (lf 7527091331768779194412) (lf 7969849215037097885734) (lf 11585104751532957909018)) (node (lf 1117015867454570648) (lf 8855355991966666555450) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1859763) (lf 1022401787740766228) (lf 1859763) (lf 1859763))) (node (node (lf 4228079639) (lf 927841587722567734) (lf 6125039689778361270292) (lf 4228079639)) (node (lf 98530627489893313900199942) (lf 927841584031383598) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6510338129) (lf 9371909871923351961676) (lf 6510338129) (lf 6510338129)) (node (lf 2056315) (lf 1022425977802244128) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1597603) (lf 3375413) (lf 5460875833932270125068) (lf 1597603)) (node (lf 12550758563) (lf 1035941173053407310) (lf 7305739397988488773654) (lf 12550758563)) (node (lf 114912858267791) (lf 9297996781644673400884) (lf 114912858267791) (lf 114912858267791)) (node (lf 9150666052579048063176) (lf 1135032458745249876) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 81605370723237347941498886) (lf 3457387) (lf 8560117989505461846028) (lf 81605370723237347941498886)) (node (lf 12416622741) (lf 1135030260326170720) (lf 8560036935707285307424) (lf 12416622741)) (node (lf 1761367) (lf 8486421108292781178934) (lf 1761367) (lf 1761367)) (node (lf 16175194343) (lf 9298276031209849946212) (lf 16175194343) (lf 16175194343))) (node (node (lf 3825410069) (lf 102263507337262) (lf 7010501416418004992014) (lf 3825410069)) (node (lf 138550948823212) (lf 918828887621337132) (lf 7674737351848366751806) (lf 138550948823212)) (node (lf 6510256205) (lf 1144016568389894202) (lf 6510256205) (lf 6510256205)) (node (lf 16712114357) (lf 1022405086409916438) (lf 16712114357) (lf 16712114357))) (node (node (lf 794657) (lf 1116992772072472630) (lf 7010510426915794632724) (lf 794657)) (node (lf 5973286983) (lf 1116994970222805038) (lf 5973286983) (lf 5973286983)) (node (lf 123709958062240) (lf 9150621000632472748108) (lf 123709958062240) (lf 123709958062240)) (node (lf 140204310388959) (lf 1130525563267301412) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1237127) (lf 3473723) (lf 7010429357724455305228) (lf 1237127)) (node (lf 130304007577741) (lf 125353251864660) (lf 8560262110191096102934) (lf 130304007577741)) (node (lf 1712209) (lf 98962086985780) (lf 1712209) (lf 1712209)) (node (lf 614443) (lf 1144031961552732246) (lf 614443) (lf 614443))) (node (node (lf 9731956877) (lf 3449251) (lf 5903624714399380570126) (lf 9731956877)) (node (lf 101717107859607) (lf 1135033558861054054) (lf 7969876233336327274528) (lf 101717107859607)) (node (lf 135804250415255) (lf 1144014369366638646) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507057856689) (lf 1130488178260787212) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1269787) (lf 126452763508782) (lf 7305766415188206534670) (lf 1269787)) (node (lf 139650796044470) (lf 1144008871808499756) (lf 139650796044470) (lf 139650796044470)) (node (lf 69825498701911) (lf 9371954898024021098554) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114800375) (lf 1044959918186889238) (lf 17114800375) (lf 17114800375))) (node (node (lf 88255274378863047984037892) (lf 102263641817146) (lf 8191210134026410508308) (lf 88255274378863047984037892)) (node (lf 15638077641) (lf 1008919572671741998) (lf 15638077641) (lf 15638077641)) (node (lf 130307766132901) (lf 8486466157483194499150) (lf 130307766132901) (lf 130307766132901)) (node (lf 8389533793) (lf 1130507971886301232) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 1384581) (lf 3244369) (lf 5903651734897633214476) (lf 1384581)) (node (lf 26941189365777) (lf 1008923973201428566) (lf 7010510430214329516058) (lf 26941189365777)) (node (lf 132506252353743) (lf 8486511179185817124916) (lf 132506252353743) (lf 132506252353743)) (node (lf 9224444023323630321834) (lf 1035951066443415642) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14161191059) (lf 810742499852582956) (lf 7010438366023221690382) (lf 14161191059)) (node (lf 11511308765289750265880) (lf 1144052852877934716) (lf 7969849213937586257956) (lf 11511308765289750265880)) (node (lf 66526426882121) (lf 9298167919530025418806) (lf 66526426882121) (lf 66526426882121)) (node (lf 811091) (lf 1022407284896333838) (lf 811091) (lf 811091))) (node (node (lf 221197) (lf 963869285229969460) (lf 6789077440436839301140) (lf 221197)) (node (lf 14161584323) (lf 9371972904725949218860) (lf 14161584323) (lf 14161584323)) (node (lf 140202833862871) (lf 9371873843126332932172) (lf 140202833862871) (lf 140202833862871)) (node (lf 8121032761) (lf 1022435873004388378) (lf 8121032761) (lf 8121032761))) (node (node (lf 127005875298467) (lf 927853682350473292) (lf 7010456384819777716246) (lf 127005875298467)) (node (lf 5436448837) (lf 1135024762163740718) (lf 5436448837) (lf 5436448837)) (node (lf 131407277777063) (lf 8855473096552094679118) (lf 131407277777063) (lf 131407277777063)) (node (lf 3326217) (lf 1022435875017654328) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204357) (lf 3440941) (lf 1022435875957178438) (lf 1204357)) (node (lf 12416524453) (lf 1117004866834595916) (lf 7010501420816051503126) (lf 12416524453)) (node (lf 44535523106831) (lf 1144052852273938478) (lf 44535523106831) (lf 44535523106831)) (node (lf 136905372803303) (lf 136347495645268) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624369291) (lf 3424613) (lf 8560027917512914272268) (lf 13624369291)) (node (lf 12282388627) (lf 138546787336197) (lf 8560226083593100328986) (lf 12282388627)) (node (lf 6107586579) (lf 837769592289312822) (lf 6107586579) (lf 6107586579)) (node (lf 15906480301) (lf 9371972933313251541088) (lf 15906480301) (lf 15906480301))) (node (node (lf 118209782145171) (lf 1035922481355735084) (lf 6125039686479826386958) (lf 118209782145171)) (node (lf 12819325099) (lf 8264961094718503436332) (lf 7010591507102250238000) (lf 12819325099)) (node (lf 6376087579) (lf 8265069188806141919290) (lf 6376087579) (lf 6376087579)) (node (lf 8389599349) (lf 1022413882368851988) (lf 8389599349) (lf 8389599349))) (node (node (lf 6375858203) (lf 963870384741597238) (lf 7231844334202947633172) (lf 6375858203)) (node (lf 127008023060679) (lf 1008906378532012078) (lf 127008023060679) (lf 127008023060679)) (node (lf 794705) (lf 1135019264605634636) (lf 794705) (lf 794705)) (node (lf 1007675) (lf 1022439171941974048) (lf 1007675) (lf 1007675)))) (node (node (node (lf 172037) (lf 3408183) (lf 6124958620587021942796) (lf 172037)) (node (lf 26941055082509) (lf 1117005966346223694) (lf 7231979443291280621590) (lf 26941055082509)) (node (lf 113813078204559) (lf 918833286070501428) (lf 113813078204559) (lf 113813078204559)) (node (lf 9150666052579047833768) (lf 1135033558256894036) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 113259362508934) (lf 3457393) (lf 8560145011103226118156) (lf 113259362508934)) (node (lf 1499191) (lf 1035953267547095140) (lf 8560081971703559094304) (lf 1499191)) (node (lf 52232641372183) (lf 927841584434233398) (lf 52232641372183) (lf 52232641372183)) (node (lf 16040911055) (lf 9372026979807314968678) (lf 16040911055) (lf 16040911055))) (node (node (lf 5973155865) (lf 113258623778862) (lf 8560027918612425900046) (lf 5973155865)) (node (lf 69823216705591) (lf 8855355984270085161004) (lf 8191291221909447508030) (lf 69823216705591)) (node (lf 794701) (lf 9298122885732774887482) (lf 794701) (lf 794701)) (node (lf 1135043461982748852) (lf 1022418280549646358) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 123156108083344) (lf 1135007170716205110) (lf 7674638249566820237332) (lf 123156108083344)) (node (lf 7047028805) (lf 112155823800366) (lf 7047028805) (lf 7047028805)) (node (lf 827491) (lf 9372026965513663807564) (lf 827491) (lf 827491)) (node (lf 1148555360443678910) (lf 1022418281623388198) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 598021) (lf 3547567) (lf 7969660049559096819724) (lf 598021)) (node (lf 8707655931444491223180) (lf 131950321729620) (lf 6493974574551758274586) (lf 8707655931444491223180)) (node (lf 62128917192783) (lf 1116991671688134708) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056429) (lf 9298167937122211463254) (lf 2056429) (lf 2056429))) (node (node (lf 10805715085) (lf 3359103) (lf 6789068429939049660430) (lf 10805715085)) (node (lf 105015642742935) (lf 1135039055815114757) (lf 8191291205416773091360) (lf 105015642742935)) (node (lf 135804653068439) (lf 9150548930943806783542) (lf 135804653068439) (lf 135804653068439)) (node (lf 1085498367919587504) (lf 792710506875322380) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 6107389979) (lf 131950455947310) (lf 8560145012202737745934) (lf 6107389979)) (node (lf 12819308721) (lf 8855401020266358947884) (lf 12819308721) (lf 12819308721)) (node (lf 8523620447) (lf 9150666026733141884986) (lf 8523620447) (lf 8523620447)) (node (lf 17114783975) (lf 1022408385213284378) (lf 17114783975) (lf 17114783975))) (node (node (lf 6641602578041397330052) (lf 1026922978682372154) (lf 8560172037099036901396) (lf 6641602578041397330052)) (node (lf 6107537483) (lf 1144027563506122798) (lf 6107537483) (lf 6107537483)) (node (lf 134705543946405) (lf 9371909873022863589454) (lf 134705543946405) (lf 134705543946405)) (node (lf 1729450434685173856) (lf 1130512369932877872) (lf 1729450434685173856) (lf 1729450434685173856)))) (node (node (node (lf 1646737) (lf 3473751) (lf 7010456379322219577356) (lf 1646737)) (node (lf 11216124826914660876304) (lf 1080981565829988359) (lf 7674638252865355120666) (lf 11216124826914660876304)) (node (lf 132505178579145) (lf 8486529193584326639668) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584194637) (lf 1144037459110920282) (lf 7584194637) (lf 7584194637))) (node (node (lf 12013756563) (lf 837764097616855084) (lf 7969669057857863204878) (lf 12013756563)) (node (lf 12416639145) (lf 94564040163372) (lf 7674737337554715590692) (lf 12416639145)) (node (lf 103972048106303450790821912) (lf 9371981917422762115126) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2023669) (lf 1130507969604599822) (lf 2023669) (lf 2023669))) (node (node (lf 172045) (lf 1026919680013271092) (lf 8191029990041315360788) (lf 172045)) (node (lf 55530236715075) (lf 9298276000423524368428) (lf 55530236715075) (lf 55530236715075)) (node (lf 123160269340878) (lf 1026932871938080844) (lf 123160269340878) (lf 123160269340878)) (node (lf 136905775456473) (lf 1044959918455324698) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1035927981128999046) (lf 112155823800327) (lf 7969687076654419230742) (lf 1035927981128999046)) (node (lf 114912724082885) (lf 136347495645230) (lf 114912724082885) (lf 114912724082885)) (node (lf 135805189808295) (lf 9372026966613175435342) (lf 135805189808295) (lf 135805189808295)) (node (lf 3326221) (lf 1130512370872401982) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204359) (lf 3440943) (lf 1022435876628267088) (lf 1204359)) (node (lf 15637881001) (lf 1144026464598868044) (lf 8191102048734865047574) (lf 15637881001)) (node (lf 100949364644900102929465414) (lf 8264961099116549947444) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136904835915945) (lf 1035951066443415636) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 112711552868493) (lf 3408231) (lf 7674638245168773726220) (lf 112711552868493)) (node (lf 1482805) (lf 139647037456474) (lf 6125057710773940551712) (lf 1482805)) (node (lf 5973385299) (lf 9297996782744185028662) (lf 5973385299) (lf 5973385299)) (node (lf 7584211023) (lf 9150666047623862812768) (lf 7584211023) (lf 7584211023))) (node (node (lf 963870386017198214) (lf 1135001673023848492) (lf 7231844330904412749838) (lf 963870386017198214)) (node (lf 9224227823600260169882) (lf 7527109346167288709164) (lf 8560289146082511536176) (lf 9224227823600260169882)) (node (lf 8389402715) (lf 963872580610719802) (lf 8389402715) (lf 8389402715)) (node (lf 8389566565) (lf 1022425976996937748) (lf 8389566565) (lf 8389566565))) (node (node (lf 6375858191) (lf 1008906378532012037) (lf 8191075026037589147668) (lf 6375858191)) (node (lf 7896134315035445444742) (lf 1135007169977434158) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 53332287299617) (lf 8855446073854818779212) (lf 53332287299617) (lf 53332287299617)) (node (lf 2072701) (lf 747687706351681572) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1220741) (lf 3178809) (lf 7969633027961332547596) (lf 1220741)) (node (lf 11879686315) (lf 117656670355540) (lf 8560145016600784257046) (lf 11879686315)) (node (lf 131405532684431) (lf 9150503893848021368884) (lf 131405532684431) (lf 131405532684431)) (node (lf 1007725) (lf 1144046255204073556) (lf 1007725) (lf 1007725))) (node (node (lf 3288473615) (lf 3391859) (lf 7969885229540465754124) (lf 3288473615)) (node (lf 31339772698647) (lf 1135032459349426276) (lf 7231979448788838760480) (lf 31339772698647)) (node (lf 122610110882003) (lf 9371873831031705026614) (lf 122610110882003) (lf 122610110882003)) (node (lf 7584161841) (lf 9298276037806919712880) (lf 7584161841) (lf 7584161841))) (node (node (lf 14563877015) (lf 117656670355502) (lf 7674638246268285353998) (lf 14563877015)) (node (lf 4228309039) (lf 9298086849239174463532) (lf 8191291225207982391364) (lf 4228309039)) (node (lf 1024085) (lf 1080966172667232314) (lf 1024085) (lf 1024085)) (node (lf 8121147479) (lf 1130507970141470742) (lf 8121147479) (lf 8121147479))) (node (node (lf 11476967587) (lf 918836587625283642) (lf 7010591491709087449108) (lf 11476967587)) (node (lf 13490512069) (lf 1026932871938015278) (lf 13490512069) (lf 13490512069)) (node (lf 1859779) (lf 1008919572671791182) (lf 1859779) (lf 1859779)) (node (lf 8523849849) (lf 1022425978204897318) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 79791760605869320014184452) (lf 3211591) (lf 5903633720499123699724) (lf 79791760605869320014184452)) (node (lf 61026184060943) (lf 138546787287045) (lf 7305631313796454940698) (lf 61026184060943)) (node (lf 101553901283135817486237712) (lf 8412679166894570913844) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056431) (lf 8855473100950141190230) (lf 2056431) (lf 2056431))) (node (node (lf 14027071633) (lf 3473791) (lf 7969660050658608447502) (lf 14027071633)) (node (lf 9076653869361651925142) (lf 1144046255204073477) (lf 6789149506826970382372) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 1026920777310224438) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1085497268139327664) (lf 1044959917515800588) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12483518602) (lf 138547525812270) (lf 8191246159524894654478) (lf 12483518602)) (node (lf 1515681) (lf 1026915279752085548) (lf 1515681) (lf 1515681)) (node (lf 69825364451407) (lf 9372062984415078187066) (lf 69825364451407) (lf 69825364451407)) (node (lf 16577781943) (lf 1022418280818081818) (lf 16577781943) (lf 16577781943))) (node (node (lf 8412526040113757855876) (lf 1080966172666970119) (lf 8191291198819703324692) (lf 8412526040113757855876)) (node (lf 13758980235) (lf 125351037141038) (lf 13758980235) (lf 13758980235)) (node (lf 9003056068993060733092) (lf 1080977167783510094) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3482023) (lf 1044959919931719728) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7379454317793767374980) (lf 3227993) (lf 6051252709085342334988) (lf 7379454317793767374980)) (node (lf 132503030833297) (lf 1135024762902249558) (lf 7674674281662374150170) (lf 132503030833297)) (node (lf 132506252353737) (lf 8855473082258443518004) (lf 132506252353737) (lf 132506252353737)) (node (lf 7315693613) (lf 1144039658134208602) (lf 7315693613) (lf 7315693613))) (node (node (lf 5704687637) (lf 918828891043889196) (lf 6051225688587089690638) (lf 5704687637)) (node (lf 136901614297241) (lf 7527082324569524437036) (lf 8560081975002093977638) (lf 136901614297241)) (node (lf 136904298930391) (lf 9372062982216054931510) (lf 136904298930391) (lf 136904298930391)) (node (lf 2007219) (lf 1130512367651176462) (lf 2007219) (lf 2007219))) (node (node (lf 6375612443) (lf 1135006071070359604) (lf 6493947549655459119124) (lf 6375612443)) (node (lf 918844288368394372) (lf 98961684070446) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 139652943757518) (lf 1135019264605585484) (lf 139652943757518) (lf 139652943757518)) (node (lf 136905641238713) (lf 1022408385615937568) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3825541159) (lf 112159112249420) (lf 6125039690877872898070) (lf 3825541159)) (node (lf 114912724033677) (lf 1080987063388209198) (lf 114912724033677) (lf 114912724033677)) (node (lf 9076843046387410583718) (lf 117653784674388) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293463) (lf 1130522266477199422) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1335435) (lf 3211569) (lf 1022439175700070488) (lf 1335435)) (node (lf 3959808043) (lf 113258623877198) (lf 7969786155846221561878) (lf 3959808043)) (node (lf 114912858300615) (lf 837768492375031860) (lf 114912858300615) (lf 114912858300615)) (node (lf 136904835899593) (lf 1144037459110920276) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 918828891447050372) (lf 3539303) (lf 7010591487311040937996) (lf 918828891447050372)) (node (lf 11363716797751741530132) (lf 1035951068658057312) (lf 8191093047033168429088) (lf 11363716797751741530132)) (node (lf 5973385285) (lf 7896125297933001785398) (lf 5973385285) (lf 5973385285)) (node (lf 7449927727) (lf 9298194966416557129828) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214797335) (lf 98964972404782) (lf 8191075022739054264334) (lf 2214797335)) (node (lf 16980074669) (lf 8855274919476792344620) (lf 8560145035292481929272) (lf 16980074669)) (node (lf 745557) (lf 1035930175722389562) (lf 745557) (lf 745557)) (node (lf 7852564533) (lf 1130525562193559572) (lf 7852564533) (lf 7852564533))) (node (node (lf 10551960982613441822734) (lf 1026920779524898870) (lf 7231862348601457147924) (lf 10551960982613441822734)) (node (lf 8486466157489704943750) (lf 963872580610506798) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 123710025179297) (lf 8855464088253328293964) (lf 123710025179297) (lf 123710025179297)) (node (lf 139105000128748) (lf 1130507971080994852) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 188423) (lf 3309881) (lf 6051198665889813790732) (lf 188423)) (node (lf 11879686309) (lf 123151745449989) (lf 8560181045397803286550) (lf 11879686309)) (node (lf 8781587041621250719886) (lf 8412643138097551884340) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 909387) (lf 1008923970718351446) (lf 909387) (lf 909387))) (node (node (lf 5435957261) (lf 3539315) (lf 8560226075896518934540) (lf 5435957261)) (node (lf 93696104730988573316399126) (lf 1080990363332509798) (lf 8191210140623480274976) (lf 93696104730988573316399126)) (node (lf 135804653084887) (lf 1035927976699134006) (lf 135804653084887) (lf 135804653084887)) (node (lf 132507192074449) (lf 1130481581190922252) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12416458905) (lf 123154228576302) (lf 7305739393590442262542) (lf 12416458905)) (node (lf 12819325111) (lf 1026915279752036396) (lf 8560226107782356140102) (lf 12819325111)) (node (lf 53332690034767) (lf 8412724206189379584058) (lf 53332690034767) (lf 53332690034767)) (node (lf 8523800631) (lf 1022431474689376278) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013887651) (lf 102263641767994) (lf 8560117993903508357140) (lf 12013887651)) (node (lf 14027399365) (lf 1135019264605519918) (lf 14027399365) (lf 14027399365)) (node (lf 107598678076773038304280644) (lf 1117005965339295822) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 8523817057) (lf 1130522264866586662) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 1384583) (lf 3457359) (lf 7010438364923710062604) (lf 1384583)) (node (lf 91277957943850287122169870) (lf 139646903238740) (lf 8560009910810986151962) (lf 91277957943850287122169870)) (node (lf 123709085573325) (lf 1080962874132348980) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859755) (lf 9372026971011221946454) (lf 1859755) (lf 1859755))) (node (node (lf 1543675923) (lf 3309953) (lf 5903633721598635327502) (lf 1543675923)) (node (lf 1515577) (lf 1135043454465704056) (lf 8560036937906308562980) (lf 1515577)) (node (lf 1777753) (lf 1135007169977729078) (lf 1777753) (lf 1777753)) (node (lf 958515) (lf 1022401787338113038) (lf 958515) (lf 958515))) (node (node (lf 2214813709) (lf 837768495663366196) (lf 8560289127390813863950) (lf 2214813709)) (node (lf 1597507) (lf 1144008871808548908) (lf 1597507) (lf 1597507)) (node (lf 6376054863) (lf 8265069198701746569292) (lf 6376054863) (lf 6376054863)) (node (lf 8121147481) (lf 1022424877887946778) (lf 8121147481) (lf 8121147481))) (node (node (lf 88858040197222780681601030) (lf 1135009369605242938) (lf 5903651740395191353366) (lf 88858040197222780681601030)) (node (lf 44535388921925) (lf 139646433132590) (lf 44535388921925) (lf 44535388921925)) (node (lf 108203214782563847118798918) (lf 8855446074954330406990) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178761) (lf 1022424879901212728) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9597722763) (lf 3440987) (lf 7010483400919983849484) (lf 9597722763)) (node (lf 1466419) (lf 125353251864666) (lf 7305766421785276301338) (lf 1466419)) (node (lf 8855378520966094717072) (lf 9372026952319524274228) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175177957) (lf 1144040757645852762) (lf 16175177957) (lf 16175177957))) (node (node (lf 810731505810817156) (lf 94563637493767) (lf 7010456380421731205134) (lf 810731505810817156)) (node (lf 9150418326558640242840) (lf 8855247897879028072492) (lf 8191183122324250886182) (lf 9150418326558640242840)) (node (lf 136904298930377) (lf 7896125300132025040954) (lf 136904298930377) (lf 136904298930377)) (node (lf 2023603) (lf 1022439170734014478) (lf 2023603) (lf 2023603))) (node (node (lf 4228128783) (lf 837769595174993974) (lf 7674539170375017906196) (lf 4228128783)) (node (lf 1026932878649892996) (lf 1135006070465789998) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 794719) (lf 8412679180088710447180) (lf 794719) (lf 794719)) (node (lf 1121531563521802424) (lf 1022418281220735008) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3825606697) (lf 1026932874152804428) (lf 7231844335302459260950) (lf 3825606697)) (node (lf 936861435992506508) (lf 1144039658134208558) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 66527500755045) (lf 1080981565829988436) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178789) (lf 1044959920871243838) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p36958 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fd655e87790c1e273c5fa8e93287e13f409b8e4f0aa61cec34d87951a8a09943c387030df209d45b18bfb043a0ccc9e981d903ba0b64673543f955250c25fac9cf17ea50c455e85410d962fd44e786251f7e406c3c9943d89fa15c29c0c9cf157a1b2c3128fbf20361e4c2b884fd2861406e80d859b1f213efe0a080d581aa01da77ec7030df20ca4197833305aa2e5a746c333172d2fd62898a5c957b1be432b86f128792a6e2388a130a362972540c1dd1f65273e37c86570de2188c36683c50ef5251637886f9128a1df431186250efe50fc7468793139e39dc54085171d1d2a063c98abd1576195c2809441286211e436949cf8de21be43be86230c4a1dfc32b87bb139e1b4c5fa8a9b08f22a0428e944895032a0453f807695372a6454d8e6500ee11d42908d92939f273c5fac5011cca147470a4a4995322a6c03b49cf949214744e74a49950229fca1849cf9492291ca184945a87e3a34a2282170c46183c3bc82fd139e1e1c32b879506920d5417986d31dfa1eec5fa9381128a29fc4e68aaf1532267c4a1832f043e0774a274bf58f2a016c23c80cd28a63f1c77781ef17ea094c7d94efd8f262af4a208479019a3a3c2cc81ef17fe3bf47fb825b1f7d273ea228623042e50fc74687930cae1e541a4835706aa0bcc7c186d3139e352c675832b17fd273e7c182f30f2a1eeca29847108f2273c53f852113fd514e69f832f19c551467748fad04aa3ecaa27c73b0d3611c423389ff144a19e41e787d4928b01dc4e78045128a51367e38fb304a63bbaa25d355105d273e3c982fd28821e549b989cf066625123f1c32f197913ce27980570fc621e2a24ce091c2a14842388d6ea88f511c3f0487788ba21dca23c8c110cd511632b944386aa1b3a401c8c11005510655d8abd00ed50fe37c86570de21864a1ec6cf06aa1df2a1dc0cd00ed50e628d8e26a86f235ca0e9412a86b050c03b41578f2a05560aa8156a6df13dc26b4e8d9cea4dbc28c8e8ca6df39d455c8ab726de148c6d04155803a0552a19c5571b994dbe37c86610cae1bc423886d30d9a100c10a862301a201dc28081ab26dd50c613d827900ed50be184942b0a2150b616e82d501d204d408941fb83f60712a15c84b109e2212a14c7930e9e1ab43d754158e8a5052436c8c710d9509e4448860a84b050c109942381b201daa10c84f1095507e419941d9162226a9e8c64927a2211a9e7c78f065e4f3aa0dc78f050a0cb41825419872a17c2a0bc0cb0155505608382bea8270e142ef541182c205ac8bd540f8f2a0a2c19f8316a81b118421f540b87a60ff2a04c3c300ed501e3f180569077230441d540590f620fe443883ea807123425947dd8fba2032a00c6830d99136e3ca86a909b54ffe4538648a7fb1aa43d653fb80de01cc0d753f98d521eca9fbc0e90231141e27084b28a07140c0398506a7eb041c19b81dd2425136e1a087b289ab136c37e84d4a7e71aac33353f187b60f6401453ef8b62178a9f6c5b50d5e0e543aa85f8a7d71d443d653e9841608142e948a18b6a16e40f548838fba228432447d98fb2220a9f3c8cd10f94f960128152a7c74f6c46a53e18b6e16e4014481d8b661ca434385d28fab16c432488a30faa205444b88d304c6178c20a87a48faf16c442188470faa1f5c40a8897114e098c2f184130c911f6e3ed881ca7bf17849eec81727b7231c44c53d9843e09729ebc21b04d209729a6d34d0c914f5644d88b110dd4f4e3d293bf04b94f4645888a6a79f0a1418253cd843e0a1418653cb826e044298bc6bb0d6a4c5a9e4c0cd015d4f1e46993c58faa210c18253c3916220629e0c78b043e0ccc13187a5277f206445888d6a77b02c4057801d00d6044a9ddc04903d14ee61738057107a1f8e45687e2a76f0a3c38580ed05ad4ed61b18398a76700e410281b503a5026601a82430131039e07380e50e154ec6088875902254ebe14382d6a75b00dc3938102a757168436953a9896e12fc38553a7806e04ec03b53a58b6a17b433352c9836a0742962c04b06d20f4c1cb4221809208840f543a9a5720ea496052c3a5860e941d192c4a5874b241d592c2a7471a24341862aa74306ec115442d885a4e7c1ce839b08460d8c1fe539f876e0ee41fe442d885a4d129cec7950446199a9cdc6af27330f4c333539783ea07ec94b53958092082403b40fb81c603ea9c9c1ff05c94e46071813b01f54e3e02583bd00ed4b4635b86bb25a14e362da87930e9e1c2a9c5c249270d4e261888150a70f00d404c5385903e20064658800a6ff01249bf5383840a01240da81eca7030124104937f83da004403b537d8092081c0f74855919221529bdc46d00ed4de6186819f26ef210c46687f8a6eb0cc4052819aa6e70bec17e8076a6e31e2c39f833b0f494dbe2d6877f0ef6034c17d82fd0c770f1c03b46358c6a18ec9b6c6ed060a4dae45c88c710894da60708100a6cf1e2c19a935d26ae1e929b2c06b0a094d8e24484e109611206468884088f711ec0378480a6a719f49a9534f8b5e1c7c33b934ea6c316cc2e8535f8eb21c2a9aec78b066a052410e8308a6b70f043bd5359829e0c329abc8d326ab23344215353812608d29a8c28306094d3e0e185c2a69b2334451534b86c60edc392837aa6931e340a78308a68f1f6446c534586d20e7a314c7530f69189e31380750c51) (ReplayFast.packedGroup 6 0x136402487930f2a270c60c895b125214fc492832f1501306602480450e02011c37c804b09b2270c3c9879528a207744d9898115360ccc540c4671fee30647f749c380921e4c3ca8a791386264454089389adb1be437893730efd30660228047095a0e147968edd1e56094c4984a239446046a28ac515144711e423a87868a2b1de4365860f0c4a1454280859d08ce13dc7d2938f008e011460c8a231e5a3d1476e8f3d04a610544984a23808a288c77b8d6d1e01288e60c80470df21c0c02482d91da235b47f48a231fa935b62578d6c9da3011c37c870300920b647e78a231fc5366615b89249adb1e4c50e8a790aae299260cc049008a011c7748f2b1f723f04257841514392fd656687bb153d2a6e4ce87bb1365145633985150f0f15043c38a7d9c0e14cc6c447878f2614b43dd8d908a83145c290851d1ad914563c987870e061be43ca84610a2a011c02482d90a8229f43dd8a9694470adc12989248a8314fc28b8aad153e288c4e5899d06661a8c39d83d1043e07743ea453f92b61eec4a045158f2601dc27e856d073a1454809853f0a821eec7238e7f070a37722a0ce671ba20e1471f453f8a2e14fc28e8db68a7f14fc28e8df88a7f0e1428e8e168a2b1e4c28a853d953614f429f85411b9d2a6e54d8de30aa2394254dc5530aae371228ac7930a2a39bc410cdd10aba38fa28ac7930a2a391c2a28ddc8a2b151c2a58dc282372af430786250bf625144e7865717ea1b4c60c811a87070e0c28a8d990a36387228ac5130a2a35da1c1ce6d1b1e149c70842579076208208dc6f90de21dfc38187870f263b5454d8fa50b76095c08d80cd00ee13f40a0813d070615fc3c98e9d1d7f39b42a98e4e87074f24230842b06fe3e4478f90070b26129470e42579f4a2fc45fd851317b9046e37c86f10efe3bbc38187870f263b5454d8f751f4a16ec12b8ebf023601dc235838304a615cc7ea43838f2615cc780411b80821e4c38186f90eba046c27e8141026e04f416c8ed11dca3bb47758edd1e023b6406081f7056e15b4211802f19da334477b838327713b463c982531f8a3df47ea8f2d016a15b421182b708c20dfc7bc4ebf8df21bc43bf8f750f261c0c3ca8ebf1dfa11ac03b813705b20d1a75fcfa509fa01dc06980d708ea0dfc75f82531efa3f2c7d68ed09d7f3b9475f8ef31f5b162c1f68d989ef301047e28f7d1f963f3c0fb812b00660e8c9dc4f759f4a1e4c38086f90cc2195c3ca81ef059e07ac013801f0046056c7bc857307323dd426e8efc9ef33e94235807709fa15c41cd84449eeb1e4c2b98f011e8a06147b642578df21bc43bf87030f0e1e4c76a8a9b1f4a3eb477482571eea3a747e3807708d602946fa4f759f4a16bc3c38f751cda39f439d85e11132231c46a857f0f493dd67d287871eea3a4c7e3807701ae3de27e3c1411ef3164c7bc4fa58a023e7e23c80769eeb16bc39d85e11132231c46a855b0f492a6e2d7804700922a4c5738ac905b22a6c34d873b12ae26bc55481dd0a824f8c2f04eef8df21bc43bf8ed51f8e0d740a080d700ee01140248eef1f66094c4ab4ed586523b547ba807702820d727bac32901ae0d7260ccc1905e61e4c3ca8f751f3e356419c8ba89f3f0cbc1958c0e9eeb1e4c3ca8e8d992e3a3467c4ed586521e4c38186f90f2a011c0248ae713c20b7419789ae98332af43bc865717ea1b4c30786250bf625142dd89cf05f20bf41798c191daa4dcc9ca8ac9135e255c0ee83491f653b5632b86d30cc6034c06b8479019a093c1a493b31f8e3fdc7d98f831dde16641298bfa983316ec0eb8ed500ee035c60c4ed592323e7c4bc4c198b76075c2d787930f0e1c0437c807701a611e423584751daa0e747ba8c19020a3e947cf8c8527a631e27d2cb6927a62dca7bac7931eea3e7c5ae8b730aae2cda7bac793190a318c2ab8c429dab1c0437c8ed5020a306429d84d31df9306616f87930f0e1e548108f751f3e321463c873b18313e7e0e183491f3d3dd63ca8c271a8a070c7d285991ee9306660c821d0f0e50f415e93c5105d50f666f8ce70a2a32aa60cc283050a3062810cb2116d22c4c5b9873f050a1a6c3d282bd11aa3e9e46388309dab1e4c38086f9287a13642b68fa71faa40847c88ed5045e16645b1543d8e021be429d84d71df950de38f9433918e22e437647f191921fc277ec7931dfa3a2c6fa85511cc53bf677e94331c893bf62a9855d1bb52fd655e89cf0df21bc45fa877f05fa3bf29e9c73b0d3613649e984d6a7c74f8c3d253d38a760e043d293e30bbd3bf630786f90de21dfc77e879505e60d3ca18937d13c22b244ab89af15030ccc540501ba83a211a77ec79315ce0bf4a184bf5957a18943658bf5139e1e4c5738fbf1dfa3a7480d827b287a01da9c0c32b19f112c63a084b127aa177a80dc7931d16198432b901b0a7e14f46fa8e630876110427e80cb271d3bf64e7879317ea2b9c280943097eb2af43bc86cb0c1e18942fd89450b5e273c330865717ea140427b938127a650c439e87870cc2195c3ca80450092012c4f08ac91dfa10fc34d87a5286e28ca432c8650fd7232c3f553d394ee50c29c0c53b2702154c2ab8a771b9a01dc0658440a70314ec5498e4500ee157406584411bb52fd655e86cb0c4a273c330865717ea39b454993810a76152c2a38ddb1c8a110427e80cb00ed)) (q (ReplayFast.packedGroup 6 0x1d0c0ee85e1112e23344218f2d12ee1c9c17c82ad051209fc4ef8f2b8f1e087c7954f2d806a00e40e18281122e09d412782190446277c3c78f2b86560c1278fc03b13462adc0328063006a00e43a682f3069a0b5437b82870efe25dc0e189171e0309d4127865b0da63bf62d181ae9ddb0a74774c891116220aa54dc0ad0c1e2b1c01b803500b2004401c806712aa07ac7768f01015a183c5638037006a00e477e803b13462adc38f80ad0c1e2b1c2fd85af05e63c7c54d835d122e0ca41a1833f0cee086c57289df0b821e2c1418ee911253c7e38f85af04ca09d448b867704363bdc2e04f0192ee1c9c3f08efd935607748cd908b02d24a5a77bc2311de7223c463880e9ddb02b43078ac712aa1a7c2fd803b13462adc2d7803700723bcc4bb872705f21f8415689ab06420c6413f874303ba245c4ef85e104361e3c1958eec9de702b43078ac70d3e17ec01d89a3156e16bc01a80390386245c13a824f0432088c4ef878f05062a6c4d5874303ba0cac777c5e11ddb406c1824a9b8d3e0bcc1ae834315ca1cec54d855b15213bae32d86d29dab4f0c4234ed1a2260a6c8634d6da6d61bb255ec5650b551f8601b8039050e1f82130c69f0e8607749ef8260815b00e40568abd0de616d456380590022019c4aa81eb1f2a077476a4abd815a1954367803b13462adc37986fb0efa2af413a8916957b070c17c89768a971aac23386cc869f0bcc19f82d485870b0c01a8039205a02ec88642c3806a00e416140ad8a9602b4563834f0e4e25dc52c803b13462adc01b8059002600e403480f71ada467c55e83730732284435584610d9935b64bb81c3122e09d42f14a818d521eba2f1c03500721b3c32d824e8a9702b402c801100ce07aa161c0b5016641da056c34f14b21bbc01d89a3156e0194034811b0d4e17c436680ad08461184233839527fa28445538a750a0a2b941b9854709c24cea056c0ad13560d3c377855d0d4e1b3436785f10dee003402c8011002601a408d8a31072e178c55382c315ca152c1798a8104ea1e0c33384c504560cfc16b42c3a7fa50a425e82c30f05178e27b82f30f0502b61a786ef00b2004403382af0bc62a9c0568ac703d21572056c2af14b21bbc01d89a3156e01940078059002601a408d85db015a2b949fe86a90ad2159c366811114620e6453a8471020e0e145088373247102b639389770076268c55b806300ce019415780690bb64dfc0068059002600e44aa8ed10d9e1b3413a8467122e28c41cc80ad1ad93b464aa806300ce019415780690bb64dfc01a800d00b2004c01c865b0d5628c41cc80ad1ada245c13a824e9adb086c33b81c31ad9178e157834f0e4e25dc377803b13462adc2d78063001a0164008803900ce046c4aa81e90aba2b1c0ee87430d3e02a419b8eeb15ca1e2c2a787a511ae22c440c889b1da2178c54d86cf0702245c355821b0cee070c6b68a309dd71aa4367834b0f5d3ba6a1083049dcb0a6c8d44edd807200ec96b93010b7a4bea2aec6a70be50d3e08d855d15ca1d1c354877d0d9e0d3c3d74ed18d36099413a8955122e0ce40ee821b04b915762ae8a310d561b34230846714222a9c2938a588abb3b442a5855d154e29d476cc74b09ee1dea768c6a112aa3b4460c89ab0e7e09d454d4ed18076268c55b80590022019c48b8ed1158e1d2435385f30efa0bcc0f44ed5983226aa768c06700b200442ed81eb00d2004c20483990e7619dc4aa821b001a018c05686a10f1600e460c89ab067207746b687d703864f3c4bb831913bd35b639d86a10f160ce40ee912325ba104c3ea4c1985e61d343be4abd806e00e48d291a10bba466a4d1c5b313452a6e01a8039064225dc127878b0432088c4ef83330f4a0a0c9e34a819462111c01a803900760f2c332865d13462adc2d78a9b0c1e1b2c12789170cee1a843c589550436192445188cd10b6234c540841691332264463885c953700ec32e89a3156e16bc32c83cb0d421e2c3678275122e255433b821b0c92229c45488b11112235c430841707022a043a485f095032554350878b00b200440338ac703d61cec1c287a514ea0ca419983390e96277c4d582f314470a2c16a49a38e4a18642e8411b823600d401d8661080a268a4e7c2f90559268e4e789a31522146c52c49a38a66268a4e9c8b11121273e50889f70a3a268a4a2c9451345241e48d87bb120d270e4bd87bb12d9268e4f6852114752516299851d13ed1f8617982ac8f0f23043f080568a7f116c28ad44700ad046e4a28abd0236145429f86570da618944e787030df21bc413a827b28624dcc3bf8501027a1e1c1568795064d1e1e2dd866103a2009c1bd83fd0f0d03567df80d50efd1fd646487f49323140403b40d5827e035229fc6570da6183c2fd85af06aa14fa4c4c8cd116e1bb229fc661008a195c025843f0092011c3c987030df21bc43bf82d90a7e26247988f2b05660d2c79b49898cc2011432b804b087e1e4c3ca8989146a26ec1978991056e0d2c7ee499180920d2c7d94989931201240228991056e3eec2078ee893233f942078eec9313012c0248fe3056e3ee229fc4df136626544d189890d36155c54d84f7132212341c284b08a2b251408d8abd0c1e273c37c86f10d9614543bf8a231ada0bcc1a48049008a1e5429f89d31292268c195944c8a7f1c0402386f90096) (q (ReplayFast.packedGroup 6 0x196c369883108e2119c3ea8f751082211c42288d11162231c44588a7117216fc32486ed07c6126c4f647d58d461cfc4e889b5137207741e687d490631a8c39f85af0f1220c47ba88470f7622c454e889b112307742f048318f762722133c05900ce004415781e91e6e076c3a393fd04ce3ee44a242678ce60a04194878904ce087c7ba8845118e20c4448890d03ba1d0c34f87d7282a23e42b58900912300d401c803b04ea093c33284050a6214e44fd42678a622722015c1db112200ac4ae8343130d00ae33d83290f1200ec4d1802b0eba1c6c45b897f133e2384491821f05063dd42d781c310822344445880d104e17042e18231053a0a8410083af04ce241e09393b8916f0ca401d89a30686270c4c983290f12070c45b892705060874182884111a2241c49948b7865222dc10d81c30b5e1c6c33d87891f72273c1418f7510822344445880d120e170c11a8a9987da27b24e7c9b50a6626f245bc1c30076268c194834313861eec3c489c9116e0a0c42088d1120e29023eec7dd1081270e55d81c3139d22460ed88910f42233e1618035007209d41278665119d260e37a84bb0efd233e01a803b080a2512448c89112f60d0c4ae48918652210c1a18539119e3de2421c03b13462aec48d82750bc63c7c2fd88431595076e0ed8727051212720edc05900ce0044034801300ca3f3c0f48f37007200d47ea803b1346076c7e5898300b2019c00881e9006a00e401d89c315321cfc448891f12de25c4351821b067216bc0ee930325b242442de822f0bc23f769ee825c91230164033801103d200dc01a80391122250c557833903ba4b6484891a7045e0a6c97a835525f1224639f867b00b2019c00881e900ca018c007800d038602a4088833b05021c6c01c92d9224e483c15b829d25ca22441aa825325c122462d78789105620b4458884f112222fc2e186ed093624ca54cc03912b225ec55d8acb0386077419b92d8938700dc01a88e31236243419c81dd212205bc8d34983807200d47ea805900ce00440f48063001a267c4ae89b1124623ac33981c30d46086c4c1823101520cf496c8253224d260e0e187170ce616bc3c4880f1026231c427888f1156170c32487bb07c62664467cfb91305076e02c8067002201a400980651f9e07a479b803b13461d740ed803b134601a40338013002201640328fcf007200d47ea81e91e6e0d047f188cf1327291c3dd853315323ee44ff48cf8076268c03480670026004402c80651f9e00e401a8fd503d23cdc1a08fe3001e044416188cf130f25944e185331f722582467c73f001a018c02c80a9065200e414081c31fba261c4a386a3119e1d2c535810721c20d2c129920c919f1c5c33985af0f123f947e288d1116a233c37687a5090e14ec2b089929fcb1c5c2d787890dea292c48388d1116a233c37687a5091214ec4c9c54f14d64dbc54e498785021cfc1948037006a00e434d81dd130e1d2c49b810720b245941a6816923e9261e38b86730b5e1e244c98fc511a222d446786ed0f4a121c29d8561130d3f162d7888b104e170414e85fb05be1df24c9c7170b5e1e2437a8933120e234445a88cf0dda1e94244853b130f153c49b936f127d241e38b86730b5e222c41385c3094a0a82161c8fd120e14cc7dc88f283b700e401a8fd506823f8c007806500b2044400680630152019c00881e90f1200dc0158013007601a44cf88e112ba248c47589a10ce61c5c351821b03861cec7ee81db13261aac4c38399014a44a4870912b21920d341a4811d07460b0c9dc912493270ca47e288d1119e1e942ad89929fc7003c03280590222003403180a900ce00440f4803912b225ec55d89b112362b2c0e181dd1fb93cde2da8f369fbb482c891834d02f24a5a7eac2750446093a7e7c74d05e60a2c19f834f05ae22840f5860f0d4e1b343c185f1098a141423383969f971d1c5404fc7820e231c41882bc9f8b16bc445880d0b8208c47e0c5fb04ca1b3a7ddc82b102322c44084fb9806a00ec23884069f67058c7a44fada49e46240b1907a92cf25c44af800f001a016400980690ace15a44b4815b0736259c4b1814f014a0e148814f978d56119c2214f7d83ba4be27bcc53113313dd610f93509e7b493483c8163230d3cde30787490ab93cc6202892a846f08dc3334f2d8d56119c3694f1f8c1e3c0635386ce95370d1454049cf8ce616bc38d878912b2278c10f8283060a2104468888b104e170c15084a514bd217e458885e916f22dc14189c8916f272449f821f0609210e33985af0e361e2401a803b13c6210c4ac821f05060c141e5884111a2222c2df83e3080a2852421c9e312b2087c14183050d3e4f4224ec0370072273a056ca9b015a183c56385fb0076268c55b85af006e0164008803900ce25540f5869f10863c044d5874303ba3e5c96d919b0bc2225c46688b7093a1c9c17c82ad05120d344ef832b25b112763078ac713561d0c01d89a3156e16bc4bb871f05021bb424e8a589e033c044bb87e18e4e1f82780c2f30e9a25540338059015a183c00881eb108617ec01d89a3156e16bc38f834d05aa1bdc13f828b0efe277c3c7821f1e02245c33b85c11116223c44888d1118e22c4420880f10560c2c11a816305413c060328063006a00e47804843815a183c563869f0bf600ec4d18ab70b5e00dc01c8f1f1356) (ReplayFast.packedGroup 6 0x1eb27e2c0cb015d3e9610d88ae887b196421e4f7586c60e6a421c71f1f891f5642187d495371e2c9e947d78d4a1f5a4e7c0432025261e3c7942e93071e3c9bc4909808a401a224c5b30891237e1478908896316c425848d188ee3e9231bc89b285918d631b8634919b0cdc7e745d18b661742130c5b104c1232e3a0941291931a8c9e0442d809610b2463c78f26b123163c589ce91831bf44c148bf8f262a6a45ec78f1ee90d3e145834e91771d2c4c341fb806207ea458c69927ad22b602393bc914b0cac9e6488d81024e22184c78f061116fe2d785be8bbf16c42ef41c78062071a0e4c0310391071601881c486eb00cc1ba4095805a0252084c03f0211029e01e80a683c301040f041e38082078a0efc04103bd072e01881ca8713010c1c4438780860e1a1c6c04307190e2e021838a8bc316c42f04889919a223242cc8d11149202e456880a904722b4411484f9182216241ac84f106920b6427882c9027213c40947fd909e1ff2438c88910e11fee44487fa915f22c49ff488f916222ba443c8c7118920a6463882890a7231c447484d909a214a434c84d10d120964438824900b221c40248b5910e237a428c8cb10a11f4646487d0900f232440346ed917e1bb2455c8bd0dd922a645d86ec914b22d43764649915619223f3c8a90c911f96452864880af1f9c02b47df8fca015a3e9c7df00ad002e3e9800a9097212c42788db0f4947d62ad8335029e0c1c375878b0612191c37286410f4a475e469887d919a21f428843058f1e0c12186c78f06190c1e3c7830686171e3c18547a58f161e92288c78d0a2117062d785c08b8716bc2e1436980960da27f1c0451fc5474602393ca9f971e4c7e54a818f262a0224ec7270939468602294168abb16d42ae494588c225120f4c68303d13ee63418fb882371e4408d519f8f264fe28c3c79327f945963c993eaa257011c9d85129840a4eea04cc0d1013144962d993e8a247012c9da5117808e4fda870c2052591422e01b939081f700dc07d41eb809207aa0f6c04903d907c602481f08737012c1cd439f80960e7a1ccc04b07310e5e0258396873b012c1ce507980964d123d8c7930f611ebe3c987ae8f671e4c3d947ad8f261eb23dac7930f6918a63c9862883df01240f741d18072074218bc795062d027e01a809e813700d404d4101806e040207ec03701f902c602280b08bf316d42fc5077806e4da2089c0470225045602381148233011c08c4117808e045a057c045015d02a602280a881570114055409d806a0272050c035014103fe01b80fe8223011c0884103806e040a2e9c5b30ba5175e2d985d68bef16d42fb45f58b6a17d22f9c5b50be517c62da85f0839f00e40e741d78072075a0e9c03903a5075601c81d486f300ec1bc437780760dda1bec03b06f90dee01d837a86ff00ec1bf45d58b6617522ecc5b30bb11e7e3c8879e9fab1e247ea4eef8f123bba4d1c67f1345228602488a0a0b300ec9a5502d868205523e8c7d10015404e0629012a0433b541315013874a14fa803c0a901123fde04586669fdf415c8b1816323bd3fa62488493005121863c586a108321e949a3886086d30da41cc4fe58de61bec3bd4fe3811602aa7eac78d0f1e34ea7e7c6a30ac602949b893bf04c53f0639286190ef53de633b81c304613cc62a7855b1cd93bbe3c6878b1d152a763a586ab0b6a183ca0c49d1809613524e7c69f0e761e92224c5b90cbe074c12742f7879a112420c42f585ee0bd22e8c72526b617423c2c10d12191e0e3c186ef0f09270e2d6899189fe2642235c46b1aee147c6c74993826e04d43bf498789fa13624a2c6ab07a61102486c4fd09a9242644d802301d207ac16e48f98e9a226c16e82d5285a043417ac2f500ed23860b5816d20a1233e94f919705364ad245cd07f116f05bc8c648a7a3ae436420791d091474534997840f2651226e023804905b9225687a902b02c6431a448d11723fe061492a4841a21243640b190388937005400b815288d714d42918e1083d31aac23086d283b71aac23586d2815b14dc52f402b815a00ec4d180590022019c08d81db00561c9c17c849d0fc209fc37f81e906421df479b85fb10820ca47e5884309362244491832f12b12246199832b1361210e47588e3065623ba420c7890faa126c10e8305108e22c444d88410a6e24ca420c841133e2abc418c5b1106121062d78819106214dc52548318d3e1d0c44848198a6e262a24dc67b0f1200d401d89cd124e25fc4e885af0e2e086c0ee869f0e86178444a889711a2233444588a3093616fa3eac90d11d6238c47785b10d3e1d0c0ee821f1ddd0866468884126b900ae08d80ad03b600ac1338218893719241e583e3080a26d210ccfcb119d00ae056811b03b61e2401d89a300b20044033832900560abc0f48f370432247c4b7895f12e216bc339821f050a0c140ee87430d3e211c3eb88b112c6206444d86ab04ba3f042f042c38bf61b3a10cc11b015a076c015821904cf08b4193421980b2019c00882af03d23cdc19481db0f1200ec4d18219128627344848aaf1eea09d42d881dd0e861a7c42385e3116217ec44d85e0843300d401c803b0432238c13a824f0cca14e479842198ce616bc140871b00b2019c00882af03d23cdc19481db0f1200d401c826710860b0c39f86a304ea178c12785fb0432)))) (q (q (ReplayFast.packedGroup 6 0x6cc15794feaa1f014c02a8003000a07243ff88550fea0e3408485db055e0adca7fc1ed25494e8e1d487f788461fda3f9c7eb0fe509be0df8143256204dc8fe83a12a164aec13792b7075e0e8c96092b9073a17942f585e9254a0b6c15b93a3027a463403594ff0906167428087b3094a330c66387bd198153fe23894fea747050c035938508fd09be0df950b257604f48c68143256201ac1d093f907524e8c23f86b30d9653a4954929b053609ba9d1c1bf2a164aec09e93a2aa170e841d283ab25724fe495b41bf828601ac1d084f9037e542c23e92bb074a0eac95c92b729f70d8c1bb41bf827a543c95b81bf25764e8e1fb88b88fef109ca8892be837f1fdc1e9950f256e13f409b91fd00ba019403883a11f023e0c1d283b325724b0425c84c3097a0d8c1ca92bf29e64e8c317870b0d5625143338089037e00a4077818924a51fdea8792b7094e04dc8fe813d231a037c0a192b100a601541d094fb25760e941d992b925820d8c891837b0bd616ec2e692a525360adc0d9829b0212072440287f6a9f7543c95b84f9028604dc035807107420fbc1fa8483270a0ea4261836322460deca7d86a70be6544c0dd805d00ca01c437b85d327760a3c1438029044a073aa89c1bb05ae4eeaa88c1932229543e27c84fd028601ac03883a1075e0e8c1d592c125724aeca869385090554361ca84610c5d542e1d0950d2a16542495d550b87420e941d5950b257154361d092c107520ebca85c39106ee4adaa84c485270b1b2c1ae426f87420dfc1bb85bb004209bc116822f013a41fa137c05100aa072c9c2826eaa0f01ec0535505898a540e0c991fcaa031de41ae54ff8c1e140aa7ec217042a0d72a7dc3a11f023e0c241847d0d06199c35f86a707320ea2a7cc3a108123e047c183a507620ecc95c92bd2582448c1b183970bca12f495f8411222a02c404580890cce53de2e2837aa9eb03fc8c654f38b920deaa78c07f018e02aaa77c7070df60b62a76c08301a6026aa65d3f1299553ae3a682d4a81300eca04453f8762165c061853ea9d317341bf54e78e3a1c7c3888c4e88b312342448e1088a7114c0288458a9cb0ec480e54e3a01e3ef42ee9022858b0b1408b54e19fd2135aa6fc70909ad3dd61db8f74a9bb221c46a54db86f60ff2466c1dd119953661c084b4a6bf1e54145935ea9af04f408154d58282141403781aea9a7033c05054d18266045aa67c0c9015d533635781e70bf1532e3578666a99302040a954c7810e054aa62c0c70141530e19e94c18d461e92a5fc185222952f614094bb81ee0a7aa5cc48928f152de1458345295652b2a5ac0f1092a00840a954958e461dea432c74d2929117605f845d10ca0252a59c0e90225237e46f81eb003e054aa58c281057952be10d9464a95b1d4c1a287aea957196c18b54a985161c2aa4ac7272929529e3578755072a17c2a52c3c90c61528e0e1871f0b8152861409432a93f191c186549d86624a0aa4dc2f30e461dfaa4cc73528654d1e1989346851b0a340f554978662087c463549585da1dfaa49c1c3053952461c084d8a91f0f44352841ca91b0c4c385548b83ba5052a44d3f10ccd521e41a86eca90b02941e682630fb61922a3fc4f728fd50663579418a9071d1c3d854818e9251d2a3fc74b28e951f63509370a8f71d1ca3a5479820e51de27184b2a8b70a14a2d54758e4e0be43bf5473820e51c61c284b4a8df04c4088463d8e7e21fc3ec943311b218f49b8546d8e8651ae0ee8831283f507c15d54698b621d0ca194eb98f761f1475c5467865a354a74bce970f8a1edc74d4e979d721eec74b4fa58d4a3e92a0dc21d2835519605286a504bd518e1429414a8c301d4038850c9a9f353c6a142f7814a1a9417b545f915612caa2ec1070e8a141e2448506a8b70a046125459820e1d14a01545787a202943528418a8ab0a141835453826e045aa28c337065a2e926a7c7c51a9d513e10481eea89b01b403881ae84af095c137544980d61212a23c149060d49161888154a2bb49140bc915ca88b04cc088543f8d16176228ac68906f50a26144870a88af145422b543d811202c2a17c083270d50b609f8076a8330e5421d541786ce0ddaa09c74f0d5a1eb29ffc721286517de2f885f70c9644949ff41b98372073a9ffd3bb036a174a9fec3810bf14fe61b18396915721c445553f784164eea9f5c1bd27754fa6074912a909b0dd44268056a7c7242421f45d18c3e17429efc08701514f5e391930327a70f243bf53cd81d24f2e09a8110a79300941cc53c7835a4dca9e2c2170c554f0610b862ea77f0f442468897113a4f9ca1388710a2210740c284b4a77b111c2d653b5827603fa9d8c335109647d29cad257095a496a9c8c1c310854e2604380b0904b1f7c412826ca68717fc907c675241d4c963b4876526494c8e9a19322a6ff117c2d45351a6a2336a93cd2790ece4a4a9bcc1090fea1f4a9b7c08701554dae03f80aaa6d3117c1e9843aa6b31d1c3d653518a3e33029a5c0cd015d4d1e10f9348a68b1ac48b253438ece4d0a99dc68d0f3d4ca635885690f594c0e391877ca5f7085431552f58d0e4b86394879ea5bb0f4496dc14f130d4b660128110a5af03a408852c98fbe2094137529789aa134c2498110a4ab0854392862aa41f0dcc2df520b843e0c32809c2150c5d401e3a38fcf8d62) (ReplayFast.packedGroup 6 0x131425e845f23fa4afc0c9934b222900060e081c9257a02741d0800125820ea41d983af25764adc1b1837b06ee1a2423985d30e4a1432000c003231a000495b83ab2576033488a807b07464ae4036822f03924af404e8051074200241b880950fda1fa440181b1000e037c0fd91fd0536131495887790a11002600092b707564aec066911500f608bc028804f009a015400481c707de1ffc40180dd0fa21fb41b680948013000495b83a3257201b4004400380024adc1d592bb019a000c88a41b187464ae4027804d06de1f44004c1b103664a942f581ea8007027407e80e101c647f40c29252800301b4117809d00aa0e8400480790002000c03d807d222a494c06692bb074a4ae41b1837b0b76071c3ff88010fea20e416082c981c603f2160c3a103924af41b194f300a601548c682c107260e840e492bd013a3e047c185090972130c385831301de056a160c1c9257a027402983a1052e0a6c958877905fe142415784a7098a04248fe41cb85920b043854009801208bc0e492bd013a014c028805507420dec1bf802506c60f7495c8095074a1fb495d883b08e614343ae877925620ba414b829b29e90026036822f00a201542dd85c908c60f7404a87ed0fde200c43481c70362001c00481b3254a072c2bc8473257653e435d84528397072495e809d07423e047c181cb0a0a47f425d82cc88c70e841bb802507dd0b36282850d098e183438582cd03d90fbe048809d01fa22e21c9c75d0ef20ba495841e38b3a0fba0e5c1c9257a027402980550742141428684a70eba1de430694ff256207b441b82af05cd07261d883a725764ae40e491fd03c6033488a83930396108c1f7c193257d0e4e1d892bb03c6034c83f80cd222a0364954806d075a4adc1d392b906c60ed496083a11f023e0c1ee83ef07ea118c1cc85db0bca17ac33392a5072615ec0d9929b09cf17341bd4393845a08bc94d85cd036e07420f1c1c923fa0eb495b83a725720d8c02583b125760ed4960809d07423e047c194090416084410b8215254a4a6c95892a903660adca7d83dd07ee0fbc1fa907f045e078c88a8427073217940df866683c7014402a825300f6139c0ef41cb876a4b041d692b7074e4ae41b183a106f2173494d85bb07624aec02a839903c6176c2f580d301b24a9483f92a90366094c0e541c9874e4ae402583ad256e0ec495d83b52582027402883a10392448c2048427222a0e4c1ee83f708c641fca04807b0416084410a92a525364aa4129822f2a0e1fcc04a4393874e4ae41d692b703c30e84a7d41c987420ec495d83a725720eb495b83630392137c2d38392839708bc0f081cb038d15ee028805504a601ec0f084e7812a1fac4044393874e4ae41da92c107420ec495d83ad256e0d8c0e492bf0af6012c04e839309ce53f4a0444e787624aec1d392b9084e44541ca83b5258217ac95283ad256e0d8c1d080d908c64aa41bc82530c1a2f842738bf887270e9c95c83b5258217a42f283a107624aec1d692b706c607243da85eb254a4afc025809d0726033406c91152552094c5e3856317f90e4ea0486130905072621184cd072d02761d0809d257a0e9c1d692b9256e0d8c1bd809d257a0eb495b83b125760e8403583b525820e9c95c8363039238142118427257e4454a81809d257a0e9c95c83b525821fdc1d692b707624aec1d0806b06c607241c983f710a91fde3fb809d257a0eb495b83a725720d8c1d892bb076a4b0403883a11eea448c211837707ee54343a584d710ab04c445c47f790aa47f40e4809d257a0eb495b83a725720d8c1d892bb076a4b0403583a106f61fdc702c3990c16120a42ac6fd0e12027495e83ad256e0e9c95c83b5258204d426580ed1eea17ac16a8118872712143058378871b020404d41e38732182c23f41c9813a4af41d692b7074e4ae41b183b125760ed4960805507423e047c1837706f6117c2dd85cd0b920e5c1cc929b0bb61d542f592a503660e348c681310276039c8fe92b1056e078c404880103920a5c080438d813a4af41d692b707624aec1fb826f82de41fa0dfc0890155027602a83a1026e050c09e91fd256246340df826f013a4aec1d283ab07664ae495b92c11eea0e4c2f585db254a0adc1bd85bb0b9a4a6c14d81b30392078c0e5c8070ffd02761378143026e47f403583a12746543ca84809d026e47f413793a30742117c2ce94e9257e4adc1d192b9084e544204ed5152a1e04f409b91fd04de4e8c20481bf231a037c0a192b100d601c402a83a125360a6c42a951308be119c280862f2852381425292b706ee00841af8363013a4ae411681cb0ffe009c1c64e059c0238143de8dfeaa2b543c09b91fd04de4e8c0a1806b074216eca8a9509aa1247f41fb92b707461fdc95c551580e2119c2808630aa2704f48c6814325624a6c14d813723fa09bc9d1807100aa0e8442a84670b3a1404a8992bf0c5e20242578801257207242f581b325492156a87813d026e47f413793a3037e46340a1806b00e20e8442a9509074211841fb862b256e50a42528e291c2a1f0471148558a061dd442a83f707f21762a89c13723fa09bc9d18143256201c402a83a108ce167428092bf0c5e12bc2ed92b90bd64a9415b81b303c5543e09e88b890ab140c30c8484871b2154a8794ff0bb60e32a7fc053009e01343fa87d10212)) (q (ReplayFast.packedGroup 6 0x16cc2dc820eaa631204413552f803a026a964c0c1259154b6021803f1e7537f62d985b51bfa17fc6fd552b8df61c142da85b709b2135c21183989fcf54ac3b287671fcd54ae7f5876920455486a8f9520aa5316cc2dc821103a5549e2cd9000aa4b166c80e55238b6616dc1bd444980c601b406980d9089154867c485951f19547e2cc859b202d54767d48f2105363faa09dc13b0205546e1df80d307ee1212a8cc8d326aa0c1aa8bcf9302c205aca858f6f1e42017407d550b82c2542aa8ad01d0d763f5aa89c1691e41544697d93029043188c366420f841e074a29ec7a10a7a20827bfcf7f1ee60a6c785550fa022407c2568f42aa1b103c4e7550b9ede05ac0b68f211dae038c04093e0aa1316cc2da950580e601c431555038de61e7aa02c0d9090513be173940509dd4e4e3ef883f2725540609b84c5022913461b1837a8997132c268870aa9ff08240f654fd836a073aa7dc0d1270d53e6145875705ad4fde2fc93f70be153de2ec821126c153d609e80faa9e71d1c91e54eb81a2036420054e981924f7aa70c48d0a210d6e36a835b0f0552a69b980770c4a1e0aa4dc11109a9502e1e9846128314fae10781d6a7471a9c30786cca7371aa491e53998e9a0b5a36bd4310dab1b5c32586d4a6b71a0c23886cc919716c446552c58266044a91ec3410f5d3bf63a887b09c0b0e54a538bc709ba17e48e8820b00464eea661c107240d2fe609a8116978f0e543aa84d2953316d49cd498d8f2a52a240fc1eb05a91fae3f5881e916f182c35386cc90ab13e42d548398d52459241ac883101920262b39412900b22bc45448038ad2504a400c74d29351fde2b490068fe70d6c3bf47ef86fe0f0c9ad47ed8422075a36fc28110b11b66306878089671b7c36c86dd0e1a3e9c43682bd09660b7c26f877e8fd30a1c38547d1843a0c1235fc45f281517a608387fb0331173e3a682ed275d172e41881dd0b93227c41a82be8af7185c9f585f8898718940158076897311ec24280cd0889118e07580ed0885114e06b8efc88871dd43b7870a887b008c00e810b29c1071614d81c4883f0454203c0ed01d61c2a1f8c07f018e02a21f7c01f075303240544009826e00221c9c4070ca20ffa1b8c13901f90dbe1bd83770d124e621b6c6530cca100a16dc3c7090a1b1435f866685a71de404e82cd8cfe18b2160c72d0bb10aae21e844284df010c01f923c83f718bc038850a83c701ac28541e181a6120a003c00703bd07261de839c838f192c32c8402813b1de4317407d850e53aa028c7530f61013e1f883f90ccd000e16d86ff05a500061d080012552000c06c92bb074a0eac95c92b706c60ddc1d081c9257a0004954800301b24aec1d592b707664b041d292b906c6013ca7b80d108064b1425e85a8809f0004954800301b24aec1d292b903924af404e83a1009e12f4282404f80024aa400180d92576032c88a83a52572072495e92bf009e5414a85404fa57e0004954800301b24aec1d592b7019644541d992c1074a4ae40e492bd07a611042f295051ee9000e00092a9013a0e8400192b7075e0e8c1d592c125724aec10a86cb271e00d402780510906107c202868f04f90146027809d00064adc1d192b9075e4b0400092a9042a4e3c01b918d00260eac95d81c9257a0e8422f859d094a0e6495f942914be28642ab8a3a809f027400192b707464ae41d792c100024aa410a938f006e463401a907f094a2a62001c0012552027401d800325760e941d992b9258208549c7400380760004954809d0742000c10a807700924a941d081c9257a006ca79804723fa02741bb83f5009e1414286874b0f3e1de416d92b1056e2634024804705be0adc16d899d0a5226ba027c045222a011c0f191fc800700ec00092a903924af404e83a125820ea4025836300ee081c1068213254a4ac40f083f506f6000c2e984c3098a1c9439491fd05b60adc3b38cc319ea147466e400b87ee034c010809a80030e84000907f0016013c95c83a3256e0e9495d83f701a6099404e837700360b04a04404f800241fc0e492bd00fa12f426292bf23fa014402741b181de0204189815881bb5074454404f800241fc005809d006a013a03ec00120fe002c13281c9257a02741d095010a1101460639510809f4e3c10b826506b9002e1d092c107520ecc1d792bb256e0fdca7d40038a0a117c1cb4001916e000494d81c9257a02741d08f811f06000c95b83af07464b0495c800b01fa084401180e7055601362e581d280171dbc26185088007000494d81c9257a02741d08f811f060aa407f802506f60ddc2e685cf25820ea407383b309864aec282845f27f1000604e826f231a07ec117805500060004137918d059a082c95281b306de0a5c0e28805038e06c495b8051009e013403e809506da002c06e83ee86df027408141fb81fa038c92941c783624adc001822f000209bc8c682cd04164a940d9809d009e013402a87ed0fd2200c0fd81c7052e0dbc07f80dd01c61f4403e92528363000c117800104de4634166820b254a06cc04e805100aa0e8407e8103004a038c14b837724a607141ee807d100606c2166c037013a0e8403b801701f909be048826e8583085c1ae41b18fda0252004c4c50225000e1d492c1075e4adc1b183b3257607040e492bd013a0e841bd83770d12174c39285090a1a) (q (ReplayFast.packedGroup 6 0x20404f564b84ea592634286d2ac8f4f0c4195645865a331ab21c285029e12346b69454ac8335d40498b42ac5f19cc38b85c0a6f711cc9bd4fdd83ba3f74b17563f84363de2b1ec7470f5d507e0ee941f2c7717fc4185639877a0e5a0cdc6a30ac602940cd87a4ac6f007c0118152ac6b192cb19c6ef0f5d20d6134821b106a08caaaac66b0bfa5554b174f9f88ee3e7ab18c74303ba507cb17c5fd10614ff642f93c30d320294a3282630d7607649fe841aac5b0a0ca2347d185061f42b07c71f108e21144e988290b821d9c14e4e218c0a388246fc8df03dd52163529484ac1b0854b07557d8b6255f2277c12f09dd130e31184c2a99716d4a654a9b8b622a6a2bdc6ff0af514fe096853ea77f15649df54798e8a51e231ec78b0c7952e6097960c887b019421e41fb879207ea2e5c7430b954ec63a294b8a64b156c9d85323a64a4c8ab12c2852c49588e3569622aaaf032caab41c583fa0712169c3c905a5027610b809c85ef153417b4eb98f8e3ae2b15c3c10a11582e1de960aac070844b01404d84220132ac3c1412b0d5636098958caadf1674ab755ab842e56aa224c64d089101f6176807c91971a7446548b78cfe22daa66c7572999541e0599506858b04d4162547d8ac651f21a7c74d069d22963c788a4917f1d4c45f556b80fe55aab14c139059113461db84d0ac4f0f04a9153f9876e4fe208dc64f023544a60da9128a2470edc89150e180724382b12c21d065e0c12b11c74f27ed45060bc817d2281515e2ac9456ac431d1c8c352e18cd2588470a9623167a19ec9708e1cac470c943cd8e1cac4319dc3398b3d064a3872b0fd2f51c2958761928b3cac3718643928c18ac331d5c2fc5617814a1a9419e85630f4a235c9e1885f04c6191c20e561587921432a1ac213286913b64c4882f057513ae275805309d9584e06980a0ac230f14284560fa86218bab06c76b05cd3fde39285d2837f032c05581bf1fed582e2f58398ac130334215936eac0f1944220560589ee1352b01c5cd03a5580606895ceabff032c9ef55fd81ae06baafdc141035d114e0a084529cdb39bc3db8e6cabf3006c1bd55f788564d2aadcc13d2b7203f2afac1d1004e139a31dc2150c750236047808d0ccd57ce06c82150d9609f2ac7c0d32b1d512e35583d30d06199a15fc285057e512c18255f18ea22a02144c795051157be34189452bdb032c48455eb8e464ceaaf4c6f50dfa1dfa460c4d50e96230426955e78b6e16d438286fb09a657961dc83989b9f57946e785591c8d57962af85551bb9078e03781e2abc71a6412f55e18b621a4c44155d7996a15a467355cba80e575cae54315862a199aaefc7bd1d3157663078782ab8b57141fe45158a2a100a1ffc3ff08061a2426855c9a80e5722aebc52b2bad571e145833f2b8d066eaec819aabbb16dc2d9807306f5576e064936eabaf14c4aeb55d98ff623629d7c2eb275d575ea038e10abab09a489a55d38dee0b5aae8c0cf2b9f02049c355cda15a05bc8e354078a32501aae5ce072b9314dc73654098d060854365940907f9571e17982d6ab8b1a3c9c3839289630e142fe84b0ab870e142ff84b0a80f149428f8e1c90f3501c43c84f086cb0ddcacf83650875570603a80710a0956fe33f85d283bf06cc0ef55bd809e026aaddc0330756501aadcc017001e04f41e28076ab6f0eec03b55b58856033405555b38d8a18c2ad8c01d015156be3fa8108aad30504ab455ad803a4e1aad5c1430ef20bfaad4c3b908460e5aad3c3c306f556961de839aab47050c3bc83c90a1156860679386ab3f0d8c1db8376ab3b0f04282559b8ea215ac9a24387874a0e1aaccc56f0ae21ac4acbc7530f5d565630c867f0d9d564e2038112ab2301fc063809aab1f0fdc04d558d81c2044aac5c08f02a1562635887b2ab0f0f142d1850aaabf038caaf5585801e005c03b5583801a005403b53ada75a03f2ac0c0e701f955fe035806f0a1955f64c4889727dd55ee07f93ada75a039aabcc2170c5955de22f8502a76b0a9c9da5575854e422aab9c083010a199aab8c4c12ad955be1e2813709821412273c3c309cd53f610294fcaadb04dca59556b818e4e1aab4c035019e01da42bc37510a2215a9a2c6b10f6915062b59344870715041c14a7d8cfe152a1c1c38314fa14a42968d6a8a8315041c1446b88d614dc29295678a7235aa217c42f086e199a6d5c1f71b5520fe09b84c102251f7e3ef883f05c9559626480ed0225558e2188fe2aac303a48e8555f827a03f29b2c06f26c955760f5801f0151556e241847d2ab31a0c202463b81b218eaaabc1eb003e02aaaaac5c11113222444b5553810e4f82aa8c047009253baa9bc0b51df138863018e209b570acc1724da78b6a5544a9b83731b5617f46d355518c0a17fc6d283731c5516262c4900907564072aa7c12d024a3c6aaa6c07f0151552e83b8f20aa93501c3b5883d05d1551e1e0837aaa8b04c407080fc8b130ecc1d790008b0b005402d809a83f307e47eb81f51f8507e610081f91f5516062c28f8d1f1e16047c445858b12405c2c290188b13165c2c4901eaa873e140ae8f5eaa831b2c9e2553f9e2e12b4782553d84a63c0aa9dc6550cba111c21d8f431e7610342548dc30a1e3c8aa9cc139020554de2d985b51c6654d671285fd1c5954ce071810098ef31c42ff8c76841f) (ReplayFast.packedGroup 6 0x1c4c2b6853d2662138c71f8d891b890c363aa825f0e661a9cae494290b6a1e4404a8713061a0e542fc93f70376512c69f4dd1804605426c4c32f050a155cb904d4184be0a1439995c906461e3c3898c591cca0b842d780f710b25c9269fd71d0ddb14d46c4430d865e0a142b98de31ff20c3424595191ba10c3619782850f1e1bb4a19942111aa1e9432086a1061a053c6e8425fab9202543898c910e72097ca148d411a7e350c30194291a8216c46988ba310620c8c44b96652e1534feae4825f1a1f2a0437796e0963b0cec648425f812a32446a3833b1a8e097cb86463d8ac24ec212fcd47012a324439c95c90646308c1408d3104be350434d969911a6156c3d2425fab920c8c698848b012a3244611828105c21e2c39c87130ab618f4687826504ea2e8c58e86a32986086c46b88d527863e9ca50825f057a190c0c285109a1f146c68186a72dee07a469f8d0f0b5e5b4ca3e572f86562ff2a00c46128015946b28886eae5b1ce40ee88310ece0aeab95c6032e53229480d8830919b086c46656f78cfe5bdab93c3c708f93a5e3ae87c31d2d3f661aa8fd8ae471c4cb91548583ba5212b92c827053d4ad61e692b4ae4712242718ff328655c8624586a10f4a5ae4469571f85c252ea9a1c71326855c762ad9714ae374f741315719841607bab8bc1dd2cf55c5619682850f1e122c0a797110a225c4e32386431ada231ab88c32d050a053cb49570f8c06177ab86c7bd1a855c2e18e8c22812b147c04a570184ea07a2b6ac139035d593e230964e8c7f0cd42ad93250c7e261a779c1b52da9399e335826929462d567798f78812b5724b8095c9064a399c04a8e650c0a19acae4871316aa0c8c62c970981ee0a0cb83c1c329463ba415040959cce0254ae487290b661e4418e83430ea634c41918beb18b203dc0aa81490662039c8bd57058a6a340ab81c6ab08c25afc26883fcaa331a840a483350ac654643d25531850608740e1830b2a620a82733d5c91cce5c0618e8d309ccf572473486810646316407b97010e26399c1928b549ccf0a0c10e867703860a8441589d310221704b778f790bf6399c1328f00ae03572497a8e64905b02340a846098cee181e14187d10386583a171c283043a1ccc3c585af0cee070c45486ed13a62044416942129463de411a829d060a182430380bd05c60ccc41256ffa1c2000ab7ec30b2df7120444556f9850e0bac16a569d829e1e3ca4b9693108a5a7428856f78c161b3ab7acff326d95abe1e896aeade71d4cb78c7af0f621ac42b756ef8bfe528ab5bc07105de5adab76c283043e0c2a9c9c1ff2725555e1039556add7032405556e9840e09f2b73c26928c95b963a9834315015b8eb0996710da55b86340879eadbf0a149d884892d7221aa0e6c2c103995b761ca87550d5e4fdab6dd2a9243605e489a56d98ac238fab6bc5af1ad95ae63c793552d715afe23096bf2d115b5610281eaada7594c4694de39bc6158c2ad8dd09bc739bc2ac8de2812b1ef4737407b80f602cc04a56d1877a1352248c4d709aa12441cc55efabde07a2b67c7290bb1528661194a119215b362718b4aad9754c4b1656b9ad722622b44c68308c25a22b64c46107a61002b4fd61507925a7a36fc7390dbd5b1e35685f086ff0f041bf42c1807600e42ec41cd839a0b02b62c0c912115b0e1c2957ca8ef1224a3b56c18b621a741e888ae81e7043c24980f2a93316c4a4c56bfaad610fa265c04b1fd2132c079568d88065a3420256bd8e321e24b5dc4892d355ae632286e906095ade08982d6a9ef1c94a7b523f8bfa48fab5ac0f712f55ace3a485f0ad630f3445756af8d4a22bab56c049009617e2b55c07503d55aa60ee88b0ad4f0a2c18b567b8d26180c39a85e090e3053cb3d47e78e8216c41e88551070a21c43f3569b8b625a6aa97c06b2a5d039e0738100ad4b16c434e88aead331c4cb4c56a3803a03f2b50c0732d3f01c4318569d8c8650cab4dc74128655a662d887352ca55a5e356874f0be559de3589676ad2b3b54a3256938f1e21fc442943328425a46322830ca45b157c91653bf870a4efc46553458ad24d12b45d2d52242064c904567787a659da1ffc393076e0ffab2ad65502b50b06160968b0ba55a3e9aa8308ad0f0084b4354778e6e51dab46c46d06f55a2e1e18376ad130f4c2015687804a056aa50c739294115763aa855cad0b024c33e8232ad0746ac936816321255a06956924f031247e295ac67d115d44769028193223945068a092b523f6064c8895141a28248b40c090e4acff458c8cb8193218d59f6843902b0326415ab3dc48b0ab20f4428856798302438ab3bc45f08813ade75b8ea30bfe3ab21fdc6051d610fce1f983fb0ccd13b62d8874303ba13b2b3ac74b09ad59ce42c888aace30344050566f8c9619641fe566b8d1a1afab34d66902d659aa0e6c1cd00514f9601093e490d355cca7d405780ae21a422a566d8ba6175c1db83630d120ddab35d66902ca493a45cc8b902d605b48235669a2ee05848c45667841207aab32c2812ca5598e06995cea7c7196c32f866527c559863018ea0acbf147c6c8565d81ee31fab2dc2912c6e0c5ab2cc6710465595e34e8385277e4fbab2ac0210929594e3c6848b131121c643884b4a9ef1764a7b81ceaca350749f7564f8d061aac1e98945087655ac2688400ac9b))))) (q (q (q (ReplayFast.packedGroup 6 0xb4e10b82d28beb15942d242bb8f7e0aea2e9c5611c8914fe941876924e90aee29f82bb0bea0cbc39c87bd0f6e38d470e8321168a0874b12942111b63844a5e814d1b82174c2b28e0308b218fa2e9c6ab1c22053418081550ab63dac7b695ef08d514fe15d85f50f6e387429f87bd1c6a17d415d8739050a2d1413a86851e5a54646e0453f85760c0413343078c06232a15dc7bd06460aec38687110e2a4bd43cf868118e10aee2fa87bf064a0c8c15d8c49065e2cf4970860685770c8c3de85f5057631343de85f5050a2d04b1288c31fb10aee57787bd0bea0cbc39c82850d02500417085d3167623ec47f814d060e2114a1088291f4e221c46d829d057652f40f98b3308ce3cb42a5834b06aa0d642fd9319256214fc3b645d38e7217d4577940105c21a0424383230f220cbc3d0875d050a0c041579625108a508446188291f4e221c46d829d057a07040829485091a52f49b085b30e52174c2ec933b0bf6182c30d959f0eda0ddc26f8025004e0a54385875b09aa14ec2b287a50d3636ea9b0c2852c4a230c34085f528aa37ec796856504ca0d649bf93611add521697a8e08a8031a04191832f15f2311cb12848d2842311446d94851e5a1594132835926fe4d846154aef8bea1efc1918aef18921ce4142832f0c6a1efc2fa8b3d0c0f181cb0f4aef86461ef42fa8aef189a1ce4142832f0c6a1ef42fa8b410c0e3f6697a8e2295df0c8c2fa832f0e720a143c7868129323cb4132940105c23f64a19884515dd500657c940126c21ca499d8c2aa9330a1419787392d72234c19185f5290a5264a5e92f528a952661708739050a0cbc31a85f50f1e2cecb128607108a3824a1994991fb239947055485987652f46234fd986963f62a2ac5f5050a2ccc6dc88c32c495006142878f15f2312cb6b96249b130e5426e48c3838619dcb0745f58bea1efc29e48718d5650022fac5f51186147c3db87bd1d0517d646188710642147c39c87b728aa36244228fa7108e507419782850f1e17d45f885652e5a39f4a0585351b1d515619794552c4a05345ae4d898a3e0a14a8c8dda90e3230c3db832f06020c9c13a86851e5a52bc422884910521f64a428c6310e2310a461c3250646230c6c454bd8d42155c3d24d899b12211441494850f7a52c628f8c5e9b130cbca2a9625029a1ef45ac48c386460c943408d891e5a0d2c1ac92f50d020cbc4614aef865e2bba461c6ab08ce16b446194d72dc622e26c4c3231b112bbea2a9625279e053410f8aee9b130cbc6c494af829251526c4d2f50e261ce4142878f108a20a4a428d890b5e50cc24595191879362662d8d89187d5286b6594858e260a14b8f5361843a4d84b124f558d463d529b6c06d00d60bfa9b0c7dd2d093d563508bcc99c711c436a45f59c8a0abc5f88ff90b5e16c473a8e7d0cfe1cb43058a7d0ba61a9c9b0912927f217d266ac5b101ba20c262ad41d1061305e30887550d4e0e3c2f84b0f88e216a212fc269295d0256389809504be0ca429e8c55063a0c941918c91161e305c3e880f70506211441482a103864bd46714c55812a14f466a8ce69847086c134968496f70294a474af185c252c20e6c67f0e5a073236fc21f012609a418287dd2cb114f69b6825f0dbe0d0429e48c387a65c0a36fc25f0e260554ae483230692230c6988c551846052c3c6848b104e0b847aa86de91870a1412f83290e262dec57882e111852dee12f83290e262e8c5bd828529094db6ae4831d26d93156389832318aa308aa42c2e101ee5b2c14f536d8f42097c04a83469ff3087c14287390e2612249b64889ac7622249a14ff38d5657ba736c6850d9d399635396f69c932ab43db8aa89c7f1554b8a4d4190520a7266ac51d19a9097e12f831d2b9134fe19b85b12909319e035827c98b3501c7364c5585c252f25b0c31b16c92bf674b95df1d39265e0ee8940827f04fc0d7456d807600d420242e38a1a136212fc09504be147c66a425f8a3e572412f82e30b661ca42b6832315fa0c941428713132e0b8407b829f104e1204196962c932f0a1439c832d132d2bf63c8875101ce31640aa80f7065a05248bd456d8ada39ba2fbd3612b3e17da171c51f15fa15b4171825f0eba39bc73294290c0a189c0aa832d02924a1a57ec2e31cd115b617180950ada1ef4672456d85c6097cae48713050a1ef4192832316c231a4b1282e10ad90b8eae4868105c62a04377879e85c70b8c29e4af18a3e3162461c8bd0adb15b4422430d8dde2a02171c0952b92097c38982e30e665724192830d0646097c3898285065e230c142878f18ce316457e85b1091635b4b12499b8bfe19dcb8349978eba140c3c7871318aa2bf424484e3043a5bd2461c2e10ada21143e888bd15e115b641494ba8aa707744228fa705750c36a14830d0a7b147c737430dab92097c04a8713061a0b8e66a848b0646305c4cb899b0d664bd41928ce305c62c3a186d5c925ea0c3469f95c9285214f412f832f050a1ccc35383230f1e1c4c4618d41286621142a987d10ada1184192851b165915b669f95c90d02592c36685fb0ad934fe24584891c7d15b612f832f11860b8414287330ada3502461c75d0a0616bc7f984e31c9115b63c787132ca650cc46188450eda1f44b6645538eba140c3998c5518b22decb9185530d4623543d2453d8eba140c12f832f0e66) (ReplayFast.packedGroup 6 0x5d9a226c6eb0a2106a60d480a50d4a0f44198821f0f1e16bc9e1885f2e823d54a32826328ae19ac0fa844d25914dd60a783d126ea1fe49f393552ecf1444375920aaecb1f0c7065763910a1ff40cf575b8f865cfa10cd75b04321cac71e85251c255d8635393f6aebf14745f9575d877a0e62badc53704321cacb294f558b5e3d52bacc14906130cc410f8308a7c7086c0a493e2aeaf0524185575586320552ba9c23929f55d462bb85a4ae9b0c641a357498cca0ff29ecd3c327b15cf61908b72ae0315346ee564f8e6e1234142969ca6871f14b9f4f31868650a2444c6ad247921a62a38d2e843321a42ad888910d214ecb9f872b0dea08643db87bd1e622a445498e830ac2158c7228ddb08ce5d0a10cd70110d25cfc6dc872d0e560c6429d87b70f7a3cc473e8d3b1d06158c6ed964f0d56119c6c7964b26862d7410c888a91135c04434853b2e7e36e4396872b0dea1bbc3db87bd19be2fc474185610ac639146ed8e052c9e39f44448d8eae035cfc3db872b10d2156c70856179a360aec65d4fa58d5610ea5a2c235017a08c2434d74910d22d1439583190a3e34ea7aac6771f492bce353935a87230e4421d455d8d4e15742f881d92c2d21a6b9f87b7066a5cf4b9f9701168a02543998db90e56052457987bd0f4a1904184884713a65d44907974d177e21a47aa5751ae7e1ccc3d286910f7a5c045a280950e5617ec29a974d26b62efa579d73d11a64d549ae872b06422bcab9ed73f0e661a8c10f83330f4a234c9aa973cae9f02945f8574dae7e1ccc39594c3180d2d16b9f87b706325cfc399872b1a4a0c845a293670d462f72ba5c7bd1c695d263db973eae031efcb9f56178702585a9f1c331061121a6b8084710d061cb437986f10d56512c0f4827b27c61344434966cae8f158c3d257458a6e14e46ba574395de0e54a0c94cd021e4fc2ba0c21f2d5d36fe6df851d1bb15cfe393973f2e821494b9f5693ad261442ba0c5371c1d38fe3a28e3eae7f1cac3938e390a3e3a1ab27d7012c9d5cf60a48308aca3594425a4d6d8f160a146b693ce915b22b48a7545f8f1e0a14083874528bd5cee0838982ae731d049df57338bfa4ce2713c0d908fd37ee29b8e3a9b731c9c6dc872d1ce6389c393872d1b7214747124db9ae661cb47138db90f6e38a26dcd7330e5a5ce465e8bd71c4e1bbc3e187c51c46385454091871b1215a419483410a7637ec6dc8d1d1c12041c052814f050a087c4c15739ae66389c39687c30f6e388cb728e28ae6f17e42f893f703ca18c2702c6af1c095cd60ee8ceaae6714dc7135731878a5012713c72b0e5a389c28f8e749d471ef4751572d86861ec2a9ace231c6617fc7154e219c4254d2b92ce351c7218147135723ae221442b90c6030bfa3a9a69ac7252e41347e69a851f1a3d5c8635487470ba15c7e358843aae3b10ecb8dc3bb0735509604381508ba319fc30c95951f82174436694250ef95c5600e8112ae1b0bcc3a6877eae17070440e5703840e5bde0dd93baadeb217c20e56ef847e53f2b6fc11702221d2c20356d78d025b4e391879ead9b090cb0056cb827203ea149c293062d5b2683e816f23155b1e00e806b01fd5ac606883929a831a0c6a05699903a53f42f956958cee5bbab2dc2272cb552e610194b8887b017421e566d8d065b22907c71d241d528e33b94a2813b0f2404e563380da18c2776c6772946070c77654af8d061b3aa50c5ff1d492de65f38c03070a2f3217bc85f05ed2386470919702de421a2a9c2850aa636ea29ecb790a7a11aa8b2c64b22c92de629a851f0a7a0c8c5bc8c2ea6ef087c9e88dba9ff314742998d8c871f19fc305838e88fb509c424438f8eaa1a9ca5386cf0d9a17c413d838f08f9317634186a908e24cec369834b2c6530f63a796c68a7b14f45bcc32d294120e623884030726071c1ea95a726b514f629b887f0a3e52bc62e853d0f92317c1968149034e3fe46298541107230f429d937716f1317628f887f18c652bc28f887f26760c9497a86ef18ba14ec2b3966d18a53176a0991870f621eb462e8c5f06522bec62d8b790d2209a410e8fdca95f147c43f82bb18c951e60f4856e90ff21fc295853ca6ef22949bb93749ff31224a3c81070a9221cc3fe81989e5715349ba4d4188e21b4a43fc537293e21fc28f8f2b1a8212247224d41a93e21fc28f8f2b0e261ce4142878f1ff214ec722832d029235027fcd49f10fe147c7959413295e1e3c73e8bf1065a3fe2795cd890ace15048b294130d220cb4795487fa93e0aecb29464590fe2214a1994210c8a0c2aa04c6830d9a50243695691ad2a36eab36c32d0e261ce4b6f56658a6a147c61753b18a6a30e27fcc5b11ff135069d8886b26aa3502b29c51f1d15583e894966cabbf06ec0f855c988e2567e354964aa95f147c722549f8e564cea638c6030bfe31c2a3cc54928f1526634382c0a9134d5445254558c161752a23c7dd26a55006142832d288d4dfe1958b80a6c30774b8d963aa56b4af40bc914a9e573a0c73e8ddb17e20294b8b821f03ba5c6a6ddc2851e5536262b38838860b087c1824d41ad222622577c7551b110d8e1b1837891874d549f388c291ff1aac21f47eb8d424ad2135c7eb04d523ee35594889187527c28848878cf25ac23adc2750d0a3cb231fc6590809181e388828505c2070c3e88d411089)) (q (ReplayFast.packedGroup 6 0xc36392860d06193df619a94c326ae482a0cdc33d03353d5604d80a10d0a55ca070c0e128dd3a0602595b6972b1994329856c968b0cec19e8b94920f5054b2382628b870a14b9d43af826a52ca100c8d326aa235441488d71022274c33b821d05061c7c0e194a3279e08c414e8b450542170c1d78201120d38ce740851f1c6517262e493ee93531a7c4d44213842609f276ac5670f6139ae19694629c3705cc8a64dc9a9a20d726dcc7bb17850afe08382be97872f0c7354d4d8e761e92694c1e72c3133c63a18552995f122c9ff4c3d843e519476a93489787147c70d4b9f8dce1442569c5b50b6618b2567c48d2d39097634c883103ba1adc12e49ad8e7a15843d249a9865636ec0ee8ed504b9260e10881d0844f0a441138316917f55cc04c48ad83863e7244ec72101ee0a82439c3371ef921ae04080288e5b1bac37183331096482a395c3352e8d1c360ce8039006e0ab2186c74f0d5a30f4b0785f284330d0c028419d833a5cfc386886b0a2602520cec70d2e7e086439586ef033a1cb46ed9329012a1f24741939b2dca0c32130c343275d0676b9f870d033a1f144398094833b5cfc386826109c6122410c8db90e561bbc4d4819d115a02542a287c9113a35441a08982833b26a4386973f04321cac4d68095033a22fc69d49ad8dde086413084a7230e10242bc856e93531024b9f870d04c2138c24484a7043236e439586ef0a7a22b404a85450f9222744c189a90ade461a4d4c34319e1260ea148a811d5922b6b9f870d04c2138c24482191b721cac377819d115a227429d972c915b3cc473e486b90e621ac0ce489d8d3a570a435c2190dde4ca4386826109125cfc39b84e31b721cac18c96e506865be49d78f310f621ebc0ec81050a761a44a01886f10d650749f3889d07a2570c4c18d1e913b37b4b3d8dea90e70674b9f870d0f861474386826109125cfc27182191b721bbc99496e506863cc43d887af0a761a446eb95c31cf106760ce872d8a6e1c320cec2190dde4ca4386826109121cac18c88ad033a32d464b855f043e0cc496e8cde833b0c6410c86ef26521c34130973f0e5614f468a8337020e02942af947710e61ff40cf816103390c3669d853d19bd0986186870d2e7e1cac130889d06321cb244ec261061a1c34b9f8319113a14f428e8cc8913b14746944261861a1c3410c973f04c21f143e180951b120c649a8853d0a3a34da130c3190dde0864b9f870d061a1cac6dc8ad313522b3c3e480950ace1ec419487c9012a159ca0986050a8226b429e8d151a9a0294b8b8261113a1aeca1394571a7526b633585410b5e325c65a872719bd26a62a08d89012a4e6c5cf853d135a26a466f81a919692e7e2898d3a959f1c34b9f872b06322b3a569c30d0e1a0864b9f872b0dde2b4c45687c50f8602546c48b93063214f45d24ad397ce1f0c5f18b8b0a7a4e6c5cf472d8e5a3342567ccf10a7a3542456c70d2e7e1cac5cb853d06322ea2396c53d1a5d0c3610c834306191c9e3c78f54861b1bbc10c973f0e1a0c3404a8a810f62159c393872d0f863902396cdb90e4e19cc3c482192e7e1c3418680950dde1ec42b3853b15024d142d787c317c6372418c88ad1a551c9e10c973f0e1a0c3404a86ef0f62159c29d8a81268a36e42d7872b17ce391472e8dcd0f1a19ac45683191a5d0c36393872d26865cfc395830d0f923a0a186c30d04311cb61a182188e4f08641a182192e7e1f243e28db90e561bbc54087af159e2b4c60386b1063237b40d48d508e1b2f0c39687272e7e1c343e28e188e1b32bc3968db90e4e19cc3c4831904325cfc2d7870d0dde5b945409187065214ec96487390f8a346c5ea8285115a5a746db848d0a8237e2964c7c5197536ceb728cb89a1b17fc4654caf8e5a381c9a1872697875d6c3934a5b891a260e0a785108e5b0c6410c973f0e1a1bbc994872d150236248c396e5065214ec4c18d0d178636d46d9964f195d260e10c86ef0e5a461c29d8a8106525b946c4831914b634645e98cb91bee087c0528285020e05244c14a5b87a20864377872d230e14ec54083292dca36246dc87270ce61e2418c973f0b5e1c3452d88ad014a345c645848d020e052c5ecd7630a21296e5ce8bd11712053c39b848d2e451cb6393973f0e5a1f0c5ec472d8dde086499487272e7e1cb43e18dbc8e5b1a9410c83192e7e36e4377872d06520cc43d894291a42159c68f86051a2e346439a93be8e5b1c9c18c973f0e5a1f0c690472d814a1a9410c8db90e4e19cc3c4973f0b5e1bbc10f8a5b0f62504c1a1872d1eab15644564a5b9b721c9c33987892e7e16bc29d9765115b053c1e89741108e2204226c44d292d1cb6705936119711c9e18c82190e5a1c9c39586ef1a4a296c5ee8f55198a0cc4798932906865b949d7862700a23704b928567014a22b27aac72b063234941428bdd06565cfc39c821f14b608646dc870d0dde4ca46e086a5014a4d8471794130a76159c7088e0308b25a7252dc72b04321bbc7aa8a5b1f9e370252dc72b063234946dc8bdd1c3a295c52d8e11035315340d44f558e563844395853b1c3a0c646928a5714b60864b9f8db90b5e1cb4393870d0dee1bbc0a78bdd066206a46e0856b0a06380c22c84e528be33141a196e5275e4a0cb9280e929664cccb5b80730c6106a6198814f07a24dd40d488471102) (q (ReplayFast.packedGroup 6 0x510c71d80090caa197c32682972a123e746ac8b7304ea093c76b94ef20ee3dfcb258c0f1e1e11240a4846708e253c46fa838d014a3b7aa84c2970df61c1c2da85b9067e0b5c16a90772a3a540e10581eaa8ef0b541ae940784f207aa7ced40728ed3c4e7ce8fdb05363c4aa03c00904ea002432a846b1a82501aa3bc297064d510e00485b30b72510c106827503a1510ea2180090caa193476b82112d65510e2d985b90de63064a9e9528a7c73e642de8fc8a7a70fdc1bc4f119f2a16f47da4e3b9c763c4400493b38df61c1c13c88a106960b52788c5fb00123b5e32a864d0d9d38ee2fd8dfb80122c0e32a864d288522365b885ff16d5083e71885ff1c7500263798009041e17ec6fd420f841e16cc2dc8b03052e3b5c446832503aa55ba446c20f1dae2c0c14b86fb0e0e16cc44682d705aa4ecc83b951c911b22345728ed716060a5c1a695169daf2c0c107888d00121bec38385b30b6a189ca778ed705aa0d3c2da85b30c4e0d3437d86f30efe0a5ca9490771efe3c4427b956d26923564b0781491e0d4d2632695029e2316cc7878325034e3a3c5fe8e6716c93c3e0d38e9c9daf083c9e94b039dae2c0c10794ef0e0e16cc2dc86f30642260c7884b03841e53bc2da85b30c4e223400486fb0e0e3214192831d160630a49a493d3043a0b54aa2834d17024f8c13488471e1e3dec40881692cb13b5e10795510df61c1c76b832328ee0d641a58f9305ae5a3caa554779dae0c941918b0300123f5c1348b809daf22340048c8506422dcc76b820f0df61c1c379834b2a120b5c788d54505593b5e7eb8269181d083e44680090b6616d417982eb0c4e3aa47888c85064a2c0c1078fa90de60d54a8a8fd7045e3b5c99d96129e2300241798ea90b6a16cc31382eb111a1bec383835706923e4c44d8f11064a2b94a854f11841e3ea42d9864d0de61e7c75581c316e537ee60c8ea8911b5d6cba596612e7e53bc6fd80090df61c1c2d985b50de61dfc9e983c905aa0d3c31592fb04221bec379877f0cda1c1caa282ad111a3c44a3b84f72ada05947ab488d911a14dc693488d8e0e1bccaa282ad06521e5c37d865f0c9a0524bae962d064e1204127828310860a6c78380e911195d7629b8c50aeb71f1c004574b8b6614dc714573f9bf61bcc60c568f8b7216dc0ae81691ede3b5c04080e9006a00a26fdc0090f8637eab30c0090b6616d417982eb0c4e3aa409d9660aa7b0c844c154efaa7a53bab30cf210f86591aab7d51d20ee040ca7780711141554e3e18e3aaa7b082c450552580de01b431555138b6a16dcbae4ea98b6a3aa430285fd1d653aa62d985b52cc23aa2a84c5b30b7208fc812c20d03a13bfea898ed68fcf12343f34ad785061c7c10e81c31ef23eec14e49cf8cba16cc32685b7077e1786201837c859f3e14769815f1ebd07e63bf83c925f500262da8eaf0df6195432e87070b6616dc37981f90c4e542417982cf067e30246a993d30efe0b641e4862b00da1784004810f1cbe569477a8def087e55bc22240098caa19740898009107e13dc2228e9b1bde02942a68efe8bc302a49ef801d022620fc27b8e9b1d0a150c0a78f6a859f16d42d981f90c4e0bcc37d870727a60b520fcd73f0b663a9456c85b51d5e07e417982eb1c6617fca8b41f9ae7e16cc7528ad70b6a3abc37d85b90de64094167806f00ea0eec1e285e1069630240f581f90efa38cc2ff8feb1f26405480e8fd7025654944e7953d081202ba2f0d73f0b663a9456e8ad90b6a3abc37d87070de60b5c60c8e330bfe3e4c2f08ffea04b1bec37987811fce38ca2f0c17f02ea3c0c7b780e92aa50b3e16788a1059e16cc7528add15b216d475786fb0caa197438386f305aa0b6419f834b026e30246a9877d00ee38cc2ff8fd72a7a03340a48f6f2ada55c49c484c508750b3eb9f85b31d4a16d475786fb0e0e1bcc036974b067e0d2c6048d530efa1a7c10f8e330e6a17fc7c98fd7059e0b64a9e93df01523dbc00e8177107e4092167c32903b20b3c2f08f47112e05c4b47574bae7e1bec38382d52e8f081c1ae573f8b663a942da8eaf0df6197c38386f303425cfc1a6835905aa4f4c3be8e330bfe3ffc450806d18125cec9ef83170662354a9e9c6fb0b6616d4379862704164f4c315573f8b663a942da8eaf05e6189c71985ff06ae3e4ab9dcf031ffe09547eb572d9e063ffc12d8fc29deb16d42db8409014a0e141cf8ef4aa7b54f47e157258d5e0e54b0c5723aafe5c5e1e28482ab6f56dc5e156b78eb20d1476a565dacba38da733c21b1ccd5ace369964f878e2b4ab23cc8301ee38eaa3bd4771c3d31d66418c750bfe31eaa4ac4f72929583e64280f71c79581e329865b0d9d3af63db87b91c653ae6ba58e3895fb2bf474bce971d722f0a57ecafd17861f047194afd8f7e2bf274bd5b71d2e1f2475d4eb99d723af2ae1c7bf012a1edc70e55b7812a387aa1dc3c52875544604a8bc2a8ef03dc63654078f2e501c2988e6ea8df009c0f38398a8c7192cb03540d8f7e290604a8a4086cb0f0c1b254038c46189403b53438dde1bd49a153ff88be0aaa9f7c6b107a611124dfd3d7136e26fc28d89c6a7af1aac025804507a650329e7c9c70a3e26fa9dfc6ad0e9e5ab29b0c3bb078a10ea9a4c2f30e9a4f5ca8853458c1e5aca9a1c0470096137296eca2b145200a2964c8311a3d) (ReplayFast.packedGroup 6 0x2c5410d82650b6a33bc2d98ceb03a61bec37981c31ef2203c429962f2d2a17ec65b41f99362074c0fc8ea8998f00242da8cef0b6633ac0e986fb0de617ec2ff8cb78efa33da4d8c0090b66083c19481d30df6195432e864d0b6e1bcc1ae8b99196e1df42fd89b10da633cc6638eff19f1331e00485b3198e33aa4d8c1d30df61bcc3bf81410efa17ec00489b1136616cc67580d70b46500c6748cf30f8e33e4663c32506462c547338c1a996f083c19485b500122e640e9835d19de19543268cf7198e1b3c36983c72c9e035c03882111d423b347598cf90f8a33a479693ab196e02bcaf38ef519a53b367cd87691f453a862d1850c998f00242da8cef0b6633ac67b85ff041e0ca40e9835d19e6189c3e495151d9a3f9a107c0090b66083c67581d30df61bcc750877d0bf6331c1928323063a2c5460d8f9d1931331e10780091dc633e2294cce90a52331a771c20f1dc53bfe66395a70a660ff46564ee78f8e33a2771c00919c3331c28e8ce09d9b168c6744ea18012083c67b8ea11d523b3467c4ea18012083c67b8ea10caa193477186d29d6700242d98eb319d53b8e7668cf90f8a33a42388cad0a66331a766c0090b66083c675832506460c7458a8c1b0c123262759c32506462c540e18c1a9d43083c0e9800906963acc7508cf69d67083c1ac834b1f0200244d889b303a61bec379877d0efe07e4365821504f63fc44c8859b19d13aa60048cf70f8633ca750cfdb0ece3aa273fd583013107e637d85b30b6a1bcc0fc877c9c633c9c0c28ee2980b00dc2dc85b7010e038c0144b6b8d9e3012107c20f16d6303c63dc52517e52dae1918b6a97bf2ffc0e18af496d72f7c0e98b6b1fb52f7e1078b810b720c942d981d516d6074c00485b51e2641dc79a82b703e23ec25b5c31d17bd2c0e2da85b9041607b2139c32503a61bec379827504e6303c60487c70f862ff460689910efd22b60e18f9a889317ec3be420f8b6a16e400481f1041e11247d8800906220d347a78f7702ba3c3407081711e511126224820f0b6616d42dc81dd1d4222b4188831906360d3463d81d516d6070c7cc8f731e9a094c0af8ee72ad63b32224c20f089207741a588ac889316d42dc800903e22c0a107c20f0b6a16e400481f108923ec45efc009068d22b62da85b31d4216e418c831b18f62dac0ea88ac841f083c14283010b6a16e400481f1060a211ca0e88311cfe3ad47188bde9cff0c941918eb29c6300242da8e7f0a3a38c2759c5b30b6a3a845b58f9d18f53aa67ed8fff0ed22d9c1e48ff497bf0d1c7d8420f8b6a16e400481f103a61bec32a864d0de617ec3be8ea90d9e083c581c34b1f61083e37d86f303a617ec3be80090b6a3acc29e820e8cbf0cac224cd1f03ba2eaa0e9c65f00123edc22485b30b6a16e458183552c4e2f7c7548c0505f60be40e98eff0d6e4f8c7d597351d413bfe00485b30b6a3bfa5efc65f2c4e00247db834906aa11242d986f31f863f5c7ff900904a22ffc5ef837317824cecbaf8c0e9dff3abc7528cf303ba3c42602c5b30b6a301460485fd17fd3ace7598cf703ba303232fd02508921bcc37d877b1f7a3aa400484490cbe1c1c1ab834906320c6c7c9831726da04ecae78efea6ff38f4aa98e36a04b112437986fb0ef63ef475480091f6e3f0c1aa83491fae3ffc1288fd397320cb45d54fbd88922c0a754cea90b6616d471994a11d5d0ece7de83b50766405a7ded4e520453ede2da85b929fd3dee7bd8e1f0a6e3a727bdc5310a5638f2107c5b30b6a083c7144f0f93662b340ee895a96c30a9c09d44a389463c82224cf0f0ef216cc2da8b61278a0f1c22483570b593b7e9bf8c2896c33dec5b08ede9c6338c40ee8cc69ef73c3c31184490ef216d400485b9042e07b432a864d0da63cb4a898f7b001216d402389b3159a256ca9581dd14f23ef479484ad1f6d3dee78782f90c46112432a864d0da611e42da80090b72085c0f693a726e626c4565895914be0774b5a8f0c96c316cc2da83c72a81112678787790b6a00242dc821703da16cc1a482f905fa54a45b093b3078e4f147e984491ef63fd42cc83571f0111262d98bff12b2256c224807701ae40927bdc5b30b6a0f1c9e286cb0ef209441ab8f7a9fa716d47878779001216e410b81ed06ae4f825b0c0090b6616d474a8e8f17fa33a463681dd1f623e5419581c316c2351a7bdcf7b0b323f4a9f0cfbd0b323dda9d9cf0f0ef20d5ca9050259f4616647b944499702256c0e194a908922bd2787c5b50b66189c10b8f0e80134d240044fb3902608d27ced4a32df61f427bfd583270d3c8e1e48b669c7738ec6fdc16902be3c1a5b3c21515a522362d985b5111a2d9a261c5b30b724092004c4c31bf6085c00482f31e1f593c76fc6550c9a0d543694dfb9bf6130a76bcf231dbe05e47a44e3b9f663c2a261d55100121bec3838e3b1dae0d342614ed78df61c1c7bf835305a9130e16b82d5026619542d9864d0b6a1b4c36783c701ae082c261862c9c7738ec787822d052e00249d98327067e0d7271dd44300121c1c3798e3b055a51dc1a58ed72a8a53ba71dcf0f045a554471d80090df6197c383897b064e0cfca0782d705aa03a49f080871efe2e04450820b2e753dfe2da85b9280d3c3e7878f7f1f3a14945af54778b6a002437d87070b7251da7cec3212eb93dfeb9e8c849e1f)))) (q (q (ReplayFast.packedGroup 6 0x589c2d985b70716569c254438b81925534326865d071515f63dc8ce6895f04cc0d744ab8f46037a254cf030c9a19543668fe51df6162477c44578eca38ca22ac5b30b6a1b2c97d44498ace06ba1c5c40308ad038e3698626800b037c071800506fa04fc1c3d6270cbd0df67a481671d91001606f8005095d029e37d8655069a1eba002c0a301be195432e85b5019e04fc00291231eea11042b295dd035d001606f80e3027e0014224900c800b038c25480df2c4e0df422b84ab074a02e41ee865d027e1954051843f0df619342da85b90de61c5ca91807527f615e422a879f1fca219c431857d109e1fc47f383510f5e15dc0f584a707160e1ca7180050eca5cb4053457d9b7e37c2254c0df027e0df42c09627031a1c1437d84d30cba1954051843f1ece3d847b184a90afa16946e245819ed616040b28f1c8b033dac09f90190df61c14b1384d3203e0614ac6953a86fb16cc2db878706fa12ae09f8f63019e1bec37981651e32589c09c87b5203a0f0c255877f0b011ed680b86550bf61d94261935b1fca38cc35b83591fa11e1e2da84092246103c224cf6102ca3c5c09c84492a45160632a85b30c9a16d43138b670da512ae10b958527691126b13900f027e1bec32a864d0de60f0c80a80fd16c200743c08fe101321dac2248fcc88af16cc2db837c827f16cc2db83bf27a5038e05180df0caa19742da845701c61604040958f0882448c09f86fb0b02116c38285b501be195432e80a30102563c220912309ba574419287870b6a037c891962709551e1e32a865d014611046e185251b99160606f84af939e548a09fc13f2032103c80844abaa1e12bc25484ab1e7512be80784af1e810de609994b281c7115c07180a301be1bec32a865d0e0a16d47c78f0b06f211047c4912308223e1cb138f8d0b02134c25485ab1b89116e02380e908b50de62d985b7077e0de41fb878688af037c22b87a3877e548a3c3c16f1d911c1e06b95fa88af038c06f85b30e0e13443c3845727f6548a22bc65d0caa028c21f803d0b6619342db859f2a460df4ad380610742273c1ee86cd08b603a47828f471e763cfc7a0802f02521ad420780b908ad1e1e32e8655014610fc37d8705020a589c26c86fb0caa15dc91e81548e0f037cb1387068e2f16cc2db95a68e0f037c32fc65f2a45115e2d985b51bca379c30084568cbf0f0c7c98f8d1f121bec32a864d0de6197a071c0df01c60b3ea91807301f904fe20884152019037e06f8f150e0e04fc00e80e31ebe05840b38f851da654e406b82ce827f037c78a95451e720dc409f8f848e0f193432e83fd0de61e7c235465f8ef61b342c4c7650d6a38ca261c0cf035d0b3e1909386827f037c78a817102f23d7c09f8ef084e75a8c9c341d5901620f209fc0451809037e16780df02ca49147af40df81be05bc76980cf0cba19347f6827307fa197a06fc16f1da6033c0ea84c31f9204fc7ef81270df61c1c1a68fed289a06bc450813302823ed416a8f39200609441598dab01be2e245c7883709c256ba261c4c31da605a41ac8f8489870d64b66954283ab04fc7ef85b30b720a5c14d8fa10492075222dc5b90b6e00d443544498da21ae4719413f827e0b3e0b58f84827f0b3c06b83511fda04fc139c6fb0caa16841399004859f00bc2618fb5008216241aa8fc903ea0d5c7c281250e2e094c77883f108920d5c167444986aa3f242618fb5005e01042c481f506ae3e14092900108921c5c1298ef10d761e1c43393890812549c22d4717a0021aec22488248cbf05940b78f5f071a3b4a2c4d001018a02e405f8fc91de201fc769444987421122261c209114111262d985b520020ec42c490030ef255e203fc07f013109ce19487b50f460022107cebd1d463a9a0fcc5ff0bfa38ca0e9ce3102e205cc76d4009841e07e4004832d066e2eaa004c1f9041e16cc18d8337001211245ff40098b7209cc2d981d503f2083c0e980090bf626c45ef8b808893112410781f9066e0c6c13984c3170207e41078449066e0b8460644c38b7209cc2d981d503a616d47cd8feb18ea070c4464449841e07e419b82731702083c0fc83370b7209cc2d9831b03aa074c004844917be26c2224c1d30df61bcc22442738b6a16e400481f103a61c1c38681f9041e19542d9864d06322c5432f82b505663ca4023827309860c844c18b02898707e419b820e84e7070445681f9041e16cc2da820d098609d4139832b1ab2347c6a58d530e2e555232fcb15041e0c642da85b9001207c40e987070e1a07e47d7865f1e1e2dac106827309852dae2da820f063207e42dc800903e2074c7d7865f0caa193465b8b0396d62c0a65bc5b9162a16cca9e4b15841e16d42dc800903e2074c38381f90de60ab458a8faf057255147974b158de6074c38382ad0b6a16e400481f103f2083c15a82b32a8a3ca2456c323041e07e418e88ad06560c940e980090b6616d42dc81d503e23b7c5ef8f9b05663e52456c32503f2083c00485b30b6a16e46a58b23115a0acc19181d51852070c0f88f94915b0c941918b230b66352c0e985b903aa22b46144b039fd60acc7e149b19f363ea41598b031f2907e600485b319d607e41928b150cee331c4d8826506460c747598c1b1932528c10e8ef683f300240fc8c1b06323264004820f06622e620fcc009173226c467c81f904ea) (q (ReplayFast.packedGroup 6 0x54a24ed1ab212605a495443df87c612744bb87bd15be00dc01d83df122e197c1fa8ab70636277c45e884713a6296407b83730c52483a1efc3e312ee19bc3de8adf0d2a1e2c01a8039007609a46118093102642347679095106a22cc0e183df0d7a2adc2fd890a893b0f8c3de8adf04de0c6424e89ab13be09fc19c83210dbe245a473ca010646239a500c6b300c6019c192827c91cf1ef447383250f7a244caf588fd0a6a23ca473c26906c600dc01c88e7156a25d40e1919d01ee294a473c363006a00ecaf588e71402070c4b2860112c1280601b803512de291c4ff80f70126410a473c037006a00e4846919d0126220e4a689ec8c9325cc13488e687eb0f8c199831b13bd0f960af917687c71ee429c83f4839b19e42d781c3039a4d3c1f183ed1f6619220e6c6791116224c441881307ca08d202cc059001e003400981cc93c71a9c9a243f58a6e0fd429b8797149e00ac34189ec939f19fc4e749d7807200ec33f85d5139e17ec4188ac2939f00e401d9454939b00445148a6d2dba2afa4d8c0f712b9267e07b8970929b03dc4b0491181ee25ca485c7250bad240e39288aa91eb1c7433b9708919314d450348ad843a3e7435b8f78915700e401d86890bb1197e01c803b0cbd228645087b90f762a82450caa70f822b42446ca47133e14f44e6486b8a3e240a433c96f0c0a25ca431c2e105020a72427c03f26f120de3018aae904b20943db87bf154d20965e187bb15bd202e2d794368f6b123445594588f474654842816324b51e1e0c68185240d1e0688f818921bd1c5e92994bf23f91c362a48cc28da3297cb5a8363157625ec3908a950d8a0c744f146c5829a54c232fc725287d18a635b91ac8c030dcc04990948bdf10141c983d3090517b609591ba8b8f01940078115006e00d44bf89c109c6041c8b6906302c647ba2e2c9ab0a7a277a2dec9cd06c6277a2dcc99f06c626aa2c4c9ab12ee0b8456f44a98b5e220c4068f78885f00e401d8689085d10de5aa94a2885f0b042ea87250c5d109e225973287eb1edc52943638e525262137c28705d61c32125c4f7100108862b08563143906fe2ad856314410106020803d04de485c87882210496419421383630d061a2487085e1242249241db9221045e244448581bf0b7a49041fa923a876f032cb744363844209bc1db867f085e0d8c9208041242e109c11083b70cfe4384908824b20ca0fa447a8a01045e16f491086c724910d8e0209217084e08841db867f21c24844125906504de0ee436486c506c64884924923b045e16f448543b7807a43c413783b7248203342dc43b7876e49240df8436876f0edc213824b20ca088401e90f10082485c10585c50b8e48ec90883e911ea08bc91080cb04f910de213824b20ca24440498a08876f109c12590650082485c13790e10bc2484492481bf156628242de83b706c648ea213c24b20ca0884020921704de1a3c342868b0bc2492421383b9076e49040df8a08884f088434586850d1e00f4878826f06c648ec2139241019a1622213c26f0082485c11086850d161784924868f049641940df83e91411092e110803d21e2010490b826f29e2109c92084a90d1e092c342868b2422178492481bf086e2aca2f0c20b077a17ac31544a9807a55ac87843b787720edc92083e9247510de2de842fa4760edc1b14221807a43c411080cd2482031c83280cb244201b4020921704de10bc9dd81ef225206ec2f685eb2422093c92486d1045e06fc488442f807a43c4110806d00de010490b826f1e8a3d0c217803d21e208840658041242e10dc066924100da09bc32d81bb03d617ac92486d1037e253419f8343287a275c56d839511921cf45374437844201b4020921704de12a40dd84370bde07aa254c03d21e20884036806f0082485c1378f451e8610be217946f03d64e94045c08b016110de01e90f10442032c9109235019a4904063906500da010490b826f1e86196c33281bb0c5207ac2f592490da206fc4a68adb06664ebc4eb939d122253f41179210844300f48788041242e09bc7a28f43044210dc48441bf837e1ae491042218156008400f808901164e94b558398837f1acc01e90f10082485c1378f451e86032c103827d0bc212a41108041242e00f48788f431e8a09bc2f085ed037e109c35a92408bc31acc0209217007a43c410380cb04fa09bc34786b5248216e61dc8589884e11fa254c42f2aae17b40df445ba9ae0674ac044558ea64ca21d9c3431da90e2e32686f30f3e572a167c3252b95037e37d870501be136209fc65d0c9a101206fc3b92a5501fe1e38454800b037cb1380df0f46037c2d985b70c9a001432e85e0800b001406f813f059e030c06084a900fe3f42167c0df059e548c03780610b6613442c4813f000a00eca85838b02c205ac783438b8b72553c38283b32a3e1bec2d985b508b6573c26c952d064a197c1c585371caa396c53986010bfe21e232fc5b902d654fa2dcc16b1e350e2e37d86f31bfa1dec70042cf8b720b242dc8103054e162406f813f0caa19341c582cf0da10e2e00281610df61624379878101be04fc7b78f63071638cc35c8f51059f026400e82ce8b73577406f45898e2e037a2c0c71f2e0d12ae70c87c31c3912a6061953687173d9c7b7876b1ead0e1e2928d7a800b001406f838b0f460e1a1c5c0df0956) (ReplayFast.packedGroup 6 0x5748354419843e26a21e5c9d51c66269429e8a4e86c715b441b42cb8e3e524a0acc2cb02b2018c01b8035001e00340088067063a0c941e587230e8e1064194834906960d0c1a680a902a21dfc3be93bb052a17ec1b1891f12da12a44af436380ca003c088800d00c602a40ac8797006e00d401c83630b7a272447781a7038622547f7818524950d8e03380112776003403180a902b20d8c0328037006a01a42138943149212a60d38149112a493c129924c884f0a0c3c784df05961e442d7871f1f3a1f5447585b528264e349d4853b090e517c480441985961d1c391831d02b20d8c3c88065001e004403380691f96520ca1487af0c56195460c877b052a4ea428243e18c0a399a1e5c32505960c741b183cb0dde1e7420c83e12dca1aa4540832906961b3c2fd8427156a276c7ce8912884f05641b18a41111a14ac4c588fd0c0e26f21f0c15900c600d401d80690bde0f8220cc15905960c744ba896d12ca257c29e895d0f925b944b943cb86c6018c03380690f3e5b84346863104fa0f8448f89750c92219c1e543e180c601a40ac848500ce0d8c31883e11192293a1f0c15900ca01a4286841907c21814529853514190f8601b8035007200ec1f092ed234a423c97883e9110510660ac836300ca018c0338069156a1f2452443e1838623f42ab88f287bf018c01c8067045a09a40e1827d25c50b2e191814d0da20c9448d415982b25b5c20c81592bd61c8c1b1814d00c6004c033806907be297c4f68a4f0e8e4ca41658a1908fe292c1cc862b089617f4a4a933f070a28da1efc41902b257ac0a6806300ce0f7c4ac8a1515b20c9448d827d04d20f821efc1592bd61d1c99484a9084e0f7a254c9e70a36287a213c06706c601a40ac87230e8e0b2c31580632bd64ca423f841900761a9425489f7150e2a0c1b9842685974ca40078011002601a435694132852159c24a8397271a4fdc16585f88953122c0ac8747083257ac391836300ce01a4315877b292a137c254853b0a36281c4fa84b1140512a63a393030692520a20cc36302b2291caf589ff0a3629fa0acc15906c629fc28f8a4682b3056449d851f126505660ac8a8b0a3e294a1f0c035007618020acc15907c21064a4f8a4f064a25943028e6711f910660ac89ed02b2148c51d43e182b205347dc8a5f13da0c7419296e5137a23f44c5821f065619ba0acc159029a096628f8a9482b30c8c1b1815906e6096428d84a884b30dcc33a83dd00c600dc01a800d002200ec03380690c6210642a08567015611fca0981eb0ada483c8e7900b2166455499c930d111624444cf83e104b257822b6c6050bfe2afa20cc06700d218c41b98065006e00ec28485570c0a244420c8a6c8aaf0dcc01b803b267a12848e741598aae15b40ac851f12d115b6033806906c618c40318037001a1d442a0856701561eb42b68a071106279c30280a521b515b632c864b0ad905660ac851f14c5056603480650a12019c1b185570c6200d400880130076138c314868d267659ac20286ef072e1964b9b868d007600d4202865926761bbc3d7806900ca1424388800f001a0c740ac83250686171c29e828310d626844d8899a8c5300dc50388830c0a476a2abcfb90a3e27da254ca3b00ca00dc01d80691b1225a42848a6301ee106627191cc87eb1a0435486ce87cb1a0436943e3a826159c1cb43cb806e00d484e816f236905361f183cb14b20f8c1e58a9107c60f2c0a6851b142105361f183cb029a2b44341802b1f7220921e5c14d07960c9443588fc87970f9410d836307c600d401d83cb08322ac44ff8a472cda29fc512848b07a2155c1fa833325b510661f283cb04361a8c3c58035007616bc33b8629149e27b4191966d12ca28ec50c83d10aae5abc9a687e50952235c42d885304ca528c2fd94af0daa1a9c2238a4b08320954462462987ca0f2c38e8629064625cc4888a870d8a0c744ea46298e3a00d401d83230c5259b44a68961063a26d436289f68c530c8c38e862912c603dc50f831d0d8a26e2314c78b0c525034450882b0a3e0c8c38e8969038603dc150831d05062712450c00d00c602ac19186770b5e086c01b80110072019c4e988112d5e25a454581c301ee528c39190c91ef217ec1298c192776466a314c6770b5e086c3c586292d5e3ee44fb462990560c8c38e8fb9129a258418e81c305420a0c4da43cb8cfa0f9410d822d0d460d8c3c8878b006e00d40068011012618a41808333045619bc5588a470d020c8c4b787d101ee211c7618ec10fd622bc51283cb27e519be41a83230cdd20d60e194470fa119be29a89648c5314d418e89bc87eb0c742de43e58646247c19288e3063a249c499836312861c7c07b86c5127505361f187bd029a25544a895eb12660f7e29a892a829b1acc47383df00c6019c13e83f507c60c6c4ef8037001e00341a5832112ee2964548815901ee05348bd43df87c61ef456f86b311421a543c58035007200ec1ef8a1112062adc2d7866b07ca245c1fa832106361a3c4bb89df049e22f410f8665108e1004457845f15220f4451843e587c61acc45087bd15be0f7c508822d04d20f8c48b821b07ca25dc0ce826f063251fc45589ab13be29d455b873f0b5e296438e84891ad90f961f18a910c520f941a6833d029649b21f2c037006a296407b904307ca4622314c00f001a))) (q (ReplayFast.packedGroup 6 0x24ac4a3893712060e1408389430c5648fa2dcc1f900d2004c1cc852d0502112c2dc8d1f1496280c535878f117a12244818745108a202c55745b9801a018c0fc80ab02b216e45188a75014a0e1408390ea8b7307743a186990a5a0a040fc87890e3615b44dc89bd13821224b61456d917a106442386b718a9155e12c834106860ca41e581f90a5a05644d5892312fe0a0c45e87c70f8621144cc89a705820f8c4c589a12d7a263a1e5c259015a0f2c1a185dd13490f2e056855707962ac412c85fb0b7215b4719844b140e17be01a803b2c7a178e325863e8bbb02b44a582590aae17ec2dc8abf03ba1d0c0ac8ad107962ac433987890022003400781f900264b7429683290682275410f87d7117916e6008806728525a5c1a193ba8aaf02b41e58011001a003c0fc801325ba252c12c852d00ca019c0348557058207ac1cc862b157e16e471985dd14da1d442b383b3150e269417f855903ba0b8497f45dd806e00d41c290b902de474a2dcc0ad04b207e42ab82c1157e019c1e580690c56004c1cc8011001a003c96e894b00c602ac1f18a6d070a02948ac4557815a07e42258a0700c600d401d806909060e4a1e5c44b015a281c12c806700d2240c217942906860d041e54553807200ec03380690cbe1a2c31785d4889705640fc844b0a7228c2225c06300d202b40fc83dd08fe09640ac8035002600e4033855312aa252c225855704fa238c3e387c3127e25441f182c1072e24dc4a38385216a4bbc11793128aaf018c03480ad03f20f7423f85531296112c2ab815912aa16e42dec7c312a116e632f894306e624ca2abc0ad04b214b401b80390076019c03492eb23960a6c99083490aae50a4315865f0c5d155e12c803b0a5a00e4975803723960a6c990834903f24ce4a148011002600ec033806903d60e644a3930b0bba4cd22a9c06300d202b40fc83dd08fe00340558557014a154a2abc44b015a05645688521150d154e01a803b22a60fb481a45178cca1002254c2692c7d09660a6825883f3053405681f915b2056457284a90f8e2aaa254c14d03f200d401d84a9142a117c1c944a983f205640a6853915c907e60fc815912aa12a428b89510fee1f1c49f41f98a2e12a40fc86b102b20194031800f001a09a42a9855713be2b7c3fb963d154e16e40a88149035e0d240d392508aaf155c3fb87c70a4a29ea2abc53714a5154ea79831b1225145e25481f90aa6145c0ac895504d20c6c48b45538a5a1c540ac851712aa277c14183310a8229d454887370aaa2b3a28bc7c30953145c05684a91c66252c0fc84090a5a0194031800d0022019c05485572776269417f828105c21ce42de834113aa22f42a988451f8e27322ded13d04a64be22abc6b10961145e056894b0d620cdc19889a5295a2752254c0ad0fee2a840ac851715a107e60568557095207e44a58343068226944ea8419157e1d3c9948aa10a2f145c54341f989520ca429685570e361ac40fc87470fee16f43e385410f5a299c29d8a7b091a0d0c1a0899913920a043a2969c8b7b1fdc49f8517127507e62ab81f90f8e1f0c9948bc283f312a4194852d0aae1c6c0568037002200e401d806700d21bbc3a7875303d618bc2eb87c312a2269c5618ab505020774b18955503f23b92254c6b1095215a43d944a98b7a1d1c05685570952171e3e387c51c6516f635887ae8b1305fc0c891f88aaf1ac40ac8065001e003403489550aae0b7c2dc959b14ea044cb1e8adf0b121d4c16b932905162a9c2858a9102b6277c272814f293916e60ac89550a5a0ca41a18341135616244ef82810e8e401c10f85410a762a4453a848d118e1d14083969d096621122abc15912aa1ac4296854114ea155c1948343068226ac4ef82810e8a041c15e882f26aa525c548455782b22554032801100ce1ebca1487470ea607ac56382ff10e626aa296c15912ee259428e896887c71d1c994806900260b041cc8065001e0ecc2b384f729350b06008801300d23cc41f19622839b1d4c1a28a22815b05640a680ad00561a0c0e696e515ca28542998a5e839b02b40ac802b0d0a1a0c325803b13460b040a6806500c60044033806927763cdc19394f312b22b9448d9441142a073456540ad82b2053429680ad15c914b6296939b0dfe0d04007800d02a60c5c5ca815908d514b60a6852d2dca096612c8a5e8a5b14b416081590aae0a042e387150b7216f452c45c792a2276c55a8dbb2036275a2dec71b05020b8439c85b9007200ec52389bd126619fc4e785d50656292c2fd946a8b731ce40ac8fd5007200ec29e888d124e271433f89cf0baa347c24585fb19a9155e40c85b88a5b05642ab96e50a59155e0ac8327006a00e43428275049e05640a68ae50a722e5450a452d864e1aa42dd8063006a004400980390076019c03486852c9609d42f1824f0c5a19943a793f72826108c1cb8d892ab50b060338065029a25ecb72852d05fe25d44ae80112776247c00785bd0aae257c1a094292be225c408a81dd0b8e25bc33f82c08b8f019c03485bb0bfe18b490c8edd056a4c22296c14d12f65b94033801127761aa448f815912ee018c006962129e600ac79b8683015225844b3852d12d907363c4821b0d3e07322dec6ef029a25ecb72939b12ba257c2abc53d12c912c63a983430f5d12a65208aa482b30c8c0ac442782d2) (q (ReplayFast.packedGroup 6 0x3a02480c00d2e8523f60068d348ba300342e846d7801a1b5a47dc00d11f5132e00684ca91f300349bd48f3801a3e7a477c00d2c1918ee006863a91d70034a5448e7801a532a471c00d1fd1234600693c6919300344e142f5801a0bd2462c00d1321035600680d49167003446848af801a23e2455c00d2861228600693f0913300349c74029801a00a203bc00d00ed225637f877e911b041c1e8848d014a2f62445ca9314ee28cc3f58ac8910f1ab40f54883801a0f14a1145c3865a170a3f3c69d0fcd21fe3c68cae90e70cdca4542c182820b02362c71f0d8920d610e88348957025425548719d7a3ae2435c3311879219e198937490730254b0b48378f1a5d02412c5372ca5160633b85808f3b1aac3ce48198e02019a1d9c751076510de10e84368e5b1a8c396472b8d421caa3f5c69d2e711f962aa94588fc30cac678463f8e4218fa0efc1f303bd0a3e3a88ed484c31d4c13040f3851e03ca144c19d05111cbe0ce872e808300fc020404d833a01323ebc78f2c851f56198969c8fa71a0c41c479d87a65afa368c6931fb91a2e3a1941e86df548c1b746738eaa3812337c789110d197e3c587ea8c931c7c776463f850652ea314c7212975181e38f95308c03369c00245ef801a0f2410a8fbe8bbb0aa4b7745d7891a12d4a47885f10dd17563dc8aa88b8b1ef45e145bd8f8e2b9a171d6d30f3e1bbc37a82e28b73192c328843e8aaf05fc0c892028aa71bbc37a84d88a5b0cec19a898088b705fc0bd90f08897117c9b482ab07e2071a21cc87103d2118434183d30d5616dc2da80052b4a0dac21f966d29d65532217c00d10e207a410a84610d560f4c4a2843b2bde032c1de938f0de61c1437d8ad309fa264c26b441d887210c433342ad833a0ab220bc4c128a5072e09a95650396044408b84cf080d104e1d283b1216d0f8e7e284392bd90f7e0528699083a106c32386bb28c90f2e3098f0086c700349b942c1a7f6142a150d7451d0e148c6d8428d951a1494570426f805a02cc3e94259ac26026c123957284631d642b984d283f301bc036862e82b3177c44c8416829b003437e877b2bd2085ca1640ad801a06aca18406980060a3416b4067827a116a032c671043609a411840379c52070c38f86770506087401b94a32e0e018e445805991261204409830b02c608d201bc21d050638a40e1871f0cee00dc15080590616211c408816f046900de33b85fb043a070c41589d310224d3c118823506d6099435b809107da38dc6bc80370daa07a4671846f0cb211d4aad40598506070c38f8165054100de10e81c30cee20ac4e98811269e08c411a826507da52bc6bc40358e4617ec2fe877b0e92347a009c00d00ee50d410a877c802319fc30c8ff6801f1a0c353846f0c221b32006c00d001e149451d400f8a6e0036009831902b20044508895513be087c01b89ab1b76211c408800f122e5a140ac800f122e25544ef8037135636ec423941d00220534572801304d22b4402c8ab7001a1d3c3a38ac72c762b7a006c159001e003448b400f8642004a006c15913be00dc032800f0222003403180a9002228444aa814d15ca00d41348ad115020d340a88093029200ee8338039a0aa05e4814403784de004a015d12104a64a9a008c15900260674455801115a21a0c0a68ae506325b944ef802b13562b7c43f8a58802305644aa8013002209a419089168023056455b86b300ce01a401b863102b2255434c814d15ca004c0088067063209bc4ef93bb1356087c19596971fba2b1a01bc6b30026018c0338037064209f201bc15900261f844d5814d15ca1d1c55b86b3001e0034008806700d200dc31586ad27ee0c64a3d89df2a021eb425e815114ea041c0a491e2806f05644d5806700224eec4aa814d15ca5a5c56385fd03ba4bda009c44b04b205641e582c1015a00dc1b1801312aa24ac2e285bc806f00e401d85d72c6a1752009c3e3015a0f2c01b87c3002502b612c82c1285202b4008803b00ce01a4315862f0aa658f432594f68027004c0338259058250a41e5852d015a01a40fc85c50636244c1ef842f156907e622581f9014a279a009c3cb07c619b434c81f900d2004c12c82c128520e64008806703d6112c29680ad0aae18ac1b180370f8616e42e289e7082626d22dcc0a514590d8e12c82c128520f2c22580ad06c616e42e28ac30bfa2ad22e2c2c10bde09622dcca030bfa27fa2abc259058250a41e5844b001a018c0fc80ab015a019c034842f0aa6279c4da827d11e6029419895d4806f0b04006806303f202ac8a7801100ce0964160942903d6003403181f9015614b401b8039226644bc86d8251053644ec1aa914288271e2410f855726563ff445e841327a1155e01b803904aa096c96f91a925ee0a6c1aa930087c707e40348259058250a403383cb0896003403180ab0a5a02b40ac8a3114222b1c2178ab70c5617f41ef89170636277c0528331229d0b0612c815906860d041f182c115be171452c42c184b20f8c1a083cb05821f0c4ed42c1879616e41f18557065209640fc852d0ada1f1c3e18bc305822b0a2dcc3e3079605642de895487c70f8c1e5844b02b216e450887c713f516e6031806903f202b41f18483006a00ec1c943e38aae09641a18065001e04441a08329079607e416083e30b7207e403480130732112c0568067125e) (ReplayFast.packedGroup 6 0xc94391933b15ee146c57d49d58e924c0a4e7c7c11899273614186de83af075c3f682fb0f05272607b8606938b0c7401b49c38f8234824e0cb591ce23e7469b49bd967a1f045a049b9891a122c59c49b5819a4f7a232c46908ca01da4d8c55b2db126ae05288608da30cd436849a996120cbc58c45078a0e2c1a4d3cda3065e3292456c301006e0cbc45649a580de01d413e49678d7a354c6148d4b1646259c01ac0350c911af635e87c1174a0ce464949a193421aec35b928e934349bc35a927293370cc4196899a933f0cbc5c4499b97321f045c949998d6e4c5201bcc51168e00dc69348b18f82346a456cc8b197a2c2456b8c12911f0c74b228d2690870c746a9481d8a9e15242a18e4690371d2cb68877a8fcb0cec19e8b748d7b1af4368cd472e5e33a235ecb1d06660cbc5c74597866e0cc419e8c988b23165c2c8832d26a22e3c3e08b988bef2eac19d8b828b2f0cc419b935119321f04648459197462e842898b9c8a8b087402cc1c31086528c02c8580896712cc192833115d1141e1958ae889670c944cc42e3a5ea341212ec7490e461a1c49d860d05e617da0e0c31d1a09019614b96d7064a12cc03281c1063a0b8c2a287490d5e141c12e8d0b1a0e34147e78541285216bc38f853b1a0233fc1a1878d091a25c464387450f6a22a426f89d3006a528a12ec325052e1abc28387492dae1c8c14187d1090215346cf8da328520d0c7e7853b0a821f4442487fb108a21b424082830e4619c49c885911b162edc6bf81070fca1a6412e814f0b2e06622a2c1c100ca12cc35e82830a891af618e96d71a16341c68f86b1173658f4134821b06864bd464386d11a0915160e084b32dae1c8c3e884810a8a36a46d287470ce24e4497a8d9c8a8b12cc3e888451f4e070403296d70a8a36bc3588541177658f46c0834310e632a22a2c4b30fa221147d384810382019433885450d621af4b1e83430b2115162a288018bfa3e7235ec7230e8e15049c892f51afe21cc5db45918e4632b43a3939125ea3292171c1c1063a019425996d7064a365c6818d9b0ce20a0c3e886b109022ed4b1e859104d20d0c6ca84191945070625996d703821f44423881105c6365c45692f51b25164614b87230e921abc9c885071b25153633b93908a0f1d244cd42e3adae141a0e0c99f063a340a032c0651abe12ccb6b8d97063a340c10e87d1176a211c13493c328c90196b6b84b30e461e4440d8283043a1f44423848110224f0c1718d650ce215346b38747175a4e4413488b100ca35840ec81c10b6620743068d631352326c40082f30686000c3d893b7107d1536b6b87c11ac90b8e25996d710360b8c283c7c10a323632171c7d1108e217c17196d7177615346c688670b22515a171c7d109020a0c39186710a0e1d2c9c882e30a8b4bd46d142e3889e1a5c171825d0a322eca171c74b10020d0c27e84fb0f621ebc25e84c10c960b8a283c44f0d2e19c43e88847111e507424082830e46141c3a68c19272217ec35e82690a8a0d0c5d8942911962ee22a2c5fb1b0e368c465860d1b51141e33887d1108a21b4423881109020a0c3918507195a361c3a285451b521d249c88bc11b460194306970a8a8b15141c293631af1266e30696988a0f113c34b87d1108a21b412e8bb1170a15143a28507175d097633887d1108e223ca0e93c31022087413488b100ca12a435e81d9038217ecb4b881d1b3a0974652481b93360c745cd96d71a0e113c12f881b284e515c680499fadae1f0418e8d0693370c7467d44b3864a2cb42598999863a2c5a259c283064a5b5c59784b3164a0c94574830510921fec0a481a71e5512ce3e08b310e8e3f3c358854115d214ecb1e8b2b16520c141a1848d108a2c1c083874509661f524c8d2b125360a6c8c64599932216642cd932c93234af42ca92ba931f0e9c43c498b804a009c14a497fa3e205e4884497b927a26543f08a8492ef4afc91a8171250925d660e851b184125ce1a58fca92e3321c1408c1c92df307c1408c8a92cf32641408c28887317ec2c0442f885e10e47f948eb92ce2d5a03ed54500fa43844b0435b835a06ac1ad890b09fe168c36b435b835a06ac475890b08ee0d6a4b6c47908ee0d8c9c2878291870a14735814f118525a60ee869f066e087c1429021118d230e461882e92cf147c59f496586820a3a4b1c3451f95258614382ed0559018e74785fb063a0c946a38b65043a0a0c33b81c32946018c2c0495f8bfa528a4aec7c918fd08269dd820904161df24acc07328912556141880a92a3539c63987211c4925361e1836786ce0dea1fbc3f706ed252eab995bc928f16cc392870a928704f4ace4507820e141a49fc333298124ee3a4860d126f1c943be492f8d0224ba499c31d06463092497c7490c1e3c7c1aa930292571a6c6a648e3acd613442254785928a0fc4b4442db8eae1abcb569725072a529c0f3820b12021c0447183db283211141e380cd011201dc48482db0f0a1a24ad94901a94e5c9410581e7072a1d5c35796ad1202134c577810f026e22840068444924f3dd421f492386823f2a48fc7470efd246e2fd935a922f0e142af915690ab0a04a36454b8c3229f2056c67f0aca119c2a58f2d0c3602b442a88aa92271a6c2b0937091a30bf417d88d111f216b2488cfbb04690036006943a92170034a014903801a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x141e197874912764c0c2fd851f13810f763918b411c6e5894a10848111b60f7471587491276153471143dd922637fa1cbcb4f2c4a397a14ac4890e8a51ca12ec845280108263f08bae837b148c5e94065a2f6494c0b4906e806b019401a86fd090e0d24391879f0c9658f433492f505e60b7c0e08323063a5b5c19281bd0a6a271412e89a904120cbc4568c12837b1c8c3cf868d064a06f40a380650692192cb1e832325ea0bcc18e863f0a3e340428389a7066a27249d841bd80ca0d24391879f0c9658f434692f505e60c740de825d0a6a368c19a8d0484bb0c8c18e8325138a1f8c68e41bd80ca00d437e848706921c8c3cf864b2c7a0c8c19292f50cd20bcc0e0831d037a14d44e289a9066a08263c585af12de307c68b93910e3e1cf442c41bd86aa0d5c5b0966905e64bd4391879f0d1a0d24325963d00ca06f4191832505be0c741048c1d12e2097458b420985e64bd4391879f0d1a0d24325963d00ca18fc1aa835716c259a40de8323064a0b7c2838335116209749d841bd863a5b5c0de8535195236bc1978d06837b0c8c18e96d7064a2714660832f1a4101961928b610e461e7c346803506920d5c0e088b9013e008400e849480c723ac0318bb704d2367a031c5351a3a2f5c62589cd1c4500d619287230f3e1a3418e832305e61e4432680350ee61c2c0de809f16c21de41a4835700ca018c45c41bd803e0a52032c64b0be606f410440638e461e7c1a4864b2c7a1a3497a82f305be0c8c18e96d7064a17f429a83490e461e7c325963d25ea0bcc16f8323063a5b5c192899a806b0d24391879f0c9658f4346864d25ea2d841ab82f305fa0bec0e08323063a5b5c192879100ca1dc4385898b072e0f7401a88b92c9a018a1eed6d7063a0c8c0e082fb05fa0bcc1a483570e461e7c325963d00ca1dc43c8864d25ea1c2c4c58591072f1dc432585ad078e4f14b568465072e15ea032c3490e461e7c325963d0d1a4bd417982df06460c74b6b83250ef61d241ee8065133e17f632485070bfa22c461c8da91b5e259c6d14649983a347c68389711a0a259c58b45fd85e60b7c1978507194e32a46088ca50bfa0a0c324463f86460c74192863e933f0194391877b0e920d243cf864b2c7a4bd417982df06460c74b6b83250a6a266e4e2899b183e0cbc609499b935222b468f896f1a3a34844b3c5fd0c9122b6456832f0506330465e825d8d6e1922032c72306921e7c3468b6106ae0c8c18e96d7064a019429a88b92c2616b412e8d1a80cb1c8c3cf868d16c20d5c1a4832500ca16b4b0988b880cb0c8c0328c3087bb259c01ac52b0af20d24391879f0c9658f4191832525ea1a3417982df063a5b5c4e2899b139e0f7458c896f1a3a00d4690499b864601946154967adae1c8c3cf85790692192cb1e92f505e60b7c191831d064a266c4b3463f938a18fc67e4975a4f6460c14d926291630a0c1428c1a911f008c07f46bd8e7e1cec39e8ccc80c7151435e806318d91b460b1815f23191af62b88629250a1b4435e4835906a413405e91ae906b02fc0629042903b15c42b786b12c791b7e0c392068c5305240a58d308a8b20744d88e510aaa39ba228c45120a2059483a445182ce05bc8c143dd8f822d046268cc11c460bde197883484bb2cf46248e19139a2f52125c2830a8907060e0831d0e460bdc228824b1a4e58f4325879e8497070418e84512dae3484458825d03820c7419284511632024c1258c8b06760f740a58d1888a30974297814904ba114404982f703820c8cb6b86290dbe092c147888f07b91b7e6248e1905062f5419886de8c530524228825d01260704191833507ba312441a961e87bb0bdc12e83dd0e960c7419287230f22092c27b877f05fa0d5c0aa906f24a63d6ca6296df21fe05e48f3445185ee09740e096d7064a2d042978b3d04960a3c5848b470e7e1a549928b3a85ef09740e0874b06460c74b6b83250e460ca41a58349069a1dfc27b897508a218a457c8b3d168e58b42a0884715d60bdc599462984ba14bc19296d7063a070412e834b069a1d2c39183490efe13dc4ba8451064618a4624445187ba2c6468d8d211a4e11440d38541173a11ec13492aa92eb1d2c39183490efe13dc0e0831d2dae0c944de89751386346a4bac74b0e460d243bf84f703820c8cb6b8975189a1f04624497584ba14bc314c25d06520a0c3a5872306921dfc27b81c12dae386436f8bd484bb18a4af581c10e960c74192872312ea092c76c84f70bf61dfc67e8b27193a0b7c1a48283043a5d5c1968649051e50846b78d791ad6236c12e855b125635c24bac6292bd60704032831d19fa0cc45d7482b87a61abc21f46ed808e0124001463f8666267a14ac01d052918a6af581c109330c8c61541c18a5657ac18e86292e0a57ac191831d12ea1c8c76c85fb049657ac24c8323063a03dcb6986870a6a07044b885808c5357ac24c874b0e4618a427b877f0dda0b7c31f882709021fbe10e82832ead1bb619196648c5357ac28f86ec896701241058076893357ac24c89d70a6a12ca24cc9db064a4bd447589d70e960c74391933b1db213dc3f785fb0efe0b7c1a48b61051e12645828b170502483c7748628893303dc2d787210f1e0a0c31f882b104e274c9078b31160e141c39f91c52382126442c49db93ae092c29a95eb096712cc03249d78646) (ReplayFast.packedGroup 6 0xeae1d283ab2471285608e91630242462a508c8a1087502ee06080ba941b02ec06280bd210500c60178031005a40fa504ca0902e205dc9244a09a3e605f494a471785560eec38b4a07a24248240c892c094070ae498c9231056e4c1215cc2b924520acc90a42b9856a0ae497e4647856a0ae4951463f8c8e18fa4d4c9a922352806329974893ff1d4c03449fb9152442a4fbd10102f247a24fac18121b9155e876855724611c5e35883d988820aac1ec839a8c7f1c5c31f90f50322477a4f6c2b323ed279e8f181772441266e0b8817b02fa4a123f8c125133509be13787f12a0d275e01f89d693bf44f40bd90e493b7276c936819123c5276e0c58185243527364af8c0b0f922fea489c9cd1225275e01e90de876b080c1da45ed825217b24eac5410b8917563e085d4939f1ec43d7864b07c504760938125023a47ea4e6c9cd02e605c486149cda2c6061486346478c7e191c0bf817b21b9271635a92229387061490e49c1a26e1ad489d49bda13a1ad484b40bb937a02ec0619096937b41ec05f92aa816b02d488880b320f5269e4d3911a9363018c48949a9a406064c96749a78aae4aea4cfc17902fa44e24cdc12b023e459a063c045018e01da4c5c0630a0d25b695586b5255d224e8da86b5235d209e44988272185259e88891f903264ab205ac0bb016a40c23ebc7450fad257e3e187c7178524ce35e87a4922743148b8817922c1244631793bf00ed241e88288b382f247b2458c03d21d522b605b80bd205522a60c08179249122760c0817922dd224e0bc817f22d121660bd90f2909b05e40bf9236908703a408a43b5876a5522413c17b21a1204e12882552195202e35d90be8f032f0c2e38cf48b8b1acc74b87810b89200635d91d88fc700cc426478b828256722a1c5432e011e1e3c985708f0315e43e08e968ee70cf419d8b848ee3544470c46698eaa1362324c3cf25b5191e8f3925302f243fa31fc63f031605d40c390de8c7f1c5c0b9817121cd018e2fe806302e205dc87845fd8bfa018c3c045fda1ea477c0c9925c8ba340c40b790cc8b2347948b3816320b915ee4f18d1e872f07742af8385072d1536083921288ef15a4ac444398e4a17421eec96d08ee11e4459836304f20d721cbc0a50d4a505448388330c8e5bd2006c045001904a6094812d025e462a0e0c1410a0906f69a882e11c65018e0b9878680b301c46334035a5ea06f40e08439069a0d2c1948397006a1d1c98185fb0e461dfc191831d2dae0c940aa933b29ae1d1cb3483dd2cca01640314507a1f6493c0bc91e2837b070421c834d06960e5c01a8747260617ec19187230efe535c18e96d7064a1e7c97a868d02aa59a40de8e0d0a4635ca0dec507037a2c9c02c8d6e837b06f42918b3a837b09a40de450795f209a45bb4439838258f432596d2872f00d40e08747260617ec191831d2dae0c941cb8d21183e2c645ce8e6708710e5e18e8323072e14d4af58c1c872f00d40e0831d2dae0c9497a8507072e147c69b45078a3e2c6a1cbc747260617ec1cb84a98a3e2e821cbce6704bb147c699424ba2d6464c0bc90d4838357ac0e0824b063a097417bc5351a01097628f824a83830bdc12580f704ba07043918283267612a4338821d0a6a4bd41cb8d7f0386181c44e816712210e5e12e83970d2a0cbc254c24b0e464cec19283dd8a6a147c59543978e464cec1258325072e14d459843978e464cec17b824b04ba00d41ee839725ea1c8c99d85351b450e5e244828301ee1c8429a8581072e17ec4ea8da887bb1c8c99d824b038214d46c343978b5e0a0c3c787412ce6257a17bc24b06461c8c17b933b27610bde3918325063a0c8c0e0824b04ba1a543cf868d0a6a307457b832f1859092e12e81c106460c74192824b183e3144622839715f1092e191832507ba16ec4e2824b03820c9417b89b916750bde19281c116721cf418e8b1905061e2c4058845066a58b2125c3dd04ba00d418e824b05ee224c40984a917390bdea51895f0bf6275468f424babd600d412e83dd064a0c8c2dd89c504961d243a6821d03860bdc4af8801112618fc409935285ef32fc17b8d70849719ac39193030bf6092a1eec31d07ba10e697a8d1c87bb09740e0832507ba2ce45a38b3b0d2a1cf499243dd84ba0c8c18e832507ba4bd401b43dd83820e5c6fb85232bd635a21cbc695065f1cf42b0936684bb0c8cb6b83250e4609741978397198231345a0874d183217ec7ec8059843a0a0c33b8058872f0c8cb6b83970a6a57ac61a4397adae1c8c1cb85350f3e4bd43468d9e872f0cbc141878f04ba0704b6b83250e4603dc1ee8c190bf616041cb8b6c87bb2c443628cda872f03dc2d787210b022d3c244873d1152274c90795eb165d0cbe39196d7063a348429a933b1a0d097601a81c106460c74b6b832528b609744218d21126634ac58f878b0e7e03dc3908489065e347c2d88859104e22740e192f51a910cbe3a4893b260610e46a4425d86465b5c12e94b11899097618e83232dae516c01a81c1064a0f7412e8b4f1cbe0e5c39f8845105222740e18e531276395c2d8887f1c81097619296d7038200d418e832328b60f741978b6d2cba0974757874912764c0c21c8ea484bb1224390878f28d20972197c745064a5b5c0e08035063a0c8ca2d83dd09121c8419796b911a6141c489851f1cf1)) (q (ReplayFast.packedGroup 6 0x504c013824b1f9e1bec35887930e2e297c53141e383c612e2454c6b12b0e1c5c06480a900420f6cb8e424b804e267c4e086b30f6606c47e2941314b222a435a824a93830d644cfc1b12826009c3598a5f14b202bc45681b1004e1acca098a592b0e259e405816f100122b645686b7115322a4b4548b18a72148c66f47b3878a389a3c5ca091161142e1e2850a863f0c7c3d844e793422a1c4e18a94863f1ecc37f94aa804f1d1c0d8948326b21954013819d063e401c35989fb0f160c641a5815509ce4d2c4d844e782aa262c0aa89c0863f1e4c09b9592804f06c4013834b2905093e6f583d11cf903b60b48038804f06c4359900726b227ec2f180ed0f16520c1a48341006a4d6432d864b200e1d1c193824f09ce008401396872c0602c418f4937acd21adc51b44e7aa8e139c49b48ad933e259a05ac8ad016903b63a38793026e044c01280ed01d62b2a3c5c6590c962abc9b2878b149d2abe2d181c6933f267cb3c922095172384545818102fa05ac8614a8bacfa05bcb3f4a878d6a1aec98b9223032644ea536c5fd150e1ad45044a499492057c0ae90449463262c35d842693f706c49ac864b13cf5b4c23549a983620d34a41498b931645fc53692589317262c536815f2099262e5189192863f018c2fe898b0d6e27ea125c24b135205a418f49c18d760b064f39680836306c4aaf89c083630b040d889c11516297cae74a8b9382209e18d8154863f41840bc903485830c7c4e0859d104e0e4c1e0815503620b0428481430682297c52986b306ba0c6c13e489391260a9253dcaaf2439209e41381551381224e405816910010b062cf82c0904f1acc0d8831f0b3e0d04449856915162704ab89389104d224ea1483c92026224a413c341104e2b1a18fc503036327040aa89c114f6167455b831f01021d1c3c9831103624f940a9963d01e259bc565c9472a8d0c7e4e08ab72c9a0c7c2354ac7940e1ad44d34ab794f62adc2ce864b2da6071c2354ab7938253cc0aa40b9817e031405c903085230a440144ab5ad9a0d72548c2a502da202a53dc9c10e8e40b4b784397866e0e5a4e0c9c1156a167453d8a910f521e4c525806695232ad453d813d0b3a167c2b489c115222adca788abbac560e4a55bd58d0c7d2a463c987472c7a19540334a7b956a15a453d94f10b3a167c548834328a62aea548ca9113822ad42b4859f0b3a29ec52f8a5329e218fc41f813728a656143a983c1156d2afe55d863e9523270455a8a7b0b3a167c4fb834b01a2140427f87472c7a59bc54882151cfd2a4604c835500422b0c3be4a7b956a16742cf8abf0d662a4453d942914b10f561c9868d25ea100c1ea837a95871c941bd4abf956a27042ce81c72c7a167c53dca67069629ea55dc34b120d2adeb3787ae8d1f1a3c11e8666956b140c541c0352b95109e2138fac92db0a944d0896d02ba2a0a0e9c1d31dad2ac60b5816102da40ea456c0c111592a1e54388b3956205cc4594ab1a20a05c48764a7594ea47b48828191250129d65588a7521d92ac60c581852461270e55889c29567448492f818524111e064af8ce70d661e02558c6b7030a490a555c48d0fa927deb3486bb14cd004e0688012938b1aec4e249c193ee2aac09e89c10a0615a42cf958d01fa00748d08aa0937b0a940b089a0901726f435b880a955f1adc92147818f921e02555c6b313ee2a2c281859f1382294c554846b25ea52945484aa1869618fa548ca670d6a28da4e0c46b13ee4bd43598a8b14a652944d085030b3e0a942b48a5f02e62a4441f95b113822a52548c0af120d270635d89c095170f142ce850b92b2142a449d42927820d72400c8930d6e200253fcd6b1ab635a43f58d7093ef00d42354891912227dc0b9817121d1241e2838aa115162a444834a6794fe299c8c94aa9848659c24e0c9a102e62702553c03507052a968c9816f21052a8635d8506952b44dc35b915a952305cc0b886bb21d92a2e35d8a868a0f141c545817302e2438a545d111030a47e2543d2032236061492c4a8391261ae44004a7f82d605848bf4a7b8d7659a24b6c9a1054a25b40ae86b723b129d60c3914894e71aec9364a6f8c2e01da4b6d26f235e057495542a5a5a225b20dcc2a5037112e635887930e2e2424054865100424d84b8d84b894c72424054865100425c72454c8a914c643ca28bc6530a2d292eb138a6a8a2b0e4c01083d70a292896512816d02d6410a213ca4b084e057c8214a6d82ba05a48384a6b8c9a19741fe4a6782ca4962458d20925aa062492f43ab874a0eacadd817922a100fe01f88b094c705f48af4a5380ea294a52fc06f00d6142252cc3c90c5e294e0388508908704dc4214887836a221a4f3c9e702fa05c49384a4fae2e100211bc245046d292e2139176949341b40b49178948f38ec7648dfb1d86057476244b98d6212e24d8c5fd02d626c225cc4b92e3d209e0b58826948305b48264a25944a4622123c239048e199a51dd5c5013528560b5816123091fc63f88a14946f28a48cc908902c6497a1ddc3bb073928c60b19082945b1a3c2014a2982d605b48294a2582de41ea511c16f2111287e450843e938749bc4e1913693231acc638860518dd233e4c888cf032e3b4488643fbae420fec74f4a0d803e3742019c02f006600b482440bb8176283250cc17b02f24522458c0431161) (q (ReplayFast.packedGroup 6 0x453491a8179257d2c7e62c8bc2963b2f0cadb87bd0ee12c5e5fe87b717f52c563a695c6962301c4a594b0598d631b43dc8c689607048c5814af781a62bdcb094b03825e47ea57dc12b023e48aa57bd42f009d1b7e36f925c93b744b49088179253d22b645689da95d301bcb1949dba8ce4d42456c33b26a11fa645689da89d306743f443b5825e0ed2272c1212409138627284e909c22f92272cbdb09ca2f42572c2f30f052b7e19a833b192d2b7619a833d17512b662d7878f050659cc9a749558f1e25522c9c52f1b0911be23a846f00ed163e2c785930b1a4b3211cc46128965a2432d82392c9115fe2bf8ad895b70f448eb94bc95b316342c992d295af1f6428849f58c4627d2569d1c7263a0a6c9744ad1a23e06449034acf981e4e046ac4441aad6027cb09808508812b2e47095cf0a152b1e02786d2941314c45044abf868650a44ff974700052aee3aa9760940f3a6c6a182bb19c922b619a8a0690271aac1f24251902622b41288255205d22b645690329027204c0b18ab7956e094412a90f8956f43fc12992669027204c8d3825321a12ac63549648955f479487e817924a12a961e483c50da92a8e1ac834b1156011c0228a95893618fa520ce1914823a62548c04500960aaa13bce190a3e39a2138c27104ee01da545c6510cb21b4a38dc71b189129ee052896894831474734493fa6ae24fa19cc3391d1928262958e34940f0cf45d249f58c3257e448549db9aa60cc460449d595462b743dd8ad4837308340dc4723a2ca1e7a09fd5cb027e1acc19280350e45271609b863e8e4726944e242c9859218fa286c7230a19271602c850c8bef063488a4339865a0ce42fb497fa50242a40b191c2926f276c520482b872a20aa3f3d0df04a647da124c211049206e2347c5c5223217f6900818524ad17162e2910302f247aa2e2c17302e243aa031c0630bfa25fc0be89f4897b0f4c7f140ed82ba03b223dc7c90f82591a212c16313410fe64e28a7a83c328247c88f4b031e3e0a09fc3f9000a4d241b5813f14d60e0a09fc3f926921acc1e28a8313aa00141b581e1027e11ea1fcc6b315060fe41e4842502820d3425e85c5285207e40d744bda5ea51343184425884a0fe41e48a830d665854b4f807102864bd4317835d0b8a0c44a098343141a12f4b11442595060fe4359957f2c2a5a7c09b92f50b8a1504b9180af157d0fe6541957f2bf60fe42128a83054a1a3c09e87e68d1f0a94abf8a070fcd10961fc8a832afe57ec54843f9950624dc3599723078a143409b85412afe121454585c507f20f4c3c8879f0d1e1bbc37a842495171acc1e2848507f20f4c214868f0f22572a49bca83078a14340a0814306ba04f49228936950f03a4a6447e782d620022b6c32b0ad919ce3c687e68bdb24043394125824a17b2031c14700c529b63c696c094c715645bd4a598e82595a433c55910cd293e04493a0910f15a4b3b44c38272130a1fbc3bf07ed206637e88188d3b081444344cb8046132a2aec7550ab9056634e8158948344d4871818721f528a63e087b91c39288e188835c941328240bb81831eb928267fd81751ed9281e4e094d68afb281c3e0857c940f3b9c67c4589adb61624871817b222127ee19e83350bed270e4d881548a87378c2a7854290b3281c42688588d1f55cc34749c1864209ca222c6570cc21112241c0d70905109621284dc90732f0c41c95b693631e54a4649a9a0ae05bc8b1499fa05605bc8634999a0fe08bc94d4927924e14642958bd2924f2fac28f8bd4915b094c84848a9874a4ee2347c68f270d17561e995c48b7b17542de8aac904f4c5c4cc934086ff4bd41e083d506fd12e625c85370a4a36d21c6c16b07191ece1f885e28e2f1c5c85883e721791c5e1f583ed266d178e2f1816102da41d22f1d25d02ce421a285c50b24ba05948cb450b82c205ac8c144e7863650bc18b41b1905606c21c6c16d20950b0655882c120ce05bc8b842c182ce059481e41e3954a05ac52041b187a6071c4938392804f06c4a098027027a078c80386b114be5844284871726c20f6c0544259a216094c93541fb8292052c69d403982da00e20f1c1b1004e563409e94130d6607ec12c81e32c220b04aaf8fc514d90b061ac825983f6009c09e96110d6606c4a098a5904b20b24aa294f109cd096612c81fb004e04f428483c12c220e4a12cc027027a040c191846a83f7009c0d893590caa1d1c3c98066804f009c0d882c083c70f2480940278bc606c441381e3115206c401388ad0bc63f14b6689b083c7209c01388ad01a2178c0d887930d6607ec7e786b103c61bec12c41fb81a206c4a0986b31f8a1ecc2d481fb071a29b212cc2590b51078e7e786fb2826142c0f148ad8bc6009c41383f10362504c35988ac915355dc2d48502904f06c42f19007004e53c4a41834102aa26c22f1c359004e178c3c5c8272ba1178e35989a90362504c52c9587004e0fc427344b99b82147c6ed424b900205944d040278362009c12584b9026e514c3a987ad0a120f042f144b98362009c12585030f1612e4545478b8282561c55d44b98b52117c9a544699452288c8cc424b8362092c160c21928a5092e0d8824b2b120d2c0d89413004e092c45486b30972142c234899f27be296416086b70f15267e35980270362092ca0988a9115b296445644b98362) (ReplayFast.packedGroup 6 0x18bc65f8759084a25722dcc3270b720554317842514ea2d5471987650b2a1da4314927c903f135c26c862f0eb2109445645b9a94e4fb426b83952d4253f4a0b85b92d9d11ee01582cf0ae60c9c9fd944d0ae21a3423d84230aa61e7a23dc573064e1a343c8857102aa2c7423d881f0c5e2a649f68a4f1055207e212881e902700ac167844f0ae620fcafd8327095e51342b88681102610ac211834d124e1bd43cf4927864e07a40aa84d709b21d640f7893716aa09444938591997e16440c3819121f9249e41c87690a5e2ef241fc44f00561fa240dc02b0ee21fa60aa82c08ee3113c0358102889f00ac0aa96d517ca535c13b87690b1a2f0a13bc27720e605b492d427782c2059c84240f3884a1fa2015c15510362b1c167956b089e0d5c1a4942900564db406996e52de603cc0fc863f107e1dc2015c44f06920b3c563881b270e0284a14801f2cce311419383572ad6055497a96690c4e09dc35b8a150056249a3b8c58f12da1dc2343d39f0731072e0e5863e889f0b3c193881b0f260554343944d27f6033c053834d2bf612bca6995a12852311434689ff03de18bcab986b10906319c4d086290f9205242274c6782aa2c0a343c2cf064e55ac563881b0f2605541ae83430f563264050809f2c2601ac00e83e50222074cab986872cd2319c5334c9990360d743d582cf064e2b1c3c981550d1a4bd49a4966915ee55cc53383e5270e319e35d957f15d22c0e7198b0318ce32060a581491a6d319e93c85950ed249da563c857064a04ec5634c45abe251e2563c4c310360d743d5838309860fc483b823d049a1e4c0aa8ac7098641dc0aa8c4503a6013a622c9070f452b1e1f8879303a62b1a40fce33196e1da4652481b8ae6206c193881f15fb311458e481f902607a4b09481b8ae60c9457e81e9070519a60898117004603ac40f44d7872a19a20a6c74b09aa320426b804b103605320b4d1c702d24afa43bc3b110ee319a58bcc99162e2f0a23dc47b1c661efcb2e4cbfa36e427c0b19274996f46ec3b291be9483037ca9049d5844650ba2dec5bd13a9282646088990f051e8e5048a40825704ac3d14a079c66281c3df8e850a4636ba4aece3312ba281a447c1ef03e201c4447495d92ba1efc1708cf2995f059487a40e78dea1c0437e870501cd32a63a595e909b1329e4c585950b361e8a652c76723b50f2e1e593ba9947194c7754c9f9c922f0a64ccc9f1932302a64fc7bf0f8a303a64dd0ab262208bc9734c998f76303241cc0351071324e36986d50d4e5c62622cc450f7e31421e5c3cb03e1324619288568bd717aca8148578206040403595ac87130d841d188570711322e0b6816b204d252e069894a98e31d2c63840698eb201a218ac795062907ce9cb92a103e64a62641c16922d104a60948f3c99031bbc37a84d698fb31f40b38165208931f6836816f22f131de63b8cb90a4a331263bc5370a3e337a581c0951c3109de13b852b8a5614647064a6fa4a605948c6415d881e12e2095c12b209e057c8c0412b82d205748394129825241040af9174825305a40ae9068824b0494094812a825b04b4581444f889e280c64a412ba566049c095919485b716d416d44fb89fa13ec03b46158c2a29ba4f6c9ed23f5113e719844f1a2531d610881ce98e72f745cb853d175131c6081810129ae10f2633c3b109e1316663b8e3298ab070c33b82348b2714c42c94c518a3214ac7094c15988e308429e8c1492bb1efc4ae4c458a3214ac7074c3da10a05bc8ca4c358f7e35d22bdc381070a15ea618cc310f761efc6404c31990a1f146414c2d8f821eec72e4c298f7631f2612d1bd02de4292400c8012365308e929816720fd304e04f96c701413016602816d02c241aa602d24f02ce41ea5f2cbe502da05848364be597ca49425fecbfd02d605848bc4bfda4a205948c54bebad9205ac0b6904497cb059c83e494585820c4445c44418d5655ac4a28440942311945084bdf9b5a1ef46d84bdb88e21a0c2014bd9abe61e0a5e8ce0f057632e2134d09302ce49b2119c67104d2086c1194bb98f7a390a5dbc28705590fee1fd8eb6976b303c60387bd18152eae6b4853d193d2e9612d948e97471edc721439da73e0e725cdc66f108d2e566f687bd1be12e4e6f787c31be501f62e7832100f91a7634e82ac8c8b19142884b8facce0b725c4c605294505661c28158970700d458e46458f1e19125b8c7650ece4c6a3a4c48901b91c6e38c871a8db31d2439286d8949329245b843f381424e1c57b83f30d062dee04283fc96eb1d141429432927f0ccc49f88bc96e71ee46a146d195520b02032c0650da241fc0ae904696e3462c83e816324a1090606882411efd202e4d082a502be202a5b6c6570cc210ea137c03d04dd20060b7909a8cb3194432c86cc884b2004212880a92ef0944b4146df8dbe25da5b5cb2d24a606548ef4b6784ea39b2078c0f12ca92d565aa8b67246606148a54b67830e062c8774b2996522d3c0c390f096af2d5c5b987c516e12d5e3df87bb16dd187630e861b00ed2d568839283032247ba594c18b169d1b7e59486de969f4534942818524692cfe307950296731d342744b338e9a1dfc37b82d8965f0f0c2594175965e05d470d4b2fa50a05fc8844b299652266c8f8818323cd2cb60c4818f23f92ca60ba817124692c9644e90d89647)))) (q (q (ReplayFast.packedGroup 6 0x5d492e818b223d05de1fd81770bee494a0bbc177030243fa1fdc175257d0f7608b863e87573bcc156416982d242b21cec6f711290e2e08b952f02310df683c839c828f051c594436b8e3e2b62162c35b07b906eeb8181ba852b05dc596423f8a9251720dcc23f0371015602a83aa841f1d143da41d38aa2175a071c7412ca101fe19687d68013157c14a40058716038c03f800506d61bec32a864d0de629ac2d185a10f3e11c43d682c50011038e9a4846a81bf1edc6bb407f87164d241be80e301be20ec002836b0cba19342da85b7041e1afc343859d0caa1bec3d6800900fe001438281d3094a0fec09e84dd2c210fee03f85b30b6a20e4790420f8caa1bec2ce87ad001201fc00285b303a6083c415437d80fe16d42d9862701be3c8c32a87a281c716a407186550c9a037c366800506d629ac03f837d203a0f9c40f882b0012159c01340e381be01fc32a85b30c9a16d479180e286fb01fc2d985b507f6208c30085330a3a362a162c07f0b6a16cc313800503a6127c41c902283a701fc43840df8b4e16b437d865501be159c99487af248a0b145b09545107616b442681d306fa11cc9b542c58b5a20ec03f865d0b6619342da85b70c4e11acb4694f103a60b147f3877b0972383c4118e010fd638b206fc5a70b5a128c5b0954501be20fc42688ad88ce15da426c07f0b6616d43138fe7054120fe002836b0c9a1afc2bb44a3801216b4251883b88e211aa26ed54509b90dce18b8372894701fc75e85b50b66189c002887107f6128a41ccebd07f520ae75e8bde86e70ab4193420f86e6083a411c07f0b6616d4710807f0b6616d4a9a477b8ef6001240fcd731ff236b240dc4f715051dee24f84a51e35128e25190228ad738446e08e2f0fd6380a03fca8300fe00141b5865d0c9a10144f3407f800a0dac32e807f0a0215ac07e801d0ef6033c2d18a3a8ef701fc280856b1036557ca6b877b1496034c4e0477baa8a5644031456b8ef6207c0aa831b0ad51dee03f800506d619342d1877a903f206c285881b000a0dac32a864d26b25b4c004846b0ac61afc25c407f8df61bcc3bf835700fd1deeb69877a9037206c002836b0c9a5b4c03f859d0ef729ac235407f8c9a5b4c37d86550b6616d4379877b0b5a1dfc1e3807f278a1e8e6a0846a86fb1e8c1be481b8b3e1bcc37d83570efd1216030805b09091e0600b87809027327c3e5c7cb0f8a1eec57147cb95ce1efc57047a382c205b4762478180ba03f23b8c6a9027d1b46ad286131131022e3548683085650f404546c7951623fa215c6ab085657b43694289899e132414441cb83960d72317d45126a118a6ab5863e87971e049a841bb8ca606ec1e545b982aa18fa136c83d104609b22c8c4830646572a2b5c00506d65934b318a6a883b10ac058415f883a0ad4159905b23c2057c8fb441d8ad60adc84892a502be499a045c667083a022a2b5d1fd20be057c8f344218d56199c21086d28a5f50f431f4173955e05cc889818523f505ce0b9817121c913965c782d6811f023c0a944e1800653e40f544d7939a1e8a241c02b08f70c74ae54457aae2113e21a88b902fe06444d444359916267a212d2b1056e4a921f1c6b708ad023636086c701190e368a7884d25810b3e0998668859b1d943b4931e816302c4b6380ae827f1b5416686d282774a0c8558163238904b6abf95fa82531a9c31640e7881e2eb2053c38d232205bc8404065825a2bec27292b2805700ac1aa806506b200aa034c13f004d019603481550582019401580991552090c0108085064e1e4434680a725ea4d2445f86b1134a5014a6d40a79552090c193868d0f2203442b99349117e2c74214858f28c209f2034c2cf0056019402c810280cb00ac1ac8155005601a4053834b04ea292452383270f221e5c34083e300ca04ac07396e5082e18fa073c0a700d205540158a4904ea0c9c3cb80650256291c3c8868107c60d2c2b884c10c7d01960aa834b00ca1acc3b48bc30b2a262c3658a3701ce1e84b7294290f964df446e812910760acca5c40e782aa15cc23086d0814f00ac13d827501421a0c9c380f3064e1e449a4957280d300ac13c90770696029cb7295990ae6039c03494d709ad029e0158275064e0d2c687802b04ea0c9c3408791069609ecb6a907702aa15c4a6b883914820f8c31f402b82aa00ac053813b06ae0b0209dc13b014d03ce35486ab0ae5029e0158155014e1dc421a80f30582035c1a6942903f255fc2dc40f3859e00ac0538771086a0c9c0aa881b01ae0d3407992f515d103ce21280f31c6632fc3b391c9215e058c94344358ee2029c167802b02aa0c9c34081db0ade15ccaf88251869a0b020f7c9370d7629d2053c02b089e10d441f944d27f657ec05381ef090a0d34a14862f0b7107be053883f2bf612bca268435089e0b3c01581552dca1aa4193834d07ea0f94a149727085607bc2c8893716aa09443b48bbd0a5e2f0a053c83f2bf612bc9fd944d086a1e4c22782cf0056055423d8327014e0d34346942913fe18bc2dc8483085210ac2b583d30cce577c2c88629178624dc5aa825109c118a63b48b548b7305542128b0288f720fc21a834d188910d622782cf005605542b98571107e51349fd84af2bf606bc193881308f612141a685b9086a18a438486fd05ae281c97a8631084918a626b881f09b2) (q (ReplayFast.packedGroup 6 0x9c61bd824180425682106cce308e219645ed868307fa018400d820d1fee0dea106c05d00be0184120401199c611c432c8bdb0d060ff42d6850109fe083402f801b2a8e0904008420d99c611c42d6850109fe09c432c8bdb0d060ff406888c5041a3fdc1bd802129f5291610d8672948713dc51fc5670b4d28a66ff85411b7927ce2aa8aaa93a3101c8e8487d829e123443e49938ece44fa43ed46507a221f440a444d829e15641e8844c930f13dc013493592be353a04acbc3012a0802463c9530a7a24d244fc99311f520de02389d08fb3101c08c454d8906136a23dc3370a990806100847b1a351cf6013947a8d4b1a9434e420184021c6e3cb95ca89571d2c186c81b0efd080670e820106463122100c30d1c3e08046fc85610e7a24fc5ea4201861a387c19a84ab1c2e1d5438d8e1904023874b0e803517860a5c116889f0c123852100c7d90956385c38d8e190d4e1d541868e1f148a28fc5218797163e570c21c860f153a38545b38db7167a080439547d98956385c38d8e19061a387c39f873319762f0c179881b2bb11c6e18689868957381c1868e1f0e760a0c0a7855b1efa2f52186d2e10956385c2d8830d0a822f545148db6861b0c3470c96e5197637e419684ab1c2e0c3470c96e519760afc5ea44ab8956381a2e1c1490b8512ae1868e1917aa087ca148329282614ecb728cbb05064b840a788c7108e21144248fa70fb212ac6fc85411b6e20dc1e88b9e8957041c73589cd03b23cdc5e1430d852e12ac01a87471c3a2f5438d821f13e622f44238a631c2e1ab4a0984b10a7632ec1868e1527fa16bc6db85411bf201fc7034a6397aa27cc45e884725c2087c2b68cbb09621ac46db8a6d1c0d27ce1988bd48c6b1d0431a44ab93e612ac1968cba93e727cc2558cba94531c9c70349f397862f5414182e113e6385c301946c93e70a5c180802b2825261e70f86b3170628a2255cbc30d66098c255469d8f1e4dda08fcd690a3e35ea060c3871b0a00d418e8d8319fe2eac1c38d85063a33fc08f8d7b13e60abc22a8bb101823572130c2610ea60d0c25896f9050e0bacac6869c8b27533c2d6411f9afa164c6be80351b06047c01a8d83063a33fc5d58263806a0c8c2418218823f1efc6c340c18ab20f4435280a5268e087c198814f10d6219c4238849130e03049e1885f0ff6123c1318a6328ae067c0fa83a5023e213a4c4d33b08e2350439487d32cde1b5435395a707860084316806d270d227e353860b2d31201634087912676350439488950fa518d61c285b10f1e12341e889892afa201442d8ba50c691d262d887410e92232a3edc89f0b961f6c0c2826294d70774b3d93dd2d51293e30187ea857f087c3a081dd057d292e19a8608948f178c07d88e094832ed475e8c090f8630323bec19d0e960be4a3a877d09fa242a455c4f509f222aa51dcbb7064d28de2ac855b1be528560a4814b1a79281e05493fe9387573c273490993862e02379c6d52b46288a36fc6f30ab6158472042958dee0b520bbc6df02ee0a52477d4b5121119366e788ef0c9927fe77982d891df156c6e748a18f6e2fca3dac6850f690e4645083910051186e33f8a7d0c163cb430d88ee8ba70cf42e949fb8cf619e459544918f86383a1dcd2970772579496c849093cf02949e1885f28ae1aecaf149cf8d5e50645e383951a52124c45049cd8e722bc24e1c337183527065e88d1893631ce4a008107108a3e9c57849ab982214f461b49a5a0de05ec82a499faa8a018a4cdd28b23e212b4948498d996637a40ee8bca93170d0418f42e7867a26aa12bc1ff04ae0b9a326c5630c9925b6066936e85134a443b4927a800b0014144494b800a252a046c0050119022e002808a92bb0014b624421800a108218ac00506290fce00283f2926f001459c4239800a08e2123c005048d249e0028af689d30014274482d800a20b2484c005138523fe00289b091f70014ac94237800a08da20fc005083d237600289ce9033001440c4067800a019a45fc0051ea9225600288be90ab0014b6f484d800a23ea265c005099520fe002944a90770014ab94839800a55ea415c0052759101e0028406904700144c64463800a118a221c0050885207e002935e809f001402747d7800a24223dac0052739199e00286668e17001438547af85c22152004c00927aa232a35fc6bf072d1eb61a2965b05160d143a996b7296e50a431bc63709ca2c440f5471f8e8e52b4a5b834505161ab4b1b86372cce1c7a2d9cc0b180e300c5bc85b28f470e14531477b84be0c6c5ae471faa061e0a382c7b91c191bee34193a28857001435586530cca10aa32ac6530cb61b322cbceb1070a39821c5d591071514be2978316887f165c7e941cb800a072a215c42b087d16d62da86548de73a142aa8e5e8d7f0774071c6eb01c51a1e0bf9224825704ac3b48a488cbb0cd419e8ba68cab398c2aa8e8a8c9b15846e14601850e0b62166c2cd16e24cca1c5c38b0c7d17de14083968baf0d3c179833f0f06089c59f45d386762e322d9c7350b650fa682b920307d247fa2dbcb252cfd16d62ad85d28b671a4cb8745518aa244740c0817d21dd15468ae92d289bb30341988d5689471e844fd42958dbe0a545b5899b23cd11ce3dc8ade87f732d462182e11be105de0c18b6a82eb05dc0ba818f0306065c87a417582ee) (ReplayFast.packedGroup 6 0x4e1c4ab8049008a011c0768ac882bf246402d8015270e011401589570096012402389e312460d3c5648ae7135e03b632888cd14664f5c5098093205e416c0c2849b20d100ae015803502be03b448c415f805600d44f08149005600d44ab804b13c62b2434f89e105522b9c39d8ae713c24c94549402b805627844ab815f1232052415482bb064225e215dcae115ce1ccc0258045050624fca8c853b10263e5c51942a9a77e1aa4b728ac916ce26bc2fd972882bf00ac076c95704ce016c00a822d270e278410f8017008a011c0a8814906625d6442388112786057c50993d714660294a32902921fe08bc1a690f721ea0aa407690c482bf016c00a822d270e012402280932d0a40a412990688057017402d8017002a011419180ff02a20c949c3815f2dca111415d83f5125227744f28d1f04360cf439985b1137e26ec2b180a52986210446b802b2786197ca3289b704ca26221fac3f512a624844ad894905061ccc3df869b2a3225049b389310a76119c54843f587ea25f445d86a30e664c944b543f587ea2b8c56286a30e764c9454647498f7e1fca1fac05d00b60114023975907ea06bc3a443f5908a0a0c1fa8acd14c216c439a887f152d0fd602580450e6624fc29d8f97037d0aee47288f1122a24743518733264a24120afc3250646057c47282bb11e223b448a88e9277e0b843f0890e82bf0c8c02e8017002a054407f805b00920114023822d270e4f3c0af892506620fd431f835912ed057e191805b002a08b49c393cf00be017417f801702a203fc024804507ea057c1ac832d12ee231a0afc049008e057c52443f580be01841a58347277e0fd497a862c8577247448c88ed006a0aea3a4c59100c51c263dd82008deb119453b468fa3ee443c0c2924c857723c415d891488cb119451946898d1229921c3d3bf0dea0e1c5648a3314ee194452c4387a77e1484502838711ee27a4347892d0cf6291237aca93150a241451089f913f6265449e8789043634fa176c74d05d91a3e060810713091a2654283851441198609087488ca3255c56481dd135d18064a0894f0f8e1f244ab803512a5056e4ec93bf1582012c00b80150ace29c4544815b070a1fac0a7876525111406052804b008a245a1a2c753068a14022f6c5691521102e20596a485db012402382ec8bb328bc02f80610f6e28d41a593bf0ee1042668f898103ba24a2003c7f5100e001c08445018516226a249c385158111961c28ac885db0bb430044458096012435396188523012c02280470d1d03be077829102a110ee5ca8df486cb1c2438082eb00ce0ab2006c7550d5e4fb4a5396ad04160f2400684f906ca119403b8f970876032c545400d8a022bbc09b94a72c2a1abca5393ed04161404577813709261dd42ec800d088a131a2ecc43b0cc22152280d4a70a02206cb0a450189761c04357849300d6140421d82ab0ca21f5a280c90d0dea1404a0596e10705140638086f5294e5a844ac83d30d1214021b2c493294e4fb410587550d5e5ab427b936909f25294232843b06ca19442f691290dea1762249d4a727da082c3aa86af2d5a533448082db092613e45084743a94e4fb41058837021a11944e74485808a012c54893ef090917263a181dd0b91232639096ba8c6b087c31a442b89a210aa45dcc4f0a3e31822abc9a71432155a44cd05f02de45a2251c4a3087d225693a9225030a44f218ac315105921363c886811099131e4e884c728a5222e29b820090cf1aa4a79884f89b620ee18c848290572584a3a811b00cd1fce01a80948eef03a4a22474983ee0adc427443388664fe237dd57f10364d922f8c6591f49179648185f08393179421981c88de71d2c3bf90591181070640d81c08c330f1c25945f588464fe22d5c5ab1c1214cc73a45ab8a4250e2296c2171131140635793ed0cce4494b7b427f835a06ac03b42498d9616b20ccc55b0331091e23385f4847308e42908533147908e64f8851d13f1035600896d708d5025e50b801394c2146c54b40118492035400884710236004c3a5876f018e025c2bb85aa812f025c1ad40c78d060f4c35581e91076091ca7d409781aa0924009874b07e2025c9eb94d10aee193424d80cf002a08e49c34013802611c406385ac83970d1c0e540c7818e035400884710df6046c067827f0aca1404b378a011a8209d41f945018c32448c4fa894d026622ea13fc0c7002620dc1ad423986360d345a7852d087d031e34184710df6004c2d2842d0236031c11c879c818f11c412497510027035400886250c46140406380970eea046c4e884f7049211c413f9569002607a42bb80630de6055213fc2492bd63bbc00884f70bf611c437d811b0036005c9eb888b092a110c13f87491442147450d47498f321d24532851d14711d263a48a4d0a3a2a123a4c7eb0e9228f21a9c49b00c509263a386a915020d2c6a0420d950a289c4a488671a3d025e04b80d5802218643e94097812e083404b801b0022186408d954708e21a0cb3788951a81025e00895eb08e2035431288c90b5a13dcad1806b02361d344158775012e186447d8b151476438412482d881ab0d6c06a8d4100221864238801b2b4e59ba106c2f3041903563a680110c4618943bb80d50fe613dcad183530dd91fce3a687f30eef00443ba877706b60836023804916650046008820d06b5))) (q (ReplayFast.packedGroup 6 0x4e00380190c01001e02f8013000e129c00d805d00b6005c00a815100c216b4025845f013603b2030c05d00c21e0428482c12bd61612009c01b0026005c00a8045008e025c2ce810900be05440ad8099120d017e030805d00b6017c05b81098036017400b80ed81fa005c00a82c101da054204bc01b000e129c04b80130aee16b4024c45f08d5001e24d801b00ba005c07e8045008e18fc02e805b0092005402f806112260b040b2816b1efe02649c583490552477c87a924b03e608b428387f117fa094c15b81b3038a001c3ff40ed808a011c1608311089d012e009859d012e006402d804b008e018423f933b0aa615da04bc01b0026005c00a93bf0ace15a40a982910d12147c51c80130ace4efc2b4801b002a005c0a98291012e009c07686890032016c030851f0b5a4bd423f95eb1436293471087ea81db4efc00985670ad2006c00a801702a60a4434485250de9025e00c8a71092628aa00dc01300ba016c00b80150036167c2d0878102a603b42248495012e056c1ac93bf0f26004c00c805d00b60114023805f00c207bc12583510f522444315839d128d025e00985a101da005400b815300b6017400c805f00c200d418e891102ba025c1ac89a0812f004c2d080ed063a00d42f68019012e38ca076c01500b601840af8035064a04249c383d50a6a03b20afc15b02be297428f8a9282bf14dc3dc8a6082b700640af41098032294453087bd14a903b600c8a0b142e1ef450740978026167c00c815b1455004e04b801300ba016c0d78108812f005402d804b01da281c04d801300ba005c0a980fd08a1004e0768045008e005c00a81cf0026054c031834d08ed004e02580470026135404b8a790ab6299204bc04b002a03b402d81cf140e158404b41cf81da012c023801309aa006424281cf0ac2152455641cf94d2153c53c41bfa51a1aec93840ed8096011c00984d501da06fc2aa855f144106fe50e855914c903b60238045002a005c0a9804b00261354076815d252247c49459109095a2874052893882bb052c0a489c681db005400b8153008e0114031815d0f0203b20aec05b00ba017c03080b682131e0402580470026135402285510b6e05ac2508a39259612b490340138026017402d804b002e0054022804702a6018c0d081af140e073c02580150026016c02e8047008a005c0a98063035e281c2d18109037e28d42ac8a9682131e0402d805d008a005400b81530096017c030845102123dfc945928d22120c940ae4109809601140a58165114e2882009c05d00b6005404d8109044206bc2d1820d002a005c0a9804500960aac3c08451037e004a106c015002e054c022804b0442017402d81af0b460aac0d081cfa77e262c10681cf069a3bf20e7c019004e073a084c109141e006450587bd0f86285c509802726861c8a084c109006a27c429b8a128443011402383528213011c022810906a5073e538894f0a0228aa084c01500b6026c00c805d0096006c022804700c206bc2d19605006a0aac1bb8717044204244c3815f95aa14dc52841098a722b9a076c34d008a011c5a78147108200ee0c891f0803300ec00c8011039d02de18d8f7e803308e408480190a6e298201dc05d00b606bc24d803a812705f488a403b8212016c00a8045008e02dc12b863f01da026c50b815f123a024c54b814b007503b602280470212095c31f80ed155a02dc008974d15c626cc02e8045008e017c17f897d05c205ca12bc0ed0032095c12c853913f9096612b8047008a018c08493d70ae5095e0e78011047300643cb87b70519073e11c801882bf042408ec31b068d03b608e85db016e04240af81a71e1e03b20afc7bb0031047600c81090f2e1f2c2bc81090032012c4f18bf4816f02dca0780b7008a011c187863e816f4f3c05b8045008e18fc031853b023a16440a482a90522111408480190f12012402f806106960d2428381730f6e1da43b3895b159a096410f830904a618b4423910721ea19fc2ce88b31e5a17643cd840a823b0ca4222810915c62b1449588d326aa5d644a940b7808e01149e78149055e00643cb86b300ba005c3ae82ed01fe0c9c48982f304ea08b408e81730a0e095c0d280b721e90426b7281cf008e057c02e805b035e16447e593bf002e0054022892306960544283810902920aa415d81a721ea477c1a482531b3205ca15dca9f132e2672154c049008a011c07691e102f243e2084c017002a054402e805b035e272c08481a701d9073eb72801500b61aa400b8153008a011c0e7863f0696350404d805d002e03f416041cf869a057c2cf81cf002a005c0a993bf00321e5c02280471f962d5414685250ed225ec4e341cf802a005c0af81530ad2159c35480190f2e016c0238345247a0d0418d86ff0a5e0c5c9c383870b420db20afc4db02be011400b8015008e0544031415f869a467a076c049008a011c347402b8d52199a00cc02b063a00ac18d802b12ae01240238019277e5b949cd83410ca226bc3a8847b14ed00660af8ae115ce1ccc01589570d4624640248019008e017c19e80ed067e111414582dd0dda2b24377875905d629dc4bc81cf135a235c4e9941d2d2a2ae433f95bf0bf6177c409846506aa3cb2076cae712ae0cf40af8ae10d46012c00c89af01da2aec53b89ad11aa21b431e8a5c81db26bc48c805b002a) (q (ReplayFast.packedGroup 6 0x33f414283970b92172c6ad83810bf615a423385f081bf35cc6c48d69001a35c423b8d5b14b2022a06bc0ad01aa35ca056cd770a620802006cd7302b206a46bc80df185607ac1008baf01ae35d43998c17094e1c5435385db015a35bc11885fb0c26095c13f8d5b001a119c55e427f867a1a8c2b180a52986235c4e9885f29462c9cb25844710c2106c31c83890b7d08c606b8d750e66529c11840ad81ae35d439980ad0c1608c62ae8d5a83d706a46bc80d7186906a606f875513d627bc6c48201273615041c78cfd175e356c6b781a90115037e06f8d790e9e35a461580d71aea07ac64e8a8127360ca44d88cfc83d7037cb728d7881bf035c6ba80df1ad230ac06b86a70d0207ac1928b2704fe0f9445b86cd04ca35bc2fd8437046109fe2338d5b0d420cbc118c31d19f907ae0f58d7482b335cc0ac83231aed05660ac80d71aea1edc6bc8d8904fd056606b8d7502b2356c0f280d71aea1d3c994827e82b3022c6b480d71aea05640f2c7b71af10566b72874f07a2155424680d71aea1cdc3878c9d273633f40a7971129c1035e06a892f0705022e04581e52b95022e0f98d190116035c1988bd281170564709808b1c1a08c44c3947a8463022c70681e5092238420aec3b304c1035e0f98d1902ba2cec10e81591c26022c70681e5188e035c3e88cb9108e11549e18bd32dce36d20aec1591c2607940f98d190642035c65c84b11e620ecc1a1845502aa192c7058df717a636d40a48385066211ac1be927e8117022c709815983ca0572045c1591676079470881f31a321e4c3548d891bee5b9465c828528360cb40838745108a05547d38149057a0a4470785391ad61d9c6a084710462022c1a583590b5a514c31f415982b2384c0f281f30642035c6d9415983ca05647084291802211ac0f2c1e505220c8c623429197a607cc68c832516760cc4304948484ff1f14100423183e6346410c941317a632e4b948e0a83e708c4709831d1c221edc70781f31c1a1eec10080112acd07ce11881f31c2508c6118831d1c22219c0e08e0c846308c44b28df6846308c413f8cb90fee36d43a382910632311a148cbd30bee2224705427f92c65adc70680270e3d08c65e98e0f063a0c641a0896508ee384462394291bee36d470585f719725b94bb241f3863a1ee470841eb8f7e08020f3c7c90401079601a8e0e83831f1c100415d9c221c140acc7b701aa383a06bce111a320abc0ac8e131382035c3dc80d51c1905666238e1102ba0cb4141878f02b22cec33d821d0fa221147d381e5038238320f2cd891bee041ca0a89cd03b2383c79b87f70022382c6da8bd31a7e35aa0acc1e5038235ac70686791b121aa413a86852b3e2d9c6fb8f2d088e17ec3a28db5079a157c0ac8e0b0c1638245e985af0d4905767088c47040207ac5e988bd108e50743e38e0d0d52057459d82750d0a2d9c2fd88311c163c7c0f3415d840238443e38e0d0d521f141c18e0f0d061d1c0ae963d1c120d2c1618f9c83d70cac5e941e78f8a383a0f2d5c91c1a0cb40e0c4910fee1d1c6da8bd3043e22f42b688471c161ab4a09853b27f9043e1ca8565001a1d0c26a40d78e123842006c5650019034639994c329ba1db2006c3950019033632d8653019a1f5a03acb15069e0bcc19f831b00ea03441ae820704b22f62068c0d70266186457283c50b46070203ac0d100ea06b437d82f30f060d3c11880750f2a1d3414595e9128e54942f381e7067e50a406885e1035a2c54aa280cf0192043c46083790a8a1142087c573103a043c0f94075869e2c54aa280d102660cfc14581eb00ea07941058ae510360de428294b7062e139c2cf865b045202a41ec864d08a107ae58a80d102660d3c179874d067e0a2c13f8317044e196c0f581cf0bca2b9213fc1330e9a12bc0238783039e237a118c2f3067e2c54068828b02260de440d95d9069e05443a6944d11bd044e18b83591945034658a834f05e61d3419f835d040e09fc0898ae51036034413d890313c619a2068c113067e0bcc572881b04fe2c5418c834f06ba081c118804701a241dca5982c084630cfc179811315ca206c1a7835d040e0c6c9b2827c822709fc58a87950462206c231811284630bcc19f835d069e0c6c13f828d040e09f43ca874d05160bccaf48947069e0cfc1ae827f051a178418d83b7162a0c6483b952501a250a40f385e7058203a40f985ad2bd208c4a59428d84f6026a13fc34f05e60cfc1ae8207162a1d3418d806b026e5ba42eb95d911bd096609b80ec81df20fc23080c70856145a003c00701dd095e003827e84a7001c4264239800e1df2116c00707210886003861a841b001c45541f3800e287a0e7c0070c29071600384fa8367001c30e415f800e11ba0aec0070871056e00382c482a3001c1ad40ad800e02b2084c00711a103b60038882816f001c2f7409b800e242a04cc0070dad025e00388fc80ef001ca044061800e23e202fc00711e50176003863a80b7001c473404b800e0bd2023c007118900a60038028808b001c03b4019800e0d8a00bc0170c8e109200bc9ed23f9004e7e58591233d001e02e805b000e06bc022804700262a5200ac7470b21004e00983410026001c00c831d0b79004e02e805b000e06bc0228047002e00540a8878112260b040b2816b01320aa492790f504a6004a00dc4291295) (ReplayFast.packedGroup 6 0x5440af86a306320c842fd860f061a082402382f900fe0d1c1ae8151006a0ccc11682a9015a33441978b1285530ccc67380971d2502b630786bd0d4617ec1548831015a396c6dd854710950aa6351889727b64d5446a8dbb10d224ca104c2f9033a046c3a682870412227c4ff428d851a4cbc2c1932c851b16542c39330845b1eec1bb415f80fe00d40af8d470a623562104c74d1055057e01a815f111635120afc7bb02be00d468485351a49057e0d38047006a07a43418f1f1a3e1cec3dd8d1503f6066a03fcfcb069a01fa04bc285043e1a7c0ee88310fb65ca203fc15f124600d4359807f0576025c6808533011502b62fd860f2591025e03f8923006a1acc29282ba80ff057cb728097006a01fc05683830116290c38c853319422ecc6c5811f1b7616bc244822d108902b603f815f006a1acc28e8521015901fe0af8747230e14ec7e583292dca025c01a86b304120e0c521828d08b20aa46d08cab015a16bc38e807e855316ac28d83cf0c9216bc33a8cc517ba190434e428d823e146c701420982be5b9404b803517e239d466f8dbb108a16bc1c1808b14861c7472284590459057e02386a90d061b4c23a94af0c4600643a3862502be3c7c008811b230e07a47e58923006a49142b784fd047257a41938209009e0b02023c973008d092619c8ace845b1e3c5ba4221866e0afa107c157105902361a5808c838b1c5443141539b120aa208ac54b0441033633180cc81870b144a8405581860152085c78d041d026e0e28a08811b1e4c46e405d803a132a023c09b06aa0234248827904ea00d41a5804700ba0964421813715460a3408a83c10caa008c07589a303a20dca02ec04706b201741a5844f00ba011c13d835927be0b0202ec34b01360d641aa8275156a2aa4ab589c50d0609e4551805d078259bc410404781360d6413d827906aa011c0468275027a250c146805d0cb209ccaac8aa681df163c1bb409b86b20d543c186cb0b1e09ec13c8377008f011c1248782811b0d5413c827b038a08e408d83590f06026c077808d2a660514085815281df00d413a827b04720c9c1a5827904f607143c186cb01361b04aec95e90e963f0411c80d5023609d401a83f3045a10f40778382887b0d641048ca706ed08b61ce83170452089c3a5843d18e208b42a1845089230d2cb0d807d00ea09d401a8326890b3aac1a28e8a88ff1a0c1fe446f985231fa232c57d26a1118e19a8461867a0a4202ec05d01da1e0a224c1cf0f051116196833705210d3e3e387c90f820d3c6ac443999c233e21f9d42f07e502de05b805d0b4910de19e833719ed0a5637782948857197426e44258296052469c43d9942a0f640fd440b89fe0fde30f878287eb21c49bf43db864632421ecc7b919010e8e09e962a86eb0324ad8837086c30f2425940ff819204e418c95b101fd077e00e95b483ab0acc6d581d503bd08ee1b083a306e906de0db823b13050f5610885cd2be9002e00583f6878b143c0454395a38e460c0c3916e87230e441ca817d0302417c1f890e6872b2c8c1f890ac87234afc8fe907f03260fc488a41f783fa07dc94d438f863203ea0fbc1ff03ee4aa42ee92a4871345a40b1905e870f058c8194381969e0df61be818d0312439a1bed0ff0326479a1bbca8301290db604a803517f50c363a5819d05f20c321b1c6950d2e37d2071c397020e157c1c280e286b70cc41e88559029e1c9c37386db0dc21ba4b494353a9ae54e42d6434f806a355a1a2c51f0b760d3c01b852506890d3e18e85251c790d161928e3c8657155452d42ff864a2cc217ad669180a41dcab5850685db000c9f482d484031f0410042c58e261c543888c4a858715544cd42bb85761fdc16142bb9aa20aec6848011058735141618d3a85770a446a882bb058a5b9464b42bb9aa258842b382ba858b34540528d511a5e1d140838d3b0af6074a161c5131a490aee6a285271a490ade29a852301150aa63a891870646120a148c4a9173909fe5ce8ba1006a14745d44231886a065c470404f847a013a112c76723090826aa280670206040426c8073279107ae3d9899f0a15079e37795d283cb504453741c1844a0f6c33341a9932222ea0acc56509a5037ea81800281831d64274400d801a05646bb80351aea079c06b81591aee0c7467e8baf1af2037c06085411ab602941d98809011632744b48d7082b32ebc06b8d7901be03042a08d5b014a00340ac8341068633f464e87c7040220246b889690115056614781c081bf003406f8d770382037c6bb800d01ae35e42538027175e05646ad87c31aea51ec61581a919fa0d0403a9429193a17dc6b841a981ae35e400684a7004e037c6bb81590f8635d4a3d8c2b1ab62ebc10f8331117a211c4f3808a82b3035c6bc8baf001a1fdc23b880308aa35d419483411ae2327467e8603020e0a142e540df975e035c18e8cfd006a35d439b84a71af2037c1a18c9d050a022c2aa848d0faa1c5424c40df81ae00d46ba8d79001a50a406f847703cd037e6ba800d1ae2180c53f40d7801a1ee43de8d77006a35d2006c0ad006a35d46b98323185600346b880d71af20c74b728cfd193a0b8410440d781ae33f40068d710d3602b401a8d750e6a4c9404540d7863a02b66bb80d71aea07940068d71175e1a7c6b980ad2dca362464e8d6903ba0cdc08380df0682))))) (q (q (q (ReplayFast.packedGroup 6 0xc8c2dd837b006a098c24180952826189c0aa87c928264d44640853d04ea38ac2ff9294825716ec0818681003e1aa436785fb2dca0c8c1bd8035001a0c9429e89ab11ea2c1a081c01f0d520f9434086cf078e0c8c01a815306f61e4462e85030906504c8cf862d2af20c94922834d00e2249c081812a859700d41bf82ff0596314404a42cb806a0c9416542ff864630e40a4800d01ee181c17f437f86fe0c8c1a28e8486ff0dfc191834486ff0dec1928b5f064631940a4837d85062e2410e96fc86f70c9418e8323006a109445d92f5001e03dc28f8035064622ec1bd8e730c0e2d6a1bdc035063a34e20e8cab724ca096c87d41b5836a08147798e6503a10dceb7f8bb68673052c0a48d32866713dc2d3432f803e3cb218accd70a3e32f217ac76f00cd08461088044845322b42b84029845200a2165c01f13110b26208840d228d0afe0b791b884f70df40ca8197031e437213cc75929be0b5a13ac08b0aaa156451442598b4257f2129cab724d9083e72085251cb9083621d8ebd172506a60d48c58828b59fc44e90c302fa16da098ce5f1cba1eec72640ed853608bc57f40af8d06100203bd66f00ed007e023835901f20d2c00f8591041a02bc076813d2b1a0b22076c359003e03e409880af0696115c16040af81f20d64023801f0b22167409895ff1f8a0b04b4482c508d5007e13d80af01da02a47e2801f003a02243c28253070503b605782a9026203e413c827b06b2051409e890301da0aac2a185e32eaa291a0a2c131069609d413d8359086a22e40cb8aca815f04c41a580f904f209ec1ac85a908ce0964adc80af089d04c613d8275285e59c49c383d70d0600ac07c81312c020d640a284410a162c3c2a1414584f609d4a179671270e0f5c341802b01f2008402385910b3a08341fe9547116e10b43ce857680571e4c0154131827a09ca07cc27906b2011c15f85910b5a017c13a86c908e2584c3618145059603e409895f706960c64107863e828b0d64160835502ae0514074808f06290b2e1ac8047057e16442d690772bee54cc55042bf808e0d642d3857f01290aa61a5919e84d7011c1ae40bf817e22a212ad6292116288a03dc0bd04aa09ac03d429da9a656843468b7a84834bd41bf82412a8d0a6614e849f05310a76917914502f24ada14cd2b5246508d6819905f02f241fa119c233041216d2119c64d0a8a14ec11992f511c508ce0ef8561056e36420efc64d0a7608cc36f81df1c8a1e44217808b0a6a047a119c23303be16d2119ce47006a2ee20efce4703be1ee436f41df9c8e19342a2853b08ce16a40a88ba2818f031cb4441c5891a230a0d9d2bd23fa12b495c4101835606b41ac81b30da902462fc96390be500de3428f2d156215da007c323056e0034346831d064a022c0a581550f3e1bbcaf592f5001e0d641a68091006e22ec0e283f1019212f428c8403080a02541df845f06f60084b754091968602441658b4681231ec4a148a810252189c4d08b40806f0c8c15b800d0d1a0c74192800f069a0d5c080808b029605543cf92f5006e34740e1809112de0a54870917305324982048c31d25ea00dc68e82b7001a57ac691800f06ae04040aa81df101e0bd40488c7d0ece05bc2c0403786460adc006868d063a0c94007834d06b24bd4af5808b029605543cf86ef0fde0a0c422823303be08d401b87b128522a0409486271342388a119ce25057e05bc362400fa5ea0c8c15b800d2bd60c74192810102aa0b04048800f11762d0c71282bf1a45003e191831d02aa040416083f101224bd415b800d2bd61a3404583250f3e1bbc00781c504662c6414e8b470ab61ccc49f8aea853b2bac19881e506920d0c5fe82e1161108ce0e18d1d0fde211c4088235006e2f5c1198e23230e317424142359a3a156c399893f17ad071660f8af9189619dc0e280370f7e02541548733264a1a4440241c596ee0d6c61d888709063f3a007c323063a055408082c101224bd404583250296003c60f8af91896087433b8235101a12041848b76801f4bd419182b7001a57ac18e808b064a052c0078b19038a2114b768aea838b2c6414188eb0186214c414829d0ece1d842e089550c6619ac4dc93251682054c01b400f86460c740aa81010582024497a82b7001a57ac04583250186003c68e821d0fde0a0c4238845102220a411a829d038a18cc3388761197a4c9471196e5006d003e191831d02aa04041608091056e0034af5868d0f3e0afc17a880f10a6077c5c494a32d2a25bc69085fb0ece347c5fe8af3001e0bc4286832e85eb315410d829085971efc04a89890551077e429882929461d9c165410186460adc006868d063a0c940aa879f0dde57ac97a87912a72215c0338103065e169c2d6807300e21f4c3188101003a56d4a9c90770c7e077c13b834b15660f8c17a432f812a120c2bf42c58646535c2d641dfa0ee54cc08081df0073058401c42bf843a1fbc3ee8c5485531ef46268b411c46292c69041298b42120a036d6132ce20284b7186d500de01b4094422d9d06082629b808a82bf00d406a95ca815b0be40ce8047063202b436a8c190f06011c03f834706ba056c38340ad861a0c6417c804700fe00d42fd860f04120d1c1ae8151015a10fc0af822d012e3ad42988e94845b14a467c40ad8632183c1868209008e0be403f834706ba) (ReplayFast.packedGroup 6 0x525a14fc3b308aa372a11fccb30a82333a112c1c500e219b40048225047e0d0c14f8c9506b6337214fc225051208fc05281c512be01c41a1856710121d441a584090f2600242128155053e019c1a682bd07e24d2c51842bd82aa002421280a5221243ec2ac86b71a725ca473d429f8ace20243a88a3f0356533c1dc90fb0d764412144c1c50012097e29b8e00847f07144af80710cda00241478d2d06b6390a112c409038a257c038800912ca02943d68ccf063222ec4b283412852396415781dd066e0894a6780b127120792112d1311de6223ca27912721a20a6c89e41c580e200241bd81c51aaa0d041128e6112ca20ec77e422580120dec605800906f608946f88071038a35541a086b106362dbca568cf508ee2f0ca148eb1066e5aa440b886d047e38e2112c00906f607146aa807106f6302c253834128523ac4743833914b2077467a41c580120dec605800906f60a2473081c51d620a7c12f807104c2089467a8119850a0462144c00906f601c42a08df1044a0a220e2c07100120dec356942909620ca46058cf5038a39842a082891be1071614294290652504c29d86ad0e9e1d140838e87292e0714246884503b221b4a6c85f8853f00241bd86991815097e004837b1176097c71c411990e6025c0ee81191065097e004837b05061c8412f848b1d0d097e004837b00e2089412f8e610a8237c46058289853e3a1a12fc00906f608943c7825f19ea38fc743425f894e01c4004837b043212c429d86b10d5a302c6f88eb10b2e5a6c42e8274844b0cc4605407180e200241bd86b30f723a1c28f88708353211c08cc6b727b102461bd82a080e3030c359882507e900263de800901861acc1fa87bd0012030c3e1965280130c2c3de80c30f8600240388541076620241478329060e180c048809719be0a7c65a409187660c046394071861600243de80c30f8606a42b4825f05860c1ca14834b02920abc3a786ad00e21f0c14481070602089415e4071822e0464038802500464eec04842bd8d5a1d3c01391ef243e5a1c50686b70122588cb059246844b041c19682850e721e3c3b48763057a0894417948917e10b0e0d4830b0012097c29e85690f7a030c3e185db0c0615aa12fc5690f7a030c3e187c905120b0c12f830686fb0cc41b5c385014a451a161d4291e620ca45cb95d7053e337a12fc5db04bd0a265f38dcd0586391212fc56904be057414443079cfa300c6f582c386620a7a144c28917e2376c6318331060e406cb1642898e6e293c5e68c430e2a0a0c4f9425f99da097caeb41a9804e0c2c00483010f7a030c3e182192826169c0d694d1035606a46768cd10c06052466f81550aaa0b0c144852d252906a610c830b004e169ca6881a1282600243de80c30f860c040a4815506d62f9c0d48bf086d70cb4142972b241639f472d88490aaa17a219cc75328520daa004c7bd01861f0c004837f28520c2c3e187bd018600241bf828f067233441be8d2e86730c2c3e187bd018600241bf828f06710dfe1a18341192d0ce63e187bd01860c2c004847706fe0ce465a837d1a290dfe66f8d3b06fb1d4c1b5c28b296e596c31b43398abe009c359814b07a25384440885f283a16cc18394571a3e33b4223965b0ea60a2ca5b85ad06f2139212fca4f19bd002618587bd01861f0c12f829112ca0d045f3847728522f34601860300122f7212fc30b0f7a030c3e1833704be200ca09874f0d5a202429d923d1a5e34ec0fd888d1a29097e19b830b0f7a030c3e183391a3e25941a08e5b08ee041c6f5831918f2273441993c304be0c6c5b44339866e0c2c3de80c30f86180c535833916421ebc1908c2686730cdc53587bd01861f0c4b2834108ee0c6418d8b3716a617dc580430b8f920252171c86f09690b2e3a287890f32089214fc29f108e2204226429f843e279a13ac0a50d32106c1ef86b5102e4f6c4654263893e12948ca417d82fa320a12ec7772ac2169a112c285065a1234b89832b091a5c420a3d4b300e2237a01dc147070200ec884421da14e05bc8df41e793be05e434341a9820e15548f8412b89760302081c2f3279903761bd874901870adc18e80dd02560c8c13a80c325ea097400740c386f6030c29e800e81874bd4192837b006a030c081831511d6098c1a18219043a4cec2b384551e62003c0aa83390c4e079c62d8c5718de06a43f58c3e83cf0a0c07b830b108a20a414f82df03ce5514112427585c60c8c00692f506f614f4192878f186623ac18a82830fde098c79883b3108a3674464811e825704acb2f800c8257037409592f50a3e38a2095d33b0e5239da06ec31d0256037419183451a790376191827506f60b2c68080dd2dca115479883b31a0e33ec68f811f0c0a1faa06ec275059634043c6837b0e2216bc4b88c870e720dac147942908ee047c68f8cfb091a0374686436b983a321c170873912e21e3438885af06520a443458d1f1012047c083848d290e2732165c275183a0dec01a8263090625c46439413088a0b8468f868b052109d619185bb02060dec192800f0522147c69b8c2107c22c6a0a9c0a51a2104ae18e837b006a0b2c095832302a60c9400782751902147c17fcc5f13922d6213ac1550b76181413a8f310766189c01381492526147c271849f092e1d7c629836b169109d629e81490a3e2c341be8c1482a7)) (q (ReplayFast.packedGroup 6 0x1e600785650972003c2b385650a7600f40fd806100f20d8c0028089264a003c29d81fb07a2002c13f4089801e0f44371873f0e761444442942123ea347c64b807b85e62b945998ca90db2178203cc00f1bda3aec6a891f507a21a8499288490dc62b5a030c00f001208347198e831d7635443508733264900f6007803d00c200240a58e8280c3003c01e80050ace2c540a58bf100323a2c74185d319be51f446b93c30ef500f6007804d000a159c777853b00c200647458e8318c600243a58b15007a022c66f8bf10e421cfc140947d0016235c46a86432786217ca1983df090e5242030c00f000a159403c874b00c216840d581ad06ae32a43c1877f20b20ef40e7836907320084ae2846a80c3003c0268005162a1e543a585670aca14ec2d6844700c20e74af48947090a003c28f8c7709722f7439f83d105cd018600782fd05f601842354079801e159c2b2853b001208347198ebb07a21ccc0058c06809b003c2b385650a7651fc004820d1c663a0c75d83d102961ccc520800b83360b9c0d093bc800b5514002804d0015015e4508bee809b003c00c808b0a6e5d3a01ec00f066a0cec69d807519bd00c624f917c8017001426085650062168401e82c129e2022c005804302d60462021d0c702c2431201eca8712da10d2018c005099a13042648565094e15e42d68359006200f40268057150e576c3bb85d121aa409c86982af06ae00b402190cf0ed204bc0ff80be80af003c1ac917f218a3c248bb83b129e25bac04486bb2076007403c83eb288a1174060940f04cd01362b284c10af2129c2668031007a1284045403d807a05bc0269037150e441a026d4f12bb641ca01ed1812bb6435a018c35902ce059401e8031209e53c486b403d906a53c486a80c5219900c60b281670062533c8134031801e05941ac94f121aa433486983b10d76010c1ab90cf0ed204bc0ff887710f214e45474019801e159c2b28ddb1bba1ee43db8dd701aa3762002c1050ace159429d85250a3e00140d0814b001e12e471e8019067a2f7200cc3d103321fe43fe93e711b6144437194bc800b003c28f8525000a13042b385650a7616b422380d308d612e471e846d08e20fd400c878300621cfc39d8cc51c5e04340e74031801e0f441738bdc800b133426084cf099215942538579000a16b405382c112da0554b1b93e511fe10d44a2803117d6049429285230a3e015c3b483a7007a13ac277887b10ea05fc10181fd116a214423487cf04760f1c026800915864a7202bcc3d02d605b4827403d894e15e43b483a709e221ec45a833b0f9900c600282c1098216b49e68135001e11ac1778060800b0d5c00281330b4213042b284a7029631f42bc81ad0a4a147c018918102de41ca018c00f06b206843b484eb10f622d43e687cf001226840e784b91c5e1cec0cd8bdc800b04cc1ac85a1099a1304264856502aa03a4aed8777000a023c40f8357035a01d418d833f052a53f400780090af2148c13a828900621d943b4821d165e0e4c23540318062428c0b791ba806302e4018807b082640dc8279099216e00f4207812703fe015a03dc16f236247148d190d703fe08bc03d428985121da48ea816f21750a2615f90a084eb003c1508bdb1c6509b60078b130a4a2c3204bc40b012d098e00782631d3a15247314263801e153c75f4253801e572a120c1b7055908fe151839c844b04dc11f41e7a9da252a0efc26d05d1074609b841e838b228c1649149082a4c9a014c22700520c5a06ec1d104a5003e00780dc8187079c8fd911303224ac2036c0d314be16b201ac0091c65003e007851f006a0c9418e806d038a0c7400f898905ee022a036c37b01861ccc19292f500da23ac9ae942111b61ef43958e711ba61a04197406d81860cd4036822503be0b1418e87e883bf00d41bd806d01861ef418e8155064a0f6c1208609056e079459581df16b1090618e8155006a0c9411282c506460adc0f28c5f185e077e1a5898880db0dec192822525ea01b41918241056e0a7418e80c30726077a036c34d064a0c741bd80c302aa0c8c1ab806d16360cd413a406d806a0c9497a806d08c6030a036c15506ae0d641bd82cd0fda098c004828924ea4c3c640822f0d022624036909e8513055400487692506326c640898929a5098e16687ed04c61da49734275829214fa131d2e50fda0b3211fd4530e9a23ea112c32325ea00d41bd831d01860c9415b81df08e2022c0048e711a6e320417f41df9b1630bc5958a4b1a0102de2d485a5151619640a080b6838b002469b41a98ac2156c0ef411984c64b1c250918e81bf0cfcb2d80de812f188412b4071914a50aca704009801214940e24009838a257c03880090352025c6ec845519b9025e0d482250d26025c0e2895f00e200245f78dd9066e11dc1a081191a7108960e2895f00e2002473d88031bb106a600480710352089404b855f17de39ec052874f0d5a48f469c821f0b85089666e8f311cf506a60d48097070a157c25381c512be01c40048bef19ba0d0c19c815d1a7222ec19888bd08fa09d20d4c097070a157c34b8009020e1afc5f74097838a002404b852517dd025e0e2895f00e2002411281a91b9611dc1a08096835301c40e2895f12ca025e0048071044a07144af829f047e0cdc34c82890a8220246898de9131a376414280970352) (q (ReplayFast.packedGroup 6 0x1bfc0de83170446005423b87530ea20a041ae8059022e14ba140c1bd002a1d4c23b86ff0ea22fe4297427385024d420dec1bd06ae0c6c3a88753222e06f43a3831926da422cae786ff002a11dc104844e83e307f410181fb018a0ada0dec01506321d443a991170e8e002423b8125037a0ac408381f1233e38cc5be8bc905c248b20f8c125002a0c640de82b1020e1d443a991170e8e002423b874f0f4e596c9f281f1073e086c13982c906020b84913421b8a4a14e45f6821b17650ac63a9823b0a4a2e320dec0150dfe1d443a9911708ee08243a38009024a1d3c085935127ca0e7c0de80a5056207f417d82e90fd60e144c942b18d52149400f8d410a7232820deccb10a4a08ba085c01506321bfc23b82090e8e00240928753020e0cdc8739225014a0da4085919f037a3102085c6ff002a11dc1048125020e0cdc87380a51e661d4c3a787470a76596c0f8879908f60774158898d1baa1da4085427384064fd40fd4015824a1d4c3a7874700120d041398015233e56242e3830b0503052c0bf80c5022109ce3a9874704e6213c18542738e8e2f0c00481250e9e09cc1c98281063231a2140c337053e1c3c3c48e9105c20a04276848d1cd109ce3a3884e841f484c20b8bf9260e1da497c41258ea209cc092820f06362d2a107c1250ea61d3c3a387510dfe0d0423b831b166a2c2c5a88b4d15da029419b81dd041244c4a279719227a1d9c8a74209a87a4e2418b412584e61d4c3a787470ea204946658bc31c962f8419b8a6b109e3932092c7510412047c1628125041d0b16354821b803e3502104c2730ea2086c29c8208843719f41a087530e9e1d4423b83230a72067c1628289057e086c3c68d3e84e709cc3a385c70e8e0c642bc854c84e715e43a38751063204942a68198824b1d1c00440e3808e5652062c1dd0d3e038a006c0c5001a1474680408b811614dc0924193832606b49b24267926a04d212dcddf1d222fdc1cb8e4c80b70aaca31805b2e35064eafd84530b3e064c12d423386ce1494119425bab1a58a41a6827b2bf6167cb14834d0075064e09c83712a72018400e8321097a5bac13983ff0895024e0c98092832341940c89038821f043c16d41d584b60752022c3c902860112098cc6d0f6e099a007c00f0261083e007820e874b003c2374399801e10e21c9c00f09ad0e0e00783d8845b003c116437f801e11921bdc00f16090aee00782ba86d3003c1fd4367801e16d21b1c00f08e50cbe0078b16865b003c6184327801e30b2192c00f16ad09260078248849f003c1274323801e22c218ec00f09710c2e00783ca860f003c7bd4301801e2de217fc00f07050bee0078cec85ef003c64b42e9801e337a173c00f19a10b7e0078bf08593003c5bf42c5801e2f9a161c00f1a290afe0078dcc857b003c6d842b7801e37c2151c00f1cc10a860078d54853f003c74c429d801e34ba144c00f1c890a0e0078e7c84ff003c71e4267801e31aa11dc00f172d08be0078cb4843b003c67c420d801e3512104c00f1c9d080e0078eb083fb003c67a41fb801e302a0d2c00f1bc106860078c0e833f003c72d419b801e398a0ccc00f1cb905fe0078dec8297003c6034135801e3542092c00f1d1504660078e828223003c756410d801e0c9a06bc00f190903460078caa818b003c68440c1801e2d8a05fc00f1c6902e6007872e809301248b480b902de0e4205cd169017e003c129923504f603241f880b908d6129425084bd245e48cc2d183c10a2a0ffc22596ea809348d4024962906e209ec00e83a8809305dcaaf8048817f58a43c58898817348d41e291e68093003c91a82530b4e1694b14837104f6007402496ea814f05041b040839946020cba9409b800a13dc3a58333035606b41ab9297029a026c3c183bd0222185c9e440a3801e28540fd87b7084901ee03d8f4b02ce3b2a047cf6502c23e2a03dc16100f502268ef816720ad01ee0b68ec680f3028c2e285fc809b43d40b3902a8087010c0b58cae800b00142928209000900f69a58592801714941044005801e159c0058019065200f400f8005009a303c19d8add172e0a2cb2d875909ca1a9c6a08bbf0a362f72026c00f00160ca401e801f000a159c19e8337066233e46ac8759275e0a2cb2d84e51cca121200cc00f1d160cf45f8400b801e00f400f80d5000a159c2b2853b001600647458e8717e21a8439987a511ae507402686d5151617ec03086831a822f6c1fe86570d4e53c41e18e7d1062337c3ac80790b5a2a6c080836680f3003c3ac803d003e14ec00c85671d1603547438733009a1b542fd86a10f4a234c9aa800509be167c25b8067011603043898c6301a258b407b82df1a76288c4894061801e11aa026c00f088e11c417383cd1b1d002e00785670112147c00785651b82003c01e80d500161ccc71c400b801e0f44026814b0a76002c5ee404d801e052c01e801f01aa159429d84a709be167c27c84f50b3a12fc6e08e3917ba295c04c8ca307a21ccc052819b29860b9c2fd8adb034a235c46c86dd091e1cb442f87fb01a23494a478523033e0b7c3ca83a501ae05ac51180670cc21a0ca078c9322e900f60078567007a13dc1fa80090a3e3a0a01ec00f000a159c2b2804d007a018403c80191d1634ec63182832a321cfc39d8cdf00f639f203cc00f0ace01e4044c51f1c79) (ReplayFast.packedGroup 6 0x10d200ac01500e6011c06b82a080e700541a5942906aa0d6401a963d0d6200f440d8069021601d415d403d8e8e01ca00ac34b28520d541ac8015006a58f43a386b1011a00f40a5806900e7086c2c7403d8e8e50a4198803d103601a41dd819902220dac0bf403d8436166200ad429008e57c4b72803d040607ec11081fc801f0d2c00782a904321ec400a94292b12520c77e830b001238cc1338285028d003e00f812506aa0d2c1ac800f016e2bf4065956d00e652ca065c74d02ea0784065889f052a081c7e2955d076e02a43578245038102de092800f06ee0d64a29857e801f0ddc092835506960d6457e8177001e4e642e7839d037253d405595ff22820514467829b0b16276a007c37f016e069c903870d04c61f1c007412d96e60832039c355073a1e0c1ac834b04d601ac0398075115e5c349cc86f10e4a03a4a8285e700b2562c11b412586ee0d642bf881b0249049e07494c6824b007c57e4119814e016c40d812c816f0dfc083800f064e1f1c0cd40a780b65352045d285230649ec934926312ea442409381d480b7016c0d6859f0b460d640a0812502a202dc55286d5020214240538d8900c2055408c8bdb03d211fca78831d09a20d3419081c50146118c06e808b068a2ffa092c05b0b3e04941ac85a302aa02fc0138233070606fa092c4f701db002405fc22d0a3e149405f405b8b3e168c18d805b09ee13d40308119001203b208cc0b702022f6c138847e81db0364116851f017d016e1a6831b035a016c14589c300b601d41a6835703260c641ac831b023206b42cf85a3028205341bc800306c253f436a8967029e38cc4008c250ece4bcc8ee80ed2181016e1a681930b3e168c1ac835729a2016c09295cd184a054c36a882726a20ad4832816f22dd054e2cf819300b605340a987750ede23ba0a9c3c902821422092c59f06b2168c0c9805b029a4f9408c814f0792095ca74864d024a0aac30b95a4829f1b544b386de824b167c2d1819300b605349f281190c9a049400486de824b06b405b81251f49053608c823308a1016e1a6831b02321e540d6859f0b46573cad083f1285e089c010801d00b61934a68859f0075051e08587c504b5049600f81ab0da21b52055c0ab06f504661a0800c820b1e0c0eb83f7042103e6064814c81b314dc29281f281af03e49cd40ab874a1f1c3e080d680fb5c540554051833a1d3460c80510c1a01f2038cb45086e3032028c2eb050e4ebcb7c9545075500f612f82a2801b50a4147847701b204943a98a81001a05fc0cc814b022204641e880a50e820e1452c87a303a6076442d810505ba4f9c145832b02690036006803d024a1d4ca14965b0516051c272403d82aa003623b828f28520364092959700a21d4c540803d296e01c43258691001a1684292864b1a6e2fb46eb817106620294219842d229245141f38d8c801b14ec3cc879b001a10b40b8814f0522347c0a98d111a5618fc1c28741020a074a0a7c63f029e04140bc8c0117922f8c1c283d10e821234339927f060619120bcc14f0c7e0374163835c82e334dc7208bed1bae0df473c400d8c7e04140b886eb0dd21b940068d371c822fb46eb8e791b1a087c1c2866f05c500362908bbb001a0d6c6b2417182e234dc5f68dd71cf2363410f8331060a16c45cd41718a422eec0068d651b4a18d408f403d824a1d4c23b879329e24e24a67803d00ce0b02092c477051e50a406c812500e21aa46a08060818b1494650407186b2084c5408731233e1aa4acb8fcb01b206f4a14828f08ee01c40628b8b170e2e445c6823b0fd614842fd935b1709031606c81bd088a11dc14782130d52565c1044071a6fa14ec7e2826500e2031410f833102e25a440bc84191b8d05e619882cb020e37646ea81dd041d05c613281710a4a32c20b8c331043e0294a329115102e2054436935510d60c241828cc919b205c43759470818b347c0628c8d191e322429087eb1236321a062c33703ba4a948988179014a083c689407180e2347c17b82c3018a0a72038c53b043e0cc403882e7045e21f4174407180e20a240cf8a7b057d01c6198853b03e2041c10781dd049e0a0c0a780708427036423b8fc504264d44111863f01b206f40aa4223837a0554147958d037a098416082430219084e06c81bd051e11dc157862f0413082488b958d03c908267e285b8837b03e45409429051e11dc19c8125a6a2042c292812481b350a414786b3004e00243a38209037a0d642d680d904360c6c10941bd851e009c00486b304121c7cb1e865b08ee00f413985ad044606f4140863f0632422cb31844e85030c6c10442238b5a1d1ca14822284e70024b1e94830b42082413981c700c109ce14780270e3e5344a4185a108ee00f418d95d103dd082600486b3051e009c10485ad02aa1d1c23b803d2852088c17e82f307b9088e1ae821b8f061dfc1e39254841300240aa8477051e009c01e94830e8e50a42d08359039a53440f741cd85e62b94b86839d27320a5410582ce828f0a3c1d787532852051c0e641bda79a0a4c9e541259c822fb46eb80c51cf1042e139819881f30d0400a81250ea61d3c3a387510dfe11dc00481bd062e0c7c32d80f929a208249a8827306ae042c10d4209862e196c3298359275503e600a8753037a0c7c37f847704121d44111863f17f2105c07c835c8447)))) (q (q (ReplayFast.packedGroup 6 0x3c94770805b1ed206947ac84a305aa0fbca678051014a056421585eb0ed63dc20d2c7930f2a0bac25140318062094a065c137033a032c26382d111f5062e0ee8508830b12f40fc41818012044a0bbc795281e0cfc329865b02ee257401d414180fe1cf4088801a821f00240a940b9818256841bc8450816701d4432801a8127471c8c1818b21b101961f893df271203a44da94e92bfe509409b94b3098a2db406592d709764fa483b86fb1036208c08780b9022a076444940398072024a000c63f089e55d40618065046a0504016816d08464fe488a800113ae4af40fb8299016613ca0a0c0c300ca00fc11a802d089e05b40fb911500024af40d980b310f1024e04990e7030247f201dc27b0075035e06b8b22816f02dc183412b8b060252081c7770526511207ac17307e22f92017c0f5005d03de3f2890881df1ae40a040c18642030206bc45b15a1032e0ce812b098d030618d801a81630c8400d401581ae0c9400a80c0815702ac2b1855b178902ae5e7855917e502a625981a52a05026e1d084b2810f1e0c03cc0090295018e0f3956c809b040c004404b83ce52ca023c2311171010e0439389037a02a200dc155003500e60498183032e437a00dc01b04a500d63bc80088037012c00d803183d616a42d3809b03ce009c119401b8072012c086823d0486093400d800500620844104821306a627da017c02f02d60594021950d24ad00c63c9800d0f56252c0ed80270b59006e01c810d0096006c83b80310b22090c1f8890702bd00c600d90770b2200e4086824d047a00c401a86f90e021e1c108881b0846136201ac039021a08f41268031129610a42b9401b80720434126823d009a006c018c79301961eac4a5401b8072043411e8243049a1644026806300621e1c00d8574806300e40e0881b006a02ac0a4871b008e03dc018918080c701fc08d81f2809b16440af810d0072090c02589f68073012c160804b20ee02c401c804d01120614833802d0c7e0d2c283834902e607fc09080b513ae018c077807b04221ea403382770b1a1da410d856f06a6087c9ca898f00f1087e03185f52b5222441af83ed093e0eb43f1421b800a0dda058c0b101df012c03d821b01de094ca6b85a68437012c83b810d00c618fc01c83490696022402689d702e602d42838121030a07fc833802d04a615e410483530012108c2ce875d272a01e44c78276843305b40b089a481df012c16080ef083a0d4a077c04b0582164400795f704320bd407742199016052a0e6d14b031e441a025c2530096073402d85a500c2117ca6741af8b4a026e0b880608097046412981cd00961694030800902e1012e1a68119019607341ab839d035e012c1c093990945012e1ab839d0f06073409982530b4a06b430c83c70096026ca6841af835e06b412941af835e06ac12941af839a06bc2d2821388be01820e6c2530b3e1684002810d069a0d640d681ab042608640f7907729a2092c10d81cf0e9a073210dc253021a0024109421984a604340d685a12ac60fc4516806084270d6400285a1006d08462b980050aed079e1998008809f0b04027824d03cd07ce0f98572817f007c0cd81d2806b1acc01a401f803e02fa107c47f017d020e04180be81ab035405f402b805602fa057c0af017d06d60da80be80ef01dc05f420d845202fa063c0c7017d08263ad80be82bf057c05f407f80fe02fa01bc037017d040608080be840f1acc1c140ad815a02fa055c6b30155044e08980be824b049405f4013802602fa101c7b5017d004600880be8403091c05f41fd8d8e02fa0fdc239017d045608a80be83f32f6c05f41bb837602fa09fc13f017d03ce07980be83e7108405f41f1994602fa0f4c3f3017d038e07180be83c32a2c05f41dd954a02fa0edd649017d0166359805882b7056c05f415182a202fa02ac055017d076635981f883af581c05f41d5917e02fa0e9cd41017d026604c80be838b362405f41c3ad1202fa02fc05f017d0706359951a813b1acc04e41bf9e5a02fa0dec1db017d06e60f480be8237046c05f41a9a30e02fa0d3d3ab017d069630880be833f183c05f419b8d5602fa0ccc6a9017d05fe35380be82f31a0c05f41758cfe02fa0b8c471017d054e23380be829f11e405f414d8da602fa0a5c6d5017d03b600f80ec828f2ffc0e18b80828b156c2aa8be8828321641c6405780ae0b7a049c1950125004e0068012826b1bf41b2412d8f4206a2092c01f19c5015600f9606808b085c022404b8e9a012c16a405380a60152088c3410195042eb5895c481cf480c1f4920101ce437a023c20104fd00d601a804681af0c945b240cb801a094a064cbf91b9102de19e87a1065e0cd419d815f0f420dfc03a8034814f0cec19b8af4814b0324ad892c4805303240548021003a00a41459444811b003c1ae40738dee0d741ce84ab014d01a62e7819d061a089443240479a8e0d3c6a9403d8de212ac3c3400f807a003c183403d86ee007c3e0852a806b04b43e087bb026900563db8db8801f003c00a875d0b21005600f8015006a0d2ca14835506b258f4358803d103601a40238abf26fa4d4400b859b2e62280a023c747285204dcae08668802b222c1a594290f260d541ac8015178609acb1e8747053e1ac41b6808d00d2069448f94750f06029439282152a4a541413e88390486) (q (ReplayFast.packedGroup 6 0x7c02f804b00720014006404b80320fc44a24047808a2c5419f807d06360c64022833f00060a2c16b8759162a006408883592ba25b2c0d581ad0012011c03c81e1165e02bc03040478252054c32695cc808b0c6419f828b063603a403a80452ba25b2c099837922560d5c1768119008e0014b2d81ad06b2006400480a9010e0b3409695cc808f046418c8133067e0064afe8483051a0252022ca872a8a0cfc00c88b8806b01d424140198032044405b4019806a00641ab831900b60c6c088800900ea025c3c1805d01ee17ec3dc80bd066e31ea01ac0a50b4e0ca40528029003200d4022809d0182012a022c329008a018c01c4045936a0194aff82a502f60fe200cc035014a0ca400f802901820c6412a801906ba169c022814b2cc626d40234045828600a410b804505a6017c0218039150e036a00cc1ab014a00a402694b302220d5c0a880c12ba253a402d803501b2017400c836701be064499181252c82146c15e404d865206ac0528029009a03a4895835706261ddc16a80352cb6540c0928060809b04441948357014a016c13c80d900b900d603380a506520c641ab80290b4e028c01a804d007100d6aba835506ae0fc44da80351125028e1ab80292aea0d54060832902fe074cb2680a3008d019e033801f02fe074c0304067814a00a40608329009606ac02d81ad08920022025c35d00b2012c03340a5814a0ca408880a70172007c18c835d000a030c9b68bf900ba031431f83f1030a14e405540c5800a000400640c3865202e400280a5003e0d74053811105e208340c585ac81730024053c07501aa029c088805d01720cf467040a782220cec03a833718f60172052c11106b206ac02d81ad0b420014052807502a20d5c3c1831900ba045c2fd81cf01ee0304b8c8105012e02f419d80a7066e0ae45f481470d76041c90640bd84da0c5473380b98f722e6204bc05b06ae025c3c140ab8ee62f0419b8cac814b00142d083292cb60294088800b00b9029618d835906520a2c18c835703025b2cae8837909c2000c10589670295028e09395330125026e0028028812723840c181951351022e03a800880bb017410e83370341005e1e983ff036100362d695a3029500069228000800f4e2c18896870036001c1a482ac8003003400296090b3a16842bc80c12cc6022c3ae80b302b6445c22780012aea0d743c180c3042a54cc18c9481141a0d8c0f6839905660ad400b816d20b5022e045844f00120ebc00f835c811755d403ec0ed06b901c6aaf85ac80d3110c2d64067abfe00e202ec33d067608ea018c1550061015e0aa8028808300341a181110081012619180c501a1010603f81c5001a06643c9815500521ea41a6801b033a1f640aa804100ce0b040608a5f03d101062d6814f02e2075404882c104ee1da415380f4807300e406b403b83fe077a016c3170ca6196c4ae4029806200a4016834d007500b601894cf009200c4129805b00e100a60a480290632094c006803100920544051802c8053094c0a48031009205441ac805b005a01040c7818d00360d5c0148057039a44f432d876903a60242024c031069a0174018802d0082063c0c480a504a6012400d819d0356016c00480b310a901760188253035a00b4020818f031a052418d805d0076551402b90d1285e0e1a02ec149006200b4020818f03120fc401480ff071101060a480412a8a01a40209545005a05940494057ad4e040a020c02d029200ec1f880410062058c1ba8394808341940c390ac805b00c4129805b035606b41ac8149001a015c01d83f100ba0abc0bb801b052e0bac2e78279000600b43268321001204541ba8372805b49c48f89291008241d493d8123005a02f41da939301364a5202ec05d0292015c01d8375006101c60a985a480bb052402b803b07e201748bd816f20dd0176018814900ae01f402e8253001a016c0ca91ef06ae47943b4807080fb052402b803b00d30fc4228405d8292015c01d83f108a2094c018805b00ae052401d80f9001a08ca02bc253029200c40d6805b00ae006c1ab805d29a2040c329866513aa01a4379840500c101a6018814900fa015c00d805d04a606b408189d50ca65514006835908a200240dd81bf01ba02aa02ec14900ae006c18d822704a60034018835700fa55141ac81ad035601d4a07828b0ca6002408981d7037e186463a82d501161d64326405780fa0294aa28253029200340188359035601741758287176e03040348009036a0b5406e912b0eb2015c00e81450171017601880a52a8a0c640ce807d04a60524006835900b65344a22801d01d6101c02e875506ae030415695a1270603742519283250a49b4933927524fe43fc837812f03ea10541d3826e80fb00c40a4802900360294aa28253035a06ac02d83570b4a03240348bb7029a043c03e414d8b4a1d64b7c82050012017a064c0310052006c0ce80a506b2094c0d5805b0192511442a801d2dd600241004149869a00c2096c0090352054c51b8e890ac63762052c03104a61bc432786570df20294096805b06960d447b48f590efe00243b4814d02e20242096c0a50062094c3c986f90f2a1bc402d83510efe028a052c7950f2602947fd8f6d142a052423040a58f2a006c3c98253014a2854096947f014502963ca801b0f261c0c38086f90062094c7ae8195032e) (ReplayFast.packedGroup 5 0xd6129803300160dc400e8025000a064c003800906a6050417c81ad012e1e0cad382110baa018200bd62900e1002e005803102aa002e1298033000a00240a08007000600e400b8359040e0d340058249006900e61298033000e000c2d689f70582105c060834b0c5100d653992808067015c014803186220002003c253000e1684019402d8582013c493400784a6001c2d38009000a050412980070b4e094c1098210800f094c001859d00ae00a412e8007005a53d2003c00701262512003c02907e202040698007007100b6129859d005900362b88028800700d4001800d006100d60018033801e00b618c8056801f030400b810c8007003c08c800301661642001c00f023202cc004800d0036003c00285a1035a06ac1a6835706b203040a581e10202000cac692c5176e008c4c1400380062cbc03b8060801f003400d82eb005a01f4016800f001a006c0ae8005006616b4004820c8067003c2ce834b005a003400d82eb050e0a5c00280c1055e00240ee814b03c214245298a5f026e04f45db81b507aa0b641078757014204fc05d82c103c62fac5128033033607249b781ff006a068c09087e701cd00d601f82e50fbe20f402992c2805b003c006801b02ba00140af80b30b3a01441a5802d126e055c04786bb040e3d4a016c0f1103227da007c0c1001e164403a82f30e9a006c1ae803d033a0a1ca3a80cb0e160b6409a8ef31276438200cc59100ad005e1a6800184a600b400a800d000a445c000801f06b257fc06080592c020e3c22740018182003400a802d000a445c00080190632005c03581ad01f625141f8964d0aae162401a80ef024900d6b2681ad00de2ad49b695ab0211005e00a95cf27be00b400280010222084400b8060805b0054006802d006a097401c4035805a00544da85a8805b00540068777005a016c00c81110b4a0c6cb31800906ae58a4ae695e92cea08ca016c05b035d00561298019006a00a400a802d07e203fc10c8c22805b0064088879507e20794108835718fa0d6402d85a1005a10c4134813b12fe01cc3b486bb04e900d6129809b001a038400c94d103c90056129801902221e541c0863f06b20d5c02d85a1112a2d540f78769042205440638090801b0c640068029006a0034014940f02220014045801f041a07c2006c045162a0c6419f831b00320444006848300860d64ae896cb06ae000ca7e8119002a326c023812b15a5011e45d832d0261010e0228b150012003419f808d003e011458a8319001a120c19f803907e200641c8831b0222422c0b4849d02fa00544cc93eb02ea010a006c045162a0c6419f804706ae0bc4177908b0012))) (q (ReplayFast.packedGroup 4 0x1fc47a581ff005e072403681e8804f0094003961302e2005a012c00b0581008e011801b061e0052011c02d0cb6198c0038023033a0a5c01380250eba196c331800b000e000c00f830d015a0be402a80e303e2109c52481b7055a1bfc11f81d10fe200ec06680b4805b199432d80070059009e012800b004d00b610180b0804f196c003800f069a007c17c805501c601cc1204025802e0094003801f0cb6194c0d38028804b001c00f865b0cc6002c01681f08047249c041400b8046002c26180070082008c09c800b00520d6412c8005004a02fc2bb4025800e00a400280cf006e0282011c00b000e094c014800501aa008c0608025000e007c0f085ad06320e8c1078c12804b000c070800b04a60304ab5863f000e01041a34023805200140038041000605c4b09811d0715005e2c880288017001c00581c30052094c00380410421002e17f800701aa00a4002800301c2002c2cf80090122007400180e106ae1da400b401da0c6059c8f74017a3ca059c82e400b8052001400180e1001202240b0816d20a900260018049020e047c29185390511001e1298033000a001c0018009001603841a98017006a16b409e8819004e13fc07e8025004600740728321063208440308039120e26f4ab5807b00d100e61e994fb021608ac03d81c706dd) (q (ReplayFast.packedGroup 3 0xc03780990eea16b400f811b02f207ca001c003003600541a48007000a01fc01484ab001e00442b8400f800a01ac0038003003600541a484ab00de034c04c819f00fe007c014956b013e00841cd81fd01aa15d2001c007000a046c03f801f004600a4004956b0006067418c81ca8013001ca6980cf2b4205e400880850056003c0fd8570800b005c1ab8119001e0c640098019000e007c0058003035600a412c800503c2534463e81f904ea00243b4801c8027005c003801f29a606e41a68013042200a200bc00b000e000c00f80252ad6009c00b8579029616b453396690b52001420b89130c7e05ac1a4816502e6) (ReplayFast.packedGroup 2 0x181550001000e01880018182000c002800b000e00040a882c08003001c002807f0012000400d830d00190026001800b04a1000e0028029000e046c00180a103d200440794003800e00140118029001201bc03580d30132000c3ba85ad05fe008c00280290012001c03f806b01a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36958 : (runProg 6 (evenMask 217) (s36958,get4 s36958 0) p36958).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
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
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h46 h64 h78 h79 h87 h94 h96 h106 h109
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36958 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3489,Z6606,(R u1 Z12 1)⟩,⟨(R u4 Z989 4),Z4491,Z7195,(R u4 Z989 4)⟩,⟨Z1973,(R Z5303 u87 87),Z1973,Z1973⟩,⟨Z2670,(R Z5758 u106 106),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z206 65),Z3738,Z6786,(R u65 Z206 65)⟩,⟨(R u57 Z1239 57),(R Z4628 u109 109),Z7364,(R u57 Z1239 57)⟩,⟨Z2080,Z5415,Z2080,Z2080⟩,⟨(R u117 Z2781 117),(R Z5832 u109 109),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4154,Z6924,(R (R Z491 u78 78) u106 106)⟩,⟨Z1447,Z5086,Z7586,Z1447⟩,⟨Z2287,(R Z5524 u109 109),Z2287,Z2287⟩,⟨(R u121 Z2940 121),Z6092,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z714 15),Z4316,Z7063,(R u15 Z714 15)⟩,⟨Z1765,(R Z5207 u87 87),Z1765,Z1765⟩,⟨Z2459,Z5676,Z2459,Z2459⟩,⟨Z3102,Z6314,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3547,Z6680,(R u65 Z30 65)⟩,⟨(R u117 Z1056 117),(R Z4524 u109 109),Z7235,(R u117 Z1056 117)⟩,⟨Z2005,(R Z5332 u109 109),Z2005,Z2005⟩,⟨Z2707,(R Z5774 u106 106),Z2707,Z2707⟩⟩,⟨⟨(R Z280 u78 78),Z3801,Z6833,(R Z280 u78 78)⟩,⟨(R Z1313 u30 30),Z4658,Z7411,(R Z1313 u30 30)⟩,⟨(R u46 Z2149 46),(R Z5446 u109 109),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u53 Z2820 53),Z5856,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4192 u87 87),Z6944,(R u4 Z554 4)⟩,⟨(R u96 (R u94 Z1537 94) 96),Z5113,Z7706,(R u96 (R u94 Z1537 94) 96)⟩,⟨(R u46 Z2356 46),(R Z5547 u106 106),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u57 Z2956 57),Z6162,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z758,Z4350,Z7088,Z758⟩,⟨Z1818,(R (R Z5227 u87 87) u109 109),Z1818,Z1818⟩,⟨Z2489,Z5696,Z2489,Z2489⟩,⟨Z3211,Z6370,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3589,Z6735,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1114,(R Z4562 u106 106),Z7280,Z1114⟩,⟨Z2027,Z5369,Z2027,Z2027⟩,⟨(R u53 Z2729 53),(R Z5792 u109 109),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3854,Z6881,(R u4 Z351 4)⟩,⟨Z1370,Z4696,Z7459,Z1370⟩,⟨Z2222,(R Z5469 u106 106),Z2222,Z2222⟩,⟨Z2892,Z5957,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z590 68),(R Z4228 u87 87),Z6989,(R u68 Z590 68)⟩,⟨(R u96 Z1583 96),(R Z5153 u106 106),Z7840,(R u96 Z1583 96)⟩,⟨Z2404,Z5567,Z2404,Z2404⟩,⟨(R u57 Z3013 57),Z6214,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z864,Z4386,Z7137,Z864⟩,⟨(R u68 Z1859 68),(R Z5257 u87 87),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2582,(R Z5715 u106 106),Z2582,Z2582⟩,⟨(R u64 Z3272 64),Z6440,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3686,Z6758,(R u68 Z163 68)⟩,⟨Z1154,(R Z4588 u106 106),Z7309,Z1154⟩,⟨Z2059,(R Z5394 u109 109),Z2059,Z2059⟩,⟨(R u117 Z2749 117),Z5814,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3915,Z6903,(R u65 Z415 65)⟩,⟨Z1398,Z4724,Z7503,Z1398⟩,⟨Z2243,(R Z5487 u109 109),Z2243,Z2243⟩,⟨(R u57 Z2920 57),Z6040,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),Z4266,Z7037,(R u46 (R u14 Z656 14) 46)⟩,⟨(R u1 Z1663 1),Z5174,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u15 Z2420 15),Z5657,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u64 Z3059 64),Z6266,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z940,Z4416,Z7175,Z940⟩,⟨Z1928,(R Z5278 u87 87),Z1928,Z1928⟩,⟨Z2635,Z5736,Z2635,Z2635⟩,⟨Z3353,Z6506,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3500,Z6622,(R u1 Z17 1)⟩,⟨(R u68 Z1004 68),Z4499,Z7200,(R u68 Z1004 68)⟩,⟨Z1977,(R Z5309 u87 87),Z1977,Z1977⟩,⟨Z2681,(R (R Z5762 u106 106) u109 109),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z213 65),Z3763,Z6791,(R u65 Z213 65)⟩,⟨(R u121 Z1268 121),(R Z4636 u109 109),Z7378,(R u121 Z1268 121)⟩,⟨(R u57 Z2086 57),Z5420,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2785 117),(R Z5836 u109 109),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z517,Z4166,Z6929,Z517⟩,⟨(R Z1471 u30 30),(R Z5092 u106 106),Z7603,(R Z1471 u30 30)⟩,⟨(R Z2292 u106 106),Z5530,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z2944 121),Z6108,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z718 15),Z4328,Z7070,(R u15 Z718 15)⟩,⟨Z1789,(R (R Z5212 u87 87) u106 106),Z1789,Z1789⟩,⟨Z2463,(R Z5680 u109 109),Z2463,Z2463⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6326,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3566,Z6715,(R u65 Z34 65)⟩,⟨(R u117 Z1069 117),Z4538,Z7242,(R u117 Z1069 117)⟩,⟨Z2011,Z5339,Z2011,Z2011⟩,⟨Z2714,(R Z5778 u106 106),Z2714,Z2714⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3808,Z6850,(R (R Z328 u79 79) u87 87)⟩,⟨(R u94 Z1331 94),Z4668,Z7425,(R u94 Z1331 94)⟩,⟨Z2194,Z5450,Z2194,Z2194⟩,⟨(R u117 Z2834 117),Z5861,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4200 u87 87),Z6951,(R u4 Z561 4)⟩,⟨Z1553,Z5129,Z7779,Z1553⟩,⟨(R u46 Z2360 46),(R Z5551 u109 109),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u121 Z2977 121),Z6182,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u15 Z765 15),Z4361,Z7105,(R u15 Z765 15)⟩,⟨(R u4 Z1828 4),(R Z5233 u87 87),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2504 u110 110) u128 128),Z5701,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3256,Z6394,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3595,Z6740,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u94 Z1119 94),(R Z4568 u106 106),Z7290,(R u94 Z1119 94)⟩,⟨Z2032,(R Z5375 u106 106),Z2032,Z2032⟩,⟨(R u53 Z2736 53),Z5796,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3866,Z6887,(R u68 Z365 68)⟩,⟨Z1377,Z4704,Z7468,Z1377⟩,⟨Z2228,(R Z5473 u109 109),Z2228,Z2228⟩,⟨Z2901,Z5970,Z2901,Z2901⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R Z4236 u87 87),Z7003,(R u15 (R u14 Z602 14) 15)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R Z5157 u109 109),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨(R u15 Z2408 15),Z5573,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u121 Z3027 121),Z6234,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z888,Z4394,Z7143,Z888⟩,⟨(R u68 Z1864 68),(R Z5264 u87 87),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2600,Z5721,Z2600,Z2600⟩,⟨(R u64 Z3281 64),Z6462,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3696,Z6766,(R u68 Z167 68)⟩,⟨Z1186,Z4596,Z7329,Z1186⟩,⟨Z2065,Z5399,Z2065,Z2065⟩,⟨Z2753,(R Z5819 u109 109),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z424 65),Z4128,Z6909,(R u65 Z424 65)⟩,⟨(R Z1420 u32 32),(R Z5061 u87 87),Z7536,(R Z1420 u32 32)⟩,⟨Z2254,Z5493,Z2254,Z2254⟩,⟨(R u57 Z2927 57),Z6052,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4282 u109 109),Z7044,(R u14 Z663 14)⟩,⟨(R u65 Z1698 65),Z5185,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2435,(R Z5663 u106 106),Z2435,Z2435⟩,⟨(R u64 Z3071 64),Z6276,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R Z964 u87 87),Z4472,Z7180,(R Z964 u87 87)⟩,⟨Z1937,(R Z5284 u87 87),Z1937,Z1937⟩,⟨Z2647,Z5744,Z2647,Z2647⟩,⟨Z3372,Z6524,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3531,Z6642,(R u65 Z22 65)⟩,⟨(R u68 Z1012 68),Z4506,Z7212,(R u68 Z1012 68)⟩,⟨Z1986,Z5315,Z1986,Z1986⟩,⟨Z2698,(R (R Z5766 u106 106) u109 109),Z2698,Z2698⟩⟩,⟨⟨Z228,Z3780,Z6809,Z228⟩,⟨(R u121 Z1279 121),(R Z4642 u109 109),Z7389,(R u121 Z1279 121)⟩,⟨(R u121 Z2123 121),Z5424,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2806,Z5843,Z2806,Z2806⟩⟩,⟨⟨(R Z540 u79 79),Z4175,Z6934,(R Z540 u79 79)⟩,⟨(R u94 Z1476 94),Z5098,Z7655,(R u94 Z1476 94)⟩,⟨Z2321,Z5538,Z2321,Z2321⟩,⟨(R u57 Z2948 57),Z6126,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z722 15),Z4336,Z7075,(R u15 Z722 15)⟩,⟨Z1802,(R Z5217 u87 87),Z1802,Z1802⟩,⟨(R u46 Z2469 46),(R Z5686 u109 109),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6340,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3575,Z6719,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1098 u30 30),Z4546,Z7259,(R Z1098 u30 30)⟩,⟨Z2018,Z5356,Z2018,Z2018⟩,⟨Z2718,(R Z5782 u106 106),Z2718,Z2718⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),Z3830,Z6860,(R (R Z333 u79 79) u87 87)⟩,⟨Z1343,Z4678,Z7435,Z1343⟩,⟨Z2210,(R Z5456 u109 109),Z2210,Z2210⟩,⟨(R u117 Z2846 117),Z5866,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4212 u87 87),Z6962,(R u68 Z574 68)⟩,⟨(R u15 Z1567 15),Z5137,Z7788,(R u15 Z1567 15)⟩,⟨(R u46 (R u14 Z2364 14) 46),(R Z5559 u109 109),(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,⟨Z2999,Z6192,Z2999,Z2999⟩⟩,⟨⟨Z811,Z4366,Z7113,Z811⟩,⟨(R u4 Z1836 4),(R Z5249 u87 87),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5705,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R Z3260 u128 128),Z6414,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3633,Z6745,(R u4 Z154 4)⟩,⟨Z1134,(R Z4576 u106 106),Z7296,Z1134⟩,⟨Z2044,(R Z5381 u106 106),Z2044,Z2044⟩,⟨(R u117 Z2740 117),Z5801,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3881,Z6892,(R u68 Z372 68)⟩,⟨Z1386,Z4714,Z7477,Z1386⟩,⟨Z2235,Z5479,Z2235,Z2235⟩,⟨Z2908,Z5984,Z2908,Z2908⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4242 u87 87),Z7009,(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1638 96),Z5162,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2412,Z5582,Z2412,Z2412⟩,⟨(R u121 Z3037 121),Z6246,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z913,Z4402,Z7155,Z913⟩,⟨(R u53 Z1885 53),(R (R Z5268 u87 87) u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2607,(R Z5725 u109 109),Z2607,Z2607⟩,⟨Z3317,Z6470,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3722,Z6773,(R u68 Z171 68)⟩,⟨Z1221,Z4608,Z7340,Z1221⟩,⟨Z2070,Z5404,Z2070,Z2070⟩,⟨(R u53 Z2757 53),(R Z5824 u109 109),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4136,Z6914,(R u65 Z431 65)⟩,⟨(R u96 Z1426 96),(R Z5066 u87 87),Z7555,(R u96 Z1426 96)⟩,⟨Z2267,Z5504,Z2267,Z2267⟩,⟨(R u121 Z2931 121),Z6070,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z706 15),Z4294,Z7053,(R u15 Z706 15)⟩,⟨Z1724,Z5191,Z1724,Z1724⟩,⟨(R (R Z2450 u79 79) u109 109),(R Z5667 u106 106),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3087,Z6288,Z3087,Z3087⟩⟩,⟨⟨(R Z969 u87 87),(R Z4476 u106 106),Z7185,(R Z969 u87 87)⟩,⟨Z1954,(R (R Z5290 u87 87) u109 109),Z1954,Z1954⟩,⟨Z2660,Z5750,Z2660,Z2660⟩,⟨Z3382,Z6578,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3540,Z6662,(R u65 Z26 65)⟩,⟨Z1023,(R Z4514 u106 106),Z7225,Z1023⟩,⟨Z2001,Z5325,Z2001,Z2001⟩,⟨Z2703,(R Z5770 u106 106),Z2703,Z2703⟩⟩,⟨⟨(R Z275 u78 78),Z3787,Z6824,(R Z275 u78 78)⟩,⟨Z1291,Z4650,Z7399,Z1291⟩,⟨Z2138,Z5430,Z2138,Z2138⟩,⟨(R u53 Z2810 53),Z5848,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z545 u79 79),Z4184,Z6939,(R Z545 u79 79)⟩,⟨(R u96 (R u94 Z1527 94) 96),(R Z5105 u106 106),Z7699,(R u96 (R u94 Z1527 94) 96)⟩,⟨(R u46 (R u14 Z2352 14) 46),(R (R Z5543 u106 106) u109 109),(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,⟨(R u57 Z2952 57),Z6146,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u15 Z728 15),Z4342,Z7080,(R u15 Z728 15)⟩,⟨Z1814,(R Z5221 u87 87),Z1814,Z1814⟩,⟨(R u64 Z2473 64),Z5691,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨(R u64 (R u46 Z3170 46) 64),Z6354,(R u64 (R u46 Z3170 46) 64),(R u64 (R u46 Z3170 46) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3582,Z6728,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1105,(R Z4556 u106 106),Z7265,Z1105⟩,⟨Z2023,Z5362,Z2023,Z2023⟩,⟨(R u53 Z2724 53),(R Z5786 u106 106),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3837,Z6867,(R u4 Z341 4)⟩,⟨Z1358,Z4688,Z7454,Z1358⟩,⟨Z2217,(R (R Z5465 u106 106) u109 109),Z2217,Z2217⟩,⟨Z2878,Z5870,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z583 68),(R Z4220 u87 87),Z6979,(R u68 Z583 68)⟩,⟨Z1571,(R Z5148 u106 106),Z7806,Z1571⟩,⟨(R u46 (R u14 Z2368 14) 46),(R Z5563 u109 109),(R u46 (R u14 Z2368 14) 46),(R u46 (R u14 Z2368 14) 46)⟩,⟨(R u57 Z3003 57),Z6202,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4378,Z7122,(R u65 Z845 65)⟩,⟨(R u68 Z1851 68),(R Z5253 u87 87),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5711 u106 106),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R u64 Z3266 64),Z6424,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3645,Z6750,(R u68 Z159 68)⟩,⟨Z1141,(R Z4582 u106 106),Z7301,Z1141⟩,⟨Z2054,(R Z5390 u109 109),Z2054,Z2054⟩,⟨(R u117 Z2744 117),Z5808,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3885,Z6898,(R u68 Z379 68)⟩,⟨Z1391,Z4718,Z7492,Z1391⟩,⟨Z2239,(R Z5483 u109 109),Z2239,Z2239⟩,⟨(R u57 Z2914 57),Z6032,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4250 u87 87),Z7020,(R (R Z650 u78 78) u109 109)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5168 u109 109),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R u15 Z2416 15),Z5586,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R u121 Z3041 121),Z6252,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z917,Z4408,Z7161,Z917⟩,⟨(R u117 Z1909 117),(R (R Z5273 u87 87) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2611,(R Z5729 u109 109),Z2611,Z2611⟩,⟨Z3337,Z6497,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z175,Z3729,Z6780,Z175⟩,⟨(R u96 Z1226 96),Z4620,Z7348,(R u96 Z1226 96)⟩,⟨Z2076,Z5410,Z2076,Z2076⟩,⟨(R u53 Z2761 53),(R Z5828 u109 109),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z469,Z4146,Z6919,Z469⟩,⟨(R u96 Z1433 96),(R Z5078 u106 106),Z7579,(R u96 Z1433 96)⟩,⟨Z2275,Z5508,Z2275,Z2275⟩,⟨(R u121 Z2935 121),Z6078,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4308,Z7057,(R u15 Z710 15)⟩,⟨Z1761,(R (R Z5200 u87 87) u109 109),Z1761,Z1761⟩,⟨Z2454,(R Z5671 u106 106),Z2454,Z2454⟩,⟨Z3098,Z6300,Z3098,Z3098⟩⟩,⟨⟨(R u4 Z980 4),(R Z4484 u109 109),Z7190,(R u4 Z980 4)⟩,⟨Z1966,(R Z5295 u87 87),Z1966,Z1966⟩,⟨Z2665,(R Z5754 u106 106),Z2665,Z2665⟩,⟨Z3462,Z6589,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3491,Z6610,(R u1 Z13 1)⟩,⟨(R u4 Z990 4),Z4494,Z7196,(R u4 Z990 4)⟩,⟨(R Z1974 u110 110),(R Z5305 u87 87),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2671,(R Z5759 u106 106),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z207 65),Z3739,Z6787,(R u65 Z207 65)⟩,⟨(R u57 Z1242 57),(R Z4630 u109 109),Z7365,(R u57 Z1242 57)⟩,⟨Z2081,Z5416,Z2081,Z2081⟩,⟨(R u117 Z2782 117),(R Z5833 u109 109),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4158 u109 109),Z6925,(R (R Z492 u78 78) u106 106)⟩,⟨Z1458,Z5087,Z7597,Z1458⟩,⟨(R Z2289 u106 106),Z5525,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z2941 121),Z6094,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z715 15),Z4322,Z7065,(R u15 Z715 15)⟩,⟨Z1773,(R Z5208 u87 87),Z1773,Z1773⟩,⟨(R u64 Z2460 64),Z5677,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨(R Z3103 u128 128),Z6316,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3548,Z6682,(R u65 Z31 65)⟩,⟨(R u117 Z1058 117),Z4528,Z7236,(R u117 Z1058 117)⟩,⟨Z2008,Z5333,Z2008,Z2008⟩,⟨Z2709,(R Z5775 u106 106),Z2709,Z2709⟩⟩,⟨⟨Z281,Z3803,Z6834,Z281⟩,⟨(R u94 Z1315 94),Z4660,Z7412,(R u94 Z1315 94)⟩,⟨Z2151,Z5447,Z2151,Z2151⟩,⟨(R u53 Z2821 53),Z5858,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4194 u87 87),Z6946,(R u4 Z555 4)⟩,⟨(R u96 (R u94 Z1539 94) 96),Z5114,Z7724,(R u96 (R u94 Z1539 94) 96)⟩,⟨(R u46 (R u14 Z2357 14) 46),(R Z5548 u106 106),(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,⟨(R u121 Z2973 121),Z6170,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z4352,Z7090,(R u15 (R u14 Z759 14) 15)⟩,⟨(R u4 Z1822 4),(R Z5228 u87 87),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2498,Z5697,Z2498,Z2498⟩,⟨(R u64 Z3221 64),Z6382,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3591,Z6736,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u94 Z1116 94),(R Z4563 u106 106),Z7281,(R u94 Z1116 94)⟩,⟨Z2028,Z5371,Z2028,Z2028⟩,⟨(R u53 Z2731 53),(R Z5793 u109 109),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3859,Z6884,(R u4 Z352 4)⟩,⟨Z1372,Z4698,Z7461,Z1372⟩,⟨Z2223,(R Z5470 u106 106),Z2223,Z2223⟩,⟨Z2895,Z5958,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z592 68),(R Z4230 u87 87),Z6990,(R u68 Z592 68)⟩,⟨(R u96 Z1586 96),(R Z5154 u106 106),Z7846,(R u96 Z1586 96)⟩,⟨(R u15 Z2405 15),Z5568,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u57 Z3014 57),Z6222,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z882,Z4388,Z7139,Z882⟩,⟨(R u68 Z1860 68),(R (R Z5258 u87 87) u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2585,(R Z5717 u109 109),Z2585,Z2585⟩,⟨(R u64 Z3275 64),Z6442,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3689,Z6759,(R u68 Z164 68)⟩,⟨Z1155,(R Z4590 u109 109),Z7317,Z1155⟩,⟨Z2060,(R Z5395 u109 109),Z2060,Z2060⟩,⟨(R u117 Z2750 117),Z5816,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4122 u87 87),Z6905,(R u65 Z418 65)⟩,⟨Z1410,Z4728,Z7510,Z1410⟩,⟨Z2245,Z5488,Z2245,Z2245⟩,⟨(R u57 Z2921 57),Z6042,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u14 Z657 14),Z4270,Z7038,(R u14 Z657 14)⟩,⟨(R u65 Z1689 65),Z5176,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u15 Z2421 15),Z5658,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R u64 Z3064 64),Z6270,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨Z941,Z4418,Z7176,Z941⟩,⟨(R u46 Z1929 46),(R Z5281 u87 87),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2639,Z5737,Z2639,Z2639⟩,⟨Z3355,Z6508,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3503,Z6623,(R u1 Z18 1)⟩,⟨(R u68 Z1006 68),Z4500,Z7202,(R u68 Z1006 68)⟩,⟨Z1978,(R Z5310 u87 87),Z1978,Z1978⟩,⟨Z2693,(R (R Z5763 u106 106) u109 109),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z214 65),Z3775,Z6793,(R u65 Z214 65)⟩,⟨(R u121 Z1274 121),(R Z4638 u109 109),Z7380,(R u121 Z1274 121)⟩,⟨(R u57 Z2089 57),(R Z5421 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2786 117),(R Z5837 u109 109),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z523,Z4167,Z6930,Z523⟩,⟨(R Z1472 u30 30),Z5093,Z7606,(R Z1472 u30 30)⟩,⟨Z2293,Z5531,Z2293,Z2293⟩,⟨(R u121 Z2945 121),Z6110,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4330 u106 106),Z7071,(R u15 Z719 15)⟩,⟨Z1790,(R Z5213 u87 87),Z1790,Z1790⟩,⟨(R u64 Z2464 64),(R Z5681 u109 109),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6328,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨Z35,Z3568,Z6716,Z35⟩,⟨(R Z1070 u87 87),Z4540,Z7243,(R Z1070 u87 87)⟩,⟨Z2012,(R Z5353 u106 106),Z2012,Z2012⟩,⟨Z2715,(R Z5779 u106 106),Z2715,Z2715⟩⟩,⟨⟨(R Z329 u79 79),Z3809,Z6851,(R Z329 u79 79)⟩,⟨Z1334,Z4670,Z7428,Z1334⟩,⟨Z2196,Z5452,Z2196,Z2196⟩,⟨(R u117 Z2835 117),Z5862,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4206 u87 87),Z6952,(R u4 Z563 4)⟩,⟨Z1564,(R Z5130 u109 109),Z7780,Z1564⟩,⟨(R u46 (R u14 Z2361 14) 46),Z5555,(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩,⟨(R u121 Z2979 121),Z6184,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u96 Z803 96),Z4362,Z7109,(R u96 Z803 96)⟩,⟨(R u4 Z1831 4),(R Z5234 u87 87),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2505 u128 128),Z5702,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3257,Z6402,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3596,Z6741,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1121,(R Z4570 u106 106),Z7293,Z1121⟩,⟨Z2033,(R Z5376 u106 106),Z2033,Z2033⟩,⟨(R u117 Z2737 117),Z5797,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3868,Z6888,(R u68 Z366 68)⟩,⟨Z1378,Z4706,Z7471,Z1378⟩,⟨Z2230,Z5474,Z2230,Z2230⟩,⟨Z2904,Z5972,Z2904,Z2904⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),(R Z4238 u87 87),Z7004,(R u15 (R u14 Z603 14) 15)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z5158,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2409,Z5576,Z2409,Z2409⟩,⟨(R u121 Z3028 121),Z6236,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z890,Z4396,Z7146,Z890⟩,⟨Z1871,(R Z5265 u87 87),Z1871,Z1871⟩,⟨Z2601,Z5722,Z2601,Z2601⟩,⟨(R u64 (R Z3286 u32 32) 64),Z6464,(R u64 (R Z3286 u32 32) 64),(R u64 (R Z3286 u32 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3718,Z6767,(R u68 Z168 68)⟩,⟨(R Z1203 u32 32),Z4602,Z7330,(R Z1203 u32 32)⟩,⟨Z2066,Z5401,Z2066,Z2066⟩,⟨(R u53 Z2754 53),(R Z5820 u109 109),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4130,Z6910,(R u65 Z427 65)⟩,⟨(R u96 Z1421 96),(R (R Z5063 u87 87) u106 106),Z7540,(R u96 Z1421 96)⟩,⟨Z2263,Z5498,Z2263,Z2263⟩,⟨(R u57 Z2928 57),Z6056,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),(R Z4284 u109 109),Z7047,(R u46 (R u14 Z665 14) 46)⟩,⟨Z1712,Z5186,Z1712,Z1712⟩,⟨Z2444,(R (R Z5664 u106 106) u109 109),Z2444,Z2444⟩,⟨Z3072,Z6282,Z3072,Z3072⟩⟩,⟨⟨(R Z966 u87 87),(R Z4473 u106 106),Z7181,(R Z966 u87 87)⟩,⟨(R u46 Z1939 46),(R (R Z5285 u87 87) u109 109),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2649,Z5745,Z2649,Z2649⟩,⟨Z3373,Z6526,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3534,Z6644,(R u65 Z23 65)⟩,⟨(R u68 Z1013 68),Z4508,Z7218,(R u68 Z1013 68)⟩,⟨Z1990,(R Z5317 u106 106),Z1990,Z1990⟩,⟨Z2699,(R (R Z5767 u106 106) u109 109),Z2699,Z2699⟩⟩,⟨⟨(R u14 Z248 14),Z3783,Z6820,(R u14 Z248 14)⟩,⟨(R u121 Z1280 121),(R Z4644 u109 109),Z7390,(R u121 Z1280 121)⟩,⟨(R u121 Z2125 121),Z5427,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2807 53),Z5845,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z541 u79 79),Z4178,Z6935,(R Z541 u79 79)⟩,⟨(R u94 Z1479 94),Z5100,Z7667,(R u94 Z1479 94)⟩,⟨(R u46 Z2349 46),Z5539,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u57 Z2949 57),Z6134,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4338 u109 109),Z7076,(R u15 Z723 15)⟩,⟨Z1803,(R Z5218 u87 87),Z1803,Z1803⟩,⟨(R u64 (R u46 Z2470 46) 64),Z5687,(R u64 (R u46 Z2470 46) 64),(R u64 (R u46 Z2470 46) 64)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6342,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3577,Z6722,(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1100 u30 30),Z4548,Z7260,(R Z1100 u30 30)⟩,⟨Z2020,Z5357,Z2020,Z2020⟩,⟨(R u53 Z2721 53),(R Z5783 u106 106),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3832,Z6861,(R u4 Z335 4)⟩,⟨Z1346,Z4679,Z7439,Z1346⟩,⟨Z2212,Z5461,Z2212,Z2212⟩,⟨Z2859,Z5867,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4214 u87 87) u106 106),Z6969,(R u68 Z577 68)⟩,⟨Z1568,(R Z5138 u106 106),Z7789,Z1568⟩,⟨(R u46 Z2365 46),(R Z5560 u109 109),(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R u57 Z3000 57),Z6197,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4368,Z7115,(R u1 Z814 1)⟩,⟨(R u4 Z1837 4),(R (R Z5250 u87 87) u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5708 u106 106),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R Z3261 u128 128),Z6416,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3641,Z6746,(R u4 Z156 4)⟩,⟨Z1135,(R Z4578 u106 106),Z7298,Z1135⟩,⟨Z2051,(R Z5382 u109 109),Z2051,Z2051⟩,⟨(R u117 Z2741 117),Z5803,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3882,Z6894,(R u68 Z373 68)⟩,⟨Z1388,Z4715,Z7480,Z1388⟩,⟨Z2236,Z5480,Z2236,Z2236⟩,⟨(R Z2909 u128 128),Z5998,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4244 u87 87),Z7010,(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u96 Z1640 96),Z5163,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2413,Z5583,Z2413,Z2413⟩,⟨(R u121 Z3038 121),Z6248,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z914,Z4404,Z7156,Z914⟩,⟨(R u117 Z1900 117),(R (R (R Z5269 u87 87) u106 106) u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2608,(R Z5726 u109 109),Z2608,Z2608⟩,⟨Z3325,Z6474,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3724,Z6774,(R u68 Z172 68)⟩,⟨(R u96 Z1222 96),Z4613,Z7341,(R u96 Z1222 96)⟩,⟨Z2071,Z5405,Z2071,Z2071⟩,⟨(R u53 Z2758 53),(R Z5825 u109 109),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z436,Z4142,Z6915,Z436⟩,⟨(R u96 Z1427 96),(R Z5071 u87 87),Z7564,(R u96 Z1427 96)⟩,⟨Z2268,Z5505,Z2268,Z2268⟩,⟨(R u121 Z2932 121),Z6072,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z707 15),Z4298,Z7054,(R u15 Z707 15)⟩,⟨Z1729,Z5192,Z1729,Z1729⟩,⟨(R (R Z2451 u79 79) u109 109),(R Z5668 u106 106),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3088,Z6294,Z3088,Z3088⟩⟩,⟨⟨(R u4 Z973 4),Z4477,Z7186,(R u4 Z973 4)⟩,⟨Z1957,(R (R Z5291 u87 87) u109 109),Z1957,Z1957⟩,⟨Z2661,Z5751,Z2661,Z2661⟩,⟨Z3384,Z6581,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3542,Z6664,(R u65 Z27 65)⟩,⟨(R u53 Z1027 53),(R Z4516 u106 106),Z7229,(R u53 Z1027 53)⟩,⟨Z2002,Z5326,Z2002,Z2002⟩,⟨Z2704,(R Z5771 u106 106),Z2704,Z2704⟩⟩,⟨⟨(R Z276 u78 78),Z3789,Z6826,(R Z276 u78 78)⟩,⟨Z1302,Z4652,Z7402,Z1302⟩,⟨(R u46 Z2141 46),Z5443,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u53 Z2817 53),Z5849,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z546,Z4186,Z6940,Z546⟩,⟨(R u96 (R u94 Z1528 94) 96),(R Z5107 u109 109),Z7700,(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u46 Z2353 46),(R Z5544 u106 106),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u57 Z2953 57),Z6150,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z729 15),Z4343,Z7082,(R u15 Z729 15)⟩,⟨Z1815,(R Z5223 u87 87),Z1815,Z1815⟩,⟨(R u64 Z2474 64),Z5692,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨(R u64 (R u46 Z3172 46) 64),Z6358,(R u64 (R u46 Z3172 46) 64),(R u64 (R u46 Z3172 46) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3583,Z6732,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u94 Z1107 94),(R (R Z4558 u106 106) u109 109),Z7269,(R u94 Z1107 94)⟩,⟨Z2024,(R Z5363 u106 106),Z2024,Z2024⟩,⟨(R u53 Z2725 53),(R Z5787 u106 106),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3839,Z6869,(R u4 Z345 4)⟩,⟨Z1363,Z4690,Z7455,Z1363⟩,⟨Z2219,(R Z5466 u106 106),Z2219,Z2219⟩,⟨(R u64 Z2879 64),Z5871,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4222 u87 87) u109 109),Z6980,(R u68 Z586 68)⟩,⟨(R u15 Z1572 15),(R (R Z5149 u106 106) u109 109),Z7809,(R u15 Z1572 15)⟩,⟨Z2401,(R Z5564 u109 109),Z2401,Z2401⟩,⟨(R u57 Z3010 57),Z6206,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4380,Z7123,(R u65 Z849 65)⟩,⟨(R u68 Z1853 68),(R Z5254 u87 87),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2560,(R Z5712 u106 106),Z2560,Z2560⟩,⟨(R u64 Z3267 64),Z6428,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3682,Z6751,(R u68 Z160 68)⟩,⟨Z1146,(R Z4583 u106 106),Z7302,Z1146⟩,⟨Z2055,(R Z5391 u109 109),Z2055,Z2055⟩,⟨(R u117 Z2745 117),Z5809,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z384,Z3886,Z6899,Z384⟩,⟨Z1392,Z4719,Z7493,Z1392⟩,⟨Z2240,(R Z5484 u109 109),Z2240,Z2240⟩,⟨(R u57 Z2916 57),Z6034,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4252 u87 87),Z7025,(R (R Z651 u79 79) u109 109)⟩,⟨(R u96 Z1649 96),(R Z5169 u109 109),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u15 Z2417 15),(R Z5653 u106 106),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3050,Z6258,Z3050,Z3050⟩⟩,⟨⟨Z924,Z4410,Z7165,Z924⟩,⟨(R u117 Z1913 117),(R (R Z5274 u87 87) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2613,(R Z5730 u109 109),Z2613,Z2613⟩,⟨Z3339,Z6498,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3730,Z6781,(R u1 Z176 1)⟩,⟨(R u96 Z1228 96),(R Z4622 u109 109),Z7350,(R u96 Z1228 96)⟩,⟨Z2077,Z5411,Z2077,Z2077⟩,⟨(R u53 Z2762 53),(R Z5829 u109 109),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4149 u106 106),Z6920,(R Z487 u78 78)⟩,⟨(R u96 Z1438 96),(R Z5080 u109 109),Z7580,(R u96 Z1438 96)⟩,⟨Z2276,Z5521,Z2276,Z2276⟩,⟨(R u121 Z2936 121),Z6082,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z711 15),Z4310,Z7059,(R u15 Z711 15)⟩,⟨(R Z1762 u106 106),(R Z5201 u87 87),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u46 Z2455 46),(R Z5672 u109 109),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨(R Z3099 u128 128),Z6302,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u4 Z982 4),Z4486,Z7191,(R u4 Z982 4)⟩,⟨Z1969,(R Z5296 u87 87),Z1969,Z1969⟩,⟨Z2666,(R Z5755 u106 106),Z2666,Z2666⟩,⟨Z3465,Z6592,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3495,Z6618,(R u1 Z14 1)⟩,⟨(R u68 Z999 68),Z4496,Z7197,(R u68 Z999 68)⟩,⟨(R Z1975 u110 110),(R Z5306 u87 87),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2677,(R Z5760 u106 106),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z208 65),Z3741,Z6788,(R u65 Z208 65)⟩,⟨(R u57 Z1248 57),(R Z4632 u109 109),Z7367,(R u57 Z1248 57)⟩,⟨Z2082,Z5417,Z2082,Z2082⟩,⟨(R u117 Z2783 117),(R Z5834 u109 109),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z493,(R Z4160 u109 109),Z6926,Z493⟩,⟨(R Z1469 u30 30),Z5088,Z7599,(R Z1469 u30 30)⟩,⟨(R Z2290 u106 106),Z5526,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2942 121),Z6102,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z716 15),Z4324,Z7066,(R u15 Z716 15)⟩,⟨Z1782,(R Z5210 u87 87),Z1782,Z1782⟩,⟨Z2461,Z5678,Z2461,Z2461⟩,⟨(R Z3104 u128 128),Z6318,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3550,Z6702,(R u65 Z32 65)⟩,⟨(R u117 Z1059 117),Z4530,Z7239,(R u117 Z1059 117)⟩,⟨Z2009,Z5336,Z2009,Z2009⟩,⟨Z2710,(R Z5776 u106 106),Z2710,Z2710⟩⟩,⟨⟨(R u15 Z301 15),Z3805,Z6836,(R u15 Z301 15)⟩,⟨(R u94 Z1319 94),Z4662,Z7414,(R u94 Z1319 94)⟩,⟨(R u46 Z2154 46),Z5448,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u53 Z2822 53),Z5859,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4196 u87 87),Z6948,(R u4 Z557 4)⟩,⟨(R u96 (R u94 Z1541 94) 96),Z5127,Z7730,(R u96 (R u94 Z1541 94) 96)⟩,⟨(R u46 (R u14 Z2358 14) 46),(R Z5549 u106 106),(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,⟨(R u121 Z2974 121),Z6172,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z4354,Z7093,(R u15 (R u14 Z760 14) 15)⟩,⟨(R u4 Z1825 4),(R Z5231 u87 87),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R Z2501 u110 110) u128 128),Z5698,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3237,Z6384,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3593,Z6737,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u94 Z1117 94),(R Z4564 u106 106),Z7284,(R u94 Z1117 94)⟩,⟨Z2029,(R Z5373 u106 106),Z2029,Z2029⟩,⟨(R u53 Z2732 53),(R Z5794 u109 109),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3860,Z6885,(R u4 Z353 4)⟩,⟨Z1373,Z4700,Z7462,Z1373⟩,⟨Z2224,(R Z5471 u106 106),Z2224,Z2224⟩,⟨Z2897,Z5966,Z2897,Z2897⟩⟩,⟨⟨Z595,(R Z4232 u87 87),Z7001,Z595⟩,⟨Z1592,(R Z5155 u106 106),Z1592,Z1592⟩,⟨Z2406,Z5570,Z2406,Z2406⟩,⟨(R u57 Z3015 57),Z6224,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z885,(R Z4390 u109 109),Z7140,Z885⟩,⟨(R u68 Z1862 68),(R (R Z5260 u87 87) u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2598,Z5718,Z2598,Z2598⟩,⟨(R u64 Z3276 64),Z6452,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3690,Z6761,(R u68 Z165 68)⟩,⟨Z1182,(R Z4592 u109 109),Z7320,Z1182⟩,⟨Z2061,(R Z5396 u109 109),Z2061,Z2061⟩,⟨(R u117 Z2751 117),(R Z5817 u109 109),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4124 u87 87),Z6906,(R u65 Z421 65)⟩,⟨(R Z1415 u32 32),Z4730,Z7513,(R Z1415 u32 32)⟩,⟨Z2248,Z5490,Z2248,Z2248⟩,⟨(R u57 Z2922 57),Z6044,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),(R Z4274 u106 106),Z7039,(R u46 (R u14 Z659 14) 46)⟩,⟨(R u65 Z1692 65),Z5177,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2432,Z5659,Z2432,Z2432⟩,⟨(R u64 Z3069 64),Z6272,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z952,Z4420,Z7177,Z952⟩,⟨(R u46 Z1933 46),(R Z5282 u87 87),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2645,Z5739,Z2645,Z2645⟩,⟨Z3357,Z6512,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3527,Z6630,(R u65 Z20 65)⟩,⟨(R u68 Z1008 68),Z4502,Z7203,(R u68 Z1008 68)⟩,⟨Z1982,(R Z5311 u87 87),Z1982,Z1982⟩,⟨Z2694,(R (R Z5764 u106 106) u109 109),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z218 65),Z3776,Z6794,(R u65 Z218 65)⟩,⟨(R u121 Z1276 121),(R Z4640 u109 109),Z7385,(R u121 Z1276 121)⟩,⟨(R u57 Z2095 57),Z5422,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2787 117),Z5841,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z529,Z4170,Z6932,Z529⟩,⟨Z1473,(R Z5094 u109 109),Z7610,Z1473⟩,⟨(R Z2294 u106 106),(R Z5532 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z2946,Z6118,Z2946,Z2946⟩⟩,⟨⟨(R u15 Z720 15),(R Z4332 u106 106),Z7073,(R u15 Z720 15)⟩,⟨Z1791,(R (R Z5214 u87 87) u109 109),Z1791,Z1791⟩,⟨(R u64 (R u46 Z2466 46) 64),(R Z5683 u109 109),(R u64 (R u46 Z2466 46) 64),(R u64 (R u46 Z2466 46) 64)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6330,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3570,Z6717,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1076,Z4542,Z7245,Z1076⟩,⟨Z2014,Z5354,Z2014,Z2014⟩,⟨Z2716,(R Z5780 u106 106),Z2716,Z2716⟩⟩,⟨⟨(R Z330 u87 87),Z3823,Z6853,(R Z330 u87 87)⟩,⟨Z1338,Z4672,Z7431,Z1338⟩,⟨Z2198,Z5453,Z2198,Z2198⟩,⟨(R u117 Z2843 117),Z5864,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4208 u87 87),Z6956,(R u4 Z564 4)⟩,⟨(R u15 Z1565 15),Z5131,Z7782,(R u15 Z1565 15)⟩,⟨(R u46 Z2362 46),Z5556,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u121 Z2981 121),Z6188,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u96 Z804 96),Z4363,Z7110,(R u96 Z804 96)⟩,⟨(R u4 Z1833 4),(R Z5247 u87 87),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R Z2506 u110 110) u128 128),Z5703,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨(R Z3258 u128 128),Z6404,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3613,Z6742,(R u4 Z147 4)⟩,⟨(R u94 Z1122 94),(R Z4572 u106 106),Z7294,(R u94 Z1122 94)⟩,⟨Z2035,(R Z5378 u106 106),Z2035,Z2035⟩,⟨(R u117 Z2738 117),Z5798,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3875,Z6889,(R u68 Z367 68)⟩,⟨Z1381,Z4708,Z7474,Z1381⟩,⟨Z2233,Z5476,Z2233,Z2233⟩,⟨(R Z2906 u128 128),Z5974,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u14 Z609 14),(R Z4239 u87 87),Z7006,(R u14 Z609 14)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z5160,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R u15 Z2410 15),Z5579,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R u121 Z3029 121),Z6238,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z899,Z4398,Z7147,Z899⟩,⟨(R u53 Z1874 53),(R Z5266 u87 87),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2602,Z5723,Z2602,Z2602⟩,⟨(R u64 (R Z3287 u32 32) 64),Z6466,(R u64 (R Z3287 u32 32) 64),(R u64 (R Z3287 u32 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3719,Z6768,(R u68 Z169 68)⟩,⟨(R Z1207 u32 32),Z4606,Z7334,(R Z1207 u32 32)⟩,⟨Z2067,Z5402,Z2067,Z2067⟩,⟨(R u53 Z2755 53),(R Z5821 u109 109),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4132,Z6911,(R u65 Z428 65)⟩,⟨Z1424,(R Z5064 u87 87),Z7544,Z1424⟩,⟨Z2265,Z5501,Z2265,Z2265⟩,⟨(R u57 Z2929 57),Z6060,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),Z4286,Z7048,(R u46 (R u14 Z667 14) 46)⟩,⟨Z1713,Z5189,Z1713,Z1713⟩,⟨(R Z2448 u109 109),(R Z5665 u106 106),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3076,Z6284,Z3076,Z3076⟩⟩,⟨⟨Z967,(R Z4474 u106 106),Z7182,Z967⟩,⟨(R u46 Z1942 46),(R (R Z5288 u87 87) u109 109),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2658,Z5748,Z2658,Z2658⟩,⟨Z3375,Z6570,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3538,Z6646,(R u65 Z24 65)⟩,⟨(R u68 Z1015 68),Z4510,Z7221,(R u68 Z1015 68)⟩,⟨Z1995,(R Z5319 u109 109),Z1995,Z1995⟩,⟨Z2700,(R Z5768 u106 106),Z2700,Z2700⟩⟩,⟨⟨Z251,Z3784,Z6821,Z251⟩,⟨Z1282,(R Z4646 u109 109),Z7395,Z1282⟩,⟨(R (R Z2131 u106 106) u109 109),Z5428,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u53 Z2808 53),Z5846,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z543,Z4180,Z6937,Z543⟩,⟨(R u94 Z1481 94),Z5101,Z7675,(R u94 Z1481 94)⟩,⟨(R u46 Z2350 46),Z5540,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u57 Z2950 57),Z6138,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z724 15),(R Z4340 u109 109),Z7077,(R u15 Z724 15)⟩,⟨Z1808,(R Z5219 u87 87),Z1808,Z1808⟩,⟨(R u64 Z2471 64),Z5688,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6350,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3579,Z6725,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1101 u30 30),Z4552,Z7262,(R Z1101 u30 30)⟩,⟨Z2021,Z5359,Z2021,Z2021⟩,⟨(R u53 Z2722 53),(R Z5784 u106 106),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3833,Z6863,(R u4 Z339 4)⟩,⟨Z1347,Z4682,Z7441,Z1347⟩,⟨Z2215,Z5462,Z2215,Z2215⟩,⟨(R u64 Z2876 64),Z5868,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4216 u87 87) u106 106),Z6973,(R u68 Z580 68)⟩,⟨(R u15 Z1569 15),Z5139,Z7797,(R u15 Z1569 15)⟩,⟨(R u46 (R u14 Z2366 14) 46),(R Z5561 u109 109),(R u46 (R u14 Z2366 14) 46),(R u46 (R u14 Z2366 14) 46)⟩,⟨(R u57 Z3001 57),Z6198,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4374,Z7116,(R u65 Z840 65)⟩,⟨(R u4 Z1838 4),(R Z5251 u87 87),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5709 u106 106) u109 109),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3263,Z6418,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3642,Z6748,(R u4 Z157 4)⟩,⟨Z1137,(R Z4580 u106 106),Z7299,Z1137⟩,⟨Z2052,Z5383,Z2052,Z2052⟩,⟨(R u117 Z2742 117),Z5805,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3883,Z6895,(R u68 Z377 68)⟩,⟨Z1389,Z4716,Z7486,Z1389⟩,⟨Z2237,(R Z5481 u109 109),Z2237,Z2237⟩,⟨(R Z2910 u128 128),Z6020,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4246 u87 87),Z7014,(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R Z5165 u109 109),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨(R u15 Z2414 15),Z5584,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u121 Z3039 121),Z6249,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z915,Z4406,Z7158,Z915⟩,⟨(R u117 Z1903 117),(R (R Z5270 u87 87) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2609,(R Z5727 u109 109),Z2609,Z2609⟩,⟨Z3331,Z6484,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3726,Z6776,(R u68 Z173 68)⟩,⟨(R u96 Z1223 96),Z4614,Z7344,(R u96 Z1223 96)⟩,⟨Z2072,Z5407,Z2072,Z2072⟩,⟨(R u53 Z2759 53),(R Z5826 u109 109),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z440,Z4143,Z6917,Z440⟩,⟨Z1429,(R Z5072 u87 87),Z7569,Z1429⟩,⟨Z2273,Z5506,Z2273,Z2273⟩,⟨(R u121 Z2933 121),Z6074,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z708 15),Z4302,Z7055,(R u15 Z708 15)⟩,⟨Z1734,(R Z5193 u87 87),Z1734,Z1734⟩,⟨(R Z2452 u79 79),(R Z5669 u106 106),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3092,Z6296,Z3092,Z3092⟩⟩,⟨⟨(R u4 Z976 4),Z4478,Z7188,(R u4 Z976 4)⟩,⟨Z1962,(R Z5292 u87 87),Z1962,Z1962⟩,⟨Z2662,Z5752,Z2662,Z2662⟩,⟨Z3422,Z6582,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3543,Z6666,(R u65 Z28 65)⟩,⟨(R u53 Z1032 53),Z4520,Z7232,(R u53 Z1032 53)⟩,⟨Z2003,Z5328,Z2003,Z2003⟩,⟨Z2705,(R Z5772 u106 106),Z2705,Z2705⟩⟩,⟨⟨Z277,Z3791,Z6827,Z277⟩,⟨(R Z1310 u30 30),Z4654,Z7403,(R Z1310 u30 30)⟩,⟨Z2145,(R Z5444 u106 106),Z2145,Z2145⟩,⟨(R u53 Z2818 53),Z5852,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4188,Z6941,(R u4 Z548 4)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z5108,Z7702,(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u46 Z2354 46),(R Z5545 u106 106),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u57 Z2954 57),Z6158,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 Z730 15),Z4344,Z7083,(R u15 Z730 15)⟩,⟨Z1816,(R (R Z5225 u87 87) u106 106),Z1816,Z1816⟩,⟨Z2485,Z5693,Z2485,Z2485⟩,⟨(R u94 Z3202 94),Z6366,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3585,Z6733,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u94 Z1110 94),(R (R Z4560 u106 106) u109 109),Z7275,(R u94 Z1110 94)⟩,⟨Z2025,(R Z5365 u109 109),Z2025,Z2025⟩,⟨(R u53 Z2726 53),(R Z5788 u106 106),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3840,Z6871,(R u4 Z346 4)⟩,⟨Z1364,Z4692,Z7456,Z1364⟩,⟨Z2220,(R Z5467 u106 106),Z2220,Z2220⟩,⟨Z2882,Z5872,Z2882,Z2882⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4224 u87 87) u109 109),Z6983,(R u68 Z587 68)⟩,⟨(R u15 Z1573 15),(R Z5150 u106 106),Z7810,(R u15 Z1573 15)⟩,⟨Z2402,(R Z5565 u109 109),Z2402,Z2402⟩,⟨(R u57 Z3011 57),Z6208,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4382 u106 106),Z7125,(R u65 Z851 65)⟩,⟨(R u68 Z1854 68),(R Z5255 u87 87),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2576,(R Z5713 u106 106),Z2576,Z2576⟩,⟨(R u64 Z3269 64),Z6430,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3683,Z6753,(R u68 Z161 68)⟩,⟨Z1151,(R Z4584 u106 106),Z7304,Z1151⟩,⟨Z2056,(R Z5392 u109 109),Z2056,Z2056⟩,⟨(R u117 Z2747 117),Z5812,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z387,Z3889,Z6901,Z387⟩,⟨Z1393,Z4720,Z7494,Z1393⟩,⟨Z2241,(R Z5485 u109 109),Z2241,Z2241⟩,⟨(R u57 Z2917 57),Z6036,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u14 Z653 14),Z4254,Z7028,(R u14 Z653 14)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5170 u109 109),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2418,Z5654,Z2418,Z2418⟩,⟨Z3052,Z6260,Z3052,Z3052⟩⟩,⟨⟨Z935,Z4412,Z7170,Z935⟩,⟨Z1924,(R (R Z5275 u87 87) u106 106),Z1924,Z1924⟩,⟨Z2623,(R Z5731 u109 109),Z2623,Z2623⟩,⟨Z3341,Z6500,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3735,Z6782,(R u1 Z180 1)⟩,⟨(R Z1231 u87 87),(R Z4624 u109 109),Z7351,(R Z1231 u87 87)⟩,⟨Z2078,Z5413,Z2078,Z2078⟩,⟨(R u53 Z2763 53),(R Z5830 u109 109),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4150 u106 106),Z6921,(R (R Z488 u78 78) u106 106)⟩,⟨(R u96 Z1439 96),Z5081,Z7582,(R u96 Z1439 96)⟩,⟨Z2278,(R Z5522 u106 106),Z2278,Z2278⟩,⟨(R u121 Z2937 121),Z6084,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z712 15),Z4312,Z7060,(R u15 Z712 15)⟩,⟨(R Z1763 u106 106),(R Z5204 u87 87),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u46 Z2456 46),Z5673,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨(R Z3100 u128 128),Z6304,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u4 Z984 4),Z4488,Z7193,(R u4 Z984 4)⟩,⟨(R Z1971 u110 110),(R Z5297 u87 87),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2667,(R Z5756 u106 106),Z2667,Z2667⟩,⟨Z3467,Z6593,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3498,Z6620,(R u1 Z15 1)⟩,⟨(R u68 Z1002 68),Z4498,Z7199,(R u68 Z1002 68)⟩,⟨(R Z1976 u110 110),(R Z5308 u87 87),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2680,(R (R Z5761 u106 106) u109 109),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z212 65),Z3756,Z6790,(R u65 Z212 65)⟩,⟨(R u121 Z1265 121),(R Z4634 u109 109),Z7368,(R u121 Z1265 121)⟩,⟨Z2083,Z5419,Z2083,Z2083⟩,⟨(R u117 Z2784 117),(R Z5835 u109 109),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u15 Z512 15),Z4162,Z6927,(R u15 Z512 15)⟩,⟨(R Z1470 u30 30),Z5090,Z7600,(R Z1470 u30 30)⟩,⟨(R Z2291 u106 106),Z5528,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z2943 121),Z6106,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z717 15),Z4326,Z7069,(R u15 Z717 15)⟩,⟨Z1787,(R Z5211 u87 87),Z1787,Z1787⟩,⟨(R u64 Z2462 64),Z5679,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3105,Z6322,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3563,Z6713,(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),Z4536,Z7241,(R u117 Z1067 117)⟩,⟨Z2010,Z5338,Z2010,Z2010⟩,⟨Z2713,(R Z5777 u106 106),Z2713,Z2713⟩⟩,⟨⟨Z304,Z3806,Z6837,Z304⟩,⟨(R u94 Z1326 94),Z4666,Z7421,(R u94 Z1326 94)⟩,⟨Z2189,Z5449,Z2189,Z2189⟩,⟨(R u117 Z2833 117),Z5860,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4198 u87 87),Z6950,(R u4 Z560 4)⟩,⟨(R u94 (R Z1551 u78 78) 94),(R Z5128 u106 106),Z7776,(R u94 (R Z1551 u78 78) 94)⟩,⟨(R u46 Z2359 46),(R Z5550 u106 106),(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R u121 Z2976 121),Z6174,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z4358,Z7098,(R u15 (R u14 Z762 14) 15)⟩,⟨(R u4 Z1827 4),(R Z5232 u87 87),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R Z2503 u110 110) u128 128),Z5699,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3254,Z6392,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3594,Z6739,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1118,(R Z4566 u106 106),Z7285,Z1118⟩,⟨Z2030,(R (R Z5374 u106 106) u109 109),Z2030,Z2030⟩,⟨(R u53 Z2735 53),(R Z5795 u109 109),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3861,Z6886,(R u68 Z361 68)⟩,⟨Z1375,Z4702,Z7463,Z1375⟩,⟨Z2225,(R Z5472 u106 106),Z2225,Z2225⟩,⟨Z2898,Z5968,Z2898,Z2898⟩⟩,⟨⟨Z599,(R Z4234 u87 87),Z7002,Z599⟩,⟨(R (R Z1605 u79 79) u87 87),(R Z5156 u106 106),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2407,Z5571,Z2407,Z2407⟩,⟨(R u121 Z3026 121),Z6226,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z887,(R Z4392 u109 109),Z7142,Z887⟩,⟨(R u68 Z1863 68),(R Z5261 u87 87),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2599,Z5720,Z2599,Z2599⟩,⟨(R u64 Z3278 64),Z6460,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3691,Z6764,(R u68 Z166 68)⟩,⟨Z1185,Z4594,Z7323,Z1185⟩,⟨Z2064,Z5398,Z2064,Z2064⟩,⟨(R u117 Z2752 117),(R Z5818 u109 109),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4126,Z6908,(R u65 Z422 65)⟩,⟨(R Z1419 u32 32),Z4732,Z7534,(R Z1419 u32 32)⟩,⟨Z2250,Z5492,Z2250,Z2250⟩,⟨(R u57 Z2926 57),Z6046,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),Z4278,Z7042,(R u46 (R u14 Z661 14) 46)⟩,⟨(R u65 Z1694 65),Z5182,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2433,Z5662,Z2433,Z2433⟩,⟨(R u64 Z3070 64),Z6274,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z958,Z4470,Z7179,Z958⟩,⟨(R u46 Z1935 46),(R Z5283 u87 87),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2646,Z5743,Z2646,Z2646⟩,⟨Z3359,Z6514,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3530,Z6634,(R u65 Z21 65)⟩,⟨(R u68 Z1010 68),Z4504,Z7206,(R u68 Z1010 68)⟩,⟨Z1984,(R Z5312 u87 87),Z1984,Z1984⟩,⟨Z2697,(R (R Z5765 u106 106) u109 109),Z2697,Z2697⟩⟩,⟨⟨(R u65 Z219 65),Z3778,Z6804,(R u65 Z219 65)⟩,⟨(R u121 Z1277 121),(R Z4641 u109 109),Z7386,(R u121 Z1277 121)⟩,⟨(R u57 Z2102 57),(R Z5423 u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2789 117),Z5842,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z535,Z4172,Z6933,Z535⟩,⟨(R u94 Z1475 94),Z5095,Z7634,(R u94 Z1475 94)⟩,⟨(R u46 Z2299 46),Z5535,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u57 Z2947 57),Z6122,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z721 15),Z4334,Z7074,(R u15 Z721 15)⟩,⟨Z1799,(R Z5215 u87 87),Z1799,Z1799⟩,⟨(R u64 (R u46 Z2468 46) 64),(R Z5685 u109 109),(R u64 (R u46 Z2468 46) 64),(R u64 (R u46 Z2468 46) 64)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6338,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3574,Z6718,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1088,Z4544,Z7257,Z1088⟩,⟨Z2016,(R Z5355 u109 109),Z2016,Z2016⟩,⟨Z2717,(R Z5781 u106 106),Z2717,Z2717⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),Z3829,Z6854,(R (R Z332 u79 79) u87 87)⟩,⟨Z1341,Z4674,Z7432,Z1341⟩,⟨Z2207,(R Z5454 u106 106),Z2207,Z2207⟩,⟨(R u117 Z2844 117),Z5865,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4210 u87 87),Z6957,(R u4 Z566 4)⟩,⟨Z1566,Z5134,Z7784,Z1566⟩,⟨(R u46 (R u14 Z2363 14) 46),Z5557,(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,⟨(R Z2998 u106 106),Z6190,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4364,Z7112,(R (R Z806 u78 78) u79 79)⟩,⟨(R u4 Z1834 4),(R (R Z5248 u87 87) u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5704,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R Z3259 u128 128),Z6406,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3620,Z6743,(R u4 Z151 4)⟩,⟨Z1125,(R Z4574 u106 106),Z7295,Z1125⟩,⟨Z2038,(R Z5379 u106 106),Z2038,Z2038⟩,⟨(R u117 Z2739 117),Z5800,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3880,Z6890,(R u68 Z371 68)⟩,⟨Z1384,Z4713,Z7476,Z1384⟩,⟨Z2234,Z5478,Z2234,Z2234⟩,⟨(R Z2907 u128 128),Z5981,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4240 u87 87),Z7007,(R u15 Z615 15)⟩,⟨(R u96 Z1637 96),Z5161,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u15 Z2411 15),Z5581,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u121 Z3036 121),Z6242,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z911,Z4400,Z7150,Z911⟩,⟨(R u53 Z1879 53),(R Z5267 u87 87),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2606,Z5724,Z2606,Z2606⟩,⟨(R u64 (R Z3290 u32 32) 64),Z6468,(R u64 (R Z3290 u32 32) 64),(R u64 (R Z3290 u32 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3721,Z6770,(R u68 Z170 68)⟩,⟨(R Z1208 u32 32),Z4607,Z7337,(R Z1208 u32 32)⟩,⟨Z2068,Z5403,Z2068,Z2068⟩,⟨(R u53 Z2756 53),(R Z5822 u109 109),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4134,Z6912,(R u65 Z430 65)⟩,⟨(R u96 Z1425 96),(R (R Z5065 u87 87) u109 109),Z7546,(R u96 Z1425 96)⟩,⟨Z2266,Z5502,Z2266,Z2266⟩,⟨(R u121 Z2930 121),Z6068,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),Z4290,Z7050,(R u46 (R u14 Z670 14) 46)⟩,⟨Z1715,Z5190,Z1715,Z1715⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z5666 u106 106),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3086,Z6286,Z3086,Z3086⟩⟩,⟨⟨(R Z968 u87 87),(R Z4475 u106 106),Z7183,(R Z968 u87 87)⟩,⟨Z1951,(R (R Z5289 u87 87) u109 109),Z1951,Z1951⟩,⟨Z2659,Z5749,Z2659,Z2659⟩,⟨Z3380,Z6576,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3539,Z6654,(R u65 Z25 65)⟩,⟨(R u68 Z1016 68),Z4512,Z7224,(R u68 Z1016 68)⟩,⟨Z1998,Z5320,Z1998,Z1998⟩,⟨Z2701,(R Z5769 u106 106),Z2701,Z2701⟩⟩,⟨⟨Z270,Z3786,Z6823,Z270⟩,⟨Z1288,(R Z4648 u109 109),Z7398,Z1288⟩,⟨(R u46 Z2137 46),Z5429,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u53 Z2809 53),Z5847,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z544 u79 79),Z4182,Z6938,(R Z544 u79 79)⟩,⟨Z1499,Z5103,Z7685,Z1499⟩,⟨(R u46 Z2351 46),(R Z5542 u106 106),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u57 Z2951 57),Z6142,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z725 15),Z4341,Z7079,(R u15 Z725 15)⟩,⟨Z1813,(R Z5220 u87 87),Z1813,Z1813⟩,⟨Z2472,Z5689,Z2472,Z2472⟩,⟨Z3158,Z6351,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3581,Z6726,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u94 Z1104 94),(R Z4554 u106 106),Z7263,(R u94 Z1104 94)⟩,⟨Z2022,Z5360,Z2022,Z2022⟩,⟨(R u53 Z2723 53),(R Z5785 u106 106),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3835,Z6864,(R u4 Z340 4)⟩,⟨Z1349,Z4686,Z7453,Z1349⟩,⟨Z2216,Z5463,Z2216,Z2216⟩,⟨(R u64 Z2877 64),Z5869,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4218 u87 87),Z6976,(R u68 Z581 68)⟩,⟨(R u15 Z1570 15),Z5146,Z7805,(R u15 Z1570 15)⟩,⟨(R u46 (R u14 Z2367 14) 46),(R Z5562 u109 109),(R u46 (R u14 Z2367 14) 46),(R u46 (R u14 Z2367 14) 46)⟩,⟨(R u57 Z3002 57),Z6200,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4376,Z7119,(R u65 Z843 65)⟩,⟨(R u68 Z1848 68),(R Z5252 u87 87),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5710 u106 106),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R u64 Z3265 64),Z6422,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3644,Z6749,(R u4 Z158 4)⟩,⟨Z1139,(R Z4581 u106 106),Z7300,Z1139⟩,⟨Z2053,Z5384,Z2053,Z2053⟩,⟨(R u117 Z2743 117),Z5807,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3884,Z6896,(R u68 Z378 68)⟩,⟨Z1390,Z4717,Z7490,Z1390⟩,⟨Z2238,(R Z5482 u109 109),Z2238,Z2238⟩,⟨(R Z2911 u128 128),Z6022,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4248 u87 87),Z7019,(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5166 u109 109),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2415,Z5585,Z2415,Z2415⟩,⟨(R u121 Z3040 121),Z6250,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z916,Z4407,Z7160,Z916⟩,⟨(R u117 Z1907 117),(R (R Z5271 u87 87) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2610,(R Z5728 u109 109),Z2610,Z2610⟩,⟨Z3335,Z6486,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3727,Z6779,(R u68 Z174 68)⟩,⟨Z1224,Z4616,Z7347,Z1224⟩,⟨Z2073,Z5408,Z2073,Z2073⟩,⟨(R u53 Z2760 53),(R Z5827 u109 109),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u14 Z459 14),Z4144,Z6918,(R u14 Z459 14)⟩,⟨Z1430,Z5076,Z7576,Z1430⟩,⟨Z2274,Z5507,Z2274,Z2274⟩,⟨(R u121 Z2934 121),Z6076,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z709 15),Z4306,Z7056,(R u15 Z709 15)⟩,⟨(R Z1760 u106 106),(R (R Z5198 u87 87) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2453 u79 79) u109 109),(R Z5670 u106 106),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3093,Z6298,Z3093,Z3093⟩⟩,⟨⟨(R u4 Z978 4),(R Z4482 u109 109),Z7189,(R u4 Z978 4)⟩,⟨Z1963,(R Z5294 u87 87),Z1963,Z1963⟩,⟨Z2663,(R (R Z5753 u106 106) u109 109),Z2663,Z2663⟩,⟨Z3428,Z6584,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3546,Z6678,(R u65 Z29 65)⟩,⟨(R u53 Z1038 53),(R Z4522 u109 109),Z7233,(R u53 Z1038 53)⟩,⟨Z2004,(R Z5330 u106 106),Z2004,Z2004⟩,⟨Z2706,(R Z5773 u106 106),Z2706,Z2706⟩⟩,⟨⟨(R Z279 u78 78),Z3792,Z6830,(R Z279 u78 78)⟩,⟨(R Z1311 u30 30),Z4656,Z7408,(R Z1311 u30 30)⟩,⟨(R u46 Z2147 46),Z5445,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u53 Z2819 53),Z5855,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4190 u87 87),Z6943,(R u4 Z551 4)⟩,⟨(R u94 Z1535 94),Z5111,Z7703,(R u94 Z1535 94)⟩,⟨(R u46 (R u14 Z2355 14) 46),(R Z5546 u106 106),(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩,⟨(R u57 Z2955 57),Z6160,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z731 15),Z4346,Z7087,(R u15 Z731 15)⟩,⟨Z1817,(R Z5226 u87 87),Z1817,Z1817⟩,⟨Z2487,Z5694,Z2487,Z2487⟩,⟨(R (R Z3205 u110 110) u128 128),Z6368,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3586,Z6734,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u94 Z1113 94),(R Z4561 u106 106),Z7276,(R u94 Z1113 94)⟩,⟨Z2026,Z5367,Z2026,Z2026⟩,⟨(R u53 Z2728 53),(R Z5789 u109 109),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3841,Z6872,(R u4 Z347 4)⟩,⟨Z1367,Z4694,Z7458,Z1367⟩,⟨Z2221,(R Z5468 u106 106),Z2221,Z2221⟩,⟨Z2891,Z5956,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z589 68),(R Z4226 u87 87),Z6985,(R u68 Z589 68)⟩,⟨(R u96 Z1580 96),(R Z5151 u106 106),Z7821,(R u96 Z1580 96)⟩,⟨Z2403,Z5566,Z2403,Z2403⟩,⟨(R u57 Z3012 57),Z6210,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4384 u106 106),Z7126,(R u65 Z854 65)⟩,⟨(R u68 Z1857 68),(R Z5256 u87 87),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2581,(R Z5714 u106 106),Z2581,Z2581⟩,⟨(R u64 Z3270 64),Z6432,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3684,Z6755,(R u68 Z162 68)⟩,⟨Z1153,(R Z4586 u106 106),Z7305,Z1153⟩,⟨Z2058,(R Z5393 u109 109),Z2058,Z2058⟩,⟨(R u117 Z2748 117),Z5813,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3891,Z6902,(R u1 Z389 1)⟩,⟨Z1394,Z4722,Z7499,Z1394⟩,⟨Z2242,(R Z5486 u109 109),Z2242,Z2242⟩,⟨(R u57 Z2918 57),Z6038,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u14 Z654 14),Z4258,Z7034,(R u14 Z654 14)⟩,⟨Z1659,(R Z5171 u109 109),Z1659,Z1659⟩,⟨(R u15 Z2419 15),Z5656,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R u64 Z3058 64),Z6262,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨Z938,Z4414,Z7173,Z938⟩,⟨Z1925,(R (R Z5276 u87 87) u106 106),Z1925,Z1925⟩,⟨Z2634,Z5734,Z2634,Z2634⟩,⟨Z3351,Z6502,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3737,Z6784,(R u65 Z202 65)⟩,⟨Z1235,(R Z4626 u109 109),Z7363,Z1235⟩,⟨Z2079,Z5414,Z2079,Z2079⟩,⟨(R u117 Z2780 117),(R Z5831 u109 109),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4151 u106 106),Z6923,(R Z490 u106 106)⟩,⟨Z1444,Z5084,Z7585,Z1444⟩,⟨Z2285,Z5523,Z2285,Z2285⟩,⟨(R u121 Z2938 121),Z6090,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z713 15),Z4314,Z7062,(R u15 Z713 15)⟩,⟨(R Z1764 u106 106),(R Z5206 u87 87),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u64 (R u46 Z2457 46) 64),Z5674,(R u64 (R u46 Z2457 46) 64),(R u64 (R u46 Z2457 46) 64)⟩,⟨(R Z3101 u128 128),Z6306,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u4 Z987 4),Z4490,Z7194,(R u4 Z987 4)⟩,⟨(R Z1972 u110 110),(R Z5302 u87 87),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2668,(R Z5757 u106 106),Z2668,Z2668⟩,⟨Z3488,Z6594,Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36958 ok36958)
